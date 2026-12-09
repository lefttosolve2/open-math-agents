import OMAStatements.S_arxiv_2009_06565
import Mathlib
namespace OMA.Aux65
open Finset

noncomputable def b2 (P : Prop) : ZMod 2 := @ite _ P (Classical.propDecidable P) 1 0
def b2_t {P : Prop} (h : P) : b2 P = 1 := by simp [b2, h]
def b2_f {P : Prop} (h : ¬ P) : b2 P = 0 := by simp [b2, h]
def b2_c {P Q : Prop} (h : P ↔ Q) : b2 P = b2 Q := by rw [propext h]
def z2 (x : ZMod 2) : x + x = 0 := by revert x; decide
def z2e {x y : ZMod 2} : x + y = 0 ↔ x = y := by revert x y; decide

def H {ι : Type} (p q : ι → ℝ) (i : ι) : Prop :=
  (q i < 0 ∧ 0 < p i ∧ ∀ j, j ≠ i → 0 < p i * q j - p j * q i) ∨
  (p i < 0 ∧ 0 < q i ∧ ∀ j, j ≠ i → p i * q j - p j * q i < 0)

def interval {ι : Type} [Fintype ι] (p q : ι → ℝ) (hp : ∀ i, p i ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hm : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) :
    ∑ i, b2 (H p q i) = b2 (∀ i, 0 < p i) + b2 (∀ i, 0 < q i) := by
  classical
  by_cases hb : ∃ i, p i < 0 ∧ q i < 0
  · obtain ⟨i, h1, h2⟩ := hb
    rw [b2_f (P := ∀ i, 0 < p i) (fun h => by linarith [h i]),
      b2_f (P := ∀ i, 0 < q i) (fun h => by linarith [h i])]
    rw [Finset.sum_eq_zero]; · simp
    intro j _
    apply b2_f
    rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · have hij : i ≠ j := by rintro rfl; linarith
      have := c i hij
      nlinarith [mul_pos b (neg_pos.2 h2), mul_pos_of_neg_of_neg h1 a]
    · have hij : i ≠ j := by rintro rfl; linarith
      have := c i hij
      nlinarith [mul_pos b (neg_pos.2 h1), mul_pos_of_neg_of_neg h2 a]
  push Not at hb
  have hU : ∀ i, p i < 0 → 0 < q i := fun i h => lt_of_le_of_ne (hb i h) (hq i).symm
  have hD : ∀ i, q i < 0 → 0 < p i := fun i h => by
    rcases lt_or_gt_of_ne (hp i) with h' | h'
    · linarith [hU i h']
    · exact h'
  set r : ι → ℝ := fun i => -p i / q i with hr
  have hmr : ∀ i j, p j * q i - p i * q j = (r i - r j) * (q i * q j) := by
    intro i j
    have := hq i; have := hq j
    simp only [hr]; field_simp; ring
  have hne : ∀ i j, i ≠ j → r i ≠ r j := by
    intro i j hij h
    have := hmr i j
    rw [h, sub_self, zero_mul] at this
    exact hm j i hij.symm this
  have hN : ∀ j, 0 < p j → 0 < q j → ¬ H p q j := by
    rintro j a b (⟨c, _⟩ | ⟨c, _⟩) <;> linarith
  have hC : ∀ j, (p j < 0 ∨ q j < 0) → (H p q j ↔
      ∀ i, i ≠ j → (q i < 0 → r j < r i) ∧ (p i < 0 → r i < r j)) := by
    intro j hj
    rcases hj with hj | hj
    · have hqj := hU j hj
      have : H p q j ↔ ∀ i, i ≠ j → p j * q i - p i * q j < 0 := by
        constructor
        · rintro (⟨c, _⟩ | ⟨_, _, c⟩)
          · linarith
          · exact c
        · intro h; exact Or.inr ⟨hj, hqj, h⟩
      rw [this]
      refine forall_congr' fun i => imp_congr_right fun hij => ?_
      rw [hmr]
      rcases lt_or_gt_of_ne (hq i) with h1 | h1
      · have h2 := hD i h1
        have : q i * q j < 0 := mul_neg_of_neg_of_pos h1 hqj
        constructor
        · intro h
          exact ⟨fun _ => by nlinarith, fun h => by linarith⟩
        · intro h
          have := h.1 h1
          nlinarith
      · have : 0 < q i * q j := mul_pos h1 hqj
        rcases lt_or_gt_of_ne (hp i) with h2 | h2
        · constructor
          · intro h
            exact ⟨fun _ => by linarith, fun _ => by nlinarith⟩
          · intro h
            have := h.2 h2
            nlinarith
        · refine iff_of_true ?_ ⟨fun _ => by linarith, fun _ => by linarith⟩
          rw [← hmr]
          nlinarith [mul_pos h2 hqj, mul_pos h1 (neg_pos.2 hj)]
    · have hpj := hD j hj
      have : H p q j ↔ ∀ i, i ≠ j → 0 < p j * q i - p i * q j := by
        constructor
        · rintro (⟨_, _, c⟩ | ⟨c, _⟩)
          · exact c
          · linarith
        · intro h; exact Or.inl ⟨hj, hpj, h⟩
      rw [this]
      refine forall_congr' fun i => imp_congr_right fun hij => ?_
      rw [hmr]
      rcases lt_or_gt_of_ne (hq i) with h1 | h1
      · have h2 := hD i h1
        have : 0 < q i * q j := mul_pos_of_neg_of_neg h1 hj
        constructor
        · intro h
          exact ⟨fun _ => by nlinarith, fun h => by linarith⟩
        · intro h
          have := h.1 h1
          nlinarith
      · have : q i * q j < 0 := mul_neg_of_pos_of_neg h1 hj
        rcases lt_or_gt_of_ne (hp i) with h2 | h2
        · constructor
          · intro h
            exact ⟨fun _ => by linarith, fun _ => by nlinarith⟩
          · intro h
            have := h.2 h2
            nlinarith
        · refine iff_of_true ?_ ⟨fun _ => by linarith, fun _ => by linarith⟩
          rw [← hmr]
          nlinarith [mul_pos h2 (neg_pos.2 hj), mul_pos h1 hpj]
  have hpos : ∀ i, ¬ p i < 0 → 0 < p i := fun i h => lt_of_le_of_ne (not_lt.1 h) (hp i).symm
  have hqos : ∀ i, ¬ q i < 0 → 0 < q i := fun i h => lt_of_le_of_ne (not_lt.1 h) (hq i).symm
  have hd1 : (∃ i, q i < 0) → ∃ d, q d < 0 ∧ ∀ i, i ≠ d → q i < 0 → r d < r i := by
    rintro ⟨i, hi⟩
    obtain ⟨d, hd, hd'⟩ := Finset.exists_min_image (univ.filter fun i => q i < 0) r ⟨i, by simp [hi]⟩
    refine ⟨d, by simpa using hd, fun j hj hqj => lt_of_le_of_ne (hd' j (by simp [hqj])) (hne _ _ hj.symm)⟩
  have hu1 : (∃ i, p i < 0) → ∃ d, p d < 0 ∧ ∀ i, i ≠ d → p i < 0 → r i < r d := by
    rintro ⟨i, hi⟩
    obtain ⟨d, hd, hd'⟩ := Finset.exists_max_image (univ.filter fun i => p i < 0) r ⟨i, by simp [hi]⟩
    refine ⟨d, by simpa using hd, fun j hj hqj => lt_of_le_of_ne (hd' j (by simp [hqj])) (hne _ _ hj)⟩
  have hs1 : ∀ d : ι, ∑ i, b2 (i = d) = 1 := by
    intro d
    rw [Finset.sum_eq_single d (fun b _ hb => b2_f hb) (by simp), b2_t rfl]
  by_cases eD : ∃ i, q i < 0 <;> by_cases eU : ∃ i, p i < 0
  · obtain ⟨d, hd, hd'⟩ := hd1 eD
    obtain ⟨u, hu, hu'⟩ := hu1 eU
    have hud : u ≠ d := by rintro rfl; linarith [hU u hu]
    rw [b2_f (P := ∀ i, 0 < p i) (fun h => by linarith [h u]),
      b2_f (P := ∀ i, 0 < q i) (fun h => by linarith [h d])]
    rcases lt_or_gt_of_ne (hne u d hud) with hlt | hlt
    · have : ∀ j, b2 (H p q j) = b2 (j = u) + b2 (j = d) := by
        intro j
        by_cases h1 : j = u
        · rw [b2_t h1, b2_f (P := j = d) (by rw [h1]; exact hud), b2_t]; · simp
          rw [h1, hC u (Or.inl hu)]
          refine fun i hi => ⟨fun h => ?_, hu' i hi⟩
          by_cases hid : i = d
          · rw [hid]; exact hlt
          · exact hlt.trans (hd' i hid h)
        by_cases h2 : j = d
        · rw [b2_t h2, b2_f (P := j = u) h1, b2_t]; · simp
          rw [h2, hC d (Or.inr hd)]
          refine fun i hi => ⟨hd' i hi, fun h => ?_⟩
          by_cases hid : i = u
          · rw [hid]; exact hlt
          · exact (hu' i hid h).trans hlt
        rw [b2_f h1, b2_f h2, b2_f]; · simp
        intro h
        by_cases a : p j < 0
        · have := ((hC j (Or.inl a)).1 h u (Ne.symm h1)).2 hu
          linarith [hu' j h1 a]
        by_cases b : q j < 0
        · have := ((hC j (Or.inr b)).1 h d (Ne.symm h2)).1 hd
          linarith [hd' j h2 b]
        exact hN j (hpos j a) (hqos j b) h
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, hs1, hs1]; decide
    · rw [Finset.sum_eq_zero]; · simp
      intro j _
      apply b2_f
      intro h
      by_cases a : p j < 0
      · have hjd : d ≠ j := by rintro rfl; linarith [hU _ a]
        have h1 := ((hC j (Or.inl a)).1 h d hjd).1 hd
        by_cases hju : j = u
        · rw [hju] at h1; linarith
        · have := ((hC j (Or.inl a)).1 h u (Ne.symm hju)).2 hu
          linarith
      by_cases b : q j < 0
      · have hjd : u ≠ j := by rintro rfl; linarith [hU _ hu]
        have h1 := ((hC j (Or.inr b)).1 h u hjd).2 hu
        by_cases hju : j = d
        · rw [hju] at h1; linarith
        · have := ((hC j (Or.inr b)).1 h d (Ne.symm hju)).1 hd
          linarith
      exact hN j (hpos j a) (hqos j b) h
  · obtain ⟨d, hd, hd'⟩ := hd1 eD
    push Not at eU
    rw [b2_t (P := ∀ i, 0 < p i) (fun i => hpos i (not_lt.2 (eU i))),
      b2_f (P := ∀ i, 0 < q i) (fun h => by linarith [h d])]
    rw [Finset.sum_congr rfl (fun j _ => b2_c (Q := j = d) ?_), hs1]; · simp
    constructor
    · intro h
      by_contra hjd
      by_cases b : q j < 0
      · have := ((hC j (Or.inr b)).1 h d (Ne.symm hjd)).1 hd
        linarith [hd' j hjd b]
      exact hN j (hpos j (not_lt.2 (eU j))) (hqos j b) h
    · intro h
      rw [h, hC d (Or.inr hd)]
      exact fun i hi => ⟨hd' i hi, fun h => by linarith [eU i]⟩
  · obtain ⟨d, hd, hd'⟩ := hu1 eU
    push Not at eD
    rw [b2_t (P := ∀ i, 0 < q i) (fun i => hqos i (not_lt.2 (eD i))),
      b2_f (P := ∀ i, 0 < p i) (fun h => by linarith [h d])]
    rw [Finset.sum_congr rfl (fun j _ => b2_c (Q := j = d) ?_), hs1]; · simp
    constructor
    · intro h
      by_contra hjd
      by_cases b : p j < 0
      · have := ((hC j (Or.inl b)).1 h d (Ne.symm hjd)).2 hd
        linarith [hd' j hjd b]
      exact hN j (hpos j b) (hqos j (not_lt.2 (eD j))) h
    · intro h
      rw [h, hC d (Or.inl hd)]
      exact fun i hi => ⟨fun h => by linarith [eD i], hd' i hi⟩
  · push Not at eU eD
    rw [b2_t (P := ∀ i, 0 < q i) (fun i => hqos i (not_lt.2 (eD i))),
      b2_t (P := ∀ i, 0 < p i) (fun i => hpos i (not_lt.2 (eU i)))]
    rw [Finset.sum_eq_zero]; · decide
    exact fun j _ => b2_f (hN j (hpos j (not_lt.2 (eU j))) (hqos j (not_lt.2 (eD j))))

abbrev E := EuclideanSpace ℝ (Fin 3)
def d (a b c : E) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)
def D4 (a b c p : E) : ℝ := d b c p - d a c p + d a b p - d a b c
def S4 (x y z w : ℝ) : Prop := (0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w) ∨ (x < 0 ∧ y < 0 ∧ z < 0 ∧ w < 0)
def S5 (x y z w v : ℝ) : Prop := (0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ 0 < v) ∨
  (x < 0 ∧ y < 0 ∧ z < 0 ∧ w < 0 ∧ v < 0)
noncomputable def W (a b p q : E) : ZMod 2 := b2 (S4 (d b p q) (-d a p q) (-d a b q) (d a b p))
noncomputable def X (a b p q : E) : ZMod 2 :=
  b2 (S5 (d b p q) (-d a p q) (-d a b q) (d a b p) (D4 a b p q * (-1)))

def W_symm (a b p q : E) : W a b p q = W p q a b := by
  unfold W; apply b2_c
  have e1 : d q a b = d a b q := by unfold d; ring
  have e2 : d p a b = d a b p := by unfold d; ring
  have e3 : d p q b = d b p q := by unfold d; ring
  have e4 : d p q a = d a p q := by unfold d; ring
  rw [e1, e2, e3, e4]; unfold S4; constructor <;> rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
  · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def X_add (a b p q : E) (h : D4 a b p q ≠ 0) : X a b p q + X p q a b = W a b p q := by
  unfold W X
  have e1 : d q a b = d a b q := by unfold d; ring
  have e2 : d p a b = d a b p := by unfold d; ring
  have e3 : d p q b = d b p q := by unfold d; ring
  have e4 : d p q a = d a p q := by unfold d; ring
  have e5 : D4 p q a b = D4 a b p q := by unfold D4 d; ring
  rw [e1, e2, e3, e4, e5]
  generalize d b p q = x, d a p q = y, d a b q = z, d a b p = w, D4 a b p q = v at *
  by_cases hA : 0 < x ∧ 0 < -y ∧ 0 < -z ∧ 0 < w
  · rw [b2_t (P := S4 _ _ _ _) (Or.inl hA)]
    rcases lt_or_gt_of_ne h with hv | hv
    · rw [b2_t, b2_f]; · rfl
      · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩) <;> linarith
      · exact Or.inl ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, by linarith⟩
    · rw [b2_f, b2_t]; · rfl
      · refine Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
      · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩) <;> linarith [hA.1]
  by_cases hB : x < 0 ∧ -y < 0 ∧ -z < 0 ∧ w < 0
  · rw [b2_t (P := S4 _ _ _ _) (Or.inr hB)]
    rcases lt_or_gt_of_ne h with hv | hv
    · rw [b2_f, b2_t]; · rfl
      · refine Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
      · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩) <;> linarith [hB.1]
    · rw [b2_t, b2_f]; · rfl
      · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩) <;> linarith [hB.1]
      · exact Or.inr ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, by linarith⟩
  rw [b2_f (P := S4 _ _ _ _) (by rintro (h | h); exacts [hA h, hB h]), b2_f, b2_f]; · rfl
  · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩)
    · exact hB ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact hA ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩)
    · exact hA ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact hB ⟨by linarith, by linarith, by linarith, by linarith⟩

def W_swap (a b p q : E) : W a b p q = W b a p q := by
  unfold W; apply b2_c
  have e1 : d b a q = - d a b q := by unfold d; ring
  have e2 : d b a p = - d a b p := by unfold d; ring
  rw [e1, e2]; unfold S4; constructor <;> rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
  · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def X_swap (a b p q : E) : X a b p q = X b a p q := by
  unfold X; apply b2_c
  have e1 : d b a q = - d a b q := by unfold d; ring
  have e2 : d b a p = - d a b p := by unfold d; ring
  have e3 : D4 b a p q = - D4 a b p q := by unfold D4 d; ring
  rw [e1, e2, e3]; unfold S5; constructor <;> rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩)
  · right; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · right; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

def d_aa (a b : E) : d a a b = 0 := by unfold d; ring
def d_ab (a b : E) : d a b b = 0 := by unfold d; ring
def d_ba (a b : E) : d a b a = 0 := by unfold d; ring
def W_aa (a p q : E) : W a a p q = 0 := by
  unfold W; apply b2_f; rw [d_aa]; unfold S4; simp
def X_aa (a p q : E) : X a a p q = 0 := by
  unfold X; apply b2_f; rw [d_aa]; unfold S5; simp
def W_pp (a b p : E) : W a b p p = 0 := by
  unfold W; apply b2_f; rw [d_ab]; unfold S4; simp
def X_pp (a b p : E) : X a b p p = 0 := by
  unfold X; apply b2_f; rw [d_ab]; unfold S5; simp

noncomputable def co (a b c p : E) : Fin 3 → ℝ :=
  ![d p b c / d a b c, d a p c / d a b c, d a b p / d a b c]
noncomputable def co4 (a b c p : E) : Fin 4 → ℝ :=
  ![d p b c / d a b c, d a p c / d a b c, d a b p / d a b c,
    1 - d p b c / d a b c - d a p c / d a b c - d a b p / d a b c]
noncomputable def J (a b c p : E) : ZMod 2 := b2 (∀ i, 0 < co a b c p i)
noncomputable def K (a b c p : E) : ZMod 2 := b2 (∀ i, 0 < co4 a b c p i)

def J_deg (a b c p : E) (h : d a b c = 0) : J a b c p = 0 := by
  apply b2_f; intro H; have := H 0; simp [co, h] at this
def K_deg (a b c p : E) (h : d a b c = 0) : K a b c p = 0 := by
  apply b2_f; intro H; have := H 0; simp [co4, h] at this

def S4_scale {k : ℝ} (hk : k ≠ 0) (x y z w : ℝ) :
    S4 (k * x) (k * y) (k * z) (k * w) ↔ S4 x y z w := by
  unfold S4
  rcases lt_or_gt_of_ne hk with h | h
  · simp only [h, mul_neg_iff, mul_pos_iff, not_lt_of_gt h, false_and, true_and, false_or]
    tauto
  · simp only [mul_pos_iff_of_pos_left, h, mul_neg_iff, not_lt_of_gt h, false_and, true_and, or_false]
def S5_scale {k : ℝ} (hk : k ≠ 0) (x y z w v : ℝ) :
    S5 (k * x) (k * y) (k * z) (k * w) (k * v) ↔ S5 x y z w v := by
  unfold S5
  rcases lt_or_gt_of_ne hk with h | h
  · simp only [h, mul_neg_iff, mul_pos_iff, not_lt_of_gt h, false_and, true_and, false_or]
    tauto
  · simp only [mul_pos_iff_of_pos_left, h, mul_neg_iff, not_lt_of_gt h, false_and, true_and, or_false]

structure TG (a b c p q : E) : Prop where
  abc : d a b c ≠ 0
  pbc : d p b c ≠ 0
  apc : d a p c ≠ 0
  abp : d a b p ≠ 0
  qbc : d q b c ≠ 0
  aqc : d a q c ≠ 0
  abq : d a b q ≠ 0
  apq : d a p q ≠ 0
  bpq : d b p q ≠ 0
  cpq : d c p q ≠ 0

def minors (a b c p q : E) (h : d a b c ≠ 0) :
    (d c p q = d a b c * (co a b c p 0 * co a b c q 1 - co a b c p 1 * co a b c q 0)) ∧
    (d b p q = d a b c * (co a b c p 2 * co a b c q 0 - co a b c p 0 * co a b c q 2)) ∧
    (d a p q = d a b c * (co a b c p 1 * co a b c q 2 - co a b c p 2 * co a b c q 1)) ∧
    (d p b c = d a b c * co a b c p 0) ∧ (d a p c = d a b c * co a b c p 1) ∧
    (d a b p = d a b c * co a b c p 2) := by
  simp only [co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; unfold d; ring
  · field_simp; unfold d; ring
  · field_simp; unfold d; ring
  · field_simp
  · field_simp
  · field_simp

def TG.facts {a b c p q : E} (h : TG a b c p q) :
    (∀ i, co a b c p i ≠ 0) ∧ (∀ i, co a b c q i ≠ 0) ∧
    ∀ i j, i ≠ j → co a b c p i * co a b c q j - co a b c p j * co a b c q i ≠ 0 := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := minors a b c p q h.abc
  obtain ⟨-, -, -, n4, n5, n6⟩ := minors a b c q q h.abc
  have := h.abc; have a1 := h.pbc; have a2 := h.apc; have a3 := h.abp
  have b1 := h.qbc; have b2 := h.aqc; have b3 := h.abq
  have c1 := h.apq; have c2 := h.bpq; have c3 := h.cpq
  rw [m1] at c3; rw [m2] at c2; rw [m3] at c1; rw [m4] at a1; rw [m5] at a2; rw [m6] at a3
  rw [n4] at b1; rw [n5] at b2; rw [n6] at b3
  replace c1 := right_ne_zero_of_mul c1
  replace c2 := right_ne_zero_of_mul c2
  replace c3 := right_ne_zero_of_mul c3
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [right_ne_zero_of_mul a1, right_ne_zero_of_mul a2, right_ne_zero_of_mul a3]
  · intro i; fin_cases i
    exacts [right_ne_zero_of_mul b1, right_ne_zero_of_mul b2, right_ne_zero_of_mul b3]
  · intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, c3, sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 c2)), sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 c3)), absurd rfl hij, c1, c2, sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 c1)), absurd rfl hij]

def H3_0 (p q : Fin 3 → ℝ) : H p q 0 ↔ S4 (p 0 * q 1 - p 1 * q 0) (-(p 2 * q 0 - p 0 * q 2)) (-q 0) (p 0) := by
  unfold H S4
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · left
      have c1 := c 1 (by decide)
      have c2 := c 2 (by decide)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · right
      have c1 := c 1 (by decide)
      have c2 := c 2 (by decide)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · refine Or.inl ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
    · refine Or.inr ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
def H3_1 (p q : Fin 3 → ℝ) : H p q 1 ↔ S4 (p 1 * q 2 - p 2 * q 1) (-(p 0 * q 1 - p 1 * q 0)) (-q 1) (p 1) := by
  unfold H S4
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · left
      have c0 := c 0 (by decide)
      have c2 := c 2 (by decide)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · right
      have c0 := c 0 (by decide)
      have c2 := c 2 (by decide)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · refine Or.inl ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
    · refine Or.inr ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
def H3_2 (p q : Fin 3 → ℝ) : H p q 2 ↔ S4 (p 2 * q 0 - p 0 * q 2) (-(p 1 * q 2 - p 2 * q 1)) (-q 2) (p 2) := by
  unfold H S4
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · left
      have c0 := c 0 (by decide)
      have c1 := c 1 (by decide)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · right
      have c0 := c 0 (by decide)
      have c1 := c 1 (by decide)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · refine Or.inl ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
    · refine Or.inr ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
def H4_0 (p q : Fin 4 → ℝ) : H p q 0 ↔ S5 (p 0 * q 1 - p 1 * q 0) (-(p 2 * q 0 - p 0 * q 2)) (-q 0) (p 0) (p 0 * q 3 - p 3 * q 0) := by
  unfold H S5
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · left
      have c1 := c 1 (by decide)
      have c2 := c 2 (by decide)
      have c3 := c 3 (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · right
      have c1 := c 1 (by decide)
      have c2 := c 2 (by decide)
      have c3 := c 3 (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩)
    · refine Or.inl ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
    · refine Or.inr ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
def H4_1 (p q : Fin 4 → ℝ) : H p q 1 ↔ S5 (p 1 * q 2 - p 2 * q 1) (-(p 0 * q 1 - p 1 * q 0)) (-q 1) (p 1) (p 1 * q 3 - p 3 * q 1) := by
  unfold H S5
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · left
      have c0 := c 0 (by decide)
      have c2 := c 2 (by decide)
      have c3 := c 3 (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · right
      have c0 := c 0 (by decide)
      have c2 := c 2 (by decide)
      have c3 := c 3 (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩)
    · refine Or.inl ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
    · refine Or.inr ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
def H4_2 (p q : Fin 4 → ℝ) : H p q 2 ↔ S5 (p 2 * q 0 - p 0 * q 2) (-(p 1 * q 2 - p 2 * q 1)) (-q 2) (p 2) (p 2 * q 3 - p 3 * q 2) := by
  unfold H S5
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · left
      have c0 := c 0 (by decide)
      have c1 := c 1 (by decide)
      have c3 := c 3 (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · right
      have c0 := c 0 (by decide)
      have c1 := c 1 (by decide)
      have c3 := c 3 (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩)
    · refine Or.inl ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith
    · refine Or.inr ⟨by linarith, by linarith, fun j hj => ?_⟩
      fin_cases j <;> simp at hj ⊢ <;> linarith

def triW {a b c p q : E} (h : TG a b c p q) :
    W a b p q + W b c p q + W c a p q = J a b c p + J a b c q := by
  obtain ⟨f1, f2, f3⟩ := h.facts
  unfold J
  rw [← interval _ _ f1 f2 f3, Fin.sum_univ_three]
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := minors a b c p q h.abc
  obtain ⟨-, -, -, n4, n5, n6⟩ := minors a b c q q h.abc
  have e1 : d b c q = d q b c := by unfold d; ring
  have e2 : d b c p = d p b c := by unfold d; ring
  have e3 : d c a q = d a q c := by unfold d; ring
  have e4 : d c a p = d a p c := by unfold d; ring
  have k0 : W b c p q = b2 (H (co a b c p) (co a b c q) 0) := by
    unfold W; apply b2_c
    rw [e1, e2, m1, m2, m4, n4]
    simp only [← mul_neg, S4_scale h.abc]
    generalize co a b c p = p', co a b c q = q'
    exact (H3_0 p' q').symm
  have k1 : W c a p q = b2 (H (co a b c p) (co a b c q) 1) := by
    unfold W; apply b2_c
    rw [e3, e4, m1, m3, m5, n5]
    simp only [← mul_neg, S4_scale h.abc]
    generalize co a b c p = p', co a b c q = q'
    exact (H3_1 p' q').symm
  have k2 : W a b p q = b2 (H (co a b c p) (co a b c q) 2) := by
    unfold W; apply b2_c
    rw [m2, m3, m6, n6]
    simp only [← mul_neg, S4_scale h.abc]
    generalize co a b c p = p', co a b c q = q'
    exact (H3_2 p' q').symm
  rw [k0, k1, k2]; ring

def co4_rel (a b c p : E) : co4 a b c p 0 = co a b c p 0 ∧ co4 a b c p 1 = co a b c p 1 ∧
    co4 a b c p 2 = co a b c p 2 ∧
    co4 a b c p 3 = 1 - co a b c p 0 - co a b c p 1 - co a b c p 2 := by
  simp [co4, co]

structure TG4 (a b c p q : E) : Prop extends TG a b c p q where
  abcp : D4 a b c p ≠ 0
  abcq : D4 a b c q ≠ 0
  abpq : D4 a b p q ≠ 0
  bcpq : D4 b c p q ≠ 0
  capq : D4 c a p q ≠ 0

def minors4 (a b c p q : E) (h : d a b c ≠ 0) :
    D4 a b c p = - (d a b c * co4 a b c p 3) ∧
    D4 a b p q * (-1) = d a b c * (co4 a b c p 2 * co4 a b c q 3 - co4 a b c p 3 * co4 a b c q 2) ∧
    D4 b c p q * (-1) = d a b c * (co4 a b c p 0 * co4 a b c q 3 - co4 a b c p 3 * co4 a b c q 0) ∧
    D4 c a p q * (-1) = d a b c * (co4 a b c p 1 * co4 a b c q 3 - co4 a b c p 3 * co4 a b c q 1) := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := minors a b c p q h
  obtain ⟨-, -, -, n4, n5, n6⟩ := minors a b c q q h
  obtain ⟨p0, p1, p2, p3⟩ := co4_rel a b c p
  obtain ⟨q0, q1, q2, q3⟩ := co4_rel a b c q
  have e1 : d b c q = d q b c := by unfold d; ring
  have e2 : d b c p = d p b c := by unfold d; ring
  have e3 : d c a q = d a q c := by unfold d; ring
  have e4 : d c a p = d a p c := by unfold d; ring
  have e5 : d a c p = - d a p c := by unfold d; ring
  unfold D4
  rw [e1, e2, e3, e4, e5, m1, m2, m3, m4, m5, m6, n4, n5, n6, p0, p1, p2, p3, q0, q1, q2, q3]
  generalize co a b c p = p', co a b c q = q', d a b c = D
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

def TG4.facts {a b c p q : E} (h : TG4 a b c p q) :
    (∀ i, co4 a b c p i ≠ 0) ∧ (∀ i, co4 a b c q i ≠ 0) ∧
    ∀ i j, i ≠ j → co4 a b c p i * co4 a b c q j - co4 a b c p j * co4 a b c q i ≠ 0 := by
  obtain ⟨f1, f2, f3⟩ := h.toTG.facts
  obtain ⟨m1, m2, m3, m4⟩ := minors4 a b c p q h.abc
  obtain ⟨n1, -⟩ := minors4 a b c q q h.abc
  have a1 := h.abcp; have a2 := h.abcq
  have b1 := mul_ne_zero h.abpq (by norm_num : (-1:ℝ) ≠ 0)
  have b2 := mul_ne_zero h.bcpq (by norm_num : (-1:ℝ) ≠ 0)
  have b3 := mul_ne_zero h.capq (by norm_num : (-1:ℝ) ≠ 0)
  rw [m1] at a1; rw [n1] at a2; rw [m2] at b1; rw [m3] at b2; rw [m4] at b3
  replace a1 := right_ne_zero_of_mul (neg_ne_zero.1 a1)
  replace a2 := right_ne_zero_of_mul (neg_ne_zero.1 a2)
  replace b1 := right_ne_zero_of_mul b1
  replace b2 := right_ne_zero_of_mul b2
  replace b3 := right_ne_zero_of_mul b3
  obtain ⟨p0, p1, p2, -⟩ := co4_rel a b c p
  obtain ⟨q0, q1, q2, -⟩ := co4_rel a b c q
  have g01 := f3 0 1 (by decide); have g02 := f3 0 2 (by decide); have g12 := f3 1 2 (by decide)
  rw [← p0, ← q0, ← p1, ← q1] at g01
  rw [← p0, ← q0, ← p2, ← q2] at g02
  rw [← p1, ← q1, ← p2, ← q2] at g12
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [f1 0, f1 1, f1 2, a1]
  · intro i; fin_cases i
    exacts [f2 0, f2 1, f2 2, a2]
  · intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, g01, g02, b2, sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 g01)), absurd rfl hij, g12, b3, sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 g02)), sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 g12)), absurd rfl hij, b1, sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 b2)), sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 b3)), sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 b1)), absurd rfl hij]

def triX {a b c p q : E} (h : TG4 a b c p q) :
    X a b p q + X b c p q + X c a p q + b2 (H (co4 a b c p) (co4 a b c q) 3)
      = K a b c p + K a b c q := by
  obtain ⟨f1, f2, f3⟩ := h.facts
  unfold K
  rw [← interval _ _ f1 f2 f3, Fin.sum_univ_four]
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := minors a b c p q h.abc
  obtain ⟨-, -, -, n4, n5, n6⟩ := minors a b c q q h.abc
  obtain ⟨-, r2, r3, r4⟩ := minors4 a b c p q h.abc
  obtain ⟨p0, p1, p2, -⟩ := co4_rel a b c p
  obtain ⟨q0, q1, q2, -⟩ := co4_rel a b c q
  rw [← p0, ← p1, ← q0, ← q1] at m1
  rw [← p0, ← p2, ← q0, ← q2] at m2
  rw [← p1, ← p2, ← q1, ← q2] at m3
  rw [← p0] at m4
  rw [← p1] at m5
  rw [← p2] at m6
  rw [← q0] at n4
  rw [← q1] at n5
  rw [← q2] at n6
  have e1 : d b c q = d q b c := by unfold d; ring
  have e2 : d b c p = d p b c := by unfold d; ring
  have e3 : d c a q = d a q c := by unfold d; ring
  have e4 : d c a p = d a p c := by unfold d; ring
  have k0 : X b c p q = b2 (H (co4 a b c p) (co4 a b c q) 0) := by
    unfold X; apply b2_c
    rw [e1, e2, m1, m2, m4, n4, r3]
    simp only [← mul_neg, S5_scale h.abc]
    generalize co4 a b c p = p', co4 a b c q = q'
    exact (H4_0 p' q').symm
  have k1 : X c a p q = b2 (H (co4 a b c p) (co4 a b c q) 1) := by
    unfold X; apply b2_c
    rw [e3, e4, m1, m3, m5, n5, r4]
    simp only [← mul_neg, S5_scale h.abc]
    generalize co4 a b c p = p', co4 a b c q = q'
    exact (H4_1 p' q').symm
  have k2 : X a b p q = b2 (H (co4 a b c p) (co4 a b c q) 2) := by
    unfold X; apply b2_c
    rw [m2, m3, m6, n6, r2]
    simp only [← mul_neg, S5_scale h.abc]
    generalize co4 a b c p = p', co4 a b c q = q'
    exact (H4_2 p' q').symm
  rw [k0, k1, k2]; ring

def hit_close {a b c p q : E} (h : d a b c ≠ 0) (hH : H (co4 a b c p) (co4 a b c q) 3) {r : ℝ}
    (h1 : dist b a < r) (h2 : dist c a < r) (h3 : dist q p < r) : dist a p < 2 * r := by
  obtain ⟨p0, p1, p2, p3⟩ := co4_rel a b c p
  obtain ⟨q0, q1, q2, q3⟩ := co4_rel a b c q
  have rep : ∀ x : E, x = co a b c x 0 • a + co a b c x 1 • b + co a b c x 2 • c := by
    intro x
    ext i
    simp only [co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    unfold d
    fin_cases i <;> simp <;> ring
  have hp := rep p
  have hq := rep q
  rw [← p0, ← p1, ← p2] at hp
  rw [← q0, ← q1, ← q2] at hq
  rw [← p0, ← p1, ← p2] at p3
  rw [← q0, ← q1, ← q2] at q3
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg h1
  generalize co4 a b c p = p', co4 a b c q = q' at *
  have key : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1 - s) * p' 3 + s * q' 3 = 0 ∧ ∀ i : Fin 4, i ≠ 3 → 0 < (1 - s) * p' i + s * q' i := by
    have hh : p' 3 * q' 3 < 0 := by
      rcases hH with ⟨x, y, _⟩ | ⟨x, y, _⟩
      · exact mul_neg_of_pos_of_neg y x
      · exact mul_neg_of_neg_of_pos x y
    refine ⟨p' 3 / (p' 3 - q' 3), ?_, ?_, ?_, ?_⟩
    · rcases hH with ⟨x, y, _⟩ | ⟨x, y, _⟩
      · exact div_pos y (by linarith)
      · exact div_pos_of_neg_of_neg x (by linarith)
    · rcases hH with ⟨x, y, _⟩ | ⟨x, y, _⟩
      · rw [div_lt_one (by linarith)]; linarith
      · rw [div_lt_one_of_neg (by linarith)]; linarith
    · have : p' 3 - q' 3 ≠ 0 := by intro h; have : p' 3 = q' 3 := by linarith
                                   rw [this] at hh; nlinarith [mul_self_nonneg (q' 3)]
      field_simp; ring
    · intro i hi
      have : (1 - p' 3 / (p' 3 - q' 3)) * p' i + p' 3 / (p' 3 - q' 3) * q' i =
          (p' 3 * q' i - p' i * q' 3) / (p' 3 - q' 3) := by
        have : p' 3 - q' 3 ≠ 0 := by intro h; have : p' 3 = q' 3 := by linarith
                                     rw [this] at hh; nlinarith [mul_self_nonneg (q' 3)]
        field_simp; ring
      rw [this]
      rcases hH with ⟨x, y, z⟩ | ⟨x, y, z⟩
      · exact div_pos (z i hi) (by linarith)
      · exact div_pos_of_neg_of_neg (z i hi) (by linarith)
  obtain ⟨s, s0, s1, sz, hs⟩ := key
  have w0 := hs 0 (by decide)
  have w1 := hs 1 (by decide)
  have w2 := hs 2 (by decide)
  set z : E := (1 - s) • p + s • q with hz
  have z1 : z = ((1 - s) * p' 0 + s * q' 0) • a + ((1 - s) * p' 1 + s * q' 1) • b +
      ((1 - s) * p' 2 + s * q' 2) • c := by
    rw [hz, hp, hq]; module
  have hsum : ((1 - s) * p' 0 + s * q' 0) + ((1 - s) * p' 1 + s * q' 1) +
      ((1 - s) * p' 2 + s * q' 2) = 1 := by
    have : (1 - s) * (p' 0 + p' 1 + p' 2 + p' 3) + s * (q' 0 + q' 1 + q' 2 + q' 3) = 1 := by
      rw [p3, q3]; ring
    linarith
  have hb1 : dist z p < r := by
    have : z - p = s • (q - p) := by rw [hz]; module
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg s0.le, ← dist_eq_norm]
    nlinarith [dist_nonneg (x := q) (y := p)]
  have hb2 : dist z a < r := by
    generalize (1 - s) * p' 0 + s * q' 0 = u at *
    generalize (1 - s) * p' 1 + s * q' 1 = v at *
    generalize (1 - s) * p' 2 + s * q' 2 = w at *
    have : z - a = v • (b - a) + w • (c - a) := by
      have hu : u = 1 - v - w := by linarith
      rw [z1, hu]; module
    rw [dist_eq_norm, this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg w1.le, Real.norm_of_nonneg w2.le,
      ← dist_eq_norm, ← dist_eq_norm]
    nlinarith
  have := dist_triangle_left a p z
  linarith

noncomputable def sg (x : ℝ) : Bool := @decide (0 < x) (Classical.propDecidable _)
def bz (b : Bool) : ZMod 2 := if b then 1 else 0
def bz_add (a b : Bool) : bz a + bz b = bz (xor a b) := by revert a b; decide
def eqb (x y z w : Bool) : Bool := (x == y) && (y == z) && (z == w)
def eq4 (x y z w : Bool) : ZMod 2 := bz (eqb x y z w)
def sg_t {x : ℝ} : sg x = true ↔ 0 < x := by unfold sg; simp
def sg_f {x : ℝ} (h : x ≠ 0) : sg x = false ↔ x < 0 := by
  unfold sg; simp; exact ⟨fun h' => lt_of_le_of_ne h' h, fun h => h.le⟩
def sg_neg {x : ℝ} (h : x ≠ 0) : sg (-x) = !(sg x) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [(sg_f h).2 h', sg_t.2 (by linarith)]; rfl
  · rw [sg_t.2 h', (sg_f (neg_ne_zero.2 h)).2 (by linarith)]; rfl
def sg_mul {x y : ℝ} (h : x ≠ 0) (h' : y ≠ 0) : sg (x * y) = (sg x == sg y) := by
  rcases lt_or_gt_of_ne h with a | a <;> rcases lt_or_gt_of_ne h' with b | b
  · rw [(sg_f h).2 a, (sg_f h').2 b, sg_t.2 (mul_pos_of_neg_of_neg a b)]; rfl
  · rw [(sg_f h).2 a, sg_t.2 b, (sg_f (mul_ne_zero h h')).2 (mul_neg_of_neg_of_pos a b)]; rfl
  · rw [sg_t.2 a, (sg_f h').2 b, (sg_f (mul_ne_zero h h')).2 (mul_neg_of_pos_of_neg a b)]; rfl
  · rw [sg_t.2 a, sg_t.2 b, sg_t.2 (mul_pos a b)]; rfl
def S4_sg {x y z w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    b2 (S4 x y z w) = eq4 (sg x) (sg y) (sg z) (sg w) := by
  by_cases h : sg x = sg y ∧ sg y = sg z ∧ sg z = sg w
  · obtain ⟨h1, h2, h3⟩ := h
    have : eq4 (sg x) (sg y) (sg z) (sg w) = 1 := by simp [eq4, eqb, bz, h1, h2, h3]
    rw [this]; apply b2_t
    rcases lt_or_gt_of_ne hx with a | a
    · right
      rw [(sg_f hx).2 a] at h1; rw [← h1] at h2; rw [← h2] at h3
      exact ⟨a, (sg_f hy).1 h1.symm, (sg_f hz).1 h2.symm, (sg_f hw).1 h3.symm⟩
    · left
      rw [sg_t.2 a] at h1; rw [← h1] at h2; rw [← h2] at h3
      exact ⟨a, sg_t.1 h1.symm, sg_t.1 h2.symm, sg_t.1 h3.symm⟩
  · have : eq4 (sg x) (sg y) (sg z) (sg w) = 0 := by
      simp only [eq4, bz, eqb, Bool.and_eq_true, beq_iff_eq]; rw [if_neg]; rintro ⟨⟨a, b⟩, c⟩; exact h ⟨a, b, c⟩
    rw [this]; apply b2_f
    rintro (⟨a, b, c, e⟩ | ⟨a, b, c, e⟩)
    · rw [sg_t.2 a, sg_t.2 b, sg_t.2 c, sg_t.2 e] at h; simp at h
    · rw [(sg_f hx).2 a, (sg_f hy).2 b, (sg_f hz).2 c, (sg_f hw).2 e] at h; simp at h
def sg_rel3 {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x + y + z = 0) :
    ¬ (sg x = sg y ∧ sg y = sg z) := by
  rintro ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hx with a | a
  · rw [(sg_f hx).2 a] at h1; rw [← h1] at h2
    linarith [(sg_f hy).1 h1.symm, (sg_f hz).1 h2.symm]
  · rw [sg_t.2 a] at h1; rw [← h1] at h2
    linarith [sg_t.1 h1.symm, sg_t.1 h2.symm]

def k5b : ∀ sabc spbc sapc sabp sqbc saqc sabq sapq sbpq scpq : Bool, ((!(((spbc == sapq) == (sapc == sbpq)) && ((sapc == sbpq) == (sabp == scpq)))) && (!(((sqbc == sapq) == (saqc == sbpq)) && ((saqc == sbpq) == (sabq == scpq)))) && (!(((sabc == scpq) == (sapc == sqbc)) && ((sapc == sqbc) == !(spbc == saqc)))) && (!(((sabc == sbpq) == (spbc == sabq)) && ((spbc == sabq) == !(sabp == sqbc)))) && (!(((sabc == sapq) == (sabp == saqc)) && ((sabp == saqc) == !(sapc == sabq))))) = true →
    (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (eqb (spbc) (sapc) (!sabp) (sabc)) (eqb (sqbc) (saqc) (!sabq) (sabc))) (eqb (sbpq) (!sapq) (!sabq) (sabp))) (eqb (!spbc) (!sabp) (sapc) (!sabc))) (eqb (!sqbc) (!sabq) (saqc) (!sabc))) (eqb (scpq) (!sapq) (saqc) (!sapc))) (eqb (spbc) (!sabc) (!sapc) (!sabp))) (eqb (!sbpq) (!sabq) (!sapq) (!sabp))) (eqb (!scpq) (saqc) (!sapq) (sapc))) (eqb (sqbc) (!sabc) (!saqc) (!sabq))) (eqb (sbpq) (!sabp) (sapq) (!sabq))) (eqb (scpq) (sapc) (sapq) (saqc))) (eqb (scpq) (!sbpq) (!sqbc) (spbc))) (eqb (!scpq) (!sqbc) (!sbpq) (!spbc))) (eqb (scpq) (!spbc) (sbpq) (!sqbc))) = true := by
  intro sabc spbc sapc
  cases sabc <;> cases spbc <;> cases sapc <;> decide +kernel

def k5bool (sabc spbc sapc sabp sqbc saqc sabq sapq sbpq scpq : Bool) (H0 : ¬ ((spbc == sapq) = (sapc == sbpq) ∧ (sapc == sbpq) = (sabp == scpq))) (H1 : ¬ ((sqbc == sapq) = (saqc == sbpq) ∧ (saqc == sbpq) = (sabq == scpq))) (H2 : ¬ ((sabc == scpq) = (sapc == sqbc) ∧ (sapc == sqbc) = !(spbc == saqc))) (H3 : ¬ ((sabc == sbpq) = (spbc == sabq) ∧ (spbc == sabq) = !(sabp == sqbc))) (H4 : ¬ ((sabc == sapq) = (sabp == saqc) ∧ (sabp == saqc) = !(sapc == sabq))) :
    eq4 (spbc) (sapc) (!sabp) (sabc) + eq4 (sqbc) (saqc) (!sabq) (sabc) + eq4 (sbpq) (!sapq) (!sabq) (sabp) + eq4 (!spbc) (!sabp) (sapc) (!sabc) + eq4 (!sqbc) (!sabq) (saqc) (!sabc) + eq4 (scpq) (!sapq) (saqc) (!sapc) + eq4 (spbc) (!sabc) (!sapc) (!sabp) + eq4 (!sbpq) (!sabq) (!sapq) (!sabp) + eq4 (!scpq) (saqc) (!sapq) (sapc) + eq4 (sqbc) (!sabc) (!saqc) (!sabq) + eq4 (sbpq) (!sabp) (sapq) (!sabq) + eq4 (scpq) (sapc) (sapq) (saqc) + eq4 (scpq) (!sbpq) (!sqbc) (spbc) + eq4 (!scpq) (!sqbc) (!sbpq) (!spbc) + eq4 (scpq) (!spbc) (sbpq) (!sqbc) = 1 := by
  simp only [eq4, bz_add]
  rw [k5b sabc spbc sapc sabp sqbc saqc sabq sapq sbpq scpq]; · rfl
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> rw [← not_and_or] <;> assumption

def W_sg {a b p q : E} {x y z w : ℝ} (h1 : d b p q = x) (h2 : -d a p q = y) (h3 : -d a b q = z)
    (h4 : d a b p = w) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    W a b p q = eq4 (sg x) (sg y) (sg z) (sg w) := by
  subst h1 h2 h3 h4; exact S4_sg hx hy hz hw

def k5 {a b c p q : E} (habc : d a b c ≠ 0) (hpbc : d p b c ≠ 0) (hapc : d a p c ≠ 0) (habp : d a b p ≠ 0) (hqbc : d q b c ≠ 0) (haqc : d a q c ≠ 0) (habq : d a b q ≠ 0) (hapq : d a p q ≠ 0) (hbpq : d b p q ≠ 0) (hcpq : d c p q ≠ 0) :
    W a b c p + W a b c q + W a b p q + W a c b p + W a c b q + W a c p q + W a p b c + W a p b q + W a p c q + W a q b c + W a q b p + W a q c p + W b c p q + W b p c q + W b q c p = 1 := by
  have nabc := neg_ne_zero.2 habc
  have npbc := neg_ne_zero.2 hpbc
  have napc := neg_ne_zero.2 hapc
  have nabp := neg_ne_zero.2 habp
  have nqbc := neg_ne_zero.2 hqbc
  have naqc := neg_ne_zero.2 haqc
  have nabq := neg_ne_zero.2 habq
  have napq := neg_ne_zero.2 hapq
  have nbpq := neg_ne_zero.2 hbpq
  have ncpq := neg_ne_zero.2 hcpq
  have zbcp0 : d b c p = d p b c := by unfold d; ring
  have zacp1 : -d a c p = d a p c := by unfold d; ring
  have zabp1 : -d a b p = -d a b p := by rfl
  have zabc0 : d a b c = d a b c := by rfl
  have zbcq0 : d b c q = d q b c := by unfold d; ring
  have zacq1 : -d a c q = d a q c := by unfold d; ring
  have zabq1 : -d a b q = -d a b q := by rfl
  have zbpq0 : d b p q = d b p q := by rfl
  have zapq1 : -d a p q = -d a p q := by rfl
  have zabp0 : d a b p = d a b p := by rfl
  have zcbp0 : d c b p = -d p b c := by unfold d; ring
  have zacb0 : d a c b = -d a b c := by unfold d; ring
  have zcbq0 : d c b q = -d q b c := by unfold d; ring
  have zcpq0 : d c p q = d c p q := by rfl
  have zacp0 : d a c p = -d a p c := by unfold d; ring
  have zpbc0 : d p b c = d p b c := by rfl
  have zabc1 : -d a b c = -d a b c := by rfl
  have zapc1 : -d a p c = -d a p c := by rfl
  have zapb0 : d a p b = -d a b p := by unfold d; ring
  have zpbq0 : d p b q = -d b p q := by unfold d; ring
  have zpcq0 : d p c q = -d c p q := by unfold d; ring
  have zapc0 : d a p c = d a p c := by rfl
  have zqbc0 : d q b c = d q b c := by rfl
  have zaqc1 : -d a q c = -d a q c := by rfl
  have zaqb0 : d a q b = -d a b q := by unfold d; ring
  have zqbp0 : d q b p = d b p q := by unfold d; ring
  have zaqp1 : -d a q p = d a p q := by unfold d; ring
  have zqcp0 : d q c p = d c p q := by unfold d; ring
  have zaqc0 : d a q c = d a q c := by rfl
  have zbpq1 : -d b p q = -d b p q := by rfl
  have zbcq1 : -d b c q = -d q b c := by unfold d; ring
  have zbpc0 : d b p c = -d p b c := by unfold d; ring
  have zbcp1 : -d b c p = -d p b c := by unfold d; ring
  have zbqp1 : -d b q p = d b p q := by unfold d; ring
  have zbqc0 : d b q c = -d q b c := by unfold d; ring
  rw [W_sg zbcp0 zacp1 zabp1 zabc0 hpbc hapc nabp habc,
    W_sg zbcq0 zacq1 zabq1 zabc0 hqbc haqc nabq habc,
    W_sg zbpq0 zapq1 zabq1 zabp0 hbpq napq nabq habp,
    W_sg zcbp0 zabp1 zacp1 zacb0 npbc nabp hapc nabc,
    W_sg zcbq0 zabq1 zacq1 zacb0 nqbc nabq haqc nabc,
    W_sg zcpq0 zapq1 zacq1 zacp0 hcpq napq haqc napc,
    W_sg zpbc0 zabc1 zapc1 zapb0 hpbc nabc napc nabp,
    W_sg zpbq0 zabq1 zapq1 zapb0 nbpq nabq napq nabp,
    W_sg zpcq0 zacq1 zapq1 zapc0 ncpq haqc napq hapc,
    W_sg zqbc0 zabc1 zaqc1 zaqb0 hqbc nabc naqc nabq,
    W_sg zqbp0 zabp1 zaqp1 zaqb0 hbpq nabp hapq nabq,
    W_sg zqcp0 zacp1 zaqp1 zaqc0 hcpq hapc hapq haqc,
    W_sg zcpq0 zbpq1 zbcq1 zbcp0 hcpq nbpq nqbc hpbc,
    W_sg zpcq0 zbcq1 zbpq1 zbpc0 ncpq nqbc nbpq npbc,
    W_sg zqcp0 zbcp1 zbqp1 zbqc0 hcpq npbc hbpq nqbc]
  simp only [sg_neg habc, sg_neg hpbc, sg_neg hapc, sg_neg habp, sg_neg hqbc, sg_neg haqc, sg_neg habq, sg_neg hapq, sg_neg hbpq, sg_neg hcpq]
  apply k5bool
  · rw [← sg_mul hpbc hapq, ← sg_mul hapc hbpq, ← sg_mul habp hcpq]
    exact sg_rel3 (mul_ne_zero hpbc hapq) (mul_ne_zero hapc hbpq) (mul_ne_zero habp hcpq) (by unfold d; ring)
  · rw [← sg_mul hqbc hapq, ← sg_mul haqc hbpq, ← sg_mul habq hcpq]
    exact sg_rel3 (mul_ne_zero hqbc hapq) (mul_ne_zero haqc hbpq) (mul_ne_zero habq hcpq) (by unfold d; ring)
  · rw [← sg_mul habc hcpq, ← sg_mul hapc hqbc, ← sg_mul hpbc haqc, ← sg_neg (mul_ne_zero hpbc haqc)]
    exact sg_rel3 (mul_ne_zero habc hcpq) (mul_ne_zero hapc hqbc) (neg_ne_zero.2 (mul_ne_zero hpbc haqc)) (by unfold d; ring)
  · rw [← sg_mul habc hbpq, ← sg_mul hpbc habq, ← sg_mul habp hqbc, ← sg_neg (mul_ne_zero habp hqbc)]
    exact sg_rel3 (mul_ne_zero habc hbpq) (mul_ne_zero hpbc habq) (neg_ne_zero.2 (mul_ne_zero habp hqbc)) (by unfold d; ring)
  · rw [← sg_mul habc hapq, ← sg_mul habp haqc, ← sg_mul hapc habq, ← sg_neg (mul_ne_zero hapc habq)]
    exact sg_rel3 (mul_ne_zero habc hapq) (mul_ne_zero habp haqc) (neg_ne_zero.2 (mul_ne_zero hapc habq)) (by unfold d; ring)

def cubic_fin (c3 c2 c1 c0 : ℝ) (h : c3 ≠ 0) :
    {t : ℝ | c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 = 0}.Finite := by
  let P : Polynomial ℝ := Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
    Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  have hP : P ≠ 0 := by
    intro h0
    have := congrArg (fun Q => Polynomial.coeff Q 3) h0
    simp [P, Polynomial.coeff_X, Polynomial.coeff_C] at this
    exact h this
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
  simpa [P] using ht

def generic (S : Finset E) {δ : ℝ} (hδ : 0 < δ) : ∃ π : E → E, (∀ x ∈ S, dist (π x) x < δ) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → d (π a) (π b) (π c) ≠ 0) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a ≠ b → a ≠ c → b ≠ c → a ≠ e → b ≠ e → c ≠ e →
      D4 (π a) (π b) (π c) (π e) ≠ 0) := by
  classical
  obtain ⟨u, u0, uinj⟩ : ∃ u : E → ℝ, (∀ x, 0 < u x) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → u x ≠ u y := by
    refine ⟨fun x => if h : x ∈ S then ((S.equivFin ⟨x, h⟩ : ℕ) : ℝ) + 1 else 1, ?_, ?_⟩
    · intro x; dsimp only; split_ifs <;> positivity
    · intro x hx y hy hxy h
      simp only [hx, hy, dif_pos] at h
      apply hxy
      have h1 : ((S.equivFin ⟨x, hx⟩ : ℕ) : ℝ) = (S.equivFin ⟨y, hy⟩ : ℕ) := by linarith
      have h2 := S.equivFin.injective (Fin.ext (by exact_mod_cast h1))
      exact congrArg Subtype.val h2
  let w : E → E := fun x => !₂[u x, u x ^ 2, u x ^ 3]
  have hw : ∀ x, w x 0 = u x ∧ w x 1 = u x ^ 2 ∧ w x 2 = u x ^ 3 := fun x => by simp [w]
  let f : ℝ → E → E := fun t x => x + t • w x
  have cubd : ∀ X Y Z U V W' : E, d U V W' ≠ 0 → {t : ℝ | d (X + t • U) (Y + t • V) (Z + t • W') = 0}.Finite := by
    intro X Y Z U V W' h
    refine (cubic_fin (d U V W') (d X V W' + d U Y W' + d U V Z) (d X Y W' + d X V Z + d U Y Z) (d X Y Z) h).subset ?_
    intro t ht
    rw [Set.mem_setOf_eq, ← ht]; unfold d; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hD : ∀ a b c e : E, D4 a b c e = d (b - a) (c - a) (e - a) := by
    intro a b c e; unfold D4 d; simp only [PiLp.sub_apply]; ring
  have b3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, {t : ℝ | a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d (f t a) (f t b) (f t c) = 0}.Finite := by
    intro a ha b hb c hc
    by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · refine (cubd a b c (w a) (w b) (w c) ?_).subset fun t ht => ht.2.2.2
      have : d (w a) (w b) (w c) = u a * u b * u c * ((u b - u a) * (u c - u a) * (u c - u b)) := by
        unfold d; simp only [hw]; ring
      rw [this]
      have h1 := sub_ne_zero.2 (uinj b hb a ha h.1.symm)
      have h2 := sub_ne_zero.2 (uinj c hc a ha h.2.1.symm)
      have h3 := sub_ne_zero.2 (uinj c hc b hb h.2.2.symm)
      have := (u0 a).ne'; have := (u0 b).ne'; have := (u0 c).ne'
      positivity
    · refine Set.finite_empty.subset fun t ht => h ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have b4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, {t : ℝ | a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e ∧
      D4 (f t a) (f t b) (f t c) (f t e) = 0}.Finite := by
    intro a ha b hb c hc e he
    by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e
    · refine (cubd (b - a) (c - a) (e - a) (w b - w a) (w c - w a) (w e - w a) ?_).subset fun t ht => ?_
      · have : d (w b - w a) (w c - w a) (w e - w a) = ((u b - u a) * (u c - u a) * (u c - u b)) *
            ((u e - u a) * (u e - u b) * (u e - u c)) := by
          unfold d; simp only [PiLp.sub_apply, hw]; ring
        rw [this]
        have h1 := sub_ne_zero.2 (uinj b hb a ha h.1.symm)
        have h2 := sub_ne_zero.2 (uinj c hc a ha h.2.1.symm)
        have h3 := sub_ne_zero.2 (uinj c hc b hb h.2.2.1.symm)
        have h4 := sub_ne_zero.2 (uinj e he a ha h.2.2.2.1.symm)
        have h5 := sub_ne_zero.2 (uinj e he b hb h.2.2.2.2.1.symm)
        have h6 := sub_ne_zero.2 (uinj e he c hc h.2.2.2.2.2.symm)
        positivity
      · have e1 : ∀ x y : E, f t y - f t x = (y - x) + t • (w y - w x) := fun x y => by simp only [f]; module
        have := ht.2.2.2.2.2.2
        rw [hD, e1, e1, e1] at this
        exact this
    · refine Set.finite_empty.subset fun t ht => h ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1⟩
  have hfin3 := S.finite_toSet.biUnion fun a ha => S.finite_toSet.biUnion fun b hb =>
    S.finite_toSet.biUnion fun c hc => b3 a ha b hb c hc
  have hfin4 := S.finite_toSet.biUnion fun a ha => S.finite_toSet.biUnion fun b hb =>
    S.finite_toSet.biUnion fun c hc => S.finite_toSet.biUnion fun e he => b4 a ha b hb c hc e he
  have hM : 0 < 1 + ∑ x ∈ S, ‖w x‖ := by positivity
  obtain ⟨t, ⟨⟨t0, t1⟩, ht⟩⟩ := ((Set.Ioo_infinite (div_pos hδ hM)).diff (hfin3.union hfin4)).nonempty
  rw [Set.mem_union, not_or] at ht
  simp only [Set.mem_iUnion, not_exists] at ht
  refine ⟨f t, ?_, ?_, ?_⟩
  · intro x hx
    have : f t x - x = t • w x := by simp only [f]; module
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg t0.le]
    rw [lt_div_iff₀ hM] at t1
    refine lt_of_le_of_lt ?_ t1
    refine mul_le_mul_of_nonneg_left ?_ t0.le
    have := Finset.single_le_sum (f := fun x => ‖w x‖) (fun i _ => norm_nonneg _) hx
    linarith
  · intro a ha b hb c hc h1 h2 h3 h
    exact ht.1 a ha b hb c hc ⟨h1, h2, h3, h⟩
  · intro a ha b hb c hc e he h1 h2 h3 h4 h5 h6 h
    exact ht.2 a ha b hb c hc e he ⟨h1, h2, h3, h4, h5, h6, h⟩

structure GP (S : Finset E) (π : E → E) : Prop where
  g3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → d (π a) (π b) (π c) ≠ 0
  g4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a ≠ b → a ≠ c → b ≠ c → a ≠ e → b ≠ e → c ≠ e →
      D4 (π a) (π b) (π c) (π e) ≠ 0

def GP.tg {S : Finset E} {π : E → E} (G : GP S π) {a b c p q : E} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hp : p ∈ S) (hq : q ∈ S) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q)
    (cp : c ≠ p) (cq : c ≠ q) (ab : a ≠ b) (bc : b ≠ c) (ca : a ≠ c) (pq : p ≠ q) :
    TG4 (π a) (π b) (π c) (π p) (π q) := by
  exact ⟨⟨G.g3 _ ha _ hb _ hc ab ca bc,
    G.g3 _ hp _ hb _ hc bp.symm cp.symm bc,
    G.g3 _ ha _ hp _ hc ap ca cp.symm,
    G.g3 _ ha _ hb _ hp ab ap bp,
    G.g3 _ hq _ hb _ hc bq.symm cq.symm bc,
    G.g3 _ ha _ hq _ hc aq ca cq.symm,
    G.g3 _ ha _ hb _ hq ab aq bq,
    G.g3 _ ha _ hp _ hq ap aq pq,
    G.g3 _ hb _ hp _ hq bp bq pq,
    G.g3 _ hc _ hp _ hq cp cq pq⟩,
    G.g4 _ ha _ hb _ hc _ hp ab ca bc ap bp cp,
    G.g4 _ ha _ hb _ hc _ hq ab ca bc aq bq cq,
    G.g4 _ ha _ hb _ hp _ hq ab ap bp aq bq pq,
    G.g4 _ hb _ hc _ hp _ hq bc bp cp bq cq pq,
    G.g4 _ hc _ ha _ hp _ hq ca.symm cp ap cq aq pq⟩

def GP.W3 {S : Finset E} {π : E → E} (G : GP S π) {a b c p q : E} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hp : p ∈ S) (hq : q ∈ S) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q)
    (cp : c ≠ p) (cq : c ≠ q) :
    W (π a) (π b) (π p) (π q) + W (π b) (π c) (π p) (π q) + W (π c) (π a) (π p) (π q) =
      J (π a) (π b) (π c) (π p) + J (π a) (π b) (π c) (π q) := by
  by_cases pq : p = q
  · subst pq; simp only [W_pp, z2, add_zero]
  by_cases ab : a = b
  · subst ab; rw [J_deg _ _ _ _ (d_aa _ _), J_deg _ _ _ _ (d_aa _ _), W_aa, W_swap (π c)]; simp [z2]
  by_cases bc : b = c
  · subst bc; rw [J_deg _ _ _ _ (d_ab _ _), J_deg _ _ _ _ (d_ab _ _), W_aa, W_swap (π b)]; simp [z2]
  by_cases ca : a = c
  · subst ca; rw [J_deg _ _ _ _ (d_ba _ _), J_deg _ _ _ _ (d_ba _ _), W_aa, W_swap (π b)]; simp [z2]
  exact triW (G.tg ha hb hc hp hq ap aq bp bq cp cq ab bc ca pq).toTG

def GP.X3 {S : Finset E} {π : E → E} (G : GP S π) {a b c p q : E} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hp : p ∈ S) (hq : q ∈ S) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q)
    (cp : c ≠ p) (cq : c ≠ q) {r : ℝ} (h1 : dist (π b) (π a) < r) (h2 : dist (π c) (π a) < r)
    (h3 : dist (π q) (π p) < r) (h4 : 2 * r ≤ dist (π a) (π p)) :
    X (π a) (π b) (π p) (π q) + X (π b) (π c) (π p) (π q) + X (π c) (π a) (π p) (π q) =
      K (π a) (π b) (π c) (π p) + K (π a) (π b) (π c) (π q) := by
  by_cases pq : p = q
  · subst pq; simp only [X_pp, z2, add_zero]
  by_cases ab : a = b
  · subst ab; rw [K_deg _ _ _ _ (d_aa _ _), K_deg _ _ _ _ (d_aa _ _), X_aa, X_swap (π c)]; simp [z2]
  by_cases bc : b = c
  · subst bc; rw [K_deg _ _ _ _ (d_ab _ _), K_deg _ _ _ _ (d_ab _ _), X_aa, X_swap (π b)]; simp [z2]
  by_cases ca : a = c
  · subst ca; rw [K_deg _ _ _ _ (d_ba _ _), K_deg _ _ _ _ (d_ba _ _), X_aa, X_swap (π b)]; simp [z2]
  have T := G.tg ha hb hc hp hq ap aq bp bq cp cq ab bc ca pq
  rw [← triX T, b2_f (P := H _ _ _), add_zero]
  intro hh
  linarith [hit_close T.abc hh h1 h2 h3]

def GP.XW {S : Finset E} {π : E → E} (G : GP S π) {a b p q : E} (ha : a ∈ S) (hb : b ∈ S)
    (hp : p ∈ S) (hq : q ∈ S) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q) :
    X (π a) (π b) (π p) (π q) + X (π p) (π q) (π a) (π b) = W (π a) (π b) (π p) (π q) := by
  by_cases pq : p = q
  · subst pq; simp only [X_pp, X_aa, W_pp, add_zero]
  by_cases ab : a = b
  · subst ab; simp only [X_pp, X_aa, W_aa, add_zero]
  exact X_add _ _ _ _ (G.g4 a ha b hb p hp q hq ab ap bp aq bq pq)

def tele (h : ℕ → ZMod 2) (N : ℕ) : ∑ j ∈ range N, (h j + h (j + 1)) = h 0 + h N := by
  induction N with
  | zero => simp [z2]
  | succ N ih => rw [sum_range_succ, ih]; linear_combination z2 (h N)

def cyc_tele {k : ℕ} (h : Fin (k + 3) → ZMod 2) : ∑ i, (h i + h (i + 1)) = 0 := by
  have := Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 3))) h
  simp only [Equiv.coe_addRight] at this
  rw [sum_add_distrib, this, z2]

def dbl {k l : ℕ} (t : Fin (k + 3) → Fin (l + 3) → ZMod 2) (b : Fin (l + 3) → Fin (k + 3) → ZMod 2)
    (F : Fin (k + 3) → Fin (l + 3) → ZMod 2)
    (h : ∀ i j, t i j = (b j i + b j (i + 1)) + (F i j + F i (j + 1))) : ∑ i, ∑ j, t i j = 0 := by
  have h1 : ∀ i, ∑ j, t i j = ∑ j, (b j i + b j (i + 1)) := by
    intro i
    rw [sum_congr rfl fun j _ => h i j, sum_add_distrib, cyc_tele (F i), add_zero]
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  exact sum_eq_zero fun j _ => cyc_tele (b j)

section
variable {S : Finset E} {π : E → E}

noncomputable def Φ (π : E → E) (f : ℕ → E) (N : ℕ) (x : E) : ZMod 2 :=
  ∑ i ∈ range N, J (π (f 0)) (π (f i)) (π (f (i + 1))) (π x)

def GP.path (G : GP S π) (f : ℕ → E) (N : ℕ) (p q : E) (hf : ∀ i ≤ N, f i ∈ S)
    (hp : p ∈ S) (hq : q ∈ S) (fp : ∀ i ≤ N, f i ≠ p) (fq : ∀ i ≤ N, f i ≠ q) :
    ∑ i ∈ range N, W (π (f i)) (π (f (i + 1))) (π p) (π q) =
      W (π (f 0)) (π (f N)) (π p) (π q) + Φ π f N p + Φ π f N q := by
  have h1 : ∀ i ∈ range N, W (π (f i)) (π (f (i + 1))) (π p) (π q) =
      (W (π (f 0)) (π (f i)) (π p) (π q) + W (π (f 0)) (π (f (i + 1))) (π p) (π q)) +
      (J (π (f 0)) (π (f i)) (π (f (i + 1))) (π p) + J (π (f 0)) (π (f i)) (π (f (i + 1))) (π q)) := by
    intro i hi
    have hi : i < N := mem_range.1 hi
    rw [← G.W3 (hf 0 (by omega)) (hf i (by omega)) (hf (i+1) (by omega)) hp hq (fp 0 (by omega)) (fq 0 (by omega))
      (fp i (by omega)) (fq i (by omega)) (fp (i+1) (by omega)) (fq (i+1) (by omega)),
      W_swap (π (f (i+1))) (π (f 0))]
    linear_combination -z2 (W (π (f 0)) (π (f i)) (π p) (π q)) - z2 (W (π (f 0)) (π (f (i + 1))) (π p) (π q))
  rw [sum_congr rfl h1, sum_add_distrib, tele (fun i => W (π (f 0)) (π (f i)) (π p) (π q)), sum_add_distrib, W_aa]
  unfold Φ; ring

noncomputable def LX (π : E → E) (f g : ℕ → E) (N : ℕ) : ZMod 2 :=
  ∑ i ∈ range N, ∑ j ∈ range N, X (π (f i)) (π (f (i + 1))) (π (g j)) (π (g (j + 1)))

def GP.LX2 (G : GP S π) (f g : ℕ → E) (N : ℕ) (hf : ∀ i ≤ N, f i ∈ S) (hg : ∀ i ≤ N, g i ∈ S)
    (hfg : ∀ i ≤ N, ∀ j ≤ N, f i ≠ g j) :
    LX π f g N + LX π g f N = W (π (f 0)) (π (f N)) (π (g 0)) (π (g N)) +
      Φ π f N (g 0) + Φ π f N (g N) + Φ π g N (f 0) + Φ π g N (f N) := by
  have h1 : LX π f g N + LX π g f N =
      ∑ j ∈ range N, ∑ i ∈ range N, W (π (f i)) (π (f (i + 1))) (π (g j)) (π (g (j + 1))) := by
    unfold LX
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi : i < N := mem_range.1 hi
    have hj : j < N := mem_range.1 hj
    exact G.XW (hf _ (by omega)) (hf _ (by omega)) (hg _ (by omega)) (hg _ (by omega))
      (hfg _ (by omega) _ (by omega)) (hfg _ (by omega) _ (by omega)) (hfg _ (by omega) _ (by omega))
      (hfg _ (by omega) _ (by omega))
  rw [h1]
  have h2 : ∀ j ∈ range N, ∑ i ∈ range N, W (π (f i)) (π (f (i + 1))) (π (g j)) (π (g (j + 1))) =
      W (π (g j)) (π (g (j + 1))) (π (f 0)) (π (f N)) + (Φ π f N (g j) + Φ π f N (g (j + 1))) := by
    intro j hj
    have hj : j < N := mem_range.1 hj
    rw [G.path f N _ _ hf (hg j (by omega)) (hg (j+1) (by omega)) (fun i hi => hfg i hi _ (by omega))
      (fun i hi => hfg i hi _ (by omega)), W_symm]
    ring
  rw [sum_congr rfl h2, sum_add_distrib, tele (fun j => Φ π f N (g j)), G.path g N _ _ hg
    (hf 0 (by omega)) (hf N le_rfl) (fun i hi => (hfg _ (by omega) i hi).symm)
    (fun i hi => (hfg _ (by omega) i hi).symm), W_symm]
  ring

/-- sampled spatial complete graph -/
structure Sys (S : Finset E) (n N : ℕ) (V : Fin n → E) (ep : Fin n → Fin n → ℕ → E) : Prop where
  mem : ∀ u v i, i ≤ N → ep u v i ∈ S
  symm : ∀ u v, ep u v = ep v u
  ends : ∀ u v, u ≠ v → (ep u v 0 = V u ∧ ep u v N = V v) ∨ (ep u v 0 = V v ∧ ep u v N = V u)
  disj : ∀ u v w z, u ≠ v → w ≠ z → u ≠ w → u ≠ z → v ≠ w → v ≠ z → ∀ i ≤ N, ∀ j ≤ N, ep u v i ≠ ep w z j

variable {n N : ℕ} {V : Fin n → E} {ep : Fin n → Fin n → ℕ → E}

noncomputable def lk (π : E → E) (ep : Fin n → Fin n → ℕ → E) (N : ℕ) (u v w z : Fin n) : ZMod 2 :=
  LX π (ep u v) (ep w z) N

def Sys.lk2 (Y : Sys S n N V ep) (G : GP S π) (u v w z : Fin n) (uv : u ≠ v) (wz : w ≠ z) (uw : u ≠ w)
    (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z) :
    lk π ep N u v w z + lk π ep N w z u v = W (π (V u)) (π (V v)) (π (V w)) (π (V z)) +
      Φ π (ep u v) N (V w) + Φ π (ep u v) N (V z) + Φ π (ep w z) N (V u) + Φ π (ep w z) N (V v) := by
  unfold lk
  rw [G.LX2 _ _ N (Y.mem u v) (Y.mem w z) (Y.disj u v w z uv wz uw uz vw vz)]
  rcases Y.ends u v uv with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases Y.ends w z wz with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
    rw [a, b, a', b']
  · rw [W_symm, W_swap (π (V z)), W_symm (π (V w))]; ring
  · rw [W_swap]; ring
  · rw [W_symm, W_swap (π (V z)), W_symm (π (V w)), W_swap]; ring

def Sys.VS (Y : Sys S n N V ep) {u v : Fin n} (uv : u ≠ v) : V u ∈ S := by
  rcases Y.ends u v uv with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a]; exact Y.mem _ _ _ (by omega)
  · rw [← b]; exact Y.mem _ _ _ le_rfl

def Sys.lk_symm1 (Y : Sys S n N V ep) (u v w z : Fin n) : lk π ep N u v w z = lk π ep N v u w z := by
  unfold lk; rw [Y.symm u v]
def Sys.lk_symm2 (Y : Sys S n N V ep) (u v w z : Fin n) : lk π ep N u v w z = lk π ep N u v z w := by
  unfold lk; rw [Y.symm w z]

noncomputable def lc {k l : ℕ} (π : E → E) (ep : Fin n → Fin n → ℕ → E) (N : ℕ)
    (c : Fin (k + 3) → Fin n) (e : Fin (l + 3) → Fin n) : ZMod 2 :=
  ∑ i, ∑ j, lk π ep N (c i) (c (i + 1)) (e j) (e (j + 1))

def fin_succ_ne {k : ℕ} (i : Fin (k + 3)) : i ≠ i + 1 := by
  intro h
  have := congrArg (fun x => x - i) h
  simp at this

def Sys.lc_symm (Y : Sys S n N V ep) (G : GP S π) {k l : ℕ} (c : Fin (k + 3) ↪ Fin n)
    (e : Fin (l + 3) ↪ Fin n) (hd : ∀ i j, c i ≠ e j) : lc π ep N c e = lc π ep N e c := by
  rw [← z2e]
  have h0 : lc π ep N c e + lc π ep N e c = ∑ i, ∑ j, (lk π ep N (c i) (c (i + 1)) (e j) (e (j + 1)) +
      lk π ep N (e j) (e (j + 1)) (c i) (c (i + 1))) := by
    unfold lc
    rw [sum_comm (f := fun j i => lk π ep N (e j) (e (j + 1)) (c i) (c (i + 1))), ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_add_distrib.symm
  rw [h0]
  have hc : ∀ i, c i ≠ c (i + 1) := fun i h => fin_succ_ne i (c.injective h)
  have he : ∀ i, e i ≠ e (i + 1) := fun i h => fin_succ_ne i (e.injective h)
  have hcS : ∀ i, V (c i) ∈ S := fun i => Y.VS (hc i)
  have heS : ∀ i, V (e i) ∈ S := fun i => Y.VS (he i)
  have hV : ∀ i j, V (c i) ≠ V (e j) := by
    intro i j
    have := Y.disj _ _ _ _ (hc i) (he j) (hd _ _) (hd _ _) (hd _ _) (hd _ _)
    rcases Y.ends _ _ (hc i) with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases Y.ends _ _ (he j) with ⟨a', b'⟩ | ⟨a', b'⟩
    · rw [← a, ← a']; apply this <;> omega
    · rw [← a, ← b']; apply this <;> omega
    · rw [← b, ← a']; apply this <;> omega
    · rw [← b, ← b']; apply this <;> omega
  refine dbl _ (fun j i => W (π (V (c 0))) (π (V (c i))) (π (V (e j))) (π (V (e (j + 1)))) +
      Φ π (ep (e j) (e (j + 1))) N (V (c i)))
    (fun i j => J (π (V (c 0))) (π (V (c i))) (π (V (c (i + 1)))) (π (V (e j))) +
      Φ π (ep (c i) (c (i + 1))) N (V (e j))) ?_
  intro i j
  rw [Y.lk2 G _ _ _ _ (hc i) (he j) (hd _ _) (hd _ _) (hd _ _) (hd _ _)]
  have := G.W3 (hcS 0) (hcS i) (hcS (i + 1)) (heS j) (heS (j + 1)) (hV _ _) (hV _ _) (hV _ _) (hV _ _) (hV _ _) (hV _ _)
  rw [W_swap (π (V (c (i + 1)))) (π (V (c 0)))] at this
  linear_combination this - z2 (W (π (V (c 0))) (π (V (c i))) (π (V (e j))) (π (V (e (j + 1))))) -
    z2 (W (π (V (c 0))) (π (V (c (i + 1)))) (π (V (e j))) (π (V (e (j + 1)))))
end

section
variable {S : Finset E} {π : E → E} {n N : ℕ} {V : Fin n → E} {ep : Fin n → Fin n → ℕ → E}

noncomputable def tri3 (l : Fin n → Fin n → ZMod 2) (a b c : Fin n) : ZMod 2 := l a b + l a c + l b c

def Sys.CG (Y : Sys S n N V ep) (G : GP S π) (v : Fin 6 → Fin n) (hv : Function.Injective v)
    (hV : Function.Injective V)
    (ht : ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup →
      tri3 (fun x y => tri3 (fun z w => lk π ep N x y z w) (v d) (v e) (v f)) (v a) (v b) (v c) = 0) :
    False := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hn : ∀ i j : Fin 6, i ≠ j → v i ≠ v j := fun i j h h' => h (hv h')
  have hVS : ∀ i, V (v i) ∈ S := fun i => by
    by_cases h : i = 0
    · exact Y.VS (hn i 1 (by rw [h]; decide))
    · exact Y.VS (hn i 0 h)
  have hVn : ∀ i j : Fin 6, i ≠ j → V (v i) ≠ V (v j) := fun i j h h' => hn i j h (hV h')
  have g : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → d (π (V (v i))) (π (V (v j))) (π (V (v k))) ≠ 0 := fun i j k h1 h2 h3 => G.g3 _ (hVS i) _ (hVS j) _ (hVS k) (hVn _ _ h1) (hVn _ _ h2) (hVn _ _ h3)
  have hk := k5 (a := π (V (v 1))) (b := π (V (v 2))) (c := π (V (v 3))) (p := π (V (v 4))) (q := π (V (v 5)))
    (g 1 2 3 (by decide) (by decide) (by decide))
    (g 4 2 3 (by decide) (by decide) (by decide))
    (g 1 4 3 (by decide) (by decide) (by decide))
    (g 1 2 4 (by decide) (by decide) (by decide))
    (g 5 2 3 (by decide) (by decide) (by decide))
    (g 1 5 3 (by decide) (by decide) (by decide))
    (g 1 2 5 (by decide) (by decide) (by decide))
    (g 1 4 5 (by decide) (by decide) (by decide))
    (g 2 4 5 (by decide) (by decide) (by decide))
    (g 3 4 5 (by decide) (by decide) (by decide))
  have w1234 := Y.lk2 G (v 1) (v 2) (v 3) (v 4) (hn 1 2 (by decide)) (hn 3 4 (by decide)) (hn 1 3 (by decide)) (hn 1 4 (by decide)) (hn 2 3 (by decide)) (hn 2 4 (by decide))
  have w1235 := Y.lk2 G (v 1) (v 2) (v 3) (v 5) (hn 1 2 (by decide)) (hn 3 5 (by decide)) (hn 1 3 (by decide)) (hn 1 5 (by decide)) (hn 2 3 (by decide)) (hn 2 5 (by decide))
  have w1245 := Y.lk2 G (v 1) (v 2) (v 4) (v 5) (hn 1 2 (by decide)) (hn 4 5 (by decide)) (hn 1 4 (by decide)) (hn 1 5 (by decide)) (hn 2 4 (by decide)) (hn 2 5 (by decide))
  have w1324 := Y.lk2 G (v 1) (v 3) (v 2) (v 4) (hn 1 3 (by decide)) (hn 2 4 (by decide)) (hn 1 2 (by decide)) (hn 1 4 (by decide)) (hn 3 2 (by decide)) (hn 3 4 (by decide))
  have w1325 := Y.lk2 G (v 1) (v 3) (v 2) (v 5) (hn 1 3 (by decide)) (hn 2 5 (by decide)) (hn 1 2 (by decide)) (hn 1 5 (by decide)) (hn 3 2 (by decide)) (hn 3 5 (by decide))
  have w1345 := Y.lk2 G (v 1) (v 3) (v 4) (v 5) (hn 1 3 (by decide)) (hn 4 5 (by decide)) (hn 1 4 (by decide)) (hn 1 5 (by decide)) (hn 3 4 (by decide)) (hn 3 5 (by decide))
  have w1423 := Y.lk2 G (v 1) (v 4) (v 2) (v 3) (hn 1 4 (by decide)) (hn 2 3 (by decide)) (hn 1 2 (by decide)) (hn 1 3 (by decide)) (hn 4 2 (by decide)) (hn 4 3 (by decide))
  have w1425 := Y.lk2 G (v 1) (v 4) (v 2) (v 5) (hn 1 4 (by decide)) (hn 2 5 (by decide)) (hn 1 2 (by decide)) (hn 1 5 (by decide)) (hn 4 2 (by decide)) (hn 4 5 (by decide))
  have w1435 := Y.lk2 G (v 1) (v 4) (v 3) (v 5) (hn 1 4 (by decide)) (hn 3 5 (by decide)) (hn 1 3 (by decide)) (hn 1 5 (by decide)) (hn 4 3 (by decide)) (hn 4 5 (by decide))
  have w1523 := Y.lk2 G (v 1) (v 5) (v 2) (v 3) (hn 1 5 (by decide)) (hn 2 3 (by decide)) (hn 1 2 (by decide)) (hn 1 3 (by decide)) (hn 5 2 (by decide)) (hn 5 3 (by decide))
  have w1524 := Y.lk2 G (v 1) (v 5) (v 2) (v 4) (hn 1 5 (by decide)) (hn 2 4 (by decide)) (hn 1 2 (by decide)) (hn 1 4 (by decide)) (hn 5 2 (by decide)) (hn 5 4 (by decide))
  have w1534 := Y.lk2 G (v 1) (v 5) (v 3) (v 4) (hn 1 5 (by decide)) (hn 3 4 (by decide)) (hn 1 3 (by decide)) (hn 1 4 (by decide)) (hn 5 3 (by decide)) (hn 5 4 (by decide))
  have w2345 := Y.lk2 G (v 2) (v 3) (v 4) (v 5) (hn 2 3 (by decide)) (hn 4 5 (by decide)) (hn 2 4 (by decide)) (hn 2 5 (by decide)) (hn 3 4 (by decide)) (hn 3 5 (by decide))
  have w2435 := Y.lk2 G (v 2) (v 4) (v 3) (v 5) (hn 2 4 (by decide)) (hn 3 5 (by decide)) (hn 2 3 (by decide)) (hn 2 5 (by decide)) (hn 4 3 (by decide)) (hn 4 5 (by decide))
  have w2534 := Y.lk2 G (v 2) (v 5) (v 3) (v 4) (hn 2 5 (by decide)) (hn 3 4 (by decide)) (hn 2 3 (by decide)) (hn 2 4 (by decide)) (hn 5 3 (by decide)) (hn 5 4 (by decide))
  have t012345 := ht 0 1 2 3 4 5 (by decide)
  have t013245 := ht 0 1 3 2 4 5 (by decide)
  have t014235 := ht 0 1 4 2 3 5 (by decide)
  have t015234 := ht 0 1 5 2 3 4 (by decide)
  have t023145 := ht 0 2 3 1 4 5 (by decide)
  have t024135 := ht 0 2 4 1 3 5 (by decide)
  have t025134 := ht 0 2 5 1 3 4 (by decide)
  have t034125 := ht 0 3 4 1 2 5 (by decide)
  have t035124 := ht 0 3 5 1 2 4 (by decide)
  have t045123 := ht 0 4 5 1 2 3 (by decide)
  simp only [tri3] at t012345 t013245 t014235 t015234 t023145 t024135 t025134 t034125 t035124 t045123
  have : (0 : ZMod 2) = 1 := by
    linear_combination hk + (w1234 + w1235 + w1245 + w1324 + w1325 + w1345 + w1423 + w1425 + w1435 + w1523 + w1524 + w1534 + w2345 + w2435 + w2534)
      - (t012345 + t013245 + t014235 + t015234 + t023145 + t024135 + t025134 + t034125 + t035124 + t045123)
      + h2 * (Φ π (ep (v 1) (v 2)) N (V (v 3)) + Φ π (ep (v 1) (v 2)) N (V (v 4)) + Φ π (ep (v 1) (v 2)) N (V (v 5)) + Φ π (ep (v 1) (v 3)) N (V (v 2)) + Φ π (ep (v 1) (v 3)) N (V (v 4)) + Φ π (ep (v 1) (v 3)) N (V (v 5)) + Φ π (ep (v 1) (v 4)) N (V (v 2)) + Φ π (ep (v 1) (v 4)) N (V (v 3)) + Φ π (ep (v 1) (v 4)) N (V (v 5)) + Φ π (ep (v 1) (v 5)) N (V (v 2)) + Φ π (ep (v 1) (v 5)) N (V (v 3)) + Φ π (ep (v 1) (v 5)) N (V (v 4)) + Φ π (ep (v 2) (v 3)) N (V (v 1)) + Φ π (ep (v 2) (v 3)) N (V (v 4)) + Φ π (ep (v 2) (v 3)) N (V (v 5)) + Φ π (ep (v 2) (v 4)) N (V (v 1)) + Φ π (ep (v 2) (v 4)) N (V (v 3)) + Φ π (ep (v 2) (v 4)) N (V (v 5)) + Φ π (ep (v 2) (v 5)) N (V (v 1)) + Φ π (ep (v 2) (v 5)) N (V (v 3)) + Φ π (ep (v 2) (v 5)) N (V (v 4)) + Φ π (ep (v 3) (v 4)) N (V (v 1)) + Φ π (ep (v 3) (v 4)) N (V (v 2)) + Φ π (ep (v 3) (v 4)) N (V (v 5)) + Φ π (ep (v 3) (v 5)) N (V (v 1)) + Φ π (ep (v 3) (v 5)) N (V (v 2)) + Φ π (ep (v 3) (v 5)) N (V (v 4)) + Φ π (ep (v 4) (v 5)) N (V (v 1)) + Φ π (ep (v 4) (v 5)) N (V (v 2)) + Φ π (ep (v 4) (v 5)) N (V (v 3)))
      + h2 * (lk π ep N (v 0) (v 1) (v 2) (v 3) + lk π ep N (v 0) (v 1) (v 2) (v 4) + lk π ep N (v 0) (v 1) (v 2) (v 5) + lk π ep N (v 0) (v 1) (v 3) (v 4) + lk π ep N (v 0) (v 1) (v 3) (v 5) + lk π ep N (v 0) (v 1) (v 4) (v 5) + lk π ep N (v 0) (v 2) (v 1) (v 3) + lk π ep N (v 0) (v 2) (v 1) (v 4) + lk π ep N (v 0) (v 2) (v 1) (v 5) + lk π ep N (v 0) (v 2) (v 3) (v 4) + lk π ep N (v 0) (v 2) (v 3) (v 5) + lk π ep N (v 0) (v 2) (v 4) (v 5) + lk π ep N (v 0) (v 3) (v 1) (v 2) + lk π ep N (v 0) (v 3) (v 1) (v 4) + lk π ep N (v 0) (v 3) (v 1) (v 5) + lk π ep N (v 0) (v 3) (v 2) (v 4) + lk π ep N (v 0) (v 3) (v 2) (v 5) + lk π ep N (v 0) (v 3) (v 4) (v 5) + lk π ep N (v 0) (v 4) (v 1) (v 2) + lk π ep N (v 0) (v 4) (v 1) (v 3) + lk π ep N (v 0) (v 4) (v 1) (v 5) + lk π ep N (v 0) (v 4) (v 2) (v 3) + lk π ep N (v 0) (v 4) (v 2) (v 5) + lk π ep N (v 0) (v 4) (v 3) (v 5) + lk π ep N (v 0) (v 5) (v 1) (v 2) + lk π ep N (v 0) (v 5) (v 1) (v 3) + lk π ep N (v 0) (v 5) (v 1) (v 4) + lk π ep N (v 0) (v 5) (v 2) (v 3) + lk π ep N (v 0) (v 5) (v 2) (v 4) + lk π ep N (v 0) (v 5) (v 3) (v 4))
  exact absurd this (by decide)

def tri_of (l : Fin n → Fin n → ZMod 2) (x y a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hT : ∀ v, v = a ∨ v = b ∨ v = c → l v x + l x y + l y v = 0)
    (hQ : ∀ u v, u ≠ v → (u = a ∨ u = b ∨ u = c) → (v = a ∨ v = b ∨ v = c) →
      l u v + l v x + l x y + l y u = 0 ∨ l v u + l u x + l x y + l y v = 0)
    (hs : ∀ u v, l u v = l v u) : tri3 l a b c = 0 := by
  have h : ∀ u v, u ≠ v → (u = a ∨ u = b ∨ u = c) → (v = a ∨ v = b ∨ v = c) → l u v = l y u + l y v := by
    intro u v huv hu hv
    rcases hQ u v huv hu hv with h | h
    · have := hT v hv
      linear_combination h - this - z2 (l y u)
    · have := hT u hu
      rw [hs v u] at h
      linear_combination h - this - z2 (l y v)
  unfold tri3
  rw [h a b ab (by simp) (by simp), h a c ac (by simp) (by simp), h b c bc (by simp) (by simp)]
  linear_combination z2 (l y a) + z2 (l y b) + z2 (l y c)
end

section
variable {S : Finset E} {π : E → E} {n N : ℕ} {V : Fin n → E} {ep : Fin n → Fin n → ℕ → E}

def ladder (y : E → E → ZMod 2) (hs : ∀ a b, y a b = y b a) (P Q : ℕ → E) (M : ℕ)
    (h1 : ∀ j < M, y (P j) (P (j + 1)) + y (P (j + 1)) (Q (j + 1)) + y (Q (j + 1)) (P j) = 0)
    (h2 : ∀ j < M, y (P j) (Q j) + y (Q j) (Q (j + 1)) + y (Q (j + 1)) (P j) = 0)
    (h0 : y (P 0) (Q 0) = 0) : y (P M) (Q M) =
      ∑ j ∈ range M, y (P j) (P (j + 1)) + ∑ j ∈ range M, y (Q j) (Q (j + 1)) := by
  induction M with
  | zero => simpa using h0
  | succ M ih =>
    have := ih (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega))
    rw [sum_range_succ, sum_range_succ]
    linear_combination h1 M (by omega) - h2 M (by omega) + this - z2 (y (P M) (P (M + 1)))

noncomputable def Yy (π : E → E) (ep : Fin n → Fin n → ℕ → E) (N : ℕ) {l : ℕ} (e : Fin (l + 3) → Fin n)
    (a b : E) : ZMod 2 :=
  ∑ j, ∑ r ∈ range N, X (π a) (π b) (π (ep (e j) (e (j + 1)) r)) (π (ep (e j) (e (j + 1)) (r + 1)))

def Sys.Ytri (Y : Sys S n N V ep) (G : GP S π) {δ : ℝ} (hπ : ∀ x ∈ S, dist (π x) x < δ) {l : ℕ}
    (e : Fin (l + 3) ↪ Fin n) (hstep : ∀ u v r, r < N → dist (ep u v (r + 1)) (ep u v r) < δ)
    {a b c : E} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : dist b a < δ) (ac : dist c a < δ)
    (far : ∀ j, ∀ r ≤ N, 8 * δ ≤ dist a (ep (e j) (e (j + 1)) r)) :
    Yy π ep N e a b + Yy π ep N e b c + Yy π ep N e c a = 0 := by
  have hδ : 0 < δ := lt_of_le_of_lt dist_nonneg ab
  unfold Yy
  rw [← sum_add_distrib, ← sum_add_distrib]
  have key : ∀ j, (∑ r ∈ range N, X (π a) (π b) (π (ep (e j) (e (j + 1)) r)) (π (ep (e j) (e (j + 1)) (r + 1)))) +
      (∑ r ∈ range N, X (π b) (π c) (π (ep (e j) (e (j + 1)) r)) (π (ep (e j) (e (j + 1)) (r + 1)))) +
      (∑ r ∈ range N, X (π c) (π a) (π (ep (e j) (e (j + 1)) r)) (π (ep (e j) (e (j + 1)) (r + 1)))) =
      K (π a) (π b) (π c) (π (V (e j))) + K (π a) (π b) (π c) (π (V (e (j + 1)))) := by
    intro j
    rw [← sum_add_distrib, ← sum_add_distrib]
    have : ∀ r ∈ range N, X (π a) (π b) (π (ep (e j) (e (j + 1)) r)) (π (ep (e j) (e (j + 1)) (r + 1))) +
        X (π b) (π c) (π (ep (e j) (e (j + 1)) r)) (π (ep (e j) (e (j + 1)) (r + 1))) +
        X (π c) (π a) (π (ep (e j) (e (j + 1)) r)) (π (ep (e j) (e (j + 1)) (r + 1))) =
        K (π a) (π b) (π c) (π (ep (e j) (e (j + 1)) r)) + K (π a) (π b) (π c) (π (ep (e j) (e (j + 1)) (r + 1))) := by
      intro r hr
      have hr : r < N := mem_range.1 hr
      have m1 := Y.mem (e j) (e (j + 1)) r hr.le
      have m2 := Y.mem (e j) (e (j + 1)) (r + 1) hr
      have f1 := far j r hr.le
      have f2 := far j (r + 1) hr
      have s1 := hstep (e j) (e (j + 1)) r hr
      generalize ep (e j) (e (j + 1)) r = p at *
      generalize ep (e j) (e (j + 1)) (r + 1) = q at *
      have pa := hπ a ha
      have pb := hπ b hb
      have pc := hπ c hc
      have pp := hπ p m1
      have pq := hπ q m2
      have npa : a ≠ p := by rintro rfl; rw [dist_self] at f1; linarith
      have nqa : a ≠ q := by rintro rfl; rw [dist_self] at f2; linarith
      have npb : b ≠ p := by rintro rfl; rw [dist_comm] at f1; linarith
      have nqb : b ≠ q := by rintro rfl; rw [dist_comm] at f2; linarith
      have npc : c ≠ p := by rintro rfl; rw [dist_comm] at f1; linarith
      have nqc : c ≠ q := by rintro rfl; rw [dist_comm] at f2; linarith
      refine G.X3 ha hb hc m1 m2 npa nqa npb nqb npc nqc (r := 3 * δ) ?_ ?_ ?_ ?_
      · have := dist_triangle4 (π b) b a (π a); rw [dist_comm a (π a)] at this; linarith
      · have := dist_triangle4 (π c) c a (π a); rw [dist_comm a (π a)] at this; linarith
      · have := dist_triangle4 (π q) q p (π p); rw [dist_comm p (π p)] at this; linarith
      · have := dist_triangle4 a (π a) (π p) p; rw [dist_comm a (π a)] at this; linarith
    rw [sum_congr rfl this, tele (fun r => K (π a) (π b) (π c) (π (ep (e j) (e (j + 1)) r)))]
    rcases Y.ends (e j) (e (j + 1)) (fun h => fin_succ_ne j (e.injective h)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    ring
  rw [sum_congr rfl fun j _ => key j]
  exact cyc_tele (fun j => K (π a) (π b) (π c) (π (V (e j))))

def Sys.lcz (Y : Sys S n N V ep) (G : GP S π) {δ : ℝ} (hπ : ∀ x ∈ S, dist (π x) x < δ) {k l : ℕ}
    (c : Fin (k + 3) ↪ Fin n) (e : Fin (l + 3) ↪ Fin n)
    (hstep : ∀ u v r, r < N → dist (ep u v (r + 1)) (ep u v r) < δ)
    (ray : E → ℕ → E) (o : E)
    (r0 : ∀ i, ∀ m ≤ N, ray (ep (c i) (c (i + 1)) m) 0 = o)
    (r1 : ∀ i, ∀ m ≤ N, ray (ep (c i) (c (i + 1)) m) N = ep (c i) (c (i + 1)) m)
    (rS : ∀ i, ∀ m ≤ N, ∀ t ≤ N, ray (ep (c i) (c (i + 1)) m) t ∈ S)
    (rd : ∀ i, ∀ m < N, ∀ t < N, dist (ray (ep (c i) (c (i + 1)) m) (t + 1)) (ray (ep (c i) (c (i + 1)) m) t) < δ ∧
      dist (ray (ep (c i) (c (i + 1)) (m + 1)) t) (ray (ep (c i) (c (i + 1)) m) t) < δ ∧
      dist (ray (ep (c i) (c (i + 1)) (m + 1)) (t + 1)) (ray (ep (c i) (c (i + 1)) m) t) < δ)
    (far : ∀ i, ∀ m ≤ N, ∀ t ≤ N, ∀ j, ∀ r ≤ N,
      8 * δ ≤ dist (ray (ep (c i) (c (i + 1)) m) t) (ep (e j) (e (j + 1)) r)) :
    lc π ep N c e = 0 := by
  have hYs : ∀ a b, Yy π ep N e a b = Yy π ep N e b a := by
    intro a b; unfold Yy
    exact sum_congr rfl fun j _ => sum_congr rfl fun r _ => X_swap _ _ _ _
  have hY0 : ∀ a, Yy π ep N e a a = 0 := by
    intro a; unfold Yy
    exact sum_eq_zero fun j _ => sum_eq_zero fun r _ => X_aa _ _ _
  have h1 : lc π ep N c e = ∑ i, ∑ m ∈ range N, Yy π ep N e (ep (c i) (c (i + 1)) m) (ep (c i) (c (i + 1)) (m + 1)) := by
    unfold lc lk LX Yy
    exact sum_congr rfl fun i _ => sum_comm
  let h : E → ZMod 2 := fun x => ∑ t ∈ range N, Yy π ep N e (ray x t) (ray x (t + 1))
  have h2 : ∀ i, ∀ m ∈ range N, Yy π ep N e (ep (c i) (c (i + 1)) m) (ep (c i) (c (i + 1)) (m + 1)) =
      h (ep (c i) (c (i + 1)) m) + h (ep (c i) (c (i + 1)) (m + 1)) := by
    intro i m hm
    have hm : m < N := mem_range.1 hm
    have := ladder (Yy π ep N e) hYs (ray (ep (c i) (c (i + 1)) m)) (ray (ep (c i) (c (i + 1)) (m + 1))) N
      (fun t ht => Y.Ytri G hπ e hstep (rS _ _ (by omega) _ (by omega)) (rS _ _ (by omega) _ (by omega))
        (rS _ _ (by omega) _ (by omega)) (rd i m hm t ht).1 (rd i m hm t ht).2.2 (far i m (by omega) t (by omega)))
      (fun t ht => Y.Ytri G hπ e hstep (rS _ _ (by omega) _ (by omega)) (rS _ _ (by omega) _ (by omega))
        (rS _ _ (by omega) _ (by omega)) (rd i m hm t ht).2.1 (rd i m hm t ht).2.2 (far i m (by omega) t (by omega)))
      (by rw [r0 i m (by omega), r0 i (m + 1) (by omega), hY0])
    rw [r1 i m (by omega), r1 i (m + 1) (by omega)] at this
    exact this
  have h3 : ∀ i, ∑ m ∈ range N, Yy π ep N e (ep (c i) (c (i + 1)) m) (ep (c i) (c (i + 1)) (m + 1)) =
      h (V (c i)) + h (V (c (i + 1))) := by
    intro i
    rw [sum_congr rfl (h2 i), tele (fun m => h (ep (c i) (c (i + 1)) m))]
    rcases Y.ends (c i) (c (i + 1)) (fun h => fin_succ_ne i (c.injective h)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    ring
  rw [h1, sum_congr rfl fun i _ => h3 i]
  exact cyc_tele fun i => h (V (c i))
end

section
open OMA.S_arxiv_2009_06565 Filter Set
open scoped unitInterval
variable {n : ℕ}

noncomputable def outW (T : Tournament n) (X : Finset (Fin n)) (u : Fin n) : ℕ :=
  ∑ j ∈ X, @ite _ (T.arc u j) (Classical.propDecidable _) 1 0

noncomputable def sc (T : Tournament n) (u : Fin n) : ℕ := outW T Finset.univ u

def score_eq (T : Tournament n) : score T = (Finset.univ : Finset (Fin n)).val.map (sc T) := by
  classical
  unfold score sc outW
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [Finset.card_filter]

def Tournament.ne (T : Tournament n) {i j : Fin n} (h : T.arc i j) : i ≠ j := by
  rintro rfl; exact T.loopless _ h
def Tournament.asymm (T : Tournament n) {i j : Fin n} (h : T.arc i j) : ¬ T.arc j i :=
  (T.orientation i j (Tournament.ne T h)).1 h
def Tournament.tot (T : Tournament n) {i j : Fin n} (hij : i ≠ j) (h : ¬ T.arc i j) : T.arc j i := by
  by_contra h'; exact h ((T.orientation i j hij).2 h')

def flip (T : Tournament n) (a b : Fin n) (h : T.arc a b) : Tournament n where
  arc i j := (T.arc i j ∧ ¬ (i = a ∧ j = b)) ∨ (i = b ∧ j = a)
  loopless := by
    rintro i (⟨h1, -⟩ | ⟨rfl, h2⟩)
    · exact T.loopless _ h1
    · exact Tournament.ne T h h2.symm
  orientation := by
    intro i j hij
    have hab := Tournament.ne T h
    have hba := Tournament.asymm T h
    have ho := T.orientation i j hij
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1; simp [hab]
    by_cases h2 : i = b ∧ j = a
    · obtain ⟨rfl, rfl⟩ := h2; simp [hij]
    have h1' : ¬ (j = b ∧ i = a) := fun h => h1 h.symm
    have h2' : ¬ (j = a ∧ i = b) := fun h => h2 h.symm
    simp only [h1, h2, h1', h2', not_false_eq_true, and_true, or_false]
    exact ho

def flip_out (T : Tournament n) (a b : Fin n) (h : T.arc a b) (X : Finset (Fin n)) (u : Fin n) :
    outW (flip T a b h) X u + (if u = a ∧ b ∈ X then 1 else 0) =
      outW T X u + (if u = b ∧ a ∈ X then 1 else 0) := by
  classical
  have e : ∀ c e : Fin n, (if u = c ∧ e ∈ X then 1 else 0 : ℕ) = ∑ j ∈ X, if u = c ∧ j = e then 1 else 0 := by
    intro c e
    by_cases hc : u = c <;> simp [hc]
  unfold outW
  rw [e, e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hab := Tournament.ne T h
  have hba := Tournament.asymm T h
  show (@ite _ ((T.arc u j ∧ ¬ (u = a ∧ j = b)) ∨ (u = b ∧ j = a)) (Classical.propDecidable _) 1 0) + _ = _
  by_cases h1 : u = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h1; simp [hab, h]
  by_cases h2 : u = b ∧ j = a
  · obtain ⟨rfl, rfl⟩ := h2; simp [hba, h1]
  simp [h1, h2]

def exists_out (T : Tournament n) (X : Finset (Fin n)) (u v : Fin n) (h : outW T X u < outW T X v) :
    ∃ x ∈ X, T.arc v x ∧ ¬ T.arc u x := by
  by_contra hc
  push Not at hc
  apply absurd h
  rw [not_lt]
  unfold outW
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases h1 : T.arc v j
  · simp [h1, hc j hj h1]
  · simp [h1]

def step_in (T : Tournament n) (X : Finset (Fin n)) (u v : Fin n) (hu : u ∈ X) (hv : v ∈ X)
    (h : outW T X u < outW T X v) : ∃ T' : Tournament n, ∀ Z, X ⊆ Z → ∀ w,
      outW T' Z w + (if w = v then 1 else 0) = outW T Z w + (if w = u then 1 else 0) := by
  have huv : u ≠ v := by rintro rfl; omega
  by_cases hvu : T.arc v u
  · refine ⟨flip T v u hvu, fun Z hZ w => ?_⟩
    have := flip_out T v u hvu Z w
    simpa [hZ hu, hZ hv] using this
  obtain ⟨x, hx, h1, h2⟩ := exists_out T X u v h
  have hxu : x ≠ u := by rintro rfl; exact hvu h1
  have hxv : x ≠ v := (Tournament.ne T h1).symm
  have hxa : T.arc x u := Tournament.tot T hxu.symm h2
  have h3 : (flip T v x h1).arc x u := Or.inl ⟨hxa, fun h => hxv h.1⟩
  refine ⟨flip (flip T v x h1) x u h3, fun Z hZ w => ?_⟩
  have e1 := flip_out T v x h1 Z w
  have e2 := flip_out _ x u h3 Z w
  simp only [hZ hu, hZ hv, hZ hx, and_true] at e1 e2
  omega

def step_ext (T : Tournament n) (X : Finset (Fin n)) (u v : Fin n) (hu : u ∈ X) (hv : v ∈ X)
    (hs : sc T u = sc T v) (h : outW T X v < outW T X u) : ∃ T' : Tournament n, (∀ w, sc T' w = sc T w) ∧
      ∀ w ∈ X, outW T' X w + (if w = u then 1 else 0) = outW T X w + (if w = v then 1 else 0) := by
  classical
  have hsplit : ∀ w, sc T w = outW T X w + outW T (Finset.univ \ X) w := by
    intro w
    unfold sc outW
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ X)]
  have huv : u ≠ v := by rintro rfl; omega
  obtain ⟨x, hx, h1, h2⟩ := exists_out T (Finset.univ \ X) u v (by have := hsplit u; have := hsplit v; omega)
  have hx : x ∉ X := (Finset.mem_sdiff.1 hx).2
  have hxu : x ≠ u := by rintro rfl; exact hx hu
  have hxv : x ≠ v := by rintro rfl; exact hx hv
  have hxa : T.arc x u := Tournament.tot T hxu.symm h2
  have h3 : (flip T v x h1).arc x u := Or.inl ⟨hxa, fun h => hxv h.1⟩
  set T2 := flip (flip T v x h1) x u h3 with hT2
  have key : ∀ w ∈ X, outW T2 X w = outW T X w := by
    intro w hw
    have e1 := flip_out T v x h1 X w
    have e2 := flip_out _ x u h3 X w
    have : w ≠ x := by rintro rfl; exact hx hw
    simp only [hx, this, and_false, false_and, if_false] at e1 e2
    rw [hT2]; omega
  have key2 : ∀ w, sc T2 w + (if w = v then 1 else 0) = sc T w + (if w = u then 1 else 0) := by
    intro w
    have e1 := flip_out T v x h1 Finset.univ w
    have e2 := flip_out _ x u h3 Finset.univ w
    simp only [Finset.mem_univ, and_true] at e1 e2
    unfold sc
    rw [hT2]; omega
  obtain ⟨T3, h4⟩ := step_in T2 X v u hv hu (by rw [key v hv, key u hu]; exact h)
  refine ⟨T3, fun w => ?_, fun w hw => ?_⟩
  · have a := h4 Finset.univ (Finset.subset_univ _) w
    have b := key2 w
    unfold sc at *
    omega
  · rw [h4 X (Finset.Subset.refl _) w, key w hw]

def sq_desc (X : Finset (Fin n)) (f g : Fin n → ℕ) (u v : Fin n) (hu : u ∈ X) (hv : v ∈ X)
    (hfg : ∀ w ∈ X, g w + (if w = v then 1 else 0) = f w + (if w = u then 1 else 0))
    (h : f u + 2 ≤ f v) : ∑ w ∈ X, (g w) ^ 2 < ∑ w ∈ X, (f w) ^ 2 := by
  classical
  have huv : u ≠ v := by rintro rfl; omega
  have hv' : v ∈ X.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
  rw [← Finset.add_sum_erase X _ hu, ← Finset.add_sum_erase _ _ hv', ← Finset.add_sum_erase X _ hu,
    ← Finset.add_sum_erase _ _ hv']
  have : ∑ w ∈ (X.erase u).erase v, (g w) ^ 2 = ∑ w ∈ (X.erase u).erase v, (f w) ^ 2 := by
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_erase] at hw
    have := hfg w hw.2.2
    simp only [hw.1, hw.2.1, if_false, add_zero] at this
    rw [this]
  rw [this]
  have a := hfg u hu
  have b := hfg v hv
  simp only [huv, huv.symm, if_true, if_false, add_zero] at a b
  rw [a]
  have : f v = g v + 1 := by omega
  rw [this] at h ⊢
  nlinarith

def win (T0 : Tournament n) (X : Finset (Fin n)) (lo hi : ℕ) (hX : ∀ u ∈ X, lo ≤ sc T0 u ∧ sc T0 u < hi) :
    ∃ T : Tournament n, (∀ u, u ∉ X → sc T u = sc T0 u) ∧ (∀ u ∈ X, lo ≤ sc T u ∧ sc T u < hi) ∧
      ∀ u ∈ X, ∀ v ∈ X, sc T v ≤ sc T u + 1 := by
  obtain ⟨T, ⟨h1, h2⟩, hmin⟩ := (measure fun T : Tournament n => ∑ w ∈ X, (sc T w) ^ 2).wf.has_min
    {T : Tournament n | (∀ u, u ∉ X → sc T u = sc T0 u) ∧ ∀ u ∈ X, lo ≤ sc T u ∧ sc T u < hi}
    ⟨T0, fun _ _ => rfl, hX⟩
  refine ⟨T, h1, h2, fun u hu v hv => ?_⟩
  by_contra hc
  obtain ⟨T', h3⟩ := step_in T Finset.univ u v (Finset.mem_univ _) (Finset.mem_univ _) (by unfold sc at hc; omega)
  have h4 : ∀ w, sc T' w + (if w = v then 1 else 0) = sc T w + (if w = u then 1 else 0) := h3 _ (Finset.Subset.refl _)
  refine hmin T' ⟨fun w hw => ?_, fun w hw => ?_⟩ (sq_desc X (sc T) (sc T') u v hu hv (fun w _ => h4 w) (by omega))
  · have a : w ≠ u := by rintro rfl; exact hw hu
    have b : w ≠ v := by rintro rfl; exact hw hv
    have := h4 w
    simp only [a, b, if_false, add_zero] at this
    rw [this, h1 w hw]
  · have huv : u ≠ v := by rintro rfl; omega
    have := h4 w
    have e1 := h2 w hw
    have e2 := h2 u hu
    have e3 := h2 v hv
    by_cases a : w = u
    · subst a; simp only [huv, if_true, if_false] at this; omega
    by_cases b : w = v
    · subst b; simp only [a, if_true, if_false] at this; omega
    simp only [a, b, if_false] at this; omega

def reg (T0 : Tournament n) (X : Finset (Fin n)) (s : ℕ) (hX : ∀ u ∈ X, sc T0 u = s) :
    ∃ T : Tournament n, (∀ u, sc T u = sc T0 u) ∧ ∀ u ∈ X, ∀ v ∈ X, outW T X v ≤ outW T X u + 1 := by
  obtain ⟨T, h1, hmin⟩ := (measure fun T : Tournament n => ∑ w ∈ X, (outW T X w) ^ 2).wf.has_min
    {T : Tournament n | ∀ u, sc T u = sc T0 u} ⟨T0, fun _ => rfl⟩
  refine ⟨T, h1, fun u hu v hv => ?_⟩
  by_contra hc
  obtain ⟨T', h3, h4⟩ := step_ext T X v u hv hu (by rw [h1, h1, hX u hu, hX v hv]) (by omega)
  exact hmin T' (fun w => (h3 w).trans (h1 w)) (sq_desc X (outW T X) (outW T' X) u v hu hv h4 (by omega))

def handshake (T : Tournament n) (X : Finset (Fin n)) : 2 * ∑ u ∈ X, outW T X u = X.card * (X.card - 1) := by
  classical
  have h1 : ∑ u ∈ X, outW T X u = ∑ u ∈ X, ∑ j ∈ X, @ite _ (T.arc j u) (Classical.propDecidable _) 1 0 := by
    unfold outW; rw [Finset.sum_comm]
  rw [two_mul]
  nth_rewrite 2 [h1]
  unfold outW
  rw [← Finset.sum_add_distrib]
  have : ∀ u ∈ X, ((∑ j ∈ X, @ite ℕ (T.arc u j) (Classical.propDecidable _) 1 0) +
      ∑ j ∈ X, @ite ℕ (T.arc j u) (Classical.propDecidable _) 1 0) = X.card - 1 := by
    intro u hu
    rw [← Finset.sum_add_distrib, ← Finset.card_erase_of_mem hu, ← Finset.add_sum_erase X _ hu,
      Finset.card_eq_sum_ones]
    simp only [T.loopless u, if_false, add_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := (Finset.mem_erase.1 hj).1
    by_cases h : T.arc u j
    · simp [h, Tournament.asymm T h]
    · simp [h, Tournament.tot T hj.symm h]
  rw [Finset.sum_congr rfl this]; simp

def Rr (i j : Fin 15) : Bool := ([10604, 19781, 25960, 5490, 10567, 13650, 30592, 16447, 32384, 191, 29329, 1772, 2711, 23178, 6713].getD i.val 0).testBit j.val
def Rr_irr : ∀ i, Rr i i = false := by decide
def Rr_or : ∀ i j, i ≠ j → Rr i j = !(Rr j i) := by decide
def Rr_card : ∀ i, (∑ j, if Rr i j = true then 1 else 0 : ℕ) = 7 := by decide

def embedR (T0 : Tournament n) (X : Finset (Fin n)) (hc : X.card = 15) (s : ℕ) (hX : ∀ u ∈ X, sc T0 u = s) :
    ∃ T : Tournament n, score T = score T0 ∧ ∃ φ : Fin 15 → Fin n, Function.Injective φ ∧
      ∀ i j, Rr i j = true → T.arc (φ i) (φ j) := by
  classical
  obtain ⟨T, h1, h2⟩ := reg T0 X s hX
  have h7 : ∀ u ∈ X, outW T X u = 7 := by
    have hh := handshake T X
    rw [hc] at hh
    intro u hu
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hle : ∀ v ∈ X, outW T X v ≤ 7 := fun v hv => by have := h2 u hu v hv; omega
      have := Finset.sum_lt_sum hle ⟨u, hu, h⟩
      simp [hc] at this
      omega
    · have hle : ∀ v ∈ X, 7 ≤ outW T X v := fun v hv => by have := h2 v hv u hu; omega
      have := Finset.sum_lt_sum hle ⟨u, hu, h⟩
      simp [hc] at this; omega
  let e := X.equivFinOfCardEq hc
  let φ : Fin 15 → Fin n := fun i => (e.symm i).val
  have hφ : Function.Injective φ := fun i j h => e.symm.injective (Subtype.ext h)
  have hφX : ∀ i, φ i ∈ X := fun i => (e.symm i).2
  have hφs : ∀ u ∈ X, ∃ i, φ i = u := fun u hu => ⟨e ⟨u, hu⟩, by simp [φ]⟩
  let T' : Tournament n :=
    { arc := fun i j => (∃ a b, i = φ a ∧ j = φ b ∧ Rr a b = true) ∨ (¬ (i ∈ X ∧ j ∈ X) ∧ T.arc i j)
      loopless := by
        rintro i (⟨a, b, h, h', h''⟩ | ⟨-, h⟩)
        · rw [h] at h'
          rw [hφ h', Rr_irr] at h''
          exact absurd h'' (by decide)
        · exact T.loopless _ h
      orientation := by
        intro i j hij
        by_cases hX' : i ∈ X ∧ j ∈ X
        · obtain ⟨a, rfl⟩ := hφs i hX'.1
          obtain ⟨b, rfl⟩ := hφs j hX'.2
          have hab : a ≠ b := fun h => hij (by rw [h])
          have e1 : ∀ a b, ((∃ a' b', φ a = φ a' ∧ φ b = φ b' ∧ Rr a' b' = true) ∨
              (¬ (φ a ∈ X ∧ φ b ∈ X) ∧ T.arc (φ a) (φ b))) ↔ Rr a b = true := by
            intro a b
            constructor
            · rintro (⟨a', b', h, h', h''⟩ | ⟨h, -⟩)
              · rw [hφ h, hφ h']; exact h''
              · exact absurd ⟨hφX a, hφX b⟩ h
            · intro h; exact Or.inl ⟨a, b, rfl, rfl, h⟩
          rw [e1, e1, Rr_or a b hab]; simp
        · have e1 : ¬ ∃ a b, i = φ a ∧ j = φ b ∧ Rr a b = true := by
            rintro ⟨a, b, rfl, rfl, -⟩; exact hX' ⟨hφX a, hφX b⟩
          have e2 : ¬ ∃ a b, j = φ a ∧ i = φ b ∧ Rr a b = true := by
            rintro ⟨a, b, rfl, rfl, -⟩; exact hX' ⟨hφX b, hφX a⟩
          have hX2 : ¬ (j ∈ X ∧ i ∈ X) := fun h => hX' h.symm
          simp only [e1, e2, hX', hX2, not_false_eq_true, true_and, false_or]
          exact T.orientation i j hij }
  refine ⟨T', ?_, φ, hφ, fun i j h => Or.inl ⟨i, j, rfl, rfl, h⟩⟩
  rw [score_eq, score_eq]
  refine Multiset.map_congr rfl fun w _ => ?_
  rw [← h1]
  by_cases hw : w ∈ X
  · have hsplit : ∀ T : Tournament n, sc T w = outW T X w + outW T (Finset.univ \ X) w := by
      intro T
      unfold sc outW
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ X)]
    rw [hsplit, hsplit, h7 w hw]
    congr 1
    · obtain ⟨a, rfl⟩ := hφs w hw
      rw [← Rr_card a]
      unfold outW
      symm
      refine Finset.sum_bij (fun b _ => φ b) (fun b _ => hφX b) (fun b _ b' _ h => hφ h)
        (fun j hj => by obtain ⟨b, hb⟩ := hφs j hj; exact ⟨b, Finset.mem_univ _, hb⟩) fun b _ => ?_
      have : T'.arc (φ a) (φ b) ↔ Rr a b = true := by
        constructor
        · rintro (⟨a', b', h, h', h''⟩ | ⟨h, -⟩)
          · rw [hφ h, hφ h']; exact h''
          · exact absurd ⟨hφX a, hφX b⟩ h
        · intro h; exact Or.inl ⟨a, b, rfl, rfl, h⟩
      simp only [this]
    · unfold outW
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : j ∉ X := (Finset.mem_sdiff.1 hj).2
      have : T'.arc w j ↔ T.arc w j := by
        constructor
        · rintro (⟨a', b', h, h', h''⟩ | ⟨-, h⟩)
          · rw [h'] at hj; exact absurd (hφX _) hj
          · exact h
        · intro h; exact Or.inr ⟨fun h => hj h.2, h⟩
      simp only [this]
  · unfold sc outW
    refine Finset.sum_congr rfl fun j hj => ?_
    have : T'.arc w j ↔ T.arc w j := by
      constructor
      · rintro (⟨a', b', h, h', h''⟩ | ⟨-, h⟩)
        · rw [h] at hw; exact absurd (hφX _) hw
        · exact h
      · intro h; exact Or.inr ⟨fun h => hw h.1, h⟩
    simp only [this]

def cnt_eq (T : Tournament n) (x : ℕ) :
    (score T).count x = (Finset.univ.filter fun i => sc T i = x).card := by
  classical
  rw [score_eq, Multiset.count_map]
  simp only [Finset.card, Finset.filter]
  congr 1
  exact Multiset.filter_congr fun i _ => eq_comm

def countP_eq (T : Tournament n) (p : ℕ → Prop) [DecidablePred p] :
    (score T).countP p = (Finset.univ.filter fun i => p (sc T i)).card := by
  classical
  rw [score_eq, Multiset.countP_map]
  simp only [Finset.card, Finset.filter]

def bad_mult (hNL : ∀ T : Tournament n, (∃ φ : Fin 15 → Fin n, Function.Injective φ ∧
      ∀ i j, Rr i j = true → T.arc (φ i) (φ j)) → ¬ IsLinkless T) {s : Multiset ℕ}
    (hs : s ∈ linklessScores n) (x : ℕ) : s.count x < 15 := by
  by_contra hc
  obtain ⟨⟨T, rfl⟩, h2⟩ := hs
  rw [cnt_eq] at hc
  obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (not_lt.1 hc)
  obtain ⟨T', h3, h4⟩ := embedR T X hXc x (fun u hu => by simpa using hX hu)
  exact hNL T' h4 (h2 T' h3)

def inw (j x : ℕ) : Prop := 60 * j ≤ x ∧ x < 60 * j + 60
instance (j : ℕ) : DecidablePred (inw j) := fun x => by unfold inw; infer_instance

def surg {s : Multiset ℕ} (hs : s ∈ Set.range (score (n := n))) (j : ℕ) (hj : 30 ≤ s.countP (inw j)) :
    ∃ s' ∈ Set.range (score (n := n)), (∀ x, ¬ inw j x → s'.count x = s.count x) ∧
      ∃ x, inw j x ∧ 15 ≤ s'.count x := by
  classical
  obtain ⟨T, rfl⟩ := hs
  rw [countP_eq] at hj
  set X := Finset.univ.filter fun i => inw j (sc T i) with hXd
  have hXm : ∀ u, u ∈ X ↔ inw j (sc T u) := fun u => by simp [hXd]
  obtain ⟨T', h1, h2, h3⟩ := win T X (60 * j) (60 * j + 60) (fun u hu => (hXm u).1 hu)
  refine ⟨score T', ⟨T', rfl⟩, ?_, ?_⟩
  · intro x hx
    rw [cnt_eq, cnt_eq]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : u ∈ X
    · exact iff_of_false (fun h => hx (h ▸ h2 u hu)) (fun h => hx (h ▸ (hXm u).1 hu))
    · rw [h1 u hu]
  · have hne : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image X (sc T') hne
    have hsub : X ⊆ (Finset.univ.filter fun i => i ∈ X ∧ sc T' i = sc T' m) ∪
        (Finset.univ.filter fun i => i ∈ X ∧ sc T' i = sc T' m + 1) := by
      intro u hu
      have a := hmin u hu
      have b := h3 m hm u hu
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hu]
      omega
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle : ∀ y, (Finset.univ.filter fun i => i ∈ X ∧ sc T' i = y).card ≤ (score T').count y := by
      intro y
      rw [cnt_eq]
      refine Finset.card_le_card fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
    by_cases h15 : 15 ≤ (Finset.univ.filter fun i => i ∈ X ∧ sc T' i = sc T' m).card
    · exact ⟨sc T' m, h2 m hm, h15.trans (hle _)⟩
    · have h16 : 15 ≤ (Finset.univ.filter fun i => i ∈ X ∧ sc T' i = sc T' m + 1).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h16)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨sc T' m + 1, hu.2 ▸ h2 u hu.1, h16.trans (hle _)⟩

def many (hNL : ∀ T : Tournament n, (∃ φ : Fin 15 → Fin n, Function.Injective φ ∧
      ∀ i j, Rr i j = true → T.arc (φ i) (φ j)) → ¬ IsLinkless T) {s : Multiset ℕ}
    (hs : s ∈ linklessScores n) :
    n - 60 ≤ 1800 * ((Finset.range (n / 60 + 1)).filter fun j => 30 ≤ s.countP (inw j)).card := by
  classical
  have hm := bad_mult hNL hs
  obtain ⟨⟨T, rfl⟩, -⟩ := hs
  have hlt : ∀ u, sc T u ≤ n := by
    intro u
    unfold sc outW
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun j _ => ?_)).trans (by simp)
    split_ifs <;> omega
  have h1 : n = ∑ j ∈ Finset.range (n / 60 + 1), (score T).countP (inw j) := by
    simp only [countP_eq]
    have : (Finset.univ : Finset (Fin n)).card = _ :=
      Finset.card_eq_sum_card_fiberwise (f := fun i => sc T i / 60) (t := Finset.range (n / 60 + 1))
        (fun u _ => by
          have := hlt u
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right this))
    rw [Finset.card_univ, Fintype.card_fin] at this
    refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    ext u
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold inw
    constructor <;> intro h <;> omega
  have h2 : ∀ j, (score T).countP (inw j) ≤ 840 := by
    intro j
    rw [countP_eq]
    have : (Finset.univ.filter fun i => inw j (sc T i)).card ≤ 14 * (Finset.Ico (60 * j) (60 * j + 60)).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := sc T) (fun u hu => ?_) 14 (fun x _ => ?_)
      · exact Finset.mem_Ico.2 ((Finset.mem_filter.1 hu).2)
      · have := hm x
        rw [cnt_eq] at this
        refine (Finset.card_le_card (t := Finset.univ.filter fun i => sc T i = x) fun u hu => ?_).trans (by omega)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
    simpa using this
  have h3 : ∀ j ∈ Finset.range (n / 60 + 1), (score T).countP (inw j) ≤
      30 + 840 * (if 30 ≤ (score T).countP (inw j) then 1 else 0) := by
    intro j _
    have := h2 j
    split_ifs <;> omega
  have h4 := Finset.sum_le_sum h3
  rw [← h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at h4
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h4
  omega

def fin_score : (Set.range (score (n := n))).Finite := by
  have : Finite (Tournament n) := by
    refine Finite.of_injective (fun T : Tournament n => T.arc) ?_
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ h
    simpa using h
  exact Set.finite_range _

def count_main (hNL : ∀ T : Tournament n, (∃ φ : Fin 15 → Fin n, Function.Injective φ ∧
      ∀ i j, Rr i j = true → T.arc (φ i) (φ j)) → ¬ IsLinkless T) :
    (linklessScores n).ncard * (n - 60) ≤ 1800 * 15 ^ 60 * (Set.range (score (n := n))).ncard := by
  classical
  have hS := fin_score (n := n)
  have hsub : linklessScores n ⊆ Set.range (score (n := n)) := fun s hs => hs.1
  have hB := hS.subset hsub
  rw [Set.ncard_eq_toFinset_card _ hB, Set.ncard_eq_toFinset_card _ hS]
  let P : Finset (Σ _ : Multiset ℕ, ℕ) := hB.toFinset.sigma fun s =>
    (Finset.range (n / 60 + 1)).filter fun j => 30 ≤ s.countP (inw j)
  have hP : hB.toFinset.card * (n - 60) ≤ 1800 * P.card := by
    rw [Finset.card_sigma, Finset.mul_sum, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun s hs => many hNL (hB.mem_toFinset.1 hs)
  have hex : ∀ x : (Σ _ : Multiset ℕ, ℕ), x ∈ P → ∃ s' ∈ Set.range (score (n := n)),
      (∀ y, ¬ inw x.2 y → s'.count y = x.1.count y) ∧ ∃ y, inw x.2 y ∧ 15 ≤ s'.count y := by
    intro x hx
    simp only [P, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    exact surg (hsub hx.1) x.2 hx.2.2
  have hPb : ∀ x ∈ P, x.1 ∈ linklessScores n := by
    intro x hx
    simp only [P, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    exact hx.1
  choose! f hf1 hf2 hf3 using hex
  have hPc : P.card ≤ (hS.toFinset ×ˢ (Finset.univ : Finset (Fin 60 → Fin 15))).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => (f x, fun r : Fin 60 => (⟨x.1.count (60 * x.2 + r) % 15, Nat.mod_lt _ (by norm_num)⟩ : Fin 15))) ?_ ?_
    · intro x hx
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true, Set.Finite.mem_toFinset]
      exact hf1 x hx
    · intro x hx y hy hxy
      have hx : x ∈ P := hx
      have hy : y ∈ P := hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨e1, e2⟩ := hxy
      have hj : x.2 = y.2 := by
        obtain ⟨v, hv, hv2⟩ := hf3 x hx
        by_contra hne
        have : ¬ inw y.2 v := by
          intro h; unfold inw at h hv; omega
        have h1 := hf2 y hy v this
        have h2 := bad_mult hNL (hPb y hy) v
        rw [e1] at hv2; omega
      have hs : x.1 = y.1 := by
        ext v
        by_cases hv : inw x.2 v
        · have hr : v - 60 * x.2 < 60 := by unfold inw at hv; omega
          have e3 := congrFun e2 ⟨v - 60 * x.2, hr⟩
          simp only [Fin.mk.injEq] at e3
          rw [← hj] at e3
          have : 60 * x.2 + (v - 60 * x.2) = v := by unfold inw at hv; omega
          rw [this, Nat.mod_eq_of_lt (bad_mult hNL (hPb x hx) v), Nat.mod_eq_of_lt (bad_mult hNL (hPb y hy) v)] at e3
          exact e3
        · rw [← hf2 x hx v hv, e1, hf2 y hy v (hj ▸ hv)]
      exact Sigma.ext hs (heq_of_eq hj)
  rw [Finset.card_product] at hPc
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hPc
  calc _ ≤ 1800 * P.card := hP
    _ ≤ 1800 * (hS.toFinset.card * 15 ^ 60) := Nat.mul_le_mul_left _ hPc
    _ = _ := by ring

def limit (h : ∀ n, (linklessScores n).ncard * (n - 60) ≤ 1800 * 15 ^ 60 * (Set.range (score (n := n))).ncard) :
    Tendsto (fun n : ℕ => ((linklessScores n).ncard : ℝ) / ((Set.range (score (n := n))).ncard : ℝ))
      atTop (nhds 0) := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 1800 * 15 ^ 60 := ⟨_, rfl⟩
  rw [← hC] at h
  have hl : Tendsto (fun n : ℕ => (C : ℝ) / ((n - 60 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 60))
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hl
  filter_upwards [eventually_gt_atTop 60] with n hn
  have hn' : (0 : ℝ) < ((n - 60 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  rcases Nat.eq_zero_or_pos (Set.range (score (n := n))).ncard with h0 | h0
  · rw [h0]; simp; positivity
  · rw [div_le_div_iff₀ (by exact_mod_cast h0) hn']
    exact_mod_cast h n
end

section
open OMA.S_arxiv_2009_06565 Filter Set
open scoped unitInterval
variable {n : ℕ}

noncomputable def epc (g : SpatialEmbedding n) (u v : Fin n) : I → E :=
  if h : u < v then g.path ⟨(u, v), h⟩ else if h : v < u then g.path ⟨(v, u), h⟩ else fun _ => g.vertex u

def epc_symm (g : SpatialEmbedding n) (u v : Fin n) : epc g u v = epc g v u := by
  rcases lt_trichotomy u v with h | h | h
  · simp [epc, h, not_lt_of_gt h]
  · subst h; rfl
  · simp [epc, h, not_lt_of_gt h]

def epc_cont (g : SpatialEmbedding n) (u v : Fin n) : Continuous (epc g u v) := by
  unfold epc
  split_ifs
  · exact (g.path _).continuous
  · exact (g.path _).continuous
  · exact continuous_const

def epc_range (g : SpatialEmbedding n) (u v : Fin n) : edgeImage g u v = range (epc g u v) := by
  unfold epc edgeImage
  split_ifs
  · rfl
  · rfl
  · simp [Set.range_const]

def epc_ends (g : SpatialEmbedding n) (u v : Fin n) (h : u ≠ v) :
    (epc g u v 0 = g.vertex u ∧ epc g u v 1 = g.vertex v) ∨ (epc g u v 0 = g.vertex v ∧ epc g u v 1 = g.vertex u) := by
  rcases lt_or_gt_of_ne h with h | h
  · left; simp [epc, h]
  · right; simp [epc, h, not_lt_of_gt h]

def epc_disj (g : SpatialEmbedding n) (u v w z : Fin n) (uv : u ≠ v) (wz : w ≠ z) (uw : u ≠ w) (uz : u ≠ z)
    (vw : v ≠ w) (vz : v ≠ z) (s t : I) : epc g u v s ≠ epc g w z t := by
  have main : ∀ u v w z : Fin n, u < v → w < z → u ≠ w → u ≠ z → v ≠ w → v ≠ z → epc g u v s ≠ epc g w z t := by
    intro u v w z uv wz uw uz vw vz h
    have e1 : epc g u v = g.path ⟨(u, v), uv⟩ := by simp [epc, uv]
    have e2 : epc g w z = g.path ⟨(w, z), wz⟩ := by simp [epc, wz]
    rw [e1, e2] at h
    obtain ⟨i, h1, h2, -⟩ := g.edges_meet ⟨(u, v), uv⟩ ⟨(w, z), wz⟩ (fun h => uw (by simpa using congrArg (fun e => e.val.1) h))
      _ ⟨⟨s, rfl⟩, ⟨t, h.symm⟩⟩
    simp only at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    exacts [uw h2, uz h2, vw h2, vz h2]
  rcases lt_or_gt_of_ne uv with a | a <;> rcases lt_or_gt_of_ne wz with b | b
  · exact main _ _ _ _ a b uw uz vw vz
  · rw [epc_symm g w z]; exact main _ _ _ _ a b uz uw vz vw
  · rw [epc_symm g u v]; exact main _ _ _ _ a b vw vz uw uz
  · rw [epc_symm g u v, epc_symm g w z]; exact main _ _ _ _ a b vz vw uz uw

def sep (A B : Set E) (hA : IsCompact A) (hB : IsCompact B) (h : BallSeparates A B) :
    ∃ (ray : E → I → E) (o : E) (c : ℝ), 0 < c ∧ (∀ x ∈ A, ray x 1 = x) ∧ (∀ x ∈ A, ray x 0 = o) ∧
      (∀ x ∈ A, ∀ t, ∀ b ∈ B, c ≤ dist (ray x t) b) ∧
      ∀ ε > 0, ∃ η > 0, ∀ x ∈ A, ∀ x' ∈ A, ∀ t t', dist x x' < η → dist t t' < η →
        dist (ray x t) (ray x' t') < ε := by
  classical
  obtain ⟨f, hf, hAf, hBf⟩ := h
  have hAr : ∀ x ∈ A, x ∈ range f := fun x hx => interior_subset (hAf hx)
  let inv := hf.toHomeomorph.symm
  have hmem : ∀ (t : I) (y : Metric.closedBall (0 : E) 1), (t : ℝ) • (y : E) ∈ Metric.closedBall (0 : E) 1 := by
    intro t y
    have hy := y.2
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_one₀ t.2.2 (norm_nonneg _) hy
  let Gf : range f → I → E := fun x t => f ⟨(t : ℝ) • ((inv x : Metric.closedBall (0 : E) 1) : E), hmem t _⟩
  have hfi : ∀ x : range f, f (inv x) = x := fun x => congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply x)
  have hGc : Continuous fun p : range f × I => Gf p.1 p.2 := by
    refine hf.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp (inv.continuous.comp continuous_fst))
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let Ga : A × I → E := fun p => Gf ⟨p.1, hAr _ p.1.2⟩ p.2
  have hGa : Continuous Ga := hGc.comp (Continuous.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _) continuous_snd)
  have hu := CompactSpace.uniformContinuous_of_continuous hGa
  haveI : CompactSpace (Metric.closedBall (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hrc : IsCompact (range f) := isCompact_range hf.continuous
  obtain ⟨c, hc, hcd⟩ := Disjoint.exists_thickenings hBf.symm hrc hB.isClosed
  let ray : E → I → E := fun x t => if hx : x ∈ range f then Gf ⟨x, hx⟩ t else 0
  have hray : ∀ x (hx : x ∈ A) t, ray x t = Ga (⟨x, hx⟩, t) := by
    intro x hx t
    simp only [ray, dif_pos (hAr x hx)]; rfl
  refine ⟨ray, f ⟨0, by simp⟩, c, hc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hray x hx]
    simp only [Ga, Gf]
    have := hfi ⟨x, hAr x hx⟩
    simpa using this
  · intro x hx
    rw [hray x hx]
    simp [Ga, Gf]
  · intro x hx t b hb
    by_contra hlt
    rw [not_le] at hlt
    rw [hray x hx] at hlt
    have hmr : Ga (⟨x, hx⟩, t) ∈ range f := ⟨_, rfl⟩
    refine Set.disjoint_left.1 hcd (Metric.self_subset_thickening hc _ hmr) ?_
    exact Metric.mem_thickening_iff.2 ⟨b, hb, hlt⟩
  · intro ε hε
    obtain ⟨η, hη, h'⟩ := Metric.uniformContinuous_iff.1 hu ε hε
    refine ⟨η, hη, fun x hx x' hx' t t' h1 h2 => ?_⟩
    rw [hray x hx, hray x' hx']
    exact h' (by rw [Prod.dist_eq]; exact max_lt h1 h2)

def finmin {ι : Type} [Finite ι] (c : ι → ℝ) (h : ∀ i, 0 < c i) : ∃ δ > 0, ∀ i, δ ≤ c i := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · exact ⟨1, one_pos, fun i => hi.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min c
    exact ⟨c i, h i, hi⟩

def triC (T : Tournament n) (v x y : Fin n) (h1 : T.arc v x) (h2 : T.arc x y) (h3 : T.arc y v) :
    ∃ c : Fin (0 + 3) ↪ Fin n, IsDirectedCycle T c ∧ (∀ i, c i = v ∨ c i = x ∨ c i = y) ∧
      ∀ l : Fin n → Fin n → ZMod 2, ∑ i, l (c i) (c (i + 1)) = l v x + l x y + l y v := by
  have a := Tournament.ne T h1
  have b := Tournament.ne T h2
  have c := Tournament.ne T h3
  refine ⟨⟨![v, x, y], ?_⟩, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    exacts [h1, h2, h3]
  · intro i
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · intro l
    exact Fin.sum_univ_three (fun i : Fin 3 => l (![v, x, y] i) (![v, x, y] (i + 1)))

def quadC (T : Tournament n) (u v x y : Fin n) (h1 : T.arc u v) (h2 : T.arc v x) (h3 : T.arc x y) (h4 : T.arc y u)
    (ux : u ≠ x) (vy : v ≠ y) :
    ∃ c : Fin (1 + 3) ↪ Fin n, IsDirectedCycle T c ∧ (∀ i, c i = u ∨ c i = v ∨ c i = x ∨ c i = y) ∧
      ∀ l : Fin n → Fin n → ZMod 2, ∑ i, l (c i) (c (i + 1)) = l u v + l v x + l x y + l y u := by
  have a := Tournament.ne T h1
  have b := Tournament.ne T h2
  have c := Tournament.ne T h3
  have d := Tournament.ne T h4
  refine ⟨⟨![u, v, x, y], ?_⟩, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    exacts [h1, h2, h3, h4]
  · intro i
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
  · intro l
    exact Fin.sum_univ_four (fun i : Fin 4 => l (![u, v, x, y] i) (![u, v, x, y] (i + 1)))

noncomputable def pt (N k : ℕ) : I := projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / N)

def pt_zero (N : ℕ) : pt N 0 = 0 := projIcc_of_le_left _ (by simp)
def pt_one (N : ℕ) (h : 0 < N) : pt N N = 1 := by
  refine projIcc_of_right_le _ ?_
  rw [div_self (by exact_mod_cast h.ne')]
def pt_dist (N k : ℕ) : dist (pt N (k + 1)) (pt N k) ≤ 1 / N := by
  rw [Subtype.dist_eq, Real.dist_eq]
  refine (abs_projIcc_sub_projIcc _).trans ?_
  rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]

def cyc_compact (g : SpatialEmbedding n) {k : ℕ} (c : Fin (k + 3) ↪ Fin n) : IsCompact (cycleImage g c) := by
  unfold cycleImage
  refine isCompact_iUnion fun i => ?_
  rw [epc_range]
  exact isCompact_range (epc_cont g _ _)

def mem_cyc (g : SpatialEmbedding n) {k : ℕ} (c : Fin (k + 3) ↪ Fin n) (i : Fin (k + 3)) (t : I) :
    epc g (c i) (c (i + 1)) t ∈ cycleImage g c := by
  unfold cycleImage
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  rw [epc_range]; exact ⟨t, rfl⟩

abbrev Idx (n : ℕ) : Type := Σ kl : Fin 2 × Fin 2, (Fin (kl.1.val + 3) ↪ Fin n) × (Fin (kl.2.val + 3) ↪ Fin n)

def topo (g : SpatialEmbedding n) : ∃ (S : Finset E) (π : E → E) (N : ℕ) (ep : Fin n → Fin n → ℕ → E),
    GP S π ∧ Sys S n N g.vertex ep ∧ ∀ (k l : Fin 2) (c : Fin (k.val + 3) ↪ Fin n) (e : Fin (l.val + 3) ↪ Fin n),
      BallSeparates (cycleImage g c) (cycleImage g e) → lc π ep N c e = 0 := by
  classical
  have hs : ∀ i : Idx n, ∃ (ray : E → I → E) (o : E) (c : ℝ), 0 < c ∧
      (BallSeparates (cycleImage g i.2.1) (cycleImage g i.2.2) → 
      (∀ x ∈ cycleImage g i.2.1, ray x 1 = x) ∧ (∀ x ∈ cycleImage g i.2.1, ray x 0 = o) ∧
      (∀ x ∈ cycleImage g i.2.1, ∀ t, ∀ b ∈ cycleImage g i.2.2, c ≤ dist (ray x t) b) ∧
      ∀ ε > 0, ∃ η > 0, ∀ x ∈ cycleImage g i.2.1, ∀ x' ∈ cycleImage g i.2.1, ∀ t t', dist x x' < η → dist t t' < η →
        dist (ray x t) (ray x' t') < ε) := by
    intro i
    by_cases hb : BallSeparates (cycleImage g i.2.1) (cycleImage g i.2.2)
    · obtain ⟨ray, o, c, hc, h1, h2, h3, h4⟩ := sep _ _ (cyc_compact g i.2.1) (cyc_compact g i.2.2) hb
      exact ⟨ray, o, c, hc, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨fun x _ => x, 0, 1, one_pos, fun h => absurd h hb⟩
  choose ray o c hc hp using hs
  obtain ⟨δ', hδ', hδc⟩ := finmin c hc
  obtain ⟨δ, hδ, hδ8⟩ : ∃ δ > 0, 8 * δ ≤ δ' := ⟨δ' / 8, by positivity, by linarith⟩
  have hη : ∀ i : Idx n, ∃ η > 0, (BallSeparates (cycleImage g i.2.1) (cycleImage g i.2.2) →
      ∀ x ∈ cycleImage g i.2.1, ∀ x' ∈ cycleImage g i.2.1, ∀ t t', dist x x' < η → dist t t' < η →
        dist (ray i x t) (ray i x' t') < δ) := by
    intro i
    by_cases hb : BallSeparates (cycleImage g i.2.1) (cycleImage g i.2.2)
    · obtain ⟨η, h1, h2⟩ := (hp i hb).2.2.2 δ hδ
      exact ⟨η, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => absurd h hb⟩
  choose η hη0 hη1 using hη
  obtain ⟨η1, hη1p, hη1l⟩ := finmin η hη0
  obtain ⟨η2, hη2p, hη2a, hη2b⟩ : ∃ η2 > 0, η2 ≤ η1 ∧ η2 ≤ δ := ⟨min η1 δ, lt_min hη1p hδ, min_le_left _ _, min_le_right _ _⟩
  have hunif : ∀ p : Fin n × Fin n, ∃ θ > 0, ∀ s t, dist s t < θ → dist (epc g p.1 p.2 s) (epc g p.1 p.2 t) < η2 := by
    intro p
    obtain ⟨θ, h1, h2⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (epc_cont g p.1 p.2)) η2 hη2p
    exact ⟨θ, h1, fun s t h => h2 h⟩
  choose θ hθ0 hθ1 using hunif
  obtain ⟨θ1, hθ1p, hθ1l⟩ := finmin θ hθ0
  obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (lt_min hθ1p hη2p)
  obtain ⟨N, hN⟩ : ∃ N, N = N' + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hNd : (1 : ℝ) / N < min θ1 η2 := by rw [hN]; push_cast; exact hN'
  let ep : Fin n → Fin n → ℕ → E := fun u v k => epc g u v (pt N k)
  let F1 : Fin n × Fin n × Fin (N + 1) → E := fun p => ep p.1 p.2.1 p.2.2
  let F2 : Idx n × Fin n × Fin n × Fin (N + 1) × Fin (N + 1) → E := fun p =>
    ray p.1 (ep p.2.1 p.2.2.1 p.2.2.2.1) (pt N p.2.2.2.2)
  let S : Finset E := (Set.finite_range F1).toFinset ∪ (Set.finite_range F2).toFinset
  have hS1 : ∀ u v k, k ≤ N → ep u v k ∈ S := by
    intro u v k hk
    refine Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨(u, v, ⟨k, by omega⟩), rfl⟩)
  have hS2 : ∀ i u v k m, k ≤ N → m ≤ N → ray i (ep u v k) (pt N m) ∈ S := by
    intro i u v k m hk hm
    refine Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨(i, u, v, ⟨k, by omega⟩, ⟨m, by omega⟩), rfl⟩)
  obtain ⟨π, hπ, hg3, hg4⟩ := generic S hδ
  have G : GP S π := ⟨hg3, hg4⟩
  have hep : ∀ u v r, dist (ep u v (r + 1)) (ep u v r) < η2 := by
    intro u v r
    exact hθ1 (u, v) _ _ ((pt_dist N r).trans_lt (hNd.trans_le ((min_le_left _ _).trans (hθ1l (u, v)))))
  have hpt : ∀ r, dist (pt N (r + 1)) (pt N r) < η2 := fun r => (pt_dist N r).trans_lt (hNd.trans_le (min_le_right _ _))
  have Y : Sys S n N g.vertex ep := by
    refine ⟨hS1, ?_, ?_, ?_⟩
    · intro u v; simp only [ep]; rw [epc_symm]
    · intro u v huv
      simp only [ep, pt_zero, pt_one N hN0]
      exact epc_ends g u v huv
    · intro u v w z uv wz uw uz vw vz i _ j _
      exact epc_disj g u v w z uv wz uw uz vw vz _ _
  refine ⟨S, π, N, ep, G, Y, ?_⟩
  intro k l a e hb
  let i : Idx n := ⟨(k, l), (a, e)⟩
  obtain ⟨h1, h2, h3, -⟩ := hp i hb
  have h4 := hη1 i hb
  have hmem : ∀ j m, ep (a j) (a (j + 1)) m ∈ cycleImage g a := fun j m => mem_cyc g a j _
  have hη2i : η2 ≤ η i := hη2a.trans (hη1l i)
  have hηi : 0 < η i := hη0 i
  refine Y.lcz G hπ a e (fun u v r _ => (hep u v r).trans_le hη2b) (fun x t => ray i x (pt N t)) (o i) ?_ ?_ ?_ ?_ ?_
  · intro j m _
    simp only [pt_zero]
    exact h2 _ (hmem j m)
  · intro j m _
    simp only [pt_one N hN0]
    exact h1 _ (hmem j m)
  · intro j m hm t ht
    exact hS2 i _ _ m t hm ht
  · intro j m _ t _
    refine ⟨?_, ?_, ?_⟩
    · exact h4 _ (hmem j m) _ (hmem j m) _ _ (by rw [dist_self]; exact hηi) ((hpt t).trans_le hη2i)
    · exact h4 _ (hmem j (m + 1)) _ (hmem j m) _ _ ((hep _ _ m).trans_le hη2i) (by rw [dist_self]; exact hηi)
    · exact h4 _ (hmem j (m + 1)) _ (hmem j m) _ _ ((hep _ _ m).trans_le hη2i) ((hpt t).trans_le hη2i)
  · intro j m _ t _ j' r _
    refine (hδ8.trans (hδc i)).trans ?_
    exact h3 _ (hmem j m) _ _ (mem_cyc g e j' _)

def notLinkless (T : Tournament n) (hφ : ∃ φ : Fin 15 → Fin n, Function.Injective φ ∧
      ∀ i j, Rr i j = true → T.arc (φ i) (φ j)) : ¬ IsLinkless T := by
  rintro ⟨g, hg⟩
  obtain ⟨φ, hφ, harc⟩ := hφ
  obtain ⟨S, π, N, ep, G, Y, ht⟩ := topo g
  have hcyc : ∀ (k l : Fin 2) (c : Fin (k.val + 3) ↪ Fin n) (e : Fin (l.val + 3) ↪ Fin n),
      IsDirectedCycle T c → IsDirectedCycle T e → (∀ i j, c i ≠ e j) → lc π ep N c e = 0 := by
    intro k l c e hc he hd
    have hdis : Disjoint (range c) (range e) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact hd i j hj.symm
    rcases hg _ _ c e hc he hdis with h | h
    · exact ht k l c e h
    · rw [Y.lc_symm G c e hd]; exact ht l k e c h
  let v : Fin 6 → Fin n := fun i => φ ⟨i.val, by omega⟩
  have hv : Function.Injective v := fun i j h => by
    have := hφ h
    simpa [Fin.ext_iff] using this
  have hvn : ∀ (i : Fin 6) (j : Fin 15), 6 ≤ j.val → v i ≠ φ j := by
    intro i j hj h
    have := hφ h
    have := congrArg Fin.val this
    simp only at this; omega
  have a1 : ∀ i, T.arc (v i) (φ 6) := fun i => harc _ _ (by revert i; decide)
  have a2 : ∀ i, T.arc (φ 7) (v i) := fun i => harc _ _ (by revert i; decide)
  have a3 : ∀ i, T.arc (v i) (φ 8) := fun i => harc _ _ (by revert i; decide)
  have a4 : ∀ i, T.arc (φ 9) (v i) := fun i => harc _ _ (by revert i; decide)
  have a5 : T.arc (φ 6) (φ 7) := harc _ _ (by decide)
  have a6 : T.arc (φ 8) (φ 9) := harc _ _ (by decide)
  have step2 : ∀ (l : Fin 2) (e : Fin (l.val + 3) ↪ Fin n), IsDirectedCycle T e → ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      (∀ j, e j ≠ v a ∧ e j ≠ v b ∧ e j ≠ v c ∧ e j ≠ φ 6 ∧ e j ≠ φ 7) →
      tri3 (fun u w => ∑ j, lk π ep N u w (e j) (e (j + 1))) (v a) (v b) (v c) = 0 := by
    intro l e he a b c ab ac bc hne
    refine tri_of _ (φ 6) (φ 7) _ _ _ (hv.ne ab) (hv.ne ac) (hv.ne bc) ?_ ?_ ?_
    · intro u hu
      obtain ⟨x, rfl⟩ : ∃ x, u = v x := by rcases hu with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨cc, h1, h2, h3⟩ := triC T (v x) (φ 6) (φ 7) (a1 x) a5 (a2 x)
      beta_reduce
      rw [← h3 (fun u w => ∑ j, lk π ep N u w (e j) (e (j + 1)))]
      refine hcyc 0 l cc e h1 he fun i j h => ?_
      have := hne j
      rw [← h] at this
      rcases h2 i with h' | h' | h' <;> rw [h'] at this <;> simp at this
      rcases hu with hu | hu | hu <;> simp [hu] at this
    · intro u w huw hu hw
      obtain ⟨x, rfl⟩ : ∃ x, u = v x := by rcases hu with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨y, rfl⟩ : ∃ x, w = v x := by rcases hw with h | h | h <;> exact ⟨_, h⟩
      have aux : ∀ x y, (v x = v a ∨ v x = v b ∨ v x = v c) → (v y = v a ∨ v y = v b ∨ v y = v c) → T.arc (v x) (v y) →
          (∑ j, lk π ep N (v x) (v y) (e j) (e (j + 1))) + (∑ j, lk π ep N (v y) (φ 6) (e j) (e (j + 1))) +
          (∑ j, lk π ep N (φ 6) (φ 7) (e j) (e (j + 1))) + (∑ j, lk π ep N (φ 7) (v x) (e j) (e (j + 1))) = 0 := by
        intro x y hu hw hxy
        obtain ⟨cc, h1, h2, h3⟩ := quadC T (v x) (v y) (φ 6) (φ 7) hxy (a1 y) a5 (a2 x) (hvn _ _ (by decide)) (hvn _ _ (by decide))
        rw [← h3 (fun u w => ∑ j, lk π ep N u w (e j) (e (j + 1)))]
        refine hcyc 1 l cc e h1 he fun i j h => ?_
        have := hne j
        rw [← h] at this
        rcases h2 i with h' | h' | h' | h' <;> rw [h'] at this <;> simp at this
        · rcases hu with hu | hu | hu <;> simp [hu] at this
        · rcases hw with hu | hu | hu <;> simp [hu] at this
      by_cases hxy : T.arc (v x) (v y)
      · exact Or.inl (aux x y hu hw hxy)
      · exact Or.inr (aux y x hw hu (Tournament.tot T huw hxy))
    · intro u w
      exact Finset.sum_congr rfl fun j _ => Y.lk_symm1 _ _ _ _
  refine Y.CG G v hv g.vertex_injective ?_
  intro a b c d e f hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true, List.nodup_nil] at hnd
  obtain ⟨⟨ab, ac, ad, ae, af⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩, ⟨de, df⟩, ef⟩ := hnd
  have hp67 : ∀ (i j : Fin 15), i ≠ j → φ i ≠ φ j := fun i j h => hφ.ne h
  have fin : tri3 (fun z w => tri3 (fun x y => lk π ep N x y z w) (v a) (v b) (v c)) (v d) (v e) (v f) = 0 := by
    have hD : ∀ u, u = v d ∨ u = v e ∨ u = v f → u ≠ v a ∧ u ≠ v b ∧ u ≠ v c ∧ u ≠ φ 6 ∧ u ≠ φ 7 := by
      rintro u (rfl | rfl | rfl)
      · exact ⟨hv.ne (Ne.symm ad), hv.ne (Ne.symm bd), hv.ne (Ne.symm cd), hvn _ _ (by decide), hvn _ _ (by decide)⟩
      · exact ⟨hv.ne (Ne.symm ae), hv.ne (Ne.symm be), hv.ne (Ne.symm ce), hvn _ _ (by decide), hvn _ _ (by decide)⟩
      · exact ⟨hv.ne (Ne.symm af), hv.ne (Ne.symm bf), hv.ne (Ne.symm cf), hvn _ _ (by decide), hvn _ _ (by decide)⟩
    have h8 : φ 8 ≠ v a ∧ φ 8 ≠ v b ∧ φ 8 ≠ v c ∧ φ 8 ≠ φ 6 ∧ φ 8 ≠ φ 7 :=
      ⟨(hvn _ _ (by decide)).symm, (hvn _ _ (by decide)).symm, (hvn _ _ (by decide)).symm, hp67 _ _ (by decide), hp67 _ _ (by decide)⟩
    have h9 : φ 9 ≠ v a ∧ φ 9 ≠ v b ∧ φ 9 ≠ v c ∧ φ 9 ≠ φ 6 ∧ φ 9 ≠ φ 7 :=
      ⟨(hvn _ _ (by decide)).symm, (hvn _ _ (by decide)).symm, (hvn _ _ (by decide)).symm, hp67 _ _ (by decide), hp67 _ _ (by decide)⟩
    refine tri_of _ (φ 8) (φ 9) _ _ _ (hv.ne de) (hv.ne df) (hv.ne ef) ?_ ?_ ?_
    · intro u hu
      have hDu := hD u hu
      obtain ⟨x, rfl⟩ : ∃ x, u = v x := by rcases hu with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨cc, h1, h2, h3⟩ := triC T (v x) (φ 8) (φ 9) (a3 x) a6 (a4 x)
      have := step2 0 cc h1 a b c ab ac bc (fun j => by rcases h2 j with h | h | h <;> rw [h] <;> assumption)
      unfold tri3 at this ⊢
      have e1 := h3 (fun z w => lk π ep N (v a) (v b) z w)
      have e2 := h3 (fun z w => lk π ep N (v a) (v c) z w)
      have e3 := h3 (fun z w => lk π ep N (v b) (v c) z w)
      beta_reduce at e1 e2 e3 this
      have e0 := (congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) e3).symm.trans this
      beta_reduce at e0
      linear_combination e0
    · intro u w huw hu hw
      have aux : ∀ u w, (u = v d ∨ u = v e ∨ u = v f) → (w = v d ∨ w = v e ∨ w = v f) → T.arc u w →
          tri3 (fun x y => lk π ep N x y u w) (v a) (v b) (v c) + tri3 (fun x y => lk π ep N x y w (φ 8)) (v a) (v b) (v c) +
          tri3 (fun x y => lk π ep N x y (φ 8) (φ 9)) (v a) (v b) (v c) + tri3 (fun x y => lk π ep N x y (φ 9) u) (v a) (v b) (v c) = 0 := by
        intro u w hu hw huw
        have hDu := hD u hu
        have hDw := hD w hw
        obtain ⟨x, rfl⟩ : ∃ x, u = v x := by rcases hu with h | h | h <;> exact ⟨_, h⟩
        obtain ⟨y, rfl⟩ : ∃ x, w = v x := by rcases hw with h | h | h <;> exact ⟨_, h⟩
        obtain ⟨cc, h1, h2, h3⟩ := quadC T (v x) (v y) (φ 8) (φ 9) huw (a3 y) a6 (a4 x) (hvn _ _ (by decide)) (hvn _ _ (by decide))
        have := step2 1 cc h1 a b c ab ac bc (fun j => by rcases h2 j with h | h | h | h <;> rw [h] <;> assumption)
        unfold tri3 at this ⊢
        have e1 := h3 (fun z w => lk π ep N (v a) (v b) z w)
        have e2 := h3 (fun z w => lk π ep N (v a) (v c) z w)
        have e3 := h3 (fun z w => lk π ep N (v b) (v c) z w)
        beta_reduce at e1 e2 e3 this
        have e0 := (congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) e3).symm.trans this
        beta_reduce at e0
        linear_combination e0
      by_cases hxy : T.arc u w
      · exact Or.inl (aux u w hu hw hxy)
      · exact Or.inr (aux w u hw hu (Tournament.tot T huw hxy))
    · intro z w
      unfold tri3
      beta_reduce
      rw [Y.lk_symm2 (v a) (v b) z w, Y.lk_symm2 (v a) (v c) z w, Y.lk_symm2 (v b) (v c) z w]
  rw [← fin]
  unfold tri3; ring

end

end OMA.Aux65

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_06565.main := by
  exact OMA.Aux65.limit fun n => OMA.Aux65.count_main fun T h => OMA.Aux65.notLinkless T h
