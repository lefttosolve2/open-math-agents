import OMAReductions.R_mo_458525_R1

open OMA.S_mo_458525

namespace OMA_mo_458525_H2

/-! ### Part 1: Polygon Dissections and Apex-Dissection Graphs -/

def isChord (m : ℕ) (i j : Fin m) : Prop :=
  i.val + 2 ≤ j.val ∧ ¬ (i.val = 0 ∧ j.val + 1 = m)

instance (m : ℕ) (i j : Fin m) : Decidable (isChord m i j) := by
  unfold isChord; infer_instance

def crosses {m : ℕ} (e₁ e₂ : Fin m × Fin m) : Prop :=
  (e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val) ∨
  (e₂.1.val < e₁.1.val ∧ e₁.1.val < e₂.2.val ∧ e₂.2.val < e₁.2.val)

instance {m : ℕ} (e₁ e₂ : Fin m × Fin m) : Decidable (crosses e₁ e₂) := by
  unfold crosses; infer_instance

def IsDissection (m : ℕ) (D : Finset (Fin m × Fin m)) : Prop :=
  (∀ e ∈ D, isChord m e.1 e.2) ∧ ∀ e₁ ∈ D, ∀ e₂ ∈ D, ¬ crosses e₁ e₂

instance (m : ℕ) (D : Finset (Fin m × Fin m)) : Decidable (IsDissection m D) := by
  unfold IsDissection; infer_instance

def cycleAdj (m : ℕ) (i j : Fin m) : Prop :=
  (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val

instance (m : ℕ) (i j : Fin m) : Decidable (cycleAdj m i j) := by
  unfold cycleAdj; infer_instance

lemma cycleAdj_symm {m : ℕ} {i j : Fin m} (h : cycleAdj m i j) : cycleAdj m j i := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma cycleAdj_irrefl {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : ¬ cycleAdj m i i := by
  rintro (h | h) <;>
  · have hi := i.isLt
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have h2 : i.val + 1 = m := by omega
      rw [h2, Nat.mod_self] at h; omega

def outerGraph (m : ℕ) (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) : SimpleGraph (Fin m) where
  Adj i j := cycleAdj m i j ∨ (i, j) ∈ D ∨ (j, i) ∈ D
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h
    · exact Or.inl (cycleAdj_symm h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun i h => by
    rcases h with h | h | h
    · exact cycleAdj_irrefl (by omega) i h
    · have h1 := (hD (i, i) h).1; dsimp at h1; omega
    · have h1 := (hD (i, i) h).1; dsimp at h1; omega⟩

def apexV (m : ℕ) : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩

def apexGraph (m : ℕ) (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) (A : Finset (Fin m)) : SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    if hu : u.val < m then
      if hv : v.val < m then
        (outerGraph m hm D hD).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else
        ⟨u.val, hu⟩ ∈ A
    else
      if hv : v.val < m then
        ⟨v.val, hv⟩ ∈ A
      else
        False
  symm := ⟨fun u v h => by
    by_cases hu : u.val < m <;> by_cases hv : v.val < m <;>
      simp only [hu, hv, dite_true, dite_false] at h ⊢
    · exact (outerGraph m hm D hD).symm.symm _ _ h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    by_cases hu : u.val < m <;> simp only [hu, dite_true, dite_false] at h
    · exact (outerGraph m hm D hD).loopless.irrefl ⟨u.val, hu⟩ h⟩

/-! ### Part 2: Parabola Plane Drawing -/

noncomputable def parabolaPt (m : ℕ) (u : Fin (m + 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if u.val < m then
    ![((u.val + 1 : ℕ) : ℝ), (((u.val + 1 : ℕ) : ℝ)) ^ 2]
  else
    ![0, -(((m + 1 : ℕ) : ℝ)) ^ 2])

lemma parabolaPt_fst_lt {m : ℕ} (u : Fin (m + 1)) (hu : u.val < m) :
    parabolaPt m u 0 = ((u.val + 1 : ℕ) : ℝ) := by
  simp [parabolaPt, hu]

lemma parabolaPt_snd_lt {m : ℕ} (u : Fin (m + 1)) (hu : u.val < m) :
    parabolaPt m u 1 = (((u.val + 1 : ℕ) : ℝ)) ^ 2 := by
  simp [parabolaPt, hu]

lemma parabolaPt_fst_apex {m : ℕ} (u : Fin (m + 1)) (hu : ¬ u.val < m) :
    parabolaPt m u 0 = 0 := by
  simp [parabolaPt, hu]

lemma parabolaPt_snd_apex {m : ℕ} (u : Fin (m + 1)) (hu : ¬ u.val < m) :
    parabolaPt m u 1 = -(((m + 1 : ℕ) : ℝ)) ^ 2 := by
  simp [parabolaPt, hu]

lemma parabolaPt_injective (m : ℕ) : Function.Injective (parabolaPt m) := by
  intro u v huv
  have h0 : parabolaPt m u 0 = parabolaPt m v 0 := congrArg (fun p => p 0) huv
  by_cases hu : u.val < m <;> by_cases hv : v.val < m
  · rw [parabolaPt_fst_lt u hu, parabolaPt_fst_lt v hv] at h0
    have hnat : u.val + 1 = v.val + 1 := Nat.cast_inj.mp h0
    exact Fin.ext (by omega)
  · rw [parabolaPt_fst_lt u hu, parabolaPt_fst_apex v hv] at h0
    have : (0 : ℝ) < ((u.val + 1 : ℕ) : ℝ) := by positivity
    linarith
  · rw [parabolaPt_fst_apex u hu, parabolaPt_fst_lt v hv] at h0
    have : (0 : ℝ) < ((v.val + 1 : ℕ) : ℝ) := by positivity
    linarith
  · exact Fin.ext (by omega)

lemma openSegment_coords {p q x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openSegment ℝ p q) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧
      x 0 = s * p 0 + t * q 0 ∧ x 1 = s * p 1 + t * q 1 := by
  rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
  exact ⟨s, t, hs, ht, hst, by simp, by simp⟩

lemma residual_poly_seg {m : ℕ} {a b : Fin (m + 1)} (ha : a.val < m) (hb : b.val < m)
    (hab : a ≠ b) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openSegment ℝ (parabolaPt m a) (parabolaPt m b)) :
    0 < x 1 - (x 0) ^ 2 ∧
    x 1 - (x 0) ^ 2 = (x 0 - parabolaPt m a 0) * (parabolaPt m b 0 - x 0) ∧
    (a.val < b.val → parabolaPt m a 0 < x 0 ∧ x 0 < parabolaPt m b 0) := by
  obtain ⟨s, t, hs, ht, hst, hx0, hx1⟩ := openSegment_coords hx
  have hpa : parabolaPt m a 1 = (parabolaPt m a 0) ^ 2 := by
    rw [parabolaPt_fst_lt a ha, parabolaPt_snd_lt a ha]
  have hpb : parabolaPt m b 1 = (parabolaPt m b 0) ^ 2 := by
    rw [parabolaPt_fst_lt b hb, parabolaPt_snd_lt b hb]
  have hne : parabolaPt m a 0 ≠ parabolaPt m b 0 := by
    rw [parabolaPt_fst_lt a ha, parabolaPt_fst_lt b hb]
    intro heq
    have : a.val + 1 = b.val + 1 := Nat.cast_inj.mp heq
    exact hab (Fin.ext (by omega))
  have hid1 : x 1 - (x 0) ^ 2 = s * t * (parabolaPt m a 0 - parabolaPt m b 0) ^ 2 := by
    rw [hx0, hx1, hpa, hpb]
    have h1 : s = 1 - t := by linarith
    rw [h1]; ring
  have hid2 : x 1 - (x 0) ^ 2 = (x 0 - parabolaPt m a 0) * (parabolaPt m b 0 - x 0) := by
    rw [hx0, hx1, hpa, hpb]
    have h1 : s = 1 - t := by linarith
    rw [h1]; ring
  refine ⟨?_, hid2, ?_⟩
  · rw [hid1]
    have hsq : 0 < (parabolaPt m a 0 - parabolaPt m b 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  · intro hlt
    have hltR : parabolaPt m a 0 < parabolaPt m b 0 := by
      rw [parabolaPt_fst_lt a ha, parabolaPt_fst_lt b hb]
      exact Nat.cast_lt.mpr (by omega)
    rw [hx0]
    have h1 : s = 1 - t := by linarith
    rw [h1]
    constructor <;> nlinarith

lemma residual_apex_seg {m : ℕ} {a b : Fin (m + 1)} (ha : ¬ a.val < m) (hb : b.val < m)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openSegment ℝ (parabolaPt m a) (parabolaPt m b)) :
    x 1 - (x 0) ^ 2 < 0 ∧ 0 < x 0 := by
  obtain ⟨s, t, hs, ht, hst, hx0, hx1⟩ := openSegment_coords hx
  rw [parabolaPt_fst_apex a ha, parabolaPt_fst_lt b hb] at hx0
  rw [parabolaPt_snd_apex a ha, parabolaPt_snd_lt b hb] at hx1
  have hxb_pos : (0 : ℝ) < ((b.val + 1 : ℕ) : ℝ) := by positivity
  have hxb_le : ((b.val + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : b.val + 1 < m + 1)
  have hsq : (((b.val + 1 : ℕ) : ℝ)) ^ 2 < (((m + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
  constructor
  · rw [hx0, hx1]
    have h1 : s = 1 - t := by linarith
    have hid : s * -(((m + 1 : ℕ) : ℝ)) ^ 2 + t * (((b.val + 1 : ℕ) : ℝ)) ^ 2 -
        (s * 0 + t * ((b.val + 1 : ℕ) : ℝ)) ^ 2 =
        s * (t * (((b.val + 1 : ℕ) : ℝ)) ^ 2 - (((m + 1 : ℕ) : ℝ)) ^ 2) := by
      rw [h1]; ring
    rw [hid]
    have : t * (((b.val + 1 : ℕ) : ℝ)) ^ 2 - (((m + 1 : ℕ) : ℝ)) ^ 2 < 0 := by nlinarith
    nlinarith
  · rw [hx0]; nlinarith

lemma apex_seg_disjoint {m : ℕ} {a b c : Fin (m + 1)}
    (ha : ¬ a.val < m) (hb : b.val < m) (hc : c.val < m) (hbc : b ≠ c) :
    Disjoint (openSegment ℝ (parabolaPt m a) (parabolaPt m b))
             (openSegment ℝ (parabolaPt m a) (parabolaPt m c)) := by
  rw [Set.disjoint_left]
  intro x hxb hxc
  obtain ⟨s1, t1, hs1, ht1, hst1, hx01, hx11⟩ := openSegment_coords hxb
  obtain ⟨s2, t2, hs2, ht2, hst2, hx02, hx12⟩ := openSegment_coords hxc
  rw [parabolaPt_fst_apex a ha, parabolaPt_fst_lt b hb] at hx01
  rw [parabolaPt_snd_apex a ha, parabolaPt_snd_lt b hb] at hx11
  rw [parabolaPt_fst_apex a ha, parabolaPt_fst_lt c hc] at hx02
  rw [parabolaPt_snd_apex a ha, parabolaPt_snd_lt c hc] at hx12
  set xb : ℝ := ((b.val + 1 : ℕ) : ℝ)
  set xc : ℝ := ((c.val + 1 : ℕ) : ℝ)
  set M : ℝ := (((m + 1 : ℕ) : ℝ)) ^ 2
  have hxb_pos : 0 < xb := by positivity
  have hxc_pos : 0 < xc := by positivity
  have hxb_lt : xb < ((m + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hxc_lt : xc < ((m + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hM_gt : xb * xc < M := by nlinarith
  have hne : xb ≠ xc := by
    intro heq
    have : b.val + 1 = c.val + 1 := Nat.cast_inj.mp heq
    exact hbc (Fin.ext (by omega))
  have hs1_eq : s1 = 1 - t1 := by linarith
  have hs2_eq : s2 = 1 - t2 := by linarith
  have h0eq : t1 * xb = t2 * xc := by linarith
  have h1eq : (1 - t1) * (-M) + t1 * xb ^ 2 = (1 - t2) * (-M) + t2 * xc ^ 2 := by
    rw [← hs1_eq, ← hs2_eq]; linarith
  have hkey : (t1 - t2) * M + t1 * xb ^ 2 - t2 * xc ^ 2 = 0 := by linarith
  have hmul : t1 * xb * (xb - xc) * (xb * xc - M) = 0 := by
    have h2 : (t1 - t2) * (xb * xc) = t1 * xb * (xc - xb) := by
      calc (t1 - t2) * (xb * xc) = t1 * xb * xc - t2 * xc * xb := by ring
        _ = t1 * xb * xc - t1 * xb * xb := by rw [← h0eq]
        _ = t1 * xb * (xc - xb) := by ring
    have h3 : (t1 * xb ^ 2 - t2 * xc ^ 2) * (xb * xc) = t1 * xb * (xb - xc) * (xb * xc) := by
      calc (t1 * xb ^ 2 - t2 * xc ^ 2) * (xb * xc)
          = (t1 * xb * xb - t2 * xc * xc) * (xb * xc) := by ring
        _ = (t1 * xb * xb - t1 * xb * xc) * (xb * xc) := by rw [← h0eq]
        _ = t1 * xb * (xb - xc) * (xb * xc) := by ring
    have h4 : ((t1 - t2) * M + (t1 * xb ^ 2 - t2 * xc ^ 2)) * (xb * xc) = 0 := by
      have : (t1 - t2) * M + (t1 * xb ^ 2 - t2 * xc ^ 2) = 0 := by linarith
      rw [this, zero_mul]
    linear_combination h4 - M * h2 - h3
  have hpos1 : 0 < t1 * xb := by positivity
  have hne2 : xb - xc ≠ 0 := sub_ne_zero.mpr hne
  have hne3 : xb * xc - M ≠ 0 := ne_of_lt (sub_neg.mpr hM_gt)
  rcases mul_eq_zero.mp hmul with h | h
  · rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact hne2 h
  · exact hne3 h

lemma outer_noncrossing {m : ℕ} {hm : 3 ≤ m} {D : Finset (Fin m × Fin m)}
    (hD : IsDissection m D) {a b c d : Fin m}
    (hab : (outerGraph m hm D hD.1).Adj a b)
    (hcd : (outerGraph m hm D hD.1).Adj c d)
    (h_ab : a.val < b.val) (h_cd : c.val < d.val) :
    ¬ ((a.val < c.val ∧ c.val < b.val ∧ b.val < d.val) ∨
       (c.val < a.val ∧ a.val < d.val ∧ d.val < b.val)) := by
  have hpair : ∀ x y : Fin m, (outerGraph m hm D hD.1).Adj x y → x.val < y.val →
      y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val + 1 = m) ∨ (x, y) ∈ D := by
    intro x y hxy hlt
    rcases hxy with (h | h) | h | h
    · by_cases hx : x.val + 1 < m
      · rw [Nat.mod_eq_of_lt hx] at h; exact Or.inl h.symm
      · have : x.val + 1 = m := by omega
        rw [this, Nat.mod_self] at h; omega
    · by_cases hy : y.val + 1 < m
      · rw [Nat.mod_eq_of_lt hy] at h; omega
      · have : y.val + 1 = m := by omega
        rw [this, Nat.mod_self] at h; exact Or.inr (Or.inl ⟨h.symm, this⟩)
    · exact Or.inr (Or.inr h)
    · have h1 := (hD.1 (y, x) h).1; dsimp at h1; omega
  rcases hpair a b hab h_ab with h1 | ⟨h1, h2⟩ | h1
  · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
  · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
  · rcases hpair c d hcd h_cd with h2 | ⟨h2, h3⟩ | h2
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
    · exact hD.2 (a, b) h1 (c, d) h2

lemma apexGraph_hasPlaneDrawing (m : ℕ) (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : IsDissection m D) (A : Finset (Fin m)) :
    HasPlaneDrawing (apexGraph m hm D hD.1 A) := by
  refine ⟨⟨parabolaPt m, parabolaPt_injective m⟩, ?_, ?_⟩
  · intro a b v hab hv
    dsimp only [Function.Embedding.coeFn_mk] at hv ⊢
    have hab_ne : a ≠ b := (apexGraph m hm D hD.1 A).ne_of_adj hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · have hres := (residual_poly_seg ha hb hab_ne hv).1
      by_cases hvlt : v.val < m
      · rw [parabolaPt_fst_lt v hvlt, parabolaPt_snd_lt v hvlt] at hres; linarith
      · rw [parabolaPt_fst_apex v hvlt, parabolaPt_snd_apex v hvlt] at hres
        have : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
        linarith
    · rw [openSegment_symm] at hv
      have ⟨hres, hx0⟩ := residual_apex_seg hb ha hv
      by_cases hvlt : v.val < m
      · rw [parabolaPt_fst_lt v hvlt, parabolaPt_snd_lt v hvlt] at hres; linarith
      · rw [parabolaPt_fst_apex v hvlt] at hx0; linarith
    · have ⟨hres, hx0⟩ := residual_apex_seg ha hb hv
      by_cases hvlt : v.val < m
      · rw [parabolaPt_fst_lt v hvlt, parabolaPt_snd_lt v hvlt] at hres; linarith
      · rw [parabolaPt_fst_apex v hvlt] at hx0; linarith
    · simp [apexGraph, ha, hb] at hab
  · intro a b c d hab hcd hne
    dsimp only [Function.Embedding.coeFn_mk]
    have hab_ne : a ≠ b := (apexGraph m hm D hD.1 A).ne_of_adj hab
    have hcd_ne : c ≠ d := (apexGraph m hm D hD.1 A).ne_of_adj hcd
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;>
      by_cases hc : c.val < m <;> by_cases hd : d.val < m
    · -- Both polygon edges
      have hpoly : ∀ a' b' c' d' : Fin (m + 1),
          (ha' : a'.val < m) → (hb' : b'.val < m) → (hc' : c'.val < m) → (hd' : d'.val < m) →
          (apexGraph m hm D hD.1 A).Adj a' b' → (apexGraph m hm D hD.1 A).Adj c' d' →
          a'.val < b'.val → c'.val < d'.val → ¬ (a' = c' ∧ b' = d') →
          Disjoint (openSegment ℝ (parabolaPt m a') (parabolaPt m b'))
                   (openSegment ℝ (parabolaPt m c') (parabolaPt m d')) := by
        intro a' b' c' d' ha' hb' hc' hd' hab' hcd' hlt1 hlt2 hneq
        rw [Set.disjoint_left]
        intro x hx1 hx2
        have h1 := residual_poly_seg ha' hb' (by intro h; subst h; omega) hx1
        have h2 := residual_poly_seg hc' hd' (by intro h; subst h; omega) hx2
        have ⟨hxa, hxb⟩ := h1.2.2 hlt1
        have ⟨hxc, hxd⟩ := h2.2.2 hlt2
        have heq : (x 0 - parabolaPt m a' 0) * (parabolaPt m b' 0 - x 0) =
            (x 0 - parabolaPt m c' 0) * (parabolaPt m d' 0 - x 0) := by linarith [h1.2.1, h2.2.1]
        have hab_out : (outerGraph m hm D hD.1).Adj ⟨a'.val, ha'⟩ ⟨b'.val, hb'⟩ := by
          simpa [apexGraph, ha', hb'] using hab'
        have hcd_out : (outerGraph m hm D hD.1).Adj ⟨c'.val, hc'⟩ ⟨d'.val, hd'⟩ := by
          simpa [apexGraph, hc', hd'] using hcd'
        have hnc := outer_noncrossing hD hab_out hcd_out hlt1 hlt2
        dsimp at hnc
        have ha_lt_d : a'.val < d'.val := by
          have : parabolaPt m a' 0 < parabolaPt m d' 0 := lt_trans hxa hxd
          rw [parabolaPt_fst_lt a' ha', parabolaPt_fst_lt d' hd'] at this
          have : a'.val + 1 < d'.val + 1 := Nat.cast_lt.mp this
          omega
        have hc_lt_b : c'.val < b'.val := by
          have : parabolaPt m c' 0 < parabolaPt m b' 0 := lt_trans hxc hxb
          rw [parabolaPt_fst_lt c' hc', parabolaPt_fst_lt b' hb'] at this
          have : c'.val + 1 < b'.val + 1 := Nat.cast_lt.mp this
          omega
        have hcase : (a'.val ≤ c'.val ∧ d'.val ≤ b'.val) ∨ (c'.val ≤ a'.val ∧ b'.val ≤ d'.val) := by
          omega
        rcases hcase with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
        · have hstrict : a'.val < c'.val ∨ d'.val < b'.val := by
            by_contra h
            push Not at h
            exact hneq ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          have h1R : parabolaPt m a' 0 ≤ parabolaPt m c' 0 := by
            rw [parabolaPt_fst_lt a' ha', parabolaPt_fst_lt c' hc']; exact Nat.cast_le.mpr (by omega)
          have h2R : parabolaPt m d' 0 ≤ parabolaPt m b' 0 := by
            rw [parabolaPt_fst_lt d' hd', parabolaPt_fst_lt b' hb']; exact Nat.cast_le.mpr (by omega)
          rcases hstrict with hlt | hlt
          · have h1S : parabolaPt m a' 0 < parabolaPt m c' 0 := by
              rw [parabolaPt_fst_lt a' ha', parabolaPt_fst_lt c' hc']; exact Nat.cast_lt.mpr (by omega)
            nlinarith
          · have h2S : parabolaPt m d' 0 < parabolaPt m b' 0 := by
              rw [parabolaPt_fst_lt d' hd', parabolaPt_fst_lt b' hb']; exact Nat.cast_lt.mpr (by omega)
            nlinarith
        · have hstrict : c'.val < a'.val ∨ b'.val < d'.val := by
            by_contra h
            push Not at h
            exact hneq ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          have h1R : parabolaPt m c' 0 ≤ parabolaPt m a' 0 := by
            rw [parabolaPt_fst_lt c' hc', parabolaPt_fst_lt a' ha']; exact Nat.cast_le.mpr (by omega)
          have h2R : parabolaPt m b' 0 ≤ parabolaPt m d' 0 := by
            rw [parabolaPt_fst_lt b' hb', parabolaPt_fst_lt d' hd']; exact Nat.cast_le.mpr (by omega)
          rcases hstrict with hlt | hlt
          · have h1S : parabolaPt m c' 0 < parabolaPt m a' 0 := by
              rw [parabolaPt_fst_lt c' hc', parabolaPt_fst_lt a' ha']; exact Nat.cast_lt.mpr (by omega)
            nlinarith
          · have h2S : parabolaPt m b' 0 < parabolaPt m d' 0 := by
              rw [parabolaPt_fst_lt b' hb', parabolaPt_fst_lt d' hd']; exact Nat.cast_lt.mpr (by omega)
            nlinarith
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hcd_ne) with h2 | h2
      · exact hpoly a b c d ha hb hc hd hab hcd h1 h2 (fun h => hne (Or.inl h))
      · rw [openSegment_symm ℝ (parabolaPt m c)]
        exact hpoly a b d c ha hb hd hc hab hcd.symm h1 h2 (fun ⟨h3, h4⟩ => hne (Or.inr ⟨h3, h4⟩))
      · rw [openSegment_symm ℝ (parabolaPt m a)]
        exact hpoly b a c d hb ha hc hd hab.symm hcd h1 h2 (fun ⟨h3, h4⟩ => hne (Or.inr ⟨h4, h3⟩))
      · rw [openSegment_symm ℝ (parabolaPt m a), openSegment_symm ℝ (parabolaPt m c)]
        exact hpoly b a d c hb ha hd hc hab.symm hcd.symm h1 h2 (fun ⟨h3, h4⟩ => hne (Or.inl ⟨h4, h3⟩))
    · -- poly vs apex
      rw [Set.disjoint_left]; intro x hx1 hx2
      rw [openSegment_symm] at hx2
      linarith [(residual_poly_seg ha hb hab_ne hx1).1, (residual_apex_seg hd hc hx2).1]
    · rw [Set.disjoint_left]; intro x hx1 hx2
      linarith [(residual_poly_seg ha hb hab_ne hx1).1, (residual_apex_seg hc hd hx2).1]
    · simp [apexGraph, hc, hd] at hcd
    · rw [Set.disjoint_left]; intro x hx1 hx2
      rw [openSegment_symm] at hx1
      linarith [(residual_poly_seg hc hd hcd_ne hx2).1, (residual_apex_seg hb ha hx1).1]
    · -- both apex: b = d = apex
      have hbd : b = d := Fin.ext (by omega)
      subst hbd
      rw [openSegment_symm ℝ (parabolaPt m a), openSegment_symm ℝ (parabolaPt m c)]
      exact apex_seg_disjoint hb ha hc (fun h => hne (Or.inl ⟨h, rfl⟩))
    · have hbc : b = c := Fin.ext (by omega)
      subst hbc
      rw [openSegment_symm ℝ (parabolaPt m a)]
      exact apex_seg_disjoint hb ha hd (fun h => hne (Or.inr ⟨h, rfl⟩))
    · simp [apexGraph, hc, hd] at hcd
    · rw [Set.disjoint_left]; intro x hx1 hx2
      linarith [(residual_poly_seg hc hd hcd_ne hx2).1, (residual_apex_seg ha hb hx1).1]
    · have had : a = d := Fin.ext (by omega)
      subst had
      rw [openSegment_symm ℝ (parabolaPt m c)]
      exact apex_seg_disjoint ha hb hc (fun h => hne (Or.inr ⟨rfl, h⟩))
    · have hac : a = c := Fin.ext (by omega)
      subst hac
      exact apex_seg_disjoint ha hb hd (fun h => hne (Or.inl ⟨rfl, h⟩))
    · simp [apexGraph, hc, hd] at hcd
    · simp [apexGraph, ha, hb] at hab
    · simp [apexGraph, ha, hb] at hab
    · simp [apexGraph, ha, hb] at hab
    · simp [apexGraph, ha, hb] at hab

/-! ### Part 3: 3-Connectivity, Cycle Rigidity, and Dihedral Bound -/

lemma mod_add_ne_self {m x k : ℕ} (hx : x < m) (hk0 : 0 < k) (hkm : k < m) :
    (x + k) % m ≠ x := by
  by_cases hlt : x + k < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have h1 : (x + k) % m = x + k - m := by
      have h2 : x + k = (x + k - m) + m := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]; omega

lemma mod_sub_add_cancel {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  by_cases hle : a ≤ b
  · have h1 : (b + m - a) % m = b - a := by
      have h2 : b + m - a = (b - a) + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · have h1 : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
    rw [h1, show a + (b + m - a) = b + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

lemma cycle_step_adj (m : ℕ) (hm : 3 ≤ m) (k : ℕ) :
    cycleAdj m ⟨k % m, Nat.mod_lt k (by omega)⟩ ⟨(k + 1) % m, Nat.mod_lt (k + 1) (by omega)⟩ := by
  left
  simp [Nat.add_mod]

lemma cycle_walk_avoid {m : ℕ} (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) (S : Finset (Fin m))
    (s0 : Fin m) (d : ℕ)
    (havoid : ∀ j ≤ d, (⟨(s0.val + j) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ S) :
    ((outerGraph m hm D hD).induce (S : Set (Fin m))ᶜ).Reachable
      ⟨s0, by
        have h0 := havoid 0 (Nat.zero_le d)
        have hfin : (⟨(s0.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = s0 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt s0.isLt])
        rwa [hfin] at h0⟩
      ⟨⟨(s0.val + d) % m, Nat.mod_lt _ (by omega)⟩, havoid d (le_refl d)⟩ := by
  induction d with
  | zero =>
    have h1 : (⟨(s0.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = s0 :=
      Fin.ext (by simp [Nat.mod_eq_of_lt s0.isLt])
    have h2 : (⟨⟨(s0.val + 0) % m, Nat.mod_lt _ (by omega)⟩, havoid 0 (le_refl 0)⟩ :
        ↥((S : Set (Fin m))ᶜ)) = ⟨s0, by
          have h0 := havoid 0 (Nat.zero_le 0)
          rwa [h1] at h0⟩ := Subtype.ext h1
    rw [h2]
  | succ d ih =>
    have hprev := ih (fun j hj => havoid j (by omega))
    refine hprev.trans (SimpleGraph.Adj.reachable ?_)
    show (outerGraph m hm D hD).Adj
      ⟨(s0.val + d) % m, Nat.mod_lt _ (by omega)⟩
      ⟨(s0.val + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩
    left
    have hstep := cycle_step_adj m hm (s0.val + d)
    simpa [Nat.add_assoc] using hstep

lemma outer_connected_minus_le_one {m : ℕ} (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) (S : Finset (Fin m)) (hS : S.card ≤ 1) :
    ((outerGraph m hm D hD).induce (S : Set (Fin m))ᶜ).Connected := by
  have hne : Nonempty ↥((S : Set (Fin m))ᶜ) := by
    have hlt : S.card < Fintype.card (Fin m) := by simp; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨x, hx.2⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, hne⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases hS0 : S = ∅
  · have hwalk := fun (w : Fin m) =>
      cycle_walk_avoid hm D hD S ⟨0, by omega⟩ w.val (fun j _ => by simp [hS0])
    have h1 : ((outerGraph m hm D hD).induce (S : Set (Fin m))ᶜ).Reachable
        ⟨⟨0, by omega⟩, by simp [hS0]⟩ ⟨u, hu⟩ := by
      have hu' : (⟨(0 + u.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = u :=
        Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      have := hwalk u
      convert this using 1; exact Subtype.ext hu'.symm
    have h2 : ((outerGraph m hm D hD).induce (S : Set (Fin m))ᶜ).Reachable
        ⟨⟨0, by omega⟩, by simp [hS0]⟩ ⟨v, hv⟩ := by
      have hv' : (⟨(0 + v.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v :=
        Fin.ext (by simp [Nat.mod_eq_of_lt v.isLt])
      have := hwalk v
      convert this using 1; exact Subtype.ext hv'.symm
    exact h1.symm.trans h2
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    have hSeq : S = {s} := by
      have h1 : ({s} : Finset (Fin m)) ⊆ S := Finset.singleton_subset_iff.mpr hs
      exact (Finset.eq_of_subset_of_card_le h1 (by simp; omega)).symm
    set s0 : Fin m := ⟨(s.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hs0 : s0 ∉ S := by
      rw [hSeq, Finset.mem_singleton]
      intro heq
      exact mod_add_ne_self s.isLt (by omega) (by omega) (congrArg Fin.val heq)
    have hreach : ∀ w : Fin m, (hw : w ∉ S) →
        ((outerGraph m hm D hD).induce (S : Set (Fin m))ᶜ).Reachable ⟨s0, hs0⟩ ⟨w, hw⟩ := by
      intro w hw
      have hws : w ≠ s := by rw [hSeq, Finset.mem_singleton] at hw; exact hw
      set d := (w.val + m - s0.val) % m
      have hsum : (s0.val + d) % m = w.val := mod_sub_add_cancel s0.isLt w.isLt
      have hd_lt : d < m - 1 := by
        have hd_m : d < m := Nat.mod_lt _ (by omega)
        by_contra hge
        have hd_eq : d = m - 1 := by omega
        rw [hd_eq] at hsum
        have hs_eq : (s0.val + (m - 1)) % m = s.val := by
          dsimp [s0]
          rw [Nat.mod_add_mod, show s.val + 1 + (m - 1) = s.val + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt s.isLt]
        exact hws (Fin.ext (by omega))
      have havoid : ∀ j ≤ d, (⟨(s0.val + j) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ S := by
        intro j hj
        rw [hSeq, Finset.mem_singleton]
        intro heq
        have hval : (s0.val + j) % m = s.val := congrArg Fin.val heq
        dsimp [s0] at hval
        rw [Nat.mod_add_mod, Nat.add_assoc] at hval
        exact mod_add_ne_self s.isLt (by omega) (by omega) hval
      have hwalk := cycle_walk_avoid hm D hD S s0 d havoid
      have hfin : (⟨(s0.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = w := Fin.ext hsum
      convert hwalk using 1
      exact Subtype.ext hfin.symm
    exact (hreach u hu).symm.trans (hreach v hv)

lemma outer_connected_minus_cycle_edge {m : ℕ} (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) {u v : Fin m} (huv : cycleAdj m u v) :
    ((outerGraph m hm D hD).induce ({u, v} : Set (Fin m))ᶜ).Connected := by
  have hmain : ∀ a b : Fin m, (a.val + 1) % m = b.val →
      ((outerGraph m hm D hD).induce (({a, b} : Finset (Fin m)) : Set (Fin m))ᶜ).Connected := by
    intro a b hab
    set s0 : Fin m := ⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hs0_ne_a : s0 ≠ a := by
      intro h
      have hval : (b.val + 1) % m = a.val := congrArg Fin.val h
      rw [← hab, Nat.mod_add_mod, Nat.add_assoc] at hval
      exact mod_add_ne_self a.isLt (by omega) (by omega) hval
    have hs0_ne_b : s0 ≠ b := by
      intro h
      exact mod_add_ne_self b.isLt (by omega) (by omega) (congrArg Fin.val h)
    have hs0 : s0 ∉ ({a, b} : Finset (Fin m)) := by simp [hs0_ne_a, hs0_ne_b]
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨s0, hs0⟩⟩⟩
    have hreach : ∀ w : Fin m, (hw : w ∉ ({a, b} : Finset (Fin m))) →
        ((outerGraph m hm D hD).induce (({a, b} : Finset (Fin m)) : Set (Fin m))ᶜ).Reachable
          ⟨s0, hs0⟩ ⟨w, hw⟩ := by
      intro w hw
      have hwa : w ≠ a := by intro h; subst h; simp at hw
      have hwb : w ≠ b := by intro h; subst h; simp at hw
      set d := (w.val + m - s0.val) % m
      have hsum : (s0.val + d) % m = w.val := mod_sub_add_cancel s0.isLt w.isLt
      have hs0_mod : ∀ k : ℕ, (s0.val + k) % m = (a.val + (2 + k)) % m := by
        intro k
        dsimp [s0]
        rw [Nat.mod_add_mod, ← hab, Nat.add_assoc, Nat.mod_add_mod]
        congr 1; omega
      have hd_lt : d < m - 2 := by
        have hd_m : d < m := Nat.mod_lt _ (by omega)
        by_contra hge
        have hcases : d = m - 1 ∨ d = m - 2 := by omega
        rcases hcases with hd1 | hd2
        · rw [hd1] at hsum
          have : (s0.val + (m - 1)) % m = b.val := by
            dsimp [s0]
            rw [Nat.mod_add_mod, show b.val + 1 + (m - 1) = b.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
          exact hwb (Fin.ext (by omega))
        · rw [hd2] at hsum
          have : (s0.val + (m - 2)) % m = a.val := by
            rw [hs0_mod, show 2 + (m - 2) = m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          exact hwa (Fin.ext (by omega))
      have havoid : ∀ j ≤ d,
          (⟨(s0.val + j) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ ({a, b} : Finset (Fin m)) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro heq
          have hval : (s0.val + j) % m = a.val := congrArg Fin.val heq
          rw [hs0_mod] at hval
          exact mod_add_ne_self a.isLt (by omega) (by omega) hval
        · intro heq
          have hval : (s0.val + j) % m = b.val := congrArg Fin.val heq
          dsimp [s0] at hval
          rw [Nat.mod_add_mod, Nat.add_assoc] at hval
          exact mod_add_ne_self b.isLt (by omega) (by omega) hval
      have hwalk := cycle_walk_avoid hm D hD {a, b} s0 d havoid
      have hfin : (⟨(s0.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = w := Fin.ext hsum
      have hfin' : (⟨⟨(s0.val + d) % m, Nat.mod_lt _ (by omega)⟩, havoid d (le_refl d)⟩ :
          ↥((({a, b} : Finset (Fin m)) : Set (Fin m))ᶜ)) = ⟨w, hw⟩ := Subtype.ext hfin
      exact hfin' ▸ hwalk
    intro ⟨x, hx⟩ ⟨y, hy⟩
    exact (hreach x hx).symm.trans (hreach y hy)
  rcases huv with h | h
  · have hset : (({u, v} : Finset (Fin m)) : Set (Fin m)) = ({u, v} : Set (Fin m)) := by simp
    rw [← hset]; exact hmain u v h
  · have hset : (({v, u} : Finset (Fin m)) : Set (Fin m)) = ({u, v} : Set (Fin m)) := by
      ext x; simp [or_comm]
    rw [← hset]; exact hmain v u h

lemma outer_disconnected_minus_chord {m : ℕ} (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : IsDissection m D) {u v : Fin m} (huv : (u, v) ∈ D) :
    ¬ ((outerGraph m hm D hD.1).induce ({u, v} : Set (Fin m))ᶜ).Connected := by
  have hch := hD.1 (u, v) huv
  dsimp [isChord] at hch
  intro hconn
  set w1 : Fin m := ⟨u.val + 1, by omega⟩
  have hw1 : w1 ∉ ({u, v} : Set (Fin m)) := by
    simp [w1, Fin.ext_iff]; omega
  have hw2_exists : ∃ w2 : Fin m, (w2.val < u.val ∨ v.val < w2.val) := by
    by_cases hu0 : u.val = 0
    · exact ⟨⟨m - 1, by omega⟩, Or.inr (by dsimp; omega)⟩
    · exact ⟨⟨0, by omega⟩, Or.inl (by dsimp; omega)⟩
  obtain ⟨w2, hw2_out⟩ := hw2_exists
  have hw2 : w2 ∉ ({u, v} : Set (Fin m)) := by
    simp [Fin.ext_iff]; omega
  have hreach := hconn.preconnected ⟨w1, hw1⟩ ⟨w2, hw2⟩
  obtain ⟨p⟩ := hreach
  have hstay : ∀ {x y : ↥(({u, v} : Set (Fin m))ᶜ)},
      ((outerGraph m hm D hD.1).induce ({u, v} : Set (Fin m))ᶜ).Walk x y →
      (u.val < x.val.val ∧ x.val.val < v.val) →
      (u.val < y.val.val ∧ y.val.val < v.val) := by
    intro x y walk
    induction walk with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      have hab_out : (outerGraph m hm D hD.1).Adj a.val b.val := hab
      have hb_ne : b.val ≠ u ∧ b.val ≠ v := by
        have := b.property
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
        exact this
      have hb_ne_val : b.val.val ≠ u.val ∧ b.val.val ≠ v.val :=
        ⟨fun h => hb_ne.1 (Fin.ext h), fun h => hb_ne.2 (Fin.ext h)⟩
      rcases hab_out with (hcyc | hcyc) | hd | hd
      · by_cases ha1 : a.val.val + 1 < m
        · rw [Nat.mod_eq_of_lt ha1] at hcyc; omega
        · have : a.val.val + 1 = m := by omega
          rw [this, Nat.mod_self] at hcyc; omega
      · by_cases hb1 : b.val.val + 1 < m
        · rw [Nat.mod_eq_of_lt hb1] at hcyc; omega
        · have : b.val.val + 1 = m := by omega
          rw [this, Nat.mod_self] at hcyc; omega
      · have hnc := hD.2 (u, v) huv (a.val, b.val) hd
        dsimp [crosses] at hnc
        have hch2 := (hD.1 (a.val, b.val) hd).1; dsimp at hch2
        omega
      · have hnc := hD.2 (u, v) huv (b.val, a.val) hd
        dsimp [crosses] at hnc
        have hch2 := (hD.1 (b.val, a.val) hd).1; dsimp at hch2
        omega
  have hbad := hstay p (by dsimp [w1]; omega)
  dsimp at hbad
  omega


/-! ### Part 3b: Dihedral Bound and Pigeonhole Graph Injection -/

open Classical in
lemma apexGraph_degree_apex (m : ℕ) (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) (A : Finset (Fin m)) :
    (apexGraph m hm D hD A).degree (apexV m) = A.card := by
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun (u : Fin (m + 1)) (hu : u ∈ (apexGraph m hm D hD A).neighborFinset (apexV m)) =>
    (⟨u.val, by
      rw [SimpleGraph.mem_neighborFinset] at hu
      by_contra h
      simp [apexGraph, apexV, h] at hu⟩ : Fin m)) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    have hu_lt : u.val < m := by
      by_contra h; simp [apexGraph, apexV, h] at hu
    simpa [apexGraph, apexV, hu_lt] using hu
  · intro u1 _ u2 _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro i hi
    refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    simpa [apexGraph, apexV, i.isLt] using hi

lemma cycleAdj_cases {m : ℕ} (hm : 3 ≤ m) {a b : Fin m} (h : cycleAdj m a b) :
    b = ⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
    b = ⟨(a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  rcases h with h | h
  · left; exact Fin.ext h.symm
  · right; apply Fin.ext; dsimp
    by_cases hb : b.val + 1 < m
    · rw [Nat.mod_eq_of_lt hb] at h
      rw [← h, show b.val + 1 + m - 1 = b.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.isLt]
    · have hb1 : b.val + 1 = m := by omega
      rw [hb1, Nat.mod_self] at h
      rw [← h, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega

lemma isChord_not_cycleAdj {m : ℕ} {i j : Fin m} (h : isChord m i j) :
    ¬ cycleAdj m i j := by
  have h1 := h.1
  rintro (hc | hc)
  · by_cases hi : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi] at hc; omega
    · have : i.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hc; omega
  · by_cases hj : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hj] at hc; omega
    · have : j.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hc
      exact h.2 ⟨hc.symm, this⟩

lemma cycle_aut_unique {m : ℕ} (hm : 3 ≤ m) (ψ₁ ψ₂ : Fin m ≃ Fin m)
    (h1 : ∀ i j, cycleAdj m i j ↔ cycleAdj m (ψ₁ i) (ψ₁ j))
    (h2 : ∀ i j, cycleAdj m i j ↔ cycleAdj m (ψ₂ i) (ψ₂ j))
    (h0 : ψ₁ ⟨0, by omega⟩ = ψ₂ ⟨0, by omega⟩)
    (h1eq : ψ₁ ⟨1, by omega⟩ = ψ₂ ⟨1, by omega⟩) :
    ψ₁ = ψ₂ := by
  ext ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1eq
    · have hk1 : k + 1 < m := by omega
      have hk0 : k < m := by omega
      have heq_prev : ψ₁ ⟨k + 1, hk1⟩ = ψ₂ ⟨k + 1, hk1⟩ := Fin.ext (ih (k + 1) (by omega) hk1)
      have heq_prev2 : ψ₁ ⟨k, hk0⟩ = ψ₂ ⟨k, hk0⟩ := Fin.ext (ih k (by omega) hk0)
      have hadj_a : cycleAdj m ⟨k + 1, hk1⟩ ⟨k, hk0⟩ := by
        right; simp [Nat.mod_eq_of_lt hk1]
      have hadj_b : cycleAdj m ⟨k + 1, hk1⟩ ⟨k + 2, hk⟩ := by
        left; simp [Nat.mod_eq_of_lt hk]
      have hψ1_a : cycleAdj m (ψ₁ ⟨k + 1, hk1⟩) (ψ₁ ⟨k, hk0⟩) := (h1 _ _).mp hadj_a
      have hψ1_b : cycleAdj m (ψ₁ ⟨k + 1, hk1⟩) (ψ₁ ⟨k + 2, hk⟩) := (h1 _ _).mp hadj_b
      have hψ2_b : cycleAdj m (ψ₁ ⟨k + 1, hk1⟩) (ψ₂ ⟨k + 2, hk⟩) := by
        rw [heq_prev]; exact (h2 _ _).mp hadj_b
      have hne1 : ψ₁ ⟨k + 2, hk⟩ ≠ ψ₁ ⟨k, hk0⟩ := fun h => by
        have := ψ₁.injective h; simp [Fin.ext_iff] at this
      have hne2 : ψ₂ ⟨k + 2, hk⟩ ≠ ψ₁ ⟨k, hk0⟩ := fun h => by
        rw [heq_prev2] at h
        have := ψ₂.injective h; simp [Fin.ext_iff] at this
      rcases cycleAdj_cases hm hψ1_a with ha | ha <;>
        rcases cycleAdj_cases hm hψ1_b with hb1 | hb1 <;>
        rcases cycleAdj_cases hm hψ2_b with hb2 | hb2
      · exact absurd (hb1.trans ha.symm) hne1
      · exact absurd (hb1.trans ha.symm) hne1
      · exact absurd (hb2.trans ha.symm) hne2
      · exact congrArg Fin.val (hb1.trans hb2.symm)
      · exact congrArg Fin.val (hb1.trans hb2.symm)
      · exact absurd (hb2.trans ha.symm) hne2
      · exact absurd (hb1.trans ha.symm) hne1
      · exact absurd (hb1.trans ha.symm) hne1

lemma card_cycleAdj_pairs (m : ℕ) (hm : 3 ≤ m) :
    (Finset.univ.filter (fun p : Fin m × Fin m => cycleAdj m p.1 p.2)).card ≤ 2 * m := by
  set S1 : Finset (Fin m × Fin m) :=
    Finset.univ.image (fun a : Fin m => (a, (⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)))
  set S2 : Finset (Fin m × Fin m) :=
    Finset.univ.image (fun a : Fin m => (a, (⟨(a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)))
  have hsub : Finset.univ.filter (fun p : Fin m × Fin m => cycleAdj m p.1 p.2) ⊆ S1 ∪ S2 := by
    intro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [Finset.mem_union]
    rcases cycleAdj_cases hm h with rfl | rfl
    · left; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    · right; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  calc (Finset.univ.filter (fun p : Fin m × Fin m => cycleAdj m p.1 p.2)).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * m := by simp; omega

open Classical in
lemma iso_connected_minus_pair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {i j : V} (hconn : (G.induce ({i, j} : Set V)ᶜ).Connected) :
    (H.induce ({φ i, φ j} : Set W)ᶜ).Connected := by
  have hmem_fwd : ∀ a : V, a ∉ ({i, j} : Set V) → φ a ∉ ({φ i, φ j} : Set W) := by
    intro a ha hm
    apply ha
    rcases hm with h | h
    · exact Or.inl (φ.injective h)
    · exact Or.inr (φ.injective h)
  have hmem_bwd : ∀ u : W, u ∉ ({φ i, φ j} : Set W) → φ.symm u ∉ ({i, j} : Set V) := by
    intro u hu hm
    apply hu
    rcases hm with h | h
    · left; have := congrArg φ h; simpa using this
    · right; have := congrArg φ h; simpa using this
  have htrans : ∀ {a b : ↥(({i, j} : Set V)ᶜ)},
      (G.induce ({i, j} : Set V)ᶜ).Walk a b →
      (H.induce ({φ i, φ j} : Set W)ᶜ).Reachable
        ⟨φ a.val, hmem_fwd a.val a.property⟩ ⟨φ b.val, hmem_fwd b.val b.property⟩ := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p q r hpq _ ih =>
      have hadj : (H.induce ({φ i, φ j} : Set W)ᶜ).Adj
          ⟨φ p.val, hmem_fwd p.val p.property⟩ ⟨φ q.val, hmem_fwd q.val q.property⟩ :=
        φ.map_rel_iff.mpr hpq
      exact (SimpleGraph.Adj.reachable hadj).trans ih
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ?_⟩
  · intro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨w⟩ := hconn.preconnected ⟨φ.symm u, hmem_bwd u hu⟩ ⟨φ.symm v, hmem_bwd v hv⟩
    have hr := htrans w
    have hu_eq : (⟨φ (φ.symm u), hmem_fwd (φ.symm u) (hmem_bwd u hu)⟩ :
        ↥(({φ i, φ j} : Set W)ᶜ)) = ⟨u, hu⟩ := Subtype.ext (φ.apply_symm_apply u)
    have hv_eq : (⟨φ (φ.symm v), hmem_fwd (φ.symm v) (hmem_bwd v hv)⟩ :
        ↥(({φ i, φ j} : Set W)ᶜ)) = ⟨v, hv⟩ := Subtype.ext (φ.apply_symm_apply v)
    rw [hu_eq, hv_eq] at hr
    exact hr
  · obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
    exact ⟨⟨φ a, hmem_fwd a ha⟩⟩

open Classical in

/-! ### Part 3c: Independent-Dropped 3-Connectivity, Edge Count, and Bucket Iso-Class Bound -/

def IsIndepDrop (k : ℕ) (D : Finset (Fin k × Fin k)) (dropped : Finset (Fin k)) : Prop :=
  IsDissection k D ∧
  (∀ u ∈ dropped, ∀ v ∈ dropped, ¬ cycleAdj k u v) ∧
  (∀ v ∈ dropped, ∃ w : Fin k, (v, w) ∈ D ∨ (w, v) ∈ D)

lemma apexGraph_threeConnected_of_indep {k : ℕ} (hk : 5 ≤ k)
    (D : Finset (Fin k × Fin k)) (dropped : Finset (Fin k))
    (h : IsIndepDrop k D dropped) :
    ThreeConnected (apexGraph k (by omega) D h.1.1 (Finset.univ \ dropped)) := by
  have hk3 : 3 ≤ k := by omega
  set A : Finset (Fin k) := Finset.univ \ dropped
  set G := apexGraph k hk3 D h.1.1 A
  refine ⟨by omega, fun S hS => ?_⟩
  have hne : Nonempty ↥((S : Set (Fin (k + 1)))ᶜ) := by
    have hlt : S.card < Fintype.card (Fin (k + 1)) := by simp; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨x, hx.2⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, hne⟩
  by_cases hapex : apexV k ∈ S
  · -- Case 1: apex is in S, so at most 1 vertex of Fin k is in S; outerGraph \ S is connected!
    let S0 : Finset (Fin k) := Finset.univ.filter fun u => (⟨u.val, by omega⟩ : Fin (k + 1)) ∈ S
    have hS0_card : S0.card ≤ 1 := by
      have hmap : S0.map Fin.castSuccEmb ⊆ S.erase (apexV k) := by
        intro x hx
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, S0, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx
        rcases hx with ⟨u, hu, rfl⟩
        rw [Finset.mem_erase]
        exact ⟨fun heq => by have := congrArg Fin.val heq; simp [apexV] at this; omega, hu⟩
      have hc1 : S0.card ≤ (S.erase (apexV k)).card := by
        simpa [Finset.card_map] using Finset.card_le_card hmap
      have hc2 : (S.erase (apexV k)).card = S.card - 1 := Finset.card_erase_of_mem hapex
      omega
    have hconn0 := outer_connected_minus_le_one hk3 D h.1.1 S0 hS0_card
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have hu_lt : u.val < k := by
      by_contra hge
      have : u = apexV k := Fin.ext (by have := u.isLt; simp [apexV]; omega)
      exact hu (this ▸ hapex)
    have hv_lt : v.val < k := by
      by_contra hge
      have : v = apexV k := Fin.ext (by have := v.isLt; simp [apexV]; omega)
      exact hv (this ▸ hapex)
    have hu0 : (⟨u.val, hu_lt⟩ : Fin k) ∉ S0 := by simp [S0]; exact hu
    have hv0 : (⟨v.val, hv_lt⟩ : Fin k) ∉ S0 := by simp [S0]; exact hv
    obtain ⟨w⟩ := hconn0 ⟨⟨u.val, hu_lt⟩, hu0⟩ ⟨⟨v.val, hv_lt⟩, hv0⟩
    let f : (outerGraph k hk3 D h.1.1).induce (S0 : Set (Fin k))ᶜ →g
        G.induce (S : Set (Fin (k + 1)))ᶜ :=
      { toFun := fun x => ⟨x.1.castSucc, fun hx => x.2 (Finset.mem_coe.mpr (by simp [S0]; exact hx))⟩
        map_rel' := by
          intro x y hxy
          show G.Adj x.1.castSucc y.1.castSucc
          simp only [G, apexGraph, Fin.val_castSucc, x.1.isLt, y.1.isLt, dite_true]
          exact hxy }
    exact ⟨(w.map f).copy (Subtype.ext (Fin.ext rfl)) (Subtype.ext (Fin.ext rfl))⟩
  · -- Case 2: apex is NOT in S. Every vertex not in S reaches apex!
    have hreach_apex : ∀ (u : Fin (k + 1)) (hu : u ∉ S),
        (G.induce (S : Set (Fin (k + 1)))ᶜ).Reachable ⟨u, hu⟩ ⟨apexV k, hapex⟩ := by
      intro u hu
      by_cases hu_lt : u.val < k
      · let x : Fin k := ⟨u.val, hu_lt⟩
        have hx_eq : x.castSucc = u := Fin.ext rfl
        have hadj_A : ∀ (y : Fin k) (hy : y.castSucc ∉ S), y ∈ A →
            (G.induce (S : Set (Fin (k + 1)))ᶜ).Reachable ⟨y.castSucc, hy⟩ ⟨apexV k, hapex⟩ := by
          intro y hy hyA
          refine SimpleGraph.Adj.reachable ?_
          show G.Adj y.castSucc (apexV k)
          simp only [G, apexGraph, Fin.val_castSucc, y.isLt, apexV, lt_irrefl, dite_true, dite_false]
          exact hyA
        by_cases hxA : x ∈ A
        · have h1 := hadj_A x (by rwa [hx_eq]) hxA
          simpa [hx_eq] using h1
        · have hx_drop : x ∈ dropped := by
            simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hxA
            exact hxA
          -- Cycle neighbors of x: prev and next, both in A!
          let xp : Fin k := ⟨(x.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
          let xn : Fin k := ⟨(x.val + 1) % k, Nat.mod_lt _ (by omega)⟩
          have hxp_cyc : cycleAdj k x xp := Or.inr (by
            have := x.isLt
            show ((x.val + k - 1) % k + 1) % k = x.val
            rw [Nat.mod_add_mod, show x.val + k - 1 + 1 = x.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt this])
          have hxn_cyc : cycleAdj k x xn := Or.inl rfl
          have hxp_A : xp ∈ A := by
            simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and]
            intro hmem; exact h.2.1 x hx_drop xp hmem hxp_cyc
          have hxn_A : xn ∈ A := by
            simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and]
            intro hmem; exact h.2.1 x hx_drop xn hmem hxn_cyc
          have hxp_ne_xn : xp ≠ xn := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp [xp, xn] at hval
            have hxlt := x.isLt
            by_cases h0 : x.val = 0
            · rw [h0] at hval; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k),
                Nat.mod_eq_of_lt (by omega : 1 < k)] at hval; omega
            · by_cases h1 : x.val + 1 < k
              · rw [show x.val + k - 1 = (x.val - 1) + k by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : x.val - 1 < k),
                    Nat.mod_eq_of_lt h1] at hval; omega
              · have hxe : x.val = k - 1 := by omega
                rw [hxe, show k - 1 + k - 1 = (k - 2) + k by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : k - 2 < k),
                    show k - 1 + 1 = k by omega, Nat.mod_self] at hval; omega
          by_cases hxpS : xp.castSucc ∉ S
          · have hstep : (G.induce (S : Set (Fin (k + 1)))ᶜ).Adj ⟨u, hu⟩ ⟨xp.castSucc, hxpS⟩ := by
              show G.Adj u xp.castSucc
              simp only [G, apexGraph, hu_lt, Fin.val_castSucc, xp.isLt, dite_true]
              exact Or.inl hxp_cyc
            exact hstep.reachable.trans (hadj_A xp hxpS hxp_A)
          · by_cases hxnS : xn.castSucc ∉ S
            · have hstep : (G.induce (S : Set (Fin (k + 1)))ᶜ).Adj ⟨u, hu⟩ ⟨xn.castSucc, hxnS⟩ := by
                show G.Adj u xn.castSucc
                simp only [G, apexGraph, hu_lt, Fin.val_castSucc, xn.isLt, dite_true]
                exact Or.inl hxn_cyc
              exact hstep.reachable.trans (hadj_A xn hxnS hxn_A)
            · -- Both xp.castSucc and xn.castSucc are in S, so S = {xp.castSucc, xn.castSucc}!
              push Not at hxpS hxnS
              have hSeq : S = {xp.castSucc, xn.castSucc} := by
                have hsub : {xp.castSucc, xn.castSucc} ⊆ S := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have hcard2 : ({xp.castSucc, xn.castSucc} : Finset (Fin (k + 1))).card = 2 :=
                  Finset.card_pair (fun heq => hxp_ne_xn (Fin.castSucc_injective _ heq))
                exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
              -- x has a chord neighbor w in D; w is neither x, xp, nor xn, so w.castSucc ∉ S!
              obtain ⟨w, hwD⟩ := h.2.2 x hx_drop
              have hxw_adj : (outerGraph k hk3 D h.1.1).Adj x w := by
                rcases hwD with h1 | h1
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr h1)
              have hxw_not_cyc : ¬ cycleAdj k x w := by
                rcases hwD with h1 | h1
                · exact isChord_not_cycleAdj (h.1.1 _ h1)
                · intro hc; exact isChord_not_cycleAdj (h.1.1 _ h1) (cycleAdj_symm hc)
              have hw_not_S : w.castSucc ∉ S := by
                rw [hSeq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun heq => hxw_not_cyc ((Fin.castSucc_injective _ heq) ▸ hxp_cyc),
                       fun heq => hxw_not_cyc ((Fin.castSucc_injective _ heq) ▸ hxn_cyc)⟩
              have hstep_w : (G.induce (S : Set (Fin (k + 1)))ᶜ).Adj ⟨u, hu⟩ ⟨w.castSucc, hw_not_S⟩ := by
                show G.Adj u w.castSucc
                simp only [G, apexGraph, hu_lt, Fin.val_castSucc, w.isLt, dite_true]
                exact hxw_adj
              by_cases hwA : w ∈ A
              · exact hstep_w.reachable.trans (hadj_A w hw_not_S hwA)
              · have hw_drop : w ∈ dropped := by
                  simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwA
                  exact hwA
                let wp : Fin k := ⟨(w.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
                let wn : Fin k := ⟨(w.val + 1) % k, Nat.mod_lt _ (by omega)⟩
                have hwp_cyc : cycleAdj k w wp := Or.inr (by
                  have := w.isLt
                  show ((w.val + k - 1) % k + 1) % k = w.val
                  rw [Nat.mod_add_mod, show w.val + k - 1 + 1 = w.val + k by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt this])
                have hwn_cyc : cycleAdj k w wn := Or.inl rfl
                have hwp_A : wp ∈ A := by
                  simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and]
                  intro hmem; exact h.2.1 w hw_drop wp hmem hwp_cyc
                have hwn_A : wn ∈ A := by
                  simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and]
                  intro hmem; exact h.2.1 w hw_drop wn hmem hwn_cyc
                by_cases hwpS : wp.castSucc ∉ S
                · have hstep2 : (G.induce (S : Set (Fin (k + 1)))ᶜ).Adj ⟨w.castSucc, hw_not_S⟩ ⟨wp.castSucc, hwpS⟩ := by
                    show G.Adj w.castSucc wp.castSucc
                    simp only [G, apexGraph, Fin.val_castSucc, w.isLt, wp.isLt, dite_true]
                    exact Or.inl hwp_cyc
                  exact hstep_w.reachable.trans (hstep2.reachable.trans (hadj_A wp hwpS hwp_A))
                · by_cases hwnS : wn.castSucc ∉ S
                  · have hstep2 : (G.induce (S : Set (Fin (k + 1)))ᶜ).Adj ⟨w.castSucc, hw_not_S⟩ ⟨wn.castSucc, hwnS⟩ := by
                      show G.Adj w.castSucc wn.castSucc
                      simp only [G, apexGraph, Fin.val_castSucc, w.isLt, wn.isLt, dite_true]
                      exact Or.inl hwn_cyc
                    exact hstep_w.reachable.trans (hstep2.reachable.trans (hadj_A wn hwnS hwn_A))
                  · -- Impossible for k >= 5 since w ≠ x!
                    exfalso
                    push Not at hwpS hwnS
                    rw [hSeq] at hwpS hwnS
                    simp only [Finset.mem_insert, Finset.mem_singleton, (Fin.castSucc_injective k).eq_iff] at hwpS hwnS
                    have hne_wx : w ≠ x := (outerGraph k hk3 D h.1.1).ne_of_adj hxw_adj |>.symm
                    have hwp_ne_wn : wp ≠ wn := by
                      intro heq
                      have hval := congrArg Fin.val heq; dsimp [wp, wn] at hval
                      have hwlt := w.isLt
                      by_cases h0 : w.val = 0
                      · rw [h0] at hval; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k),
                          Nat.mod_eq_of_lt (by omega : 1 < k)] at hval; omega
                      · by_cases h1 : w.val + 1 < k
                        · rw [show w.val + k - 1 = (w.val - 1) + k by omega, Nat.add_mod_right,
                              Nat.mod_eq_of_lt (by omega : w.val - 1 < k),
                              Nat.mod_eq_of_lt h1] at hval; omega
                        · have hwe : w.val = k - 1 := by omega
                          rw [hwe, show k - 1 + k - 1 = (k - 2) + k by omega, Nat.add_mod_right,
                              Nat.mod_eq_of_lt (by omega : k - 2 < k),
                              show k - 1 + 1 = k by omega, Nat.mod_self] at hval; omega
                    -- Either (wp = xp ∧ wn = xn) or (wp = xn ∧ wn = xp)
                    rcases hwpS with h1 | h1 <;> rcases hwnS with h2 | h2
                    · exact hwp_ne_wn (h1.trans h2.symm)
                    · -- wp = xp -> w = x
                      have hval := congrArg Fin.val h1; dsimp [wp, xp] at hval
                      have hstep : ((w.val + k - 1) % k + 1) % k = ((x.val + k - 1) % k + 1) % k := by rw [hval]
                      have hwlt := w.isLt; have hxlt := x.isLt
                      rw [Nat.mod_add_mod, show w.val + k - 1 + 1 = w.val + k by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt hwlt,
                          Nat.mod_add_mod, show x.val + k - 1 + 1 = x.val + k by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt hxlt] at hstep
                      exact hne_wx (Fin.ext hstep)
                    · -- wp = xn ∧ wn = xp -> (w + 1) ≡ (x - 1) and (w - 1) ≡ (x + 1) -> 4 ≡ 0 (mod k), impossible for k >= 5!
                      have hv1 := congrArg Fin.val h1; dsimp [wp, xn] at hv1
                      have hv2 := congrArg Fin.val h2; dsimp [wn, xp] at hv2
                      have hwlt := w.isLt; have hxlt := x.isLt
                      have hmod1 : (w.val + k - 1) % k = (x.val + 1) % k := hv1
                      have hmod2 : (w.val + 1) % k = (x.val + k - 1) % k := hv2
                      have heq1 : (w.val + k - 1 + 2) % k = (x.val + 1 + 2) % k := by
                        rw [← Nat.mod_add_mod, hmod1, Nat.mod_add_mod]
                      rw [show w.val + k - 1 + 2 = (w.val + 1) + k by omega, Nat.add_mod_right, hmod2] at heq1
                      have heq2 : (x.val + k - 1 + 1) % k = (x.val + 1 + 2 + 1) % k := by
                        rw [← Nat.mod_add_mod, heq1, Nat.mod_add_mod]
                      rw [show x.val + k - 1 + 1 = x.val + k by omega, Nat.add_mod_right,
                          Nat.mod_eq_of_lt hxlt,
                          show x.val + 1 + 2 + 1 = x.val + 4 by omega] at heq2
                      exact mod_add_ne_self hxlt (by omega) (by omega) heq2.symm
                    · exact hwp_ne_wn (h1.trans h2.symm)
      · have heq : u = apexV k := Fin.ext (by have := u.isLt; simp [apexV]; omega)
        subst heq
        exact SimpleGraph.Reachable.refl _
    intro ⟨u, hu⟩ ⟨v, hv⟩
    exact (hreach_apex u hu).trans (hreach_apex v hv).symm

open Classical in
lemma apexGraph_edgeSet_ncard {k : ℕ} (hk : 3 ≤ k)
    (D : Finset (Fin k × Fin k)) (hD : ∀ e ∈ D, isChord k e.1 e.2)
    (A : Finset (Fin k)) :
    (apexGraph k hk D hD A).edgeSet.ncard = k + D.card + A.card := by
  let cycEdges : Finset (Sym2 (Fin (k + 1))) :=
    (Finset.univ : Finset (Fin k)).image fun i =>
      s(i.castSucc, (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc)
  let chordEdges : Finset (Sym2 (Fin (k + 1))) :=
    D.image fun e => s(e.1.castSucc, e.2.castSucc)
  let apexEdges : Finset (Sym2 (Fin (k + 1))) :=
    A.image fun i => s(i.castSucc, apexV k)
  have hunion : (apexGraph k hk D hD A).edgeSet = ((cycEdges ∪ chordEdges ∪ apexEdges : Finset _) : Set _) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, Finset.mem_union,
        cycEdges, chordEdges, apexEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
      by_cases hu : u.val < k <;> by_cases hv : v.val < k
      · simp only [apexGraph, outerGraph, hu, hv, dite_true]
        constructor
        · rintro ((hc | hc) | hd | hd)
          · left; left; refine ⟨⟨u.val, hu⟩, Or.inl ⟨Fin.ext rfl, Fin.ext (by simpa using hc)⟩⟩
          · left; left; refine ⟨⟨v.val, hv⟩, Or.inr ⟨Fin.ext rfl, Fin.ext (by simpa using hc)⟩⟩
          · left; right; exact ⟨(⟨u.val, hu⟩, ⟨v.val, hv⟩), hd, Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩⟩
          · left; right; exact ⟨(⟨v.val, hv⟩, ⟨u.val, hu⟩), hd, Or.inr ⟨Fin.ext rfl, Fin.ext rfl⟩⟩
        · rintro ((⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) | ⟨i, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩)
          · left; left
            have h1v : i.val = u.val := congrArg Fin.val h1
            have h2v : (i.val + 1) % k = v.val := congrArg Fin.val h2
            rw [← h1v]; exact h2v
          · left; right
            have h1v : i.val = v.val := congrArg Fin.val h1
            have h2v : (i.val + 1) % k = u.val := congrArg Fin.val h2
            rw [← h1v]; exact h2v
          · right; left
            have h1' : e.1 = ⟨u.val, hu⟩ := Fin.ext (by simpa using congrArg Fin.val h1)
            have h2' : e.2 = ⟨v.val, hv⟩ := Fin.ext (by simpa using congrArg Fin.val h2)
            rw [← h1', ← h2']; exact he
          · right; right
            have h1' : e.1 = ⟨v.val, hv⟩ := Fin.ext (by simpa using congrArg Fin.val h1)
            have h2' : e.2 = ⟨u.val, hu⟩ := Fin.ext (by simpa using congrArg Fin.val h2)
            rw [← h1', ← h2']; exact he
          · have h2v : k = v.val := congrArg Fin.val h2; omega
          · have h2v : k = u.val := congrArg Fin.val h2; omega
      · have hv_eq : v = apexV k := Fin.ext (by have := v.isLt; simp [apexV]; omega)
        subst hv_eq
        simp only [apexGraph, hu, apexV, lt_irrefl, dite_true, dite_false]
        constructor
        · intro hA; right; exact ⟨⟨u.val, hu⟩, hA, Or.inl ⟨Fin.ext rfl, trivial⟩⟩
        · rintro ((⟨i, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨e, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩) | ⟨i, hi, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
          · have h2v : (i.val + 1) % k = k := congrArg Fin.val h2
            have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega
          · have h1v : i.val = k := congrArg Fin.val h1; have := i.isLt; omega
          · have h2v : e.2.val = k := congrArg Fin.val h2; have := e.2.isLt; omega
          · have h1v : e.1.val = k := congrArg Fin.val h1; have := e.1.isLt; omega
          · have : i = ⟨u.val, hu⟩ := Fin.ext (by simpa using congrArg Fin.val h1); rwa [← this]
          · have h2v : k = u.val := congrArg Fin.val h2; omega
      · have hu_eq : u = apexV k := Fin.ext (by have := u.isLt; simp [apexV]; omega)
        subst hu_eq
        simp only [apexGraph, hv, apexV, lt_irrefl, dite_true, dite_false]
        constructor
        · intro hA; right; exact ⟨⟨v.val, hv⟩, hA, Or.inr ⟨Fin.ext rfl, trivial⟩⟩
        · rintro ((⟨i, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨e, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩) | ⟨i, hi, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
          · have h1v : i.val = k := congrArg Fin.val h1; have := i.isLt; omega
          · have h2v : (i.val + 1) % k = k := congrArg Fin.val h2
            have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega
          · have h1v : e.1.val = k := congrArg Fin.val h1; have := e.1.isLt; omega
          · have h2v : e.2.val = k := congrArg Fin.val h2; have := e.2.isLt; omega
          · have h1v : i.val = k := congrArg Fin.val h1; have := i.isLt; omega
          · have : i = ⟨v.val, hv⟩ := Fin.ext (by simpa using congrArg Fin.val h1); rwa [← this]
      · have hu_eq : u = apexV k := Fin.ext (by have := u.isLt; simp [apexV]; omega)
        have hv_eq : v = apexV k := Fin.ext (by have := v.isLt; simp [apexV]; omega)
        subst hu_eq; subst hv_eq
        simp only [apexGraph, apexV, lt_irrefl, dite_false, false_iff]
        rintro ((⟨i, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨e, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩) | ⟨i, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
        · have h1v : i.val = k := congrArg Fin.val h1; have := i.isLt; omega
        · have h2v : (i.val + 1) % k = k := congrArg Fin.val h2
          have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega
        · have h1v : e.1.val = k := congrArg Fin.val h1; have := e.1.isLt; omega
        · have h2v : e.2.val = k := congrArg Fin.val h2; have := e.2.isLt; omega
        · have h1v : i.val = k := congrArg Fin.val h1; have := i.isLt; omega
        · have h1v : i.val = k := congrArg Fin.val h1; have := i.isLt; omega
  have hcyc_card : cycEdges.card = k := by
    have hinj : Function.Injective (fun i : Fin k =>
        s(i.castSucc, (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc)) := by
      intro i j heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective _ h1
      · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
        dsimp at hv1 hv2
        have hilt := i.isLt
        have hmod : (i.val + 2) % k = i.val := by
          have hstep : ((i.val + 1) % k + 1) % k = i.val := by rw [hv2, ← hv1]
          rw [Nat.mod_add_mod, show i.val + 1 + 1 = i.val + 2 by omega] at hstep
          exact hstep
        exact absurd hmod (mod_add_ne_self hilt (by omega) (by omega))
    have hc := Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) hinj
    simpa [cycEdges] using hc
  have hchord_card : chordEdges.card = D.card := by
    refine Finset.card_image_of_injOn ?_
    intro e1 he1 e2 he2 heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Fin.castSucc_injective _ h1) (Fin.castSucc_injective _ h2)
    · have hc1 := (hD e1 he1).1; have hc2 := (hD e2 he2).1
      have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
      dsimp at hv1 hv2; omega
  have hapex_card : apexEdges.card = A.card := by
    refine Finset.card_image_of_injective _ ?_
    intro i j heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_injective _ h1
    · have := congrArg Fin.val h1; simp [apexV] at this; omega
  have hdisj1 : Disjoint cycEdges chordEdges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [cycEdges, Finset.mem_image, Finset.mem_univ, true_and] at h1
    simp only [chordEdges, Finset.mem_image] at h2
    rcases h1 with ⟨i, rfl⟩
    rcases h2 with ⟨c, hcD, hce⟩
    rw [Sym2.eq_iff] at hce
    rcases hce with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc1 := Fin.castSucc_injective _ h1
      have hc2 := Fin.castSucc_injective _ h2
      have hcyc : cycleAdj k c.1 c.2 := Or.inl (by rw [hc1, hc2])
      exact isChord_not_cycleAdj (hD c hcD) hcyc
    · have hc1 := Fin.castSucc_injective _ h1
      have hc2 := Fin.castSucc_injective _ h2
      have hcyc : cycleAdj k c.1 c.2 := Or.inr (by rw [hc1, hc2])
      exact isChord_not_cycleAdj (hD c hcD) hcyc
  have hdisj2 : Disjoint (cycEdges ∪ chordEdges) apexEdges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [apexEdges, Finset.mem_image] at h2
    rcases h2 with ⟨j, _, rfl⟩
    simp only [Finset.mem_union, cycEdges, chordEdges, Finset.mem_image, Finset.mem_univ,
      true_and, Sym2.eq_iff] at h1
    rcases h1 with ⟨i, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨c, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩
    · have := congrArg Fin.val h2; simp [apexV] at this
      have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega
    · have := congrArg Fin.val h1; simp [apexV] at this; omega
    · have := congrArg Fin.val h2; simp [apexV] at this; omega
    · have := congrArg Fin.val h1; simp [apexV] at this; omega
  rw [hunion, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, hcyc_card, hchord_card, hapex_card]

open Classical in
lemma threeConnected_min_degree {n : ℕ} {G : SimpleGraph (Fin n)} (h : ThreeConnected G)
    (v : Fin n) : 3 ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  let S := G.neighborFinset v
  have hScard : S.card < 3 := hlt
  have hconn := h.2 S hScard
  have hvS : v ∉ S := fun hm => G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp hm)
  have hother : ∃ w : Fin n, w ∉ insert v S := by
    have hc : (insert v S).card < Fintype.card (Fin n) := by
      rw [Finset.card_insert_of_notMem hvS, Fintype.card_fin]
      have := h.1; omega
    obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨w, hw.2⟩
  obtain ⟨w, hw⟩ := hother
  have hwS : w ∉ S := fun hm => hw (Finset.mem_insert_of_mem hm)
  have hwv : w ≠ v := fun heq => hw (heq ▸ Finset.mem_insert_self v S)
  obtain ⟨p⟩ := hconn ⟨v, hvS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ u _ hadj _ =>
    exact u.2 (Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G v u.1).mpr hadj))

open Classical in
lemma apexGraph_iso_class_fix_apex_le {k : ℕ} (hk : 3 ≤ k)
    (X : Finset (Finset (Fin k × Fin k) × Finset (Fin k)))
    (hX : ∀ p ∈ X, IsDissection k p.1)
    (x : {p // p ∈ X}) :
    (Finset.univ.filter fun y : {p // p ∈ X} =>
      ∃ φ : apexGraph k hk x.1.1 (hX x.1 x.2).1 x.1.2 ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2,
        φ (apexV k) = apexV k).card ≤ 2 * k := by
  set S := Finset.univ.filter fun y : {p // p ∈ X} =>
    ∃ φ : apexGraph k hk x.1.1 (hX x.1 x.2).1 x.1.2 ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2,
      φ (apexV k) = apexV k
  set T := Finset.univ.filter (fun p : Fin k × Fin k => cycleAdj k p.1 p.2)
  have hrestrict : ∀ y ∈ S,
      ∃ ψ : Fin k ≃ Fin k,
        (∀ i j, cycleAdj k i j ↔ cycleAdj k (ψ i) (ψ j)) ∧
        (∀ i j, (outerGraph k hk x.1.1 (hX x.1 x.2).1).Adj i j ↔
                (outerGraph k hk y.1.1 (hX y.1 y.2).1).Adj (ψ i) (ψ j)) ∧
        (∀ i : Fin k, i ∈ x.1.2 ↔ ψ i ∈ y.1.2) := by
    intro y hy
    obtain ⟨φ, hfix⟩ := (Finset.mem_filter.mp hy).2
    have hfix_symm : φ.symm (apexV k) = apexV k := by
      have := congrArg φ.symm hfix; simpa using this.symm
    have hlt_to : ∀ i : Fin k, (φ ⟨i.val, by omega⟩).val < k := by
      intro i; have hlt := (φ ⟨i.val, by omega⟩).isLt
      by_contra hge
      have heq : φ ⟨i.val, by omega⟩ = apexV k := Fin.ext (show (φ ⟨i.val, by omega⟩).val = k by omega)
      have := congrArg Fin.val (φ.injective (heq.trans hfix.symm)); dsimp [apexV] at this; omega
    have hlt_inv : ∀ i : Fin k, (φ.symm ⟨i.val, by omega⟩).val < k := by
      intro i; have hlt := (φ.symm ⟨i.val, by omega⟩).isLt
      by_contra hge
      have heq : φ.symm ⟨i.val, by omega⟩ = apexV k := Fin.ext (show (φ.symm ⟨i.val, by omega⟩).val = k by omega)
      have := congrArg Fin.val (φ.symm.injective (heq.trans hfix_symm.symm)); dsimp [apexV] at this; omega
    let ψ : Fin k ≃ Fin k :=
      { toFun := fun i => ⟨(φ ⟨i.val, by omega⟩).val, hlt_to i⟩
        invFun := fun i => ⟨(φ.symm ⟨i.val, by omega⟩).val, hlt_inv i⟩
        left_inv := fun i => by apply Fin.ext; dsimp; rw [φ.symm_apply_apply]
        right_inv := fun i => by apply Fin.ext; dsimp; rw [φ.apply_symm_apply] }
    have hadj : ∀ i j : Fin k,
        (outerGraph k hk x.1.1 (hX x.1 x.2).1).Adj i j ↔
        (outerGraph k hk y.1.1 (hX y.1 y.2).1).Adj (ψ i) (ψ j) := by
      intro i j
      have h := φ.map_rel_iff (a := (⟨i.val, by omega⟩ : Fin (k + 1))) (b := (⟨j.val, by omega⟩ : Fin (k + 1)))
      have h1 : (apexGraph k hk x.1.1 (hX x.1 x.2).1 x.1.2).Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
          (outerGraph k hk x.1.1 (hX x.1 x.2).1).Adj i j := by simp [apexGraph, i.isLt, j.isLt]
      have h2 : (apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2).Adj (φ ⟨i.val, by omega⟩) (φ ⟨j.val, by omega⟩) ↔
          (outerGraph k hk y.1.1 (hX y.1 y.2).1).Adj (ψ i) (ψ j) := by
        show (if hu : (φ ⟨i.val, by omega⟩).val < k then
          if hv : (φ ⟨j.val, by omega⟩).val < k then
            (outerGraph k hk y.1.1 (hX y.1 y.2).1).Adj ⟨_, hu⟩ ⟨_, hv⟩
          else _ else _) ↔ _
        rw [dif_pos (hlt_to i), dif_pos (hlt_to j)]; rfl
      exact h1.symm.trans (h.symm.trans h2)
    have hA : ∀ i : Fin k, i ∈ x.1.2 ↔ ψ i ∈ y.1.2 := by
      intro i
      have h := φ.map_rel_iff (a := (⟨i.val, by omega⟩ : Fin (k + 1))) (b := apexV k)
      rw [hfix] at h
      have h1 : (apexGraph k hk x.1.1 (hX x.1 x.2).1 x.1.2).Adj ⟨i.val, by omega⟩ (apexV k) ↔ i ∈ x.1.2 := by
        simp [apexGraph, i.isLt, apexV]
      have h2 : (apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2).Adj (φ ⟨i.val, by omega⟩) (apexV k) ↔ ψ i ∈ y.1.2 := by
        show (if hu : (φ ⟨i.val, by omega⟩).val < k then
          if hv : (apexV k).val < k then _ else ⟨_, hu⟩ ∈ y.1.2 else _) ↔ _
        rw [dif_pos (hlt_to i), dif_neg (by simp [apexV])]; rfl
      exact h1.symm.trans (h.symm.trans h2)
    let ψiso : outerGraph k hk x.1.1 (hX x.1 x.2).1 ≃g outerGraph k hk y.1.1 (hX y.1 y.2).1 :=
      { toEquiv := ψ, map_rel_iff' := fun {i j} => (hadj i j).symm }
    have hcyc_fwd : ∀ i j, cycleAdj k i j → cycleAdj k (ψ i) (ψ j) := by
      intro i j hcij
      rcases (hadj i j).mp (Or.inl hcij) with hc | hd | hd
      · exact hc
      · exact False.elim (outer_disconnected_minus_chord hk y.1.1 (hX y.1 y.2) hd
          (iso_connected_minus_pair ψiso (outer_connected_minus_cycle_edge hk x.1.1 (hX x.1 x.2).1 hcij)))
      · have hconn := iso_connected_minus_pair ψiso (outer_connected_minus_cycle_edge hk x.1.1 (hX x.1 x.2).1 hcij)
        rw [Set.pair_comm] at hconn
        exact False.elim (outer_disconnected_minus_chord hk y.1.1 (hX y.1 y.2) hd hconn)
    have hcyc_bwd : ∀ i j, cycleAdj k (ψ i) (ψ j) → cycleAdj k i j := by
      intro i j hcij
      rcases (hadj i j).mpr (Or.inl hcij) with hc | hd | hd
      · exact hc
      · have hconn := iso_connected_minus_pair ψiso.symm (outer_connected_minus_cycle_edge hk y.1.1 (hX y.1 y.2).1 hcij)
        rw [show ψiso.symm (ψ i) = i from ψ.symm_apply_apply i,
            show ψiso.symm (ψ j) = j from ψ.symm_apply_apply j] at hconn
        exact False.elim (outer_disconnected_minus_chord hk x.1.1 (hX x.1 x.2) hd hconn)
      · have hconn := iso_connected_minus_pair ψiso.symm (outer_connected_minus_cycle_edge hk y.1.1 (hX y.1 y.2).1 hcij)
        rw [show ψiso.symm (ψ i) = i from ψ.symm_apply_apply i,
            show ψiso.symm (ψ j) = j from ψ.symm_apply_apply j, Set.pair_comm] at hconn
        exact False.elim (outer_disconnected_minus_chord hk x.1.1 (hX x.1 x.2) hd hconn)
    exact ⟨ψ, fun i j => ⟨hcyc_fwd i j, hcyc_bwd i j⟩, hadj, hA⟩
  choose ψ hψ_cyc hψ_adj hψ_A using hrestrict
  have hle_T : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun y => if hy : y ∈ S then (ψ y hy ⟨0, by omega⟩, ψ y hy ⟨1, by omega⟩) else (⟨0, by omega⟩, ⟨0, by omega⟩))
      ?_ ?_
    · intro y hy
      have hy' : y ∈ S := hy
      dsimp only; rw [dif_pos hy']
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hψ_cyc y hy' ⟨0, by omega⟩ ⟨1, by omega⟩).mp (Or.inl (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)]))
    · intro y1 hy1 y2 hy2 heq
      have hy1' : y1 ∈ S := hy1
      have hy2' : y2 ∈ S := hy2
      dsimp only at heq; rw [dif_pos hy1', dif_pos hy2', Prod.mk.injEq] at heq
      have hψeq : ψ y1 hy1' = ψ y2 hy2' :=
        cycle_aut_unique hk (ψ y1 hy1') (ψ y2 hy2') (hψ_cyc y1 hy1') (hψ_cyc y2 hy2') heq.1 heq.2
      apply Subtype.ext; apply Prod.ext
      · ext ⟨a, b⟩; constructor
        · intro hab
          have hch : isChord k a b := (hX y1.1 y1.2).1 (a, b) hab
          have hadjx : (outerGraph k hk x.1.1 (hX x.1 x.2).1).Adj ((ψ y1 hy1').symm a) ((ψ y1 hy1').symm b) := by
            rw [hψ_adj y1 hy1', Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact Or.inr (Or.inl hab)
          have hadj2 : (outerGraph k hk y2.1.1 (hX y2.1 y2.2).1).Adj a b := by
            rw [hψeq] at hadjx
            simpa using (hψ_adj y2 hy2' ((ψ y2 hy2').symm a) ((ψ y2 hy2').symm b)).mp hadjx
          rcases hadj2 with hc | hd | hd
          · exact absurd hc (isChord_not_cycleAdj hch)
          · exact hd
          · have hch2 := ((hX y2.1 y2.2).1 (b, a) hd).1; dsimp [isChord] at hch hch2; omega
        · intro hab
          have hch : isChord k a b := (hX y2.1 y2.2).1 (a, b) hab
          have hadjx : (outerGraph k hk x.1.1 (hX x.1 x.2).1).Adj ((ψ y2 hy2').symm a) ((ψ y2 hy2').symm b) := by
            rw [hψ_adj y2 hy2', Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact Or.inr (Or.inl hab)
          have hadj1 : (outerGraph k hk y1.1.1 (hX y1.1 y1.2).1).Adj a b := by
            rw [← hψeq] at hadjx
            simpa using (hψ_adj y1 hy1' ((ψ y1 hy1').symm a) ((ψ y1 hy1').symm b)).mp hadjx
          rcases hadj1 with hc | hd | hd
          · exact absurd hc (isChord_not_cycleAdj hch)
          · exact hd
          · have hch1 := ((hX y1.1 y1.2).1 (b, a) hd).1; dsimp [isChord] at hch hch1; omega
      · ext i
        have h1 := hψ_A y1 hy1' ((ψ y1 hy1').symm i)
        have h2 := hψ_A y2 hy2' ((ψ y2 hy2').symm i)
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [← h1, ← h2, hψeq]
  exact le_trans hle_T (card_cycleAdj_pairs k hk)

open Classical in
lemma apexGraph_bucket_iso_class_le {k e r dmin : ℕ} (hk : 3 ≤ k)
    (X : Finset (Finset (Fin k × Fin k) × Finset (Fin k)))
    (hX : ∀ p ∈ X, IsDissection k p.1)
    (h3c : ∀ p (hp : p ∈ X), ThreeConnected (apexGraph k hk p.1 (hX p hp).1 p.2))
    (hedge : ∀ p (hp : p ∈ X), (apexGraph k hk p.1 (hX p hp).1 p.2).edgeSet.ncard = e)
    (hdmin : ∀ p ∈ X, dmin ≤ p.2.card)
    (hgap : 3 < dmin)
    (hr : 2 * e - 3 * (k + 1) < (r + 1) * (dmin - 3))
    (x : {p // p ∈ X}) :
    (Finset.univ.filter fun y : {p // p ∈ X} =>
      Nonempty (apexGraph k hk x.1.1 (hX x.1 x.2).1 x.1.2 ≃g
                apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2)).card ≤ 2 * r * k := by
  let Gx := apexGraph k hk x.1.1 (hX x.1 x.2).1 x.1.2
  let H : Finset (Fin (k + 1)) := Finset.univ.filter fun u => dmin ≤ Gx.degree u
  have hH_le : H.card ≤ r := by
    have hsum_deg : ∑ u : Fin (k + 1), Gx.degree u = 2 * e := by
      have h1 := Gx.sum_degrees_eq_twice_card_edges
      have h2 : Gx.edgeFinset.card = e := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
        exact hedge x.1 x.2
      omega
    have hmin3 : ∀ u : Fin (k + 1), 3 ≤ Gx.degree u := threeConnected_min_degree (h3c x.1 x.2)
    have hsum_sub : ∑ u : Fin (k + 1), (Gx.degree u - 3) = 2 * e - 3 * (k + 1) := by
      have h1 : ∑ u : Fin (k + 1), (Gx.degree u - 3 + 3) = ∑ u : Fin (k + 1), Gx.degree u :=
        Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hmin3 u)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm, hsum_deg] at h1
      omega
    have hH_mul : H.card * (dmin - 3) ≤ 2 * e - 3 * (k + 1) := by
      rw [← hsum_sub]
      calc H.card * (dmin - 3) = ∑ _u ∈ H, (dmin - 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ H, (Gx.degree u - 3) := Finset.sum_le_sum fun u hu => by
            have := (Finset.mem_filter.mp hu).2; omega
        _ ≤ ∑ u : Fin (k + 1), (Gx.degree u - 3) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    by_contra hgt
    have hge : r + 1 ≤ H.card := by omega
    have := Nat.mul_le_mul_right (dmin - 3) hge
    omega
  set S := Finset.univ.filter fun y : {p // p ∈ X} =>
    Nonempty (Gx ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2)
  have hchoose : ∀ y : {p // p ∈ X}, y ∈ S →
      ∃ u ∈ H, ∃ φ : Gx ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2, φ u = apexV k := by
    intro y hy
    obtain ⟨φ⟩ := (Finset.mem_filter.mp hy).2
    refine ⟨φ.symm (apexV k), ?_, φ, φ.apply_symm_apply _⟩
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdeg : Gx.degree (φ.symm (apexV k)) =
        (apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2).degree (apexV k) := by
      have := φ.degree_eq (φ.symm (apexV k))
      rw [φ.apply_symm_apply] at this; exact this.symm
    rw [hdeg, apexGraph_degree_apex]
    exact hdmin y.1 y.2
  have hsub_biUnion : S ⊆ H.biUnion fun u =>
      Finset.univ.filter fun y : {p // p ∈ X} =>
        ∃ φ : Gx ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2, φ u = apexV k := by
    intro y hy
    obtain ⟨u, hu, φ, hφ⟩ := hchoose y hy
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ, hφ⟩⟩
  have hbucket : ∀ u ∈ H,
      (Finset.univ.filter fun y : {p // p ∈ X} =>
        ∃ φ : Gx ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2, φ u = apexV k).card ≤ 2 * k := by
    intro u _
    set B := Finset.univ.filter fun y : {p // p ∈ X} =>
      ∃ φ : Gx ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2, φ u = apexV k
    by_cases hne : B.Nonempty
    · obtain ⟨y0, hy0⟩ := hne
      obtain ⟨φ0, hφ0⟩ := (Finset.mem_filter.mp hy0).2
      have hB_sub : B ⊆ Finset.univ.filter fun y : {p // p ∈ X} =>
          ∃ ψ : apexGraph k hk y0.1.1 (hX y0.1 y0.2).1 y0.1.2 ≃g
                apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2,
            ψ (apexV k) = apexV k := by
        intro y hy
        obtain ⟨φ, hφ⟩ := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ0.symm.trans φ, ?_⟩
        change φ (φ0.symm (apexV k)) = apexV k
        conv_lhs => rw [← hφ0]
        rw [φ0.symm_apply_apply, hφ]
      exact le_trans (Finset.card_le_card hB_sub) (apexGraph_iso_class_fix_apex_le hk X hX y0)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc S.card ≤ (H.biUnion fun u => Finset.univ.filter fun y : {p // p ∈ X} =>
          ∃ φ : Gx ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2, φ u = apexV k).card :=
        Finset.card_le_card hsub_biUnion
    _ ≤ ∑ u ∈ H, (Finset.univ.filter fun y : {p // p ∈ X} =>
          ∃ φ : Gx ≃g apexGraph k hk y.1.1 (hX y.1 y.2).1 y.1.2, φ u = apexV k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ H, (2 * k) := Finset.sum_le_sum hbucket
    _ = H.card * (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ r * (2 * k) := Nat.mul_le_mul_right (2 * k) hH_le
    _ = 2 * r * k := by ring

def isoSetoid {β : Type*} {v : ℕ} {F : β → SimpleGraph (Fin v)} : Setoid β where
  r b1 b2 := Nonempty (F b1 ≃g F b2)
  iseqv :=
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨φ⟩ => ⟨φ.symm⟩,
     fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

open Classical in
lemma exists_injection_of_iso_class_bound_edge {α : Type} {β : Type*} [Fintype α] [Fintype β]
    {v : ℕ} {edgeTest : ℕ → Prop} (F : β → SimpleGraph (Fin v))
    (hplanar : ∀ b, HasPlaneDrawing (F b)) (h3c : ∀ b, ThreeConnected (F b))
    (hedge : ∀ b, edgeTest (F b).edgeSet.ncard)
    (K : ℕ) (hKpos : 0 < K)
    (hK : ∀ b, (Finset.univ.filter fun b' => Nonempty (F b ≃g F b')).card ≤ K)
    (hcard : K * Fintype.card α ≤ Fintype.card β) :
    HasGraphInjection α v edgeTest := by
  have hQ_card : Fintype.card α ≤
      Fintype.card (Quotient (isoSetoid (v := v) (F := F))) := by
    let S := isoSetoid (v := v) (F := F)
    have hsum : ∑ q : Quotient S,
        (Finset.univ.filter fun b : β => Quotient.mk S b = q).card = Fintype.card β := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ
        ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨Quotient.mk S b, rfl⟩
      · intro q1 _ q2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro b h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    have hle : Fintype.card β ≤ K * Fintype.card (Quotient S) := by
      rw [← hsum]
      calc ∑ q : Quotient S, (Finset.univ.filter fun b : β => Quotient.mk S b = q).card
          ≤ ∑ _q : Quotient S, K := by
            refine Finset.sum_le_sum fun q _ => ?_
            induction q using Quotient.inductionOn with
            | h b =>
              have hsub : (Finset.univ.filter fun b' : β => Quotient.mk S b' = Quotient.mk S b) =
                  (Finset.univ.filter fun b' : β => Nonempty (F b ≃g F b')) := by
                ext b'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
                exact ⟨fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ => ⟨φ.symm⟩⟩
              rw [hsub]; exact hK b
        _ = Fintype.card (Quotient S) * K := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = K * Fintype.card (Quotient S) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_left (le_trans hcard hle) hKpos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hQ_card
  let rep : Quotient (isoSetoid (v := v) (F := F)) → β := fun q => Quotient.out q
  refine ⟨fun a => F (rep (e a)), fun a => ⟨h3c _, hplanar _, hedge _⟩, ?_⟩
  intro a1 a2 ⟨φ⟩
  apply e.injective
  have hrel : (isoSetoid (v := v) (F := F)).r (rep (e a1)) (rep (e a2)) := ⟨φ⟩
  have hq : Quotient.mk (isoSetoid (v := v) (F := F)) (rep (e a1)) =
      Quotient.mk (isoSetoid (v := v) (F := F)) (rep (e a2)) := Quotient.sound hrel
  simpa [rep] using hq

/-! ### Part 2: DyckWord returnCount decomposition and Ballot upper bounds -/

lemma dyckWord_ne_zero_of_semilength_pos {p : DyckWord} (h : 0 < p.semilength) : p ≠ 0 := by
  intro hp; subst hp; simp at h

lemma returnCount_zero : returnCount 0 = 0 := by
  simp only [returnCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_Icc]
  intro i ⟨hi1, hile⟩
  have h0 : (0 : DyckWord).toList = [] := DyckWord.toList_eq_nil.mpr rfl
  rw [h0] at hile; simp at hile; omega

lemma returnCount_pos_of_ne_zero {p : DyckWord} (hp : p ≠ 0) : 1 ≤ returnCount p := by
  have hlen : 1 ≤ p.toList.length := by
    have hne : p.toList ≠ [] := DyckWord.toList_ne_nil.mpr hp
    cases h : p.toList with
    | nil => exact absurd h hne
    | cons _ _ => simp
  have hmem : p.toList.length ∈ (Finset.Icc 1 p.toList.length).filter (fun i =>
      (p.toList.take i).count DyckStep.U = (p.toList.take i).count DyckStep.D) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hlen, le_rfl⟩, ?_⟩
    rw [List.take_length]
    exact p.semilength_eq_count_D
  exact Finset.card_pos.mpr ⟨p.toList.length, hmem⟩

lemma count_U_add_count_D (l : List DyckStep) :
    l.count DyckStep.U + l.count DyckStep.D = l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    cases s with
    | U => simp; omega
    | D => simp; omega

lemma returnCount_le_semilength (p : DyckWord) : returnCount p ≤ p.semilength := by
  have hsub : ((Finset.Icc 1 p.toList.length).filter fun i =>
      (p.toList.take i).count DyckStep.U = (p.toList.take i).count DyckStep.D) ⊆
      (Finset.Icc 1 p.semilength).image (fun j => 2 * j) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    rcases hi with ⟨⟨hi1, hile⟩, hcnt⟩
    have hlen_take : (p.toList.take i).length = i := List.length_take_of_le hile
    have hsum_cnt : (p.toList.take i).count DyckStep.U + (p.toList.take i).count DyckStep.D = i :=
      (count_U_add_count_D (p.toList.take i)).trans hlen_take
    have htwo : 2 * (p.toList.take i).count DyckStep.U = i := by omega
    have hlen2 : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
    rw [Finset.mem_image]
    refine ⟨(p.toList.take i).count DyckStep.U, ?_, htwo⟩
    rw [Finset.mem_Icc]; omega
  calc returnCount p ≤ ((Finset.Icc 1 p.semilength).image (fun j => 2 * j)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 p.semilength).card := Finset.card_image_le
    _ = p.semilength := by simp

lemma returnCount_nest_add (q r : DyckWord) :
    returnCount (q.nest + r) = 1 + returnCount r := by
  unfold returnCount
  set L := q.nest.toList.length with hLdef
  have hLpos : 1 ≤ L := by
    have hne := DyckWord.toList_ne_nil.mpr (DyckWord.nest_ne_zero (p := q))
    cases h : q.nest.toList with
    | nil => exact absurd h hne
    | cons _ _ => simp [hLdef, h]
  have htoList : (q.nest + r).toList = q.nest.toList ++ r.toList := rfl
  have hlen_add : (q.nest + r).toList.length = L + r.toList.length := by
    rw [htoList, List.length_append, hLdef]
  have hnested : ∀ i, 1 ≤ i → i < L →
      (q.nest.toList.take i).count DyckStep.D < (q.nest.toList.take i).count DyckStep.U := by
    intro i hi1 hilt
    have hne : q.nest ≠ 0 := DyckWord.nest_ne_zero
    have hfr : q.nest.firstReturn = q.toList.length + 1 := DyckWord.firstReturn_nest
    have hLval : L = q.toList.length + 2 := by
      have h1 := q.nest.two_mul_semilength_eq_length
      have h2 := q.two_mul_semilength_eq_length
      simp only [DyckWord.semilength_nest] at h1
      omega
    have hilt' : i - 1 < q.nest.firstReturn := by omega
    have hlt := DyckWord.count_D_lt_count_U_of_lt_firstReturn hilt'
    rwa [show i - 1 + 1 = i by omega] at hlt
  have hS_eq : ((Finset.Icc 1 (q.nest + r).toList.length).filter fun i =>
      ((q.nest + r).toList.take i).count DyckStep.U =
      ((q.nest + r).toList.take i).count DyckStep.D) =
      insert L (((Finset.Icc 1 r.toList.length).filter fun j =>
        (r.toList.take j).count DyckStep.U = (r.toList.take j).count DyckStep.D).image (L + ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨⟨hi1, hile⟩, hcnt⟩
      rcases lt_trichotomy i L with hilt | rfl | hgt
      · exfalso
        rw [htoList, List.take_append_of_le_length (le_of_lt hilt)] at hcnt
        have := hnested i hi1 hilt; omega
      · left; rfl
      · right
        refine ⟨i - L, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [htoList, List.take_append, show q.nest.toList.take i = q.nest.toList from
          List.take_of_length_le (le_of_lt hgt), List.count_append, List.count_append, ← hLdef] at hcnt
        have hqeq : q.nest.toList.count DyckStep.U = q.nest.toList.count DyckStep.D :=
          q.nest.semilength_eq_count_D
        omega
    · rintro (rfl | ⟨j, ⟨⟨hj1, hjle⟩, hcnt⟩, rfl⟩)
      · refine ⟨⟨hLpos, by omega⟩, ?_⟩
        rw [htoList, List.take_append_of_le_length le_rfl, List.take_length]
        exact q.nest.semilength_eq_count_D
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [htoList, List.take_append, show q.nest.toList.take (L + j) = q.nest.toList from
          List.take_of_length_le (by omega), show L + j - q.nest.toList.length = j by omega,
          List.count_append, List.count_append]
        have hqeq : q.nest.toList.count DyckStep.U = q.nest.toList.count DyckStep.D :=
          q.nest.semilength_eq_count_D
        omega
  rw [hS_eq, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  · omega
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, not_exists, not_and]
    intro j ⟨⟨hj1, _⟩, _⟩; omega

lemma returnCount_eq_one_add_outsidePart {p : DyckWord} (hp : p ≠ 0) :
    returnCount p = 1 + returnCount p.outsidePart := by
  have h := DyckWord.nest_insidePart_add_outsidePart hp
  conv_lhs => rw [← h]
  exact returnCount_nest_add p.insidePart p.outsidePart

def ballotC : ℕ → ℕ → ℕ
  | a, 0 => catalan a
  | a, b + 1 => ∑ k ∈ Finset.range (a + 1), catalan k * ballotC (a - k) b

lemma ballotC_zero_left (b : ℕ) : ballotC 0 b = 1 := by
  induction b with
  | zero => simp [ballotC]
  | succ b ih => simp [ballotC, ih]

lemma ballotC_succ_zero (a : ℕ) : ballotC (a + 1) 0 = ballotC a 1 := by
  simp only [ballotC, catalan_succ']
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]

lemma ballotC_succ_succ (a b : ℕ) :
    ballotC (a + 1) (b + 1) = ballotC (a + 1) b + ballotC a (b + 2) := by
  simp only [ballotC]
  rw [Finset.sum_range_succ']
  simp only [catalan_zero, one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  have hstep : ∀ k ∈ Finset.range (a + 1),
      catalan (k + 1) * ballotC (a + 1 - (k + 1)) b =
      ∑ r ∈ Finset.range (k + 1), catalan r * (catalan (k - r) * ballotC (a - k) b) := by
    intro k _
    rw [show a + 1 - (k + 1) = a - k by omega, catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j),
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl hstep]
  -- Swap sums: ∑ k=0..a ∑ r=0..k f(r, k-r, a-k) = ∑ r=0..a ∑ s=0..(a-r) f(r, s, a-r-s)
  trans ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (a - r + 1),
      catalan r * (catalan s * ballotC (a - r - s) b)
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hx1 hx2
      have h1 : x1.2 = x2.2 := congrArg Sigma.fst heq
      have h2 : x1.1 - x1.2 = x2.1 - x2.2 := by
        simpa using congrArg Sigma.snd heq
      exact Sigma.ext (by omega) (by simp [h1])
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_range] at hy
      refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · exact Sigma.ext rfl (by simp)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      dsimp only
      congr 2; congr 1; omega
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]

lemma ballotC_mul_eq_choose (a b : ℕ) :
    ballotC a b * (a + b + 1) = (b + 1) * Nat.choose (2 * a + b) a := by
  induction a generalizing b with
  | zero =>
    rw [ballotC_zero_left]; simp
  | succ a iha =>
    induction b with
    | zero =>
      rw [ballotC_succ_zero, iha 1]
      have h1 : 2 * (a + 1) + 0 = 2 * a + 2 := by omega
      rw [h1]
      have hch := Nat.choose_succ_right_eq (2 * a + 1) a
      have hpas := Nat.choose_succ_succ (2 * a + 1) a
      have hsym : Nat.choose (2 * a + 1) (a + 1) = Nat.choose (2 * a + 1) a := by
        rw [show a + 1 = (2 * a + 1) - a by omega]
        exact Nat.choose_symm (by omega)
      have hch2 : Nat.choose (2 * a + 2) (a + 1) = 2 * Nat.choose (2 * a + 1) a := by
        rw [show 2 * a + 2 = (2 * a + 1) + 1 by omega, hpas, hsym]; ring
      have : ballotC a 1 * (a + 1 + 1) = 2 * Nat.choose (2 * a + 1) a := iha 1
      nlinarith
    | succ b ihb =>
      rw [ballotC_succ_succ, add_mul]
      have h1 : ballotC (a + 1) b * (a + b + 2) = (b + 1) * Nat.choose (2 * a + b + 2) (a + 1) := by
        simpa [show a + 1 + b + 1 = a + b + 2 by omega, show 2 * (a + 1) + b = 2 * a + b + 2 by omega]
          using ihb
      have h2 : ballotC a (b + 2) * (a + b + 3) = (b + 3) * Nat.choose (2 * a + b + 2) a := by
        simpa [show a + (b + 2) + 1 = a + b + 3 by omega, show 2 * a + (b + 2) = 2 * a + b + 2 by omega]
          using iha (b + 2)
      have hpas : Nat.choose (2 * (a + 1) + (b + 1)) (a + 1) =
          Nat.choose (2 * a + b + 2) a + Nat.choose (2 * a + b + 2) (a + 1) := by
        rw [show 2 * (a + 1) + (b + 1) = (2 * a + b + 2) + 1 by omega]
        exact Nat.choose_succ_succ (2 * a + b + 2) a
      have habs : (a + 1) * Nat.choose (2 * a + b + 2) (a + 1) =
          (a + b + 2) * Nat.choose (2 * a + b + 2) a := by
        have h := Nat.choose_succ_right_eq (2 * a + b + 2) a
        rw [show 2 * a + b + 2 - a = a + b + 2 by omega] at h
        linarith
      rw [hpas]
      have hpos : 0 < a + b + 2 := by omega
      apply Nat.eq_of_mul_eq_mul_left hpos
      have hmul : (a + b + 2) * (ballotC (a + 1) b * (a + 1 + (b + 1) + 1) +
          ballotC a (b + 2) * (a + 1 + (b + 1) + 1)) =
          (a + b + 3) * (ballotC (a + 1) b * (a + b + 2)) +
          (a + b + 2) * (ballotC a (b + 2) * (a + b + 3)) := by ring
      rw [hmul, h1, h2]
      nlinarith

lemma choose_add_le_two_pow_mul (a b : ℕ) :
    Nat.choose (2 * a + b) a ≤ 2 ^ b * Nat.choose (2 * a) a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show 2 * a + (b + 1) = (2 * a + b) + 1 by omega, pow_succ']
    cases a with
    | zero =>
      simp only [mul_zero, zero_add, Nat.choose_zero_right, mul_one]
      have := Nat.one_le_two_pow (n := b); omega
    | succ a =>
      rw [Nat.choose_succ_succ]
      have hle : Nat.choose (2 * (a + 1) + b) a ≤ Nat.choose (2 * (a + 1) + b) (a + 1) := by
        have h := Nat.choose_succ_right_eq (2 * (a + 1) + b) a
        have hge : a + 1 ≤ 2 * (a + 1) + b - a := by omega
        have hmul : (a + 1) * Nat.choose (2 * (a + 1) + b) a ≤
            (2 * (a + 1) + b - a) * Nat.choose (2 * (a + 1) + b) a :=
          Nat.mul_le_mul_right _ hge
        have hmul' : (a + 1) * Nat.choose (2 * (a + 1) + b) a ≤
            (a + 1) * Nat.choose (2 * (a + 1) + b) (a + 1) := by linarith
        exact Nat.le_of_mul_le_mul_left hmul' (by omega)
      linarith

lemma succ_mul_catalan_eq_choose (n : ℕ) : (n + 1) * catalan n = Nat.choose (2 * n) n := by
  have h := ballotC_mul_eq_choose n 0
  simp only [ballotC, add_zero] at h
  linarith

lemma ballotC_le_two_pow_mul_catalan (a b : ℕ) :
    ballotC a b ≤ (b + 1) * 2 ^ b * catalan a := by
  have h1 := ballotC_mul_eq_choose a b
  have h2 := choose_add_le_two_pow_mul a b
  have h3 := succ_mul_catalan_eq_choose a
  have hle : ballotC a b * (a + b + 1) ≤ ((b + 1) * 2 ^ b * catalan a) * (a + b + 1) := by
    calc ballotC a b * (a + b + 1)
        = (b + 1) * Nat.choose (2 * a + b) a := h1
      _ ≤ (b + 1) * (2 ^ b * Nat.choose (2 * a) a) := Nat.mul_le_mul_left _ h2
      _ = (b + 1) * 2 ^ b * ((a + 1) * catalan a) := by rw [← h3]; ring
      _ = ((b + 1) * 2 ^ b * catalan a) * (a + 1) := by ring
      _ ≤ ((b + 1) * 2 ^ b * catalan a) * (a + b + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hle (by omega)

lemma succ_mul_two_pow_le_seven_catalan (b : ℕ) :
    (b + 1) * 2 ^ b ≤ 7 * catalan b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rcases lt_or_ge b 4 with hlt | hge
    · interval_cases b
      · norm_num
      · norm_num; have hc := succ_mul_catalan_eq_choose 2; norm_num [Nat.choose] at hc; omega
      · norm_num; have hc := succ_mul_catalan_eq_choose 3; norm_num [Nat.choose] at hc; omega
      · norm_num; have hc := succ_mul_catalan_eq_choose 4; norm_num [Nat.choose] at hc; omega
    · have hcat : (b + 2) * catalan (b + 1) = (4 * b + 2) * catalan b := by
        have h1 := succ_mul_catalan_eq_choose b
        have h2 := succ_mul_catalan_eq_choose (b + 1)
        have hcb : (b + 1) * Nat.choose (2 * (b + 1)) (b + 1) = (4 * b + 2) * Nat.choose (2 * b) b := by
          have hpas : Nat.choose (2 * (b + 1)) (b + 1) = 2 * Nat.choose (2 * b + 1) b := by
            rw [show 2 * (b + 1) = (2 * b + 1) + 1 by omega, Nat.choose_succ_succ]
            have hsym : Nat.choose (2 * b + 1) (b + 1) = Nat.choose (2 * b + 1) b := by
              rw [show b + 1 = (2 * b + 1) - b by omega]
              exact Nat.choose_symm (by omega)
            rw [hsym]; ring
          have hstep1 := Nat.choose_succ_right_eq (2 * b + 1) b
          have hstep2 : (b + 1) * Nat.choose (2 * b + 1) b = (2 * b + 1) * Nat.choose (2 * b) b := by
            have := Nat.add_one_mul_choose_eq (2 * b) b
            have hsym : Nat.choose (2 * b + 1) (b + 1) = Nat.choose (2 * b + 1) b := by
              rw [show b + 1 = (2 * b + 1) - b by omega]
              exact Nat.choose_symm (by omega)
            rw [hsym] at this
            linarith
          nlinarith
        nlinarith
      have hstep : (b + 2) * ((b + 2) * 2 ^ (b + 1)) ≤ (4 * b + 2) * ((b + 1) * 2 ^ b) := by
        rw [pow_succ']
        have hquad : 2 * (b + 2) * (b + 2) ≤ (4 * b + 2) * (b + 1) := by nlinarith
        have hmul := Nat.mul_le_mul_right (2 ^ b) hquad
        linarith
      have hmul : (b + 2) * ((b + 2) * 2 ^ (b + 1)) ≤ (b + 2) * (7 * catalan (b + 1)) := by
        calc (b + 2) * ((b + 2) * 2 ^ (b + 1))
            ≤ (4 * b + 2) * ((b + 1) * 2 ^ b) := hstep
          _ ≤ (4 * b + 2) * (7 * catalan b) := Nat.mul_le_mul_left _ ih
          _ = 7 * ((4 * b + 2) * catalan b) := by ring
          _ = 7 * ((b + 2) * catalan (b + 1)) := by rw [← hcat]
          _ = (b + 2) * (7 * catalan (b + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma ballotC_le_seven_catalan_mul (a b : ℕ) :
    ballotC a b ≤ 7 * catalan a * catalan b := by
  calc ballotC a b ≤ (b + 1) * 2 ^ b * catalan a := ballotC_le_two_pow_mul_catalan a b
    _ ≤ (7 * catalan b) * catalan a := Nat.mul_le_mul_right _ (succ_mul_two_pow_le_seven_catalan b)
    _ = 7 * catalan a * catalan b := by ring

noncomputable instance instFintypeDyckReturnCount (n m : ℕ) :
    Fintype {p : DyckWord // p.semilength = n ∧ returnCount p = m} := by
  classical
  exact Fintype.ofInjective
    (fun x : {p : DyckWord // p.semilength = n ∧ returnCount p = m} =>
      (⟨x.1, x.2.1⟩ : {p : DyckWord // p.semilength = n}))
    (fun x y h => Subtype.ext (congrArg (fun z : {p : DyckWord // p.semilength = n} => z.1) h))

open Classical in
lemma card_dyck_returnCount_le_ballotC :
    ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m} ≤
        ballotC (n - m) (m - 1) := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro n _ hmn
    cases m with
    | zero =>
      -- m = 1: p = p.insidePart.nest, insidePart.semilength = n - 1
      have hle : Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = 1} ≤
          Fintype.card {q : DyckWord // q.semilength = n - 1} := by
        refine Fintype.card_le_of_injective
          (fun x => ⟨x.1.insidePart, ?_⟩) ?_
        · have hp0 : x.1 ≠ 0 := dyckWord_ne_zero_of_semilength_pos (by omega)
          have hrc := returnCount_eq_one_add_outsidePart hp0
          have hout0 : x.1.outsidePart = 0 := by
            by_contra hne
            have := returnCount_pos_of_ne_zero hne; omega
          have hsemi := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp0
          rw [hout0, DyckWord.semilength_zero] at hsemi
          omega
        · intro x y hxy
          have hinx : x.1.insidePart = y.1.insidePart := congrArg Subtype.val hxy
          have hx0 : x.1 ≠ 0 := dyckWord_ne_zero_of_semilength_pos (by omega)
          have hy0 : y.1 ≠ 0 := dyckWord_ne_zero_of_semilength_pos (by omega)
          have hrx := returnCount_eq_one_add_outsidePart hx0
          have hry := returnCount_eq_one_add_outsidePart hy0
          have houtx : x.1.outsidePart = 0 := by
            by_contra hne; have := returnCount_pos_of_ne_zero hne; omega
          have houty : y.1.outsidePart = 0 := by
            by_contra hne; have := returnCount_pos_of_ne_zero hne; omega
          apply Subtype.ext
          rw [← DyckWord.nest_insidePart_add_outsidePart hx0,
              ← DyckWord.nest_insidePart_add_outsidePart hy0, hinx, houtx, houty]
      have hcat : Fintype.card {q : DyckWord // q.semilength = n - 1} = catalan (n - 1) := by
        simpa using DyckWord.card_dyckWord_semilength_eq_catalan (n - 1)
      simpa [ballotC] using le_trans hle (le_of_eq hcat)
    | succ m =>
      -- m + 2 returns: decompose p = insidePart.nest + outsidePart
      let T := Σ k : Fin (n - (m + 2) + 1),
        {q : DyckWord // q.semilength = k.1} ×
        {r : DyckWord // r.semilength = n - 1 - k.1 ∧ returnCount r = m + 1}
      have hinj : Function.Injective (fun x : {p : DyckWord // p.semilength = n ∧ returnCount p = m + 2} =>
          have hp0 : x.1 ≠ 0 := dyckWord_ne_zero_of_semilength_pos (by omega)
          have hrc : returnCount x.1.outsidePart = m + 1 := by
            have := returnCount_eq_one_add_outsidePart hp0; omega
          have hsemi := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp0
          have hsemi' : x.1.insidePart.semilength + x.1.outsidePart.semilength + 1 = n :=
            hsemi.trans x.2.1
          have hle_out : m + 1 ≤ x.1.outsidePart.semilength := by
            rw [← hrc]; exact returnCount_le_semilength x.1.outsidePart
          (⟨⟨x.1.insidePart.semilength, by omega⟩,
            ⟨x.1.insidePart, rfl⟩,
            ⟨x.1.outsidePart, by dsimp only; omega, hrc⟩⟩ : T)) := by
        intro x y hxy
        have h1 : x.1.insidePart.semilength = y.1.insidePart.semilength :=
          congrArg (fun t => t.1.1) hxy
        have hx0 : x.1 ≠ 0 := dyckWord_ne_zero_of_semilength_pos (by omega)
        have hy0 : y.1 ≠ 0 := dyckWord_ne_zero_of_semilength_pos (by omega)
        have h2 : x.1.insidePart = y.1.insidePart := by
          have := congrArg (fun t => t.2.1.1) hxy
          exact this
        have h3 : x.1.outsidePart = y.1.outsidePart := by
          have := congrArg (fun t => t.2.2.1) hxy
          exact this
        apply Subtype.ext
        rw [← DyckWord.nest_insidePart_add_outsidePart hx0,
            ← DyckWord.nest_insidePart_add_outsidePart hy0, h2, h3]
      have hcard_le : Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m + 2} ≤
          Fintype.card T := Fintype.card_le_of_injective _ hinj
      have hT_card : Fintype.card T ≤ ballotC (n - (m + 2)) (m + 1) := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan]
        rw [Fin.sum_univ_eq_sum_range (fun k => catalan k *
          Fintype.card {r : DyckWord // r.semilength = n - 1 - k ∧ returnCount r = m + 1})]
        simp only [ballotC]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        refine Nat.mul_le_mul_left _ ?_
        have hstep := ih (n - 1 - k) (by omega) (by omega)
        rwa [show n - 1 - k - (m + 1) = n - (m + 2) - k by omega] at hstep
      simpa using le_trans hcard_le hT_card

/-! ### Part 3: Polygon Independent-Drop DP, Product Split, and Linear Perron-Frobenius Boost -/

def IsPolyIndep (L : ℕ) (a b has0 : Bool) (D : Finset (ℕ × ℕ)) (dropped : Finset ℕ) : Prop :=
  (∀ e ∈ D, e.1 + 2 ≤ e.2 ∧ e.2 ≤ L ∧ ¬(e.1 = 0 ∧ e.2 = L)) ∧
  (∀ e1 ∈ D, ∀ e2 ∈ D, ¬(e1.1 < e2.1 ∧ e2.1 < e1.2 ∧ e1.2 < e2.2)) ∧
  (∀ v ∈ dropped, 1 ≤ v ∧ v < L) ∧
  (∀ u ∈ dropped, ∀ v ∈ dropped, u + 1 ≠ v) ∧
  (a = true → 1 ∉ dropped) ∧
  (b = true → L - 1 ∉ dropped) ∧
  (∀ v ∈ dropped, ∃ e ∈ D, e.1 = v ∨ e.2 = v) ∧
  (has0 = true ↔ ∃ e ∈ D, e.1 = 0)

lemma polyIndep_dropped_card_le {L : ℕ} {a b has0 : Bool} {D : Finset (ℕ × ℕ)} {dropped : Finset ℕ}
    (h : IsPolyIndep L a b has0 D dropped) : dropped.card ≤ L / 2 := by
  have hle : dropped.card ≤ (Finset.range (L / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun v => (v - 1) / 2) ?_ ?_
    · intro v hv
      have ⟨h1, h2⟩ := h.2.2.1 v hv
      rw [Finset.mem_coe, Finset.mem_range]; dsimp only; omega
    · intro u hu v hv heq
      have ⟨hu1, _⟩ := h.2.2.1 u hu
      have ⟨hv1, _⟩ := h.2.2.1 v hv
      have hne1 := h.2.2.2.1 u hu v hv
      have hne2 := h.2.2.2.1 v hv u hu
      dsimp only at heq; omega
  simpa using hle

noncomputable def indepPolySet (L : ℕ) (a b has0 : Bool) (delta : ℤ) (c : ℕ) :
    Finset (Finset (ℕ × ℕ) × Finset ℕ) := by
  classical
  exact (((Finset.range (L + 1) ×ˢ Finset.range (L + 1)).powerset) ×ˢ
    (Finset.range (L + 1)).powerset).filter fun p =>
      IsPolyIndep L a b has0 p.1 p.2 ∧ (p.1.card : ℤ) - (p.2.card : ℤ) = delta ∧ p.2.card = c

lemma mem_indepPolySet {L : ℕ} {a b has0 : Bool} {delta : ℤ} {c : ℕ}
    {p : Finset (ℕ × ℕ) × Finset ℕ} :
    p ∈ indepPolySet L a b has0 delta c ↔
      IsPolyIndep L a b has0 p.1 p.2 ∧ (p.1.card : ℤ) - (p.2.card : ℤ) = delta ∧ p.2.card = c := by
  classical
  simp only [indepPolySet, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
    and_iff_right_iff_imp]
  rintro ⟨h, _, _⟩
  constructor
  · intro e he
    have ⟨h1, h2, _⟩ := h.1 e he
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro v hv
    have ⟨_, h2⟩ := h.2.2.1 v hv
    rw [Finset.mem_range]; omega

def shiftD (t : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.image fun e => (e.1 + t, e.2 + t)

def shiftV (t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image fun v => v + t

lemma shiftD_card (t : ℕ) (D : Finset (ℕ × ℕ)) : (shiftD t D).card = D.card :=
  Finset.card_image_of_injective _ fun _ _ h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)

lemma shiftV_card (t : ℕ) (S : Finset ℕ) : (shiftV t S).card = S.card :=
  Finset.card_image_of_injective _ fun _ _ h => by omega

lemma indepPolySet_base (L : ℕ) (a b : Bool) :
    1 ≤ (indepPolySet L a b false 0 0).card := by
  have h1 : IsPolyIndep L a b false ∅ ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => Finset.notMem_empty _ h,
     fun _ h => Finset.notMem_empty _ h,
     fun _ h => absurd h (Finset.notMem_empty _),
     ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => absurd h (Finset.notMem_empty _)⟩⟩
  have hmem : ((∅ : Finset (ℕ × ℕ)), (∅ : Finset ℕ)) ∈ indepPolySet L a b false 0 0 :=
    mem_indepPolySet.mpr ⟨h1, by simp, by simp⟩
  exact Finset.one_le_card.mpr ⟨(∅, ∅), hmem⟩

lemma shiftD_injective (t : ℕ) : Function.Injective (shiftD t) := by
  intro D1 D2 h
  ext ⟨u, v⟩
  have := Finset.ext_iff.mp h (u + t, v + t)
  simp only [shiftD, Finset.mem_image, Prod.mk.injEq] at this
  constructor
  · intro hm
    obtain ⟨⟨u', v'⟩, h', hu, hv⟩ := this.mp ⟨(u, v), hm, rfl, rfl⟩
    have : u' = u := by omega
    have : v' = v := by omega
    subst this; simpa [‹u' = u›] using h'
  · intro hm
    obtain ⟨⟨u', v'⟩, h', hu, hv⟩ := this.mpr ⟨(u, v), hm, rfl, rfl⟩
    have : u' = u := by omega
    have : v' = v := by omega
    subst this; simpa [‹u' = u›] using h'

lemma shiftV_injective (t : ℕ) : Function.Injective (shiftV t) := by
  intro S1 S2 h
  ext v
  have := Finset.ext_iff.mp h (v + t)
  simp only [shiftV, Finset.mem_image] at this
  constructor
  · intro hm
    obtain ⟨v', h', hv⟩ := this.mp ⟨v, hm, rfl⟩
    have : v' = v := by omega
    rwa [← this]
  · intro hm
    obtain ⟨v', h', hv⟩ := this.mpr ⟨v, hm, rfl⟩
    have : v' = v := by omega
    rwa [← this]

lemma notMem_shiftD_pair {L t : ℕ} {a b h0 : Bool} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (_ht : t ≤ L) (hp : IsPolyIndep (L - t) a b h0 D S) : (t, L) ∉ shiftD t D := by
  simp only [shiftD, Finset.mem_image, Prod.mk.injEq, not_exists, not_and]
  intro e he h1 h2
  have ⟨_, _, hne⟩ := hp.1 e he
  exact hne ⟨by omega, by omega⟩

lemma notMem_shiftV_left {L t : ℕ} {a b h0 : Bool} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hp : IsPolyIndep L a b h0 D S) : t ∉ shiftV t S := by
  simp only [shiftV, Finset.mem_image, not_exists, not_and]
  intro v hv h
  have ⟨h1, _⟩ := hp.2.2.1 v hv
  omega

open Classical in
lemma card_disjoint_union_le {α : Type*} [DecidableEq α] {T : Finset α}
    {ι : Type*} (I : Finset ι) (F : ι → Finset α)
    (hsub : ∀ i ∈ I, F i ⊆ T)
    (hdisj : (I : Set ι).PairwiseDisjoint F) :
    ∑ i ∈ I, (F i).card ≤ T.card := by
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

open Classical in
lemma indepPolySet_P0_step {L : ℕ} (hL : 3 ≤ L) (a b : Bool) (delta : ℤ) (c : ℕ) :
    (indepPolySet (L - 1) false b false delta c).card +
    (indepPolySet (L - 1) false b true delta c).card +
    (if a = false ∧ 1 ≤ c then (indepPolySet (L - 1) true b true (delta + 1) (c - 1)).card else 0) +
    (indepPolySet (L - 1) false b false (delta - 1) c).card +
    (indepPolySet (L - 1) false b true (delta - 1) c).card +
    (if a = false ∧ 1 ≤ c then
      (indepPolySet (L - 1) true b false delta (c - 1)).card +
      (indepPolySet (L - 1) true b true delta (c - 1)).card else 0) ≤
    (indepPolySet L a b false delta c).card := by
  let mk (e1L drop1 : Bool) (p : Finset (ℕ × ℕ) × Finset ℕ) : Finset (ℕ × ℕ) × Finset ℕ :=
    (if e1L then insert (1, L) (shiftD 1 p.1) else shiftD 1 p.1,
     if drop1 then insert 1 (shiftV 1 p.2) else shiftV 1 p.2)
  -- Helper: check mk maps valid sub-poly into indepPolySet L a b false delta c
  have hmk_mem : ∀ (e1L drop1 a' hR : Bool) (d' : ℤ) (c' : ℕ),
      (drop1 = true → a = false ∧ a' = true ∧ (e1L = true ∨ hR = true)) →
      d' + (if e1L then 1 else 0) - (if drop1 then 1 else 0) = delta →
      c' + (if drop1 then 1 else 0) = c →
      ∀ p ∈ indepPolySet (L - 1) a' b hR d' c',
        mk e1L drop1 p ∈ indepPolySet L a b false delta c := by
    intro e1L drop1 a' hR d' c' hdrop hd hc p hp
    rw [mem_indepPolySet] at hp ⊢
    rcases hp with ⟨hp, hpd, hpc⟩
    have hnotD : (1, L) ∉ shiftD 1 p.1 := notMem_shiftD_pair (by omega) hp
    have hnotV : 1 ∉ shiftV 1 p.2 := notMem_shiftV_left hp
    have hcardD : (mk e1L drop1 p).1.card = p.1.card + (if e1L then 1 else 0) := by
      dsimp only [mk]; cases e1L <;> simp [hnotD, shiftD_card]
    have hcardV : (mk e1L drop1 p).2.card = p.2.card + (if drop1 then 1 else 0) := by
      dsimp only [mk]; cases drop1 <;> simp [hnotV, shiftV_card]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro e he
      dsimp only [mk] at he
      have hcase : (e = (1, L) ∧ e1L = true) ∨ e ∈ shiftD 1 p.1 := by
        cases e1L <;> simp at he <;> tauto
      rcases hcase with ⟨rfl, _⟩ | he'
      · omega
      · simp only [shiftD, Finset.mem_image] at he'
        rcases he' with ⟨e0, he0, rfl⟩
        have ⟨h1, h2, _⟩ := hp.1 e0 he0; omega
    · intro e1 he1 e2 he2 hcross
      dsimp only [mk] at he1 he2
      have hc1 : (e1 = (1, L) ∧ e1L = true) ∨ e1 ∈ shiftD 1 p.1 := by
        cases e1L <;> simp at he1 <;> tauto
      have hc2 : (e2 = (1, L) ∧ e1L = true) ∨ e2 ∈ shiftD 1 p.1 := by
        cases e1L <;> simp at he2 <;> tauto
      rcases hc1 with ⟨rfl, _⟩ | h1
      · rcases hc2 with ⟨rfl, _⟩ | h2
        · omega
        · simp only [shiftD, Finset.mem_image] at h2
          rcases h2 with ⟨e0, he0, rfl⟩
          have ⟨_, hle, _⟩ := hp.1 e0 he0; omega
      · rcases hc2 with ⟨rfl, _⟩ | h2
        · simp only [shiftD, Finset.mem_image] at h1
          rcases h1 with ⟨e0, he0, rfl⟩
          have ⟨_, hle, _⟩ := hp.1 e0 he0; omega
        · simp only [shiftD, Finset.mem_image] at h1 h2
          rcases h1 with ⟨e1', he1', rfl⟩
          rcases h2 with ⟨e2', he2', rfl⟩
          exact hp.2.1 e1' he1' e2' he2' (by omega)
    · intro v hv
      dsimp only [mk] at hv
      have hcase : (v = 1 ∧ drop1 = true) ∨ v ∈ shiftV 1 p.2 := by
        cases drop1 <;> simp at hv <;> tauto
      rcases hcase with ⟨rfl, _⟩ | hv'
      · omega
      · simp only [shiftV, Finset.mem_image] at hv'
        rcases hv' with ⟨v0, hv0, rfl⟩
        have ⟨h1, h2⟩ := hp.2.2.1 v0 hv0; omega
    · intro u hu v hv
      dsimp only [mk] at hu hv
      have hcu : (u = 1 ∧ drop1 = true) ∨ u ∈ shiftV 1 p.2 := by
        cases drop1 <;> simp at hu <;> tauto
      have hcv : (v = 1 ∧ drop1 = true) ∨ v ∈ shiftV 1 p.2 := by
        cases drop1 <;> simp at hv <;> tauto
      rcases hcu with ⟨rfl, hd1⟩ | hu'
      · rcases hcv with ⟨rfl, _⟩ | hv'
        · omega
        · simp only [shiftV, Finset.mem_image] at hv'
          rcases hv' with ⟨v0, hv0, rfl⟩
          have ⟨_, ha', _⟩ := hdrop hd1
          have h1not := hp.2.2.2.2.1 ha'
          intro heq
          have : v0 = 1 := by omega
          exact h1not (this ▸ hv0)
      · rcases hcv with ⟨rfl, _⟩ | hv'
        · simp only [shiftV, Finset.mem_image] at hu'
          rcases hu' with ⟨u0, hu0, rfl⟩
          have ⟨h1, _⟩ := hp.2.2.1 u0 hu0; omega
        · simp only [shiftV, Finset.mem_image] at hu' hv'
          rcases hu' with ⟨u0, hu0, rfl⟩
          rcases hv' with ⟨v0, hv0, rfl⟩
          have hne := hp.2.2.2.1 u0 hu0 v0 hv0; omega
    · intro ha h1in
      dsimp only [mk] at h1in
      have hcase : (1 = 1 ∧ drop1 = true) ∨ 1 ∈ shiftV 1 p.2 := by
        cases drop1 <;> simp at h1in <;> tauto
      rcases hcase with ⟨_, hd1⟩ | h1'
      · have ⟨haf, _, _⟩ := hdrop hd1; rw [ha] at haf; cases haf
      · exact hnotV h1'
    · intro hb hLm1
      dsimp only [mk] at hLm1
      have h2 : L - 1 ∈ shiftV 1 p.2 := by
        cases drop1
        · simpa using hLm1
        · simp only [↓reduceIte, Finset.mem_insert] at hLm1
          rcases hLm1 with h1 | h2
          · omega
          · exact h2
      simp only [shiftV, Finset.mem_image] at h2
      rcases h2 with ⟨v0, hv0, hv0eq⟩
      have hb' := hp.2.2.2.2.2.1 hb
      have : v0 = L - 1 - 1 := by omega
      exact hb' (this ▸ hv0)
    · intro v hv
      dsimp only [mk] at hv
      have hcase : (v = 1 ∧ drop1 = true) ∨ v ∈ shiftV 1 p.2 := by
        cases drop1 <;> simp at hv <;> tauto
      rcases hcase with ⟨rfl, hd1⟩ | hv'
      · rcases (hdrop hd1).2.2 with he1L | hhR
        · refine ⟨(1, L), ?_, Or.inl rfl⟩
          dsimp only [mk]; rw [he1L]; simp
        · obtain ⟨e0, he0, he01⟩ := hp.2.2.2.2.2.2.2.mp hhR
          refine ⟨(e0.1 + 1, e0.2 + 1), ?_, Or.inl (by omega)⟩
          dsimp only [mk]
          have hmem : (e0.1 + 1, e0.2 + 1) ∈ shiftD 1 p.1 :=
            Finset.mem_image.mpr ⟨e0, he0, rfl⟩
          cases e1L <;> simp [hmem]
      · simp only [shiftV, Finset.mem_image] at hv'
        rcases hv' with ⟨v0, hv0, rfl⟩
        obtain ⟨e0, he0, hinc⟩ := hp.2.2.2.2.2.2.1 v0 hv0
        refine ⟨(e0.1 + 1, e0.2 + 1), ?_, ?_⟩
        · dsimp only [mk]
          have hmem : (e0.1 + 1, e0.2 + 1) ∈ shiftD 1 p.1 :=
            Finset.mem_image.mpr ⟨e0, he0, rfl⟩
          cases e1L <;> simp [hmem]
        · rcases hinc with h1 | h2
          · left; omega
          · right; omega
    · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro e he
      dsimp only [mk] at he
      have hcase : (e = (1, L) ∧ e1L = true) ∨ e ∈ shiftD 1 p.1 := by
        cases e1L <;> simp at he <;> tauto
      rcases hcase with ⟨rfl, _⟩ | he'
      · omega
      · simp only [shiftD, Finset.mem_image] at he'
        rcases he' with ⟨e0, _, rfl⟩; omega
    · rw [hcardD, hcardV]; cases e1L <;> cases drop1 <;> simp at hd ⊢ <;> omega
    · rw [hcardV]; omega
  -- Helper: card of image under mk e1L drop1 equals card of source
  have hmk_card : ∀ (e1L drop1 a' hR : Bool) (d' : ℤ) (c' : ℕ),
      ((indepPolySet (L - 1) a' b hR d' c').image (mk e1L drop1)).card =
      (indepPolySet (L - 1) a' b hR d' c').card := by
    intro e1L drop1 a' hR d' c'
    refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
    have hp' := (mem_indepPolySet.mp hp).1
    have hq' := (mem_indepPolySet.mp hq).1
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [mk] at h1 h2
    have hD : p.1 = q.1 := by
      apply shiftD_injective 1
      cases e1L
      · simpa using h1
      · have hnotp := notMem_shiftD_pair (by omega) hp'
        have hnotq := notMem_shiftD_pair (by omega) hq'
        have he := congrArg (fun s : Finset (ℕ × ℕ) => s.erase (1, L)) h1
        simpa [Finset.erase_insert hnotp, Finset.erase_insert hnotq] using he
    have hV : p.2 = q.2 := by
      apply shiftV_injective 1
      cases drop1
      · simpa using h2
      · have hnotp := notMem_shiftV_left (t := 1) hp'
        have hnotq := notMem_shiftV_left (t := 1) hq'
        have he := congrArg (fun s : Finset ℕ => s.erase 1) h2
        simpa [Finset.erase_insert hnotp, Finset.erase_insert hnotq] using he
    exact Prod.ext hD hV
  -- Classifier for disjointness of the 7 images: (e1L, drop1, hR)
  have hcls : ∀ (e1L drop1 a' hR : Bool) (d' : ℤ) (c' : ℕ)
      (p : Finset (ℕ × ℕ) × Finset ℕ), p ∈ indepPolySet (L - 1) a' b hR d' c' →
      (((1, L) ∈ (mk e1L drop1 p).1 ↔ e1L = true) ∧
       (1 ∈ (mk e1L drop1 p).2 ↔ drop1 = true) ∧
       ((∃ e ∈ (mk e1L drop1 p).1, e.1 = 1 ∧ e.2 < L) ↔ hR = true)) := by
    intro e1L drop1 a' hR d' c' p hp
    have hp' := (mem_indepPolySet.mp hp).1
    have hnotD := notMem_shiftD_pair (by omega) hp'
    have hnotV := notMem_shiftV_left (t := 1) hp'
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [mk]; cases e1L <;> simp [hnotD]
    · dsimp only [mk]; cases drop1 <;> simp [hnotV]
    · dsimp only [mk]
      rw [hp'.2.2.2.2.2.2.2]
      constructor
      · rintro ⟨e, he, he1, he2⟩
        have hcase : (e = (1, L) ∧ e1L = true) ∨ e ∈ shiftD 1 p.1 := by
          cases e1L <;> simp at he <;> tauto
        rcases hcase with ⟨rfl, _⟩ | he'
        · omega
        · simp only [shiftD, Finset.mem_image] at he'
          rcases he' with ⟨e0, he0, rfl⟩
          exact ⟨e0, he0, by omega⟩
      · rintro ⟨e0, he0, he01⟩
        have ⟨_, hle, hne⟩ := hp'.1 e0 he0
        refine ⟨(e0.1 + 1, e0.2 + 1), ?_, by omega, by omega⟩
        have hmem : (e0.1 + 1, e0.2 + 1) ∈ shiftD 1 p.1 := Finset.mem_image.mpr ⟨e0, he0, rfl⟩
        cases e1L <;> simp [hmem]
  -- Assemble the 7 disjoint images into Fin 7
  let F : Fin 7 → Finset (Finset (ℕ × ℕ) × Finset ℕ) := fun i =>
    match i with
    | ⟨0, _⟩ => (indepPolySet (L - 1) false b false delta c).image (mk false false)
    | ⟨1, _⟩ => (indepPolySet (L - 1) false b true delta c).image (mk false false)
    | ⟨2, _⟩ => if a = false ∧ 1 ≤ c then
                  (indepPolySet (L - 1) true b true (delta + 1) (c - 1)).image (mk false true)
                else ∅
    | ⟨3, _⟩ => (indepPolySet (L - 1) false b false (delta - 1) c).image (mk true false)
    | ⟨4, _⟩ => (indepPolySet (L - 1) false b true (delta - 1) c).image (mk true false)
    | ⟨5, _⟩ => if a = false ∧ 1 ≤ c then
                  (indepPolySet (L - 1) true b false delta (c - 1)).image (mk true true)
                else ∅
    | ⟨6, _⟩ => if a = false ∧ 1 ≤ c then
                  (indepPolySet (L - 1) true b true delta (c - 1)).image (mk true true)
                else ∅
  let tag : Fin 7 → Bool × Bool × Bool := fun i =>
    match i with
    | ⟨0, _⟩ => (false, false, false)
    | ⟨1, _⟩ => (false, false, true)
    | ⟨2, _⟩ => (false, true, true)
    | ⟨3, _⟩ => (true, false, false)
    | ⟨4, _⟩ => (true, false, true)
    | ⟨5, _⟩ => (true, true, false)
    | ⟨6, _⟩ => (true, true, true)
  have htag_inj : Function.Injective tag := by decide
  have htag : ∀ i : Fin 7, ∀ q ∈ F i,
      tag i = (decide ((1, L) ∈ q.1), decide (1 ∈ q.2), decide (∃ e ∈ q.1, e.1 = 1 ∧ e.2 < L)) := by
    intro i q hq
    fin_cases i
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have ⟨h1, h2, h3⟩ := hcls false false false false delta c p hp
      simp [tag, h1, h2, h3]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have ⟨h1, h2, h3⟩ := hcls false false false true delta c p hp
      simp [tag, h1, h2, h3]
    · dsimp only [F] at hq
      split_ifs at hq with hcond
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have ⟨h1, h2, h3⟩ := hcls false true true true (delta + 1) (c - 1) p hp
        simp [tag, h1, h2, h3]
      · simp at hq
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have ⟨h1, h2, h3⟩ := hcls true false false false (delta - 1) c p hp
      simp [tag, h1, h2, h3]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have ⟨h1, h2, h3⟩ := hcls true false false true (delta - 1) c p hp
      simp [tag, h1, h2, h3]
    · dsimp only [F] at hq
      split_ifs at hq with hcond
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have ⟨h1, h2, h3⟩ := hcls true true true false delta (c - 1) p hp
        simp [tag, h1, h2, h3]
      · simp at hq
    · dsimp only [F] at hq
      split_ifs at hq with hcond
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have ⟨h1, h2, h3⟩ := hcls true true true true delta (c - 1) p hp
        simp [tag, h1, h2, h3]
      · simp at hq
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 7)), F i ⊆ indepPolySet L a b false delta c := by
    intro i _ q hq
    fin_cases i
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hmk_mem false false false false delta c (by simp) (by simp) (by simp) p hp
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hmk_mem false false false true delta c (by simp) (by simp) (by simp) p hp
    · dsimp only [F] at hq; split_ifs at hq with hcond
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact hmk_mem false true true true (delta + 1) (c - 1)
          (fun _ => ⟨hcond.1, rfl, Or.inr rfl⟩) (by simp) (by simp; omega) p hp
      · simp at hq
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hmk_mem true false false false (delta - 1) c (by simp) (by simp) (by simp) p hp
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hmk_mem true false false true (delta - 1) c (by simp) (by simp) (by simp) p hp
    · dsimp only [F] at hq; split_ifs at hq with hcond
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact hmk_mem true true true false delta (c - 1)
          (fun _ => ⟨hcond.1, rfl, Or.inl rfl⟩) (by simp) (by simp; omega) p hp
      · simp at hq
    · dsimp only [F] at hq; split_ifs at hq with hcond
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact hmk_mem true true true true delta (c - 1)
          (fun _ => ⟨hcond.1, rfl, Or.inl rfl⟩) (by simp) (by simp; omega) p hp
      · simp at hq
  have hdisj : ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint F := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro q hi hj
    exact hij (htag_inj ((htag i q hi).trans (htag j q hj).symm))
  have hsum := card_disjoint_union_le Finset.univ F hsub hdisj
  rw [Fin.sum_univ_seven] at hsum
  have hc0 : (F 0).card = (indepPolySet (L - 1) false b false delta c).card := hmk_card ..
  have hc1 : (F 1).card = (indepPolySet (L - 1) false b true delta c).card := hmk_card ..
  have hc2 : (F 2).card = if a = false ∧ 1 ≤ c then
      (indepPolySet (L - 1) true b true (delta + 1) (c - 1)).card else 0 := by
    dsimp only [F]; split_ifs <;> simp [hmk_card]
  have hc3 : (F 3).card = (indepPolySet (L - 1) false b false (delta - 1) c).card := hmk_card ..
  have hc4 : (F 4).card = (indepPolySet (L - 1) false b true (delta - 1) c).card := hmk_card ..
  have hc5 : (F 5).card = if a = false ∧ 1 ≤ c then
      (indepPolySet (L - 1) true b false delta (c - 1)).card else 0 := by
    dsimp only [F]; split_ifs <;> simp [hmk_card]
  have hc6 : (F 6).card = if a = false ∧ 1 ≤ c then
      (indepPolySet (L - 1) true b true delta (c - 1)).card else 0 := by
    dsimp only [F]; split_ifs <;> simp [hmk_card]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6] at hsum
  split_ifs at hsum ⊢ <;> omega

noncomputable def indepPolySum (L : ℕ) (a b : Bool) (delta : ℤ) (c : ℕ) :
    Finset (Finset (ℕ × ℕ) × Finset ℕ) := by
  classical
  exact indepPolySet L a b false delta c ∪ indepPolySet L a b true delta c

lemma indepPolySum_card (L : ℕ) (a b : Bool) (delta : ℤ) (c : ℕ) :
    (indepPolySum L a b delta c).card =
      (indepPolySet L a b false delta c).card + (indepPolySet L a b true delta c).card := by
  classical
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro p h0 h1
  have hp0 := (mem_indepPolySet.mp h0).1.2.2.2.2.2.2.2
  have hp1 := (mem_indepPolySet.mp h1).1.2.2.2.2.2.2.2
  have hex := hp1.mp rfl
  have hf := hp0.mpr hex
  cases hf

lemma mem_indepPolySum {L : ℕ} {a b : Bool} {delta : ℤ} {c : ℕ}
    {p : Finset (ℕ × ℕ) × Finset ℕ} :
    p ∈ indepPolySum L a b delta c ↔
      ∃ h0 : Bool, IsPolyIndep L a b h0 p.1 p.2 ∧
        (p.1.card : ℤ) - (p.2.card : ℤ) = delta ∧ p.2.card = c := by
  classical
  simp only [indepPolySum, Finset.mem_union, mem_indepPolySet]
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨h0, h⟩
    cases h0
    · left; exact h
    · right; exact h

def mkEndP1 (L : ℕ) (dropt : Bool) (p : Finset (ℕ × ℕ) × Finset ℕ) :
    Finset (ℕ × ℕ) × Finset ℕ :=
  (insert (0, L - 1) p.1, if dropt then insert (L - 1) p.2 else p.2)

def mkMidP1 (L t : ℕ) (etL dropt : Bool)
    (pq : (Finset (ℕ × ℕ) × Finset ℕ) × (Finset (ℕ × ℕ) × Finset ℕ)) :
    Finset (ℕ × ℕ) × Finset ℕ :=
  (insert (0, t) (pq.1.1 ∪ shiftD t pq.2.1 ∪ (if etL then {(t, L)} else ∅)),
   pq.1.2 ∪ shiftV t pq.2.2 ∪ (if dropt then {t} else ∅))

lemma mkEndP1_mem {L : ℕ} (hL : 3 ≤ L) {a b dropt b' : Bool} {delta d' : ℤ} {c c' : ℕ}
    (hdrop : dropt = true → b = false ∧ b' = true)
    (hd : d' + 1 - (if dropt then 1 else 0) = delta)
    (hc : c' + (if dropt then 1 else 0) = c)
    {p : Finset (ℕ × ℕ) × Finset ℕ} (hp : p ∈ indepPolySum (L - 1) a b' d' c') :
    mkEndP1 L dropt p ∈ indepPolySet L a b true delta c := by
  obtain ⟨h0, hp, hpd, hpc⟩ := mem_indepPolySum.mp hp
  have hnotD : (0, L - 1) ∉ p.1 := fun hm => (hp.1 (0, L - 1) hm).2.2 ⟨rfl, rfl⟩
  have hnotV : L - 1 ∉ p.2 := fun hm => by have := (hp.2.2.1 (L - 1) hm).2; omega
  have hcardD : (mkEndP1 L dropt p).1.card = p.1.card + 1 := Finset.card_insert_of_notMem hnotD
  have hcardV : (mkEndP1 L dropt p).2.card = p.2.card + (if dropt then 1 else 0) := by
    dsimp only [mkEndP1]; cases dropt <;> simp [hnotV]
  have hmemV : ∀ v ∈ (mkEndP1 L dropt p).2, (v = L - 1 ∧ dropt = true) ∨ v ∈ p.2 := by
    intro v hv; dsimp only [mkEndP1] at hv
    cases dropt
    · exact Or.inr hv
    · simp only [↓reduceIte, Finset.mem_insert] at hv
      rcases hv with rfl | hv'
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr hv'
  rw [mem_indepPolySet]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    dsimp only [mkEndP1] at he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he'
    · omega
    · have ⟨h1, h2, _⟩ := hp.1 e he'; omega
  · intro e1 he1 e2 he2 hcross
    dsimp only [mkEndP1] at he1 he2
    rw [Finset.mem_insert] at he1 he2
    rcases he1 with rfl | h1
    · rcases he2 with rfl | h2
      · omega
      · have ⟨_, hle, _⟩ := hp.1 e2 h2; omega
    · rcases he2 with rfl | h2
      · have ⟨_, hle, _⟩ := hp.1 e1 h1; omega
      · exact hp.2.1 e1 h1 e2 h2 hcross
  · intro v hv
    rcases hmemV v hv with ⟨rfl, _⟩ | hv'
    · omega
    · have ⟨h1, h2⟩ := hp.2.2.1 v hv'; omega
  · intro u hu v hv
    rcases hmemV u hu with ⟨rfl, _⟩ | hu'
    · rcases hmemV v hv with ⟨rfl, _⟩ | hv'
      · omega
      · have ⟨_, h2⟩ := hp.2.2.1 v hv'; omega
    · rcases hmemV v hv with ⟨rfl, hd1⟩ | hv'
      · have ⟨_, hb'⟩ := hdrop hd1
        have hnot := hp.2.2.2.2.2.1 hb'
        intro heq
        have : u = L - 1 - 1 := by omega
        exact hnot (this ▸ hu')
      · exact hp.2.2.2.1 u hu' v hv'
  · intro ha h1in
    rcases hmemV 1 h1in with ⟨h1, _⟩ | h2
    · omega
    · exact hp.2.2.2.2.1 ha h2
  · intro hb hLm1
    rcases hmemV (L - 1) hLm1 with ⟨_, hd1⟩ | h2
    · have ⟨hbf, _⟩ := hdrop hd1; rw [hb] at hbf; cases hbf
    · exact hnotV h2
  · intro v hv
    rcases hmemV v hv with ⟨rfl, _⟩ | hv'
    · exact ⟨(0, L - 1), Finset.mem_insert_self _ _, Or.inr rfl⟩
    · obtain ⟨e0, he0, hinc⟩ := hp.2.2.2.2.2.2.1 v hv'
      exact ⟨e0, Finset.mem_insert_of_mem he0, hinc⟩
  · simp only [true_iff]
    exact ⟨(0, L - 1), Finset.mem_insert_self _ _, rfl⟩
  · rw [hcardD, hcardV]; cases dropt <;>
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hd ⊢ <;> omega
  · rw [hcardV]; omega

lemma mkMidP1_mem {L t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ L - 2)
    {a b etL dropt : Bool} {delta dL dR : ℤ} {c cL cR : ℕ}
    (hd : dL + dR + 1 + (if etL then 1 else 0) - (if dropt then 1 else 0) = delta)
    (hc : cL + cR + (if dropt then 1 else 0) = c)
    {pL pR : Finset (ℕ × ℕ) × Finset ℕ}
    (hpL : pL ∈ indepPolySum t a dropt dL cL) (hpR : pR ∈ indepPolySum (L - t) dropt b dR cR) :
    mkMidP1 L t etL dropt (pL, pR) ∈ indepPolySet L a b true delta c := by
  obtain ⟨_, hpL, hdL, hcL⟩ := mem_indepPolySum.mp hpL
  obtain ⟨_, hpR, hdR, hcR⟩ := mem_indepPolySum.mp hpR
  have hdisjD1 : Disjoint pL.1 (shiftD t pR.1) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have ⟨_, h2, _⟩ := hpL.1 e he1
    simp only [shiftD, Finset.mem_image] at he2
    rcases he2 with ⟨e0, he0, rfl⟩
    have ⟨h3, _, _⟩ := hpR.1 e0 he0; omega
  have hnot_tL_L : (t, L) ∉ pL.1 := fun hm => by have := (hpL.1 _ hm).2.1; omega
  have hnot_tL_R : (t, L) ∉ shiftD t pR.1 := notMem_shiftD_pair (by omega) hpR
  have hnot_0t_L : (0, t) ∉ pL.1 := fun hm => (hpL.1 _ hm).2.2 ⟨rfl, rfl⟩
  have hnot_0t_R : (0, t) ∉ shiftD t pR.1 := by
    simp only [shiftD, Finset.mem_image, Prod.mk.injEq, not_exists, not_and]
    intro e _ h1 _; omega
  have hdisjD2 : Disjoint (pL.1 ∪ shiftD t pR.1) (if etL then {(t, L)} else ∅) := by
    cases etL <;> simp [hnot_tL_L, hnot_tL_R]
  have hnot_0t : (0, t) ∉ pL.1 ∪ shiftD t pR.1 ∪ (if etL then {(t, L)} else ∅) := by
    cases etL <;> simp [hnot_0t_L, hnot_0t_R, show (0 : ℕ) ≠ t by omega]
  have hcardD : (mkMidP1 L t etL dropt (pL, pR)).1.card =
      pL.1.card + pR.1.card + 1 + (if etL then 1 else 0) := by
    dsimp only [mkMidP1]
    rw [Finset.card_insert_of_notMem hnot_0t, Finset.card_union_of_disjoint hdisjD2,
        Finset.card_union_of_disjoint hdisjD1, shiftD_card]
    cases etL <;> simp
  have hdisjV1 : Disjoint pL.2 (shiftV t pR.2) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have ⟨_, h2⟩ := hpL.2.2.1 v hv1
    simp only [shiftV, Finset.mem_image] at hv2
    rcases hv2 with ⟨v0, hv0, rfl⟩
    have ⟨h3, _⟩ := hpR.2.2.1 v0 hv0; omega
  have hnot_t_L : t ∉ pL.2 := fun hm => by have := (hpL.2.2.1 t hm).2; omega
  have hnot_t_R : t ∉ shiftV t pR.2 := notMem_shiftV_left (t := t) hpR
  have hdisjV2 : Disjoint (pL.2 ∪ shiftV t pR.2) (if dropt then {t} else ∅) := by
    cases dropt <;> simp [hnot_t_L, hnot_t_R]
  have hcardV : (mkMidP1 L t etL dropt (pL, pR)).2.card =
      pL.2.card + pR.2.card + (if dropt then 1 else 0) := by
    dsimp only [mkMidP1]
    rw [Finset.card_union_of_disjoint hdisjV2, Finset.card_union_of_disjoint hdisjV1, shiftV_card]
    cases dropt <;> simp
  have hmemD : ∀ e ∈ (mkMidP1 L t etL dropt (pL, pR)).1,
      e = (0, t) ∨ e ∈ pL.1 ∨ e ∈ shiftD t pR.1 ∨ (etL = true ∧ e = (t, L)) := by
    intro e he; dsimp only [mkMidP1] at he
    cases etL
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_insert,
        Finset.mem_union] at he
      rcases he with rfl | hL | hR
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hL)
      · exact Or.inr (Or.inr (Or.inl hR))
    · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at he
      rcases he with rfl | (hL | hR) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hL)
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hmemV : ∀ v ∈ (mkMidP1 L t etL dropt (pL, pR)).2,
      v ∈ pL.2 ∨ v ∈ shiftV t pR.2 ∨ (dropt = true ∧ v = t) := by
    intro v hv; dsimp only [mkMidP1] at hv
    cases dropt
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_union] at hv
      rcases hv with hL | hR
      · exact Or.inl hL
      · exact Or.inr (Or.inl hR)
    · simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hv
      rcases hv with (hL | hR) | rfl
      · exact Or.inl hL
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  rw [mem_indepPolySet]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases hmemD e he with rfl | heL | heR | ⟨_, rfl⟩
    · omega
    · have ⟨h1, h2, _⟩ := hpL.1 e heL; omega
    · simp only [shiftD, Finset.mem_image] at heR
      rcases heR with ⟨e0, he0, rfl⟩
      have ⟨h1, h2, _⟩ := hpR.1 e0 he0; omega
    · omega
  · intro e1 he1 e2 he2 hcross
    rcases hmemD e1 he1 with rfl | h1 | h1 | ⟨_, rfl⟩ <;>
    rcases hmemD e2 he2 with rfl | h2 | h2 | ⟨_, rfl⟩
    · omega
    · have ⟨_, hle, _⟩ := hpL.1 e2 h2; omega
    · simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, _, rfl⟩; omega
    · omega
    · have ⟨_, hle, _⟩ := hpL.1 e1 h1; omega
    · exact hpL.2.1 e1 h1 e2 h2 hcross
    · have ⟨_, hle, _⟩ := hpL.1 e1 h1
      simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, _, rfl⟩; omega
    · have ⟨_, hle, _⟩ := hpL.1 e1 h1; omega
    · simp only [shiftD, Finset.mem_image] at h1; rcases h1 with ⟨e0, _, rfl⟩; omega
    · have ⟨_, hle, _⟩ := hpL.1 e2 h2
      simp only [shiftD, Finset.mem_image] at h1; rcases h1 with ⟨e0, _, rfl⟩; omega
    · simp only [shiftD, Finset.mem_image] at h1 h2
      rcases h1 with ⟨e1', he1', rfl⟩; rcases h2 with ⟨e2', he2', rfl⟩
      exact hpR.2.1 e1' he1' e2' he2' (by omega)
    · simp only [shiftD, Finset.mem_image] at h1
      rcases h1 with ⟨e0, he0, rfl⟩; have ⟨_, hle, _⟩ := hpR.1 e0 he0; omega
    · omega
    · have ⟨_, hle, _⟩ := hpL.1 e2 h2; omega
    · simp only [shiftD, Finset.mem_image] at h2
      rcases h2 with ⟨e0, he0, rfl⟩; have ⟨_, hle, _⟩ := hpR.1 e0 he0; omega
    · omega
  · intro v hv
    rcases hmemV v hv with hvL | hvR | ⟨_, rfl⟩
    · have ⟨h1, h2⟩ := hpL.2.2.1 v hvL; omega
    · simp only [shiftV, Finset.mem_image] at hvR
      rcases hvR with ⟨v0, hv0, rfl⟩; have ⟨h1, h2⟩ := hpR.2.2.1 v0 hv0; omega
    · omega
  · intro u hu v hv
    rcases hmemV u hu with huL | huR | ⟨hd1, hu_eq⟩ <;>
    rcases hmemV v hv with hvL | hvR | ⟨hd2, hv_eq⟩
    · exact hpL.2.2.2.1 u huL v hvL
    · have ⟨_, h2⟩ := hpL.2.2.1 u huL
      simp only [shiftV, Finset.mem_image] at hvR
      rcases hvR with ⟨v0, hv0, rfl⟩; have ⟨h3, _⟩ := hpR.2.2.1 v0 hv0; omega
    · have hnot := hpL.2.2.2.2.2.1 hd2
      intro heq; have : u = t - 1 := by omega
      exact hnot (this ▸ huL)
    · have ⟨_, h2⟩ := hpL.2.2.1 v hvL
      simp only [shiftV, Finset.mem_image] at huR
      rcases huR with ⟨u0, hu0, rfl⟩; have ⟨h3, _⟩ := hpR.2.2.1 u0 hu0; omega
    · simp only [shiftV, Finset.mem_image] at huR hvR
      rcases huR with ⟨u0, hu0, rfl⟩; rcases hvR with ⟨v0, hv0, rfl⟩
      have hne := hpR.2.2.2.1 u0 hu0 v0 hv0; omega
    · simp only [shiftV, Finset.mem_image] at huR
      rcases huR with ⟨u0, hu0, rfl⟩; have ⟨h3, _⟩ := hpR.2.2.1 u0 hu0; omega
    · have ⟨_, h2⟩ := hpL.2.2.1 v hvL; omega
    · simp only [shiftV, Finset.mem_image] at hvR
      rcases hvR with ⟨v0, hv0, rfl⟩
      have hnot := hpR.2.2.2.2.1 hd1
      intro heq; have : v0 = 1 := by omega
      exact hnot (this ▸ hv0)
    · omega
  · intro ha h1in
    rcases hmemV 1 h1in with h1L | h1R | ⟨_, h1t⟩
    · exact hpL.2.2.2.2.1 ha h1L
    · simp only [shiftV, Finset.mem_image] at h1R
      rcases h1R with ⟨v0, hv0, hv0eq⟩; have ⟨h3, _⟩ := hpR.2.2.1 v0 hv0; omega
    · omega
  · intro hb hLm1
    rcases hmemV (L - 1) hLm1 with hL1 | hR1 | ⟨_, hLt⟩
    · have ⟨_, h2⟩ := hpL.2.2.1 (L - 1) hL1; omega
    · simp only [shiftV, Finset.mem_image] at hR1
      rcases hR1 with ⟨v0, hv0, hv0eq⟩
      have hnot := hpR.2.2.2.2.2.1 hb
      have : v0 = L - t - 1 := by omega
      exact hnot (this ▸ hv0)
    · omega
  · intro v hv
    rcases hmemV v hv with hvL | hvR | ⟨_, hv_eq⟩
    · obtain ⟨e0, he0, hinc⟩ := hpL.2.2.2.2.2.2.1 v hvL
      refine ⟨e0, ?_, hinc⟩
      dsimp only [mkMidP1]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ he0))
    · simp only [shiftV, Finset.mem_image] at hvR
      rcases hvR with ⟨v0, hv0, rfl⟩
      obtain ⟨e0, he0, hinc⟩ := hpR.2.2.2.2.2.2.1 v0 hv0
      refine ⟨(e0.1 + t, e0.2 + t), ?_, ?_⟩
      · dsimp only [mkMidP1]
        have hm : (e0.1 + t, e0.2 + t) ∈ shiftD t pR.1 := Finset.mem_image.mpr ⟨e0, he0, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · rcases hinc with h1 | h2
        · left; omega
        · right; omega
    · exact ⟨(0, t), Finset.mem_insert_self _ _, Or.inr hv_eq.symm⟩
  · simp only [true_iff]
    exact ⟨(0, t), Finset.mem_insert_self _ _, rfl⟩
  · rw [hcardD, hcardV]; cases etL <;> cases dropt <;>
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hd ⊢ <;> omega
  · rw [hcardV]; omega

lemma mkMidP1_rec {L t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ L - 2)
    {a b etL dropt : Bool} {dL dR : ℤ} {cL cR : ℕ}
    {pL pR : Finset (ℕ × ℕ) × Finset ℕ}
    (hpL : pL ∈ indepPolySum t a dropt dL cL) (hpR : pR ∈ indepPolySum (L - t) dropt b dR cR) :
    let q := mkMidP1 L t etL dropt (pL, pR)
    (0, t) ∈ q.1 ∧ (∀ e ∈ q.1, e.1 = 0 → e.2 ≤ t) ∧
    ((t, L) ∈ q.1 ↔ etL = true) ∧ (t ∈ q.2 ↔ dropt = true) ∧
    q.1.filter (fun e => e.2 ≤ t ∧ e ≠ (0, t)) = pL.1 ∧
    q.1.filter (fun e => t ≤ e.1 ∧ e ≠ (t, L)) = shiftD t pR.1 ∧
    q.2.filter (· < t) = pL.2 ∧
    q.2.filter (t < ·) = shiftV t pR.2 := by
  obtain ⟨_, hpL, _, _⟩ := mem_indepPolySum.mp hpL
  obtain ⟨_, hpR, _, _⟩ := mem_indepPolySum.mp hpR
  dsimp only
  have hnot_tL_L : (t, L) ∉ pL.1 := fun hm => by have := (hpL.1 _ hm).2.1; omega
  have hnot_tL_R : (t, L) ∉ shiftD t pR.1 := notMem_shiftD_pair (by omega) hpR
  have hnot_0t_L : (0, t) ∉ pL.1 := fun hm => (hpL.1 _ hm).2.2 ⟨rfl, rfl⟩
  have hnot_t_L : t ∉ pL.2 := fun hm => by have := (hpL.2.2.1 t hm).2; omega
  have hnot_t_R : t ∉ shiftV t pR.2 := notMem_shiftV_left (t := t) hpR
  have hmemD : ∀ e ∈ (mkMidP1 L t etL dropt (pL, pR)).1,
      e = (0, t) ∨ e ∈ pL.1 ∨ e ∈ shiftD t pR.1 ∨ (etL = true ∧ e = (t, L)) := by
    intro e he; dsimp only [mkMidP1] at he
    cases etL
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_insert,
        Finset.mem_union] at he
      rcases he with rfl | hL | hR
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hL)
      · exact Or.inr (Or.inr (Or.inl hR))
    · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at he
      rcases he with rfl | (hL | hR) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hL)
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hmemV : ∀ v ∈ (mkMidP1 L t etL dropt (pL, pR)).2,
      v ∈ pL.2 ∨ v ∈ shiftV t pR.2 ∨ (dropt = true ∧ v = t) := by
    intro v hv; dsimp only [mkMidP1] at hv
    cases dropt
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_union] at hv
      rcases hv with hL | hR
      · exact Or.inl hL
      · exact Or.inr (Or.inl hR)
    · simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hv
      rcases hv with (hL | hR) | rfl
      · exact Or.inl hL
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he he1
    rcases hmemD e he with rfl | heL | heR | ⟨_, rfl⟩
    · omega
    · exact (hpL.1 e heL).2.1
    · simp only [shiftD, Finset.mem_image] at heR; rcases heR with ⟨e0, _, rfl⟩; omega
    · omega
  · dsimp only [mkMidP1]
    cases etL <;> simp [hnot_tL_L, hnot_tL_R, show (t : ℕ) ≠ 0 by omega]
  · dsimp only [mkMidP1]
    cases dropt <;> simp [hnot_t_L, hnot_t_R]
  · ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hle, hne⟩
      rcases hmemD e he with rfl | heL | heR | ⟨_, rfl⟩
      · exact absurd rfl hne
      · exact heL
      · simp only [shiftD, Finset.mem_image] at heR
        rcases heR with ⟨e0, he0, rfl⟩; have ⟨h1, _, _⟩ := hpR.1 e0 he0; omega
      · omega
    · intro heL
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ heL)),
        (hpL.1 e heL).2.1, fun h => hnot_0t_L (h ▸ heL)⟩
  · ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hge, hne⟩
      rcases hmemD e he with rfl | heL | heR | ⟨_, rfl⟩
      · omega
      · have ⟨h1, h2, _⟩ := hpL.1 e heL; omega
      · exact heR
      · exact absurd rfl hne
    · intro heR
      simp only [shiftD, Finset.mem_image] at heR
      rcases heR with ⟨e0, he0, rfl⟩
      have hm : (e0.1 + t, e0.2 + t) ∈ shiftD t pR.1 := Finset.mem_image.mpr ⟨e0, he0, rfl⟩
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hm)),
        by omega, fun h => hnot_tL_R (h ▸ hm)⟩
  · ext v; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, hlt⟩
      rcases hmemV v hv with hvL | hvR | ⟨_, rfl⟩
      · exact hvL
      · simp only [shiftV, Finset.mem_image] at hvR
        rcases hvR with ⟨v0, hv0, rfl⟩; omega
      · omega
    · intro hvL
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hvL), (hpL.2.2.1 v hvL).2⟩
  · ext v; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, hgt⟩
      rcases hmemV v hv with hvL | hvR | ⟨_, rfl⟩
      · have ⟨_, h2⟩ := hpL.2.2.1 v hvL; omega
      · exact hvR
      · omega
    · intro hvR
      simp only [shiftV, Finset.mem_image] at hvR
      rcases hvR with ⟨v0, hv0, rfl⟩
      have hm : v0 + t ∈ shiftV t pR.2 := Finset.mem_image.mpr ⟨v0, hv0, rfl⟩
      have ⟨h1, _⟩ := hpR.2.2.1 v0 hv0
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hm), by omega⟩

open Classical in
lemma indepPolySet_P1_step {L : ℕ} (hL : 3 ≤ L) (a b : Bool) (delta : ℤ) (c : ℕ)
    (Rd : Finset ℤ) :
    (indepPolySum (L - 1) a false (delta - 1) c).card +
    (if b = false ∧ 1 ≤ c then (indepPolySum (L - 1) a true delta (c - 1)).card else 0) +
    ∑ t ∈ Finset.Icc 2 (L - 2),
      ∑ dL ∈ Rd, ∑ cL ∈ Finset.range (c + 1),
        ((if 1 ≤ c ∧ cL ≤ c - 1 then
            (indepPolySum t a true dL cL).card *
              (indepPolySum (L - t) true b (delta - dL) (c - 1 - cL)).card
          else 0) +
         (indepPolySum t a false dL cL).card *
           (indepPolySum (L - t) false b (delta - dL - 1) (c - cL)).card +
         (if 1 ≤ c ∧ cL ≤ c - 1 then
            (indepPolySum t a true dL cL).card *
              (indepPolySum (L - t) true b (delta - dL - 1) (c - 1 - cL)).card
          else 0) +
         (indepPolySum t a false dL cL).card *
           (indepPolySum (L - t) false b (delta - dL - 2) (c - cL)).card) ≤
    (indepPolySet L a b true delta c).card := by
  let End0 := (indepPolySum (L - 1) a false (delta - 1) c).image (mkEndP1 L false)
  let End1 := if b = false ∧ 1 ≤ c then
      (indepPolySum (L - 1) a true delta (c - 1)).image (mkEndP1 L true) else ∅
  let I := ((Finset.Icc 2 (L - 2) ×ˢ (Finset.univ : Finset Bool)) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ (Rd ×ˢ Finset.range (c + 1))))
  let MidF : (ℕ × Bool) × (Bool × ℤ × ℕ) → Finset (Finset (ℕ × ℕ) × Finset ℕ) := fun idx =>
    let t := idx.1.1; let etL := idx.1.2; let dropt := idx.2.1
    let dL := idx.2.2.1; let cL := idx.2.2.2
    let dR : ℤ := delta - dL - 1 - (if etL then 1 else 0) + (if dropt then 1 else 0)
    if dropt = true then
      if 1 ≤ c ∧ cL ≤ c - 1 then
        (indepPolySum t a true dL cL ×ˢ indepPolySum (L - t) true b dR (c - 1 - cL)).image
          (mkMidP1 L t etL true)
      else ∅
    else
      (indepPolySum t a false dL cL ×ˢ indepPolySum (L - t) false b dR (c - cL)).image
        (mkMidP1 L t etL false)
  have hEnd0_sub : End0 ⊆ indepPolySet L a b true delta c := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact mkEndP1_mem hL (by simp) (by simp) (by simp) hp
  have hEnd1_sub : End1 ⊆ indepPolySet L a b true delta c := by
    intro q hq; dsimp only [End1] at hq; split_ifs at hq with hcond
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact mkEndP1_mem hL (fun _ => ⟨hcond.1, rfl⟩) (by simp) (by simp; omega) hp
    · simp at hq
  have hMid_sub : ∀ idx ∈ I, MidF idx ⊆ indepPolySet L a b true delta c := by
    intro ⟨⟨t, etL⟩, ⟨dropt, dL, cL⟩⟩ hidx q hq
    simp only [I, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, Finset.mem_range,
      true_and, and_true] at hidx
    rcases hidx with ⟨⟨ht1, ht2⟩, _, hcL⟩
    dsimp only [MidF] at hq
    cases dropt
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product] at hq
      rcases hq with ⟨⟨pL, pR⟩, ⟨hpL, hpR⟩, rfl⟩
      exact mkMidP1_mem ht1 ht2 (by cases etL <;> simp <;> omega) (by simp; omega) hpL hpR
    · simp only [↓reduceIte] at hq
      by_cases hcond : 1 ≤ c ∧ cL ≤ c - 1
      · rw [if_pos hcond] at hq
        simp only [Finset.mem_image, Finset.mem_product] at hq
        rcases hq with ⟨⟨pL, pR⟩, ⟨hpL, hpR⟩, rfl⟩
        exact mkMidP1_mem ht1 ht2 (by cases etL <;> simp <;> omega) (by simp; omega) hpL hpR
      · rw [if_neg hcond] at hq; exact absurd hq (Finset.notMem_empty _)
  have hMid_disj : (I : Set _).PairwiseDisjoint MidF := by
    intro ⟨⟨t1, etL1⟩, ⟨dr1, dL1, cL1⟩⟩ h1 ⟨⟨t2, etL2⟩, ⟨dr2, dL2, cL2⟩⟩ h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      Finset.mem_range, true_and, and_true] at h1 h2
    have get1 : ∃ pL1 pR1, pL1 ∈ indepPolySum t1 a dr1 dL1 cL1 ∧
        pR1 ∈ indepPolySum (L - t1) dr1 b (delta - dL1 - 1 - (if etL1 then 1 else 0) + (if dr1 then 1 else 0))
          (if dr1 then c - 1 - cL1 else c - cL1) ∧
        mkMidP1 L t1 etL1 dr1 (pL1, pR1) = q := by
      dsimp only [MidF] at hq1; cases dr1
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product] at hq1
        rcases hq1 with ⟨⟨pL1, pR1⟩, ⟨hpL1, hpR1⟩, rfl⟩
        exact ⟨pL1, pR1, hpL1, by simpa using hpR1, rfl⟩
      · simp only [↓reduceIte] at hq1
        by_cases hc1 : 1 ≤ c ∧ cL1 ≤ c - 1
        · rw [if_pos hc1] at hq1
          simp only [Finset.mem_image, Finset.mem_product] at hq1
          rcases hq1 with ⟨⟨pL1, pR1⟩, ⟨hpL1, hpR1⟩, rfl⟩
          exact ⟨pL1, pR1, hpL1, by simpa using hpR1, rfl⟩
        · rw [if_neg hc1] at hq1; exact absurd hq1 (Finset.notMem_empty _)
    have get2 : ∃ pL2 pR2, pL2 ∈ indepPolySum t2 a dr2 dL2 cL2 ∧
        pR2 ∈ indepPolySum (L - t2) dr2 b (delta - dL2 - 1 - (if etL2 then 1 else 0) + (if dr2 then 1 else 0))
          (if dr2 then c - 1 - cL2 else c - cL2) ∧
        mkMidP1 L t2 etL2 dr2 (pL2, pR2) = q := by
      dsimp only [MidF] at hq2; cases dr2
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product] at hq2
        rcases hq2 with ⟨⟨pL2, pR2⟩, ⟨hpL2, hpR2⟩, rfl⟩
        exact ⟨pL2, pR2, hpL2, by simpa using hpR2, rfl⟩
      · simp only [↓reduceIte] at hq2
        by_cases hc2 : 1 ≤ c ∧ cL2 ≤ c - 1
        · rw [if_pos hc2] at hq2
          simp only [Finset.mem_image, Finset.mem_product] at hq2
          rcases hq2 with ⟨⟨pL2, pR2⟩, ⟨hpL2, hpR2⟩, rfl⟩
          exact ⟨pL2, pR2, hpL2, by simpa using hpR2, rfl⟩
        · rw [if_neg hc2] at hq2; exact absurd hq2 (Finset.notMem_empty _)
    obtain ⟨pL1, pR1, hpL1, hpR1, rfl⟩ := get1
    obtain ⟨pL2, pR2, hpL2, hpR2, heq⟩ := get2
    have r1 := mkMidP1_rec h1.1.1 h1.1.2 (etL := etL1) hpL1 hpR1
    have r2 := mkMidP1_rec h2.1.1 h2.1.2 (etL := etL2) hpL2 hpR2
    rw [heq] at r2
    have ht_eq : t1 = t2 := le_antisymm (r2.2.1 (0, t1) r1.1 rfl) (r1.2.1 (0, t2) r2.1 rfl)
    subst ht_eq
    have het_eq : etL1 = etL2 := by
      have := r1.2.2.1.symm.trans r2.2.2.1; cases etL1 <;> cases etL2 <;> simp_all
    have hdr_eq : dr1 = dr2 := by
      have := r1.2.2.2.1.symm.trans r2.2.2.2.1; cases dr1 <;> cases dr2 <;> simp_all
    have hpL_D : pL1.1 = pL2.1 := r1.2.2.2.2.1.symm.trans r2.2.2.2.2.1
    have hpL_V : pL1.2 = pL2.2 := r1.2.2.2.2.2.2.1.symm.trans r2.2.2.2.2.2.2.1
    have hdL_eq : dL1 = dL2 := by
      have h1d := (mem_indepPolySum.mp hpL1).choose_spec.2.1
      have h2d := (mem_indepPolySum.mp hpL2).choose_spec.2.1
      rw [hpL_D, hpL_V] at h1d; exact h1d.symm.trans h2d
    have hcL_eq : cL1 = cL2 := by
      have h1c := (mem_indepPolySum.mp hpL1).choose_spec.2.2
      have h2c := (mem_indepPolySum.mp hpL2).choose_spec.2.2
      rw [hpL_V] at h1c; exact h1c.symm.trans h2c
    exact hne (by subst het_eq hdr_eq hdL_eq hcL_eq; rfl)
  have hEnd01_disj : Disjoint End0 End1 := by
    rw [Finset.disjoint_left]
    intro q h0 h1
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp h0
    dsimp only [End1] at h1; split_ifs at h1 with hc
    · obtain ⟨p1, hp1, heq⟩ := Finset.mem_image.mp h1
      have hnot0 : L - 1 ∉ p0.2 := fun hm => by
        have := (mem_indepPolySum.mp hp0).choose_spec.1.2.2.1 _ hm; omega
      have hmem1 : L - 1 ∈ (mkEndP1 L true p1).2 := Finset.mem_insert_self _ _
      rw [heq] at hmem1; exact hnot0 hmem1
    · simp at h1
  have hEnd_Mid_disj : Disjoint (End0 ∪ End1) (I.biUnion MidF) := by
    rw [Finset.disjoint_left]
    intro q hE hM
    have h0L : (0, L - 1) ∈ q.1 := by
      rcases Finset.mem_union.mp hE with h0 | h1
      · obtain ⟨p0, _, rfl⟩ := Finset.mem_image.mp h0; exact Finset.mem_insert_self _ _
      · dsimp only [End1] at h1; split_ifs at h1 with hc
        · obtain ⟨p1, _, rfl⟩ := Finset.mem_image.mp h1; exact Finset.mem_insert_self _ _
        · simp at h1
    obtain ⟨⟨⟨t, etL⟩, ⟨dr, dL, cL⟩⟩, hidx, hq⟩ := Finset.mem_biUnion.mp hM
    simp only [I, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, Finset.mem_range,
      true_and, and_true] at hidx
    dsimp only [MidF] at hq
    have hle : L - 1 ≤ t := by
      cases dr
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product] at hq
        rcases hq with ⟨⟨pL, pR⟩, ⟨hpL, hpR⟩, rfl⟩
        exact (mkMidP1_rec hidx.1.1 hidx.1.2 (etL := etL) hpL hpR).2.1 (0, L - 1) h0L rfl
      · simp only [↓reduceIte] at hq
        by_cases hc : 1 ≤ c ∧ cL ≤ c - 1
        · rw [if_pos hc] at hq
          simp only [Finset.mem_image, Finset.mem_product] at hq
          rcases hq with ⟨⟨pL, pR⟩, ⟨hpL, hpR⟩, rfl⟩
          exact (mkMidP1_rec hidx.1.1 hidx.1.2 (etL := etL) hpL hpR).2.1 (0, L - 1) h0L rfl
        · rw [if_neg hc] at hq; exact absurd hq (Finset.notMem_empty _)
    omega
  have hEnd_card : ∀ (dropt b' : Bool) (d' : ℤ) (c' : ℕ),
      ((indepPolySum (L - 1) a b' d' c').image (mkEndP1 L dropt)).card =
      (indepPolySum (L - 1) a b' d' c').card := by
    intro dropt b' d' c'
    refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
    have hp' := (mem_indepPolySum.mp hp).choose_spec.1
    have hq' := (mem_indepPolySum.mp hq).choose_spec.1
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp only [mkEndP1] at h1 h2
    have hnotDp : (0, L - 1) ∉ p.1 := fun hm => (hp'.1 _ hm).2.2 ⟨rfl, rfl⟩
    have hnotDq : (0, L - 1) ∉ q.1 := fun hm => (hq'.1 _ hm).2.2 ⟨rfl, rfl⟩
    have hD : p.1 = q.1 := by
      have := congrArg (fun s : Finset (ℕ × ℕ) => s.erase (0, L - 1)) h1
      simpa [Finset.erase_insert hnotDp, Finset.erase_insert hnotDq] using this
    have hV : p.2 = q.2 := by
      cases dropt
      · simpa using h2
      · have hnotVp : L - 1 ∉ p.2 := fun hm => by have := (hp'.2.2.1 _ hm).2; omega
        have hnotVq : L - 1 ∉ q.2 := fun hm => by have := (hq'.2.2.1 _ hm).2; omega
        have := congrArg (fun s : Finset ℕ => s.erase (L - 1)) h2
        simpa [Finset.erase_insert hnotVp, Finset.erase_insert hnotVq] using this
    exact Prod.ext hD hV
  have hMid_card : ∀ (t : ℕ), 2 ≤ t → t ≤ L - 2 →
      ∀ (etL dropt : Bool) (dL dR : ℤ) (cL cR : ℕ),
      ((indepPolySum t a dropt dL cL ×ˢ indepPolySum (L - t) dropt b dR cR).image
        (mkMidP1 L t etL dropt)).card =
      (indepPolySum t a dropt dL cL).card * (indepPolySum (L - t) dropt b dR cR).card := by
    intro t ht1 ht2 etL dropt dL dR cL cR
    rw [← Finset.card_product]
    refine Finset.card_image_of_injOn fun pq1 h1 pq2 h2 heq => ?_
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have r1 := mkMidP1_rec ht1 ht2 (etL := etL) h1.1 h1.2
    have r2 := mkMidP1_rec ht1 ht2 (etL := etL) h2.1 h2.2
    rw [heq] at r1
    have hL1 : pq1.1.1 = pq2.1.1 := r1.2.2.2.2.1.symm.trans r2.2.2.2.2.1
    have hR1 : pq1.2.1 = pq2.2.1 := shiftD_injective t (r1.2.2.2.2.2.1.symm.trans r2.2.2.2.2.2.1)
    have hL2 : pq1.1.2 = pq2.1.2 := r1.2.2.2.2.2.2.1.symm.trans r2.2.2.2.2.2.2.1
    have hR2 : pq1.2.2 = pq2.2.2 := shiftV_injective t (r1.2.2.2.2.2.2.2.symm.trans r2.2.2.2.2.2.2.2)
    exact Prod.ext (Prod.ext hL1 hL2) (Prod.ext hR1 hR2)
  have htot : (End0 ∪ End1 ∪ I.biUnion MidF).card ≤ (indepPolySet L a b true delta c).card := by
    refine Finset.card_le_card (Finset.union_subset (Finset.union_subset hEnd0_sub hEnd1_sub)
      (Finset.biUnion_subset.mpr hMid_sub))
  rw [Finset.card_union_of_disjoint hEnd_Mid_disj, Finset.card_union_of_disjoint hEnd01_disj,
      Finset.card_biUnion hMid_disj] at htot
  have hE0 : End0.card = (indepPolySum (L - 1) a false (delta - 1) c).card := hEnd_card ..
  have hE1 : End1.card = if b = false ∧ 1 ≤ c then
      (indepPolySum (L - 1) a true delta (c - 1)).card else 0 := by
    dsimp only [End1]; split_ifs <;> simp [hEnd_card]
  have hMid_sum : ∑ idx ∈ I, (MidF idx).card =
      ∑ t ∈ Finset.Icc 2 (L - 2), ∑ dL ∈ Rd, ∑ cL ∈ Finset.range (c + 1),
        ((if 1 ≤ c ∧ cL ≤ c - 1 then
            (indepPolySum t a true dL cL).card *
              (indepPolySum (L - t) true b (delta - dL) (c - 1 - cL)).card
          else 0) +
         (indepPolySum t a false dL cL).card *
           (indepPolySum (L - t) false b (delta - dL - 1) (c - cL)).card +
         (if 1 ≤ c ∧ cL ≤ c - 1 then
            (indepPolySum t a true dL cL).card *
              (indepPolySum (L - t) true b (delta - dL - 1) (c - 1 - cL)).card
          else 0) +
         (indepPolySum t a false dL cL).card *
           (indepPolySum (L - t) false b (delta - dL - 2) (c - cL)).card) := by
    simp only [I, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun dL _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun cL _ => ?_
    dsimp only [MidF]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, add_zero]
    rw [hMid_card t ht.1 ht.2 false false, hMid_card t ht.1 ht.2 true false]
    have h1 : (if 1 ≤ c ∧ cL ≤ c - 1 then
        (indepPolySum t a true dL cL ×ˢ
          indepPolySum (L - t) true b (delta - dL - 1 + 1) (c - 1 - cL)).image
          (mkMidP1 L t false true) else ∅).card =
        if 1 ≤ c ∧ cL ≤ c - 1 then
          (indepPolySum t a true dL cL).card *
            (indepPolySum (L - t) true b (delta - dL) (c - 1 - cL)).card else 0 := by
      split_ifs <;> simp [hMid_card t ht.1 ht.2, show delta - dL - 1 + 1 = delta - dL by omega]
    have h2 : (if 1 ≤ c ∧ cL ≤ c - 1 then
        (indepPolySum t a true dL cL ×ˢ
          indepPolySum (L - t) true b (delta - dL - 1 - 1 + 1) (c - 1 - cL)).image
          (mkMidP1 L t true true) else ∅).card =
        if 1 ≤ c ∧ cL ≤ c - 1 then
          (indepPolySum t a true dL cL).card *
            (indepPolySum (L - t) true b (delta - dL - 1) (c - 1 - cL)).card else 0 := by
      split_ifs <;> simp [hMid_card t ht.1 ht.2, show delta - dL - 1 - 1 + 1 = delta - dL - 1 by omega]
    have h3 : delta - dL - 1 - 1 = delta - dL - 2 := by omega
    rw [h1, h2, h3]; ring
  rw [hE0, hE1, hMid_sum] at htot
  exact htot

/-! ### Part 3B: Summing over c, Computable DP, Bridges to IsIndepDrop, and Product Split -/

noncomputable def indepPolyAll (L : ℕ) (a b has0 : Bool) (delta : ℤ) :
    Finset (Finset (ℕ × ℕ) × Finset ℕ) := by
  classical
  exact (Finset.range (L + 1)).biUnion fun c => indepPolySet L a b has0 delta c

lemma indepPolyAll_card (L : ℕ) (a b has0 : Bool) (delta : ℤ) :
    (indepPolyAll L a b has0 delta).card =
      ∑ c ∈ Finset.range (L + 1), (indepPolySet L a b has0 delta c).card := by
  classical
  refine Finset.card_biUnion ?_
  intro c1 _ c2 _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p h1 h2
  have hc1 := (mem_indepPolySet.mp h1).2.2
  have hc2 := (mem_indepPolySet.mp h2).2.2
  exact hne (hc1.symm.trans hc2)

lemma indepPolySet_eq_empty_of_gt {L : ℕ} {a b has0 : Bool} {delta : ℤ} {c : ℕ}
    (hc : L / 2 < c) : indepPolySet L a b has0 delta c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have ⟨h1, _, h3⟩ := mem_indepPolySet.mp hp
  have := polyIndep_dropped_card_le h1
  omega

lemma indepPolyAll_eq_sum_ge {L N : ℕ} (hN : L / 2 ≤ N) (a b has0 : Bool) (delta : ℤ) :
    (indepPolyAll L a b has0 delta).card =
      ∑ c ∈ Finset.range (N + 1), (indepPolySet L a b has0 delta c).card := by
  rw [indepPolyAll_card]
  have h1 : ∀ M, L / 2 ≤ M →
      ∑ c ∈ Finset.range (M + 1), (indepPolySet L a b has0 delta c).card =
      ∑ c ∈ Finset.range (L / 2 + 1), (indepPolySet L a b has0 delta c).card := by
    intro M hM
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro c _ hnot
    rw [Finset.mem_range] at hnot
    rw [indepPolySet_eq_empty_of_gt (by omega), Finset.card_empty]
  rw [h1 L (Nat.div_le_self L 2), h1 N hN]

noncomputable def indepPolyAllSum (L : ℕ) (a b : Bool) (delta : ℤ) :
    Finset (Finset (ℕ × ℕ) × Finset ℕ) := by
  classical
  exact indepPolyAll L a b false delta ∪ indepPolyAll L a b true delta

lemma indepPolyAllSum_card (L : ℕ) (a b : Bool) (delta : ℤ) :
    (indepPolyAllSum L a b delta).card =
      (indepPolyAll L a b false delta).card + (indepPolyAll L a b true delta).card := by
  classical
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro p h0 h1
  obtain ⟨c0, _, hc0⟩ := Finset.mem_biUnion.mp h0
  obtain ⟨c1, _, hc1⟩ := Finset.mem_biUnion.mp h1
  have hp0 := (mem_indepPolySet.mp hc0).1.2.2.2.2.2.2.2
  have hp1 := (mem_indepPolySet.mp hc1).1.2.2.2.2.2.2.2
  exact Bool.noConfusion (hp0.mpr (hp1.mp rfl))

lemma indepPolyAllSum_card_eq_sum (L : ℕ) (a b : Bool) (delta : ℤ) :
    (indepPolyAllSum L a b delta).card =
      ∑ c ∈ Finset.range (L + 1), (indepPolySum L a b delta c).card := by
  rw [indepPolyAllSum_card, indepPolyAll_card, indepPolyAll_card, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => (indepPolySum_card L a b delta c).symm

lemma indepPolyAll_base (a b : Bool) : 1 ≤ (indepPolyAll 2 a b false 0).card := by
  rw [indepPolyAll_card, Finset.sum_range_succ']
  have := indepPolySet_base 2 a b; omega

lemma indepPolyAll_P0_step {L : ℕ} (hL : 3 ≤ L) (a b : Bool) (delta : ℤ) :
    (indepPolyAllSum (L - 1) false b delta).card +
    (if a = false then (indepPolyAll (L - 1) true b true (delta + 1)).card else 0) +
    (indepPolyAllSum (L - 1) false b (delta - 1)).card +
    (if a = false then (indepPolyAllSum (L - 1) true b delta).card else 0) ≤
    (indepPolyAll L a b false delta).card := by
  rw [indepPolyAll_card L]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.range (L + 1)) =>
    indepPolySet_P0_step hL a b delta c
  have hsum_shift : ∀ (a' h0' : Bool) (d' : ℤ),
      ∑ c ∈ Finset.range (L + 1),
        (if a = false ∧ 1 ≤ c then (indepPolySet (L - 1) a' b h0' d' (c - 1)).card else 0) =
      if a = false then (indepPolyAll (L - 1) a' b h0' d').card else 0 := by
    intro a' h0' d'
    cases a
    · simp only [↓reduceIte, true_and]
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero, Nat.succ_le_succ_iff,
        Nat.zero_le, Nat.add_sub_cancel]
      rw [show L = L - 1 + 1 by omega]
      exact (indepPolyAll_card (L - 1) a' b h0' d').symm
    · simp
  have hsum_c : ∀ (a' h0' : Bool) (d' : ℤ),
      ∑ c ∈ Finset.range (L + 1), (indepPolySet (L - 1) a' b h0' d' c).card =
      (indepPolyAll (L - 1) a' b h0' d').card := by
    intro a' h0' d'
    exact (indepPolyAll_eq_sum_ge (L := L - 1) (N := L) (by omega) a' b h0' d').symm
  simp only [Finset.sum_add_distrib] at hsum
  have hlast : ∑ c ∈ Finset.range (L + 1),
      (if a = false ∧ 1 ≤ c then
        (indepPolySet (L - 1) true b false delta (c - 1)).card +
        (indepPolySet (L - 1) true b true delta (c - 1)).card else 0) =
      if a = false then (indepPolyAllSum (L - 1) true b delta).card else 0 := by
    have hsplit : ∀ c, (if a = false ∧ 1 ≤ c then
        (indepPolySet (L - 1) true b false delta (c - 1)).card +
        (indepPolySet (L - 1) true b true delta (c - 1)).card else 0) =
        (if a = false ∧ 1 ≤ c then (indepPolySet (L - 1) true b false delta (c - 1)).card else 0) +
        (if a = false ∧ 1 ≤ c then (indepPolySet (L - 1) true b true delta (c - 1)).card else 0) := by
      intro c; split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib, hsum_shift]
    cases a <;> simp [indepPolyAllSum_card]
  rw [hsum_c, hsum_c, hsum_shift, hsum_c, hsum_c, hlast] at hsum
  simp only [indepPolyAllSum_card] at hsum ⊢
  omega

-- Helper: sum_{c=0}^L sum_{cL=0}^c f(cL) * g(c - cL) = (sum f) * (sum g) when f vanishes above t/2 and g above (L-t)/2
lemma sum_conv_c_eq {L t : ℕ} (ht : t ≤ L) (f g : ℕ → ℕ)
    (hf : ∀ c, t / 2 < c → f c = 0) (hg : ∀ c, (L - t) / 2 < c → g c = 0) :
    ∑ c ∈ Finset.range (L + 1), ∑ cL ∈ Finset.range (c + 1), f cL * g (c - cL) =
      (∑ cL ∈ Finset.range (t + 1), f cL) * (∑ cR ∈ Finset.range (L - t + 1), g cR) := by
  rw [Finset.sum_mul_sum, Finset.sum_sigma', Finset.sum_sigma']
  refine (Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_).symm.symm
  · intro x hx hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    have h1 : x.2 ≤ t / 2 := by
      by_contra hgt; push Not at hgt; rw [hf _ hgt, zero_mul] at hne; exact hne rfl
    have h2 : x.1 - x.2 ≤ (L - t) / 2 := by
      by_contra hgt; push Not at hgt; rw [hg _ hgt, mul_zero] at hne; exact hne rfl
    omega
  · intro x1 hx1 _ x2 hx2 _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx1 hx2
    have h1 : x1.2 = x2.2 := congrArg Sigma.fst heq
    have h2 : x1.1 - x1.2 = x2.1 - x2.2 := by simpa using congrArg Sigma.snd heq
    exact Sigma.ext (by omega) (by simp [h1])
  · intro y hy hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    have h1 : y.1 ≤ t / 2 := by
      by_contra hgt; push Not at hgt; rw [hf _ hgt, zero_mul] at hne; exact hne rfl
    have h2 : y.2 ≤ (L - t) / 2 := by
      by_contra hgt; push Not at hgt; rw [hg _ hgt, mul_zero] at hne; exact hne rfl
    refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simpa using hne
    · exact Sigma.ext rfl (by simp)
  · intro x _ _; rfl

lemma sum_conv_c_shift_eq {L t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ L - 2) (f g : ℕ → ℕ)
    (hf : ∀ c, t / 2 < c → f c = 0) (hg : ∀ c, (L - t) / 2 < c → g c = 0) :
    ∑ c ∈ Finset.range (L + 1), ∑ cL ∈ Finset.range (c + 1),
      (if 1 ≤ c ∧ cL ≤ c - 1 then f cL * g (c - 1 - cL) else 0) =
      (∑ cL ∈ Finset.range (t + 1), f cL) * (∑ cR ∈ Finset.range (L - t + 1), g cR) := by
  rw [Finset.sum_range_succ']
  have h0 : ∑ cL ∈ Finset.range 1, (if 1 ≤ 0 ∧ cL ≤ 0 - 1 then f cL * g (0 - 1 - cL) else 0) = 0 := by
    simp
  rw [h0, add_zero]
  have hinner : ∀ c ∈ Finset.range L,
      ∑ cL ∈ Finset.range (c + 1 + 1),
        (if 1 ≤ c + 1 ∧ cL ≤ c + 1 - 1 then f cL * g (c + 1 - 1 - cL) else 0) =
      ∑ cL ∈ Finset.range (c + 1), f cL * g (c - cL) := by
    intro c _
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, show ¬(1 ≤ c + 1 ∧ c + 1 ≤ c) by omega, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun cL hcL => ?_
    rw [Finset.mem_range] at hcL
    rw [if_pos (by omega)]
  rw [Finset.sum_congr rfl hinner]
  have hzeroL : ∑ cL ∈ Finset.range (L + 1), f cL * g (L - cL) = 0 := by
    refine Finset.sum_eq_zero fun cL _ => ?_
    by_cases h1 : t / 2 < cL
    · rw [hf _ h1, zero_mul]
    · rw [hg _ (by omega), mul_zero]
  have hadd := sum_conv_c_eq (L := L) (t := t) (by omega) f g hf hg
  rw [Finset.sum_range_succ, hzeroL, add_zero] at hadd
  exact hadd

lemma indepPolyAll_P1_step {L : ℕ} (hL : 3 ≤ L) (a b : Bool) (delta : ℤ) (Rd : Finset ℤ) :
    (indepPolyAllSum (L - 1) a false (delta - 1)).card +
    (if b = false then (indepPolyAllSum (L - 1) a true delta).card else 0) +
    ∑ t ∈ Finset.Icc 2 (L - 2), ∑ dL ∈ Rd,
      ((indepPolyAllSum t a true dL).card * (indepPolyAllSum (L - t) true b (delta - dL)).card +
       (indepPolyAllSum t a false dL).card * (indepPolyAllSum (L - t) false b (delta - dL - 1)).card +
       (indepPolyAllSum t a true dL).card * (indepPolyAllSum (L - t) true b (delta - dL - 1)).card +
       (indepPolyAllSum t a false dL).card * (indepPolyAllSum (L - t) false b (delta - dL - 2)).card) ≤
    (indepPolyAll L a b true delta).card := by
  rw [indepPolyAll_card]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.range (L + 1)) =>
    indepPolySet_P1_step hL a b delta c Rd
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hE0 : ∑ c ∈ Finset.range (L + 1), (indepPolySum (L - 1) a false (delta - 1) c).card =
      (indepPolyAllSum (L - 1) a false (delta - 1)).card := by
    simp_rw [indepPolySum_card, Finset.sum_add_distrib]
    rw [← indepPolyAll_eq_sum_ge (L := L - 1) (N := L) (by omega),
        ← indepPolyAll_eq_sum_ge (L := L - 1) (N := L) (by omega), indepPolyAllSum_card]
  have hE1 : ∑ c ∈ Finset.range (L + 1),
      (if b = false ∧ 1 ≤ c then (indepPolySum (L - 1) a true delta (c - 1)).card else 0) =
      if b = false then (indepPolyAllSum (L - 1) a true delta).card else 0 := by
    cases b
    · simp only [↓reduceIte, true_and]
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero, Nat.succ_le_succ_iff,
        Nat.zero_le, Nat.add_sub_cancel]
      rw [show L = L - 1 + 1 by omega]
      exact (indepPolyAllSum_card_eq_sum (L - 1) a true delta).symm
    · simp
  have hMid : ∑ c ∈ Finset.range (L + 1), ∑ t ∈ Finset.Icc 2 (L - 2), ∑ dL ∈ Rd,
      ∑ cL ∈ Finset.range (c + 1),
        ((if 1 ≤ c ∧ cL ≤ c - 1 then
            (indepPolySum t a true dL cL).card *
              (indepPolySum (L - t) true b (delta - dL) (c - 1 - cL)).card
          else 0) +
         (indepPolySum t a false dL cL).card *
           (indepPolySum (L - t) false b (delta - dL - 1) (c - cL)).card +
         (if 1 ≤ c ∧ cL ≤ c - 1 then
            (indepPolySum t a true dL cL).card *
              (indepPolySum (L - t) true b (delta - dL - 1) (c - 1 - cL)).card
          else 0) +
         (indepPolySum t a false dL cL).card *
           (indepPolySum (L - t) false b (delta - dL - 2) (c - cL)).card) =
      ∑ t ∈ Finset.Icc 2 (L - 2), ∑ dL ∈ Rd,
        ((indepPolyAllSum t a true dL).card * (indepPolyAllSum (L - t) true b (delta - dL)).card +
         (indepPolyAllSum t a false dL).card * (indepPolyAllSum (L - t) false b (delta - dL - 1)).card +
         (indepPolyAllSum t a true dL).card * (indepPolyAllSum (L - t) true b (delta - dL - 1)).card +
         (indepPolyAllSum t a false dL).card * (indepPolyAllSum (L - t) false b (delta - dL - 2)).card) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dL _ => ?_
    simp only [Finset.sum_add_distrib]
    have hvan : ∀ (L' : ℕ) (a' b' : Bool) (d' : ℤ) (c' : ℕ), L' / 2 < c' →
        (indepPolySum L' a' b' d' c').card = 0 := by
      intro L' a' b' d' c' hc'
      rw [indepPolySum_card, indepPolySet_eq_empty_of_gt hc', indepPolySet_eq_empty_of_gt hc']
      simp
    rw [sum_conv_c_shift_eq ht.1 ht.2 _ _ (hvan t a true dL) (hvan (L - t) true b (delta - dL)),
        sum_conv_c_eq (by omega) _ _ (hvan t a false dL) (hvan (L - t) false b (delta - dL - 1)),
        sum_conv_c_shift_eq ht.1 ht.2 _ _ (hvan t a true dL) (hvan (L - t) true b (delta - dL - 1)),
        sum_conv_c_eq (by omega) _ _ (hvan t a false dL) (hvan (L - t) false b (delta - dL - 2))]
    simp only [indepPolyAllSum_card_eq_sum]
  rw [hE0, hE1, hMid] at hsum
  exact hsum

/-! ### Part 3C: Master Lemma and Bridges to IsIndepDrop (Full Polygon, Drop-0/L, Product Split) -/

open Classical in
noncomputable def indepDropFinset (k m cmax : ℕ) :
    Finset (Finset (Fin k × Fin k) × Finset (Fin k)) :=
  Finset.univ.filter fun p =>
    IsIndepDrop k p.1 (Finset.univ \ p.2) ∧
    k + p.1.card + p.2.card = 2 * (k - 2) + 3 + m ∧
    k - cmax ≤ p.2.card

open Classical in
lemma hasGraphInjection_of_indepDrop_card {n m cmax r : ℕ}
    (hn : 3 ≤ n) (h1 : 1 ≤ m) (h2 : m ≤ n)
    (hgap : 3 < n + 2 - cmax) (hrpos : 0 < r)
    (hr : 2 * (2 * n + 3 + m) - 3 * (n + 3) < (r + 1) * (n + 2 - cmax - 3))
    (hcard : 2 * r * (n + 2) * ballotC (n - m) (m - 1) ≤ (indepDropFinset (n + 2) m cmax).card) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  let k := n + 2
  have hk3 : 3 ≤ k := by omega
  have hk5 : 5 ≤ k := by omega
  let X := indepDropFinset k m cmax
  have hX_dis : ∀ p ∈ X, IsDissection k p.1 := fun p hp => (Finset.mem_filter.mp hp).2.1.1
  let F : {p // p ∈ X} → SimpleGraph (Fin (k + 1)) := fun x =>
    apexGraph k hk3 x.1.1 (hX_dis x.1 x.2).1 x.1.2
  have hplanar : ∀ x, HasPlaneDrawing (F x) := fun x =>
    apexGraph_hasPlaneDrawing k hk3 x.1.1 (hX_dis x.1 x.2) x.1.2
  have h3c : ∀ x, ThreeConnected (F x) := fun x => by
    have hind := (Finset.mem_filter.mp x.2).2.1
    have hA_eq : Finset.univ \ (Finset.univ \ x.1.2) = x.1.2 := by
      ext v; simp
    have h := apexGraph_threeConnected_of_indep hk5 x.1.1 (Finset.univ \ x.1.2) hind
    simpa [F, hA_eq] using h
  have hedge : ∀ x, (F x).edgeSet.ncard = 2 * n + 3 + m := fun x => by
    have h1' := apexGraph_edgeSet_ncard hk3 x.1.1 (hX_dis x.1 x.2).1 x.1.2
    have h2' := (Finset.mem_filter.mp x.2).2.2.1
    have hsub : k - 2 = n := by omega
    rw [hsub] at h2'
    exact h1'.trans h2'
  have hK : ∀ x : {p // p ∈ X},
      (Finset.univ.filter fun y : {p // p ∈ X} => Nonempty (F x ≃g F y)).card ≤ 2 * r * k := by
    intro x
    exact apexGraph_bucket_iso_class_le (e := 2 * n + 3 + m) (r := r) (dmin := k - cmax)
      hk3 X hX_dis (fun p hp => h3c ⟨p, hp⟩) (fun p hp => hedge ⟨p, hp⟩)
      (fun p hp => (Finset.mem_filter.mp hp).2.2.2) hgap hr x
  have hcard' : 2 * r * k * Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m} ≤
      Fintype.card {p // p ∈ X} := by
    rw [Fintype.card_coe]
    have hdyck := card_dyck_returnCount_le_ballotC m n h1 h2
    exact le_trans (Nat.mul_le_mul_left _ hdyck) hcard
  exact exists_injection_of_iso_class_bound_edge F hplanar h3c hedge (2 * r * k)
    (by positivity) hK hcard'

-- Fin k conversion with explicit proof of 0 < k
def polyToFinD {k : ℕ} (hk : 0 < k) (D : Finset (ℕ × ℕ)) : Finset (Fin k × Fin k) :=
  D.image fun e => (⟨e.1 % k, Nat.mod_lt _ hk⟩, ⟨e.2 % k, Nat.mod_lt _ hk⟩)

def polyToFinV {k : ℕ} (hk : 0 < k) (S : Finset ℕ) : Finset (Fin k) :=
  S.image fun v => ⟨v % k, Nat.mod_lt _ hk⟩

lemma polyToFinD_card {k : ℕ} (hk : 0 < k) {D : Finset (ℕ × ℕ)}
    (hD : ∀ e ∈ D, e.1 < k ∧ e.2 < k) : (polyToFinD hk D).card = D.card := by
  refine Finset.card_image_of_injOn fun e1 he1 e2 he2 heq => ?_
  have h1 := hD e1 he1; have h2 := hD e2 he2
  simp only [Prod.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h1.2,
    Nat.mod_eq_of_lt h2.1, Nat.mod_eq_of_lt h2.2] at heq
  exact Prod.ext heq.1 heq.2

lemma polyToFinV_card {k : ℕ} (hk : 0 < k) {S : Finset ℕ}
    (hS : ∀ v ∈ S, v < k) : (polyToFinV hk S).card = S.card := by
  refine Finset.card_image_of_injOn fun v1 hv1 v2 hv2 heq => ?_
  have h1 := hS v1 hv1; have h2 := hS v2 hv2
  simp only [Fin.ext_iff, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
  exact heq

lemma polyIndep_to_isIndepDrop {k : ℕ} (hk : 5 ≤ k) {a b h0 : Bool}
    {D : Finset (ℕ × ℕ)} {S : Finset ℕ} (hp : IsPolyIndep (k - 1) a b h0 D S) :
    IsIndepDrop k (polyToFinD (by omega) D) (polyToFinV (by omega) S) := by
  have hk0 : 0 < k := by omega
  have hDlt : ∀ e ∈ D, e.1 < k ∧ e.2 < k := fun e he => by have := hp.1 e he; omega
  have hSlt : ∀ v ∈ S, v < k := fun v hv => by have := hp.2.2.1 v hv; omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    simp only [polyToFinD, Finset.mem_image] at he
    rcases he with ⟨e0, he0, rfl⟩
    have ⟨h1, h2, h3⟩ := hp.1 e0 he0
    refine ⟨?_, ?_⟩ <;> dsimp only [isChord] <;>
      rw [Nat.mod_eq_of_lt (by omega : e0.1 < k), Nat.mod_eq_of_lt (by omega : e0.2 < k)] <;> omega
  · intro e1 he1 e2 he2 hcross
    simp only [polyToFinD, Finset.mem_image] at he1 he2
    rcases he1 with ⟨e1', he1', rfl⟩
    rcases he2 with ⟨e2', he2', rfl⟩
    have h1 := hDlt e1' he1'; have h2 := hDlt e2' he2'
    dsimp only [crosses] at hcross
    simp only [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h1.2,
      Nat.mod_eq_of_lt h2.1, Nat.mod_eq_of_lt h2.2] at hcross
    rcases hcross with hc | hc
    · exact hp.2.1 e1' he1' e2' he2' hc
    · exact hp.2.1 e2' he2' e1' he1' hc
  · intro u hu v hv hadj
    simp only [polyToFinV, Finset.mem_image] at hu hv
    rcases hu with ⟨u0, hu0, rfl⟩
    rcases hv with ⟨v0, hv0, rfl⟩
    have hu_b := hp.2.2.1 u0 hu0; have hv_b := hp.2.2.1 v0 hv0
    have hne1 := hp.2.2.2.1 u0 hu0 v0 hv0
    have hne2 := hp.2.2.2.1 v0 hv0 u0 hu0
    rcases hadj with h1 | h2
    · dsimp only at h1
      rw [Nat.mod_eq_of_lt (show u0 < k by omega), Nat.mod_eq_of_lt (show v0 < k by omega),
          Nat.mod_eq_of_lt (show u0 + 1 < k by omega)] at h1
      omega
    · dsimp only at h2
      rw [Nat.mod_eq_of_lt (show u0 < k by omega), Nat.mod_eq_of_lt (show v0 < k by omega),
          Nat.mod_eq_of_lt (show v0 + 1 < k by omega)] at h2
      omega
  · intro v hv
    simp only [polyToFinV, Finset.mem_image] at hv
    rcases hv with ⟨v0, hv0, rfl⟩
    obtain ⟨e0, he0, hinc⟩ := hp.2.2.2.2.2.2.1 v0 hv0
    have hmem : (⟨e0.1 % k, Nat.mod_lt _ hk0⟩, ⟨e0.2 % k, Nat.mod_lt _ hk0⟩) ∈ polyToFinD hk0 D :=
      Finset.mem_image.mpr ⟨e0, he0, rfl⟩
    rcases hinc with rfl | rfl
    · exact ⟨⟨e0.2 % k, Nat.mod_lt _ hk0⟩, Or.inl hmem⟩
    · exact ⟨⟨e0.1 % k, Nat.mod_lt _ hk0⟩, Or.inr hmem⟩

-- Reversal of a polygon (D, S) on [0..L]: v ↦ L - v, (u, v) ↦ (L - v, L - u)
def revD (L : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.image fun e => (L - e.2, L - e.1)

def revV (L : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image fun v => L - v

lemma revD_card {L : ℕ} {D : Finset (ℕ × ℕ)} (hD : ∀ e ∈ D, e.1 ≤ L ∧ e.2 ≤ L) :
    (revD L D).card = D.card := by
  refine Finset.card_image_of_injOn fun e1 he1 e2 he2 heq => ?_
  have h1 := hD e1 he1; have h2 := hD e2 he2
  simp only [Prod.mk.injEq] at heq
  exact Prod.ext (by omega) (by omega)

lemma revV_card {L : ℕ} {S : Finset ℕ} (hS : ∀ v ∈ S, v ≤ L) :
    (revV L S).card = S.card := by
  refine Finset.card_image_of_injOn fun v1 hv1 v2 hv2 heq => ?_
  have h1 := hS v1 hv1; have h2 := hS v2 hv2
  omega

-- Bridge 1 + 2: Full polygon + Drop-0 + Drop-L into indepDropFinset k m cmax
open Classical in
lemma indepPoly_drop0L_le_indepDrop {k m cmax : ℕ} (hk : 5 ≤ k) (h1 : 1 ≤ m) :
    (∑ c ∈ Finset.range (cmax + 1), (indepPolySum (k - 1) false false ((m : ℤ) - 1) c).card) +
    2 * (∑ c ∈ Finset.range cmax, (indepPolySet (k - 1) true false true (m : ℤ) c).card) ≤
    (indepDropFinset k m cmax).card := by
  have hk0 : 0 < k := by omega
  let L := k - 1
  let f0 : Finset (ℕ × ℕ) × Finset ℕ → Finset (Fin k × Fin k) × Finset (Fin k) := fun p =>
    (polyToFinD hk0 p.1, Finset.univ \ polyToFinV hk0 p.2)
  let f1 : Finset (ℕ × ℕ) × Finset ℕ → Finset (Fin k × Fin k) × Finset (Fin k) := fun p =>
    (polyToFinD hk0 p.1, Finset.univ \ insert ⟨0, hk0⟩ (polyToFinV hk0 p.2))
  let f2 : Finset (ℕ × ℕ) × Finset ℕ → Finset (Fin k × Fin k) × Finset (Fin k) := fun p =>
    (polyToFinD hk0 (revD L p.1), Finset.univ \ insert ⟨L, by omega⟩ (polyToFinV hk0 (revV L p.2)))
  let B0 := ((Finset.range (cmax + 1)).biUnion fun c => indepPolySum L false false ((m : ℤ) - 1) c).image f0
  let B1 := ((Finset.range cmax).biUnion fun c => indepPolySet L true false true (m : ℤ) c).image f1
  let B2 := ((Finset.range cmax).biUnion fun c => indepPolySet L true false true (m : ℤ) c).image f2
  -- Helper: recover Finset ℕ from polyToFinV when all elements < k
  have hrecV : ∀ {S1 S2 : Finset ℕ}, (∀ v ∈ S1, v < k) → (∀ v ∈ S2, v < k) →
      polyToFinV hk0 S1 = polyToFinV hk0 S2 → S1 = S2 := by
    intro S1 S2 hS1 hS2 heq
    ext v; constructor <;> intro hv
    · have hm : (⟨v % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ polyToFinV hk0 S2 :=
        heq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
      simp only [polyToFinV, Finset.mem_image, Fin.ext_iff] at hm
      rcases hm with ⟨v', hv', hveq⟩
      have h1' := hS1 v hv; have h2' := hS2 v' hv'
      rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at hveq; rwa [← hveq]
    · have hm : (⟨v % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ polyToFinV hk0 S1 :=
        heq.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
      simp only [polyToFinV, Finset.mem_image, Fin.ext_iff] at hm
      rcases hm with ⟨v', hv', hveq⟩
      have h1' := hS2 v hv; have h2' := hS1 v' hv'
      rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at hveq; rwa [← hveq]
  have hrecD : ∀ {D1 D2 : Finset (ℕ × ℕ)}, (∀ e ∈ D1, e.1 < k ∧ e.2 < k) →
      (∀ e ∈ D2, e.1 < k ∧ e.2 < k) → polyToFinD hk0 D1 = polyToFinD hk0 D2 → D1 = D2 := by
    intro D1 D2 hD1 hD2 heq
    ext ⟨u, v⟩; constructor <;> intro huv
    · have hm : (⟨u % k, Nat.mod_lt _ hk0⟩, ⟨v % k, Nat.mod_lt _ hk0⟩) ∈ polyToFinD hk0 D2 :=
        heq ▸ Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
      simp only [polyToFinD, Finset.mem_image, Prod.mk.injEq, Fin.ext_iff] at hm
      rcases hm with ⟨⟨u', v'⟩, h', hu, hv⟩
      have h1' := hD1 (u, v) huv; have h2' := hD2 (u', v') h'
      dsimp only at h1' h2' hu hv
      rw [Nat.mod_eq_of_lt h1'.1, Nat.mod_eq_of_lt h2'.1] at hu
      rw [Nat.mod_eq_of_lt h1'.2, Nat.mod_eq_of_lt h2'.2] at hv
      rwa [← hu, ← hv]
    · have hm : (⟨u % k, Nat.mod_lt _ hk0⟩, ⟨v % k, Nat.mod_lt _ hk0⟩) ∈ polyToFinD hk0 D1 :=
        heq.symm ▸ Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
      simp only [polyToFinD, Finset.mem_image, Prod.mk.injEq, Fin.ext_iff] at hm
      rcases hm with ⟨⟨u', v'⟩, h', hu, hv⟩
      have h1' := hD2 (u, v) huv; have h2' := hD1 (u', v') h'
      dsimp only at h1' h2' hu hv
      rw [Nat.mod_eq_of_lt h1'.1, Nat.mod_eq_of_lt h2'.1] at hu
      rw [Nat.mod_eq_of_lt h1'.2, Nat.mod_eq_of_lt h2'.2] at hv
      rwa [← hu, ← hv]
  have hcomp_inj : ∀ {A B : Finset (Fin k)}, Finset.univ \ A = Finset.univ \ B → A = B := by
    intro A B h; ext x
    have := Finset.ext_iff.mp h x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this; tauto
  have hnot0 : ∀ {S : Finset ℕ}, (∀ v ∈ S, 1 ≤ v ∧ v < L) →
      (⟨0, hk0⟩ : Fin k) ∉ polyToFinV hk0 S := by
    intro S hS hm
    simp only [polyToFinV, Finset.mem_image, Fin.ext_iff] at hm
    rcases hm with ⟨v, hv, hveq⟩
    have := hS v hv; rw [Nat.mod_eq_of_lt (by omega)] at hveq; omega
  have hnotL : ∀ {S : Finset ℕ}, (∀ v ∈ S, 1 ≤ v ∧ v < L) →
      (⟨L, by omega⟩ : Fin k) ∉ polyToFinV hk0 S := by
    intro S hS hm
    simp only [polyToFinV, Finset.mem_image, Fin.ext_iff] at hm
    rcases hm with ⟨v, hv, hveq⟩
    have := hS v hv; rw [Nat.mod_eq_of_lt (by omega)] at hveq; omega
  -- Subset proofs for B0, B1, B2
  have hB0_sub : B0 ⊆ indepDropFinset k m cmax := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.mp hp
    rw [Finset.mem_range] at hc
    obtain ⟨h0, hpi, hdel, hcc⟩ := mem_indepPolySum.mp hpc
    have hDlt : ∀ e ∈ p.1, e.1 < k ∧ e.2 < k := fun e he => by have := hpi.1 e he; omega
    have hSlt : ∀ v ∈ p.2, v < k := fun v hv => by have := hpi.2.2.1 v hv; omega
    have hinv : Finset.univ \ (Finset.univ \ polyToFinV hk0 p.2) = polyToFinV hk0 p.2 := by
      ext x; simp
    have hcardA : (Finset.univ \ polyToFinV hk0 p.2).card = k - p.2.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          polyToFinV_card hk0 hSlt]
    have hcardD := polyToFinD_card hk0 hDlt
    have hS_le : p.2.card ≤ k := by have := polyIndep_dropped_card_le hpi; omega
    rw [indepDropFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · dsimp only [f0]; rw [hinv]; exact polyIndep_to_isIndepDrop hk hpi
    · dsimp only [f0]; rw [hcardD, hcardA]; omega
    · dsimp only [f0]; rw [hcardA]; omega
  have hB1_sub : B1 ⊆ indepDropFinset k m cmax := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.mp hp
    rw [Finset.mem_range] at hc
    obtain ⟨hpi, hdel, hcc⟩ := mem_indepPolySet.mp hpc
    have hDlt : ∀ e ∈ p.1, e.1 < k ∧ e.2 < k := fun e he => by have := hpi.1 e he; omega
    have hSlt : ∀ v ∈ p.2, v < k := fun v hv => by have := hpi.2.2.1 v hv; omega
    have h0not := hnot0 hpi.2.2.1
    have hbase := polyIndep_to_isIndepDrop hk hpi
    have hind : IsIndepDrop k (polyToFinD hk0 p.1) (insert ⟨0, hk0⟩ (polyToFinV hk0 p.2)) := by
      refine ⟨hbase.1, ?_, ?_⟩
      · intro u hu v hv hadj
        rw [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
        · rcases hadj with h | h <;>
            (dsimp only at h; rw [Nat.mod_eq_of_lt (show 0 + 1 < k by omega)] at h; omega)
        · simp only [polyToFinV, Finset.mem_image] at hv'
          rcases hv' with ⟨v0, hv0, rfl⟩
          have hv_b := hpi.2.2.1 v0 hv0
          have h1not := hpi.2.2.2.2.1 rfl
          rcases hadj with h | h
          · dsimp only at h
            rw [Nat.mod_eq_of_lt (show 0 + 1 < k by omega), Nat.mod_eq_of_lt (show v0 < k by omega)] at h
            exact h1not ((show v0 = 1 by omega) ▸ hv0)
          · dsimp only at h
            rw [Nat.mod_eq_of_lt (show v0 < k by omega), Nat.mod_eq_of_lt (show v0 + 1 < k by omega)] at h
            omega
        · simp only [polyToFinV, Finset.mem_image] at hu'
          rcases hu' with ⟨u0, hu0, rfl⟩
          have hu_b := hpi.2.2.1 u0 hu0
          have h1not := hpi.2.2.2.2.1 rfl
          rcases hadj with h | h
          · dsimp only at h
            rw [Nat.mod_eq_of_lt (show u0 < k by omega), Nat.mod_eq_of_lt (show u0 + 1 < k by omega)] at h
            omega
          · dsimp only at h
            rw [Nat.mod_eq_of_lt (show 0 + 1 < k by omega), Nat.mod_eq_of_lt (show u0 < k by omega)] at h
            exact h1not ((show u0 = 1 by omega) ▸ hu0)
        · exact hbase.2.1 u hu' v hv' hadj
      · intro v hv
        rw [Finset.mem_insert] at hv
        rcases hv with rfl | hv'
        · obtain ⟨e0, he0, he01⟩ := hpi.2.2.2.2.2.2.2.mp rfl
          have hmem : (⟨e0.1 % k, Nat.mod_lt _ hk0⟩, ⟨e0.2 % k, Nat.mod_lt _ hk0⟩) ∈ polyToFinD hk0 p.1 :=
            Finset.mem_image.mpr ⟨e0, he0, rfl⟩
          refine ⟨⟨e0.2 % k, Nat.mod_lt _ hk0⟩, Or.inl ?_⟩
          have heq0 : (⟨0, hk0⟩ : Fin k) = ⟨e0.1 % k, Nat.mod_lt _ hk0⟩ := Fin.ext (by simp [he01])
          rwa [heq0]
        · exact hbase.2.2 v hv'
    have hinv : Finset.univ \ (Finset.univ \ insert ⟨0, hk0⟩ (polyToFinV hk0 p.2)) =
        insert ⟨0, hk0⟩ (polyToFinV hk0 p.2) := by ext x; simp
    have hcardA : (Finset.univ \ insert ⟨0, hk0⟩ (polyToFinV hk0 p.2)).card = k - (p.2.card + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem h0not, polyToFinV_card hk0 hSlt]
    have hcardD := polyToFinD_card hk0 hDlt
    have hS_le : p.2.card + 1 ≤ k := by have := polyIndep_dropped_card_le hpi; omega
    rw [indepDropFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · dsimp only [f1]; rw [hinv]; exact hind
    · dsimp only [f1]; rw [hcardD, hcardA]; omega
    · dsimp only [f1]; rw [hcardA]; omega
  have hB2_sub : B2 ⊆ indepDropFinset k m cmax := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.mp hp
    rw [Finset.mem_range] at hc
    obtain ⟨hpi, hdel, hcc⟩ := mem_indepPolySet.mp hpc
    have hrev : IsPolyIndep L false true false (revD L p.1) (revV L p.2) ∨
        IsPolyIndep L false true true (revD L p.1) (revV L p.2) := by
      have hcore : (∀ e ∈ revD L p.1, e.1 + 2 ≤ e.2 ∧ e.2 ≤ L ∧ ¬(e.1 = 0 ∧ e.2 = L)) ∧
          (∀ e1 ∈ revD L p.1, ∀ e2 ∈ revD L p.1, ¬(e1.1 < e2.1 ∧ e2.1 < e1.2 ∧ e1.2 < e2.2)) ∧
          (∀ v ∈ revV L p.2, 1 ≤ v ∧ v < L) ∧
          (∀ u ∈ revV L p.2, ∀ v ∈ revV L p.2, u + 1 ≠ v) ∧
          (false = true → 1 ∉ revV L p.2) ∧
          (true = true → L - 1 ∉ revV L p.2) ∧
          (∀ v ∈ revV L p.2, ∃ e ∈ revD L p.1, e.1 = v ∨ e.2 = v) := by
        refine ⟨?_, ?_, ?_, ?_, by simp, ?_, ?_⟩
        · intro e he; simp only [revD, Finset.mem_image] at he
          rcases he with ⟨e0, he0, rfl⟩; have ⟨h1, h2, h3⟩ := hpi.1 e0 he0; omega
        · intro e1 he1 e2 he2 hcross; simp only [revD, Finset.mem_image] at he1 he2
          rcases he1 with ⟨e1', he1', rfl⟩; rcases he2 with ⟨e2', he2', rfl⟩
          have ⟨a1, a2, _⟩ := hpi.1 e1' he1'; have ⟨b1, b2, _⟩ := hpi.1 e2' he2'
          exact hpi.2.1 e2' he2' e1' he1' (by omega)
        · intro v hv; simp only [revV, Finset.mem_image] at hv
          rcases hv with ⟨v0, hv0, rfl⟩; have ⟨h1, h2⟩ := hpi.2.2.1 v0 hv0; omega
        · intro u hu v hv; simp only [revV, Finset.mem_image] at hu hv
          rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
          have ⟨a1, a2⟩ := hpi.2.2.1 u0 hu0; have ⟨b1, b2⟩ := hpi.2.2.1 v0 hv0
          have hne := hpi.2.2.2.1 v0 hv0 u0 hu0; omega
        · intro _ hm; simp only [revV, Finset.mem_image] at hm
          rcases hm with ⟨v0, hv0, hv0eq⟩
          have ⟨h1, h2⟩ := hpi.2.2.1 v0 hv0
          have h1not := hpi.2.2.2.2.1 rfl
          exact h1not ((show v0 = 1 by omega) ▸ hv0)
        · intro v hv; simp only [revV, Finset.mem_image] at hv
          rcases hv with ⟨v0, hv0, rfl⟩
          obtain ⟨e0, he0, hinc⟩ := hpi.2.2.2.2.2.2.1 v0 hv0
          refine ⟨(L - e0.2, L - e0.1), Finset.mem_image.mpr ⟨e0, he0, rfl⟩, ?_⟩
          rcases hinc with rfl | rfl
          · right; rfl
          · left; rfl
      by_cases hex : ∃ e ∈ revD L p.1, e.1 = 0
      · right; exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
          hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2, by simp [hex]⟩
      · left; exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
          hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2, by simp [hex]⟩
    have hbase : IsIndepDrop k (polyToFinD hk0 (revD L p.1)) (polyToFinV hk0 (revV L p.2)) := by
      rcases hrev with hr | hr <;> exact polyIndep_to_isIndepDrop hk hr
    have hrevS_b : ∀ v ∈ revV L p.2, 1 ≤ v ∧ v < L := by
      rcases hrev with hr | hr <;> exact hr.2.2.1
    have hLnot := hnotL hrevS_b
    have hind : IsIndepDrop k (polyToFinD hk0 (revD L p.1))
        (insert ⟨L, by omega⟩ (polyToFinV hk0 (revV L p.2))) := by
      refine ⟨hbase.1, ?_, ?_⟩
      · intro u hu v hv hadj
        rw [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
        · rcases hadj with h | h <;>
            (dsimp only at h; rw [show (L + 1) % k = 0 by rw [show L + 1 = k by omega, Nat.mod_self]] at h; omega)
        · simp only [polyToFinV, Finset.mem_image] at hv'
          rcases hv' with ⟨v0, hv0, rfl⟩
          have hv_b := hrevS_b v0 hv0
          have hLm1 : L - 1 ∉ revV L p.2 := by
            rcases hrev with hr | hr <;> exact hr.2.2.2.2.2.1 rfl
          rcases hadj with h | h
          · dsimp only at h
            rw [Nat.mod_eq_of_lt (show v0 < k by omega), show (L + 1) % k = 0 by
              rw [show L + 1 = k by omega, Nat.mod_self]] at h
            omega
          · dsimp only at h
            rw [Nat.mod_eq_of_lt (show v0 < k by omega), Nat.mod_eq_of_lt (show v0 + 1 < k by omega)] at h
            exact hLm1 ((show v0 = L - 1 by omega) ▸ hv0)
        · simp only [polyToFinV, Finset.mem_image] at hu'
          rcases hu' with ⟨u0, hu0, rfl⟩
          have hu_b := hrevS_b u0 hu0
          have hLm1 : L - 1 ∉ revV L p.2 := by
            rcases hrev with hr | hr <;> exact hr.2.2.2.2.2.1 rfl
          rcases hadj with h | h
          · dsimp only at h
            rw [Nat.mod_eq_of_lt (show u0 < k by omega), Nat.mod_eq_of_lt (show u0 + 1 < k by omega)] at h
            exact hLm1 ((show u0 = L - 1 by omega) ▸ hu0)
          · dsimp only at h
            rw [Nat.mod_eq_of_lt (show u0 < k by omega), show (L + 1) % k = 0 by
              rw [show L + 1 = k by omega, Nat.mod_self]] at h
            omega
        · exact hbase.2.1 u hu' v hv' hadj
      · intro v hv
        rw [Finset.mem_insert] at hv
        rcases hv with rfl | hv'
        · obtain ⟨e0, he0, he01⟩ := hpi.2.2.2.2.2.2.2.mp rfl
          have hmem0 : (L - e0.2, L - e0.1) ∈ revD L p.1 := Finset.mem_image.mpr ⟨e0, he0, rfl⟩
          have hmem : (⟨(L - e0.2) % k, Nat.mod_lt _ hk0⟩, ⟨(L - e0.1) % k, Nat.mod_lt _ hk0⟩) ∈
              polyToFinD hk0 (revD L p.1) := Finset.mem_image.mpr ⟨(L - e0.2, L - e0.1), hmem0, rfl⟩
          refine ⟨⟨(L - e0.2) % k, Nat.mod_lt _ hk0⟩, Or.inr ?_⟩
          have heqL : (⟨L, by omega⟩ : Fin k) = ⟨(L - e0.1) % k, Nat.mod_lt _ hk0⟩ :=
            Fin.ext (by simp [he01, Nat.mod_eq_of_lt (show L < k by omega)])
          rwa [heqL]
        · exact hbase.2.2 v hv'
    have hDlt : ∀ e ∈ revD L p.1, e.1 < k ∧ e.2 < k := fun e he => by
      simp only [revD, Finset.mem_image] at he; rcases he with ⟨e0, he0, rfl⟩
      have := hpi.1 e0 he0; omega
    have hSlt : ∀ v ∈ revV L p.2, v < k := fun v hv => by have := hrevS_b v hv; omega
    have hinv : Finset.univ \ (Finset.univ \ insert ⟨L, by omega⟩ (polyToFinV hk0 (revV L p.2))) =
        insert ⟨L, by omega⟩ (polyToFinV hk0 (revV L p.2)) := by ext x; simp
    have hcardD : (polyToFinD hk0 (revD L p.1)).card = p.1.card := by
      rw [polyToFinD_card hk0 hDlt, revD_card (fun e he => by have := hpi.1 e he; omega)]
    have hcardA : (Finset.univ \ insert ⟨L, by omega⟩ (polyToFinV hk0 (revV L p.2))).card =
        k - (p.2.card + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem hLnot, polyToFinV_card hk0 hSlt,
          revV_card (fun v hv => by have := hpi.2.2.1 v hv; omega)]
    have hS_le : p.2.card + 1 ≤ k := by have := polyIndep_dropped_card_le hpi; omega
    rw [indepDropFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · dsimp only [f2]; rw [hinv]; exact hind
    · dsimp only [f2]; rw [hcardD, hcardA]; omega
    · dsimp only [f2]; rw [hcardA]; omega
  -- Pairwise disjointness of B0, B1, B2 via membership of 0 and L in q.2
  have hB0_mem : ∀ q ∈ B0, (⟨0, hk0⟩ : Fin k) ∈ q.2 ∧ (⟨L, by omega⟩ : Fin k) ∈ q.2 := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, _, hpc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨_, hpi, _, _⟩ := mem_indepPolySum.mp hpc
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot0 hpi.2.2.1⟩,
           Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotL hpi.2.2.1⟩⟩
  have hB1_mem : ∀ q ∈ B1, (⟨0, hk0⟩ : Fin k) ∉ q.2 ∧ (⟨L, by omega⟩ : Fin k) ∈ q.2 := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, _, hpc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpi, _, _⟩ := mem_indepPolySet.mp hpc
    refine ⟨fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
    rw [Finset.mem_insert] at hm
    rcases hm with heq | hm'
    · have := congrArg Fin.val heq; dsimp only at this; omega
    · exact hnotL hpi.2.2.1 hm'
  have hB2_mem : ∀ q ∈ B2, (⟨0, hk0⟩ : Fin k) ∈ q.2 ∧ (⟨L, by omega⟩ : Fin k) ∉ q.2 := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, _, hpc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpi, _, _⟩ := mem_indepPolySet.mp hpc
    have hrev_b : ∀ v ∈ revV L p.2, 1 ≤ v ∧ v < L := fun v hv => by
      simp only [revV, Finset.mem_image] at hv; rcases hv with ⟨v0, hv0, rfl⟩
      have := hpi.2.2.1 v0 hv0; omega
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩,
      fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)⟩
    rw [Finset.mem_insert] at hm
    rcases hm with heq | hm'
    · have := congrArg Fin.val heq; dsimp only at this; omega
    · exact hnot0 hrev_b hm'
  have hdisj01 : Disjoint B0 B1 := Finset.disjoint_left.mpr fun q h0 h1 =>
    (hB1_mem q h1).1 (hB0_mem q h0).1
  have hdisj012 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_left.mpr fun q h01 h2 => by
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact (hB2_mem q h2).2 (hB0_mem q h0).2
    · exact (hB2_mem q h2).2 (hB1_mem q h1).2
  -- Cardinalities of B0, B1, B2
  have hB0_card : B0.card = ∑ c ∈ Finset.range (cmax + 1),
      (indepPolySum L false false ((m : ℤ) - 1) c).card := by
    rw [Finset.card_image_of_injOn, Finset.card_biUnion]
    · intro c1 _ c2 _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      have hc1 := (mem_indepPolySum.mp h1).choose_spec.2.2
      have hc2 := (mem_indepPolySum.mp h2).choose_spec.2.2
      exact hne (hc1.symm.trans hc2)
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨_, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
      have h1' := (mem_indepPolySum.mp hp1').choose_spec.1
      have h2' := (mem_indepPolySum.mp hp2').choose_spec.1
      have hD := hrecD (fun e he => by have := h1'.1 e he; omega)
        (fun e he => by have := h2'.1 e he; omega) (congrArg Prod.fst heq)
      have hV := hrecV (fun v hv => by have := h1'.2.2.1 v hv; omega)
        (fun v hv => by have := h2'.2.2.1 v hv; omega) (hcomp_inj (congrArg Prod.snd heq))
      exact Prod.ext hD hV
  have hB1_card : B1.card = ∑ c ∈ Finset.range cmax,
      (indepPolySet L true false true (m : ℤ) c).card := by
    rw [Finset.card_image_of_injOn, Finset.card_biUnion]
    · intro c1 _ c2 _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      exact hne ((mem_indepPolySet.mp h1).2.2.symm.trans (mem_indepPolySet.mp h2).2.2)
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨_, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
      have h1' := (mem_indepPolySet.mp hp1').1
      have h2' := (mem_indepPolySet.mp hp2').1
      have hD := hrecD (fun e he => by have := h1'.1 e he; omega)
        (fun e he => by have := h2'.1 e he; omega) (congrArg Prod.fst heq)
      have hV' := hcomp_inj (congrArg Prod.snd heq)
      have hVe := congrArg (fun s : Finset (Fin k) => s.erase ⟨0, hk0⟩) hV'
      rw [Finset.erase_insert (hnot0 h1'.2.2.1), Finset.erase_insert (hnot0 h2'.2.2.1)] at hVe
      have hV := hrecV (fun v hv => by have := h1'.2.2.1 v hv; omega)
        (fun v hv => by have := h2'.2.2.1 v hv; omega) hVe
      exact Prod.ext hD hV
  have hB2_card : B2.card = ∑ c ∈ Finset.range cmax,
      (indepPolySet L true false true (m : ℤ) c).card := by
    rw [Finset.card_image_of_injOn, Finset.card_biUnion]
    · intro c1 _ c2 _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      exact hne ((mem_indepPolySet.mp h1).2.2.symm.trans (mem_indepPolySet.mp h2).2.2)
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨_, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
      have h1' := (mem_indepPolySet.mp hp1').1
      have h2' := (mem_indepPolySet.mp hp2').1
      have hD_rev := hrecD
        (fun e he => by simp only [revD, Finset.mem_image] at he; rcases he with ⟨e0, he0, rfl⟩; have := h1'.1 e0 he0; omega)
        (fun e he => by simp only [revD, Finset.mem_image] at he; rcases he with ⟨e0, he0, rfl⟩; have := h2'.1 e0 he0; omega)
        (congrArg Prod.fst heq)
      have hrev1_b : ∀ v ∈ revV L p1.2, 1 ≤ v ∧ v < L := fun v hv => by
        simp only [revV, Finset.mem_image] at hv; rcases hv with ⟨v0, hv0, rfl⟩; have := h1'.2.2.1 v0 hv0; omega
      have hrev2_b : ∀ v ∈ revV L p2.2, 1 ≤ v ∧ v < L := fun v hv => by
        simp only [revV, Finset.mem_image] at hv; rcases hv with ⟨v0, hv0, rfl⟩; have := h2'.2.2.1 v0 hv0; omega
      have hV' := hcomp_inj (congrArg Prod.snd heq)
      have hVe := congrArg (fun s : Finset (Fin k) => s.erase ⟨L, by omega⟩) hV'
      rw [Finset.erase_insert (hnotL hrev1_b), Finset.erase_insert (hnotL hrev2_b)] at hVe
      have hV_rev := hrecV (fun v hv => by have := hrev1_b v hv; omega)
        (fun v hv => by have := hrev2_b v hv; omega) hVe
      have hD : p1.1 = p2.1 := by
        ext ⟨u, v⟩; constructor <;> intro huv
        · have hm : (L - v, L - u) ∈ revD L p2.1 := hD_rev ▸ Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
          simp only [revD, Finset.mem_image, Prod.mk.injEq] at hm
          rcases hm with ⟨⟨u', v'⟩, h', h1e, h2e⟩
          have a1 := h1'.1 (u, v) huv; have a2 := h2'.1 (u', v') h'
          have : u' = u := by omega
          have : v' = v := by omega
          subst ‹u' = u› ‹v' = v›; exact h'
        · have hm : (L - v, L - u) ∈ revD L p1.1 := hD_rev.symm ▸ Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
          simp only [revD, Finset.mem_image, Prod.mk.injEq] at hm
          rcases hm with ⟨⟨u', v'⟩, h', h1e, h2e⟩
          have a1 := h2'.1 (u, v) huv; have a2 := h1'.1 (u', v') h'
          have : u' = u := by omega
          have : v' = v := by omega
          subst ‹u' = u› ‹v' = v›; exact h'
      have hV : p1.2 = p2.2 := by
        ext v; constructor <;> intro hv
        · have hm : L - v ∈ revV L p2.2 := hV_rev ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
          simp only [revV, Finset.mem_image] at hm
          rcases hm with ⟨v', hv', hveq⟩
          have a1 := h1'.2.2.1 v hv; have a2 := h2'.2.2.1 v' hv'
          have : v' = v := by omega
          rwa [← this]
        · have hm : L - v ∈ revV L p1.2 := hV_rev.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
          simp only [revV, Finset.mem_image] at hm
          rcases hm with ⟨v', hv', hveq⟩
          have a1 := h2'.2.2.1 v hv; have a2 := h1'.2.2.1 v' hv'
          have : v' = v := by omega
          rwa [← this]
      exact Prod.ext hD hV
  have htot := Finset.card_le_card (Finset.union_subset (Finset.union_subset hB0_sub hB1_sub) hB2_sub)
  rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
      hB0_card, hB1_card, hB2_card] at htot
  dsimp only [L] at htot
  omega

-- Corollary: Full polygon without 0/L dropped (cmax = (k - 1) / 2)
lemma indepPolyAllSum_le_indepDrop {k m : ℕ} (hk : 5 ≤ k) (h1 : 1 ≤ m) :
    (indepPolyAllSum (k - 1) false false ((m : ℤ) - 1)).card ≤
    (indepDropFinset k m ((k - 1) / 2)).card := by
  have h := indepPoly_drop0L_le_indepDrop (cmax := (k - 1) / 2) hk h1
  have heq : ∑ c ∈ Finset.range ((k - 1) / 2 + 1),
      (indepPolySum (k - 1) false false ((m : ℤ) - 1) c).card =
      (indepPolyAllSum (k - 1) false false ((m : ℤ) - 1)).card := by
    simp_rw [indepPolySum_card, Finset.sum_add_distrib]
    rw [← indepPolyAll_eq_sum_ge (L := k - 1) (N := (k - 1) / 2) le_rfl,
        ← indepPolyAll_eq_sum_ge (L := k - 1) (N := (k - 1) / 2) le_rfl, indepPolyAllSum_card]
  omega

-- Corollary: Full polygon + Drop-0 + Drop-L with cmax = k / 2 (all k >= 5!)
lemma indepPolyAll_drop0L_le_indepDrop {k m : ℕ} (hk : 5 ≤ k) (h1 : 1 ≤ m) :
    (indepPolyAllSum (k - 1) false false ((m : ℤ) - 1)).card +
    2 * (indepPolyAll (k - 1) true false true (m : ℤ)).card ≤
    (indepDropFinset k m (k / 2)).card := by
  have h := indepPoly_drop0L_le_indepDrop (cmax := k / 2) hk h1
  have h0 : ∑ c ∈ Finset.range (k / 2 + 1),
      (indepPolySum (k - 1) false false ((m : ℤ) - 1) c).card =
      (indepPolyAllSum (k - 1) false false ((m : ℤ) - 1)).card := by
    simp_rw [indepPolySum_card, Finset.sum_add_distrib]
    rw [← indepPolyAll_eq_sum_ge (L := k - 1) (N := k / 2) (by omega),
        ← indepPolyAll_eq_sum_ge (L := k - 1) (N := k / 2) (by omega), indepPolyAllSum_card]
  have h1' : ∑ c ∈ Finset.range (k / 2),
      (indepPolySet (k - 1) true false true (m : ℤ) c).card =
      (indepPolyAll (k - 1) true false true (m : ℤ)).card := by
    rw [indepPolyAll_card]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun c _ hnot => ?_
    rw [Finset.mem_range] at hnot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have ⟨hpi, _, hcc⟩ := mem_indepPolySet.mp hp
    have hle : p.2.card ≤ (Finset.range (k / 2 - 1)).card := by
      refine Finset.card_le_card_of_injOn (fun v => (v - 2) / 2) ?_ ?_
      · intro v hv
        have ⟨hv1, hv2⟩ := hpi.2.2.1 v hv
        have h1not := hpi.2.2.2.2.1 rfl
        have hv2' : 2 ≤ v := by
          by_contra hlt; exact h1not ((show v = 1 by omega) ▸ hv)
        rw [Finset.mem_coe, Finset.mem_range]; dsimp only; omega
      · intro u hu v hv heq
        have ⟨hu1, _⟩ := hpi.2.2.1 u hu; have ⟨hv1, _⟩ := hpi.2.2.1 v hv
        have h1not := hpi.2.2.2.2.1 rfl
        have hu2 : 2 ≤ u := by by_contra hlt; exact h1not ((show u = 1 by omega) ▸ hu)
        have hv2 : 2 ≤ v := by by_contra hlt; exact h1not ((show v = 1 by omega) ▸ hv)
        have hne1 := hpi.2.2.2.1 u hu v hv; have hne2 := hpi.2.2.2.1 v hv u hu
        dsimp only at heq; omega
    simp only [Finset.card_range] at hle; omega
  omega

-- Bridge 3: Triangulations of [0..b+1] and Product Split
def IsTriangPoly (b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ D, e.1 + 2 ≤ e.2 ∧ e.2 ≤ b + 1 ∧ ¬(e.1 = 0 ∧ e.2 = b + 1)) ∧
  (∀ e1 ∈ D, ∀ e2 ∈ D, ¬(e1.1 < e2.1 ∧ e2.1 < e1.2 ∧ e1.2 < e2.2)) ∧
  D.card = b - 1

open Classical in
noncomputable def triangSet (b : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range (b + 2) ×ˢ Finset.range (b + 2)).powerset.filter (IsTriangPoly b)

lemma mem_triangSet {b : ℕ} {D : Finset (ℕ × ℕ)} :
    D ∈ triangSet b ↔ IsTriangPoly b D := by
  classical
  simp only [triangSet, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro h e he
  have ⟨h1, h2, _⟩ := h.1 e he
  simp only [Finset.mem_product, Finset.mem_range]; omega

lemma triangSet_zero_one (b : ℕ) (hb : b ≤ 1) : 1 ≤ (triangSet b).card := by
  have h1 : IsTriangPoly b ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _), by simp; omega⟩
  exact Finset.one_le_card.mpr ⟨∅, mem_triangSet.mpr h1⟩

def mkTriang (m k : ℕ) (DL DR : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  DL ∪ shiftD (k + 1) DR ∪
    (if 1 ≤ k then {(0, k + 1)} else ∅) ∪
    (if k < m then {(k + 1, m + 2)} else ∅)

open Classical in
lemma catalan_le_triangSet (b : ℕ) : catalan b ≤ (triangSet b).card := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases lt_or_ge b 2 with hlt | hge
    · have h1 := triangSet_zero_one b (by omega)
      interval_cases b <;> simpa using h1
    · obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
      let F : ℕ → Finset (Finset (ℕ × ℕ)) := fun k =>
        (triangSet k ×ˢ triangSet (m - k)).image fun p => mkTriang m k p.1 p.2
      have hrec : ∀ k ≤ m, ∀ DL ∈ triangSet k, ∀ DR ∈ triangSet (m - k),
          let D := mkTriang m k DL DR
          IsTriangPoly (m + 1) D ∧
          (k = 0 ∨ (0, k + 1) ∈ D) ∧ (k = m ∨ (k + 1, m + 2) ∈ D) ∧
          (∀ e ∈ D, e.1 = 0 → e.2 ≤ k + 1) ∧
          (∀ e ∈ D, e.2 = m + 2 → k + 1 ≤ e.1) ∧
          D.filter (fun e => e.2 ≤ k + 1 ∧ e ≠ (0, k + 1)) = DL ∧
          D.filter (fun e => k + 1 ≤ e.1 ∧ e ≠ (k + 1, m + 2)) = shiftD (k + 1) DR := by
        intro k hkm DL hDL DR hDR
        have hL := mem_triangSet.mp hDL
        have hR := mem_triangSet.mp hDR
        have hmemD : ∀ e ∈ mkTriang m k DL DR,
            e ∈ DL ∨ e ∈ shiftD (k + 1) DR ∨ (1 ≤ k ∧ e = (0, k + 1)) ∨ (k < m ∧ e = (k + 1, m + 2)) := by
          intro e he; dsimp only [mkTriang] at he
          simp only [Finset.mem_union] at he
          rcases he with ((h1 | h2) | h3) | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · by_cases hk1 : 1 ≤ k
            · rw [if_pos hk1, Finset.mem_singleton] at h3; exact Or.inr (Or.inr (Or.inl ⟨hk1, h3⟩))
            · rw [if_neg hk1] at h3; exact absurd h3 (Finset.notMem_empty _)
          · by_cases hkm' : k < m
            · rw [if_pos hkm', Finset.mem_singleton] at h4; exact Or.inr (Or.inr (Or.inr ⟨hkm', h4⟩))
            · rw [if_neg hkm'] at h4; exact absurd h4 (Finset.notMem_empty _)
        have hnot1L : (0, k + 1) ∉ DL := fun hm => (hL.1 _ hm).2.2 ⟨rfl, rfl⟩
        have hnot1R : (0, k + 1) ∉ shiftD (k + 1) DR := by
          simp only [shiftD, Finset.mem_image, Prod.mk.injEq, not_exists, not_and]; intro e _ h _; omega
        have hnot2L : (k + 1, m + 2) ∉ DL := fun hm => by have := (hL.1 _ hm).2.1; omega
        have hnot2R : (k + 1, m + 2) ∉ shiftD (k + 1) DR := by
          simp only [shiftD, Finset.mem_image, Prod.mk.injEq, not_exists, not_and]
          intro e he h1 h2; exact (hR.1 e he).2.2 ⟨by omega, by omega⟩
        have hdisj1 : Disjoint DL (shiftD (k + 1) DR) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have ⟨_, hle, _⟩ := hL.1 e h1
          simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, he0, rfl⟩
          have ⟨h3, _, _⟩ := hR.1 e0 he0; omega
        have hdisj2 : Disjoint (DL ∪ shiftD (k + 1) DR) (if 1 ≤ k then {(0, k + 1)} else ∅) := by
          by_cases hk1 : 1 ≤ k <;> simp [hk1, hnot1L, hnot1R]
        have hdisj3 : Disjoint (DL ∪ shiftD (k + 1) DR ∪ (if 1 ≤ k then {(0, k + 1)} else ∅))
            (if k < m then {(k + 1, m + 2)} else ∅) := by
          by_cases hkm' : k < m <;> by_cases hk1 : 1 ≤ k <;>
            simp [hkm', hk1, hnot2L, hnot2R, show (0 : ℕ) ≠ k + 1 by omega]
        have hcard : (mkTriang m k DL DR).card = m := by
          dsimp only [mkTriang]
          rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
              Finset.card_union_of_disjoint hdisj1, shiftD_card, hL.2.2, hR.2.2]
          by_cases hk1 : 1 ≤ k <;> by_cases hkm' : k < m <;> simp [hk1, hkm'] <;> omega
        refine ⟨⟨?_, ?_, by rw [hcard]; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases hmemD e he with h1 | h2 | ⟨hk1, rfl⟩ | ⟨hkm', rfl⟩
          · have ⟨a1, a2, _⟩ := hL.1 e h1; omega
          · simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, he0, rfl⟩
            have ⟨a1, a2, _⟩ := hR.1 e0 he0; omega
          · omega
          · omega
        · intro e1 he1 e2 he2 hcross
          rcases hmemD e1 he1 with h1 | h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          rcases hmemD e2 he2 with h2 | h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hL.2.1 e1 h1 e2 h2 hcross
          · have ⟨_, a2, _⟩ := hL.1 e1 h1
            simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, _, rfl⟩; omega
          · have ⟨_, a2, _⟩ := hL.1 e1 h1; omega
          · have ⟨_, a2, _⟩ := hL.1 e1 h1; omega
          · have ⟨_, a2, _⟩ := hL.1 e2 h2
            simp only [shiftD, Finset.mem_image] at h1; rcases h1 with ⟨e0, _, rfl⟩; omega
          · simp only [shiftD, Finset.mem_image] at h1 h2
            rcases h1 with ⟨e1', he1', rfl⟩; rcases h2 with ⟨e2', he2', rfl⟩
            exact hR.2.1 e1' he1' e2' he2' (by omega)
          · simp only [shiftD, Finset.mem_image] at h1; rcases h1 with ⟨e0, _, rfl⟩; omega
          · simp only [shiftD, Finset.mem_image] at h1; rcases h1 with ⟨e0, he0, rfl⟩
            have ⟨_, a2, _⟩ := hR.1 e0 he0; omega
          · have ⟨_, a2, _⟩ := hL.1 e2 h2; omega
          · simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, _, rfl⟩; omega
          · omega
          · omega
          · have ⟨_, a2, _⟩ := hL.1 e2 h2; omega
          · simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, he0, rfl⟩
            have ⟨_, a2, _⟩ := hR.1 e0 he0; omega
          · omega
          · omega
        · by_cases hk0 : k = 0
          · exact Or.inl hk0
          · right; dsimp only [mkTriang]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [if_pos (by omega)]; exact Finset.mem_singleton_self _))
        · by_cases hke : k = m
          · exact Or.inl hke
          · right; dsimp only [mkTriang]
            exact Finset.mem_union_right _ (by rw [if_pos (by omega)]; exact Finset.mem_singleton_self _)
        · intro e he he1
          rcases hmemD e he with h1 | h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (hL.1 e h1).2.1
          · simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, _, rfl⟩; omega
          · omega
          · omega
        · intro e he he2
          rcases hmemD e he with h1 | h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · have ⟨_, a2, _⟩ := hL.1 e h1; omega
          · simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, _, rfl⟩; omega
          · omega
          · omega
        · ext e; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨he, hle, hne⟩
            rcases hmemD e he with h1 | h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact h1
            · simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, he0, rfl⟩
              have ⟨a1, _, _⟩ := hR.1 e0 he0; omega
            · exact absurd rfl hne
            · omega
          · intro h1
            exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)),
              (hL.1 e h1).2.1, fun h => hnot1L (h ▸ h1)⟩
        · ext e; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨he, hge, hne⟩
            rcases hmemD e he with h1 | h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · have ⟨a1, a2, _⟩ := hL.1 e h1; omega
            · exact h2
            · omega
            · exact absurd rfl hne
          · intro h2
            simp only [shiftD, Finset.mem_image] at h2; rcases h2 with ⟨e0, he0, rfl⟩
            have hm : (e0.1 + (k + 1), e0.2 + (k + 1)) ∈ shiftD (k + 1) DR := Finset.mem_image.mpr ⟨e0, he0, rfl⟩
            exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)),
              by omega, fun h => hnot2R (h ▸ hm)⟩
      have hsub : ∀ k ∈ Finset.range (m + 1), F k ⊆ triangSet (m + 1) := by
        intro k hk D hD
        rw [Finset.mem_range] at hk
        obtain ⟨⟨DL, DR⟩, hp, rfl⟩ := Finset.mem_image.mp hD
        rw [Finset.mem_product] at hp
        exact mem_triangSet.mpr (hrec k (by omega) DL hp.1 DR hp.2).1
      have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint F := by
        intro k1 hk1 k2 hk2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro D hD1 hD2
        simp only [Finset.mem_coe, Finset.mem_range] at hk1 hk2
        obtain ⟨⟨DL1, DR1⟩, hp1, rfl⟩ := Finset.mem_image.mp hD1
        obtain ⟨⟨DL2, DR2⟩, hp2, heq⟩ := Finset.mem_image.mp hD2
        rw [Finset.mem_product] at hp1 hp2
        have r1 := hrec k1 (by omega) DL1 hp1.1 DR1 hp1.2
        have r2 := hrec k2 (by omega) DL2 hp2.1 DR2 hp2.2
        rw [heq] at r2
        have hle1 : k1 ≤ k2 := by
          rcases r1.2.1 with h0 | hm
          · omega
          · have := r2.2.2.2.1 _ hm rfl; omega
        have hle2 : k2 ≤ k1 := by
          rcases r2.2.1 with h0 | hm
          · omega
          · have := r1.2.2.2.1 _ hm rfl; omega
        exact hne (le_antisymm hle1 hle2)
      have hFcard : ∀ k ∈ Finset.range (m + 1), (F k).card = (triangSet k).card * (triangSet (m - k)).card := by
        intro k hk; rw [Finset.mem_range] at hk
        dsimp only [F]; rw [← Finset.card_product]
        refine Finset.card_image_of_injOn fun p1 h1 p2 h2 heq => ?_
        rw [Finset.mem_coe, Finset.mem_product] at h1 h2
        have r1 := hrec k (by omega) p1.1 h1.1 p1.2 h1.2
        have r2 := hrec k (by omega) p2.1 h2.1 p2.2 h2.2
        rw [heq] at r1
        exact Prod.ext (r1.2.2.2.2.2.1.symm.trans r2.2.2.2.2.2.1)
          (shiftD_injective (k + 1) (r1.2.2.2.2.2.2.symm.trans r2.2.2.2.2.2.2))
      have htot := card_disjoint_union_le (Finset.range (m + 1)) F hsub hdisj
      refine le_trans ?_ htot
      refine Finset.sum_le_sum fun k hk => ?_
      rw [hFcard k hk]
      rw [Finset.mem_range] at hk
      exact Nat.mul_le_mul (ih k (by omega)) (ih (m - k) (by omega))

def shiftRV (a v : ℕ) : ℕ := if v = 0 then 0 else v + a + 1

def shiftRD (a : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.image fun e => (shiftRV a e.1, shiftRV a e.2)

lemma shiftRV_injective (a : ℕ) : Function.Injective (shiftRV a) := by
  intro u v h; dsimp only [shiftRV] at h; split_ifs at h <;> omega

lemma shiftRD_card (a : ℕ) (D : Finset (ℕ × ℕ)) : (shiftRD a D).card = D.card :=
  Finset.card_image_of_injective _ fun _ _ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (shiftRV_injective a h.1) (shiftRV_injective a h.2)

lemma shiftRD_injective (a : ℕ) : Function.Injective (shiftRD a) := by
  intro D1 D2 h
  ext ⟨u, v⟩
  have := Finset.ext_iff.mp h (shiftRV a u, shiftRV a v)
  simp only [shiftRD, Finset.mem_image, Prod.mk.injEq] at this
  constructor
  · intro hm
    obtain ⟨⟨u', v'⟩, h', hu, hv⟩ := this.mp ⟨(u, v), hm, rfl, rfl⟩
    have := shiftRV_injective a hu; have := shiftRV_injective a hv
    subst ‹u' = u› ‹v' = v›; exact h'
  · intro hm
    obtain ⟨⟨u', v'⟩, h', hu, hv⟩ := this.mpr ⟨(u, v), hm, rfl, rfl⟩
    have := shiftRV_injective a hu; have := shiftRV_injective a hv
    subst ‹u' = u› ‹v' = v›; exact h'

-- Product Split: (indepPolyAllSum (a + 2) false false 0).card * catalan b <= (indepDropFinset (a + b + 3) (b + 1) ((a + 2) / 2)).card
open Classical in
lemma productSplit_le_indepDrop (a b : ℕ) (hab : 2 ≤ a + b) :
    (indepPolyAllSum (a + 2) false false 0).card * catalan b ≤
    (indepDropFinset (a + b + 3) (b + 1) ((a + 2) / 2)).card := by
  cases b with
  | zero =>
    simp only [catalan_zero, mul_one]
    have h := indepPolyAllSum_le_indepDrop (k := a + 3) (m := 1) (by omega) (by omega)
    simpa using h
  | succ b' =>
    set b := b' + 1
    set k := a + b + 3
    have hk5 : 5 ≤ k := by omega
    have hk0 : 0 < k := by omega
    let f : (Finset (ℕ × ℕ) × Finset ℕ) × Finset (ℕ × ℕ) → Finset (Fin k × Fin k) × Finset (Fin k) :=
      fun x => (polyToFinD hk0 (insert (0, a + 2) (x.1.1 ∪ shiftRD a x.2)),
                Finset.univ \ polyToFinV hk0 x.1.2)
    have hrec : ∀ p ∈ indepPolyAllSum (a + 2) false false 0, ∀ T ∈ triangSet b,
        let D := insert (0, a + 2) (p.1 ∪ shiftRD a T)
        (∀ e ∈ D, e.1 < k ∧ e.2 < k) ∧
        IsPolyIndep (k - 1) false false true D p.2 ∧
        D.card = p.1.card + T.card + 1 ∧
        (p.1.card : ℤ) - (p.2.card : ℤ) = 0 ∧
        p.2.card ≤ (a + 2) / 2 ∧
        D.filter (fun e => e.2 ≤ a + 2 ∧ e ≠ (0, a + 2)) = p.1 ∧
        D.filter (fun e => a + 2 < e.2) = shiftRD a T := by
      intro p hp T hT
      have hp_ex : ∃ h0 c, p ∈ indepPolySet (a + 2) false false h0 0 c := by
        rcases Finset.mem_union.mp hp with h | h
        · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h; exact ⟨false, c, hc⟩
        · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h; exact ⟨true, c, hc⟩
      obtain ⟨h0, c, hpc⟩ := hp_ex
      obtain ⟨hpi, hdel, _⟩ := mem_indepPolySet.mp hpc
      have hTi := mem_triangSet.mp hT
      have hRD_b : ∀ e ∈ shiftRD a T,
          (e.1 = 0 ∨ a + 2 ≤ e.1) ∧ a + 2 < e.2 ∧ e.1 + 2 ≤ e.2 ∧ e.2 ≤ k - 1 ∧
          ¬(e.1 = 0 ∧ e.2 = k - 1) := by
        intro e he; simp only [shiftRD, Finset.mem_image] at he
        rcases he with ⟨e0, he0, rfl⟩
        have ⟨a1, a2, a3⟩ := hTi.1 e0 he0
        dsimp only [shiftRV]
        have hk_eq : k = a + b + 3 := rfl
        split_ifs with h1 h2
        · omega
        · refine ⟨Or.inl rfl, by omega, by omega, by omega, ?_⟩
          intro ⟨_, h⟩; exact a3 ⟨h1, by omega⟩
        · omega
        · exact ⟨Or.inr (by omega), by omega, by omega, by omega, fun ⟨h, _⟩ => by omega⟩
      have hdisj : Disjoint p.1 (shiftRD a T) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have ⟨_, a2, _⟩ := hpi.1 e h1
        have := (hRD_b e h2).2.1; omega
      have hnot0 : (0, a + 2) ∉ p.1 ∪ shiftRD a T := by
        rw [Finset.mem_union]; push Not; constructor
        · intro hm; exact (hpi.1 _ hm).2.2 ⟨rfl, rfl⟩
        · intro hm; have := (hRD_b _ hm).2.1; omega
      have hcardD : (insert (0, a + 2) (p.1 ∪ shiftRD a T)).card = p.1.card + T.card + 1 := by
        rw [Finset.card_insert_of_notMem hnot0, Finset.card_union_of_disjoint hdisj, shiftRD_card]
      refine ⟨?_, ⟨?_, ?_, ?_, ?_, by simp, by simp, ?_, ?_⟩, hcardD, hdel,
        polyIndep_dropped_card_le hpi, ?_, ?_⟩
      · intro e he; rw [Finset.mem_insert, Finset.mem_union] at he
        rcases he with rfl | h1 | h2
        · omega
        · have ⟨a1, a2, _⟩ := hpi.1 e h1; omega
        · have := hRD_b e h2; omega
      · intro e he; rw [Finset.mem_insert, Finset.mem_union] at he
        rcases he with rfl | h1 | h2
        · omega
        · have ⟨a1, a2, _⟩ := hpi.1 e h1; omega
        · have := hRD_b e h2; omega
      · intro e1 he1 e2 he2 hcross
        rw [Finset.mem_insert, Finset.mem_union] at he1 he2
        rcases he1 with rfl | h1 | h1 <;> rcases he2 with rfl | h2 | h2
        · omega
        · have ⟨_, a2, _⟩ := hpi.1 e2 h2; omega
        · have := hRD_b e2 h2; omega
        · have ⟨_, a2, _⟩ := hpi.1 e1 h1; omega
        · exact hpi.2.1 e1 h1 e2 h2 hcross
        · have ⟨_, a2, _⟩ := hpi.1 e1 h1
          have := hRD_b e2 h2; omega
        · have := hRD_b e1 h1; omega
        · have ⟨_, a2, _⟩ := hpi.1 e2 h2
          have := hRD_b e1 h1; omega
        · simp only [shiftRD, Finset.mem_image] at h1 h2
          rcases h1 with ⟨e1', he1', rfl⟩; rcases h2 with ⟨e2', he2', rfl⟩
          have a1 := hTi.1 e1' he1'; have a2 := hTi.1 e2' he2'
          dsimp only [shiftRV] at hcross
          split_ifs at hcross <;> exact hTi.2.1 e1' he1' e2' he2' (by omega)
      · intro v hv; have ⟨a1, a2⟩ := hpi.2.2.1 v hv; omega
      · exact hpi.2.2.2.1
      · intro v hv
        obtain ⟨e0, he0, hinc⟩ := hpi.2.2.2.2.2.2.1 v hv
        exact ⟨e0, Finset.mem_insert_of_mem (Finset.mem_union_left _ he0), hinc⟩
      · simp only [true_iff]; exact ⟨(0, a + 2), Finset.mem_insert_self _ _, rfl⟩
      · ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | h1 | h2, hle, hne⟩
          · exact absurd rfl hne
          · exact h1
          · have := (hRD_b e h2).2.1; omega
        · intro h1
          exact ⟨Or.inr (Or.inl h1), (hpi.1 e h1).2.1, fun h => (hpi.1 _ (h ▸ h1)).2.2 ⟨rfl, rfl⟩⟩
      · ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | h1 | h2, hgt⟩
          · omega
          · have ⟨_, a2, _⟩ := hpi.1 e h1; omega
          · exact h2
        · intro h2
          exact ⟨Or.inr (Or.inr h2), (hRD_b e h2).2.1⟩
    have hsub : (indepPolyAllSum (a + 2) false false 0 ×ˢ triangSet b).image f ⊆
        indepDropFinset k (b + 1) ((a + 2) / 2) := by
      intro q hq
      obtain ⟨⟨p, T⟩, hpT, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_product] at hpT
      have r := hrec p hpT.1 T hpT.2
      have hTi := mem_triangSet.mp hpT.2
      have hSlt : ∀ v ∈ p.2, v < k := fun v hv => by have := r.2.1.2.2.1 v hv; omega
      have hinv : Finset.univ \ (Finset.univ \ polyToFinV hk0 p.2) = polyToFinV hk0 p.2 := by ext x; simp
      have hcardA : (Finset.univ \ polyToFinV hk0 p.2).card = k - p.2.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            polyToFinV_card hk0 hSlt]
      have hcardD : (polyToFinD hk0 (insert (0, a + 2) (p.1 ∪ shiftRD a T))).card =
          p.1.card + T.card + 1 := by
        rw [polyToFinD_card hk0 r.1, r.2.2.1]
      rw [indepDropFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · dsimp only [f]; rw [hinv]; exact polyIndep_to_isIndepDrop hk5 r.2.1
      · dsimp only [f]; rw [hcardD, hcardA, hTi.2.2]; omega
      · dsimp only [f]; rw [hcardA]; omega
    have hinj : Set.InjOn f ((indepPolyAllSum (a + 2) false false 0 ×ˢ triangSet b : Finset _) : Set _) := by
      intro x1 h1 x2 h2 heq
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      have r1 := hrec x1.1 h1.1 x1.2 h1.2
      have r2 := hrec x2.1 h2.1 x2.2 h2.2
      have hDfin := congrArg Prod.fst heq
      have hAfin := congrArg Prod.snd heq
      dsimp only [f] at hDfin hAfin
      have hDeq : insert (0, a + 2) (x1.1.1 ∪ shiftRD a x1.2) =
          insert (0, a + 2) (x2.1.1 ∪ shiftRD a x2.2) := by
        ext ⟨u, v⟩; constructor <;> intro huv
        · have hm : (⟨u % k, Nat.mod_lt _ hk0⟩, ⟨v % k, Nat.mod_lt _ hk0⟩) ∈
              polyToFinD hk0 (insert (0, a + 2) (x2.1.1 ∪ shiftRD a x2.2)) :=
            hDfin ▸ Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
          simp only [polyToFinD, Finset.mem_image, Prod.mk.injEq, Fin.ext_iff] at hm
          rcases hm with ⟨⟨u', v'⟩, h', hu, hv⟩
          have a1 := r1.1 (u, v) huv; have a2 := r2.1 (u', v') h'
          dsimp only at a1 a2 hu hv
          rw [Nat.mod_eq_of_lt a1.1, Nat.mod_eq_of_lt a2.1] at hu
          rw [Nat.mod_eq_of_lt a1.2, Nat.mod_eq_of_lt a2.2] at hv
          rwa [← hu, ← hv]
        · have hm : (⟨u % k, Nat.mod_lt _ hk0⟩, ⟨v % k, Nat.mod_lt _ hk0⟩) ∈
              polyToFinD hk0 (insert (0, a + 2) (x1.1.1 ∪ shiftRD a x1.2)) :=
            hDfin.symm ▸ Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
          simp only [polyToFinD, Finset.mem_image, Prod.mk.injEq, Fin.ext_iff] at hm
          rcases hm with ⟨⟨u', v'⟩, h', hu, hv⟩
          have a1 := r2.1 (u, v) huv; have a2 := r1.1 (u', v') h'
          dsimp only at a1 a2 hu hv
          rw [Nat.mod_eq_of_lt a1.1, Nat.mod_eq_of_lt a2.1] at hu
          rw [Nat.mod_eq_of_lt a1.2, Nat.mod_eq_of_lt a2.2] at hv
          rwa [← hu, ← hv]
      have hVfin : polyToFinV hk0 x1.1.2 = polyToFinV hk0 x2.1.2 := by
        ext v; have := Finset.ext_iff.mp hAfin v
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this; tauto
      have hVeq : x1.1.2 = x2.1.2 := by
        ext v; constructor <;> intro hv
        · have hm : (⟨v % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ polyToFinV hk0 x2.1.2 :=
            hVfin ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
          simp only [polyToFinV, Finset.mem_image, Fin.ext_iff] at hm
          rcases hm with ⟨v', hv', hveq⟩
          have a1 := r1.2.1.2.2.1 v hv; have a2 := r2.2.1.2.2.1 v' hv'
          rw [Nat.mod_eq_of_lt (by omega : v < k), Nat.mod_eq_of_lt (by omega : v' < k)] at hveq
          rwa [← hveq]
        · have hm : (⟨v % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ polyToFinV hk0 x1.1.2 :=
            hVfin.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
          simp only [polyToFinV, Finset.mem_image, Fin.ext_iff] at hm
          rcases hm with ⟨v', hv', hveq⟩
          have a1 := r2.2.1.2.2.1 v hv; have a2 := r1.2.1.2.2.1 v' hv'
          rw [Nat.mod_eq_of_lt (by omega : v < k), Nat.mod_eq_of_lt (by omega : v' < k)] at hveq
          rwa [← hveq]
      have hL1 : x1.1.1 = x2.1.1 := by rw [← r1.2.2.2.2.2.1, ← r2.2.2.2.2.2.1, hDeq]
      have hT1 : x1.2 = x2.2 := shiftRD_injective a (by rw [← r1.2.2.2.2.2.2, ← r2.2.2.2.2.2.2, hDeq])
      exact Prod.ext (Prod.ext hL1 hVeq) hT1
    calc (indepPolyAllSum (a + 2) false false 0).card * catalan b
        ≤ (indepPolyAllSum (a + 2) false false 0).card * (triangSet b).card :=
          Nat.mul_le_mul_left _ (catalan_le_triangSet b)
      _ = (indepPolyAllSum (a + 2) false false 0 ×ˢ triangSet b).card := (Finset.card_product _ _).symm
      _ = ((indepPolyAllSum (a + 2) false false 0 ×ˢ triangSet b).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (indepDropFinset k (b + 1) ((a + 2) / 2)).card := Finset.card_le_card hsub

/-! ### Part 4A: Computable Memoized DP (`polyTblRev`) and Linear Perron-Frobenius Boost -/

def polyIdx (M : ℕ) (a b has0 : Bool) (d : ℕ) : ℕ :=
  (if a then 4 * M else 0) + (if b then 2 * M else 0) + (if has0 then M else 0) + d

def polyGet (tbl : List (List ℕ)) (N M L : ℕ) (a b has0 : Bool) (d : ℕ) : ℕ :=
  (tbl.getD (N - L) []).getD (polyIdx M a b has0 d) 0

def polyGetSum (tbl : List (List ℕ)) (N M L : ℕ) (a b : Bool) (d : ℕ) : ℕ :=
  polyGet tbl N M L a b false d + polyGet tbl N M L a b true d

def polyStepVal (D M N L : ℕ) (prev : List (List ℕ)) (a b has0 : Bool) (d : ℕ) : ℕ :=
  if L < 2 then 0
  else if L = 2 then (if has0 = false ∧ d = D then 1 else 0)
  else if has0 = false then
    polyGetSum prev N M (L - 1) false b d +
    (if a = false ∧ d + 1 < M then polyGet prev N M (L - 1) true b true (d + 1) else 0) +
    (if 1 ≤ d then polyGetSum prev N M (L - 1) false b (d - 1) else 0) +
    (if a = false then polyGetSum prev N M (L - 1) true b d else 0)
  else
    (if 1 ≤ d then polyGetSum prev N M (L - 1) a false (d - 1) else 0) +
    (if b = false then polyGetSum prev N M (L - 1) a true d else 0) +
    ((List.range (L - 3)).map fun i =>
      let t := i + 2
      ((List.range M).map fun dL =>
        (if dL ≤ d + D ∧ d + D - dL < M then
          polyGetSum prev N M t a true dL * polyGetSum prev N M (L - t) true b (d + D - dL)
         else 0) +
        (if dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
          polyGetSum prev N M t a false dL * polyGetSum prev N M (L - t) false b (d + D - dL - 1) +
          polyGetSum prev N M t a true dL * polyGetSum prev N M (L - t) true b (d + D - dL - 1)
         else 0) +
        (if dL + 2 ≤ d + D ∧ d + D - dL - 2 < M then
          polyGetSum prev N M t a false dL * polyGetSum prev N M (L - t) false b (d + D - dL - 2)
         else 0)).sum).sum

def polyMakeRow (D M N L : ℕ) (prev : List (List ℕ)) : List ℕ :=
  (List.range (8 * M)).map fun idx =>
    let d := idx % M
    let q := idx / M
    let has0 := q % 2 == 1
    let b := (q / 2) % 2 == 1
    let a := (q / 4) % 2 == 1
    polyStepVal D M N L prev a b has0 d

def polyTblRev (D M : ℕ) : ℕ → List (List ℕ)
  | 0 => [polyMakeRow D M 0 0 []]
  | N + 1 =>
    let prev := polyTblRev D M N
    polyMakeRow D M N (N + 1) prev :: prev

lemma polyGet_cons_lt {row : List ℕ} {prev : List (List ℕ)} {N M L : ℕ} (hL : L ≤ N)
    (a b has0 : Bool) (d : ℕ) :
    polyGet (row :: prev) (N + 1) M L a b has0 d = polyGet prev N M L a b has0 d := by
  simp only [polyGet, show N + 1 - L = (N - L) + 1 by omega, List.getD_cons_succ]

lemma polyGet_cons_eq {D M N : ℕ} (hM : 0 < M) (prev : List (List ℕ))
    (a b has0 : Bool) {d : ℕ} (hd : d < M) :
    polyGet (polyMakeRow D M N (N + 1) prev :: prev) (N + 1) M (N + 1) a b has0 d =
      polyStepVal D M N (N + 1) prev a b has0 d := by
  simp only [polyGet, Nat.sub_self, List.getD_cons_zero, polyMakeRow]
  have hlt : polyIdx M a b has0 d < 8 * M := by
    dsimp only [polyIdx]; cases a <;> cases b <;> cases has0 <;> simp <;> omega
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  have hdec : polyIdx M a b has0 d =
      ((if a then 4 else 0) + (if b then 2 else 0) + (if has0 then 1 else 0)) * M + d := by
    dsimp only [polyIdx]; cases a <;> cases b <;> cases has0 <;> simp <;> ring
  have hmod : polyIdx M a b has0 d % M = d := by
    rw [hdec, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
  have hq : polyIdx M a b has0 d / M =
      (if a then 4 else 0) + (if b then 2 else 0) + (if has0 then 1 else 0) := by
    rw [hdec, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hd, add_zero]
  have ha : ((polyIdx M a b has0 d / M / 4) % 2 == 1) = a := by
    rw [hq]; cases a <;> cases b <;> cases has0 <;> decide
  have hb : ((polyIdx M a b has0 d / M / 2) % 2 == 1) = b := by
    rw [hq]; cases a <;> cases b <;> cases has0 <;> decide
  have hh : ((polyIdx M a b has0 d / M) % 2 == 1) = has0 := by
    rw [hq]; cases a <;> cases b <;> cases has0 <;> decide
  rw [hmod, ha, hb, hh]

lemma list_sum_range_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]

lemma polyStepVal_le_indepPolyAll (D M N : ℕ) (prev : List (List ℕ))
    (hprev : ∀ L' ≤ N, ∀ a' b' has0', ∀ d' < M,
      polyGet prev N M L' a' b' has0' d' ≤ (indepPolyAll L' a' b' has0' ((d' : ℤ) - D)).card)
    (a b has0 : Bool) {d : ℕ} (hd : d < M) :
    polyStepVal D M N (N + 1) prev a b has0 d ≤
      (indepPolyAll (N + 1) a b has0 ((d : ℤ) - D)).card := by
  have hih_sum : ∀ L' ≤ N, ∀ a' b', ∀ d' < M,
      polyGetSum prev N M L' a' b' d' ≤
        (indepPolyAllSum L' a' b' ((d' : ℤ) - D)).card := fun L' hL' a' b' d' hd' => by
    rw [polyGetSum, indepPolyAllSum_card]
    exact Nat.add_le_add (hprev L' hL' a' b' false d' hd') (hprev L' hL' a' b' true d' hd')
  dsimp only [polyStepVal]
  by_cases h2 : N + 1 < 2
  · rw [if_pos h2]; exact Nat.zero_le _
  · rw [if_neg h2]
    by_cases heq2 : N + 1 = 2
    · rw [if_pos heq2]
      split_ifs with hc
      · rw [heq2, hc.1, hc.2, sub_self]; exact indepPolyAll_base a b
      · exact Nat.zero_le _
    · rw [if_neg heq2]
      have hL3 : 3 ≤ N + 1 := by omega
      cases has0
      · simp only [↓reduceIte]
        refine le_trans ?_ (indepPolyAll_P0_step hL3 a b ((d : ℤ) - D))
        have h1 := hih_sum N le_rfl false b d hd
        have h2' : (if a = false ∧ d + 1 < M then polyGet prev N M N true b true (d + 1) else 0) ≤
            (if a = false then (indepPolyAll N true b true ((d : ℤ) - D + 1)).card else 0) := by
          cases a
          · simp only [↓reduceIte, true_and]
            split_ifs with hd1
            · have := hprev N le_rfl true b true (d + 1) hd1
              rwa [show ((d + 1 : ℕ) : ℤ) - D = (d : ℤ) - D + 1 by omega] at this
            · exact Nat.zero_le _
          · simp
        have h3 : (if 1 ≤ d then polyGetSum prev N M N false b (d - 1) else 0) ≤
            (indepPolyAllSum N false b ((d : ℤ) - D - 1)).card := by
          split_ifs with hd1
          · have := hih_sum N le_rfl false b (d - 1) (by omega)
            rwa [show ((d - 1 : ℕ) : ℤ) - D = (d : ℤ) - D - 1 by omega] at this
          · exact Nat.zero_le _
        have h4 : (if a = false then polyGetSum prev N M N true b d else 0) ≤
            (if a = false then (indepPolyAllSum N true b ((d : ℤ) - D)).card else 0) := by
          cases a <;> simp [hih_sum N le_rfl true b d hd]
        simp only [Nat.add_sub_cancel] at *
        omega
      · simp only [Bool.true_eq_false, ↓reduceIte]
        let Rd : Finset ℤ := (Finset.range M).image fun dL : ℕ => (dL : ℤ) - D
        refine le_trans ?_ (indepPolyAll_P1_step hL3 a b ((d : ℤ) - D) Rd)
        simp only [Nat.add_sub_cancel]
        have hE0 : (if 1 ≤ d then polyGetSum prev N M N a false (d - 1) else 0) ≤
            (indepPolyAllSum N a false ((d : ℤ) - D - 1)).card := by
          split_ifs with hd1
          · have := hih_sum N le_rfl a false (d - 1) (by omega)
            rwa [show ((d - 1 : ℕ) : ℤ) - D = (d : ℤ) - D - 1 by omega] at this
          · exact Nat.zero_le _
        have hE1 : (if b = false then polyGetSum prev N M N a true d else 0) ≤
            (if b = false then (indepPolyAllSum N a true ((d : ℤ) - D)).card else 0) := by
          cases b <;> simp [hih_sum N le_rfl a true d hd]
        have hMid : ((List.range (N + 1 - 3)).map fun i =>
            let t := i + 2
            ((List.range M).map fun dL =>
              (if dL ≤ d + D ∧ d + D - dL < M then
                polyGetSum prev N M t a true dL *
                  polyGetSum prev N M (N + 1 - t) true b (d + D - dL)
               else 0) +
              (if dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
                polyGetSum prev N M t a false dL *
                  polyGetSum prev N M (N + 1 - t) false b (d + D - dL - 1) +
                polyGetSum prev N M t a true dL *
                  polyGetSum prev N M (N + 1 - t) true b (d + D - dL - 1)
               else 0) +
              (if dL + 2 ≤ d + D ∧ d + D - dL - 2 < M then
                polyGetSum prev N M t a false dL *
                  polyGetSum prev N M (N + 1 - t) false b (d + D - dL - 2)
               else 0)).sum).sum ≤
            ∑ t ∈ Finset.Icc 2 (N + 1 - 2), ∑ dL ∈ Rd,
              ((indepPolyAllSum t a true dL).card *
                  (indepPolyAllSum (N + 1 - t) true b ((d : ℤ) - D - dL)).card +
               (indepPolyAllSum t a false dL).card *
                  (indepPolyAllSum (N + 1 - t) false b ((d : ℤ) - D - dL - 1)).card +
               (indepPolyAllSum t a true dL).card *
                  (indepPolyAllSum (N + 1 - t) true b ((d : ℤ) - D - dL - 1)).card +
               (indepPolyAllSum t a false dL).card *
                  (indepPolyAllSum (N + 1 - t) false b ((d : ℤ) - D - dL - 2)).card) := by
          rw [list_sum_range_eq_finset_sum]
          have hIcc : Finset.Icc 2 (N + 1 - 2) = (Finset.range (N + 1 - 3)).image (· + 2) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨x - 2, by omega, by omega⟩
            · rintro ⟨i, hi, rfl⟩; omega
          rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [list_sum_range_eq_finset_sum, Finset.sum_image (fun _ _ _ _ h => by omega)]
          refine Finset.sum_le_sum fun dL hdL => ?_
          rw [Finset.mem_range] at hdL
          have htN : i + 2 ≤ N := by omega
          have hRtN : N + 1 - (i + 2) ≤ N := by omega
          have ht1 : (if dL ≤ d + D ∧ d + D - dL < M then
              polyGetSum prev N M (i + 2) a true dL *
                polyGetSum prev N M (N + 1 - (i + 2)) true b (d + D - dL)
              else 0) ≤
              (indepPolyAllSum (i + 2) a true ((dL : ℤ) - D)).card *
                (indepPolyAllSum (N + 1 - (i + 2)) true b ((d : ℤ) - D - ((dL : ℤ) - D))).card := by
            split_ifs with hc
            · have hR := hih_sum (N + 1 - (i + 2)) hRtN true b (d + D - dL) hc.2
              rw [show ((d + D - dL : ℕ) : ℤ) - D = (d : ℤ) - D - ((dL : ℤ) - D) by omega] at hR
              exact Nat.mul_le_mul (hih_sum (i + 2) htN a true dL hdL) hR
            · exact Nat.zero_le _
          have ht2 : (if dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
              polyGetSum prev N M (i + 2) a false dL *
                polyGetSum prev N M (N + 1 - (i + 2)) false b (d + D - dL - 1) +
              polyGetSum prev N M (i + 2) a true dL *
                polyGetSum prev N M (N + 1 - (i + 2)) true b (d + D - dL - 1)
              else 0) ≤
              (indepPolyAllSum (i + 2) a false ((dL : ℤ) - D)).card *
                (indepPolyAllSum (N + 1 - (i + 2)) false b ((d : ℤ) - D - ((dL : ℤ) - D) - 1)).card +
              (indepPolyAllSum (i + 2) a true ((dL : ℤ) - D)).card *
                (indepPolyAllSum (N + 1 - (i + 2)) true b ((d : ℤ) - D - ((dL : ℤ) - D) - 1)).card := by
            split_ifs with hc
            · have hRf := hih_sum (N + 1 - (i + 2)) hRtN false b (d + D - dL - 1) hc.2
              have hRt := hih_sum (N + 1 - (i + 2)) hRtN true b (d + D - dL - 1) hc.2
              have hdeq : ((d + D - dL - 1 : ℕ) : ℤ) - D = (d : ℤ) - D - ((dL : ℤ) - D) - 1 := by omega
              rw [hdeq] at hRf hRt
              exact Nat.add_le_add
                (Nat.mul_le_mul (hih_sum (i + 2) htN a false dL hdL) hRf)
                (Nat.mul_le_mul (hih_sum (i + 2) htN a true dL hdL) hRt)
            · exact Nat.zero_le _
          have ht3 : (if dL + 2 ≤ d + D ∧ d + D - dL - 2 < M then
              polyGetSum prev N M (i + 2) a false dL *
                polyGetSum prev N M (N + 1 - (i + 2)) false b (d + D - dL - 2)
              else 0) ≤
              (indepPolyAllSum (i + 2) a false ((dL : ℤ) - D)).card *
                (indepPolyAllSum (N + 1 - (i + 2)) false b ((d : ℤ) - D - ((dL : ℤ) - D) - 2)).card := by
            split_ifs with hc
            · have hRf := hih_sum (N + 1 - (i + 2)) hRtN false b (d + D - dL - 2) hc.2
              rw [show ((d + D - dL - 2 : ℕ) : ℤ) - D = (d : ℤ) - D - ((dL : ℤ) - D) - 2 by omega] at hRf
              exact Nat.mul_le_mul (hih_sum (i + 2) htN a false dL hdL) hRf
            · exact Nat.zero_le _
          omega
        exact Nat.add_le_add (Nat.add_le_add hE0 hE1) hMid

lemma polyTblRev_le_indepPolyAll (D M : ℕ) (hM : 0 < M) :
    ∀ N L, L ≤ N → ∀ a b has0, ∀ d < M,
      polyGet (polyTblRev D M N) N M L a b has0 d ≤
        (indepPolyAll L a b has0 ((d : ℤ) - D)).card := by
  intro N
  induction N with
  | zero =>
    intro L hL a b has0 d hd
    have hL0 : L = 0 := by omega
    subst hL0
    simp only [polyTblRev, polyGet, Nat.sub_self, List.getD_cons_zero, polyMakeRow]
    have hlt : polyIdx M a b has0 d < 8 * M := by
      dsimp only [polyIdx]; cases a <;> cases b <;> cases has0 <;> simp <;> omega
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    simp [polyStepVal]
  | succ N ih =>
    intro L hL a b has0 d hd
    rcases lt_or_eq_of_le hL with hlt | rfl
    · rw [polyTblRev, polyGet_cons_lt (by omega)]
      exact ih L (by omega) a b has0 d hd
    · rw [polyTblRev, polyGet_cons_eq hM _ a b has0 hd]
      exact polyStepVal_le_indepPolyAll D M N (polyTblRev D M N) ih a b has0 hd

/-! ### Part 4B: Linear Perron-Frobenius Boost (K = 13, R = 17 / 4) and Asymptotic Cases -/

def pfW0 (a b : Bool) (d : ℕ) : ℕ :=
  match a, b, d with
  | false, false, 0 => 488  | false, false, 1 => 5398 | false, false, 2 => 15156
  | false, true,  0 => 170  | false, true,  1 => 2181 | false, true,  2 => 6568
  | true,  false, 0 => 150  | true,  false, 1 => 2050 | true,  false, 2 => 10216
  | true,  true,  0 => 50   | true,  true,  1 => 796  | true,  true,  2 => 4447
  | _,     _,     _ => 0

def pfW1 (a b : Bool) (d : ℕ) : ℕ :=
  match a, b, d with
  | false, false, 0 => 161  | false, false, 1 => 2850 | false, false, 2 => 20940
  | false, true,  0 => 46   | false, true,  1 => 1058 | false, true,  2 => 9493
  | true,  false, 0 => 61   | true,  false, 1 => 1258 | true,  false, 2 => 11226
  | true,  true,  0 => 18   | true,  true,  1 => 453  | true,  true,  2 => 4764
  | _,     _,     _ => 0

def pfW (a b : Bool) (d : ℕ) : ℕ := pfW0 a b d + pfW1 a b d

def tblPF26 : List (List ℕ) := polyTblRev 1 3 26
def tblPF13 : List (List ℕ) := polyTblRev 1 3 13

lemma pf_base_check :
    ∀ L ∈ Finset.Icc 14 26, ∀ a b : Bool, ∀ d : Fin 3,
      pfW0 a b d.1 * 17 ^ L ≤ 945218 * polyGet tblPF26 26 3 L a b false d.1 * 4 ^ L ∧
      pfW1 a b d.1 * 17 ^ L ≤ 945218 * polyGet tblPF26 26 3 L a b true d.1 * 4 ^ L := by
  decide

lemma pf_step0_check :
    ∀ a b : Bool, ∀ d : Fin 3,
      pfW0 a b d.1 * 17 ≤
      (pfW false b d.1 +
       (if a = false ∧ d.1 + 1 < 3 then pfW1 true b (d.1 + 1) else 0) +
       (if 1 ≤ d.1 then pfW false b (d.1 - 1) else 0) +
       (if a = false then pfW true b d.1 else 0)) * 4 := by
  decide

def pfStep1Term (a b : Bool) (d t dL : ℕ) : ℕ :=
  let PL0 := polyGetSum tblPF13 13 3 t a false dL
  let PL1 := polyGetSum tblPF13 13 3 t a true dL
  let PR0 := polyGetSum tblPF13 13 3 t false b dL
  let PR1 := polyGetSum tblPF13 13 3 t true b dL
  (if dL ≤ d + 1 ∧ d + 1 - dL < 3 then
      PL1 * pfW true b (d + 1 - dL) + pfW a true (d + 1 - dL) * PR1
   else 0) +
  (if dL ≤ d ∧ d - dL < 3 then
      PL0 * pfW false b (d - dL) + PL1 * pfW true b (d - dL) +
      pfW a false (d - dL) * PR0 + pfW a true (d - dL) * PR1
   else 0) +
  (if dL + 1 ≤ d ∧ d - dL - 1 < 3 then
      PL0 * pfW false b (d - dL - 1) + pfW a false (d - dL - 1) * PR0
   else 0)

lemma pf_step1_check :
    ∀ a b : Bool, ∀ d : Fin 3,
      pfW1 a b d.1 * 17 ^ 13 ≤
      ((if 1 ≤ d.1 then pfW a false (d.1 - 1) else 0) +
       (if b = false then pfW a true d.1 else 0)) * (4 * 17 ^ 12) +
      ∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
        ∑ dL ∈ Finset.range 3, pfStep1Term a b d.1 t dL := by
  decide

lemma pf_R_part_helper (L t d : ℕ) (a b : Bool) (hd : d < 3)
    (ht1 : 2 ≤ t) (ht2 : t ≤ 13) (hL : 26 < L)
    (hsmall : ∀ a' b', ∀ d' < 3, polyGetSum tblPF13 13 3 t a' b' d' ≤ (indepPolyAllSum t a' b' ((d' : ℤ) - 1)).card)
    (hih : ∀ a' b', ∀ d' < 3, pfW a' b' d' * 17 ^ (L - t) ≤ 945218 * (indepPolyAllSum (L - t) a' b' ((d' : ℤ) - 1)).card * 4 ^ (L - t)) :
    ∑ dL ∈ Finset.range 3,
      ((if dL ≤ d + 1 ∧ d + 1 - dL < 3 then
          pfW a true (d + 1 - dL) * polyGetSum tblPF13 13 3 t true b dL else 0) +
       (if dL ≤ d ∧ d - dL < 3 then
          pfW a false (d - dL) * polyGetSum tblPF13 13 3 t false b dL +
          pfW a true (d - dL) * polyGetSum tblPF13 13 3 t true b dL else 0) +
       (if dL + 1 ≤ d ∧ d - dL - 1 < 3 then
          pfW a false (d - dL - 1) * polyGetSum tblPF13 13 3 t false b dL else 0)) * 17 ^ (L - t) ≤
    945218 * (∑ dR ∈ Finset.range 3,
      ((indepPolyAllSum (L - t) a true ((dR : ℤ) - 1)).card *
          (indepPolyAllSum t true b ((d : ℤ) - 1 - ((dR : ℤ) - 1))).card +
       (indepPolyAllSum (L - t) a false ((dR : ℤ) - 1)).card *
          (indepPolyAllSum t false b ((d : ℤ) - 1 - ((dR : ℤ) - 1) - 1)).card +
       (indepPolyAllSum (L - t) a true ((dR : ℤ) - 1)).card *
          (indepPolyAllSum t true b ((d : ℤ) - 1 - ((dR : ℤ) - 1) - 1)).card +
       (indepPolyAllSum (L - t) a false ((dR : ℤ) - 1)).card *
          (indepPolyAllSum t false b ((d : ℤ) - 1 - ((dR : ℤ) - 1) - 2)).card)) * 4 ^ (L - t) := by
  have hmul : ∀ (a' b' : Bool) (d1 d2 : ℕ), d1 < 3 → d2 < 3 →
      pfW a a' d1 * polyGetSum tblPF13 13 3 t b' b d2 * 17 ^ (L - t) ≤
      945218 * ((indepPolyAllSum (L - t) a a' ((d1 : ℤ) - 1)).card *
        (indepPolyAllSum t b' b ((d2 : ℤ) - 1)).card) * 4 ^ (L - t) := by
    intro a' b' d1 d2 h1 h2
    have hA := hih a a' d1 h1
    have hB := hsmall b' b d2 h2
    have := Nat.mul_le_mul hA hB; linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  interval_cases d <;> norm_num
  · have h1 := hmul true true 1 0 (by omega) (by omega)
    have h2 := hmul true true 0 1 (by omega) (by omega)
    have h3 := hmul false false 0 0 (by omega) (by omega)
    have h4 := hmul true true 0 0 (by omega) (by omega)
    norm_num at h1 h2 h3 h4; simp only [mul_add, add_mul]; omega
  · have h1 := hmul true true 2 0 (by omega) (by omega)
    have h2 := hmul true true 1 1 (by omega) (by omega)
    have h3 := hmul true true 0 2 (by omega) (by omega)
    have h4 := hmul false false 1 0 (by omega) (by omega)
    have h5 := hmul true true 1 0 (by omega) (by omega)
    have h6 := hmul false false 0 1 (by omega) (by omega)
    have h7 := hmul true true 0 1 (by omega) (by omega)
    have h8 := hmul false false 0 0 (by omega) (by omega)
    norm_num at h1 h2 h3 h4 h5 h6 h7 h8; simp only [mul_add, add_mul]; omega
  · have h1 := hmul true true 2 1 (by omega) (by omega)
    have h2 := hmul true true 1 2 (by omega) (by omega)
    have h3 := hmul false false 2 0 (by omega) (by omega)
    have h4 := hmul true true 2 0 (by omega) (by omega)
    have h5 := hmul false false 1 1 (by omega) (by omega)
    have h6 := hmul true true 1 1 (by omega) (by omega)
    have h7 := hmul false false 0 2 (by omega) (by omega)
    have h8 := hmul true true 0 2 (by omega) (by omega)
    have h9 := hmul false false 1 0 (by omega) (by omega)
    have h10 := hmul false false 0 1 (by omega) (by omega)
    norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; simp only [mul_add, add_mul]; omega

lemma pf_linear_boost :
    ∀ L, 14 ≤ L → ∀ a b : Bool, ∀ d < 3,
      pfW0 a b d * 17 ^ L ≤ 945218 * (indepPolyAll L a b false ((d : ℤ) - 1)).card * 4 ^ L ∧
      pfW1 a b d * 17 ^ L ≤ 945218 * (indepPolyAll L a b true ((d : ℤ) - 1)).card * 4 ^ L := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL a b d hd
    rcases le_or_gt L 26 with hle26 | hgt26
    · have hchk := pf_base_check L (Finset.mem_Icc.mpr ⟨hL, hle26⟩) a b ⟨d, hd⟩
      have h0 := polyTblRev_le_indepPolyAll 1 3 (by omega) 26 L hle26 a b false d hd
      have h1 := polyTblRev_le_indepPolyAll 1 3 (by omega) 26 L hle26 a b true d hd
      constructor
      · exact le_trans hchk.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h0))
      · exact le_trans hchk.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
    · have hih_sum : ∀ L', 14 ≤ L' → L' < L → ∀ a' b', ∀ d' < 3,
          pfW a' b' d' * 17 ^ L' ≤ 945218 * (indepPolyAllSum L' a' b' ((d' : ℤ) - 1)).card * 4 ^ L' := by
        intro L' h1 h2 a' b' d' hd'
        have ⟨h0, h1'⟩ := ih L' h2 h1 a' b' d' hd'
        rw [pfW, indepPolyAllSum_card]; linarith
      constructor
      · -- has0 = false
        have hstep := indepPolyAll_P0_step (L := L) (by omega) a b ((d : ℤ) - 1)
        have hmul := Nat.mul_le_mul_right (4 ^ L) (Nat.mul_le_mul_left 945218 hstep)
        have h4pow : 4 ^ L = 4 ^ (L - 1) * 4 := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
        have h17pow : 17 ^ L = 17 ^ (L - 1) * 17 := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
        have hc0 := hih_sum (L - 1) (by omega) (by omega) false b d hd
        have hc1 : (if a = false ∧ d + 1 < 3 then pfW1 true b (d + 1) else 0) * 17 ^ (L - 1) ≤
            945218 * (if a = false then (indepPolyAll (L - 1) true b true ((d : ℤ) - 1 + 1)).card else 0) * 4 ^ (L - 1) := by
          cases a
          · simp only [↓reduceIte, true_and]
            split_ifs with hd1
            · have := (ih (L - 1) (by omega) (by omega) true b (d + 1) hd1).2
              rwa [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 1 + 1 by omega] at this
            · simp
          · simp
        have hc2 : (if 1 ≤ d then pfW false b (d - 1) else 0) * 17 ^ (L - 1) ≤
            945218 * (indepPolyAllSum (L - 1) false b ((d : ℤ) - 1 - 1)).card * 4 ^ (L - 1) := by
          split_ifs with hd1
          · have := hih_sum (L - 1) (by omega) (by omega) false b (d - 1) (by omega)
            rwa [show ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 1 - 1 by omega] at this
          · simp
        have hc3 : (if a = false then pfW true b d else 0) * 17 ^ (L - 1) ≤
            945218 * (if a = false then (indepPolyAllSum (L - 1) true b ((d : ℤ) - 1)).card else 0) * 4 ^ (L - 1) := by
          cases a <;> simp [hih_sum (L - 1) (by omega) (by omega) true b d hd]
        have hchk := pf_step0_check a b ⟨d, hd⟩
        have hchk' := Nat.mul_le_mul_right (17 ^ (L - 1)) hchk
        calc pfW0 a b d * 17 ^ L
            = pfW0 a b d * 17 * 17 ^ (L - 1) := by rw [h17pow]; ring
          _ ≤ (pfW false b d +
               (if a = false ∧ d + 1 < 3 then pfW1 true b (d + 1) else 0) +
               (if 1 ≤ d then pfW false b (d - 1) else 0) +
               (if a = false then pfW true b d else 0)) * 4 * 17 ^ (L - 1) := hchk'
          _ = (pfW false b d * 17 ^ (L - 1) +
               (if a = false ∧ d + 1 < 3 then pfW1 true b (d + 1) else 0) * 17 ^ (L - 1) +
               (if 1 ≤ d then pfW false b (d - 1) else 0) * 17 ^ (L - 1) +
               (if a = false then pfW true b d else 0) * 17 ^ (L - 1)) * 4 := by ring
          _ ≤ (945218 * (indepPolyAllSum (L - 1) false b ((d : ℤ) - 1)).card * 4 ^ (L - 1) +
               945218 * (if a = false then (indepPolyAll (L - 1) true b true ((d : ℤ) - 1 + 1)).card else 0) * 4 ^ (L - 1) +
               945218 * (indepPolyAllSum (L - 1) false b ((d : ℤ) - 1 - 1)).card * 4 ^ (L - 1) +
               945218 * (if a = false then (indepPolyAllSum (L - 1) true b ((d : ℤ) - 1)).card else 0) * 4 ^ (L - 1)) * 4 := by
                gcongr
          _ = 945218 * ((indepPolyAllSum (L - 1) false b ((d : ℤ) - 1)).card +
               (if a = false then (indepPolyAll (L - 1) true b true ((d : ℤ) - 1 + 1)).card else 0) +
               (indepPolyAllSum (L - 1) false b ((d : ℤ) - 1 - 1)).card +
               (if a = false then (indepPolyAllSum (L - 1) true b ((d : ℤ) - 1)).card else 0)) * 4 ^ L := by
                rw [h4pow]; ring
          _ ≤ 945218 * (indepPolyAll L a b false ((d : ℤ) - 1)).card * 4 ^ L := hmul
      · -- has0 = true
        let Rd : Finset ℤ := (Finset.range 3).image fun dL : ℕ => (dL : ℤ) - 1
        have hstep := indepPolyAll_P1_step (L := L) (by omega) a b ((d : ℤ) - 1) Rd
        have h17pow : 17 ^ L = 17 ^ 13 * 17 ^ (L - 13) := by
          rw [← pow_add, show 13 + (L - 13) = L by omega]
        -- Helper for small side (t <= 13)
        have hsmall : ∀ t ≤ 13, ∀ a' b', ∀ d' < 3,
            polyGetSum tblPF13 13 3 t a' b' d' ≤ (indepPolyAllSum t a' b' ((d' : ℤ) - 1)).card := by
          intro t ht a' b' d' hd'
          rw [polyGetSum, indepPolyAllSum_card]
          exact Nat.add_le_add
            (polyTblRev_le_indepPolyAll 1 3 (by omega) 13 t ht a' b' false d' hd')
            (polyTblRev_le_indepPolyAll 1 3 (by omega) 13 t ht a' b' true d' hd')
        -- Split Icc 2 (L - 2) into disjoint Icc 2 13 and Icc (L - 13) (L - 2)
        have hdisj : Disjoint (Finset.Icc 2 13) (Finset.Icc (L - 13) (L - 2)) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          rw [Finset.mem_Icc] at h1 h2; omega
        have hsub : Finset.Icc 2 13 ∪ Finset.Icc (L - 13) (L - 2) ⊆ Finset.Icc 2 (L - 2) := by
          intro t ht; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at ht
          rw [Finset.mem_Icc]; omega
        -- Bound the convolution sum at a fixed t in Icc 2 13 (combining t and L - t)
        let fTerm (t : ℕ) : ℕ := ∑ dL ∈ Rd,
          ((indepPolyAllSum t a true dL).card * (indepPolyAllSum (L - t) true b ((d : ℤ) - 1 - dL)).card +
           (indepPolyAllSum t a false dL).card * (indepPolyAllSum (L - t) false b ((d : ℤ) - 1 - dL - 1)).card +
           (indepPolyAllSum t a true dL).card * (indepPolyAllSum (L - t) true b ((d : ℤ) - 1 - dL - 1)).card +
           (indepPolyAllSum t a false dL).card * (indepPolyAllSum (L - t) false b ((d : ℤ) - 1 - dL - 2)).card)
        have hsum_sub : ∑ t ∈ Finset.Icc 2 13, (fTerm t + fTerm (L - t)) ≤
            ∑ t ∈ Finset.Icc 2 (L - 2), fTerm t := by
          have h1 := Finset.sum_le_sum_of_subset hsub (f := fTerm)
          rw [Finset.sum_union hdisj] at h1
          have hbij : ∑ t ∈ Finset.Icc (L - 13) (L - 2), fTerm t =
              ∑ t ∈ Finset.Icc 2 13, fTerm (L - t) := by
            refine Finset.sum_bij (fun t _ => L - t) ?_ ?_ ?_ ?_
            · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
            · intro t1 h1 t2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
            · intro s hs; rw [Finset.mem_Icc] at hs
              exact ⟨L - s, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro t ht; rw [Finset.mem_Icc] at ht; congr 1; omega
          rw [hbij, ← Finset.sum_add_distrib] at h1
          exact h1
        -- Bound each t in Icc 2 13
        have ht_bound : ∀ t ∈ Finset.Icc 2 13,
            (4 ^ t * 17 ^ (13 - t)) * (∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL) * 17 ^ (L - 13) ≤
            945218 * (fTerm t + fTerm (L - t)) * 4 ^ L := by
          intro t ht
          rw [Finset.mem_Icc] at ht
          have h17t : 17 ^ (13 - t) * 17 ^ (L - 13) = 17 ^ (L - t) := by
            rw [← pow_add, show 13 - t + (L - 13) = L - t by omega]
          have h4t : 4 ^ L = 4 ^ (L - t) * 4 ^ t := by
            rw [← pow_add, show L - t + t = L by omega]
          have hLHS : (4 ^ t * 17 ^ (13 - t)) * (∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL) * 17 ^ (L - 13) =
              (∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL * 17 ^ (L - t)) * 4 ^ t := by
            calc (4 ^ t * 17 ^ (13 - t)) * (∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL) * 17 ^ (L - 13)
                = (∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL) * (17 ^ (13 - t) * 17 ^ (L - 13)) * 4 ^ t := by ring
              _ = (∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL * 17 ^ (L - t)) * 4 ^ t := by
                    rw [h17t, Finset.sum_mul]
          rw [hLHS, h4t]
          have hRHS : 945218 * (fTerm t + fTerm (L - t)) * (4 ^ (L - t) * 4 ^ t) =
              (945218 * fTerm t * 4 ^ (L - t) + 945218 * fTerm (L - t) * 4 ^ (L - t)) * 4 ^ t := by ring
          rw [hRHS]
          refine Nat.mul_le_mul_right (4 ^ t) ?_
          -- Express fTerm t and fTerm (L - t) as sums over range 3
          have hf1 : fTerm t = ∑ dL ∈ Finset.range 3,
              ((indepPolyAllSum t a true ((dL : ℤ) - 1)).card *
                  (indepPolyAllSum (L - t) true b ((d : ℤ) - 1 - ((dL : ℤ) - 1))).card +
               (indepPolyAllSum t a false ((dL : ℤ) - 1)).card *
                  (indepPolyAllSum (L - t) false b ((d : ℤ) - 1 - ((dL : ℤ) - 1) - 1)).card +
               (indepPolyAllSum t a true ((dL : ℤ) - 1)).card *
                  (indepPolyAllSum (L - t) true b ((d : ℤ) - 1 - ((dL : ℤ) - 1) - 1)).card +
               (indepPolyAllSum t a false ((dL : ℤ) - 1)).card *
                  (indepPolyAllSum (L - t) false b ((d : ℤ) - 1 - ((dL : ℤ) - 1) - 2)).card) := by
            dsimp only [fTerm, Rd]
            exact Finset.sum_image (fun _ _ _ _ h => by omega)
          have hf2 : fTerm (L - t) = ∑ dR ∈ Finset.range 3,
              ((indepPolyAllSum (L - t) a true ((dR : ℤ) - 1)).card *
                  (indepPolyAllSum t true b ((d : ℤ) - 1 - ((dR : ℤ) - 1))).card +
               (indepPolyAllSum (L - t) a false ((dR : ℤ) - 1)).card *
                  (indepPolyAllSum t false b ((d : ℤ) - 1 - ((dR : ℤ) - 1) - 1)).card +
               (indepPolyAllSum (L - t) a true ((dR : ℤ) - 1)).card *
                  (indepPolyAllSum t true b ((d : ℤ) - 1 - ((dR : ℤ) - 1) - 1)).card +
               (indepPolyAllSum (L - t) a false ((dR : ℤ) - 1)).card *
                  (indepPolyAllSum t false b ((d : ℤ) - 1 - ((dR : ℤ) - 1) - 2)).card) := by
            dsimp only [fTerm, Rd]
            rw [show L - (L - t) = t by omega]
            exact Finset.sum_image (fun _ _ _ _ h => by omega)
          -- Split pfStep1Term into L-part (matching fTerm t) and R-part (matching fTerm (L - t))
          -- Notice in pfStep1Term, dL indexes the SMALL side (t)!
          -- For the R-part, the small side is the RIGHT factor (t), so dR_small = dL, and the large side (L - t) has dL_large = d + 1 - dL (shift 0), d - dL (shift 1), d - dL - 1 (shift 2)!
          have hL_part : ∑ dL ∈ Finset.range 3,
              ((if dL ≤ d + 1 ∧ d + 1 - dL < 3 then
                  polyGetSum tblPF13 13 3 t a true dL * pfW true b (d + 1 - dL) else 0) +
               (if dL ≤ d ∧ d - dL < 3 then
                  polyGetSum tblPF13 13 3 t a false dL * pfW false b (d - dL) +
                  polyGetSum tblPF13 13 3 t a true dL * pfW true b (d - dL) else 0) +
               (if dL + 1 ≤ d ∧ d - dL - 1 < 3 then
                  polyGetSum tblPF13 13 3 t a false dL * pfW false b (d - dL - 1) else 0)) * 17 ^ (L - t) ≤
              945218 * fTerm t * 4 ^ (L - t) := by
            rw [hf1, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_le_sum fun dL hdL => ?_
            rw [Finset.mem_range] at hdL
            have h1 : (if dL ≤ d + 1 ∧ d + 1 - dL < 3 then
                polyGetSum tblPF13 13 3 t a true dL * pfW true b (d + 1 - dL) else 0) * 17 ^ (L - t) ≤
                945218 * ((indepPolyAllSum t a true ((dL : ℤ) - 1)).card *
                  (indepPolyAllSum (L - t) true b ((d : ℤ) - 1 - ((dL : ℤ) - 1))).card) * 4 ^ (L - t) := by
              split_ifs with hc
              · have hA := hsmall t ht.2 a true dL hdL
                have hB := hih_sum (L - t) (by omega) (by omega) true b (d + 1 - dL) hc.2
                rw [show ((d + 1 - dL : ℕ) : ℤ) - 1 = (d : ℤ) - 1 - ((dL : ℤ) - 1) by omega] at hB
                have := Nat.mul_le_mul hA hB; linarith
              · simp
            have h2 : (if dL ≤ d ∧ d - dL < 3 then
                polyGetSum tblPF13 13 3 t a false dL * pfW false b (d - dL) +
                polyGetSum tblPF13 13 3 t a true dL * pfW true b (d - dL) else 0) * 17 ^ (L - t) ≤
                945218 * ((indepPolyAllSum t a false ((dL : ℤ) - 1)).card *
                  (indepPolyAllSum (L - t) false b ((d : ℤ) - 1 - ((dL : ℤ) - 1) - 1)).card +
                (indepPolyAllSum t a true ((dL : ℤ) - 1)).card *
                  (indepPolyAllSum (L - t) true b ((d : ℤ) - 1 - ((dL : ℤ) - 1) - 1)).card) * 4 ^ (L - t) := by
              split_ifs with hc
              · have hA0 := hsmall t ht.2 a false dL hdL
                have hA1 := hsmall t ht.2 a true dL hdL
                have hB0 := hih_sum (L - t) (by omega) (by omega) false b (d - dL) hc.2
                have hB1 := hih_sum (L - t) (by omega) (by omega) true b (d - dL) hc.2
                have hdeq : ((d - dL : ℕ) : ℤ) - 1 = (d : ℤ) - 1 - ((dL : ℤ) - 1) - 1 := by omega
                rw [hdeq] at hB0 hB1
                have := Nat.mul_le_mul hA0 hB0
                have := Nat.mul_le_mul hA1 hB1
                linarith
              · simp
            have h3 : (if dL + 1 ≤ d ∧ d - dL - 1 < 3 then
                polyGetSum tblPF13 13 3 t a false dL * pfW false b (d - dL - 1) else 0) * 17 ^ (L - t) ≤
                945218 * ((indepPolyAllSum t a false ((dL : ℤ) - 1)).card *
                  (indepPolyAllSum (L - t) false b ((d : ℤ) - 1 - ((dL : ℤ) - 1) - 2)).card) * 4 ^ (L - t) := by
              split_ifs with hc
              · have hA := hsmall t ht.2 a false dL hdL
                have hB := hih_sum (L - t) (by omega) (by omega) false b (d - dL - 1) hc.2
                rw [show ((d - dL - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 1 - ((dL : ℤ) - 1) - 2 by omega] at hB
                have := Nat.mul_le_mul hA hB; linarith
              · simp
            linarith
          have hR_part : ∑ dL ∈ Finset.range 3,
              ((if dL ≤ d + 1 ∧ d + 1 - dL < 3 then
                  pfW a true (d + 1 - dL) * polyGetSum tblPF13 13 3 t true b dL else 0) +
               (if dL ≤ d ∧ d - dL < 3 then
                  pfW a false (d - dL) * polyGetSum tblPF13 13 3 t false b dL +
                  pfW a true (d - dL) * polyGetSum tblPF13 13 3 t true b dL else 0) +
               (if dL + 1 ≤ d ∧ d - dL - 1 < 3 then
                  pfW a false (d - dL - 1) * polyGetSum tblPF13 13 3 t false b dL else 0)) * 17 ^ (L - t) ≤
              945218 * fTerm (L - t) * 4 ^ (L - t) := by
            rw [hf2]
            exact pf_R_part_helper L t d a b hd ht.1 ht.2 hgt26 (hsmall t ht.2)
              (hih_sum (L - t) (by omega) (by omega))
          have hsplit : ∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL * 17 ^ (L - t) =
              (∑ dL ∈ Finset.range 3,
                ((if dL ≤ d + 1 ∧ d + 1 - dL < 3 then
                    polyGetSum tblPF13 13 3 t a true dL * pfW true b (d + 1 - dL) else 0) +
                 (if dL ≤ d ∧ d - dL < 3 then
                    polyGetSum tblPF13 13 3 t a false dL * pfW false b (d - dL) +
                    polyGetSum tblPF13 13 3 t a true dL * pfW true b (d - dL) else 0) +
                 (if dL + 1 ≤ d ∧ d - dL - 1 < 3 then
                    polyGetSum tblPF13 13 3 t a false dL * pfW false b (d - dL - 1) else 0)) * 17 ^ (L - t)) +
              (∑ dL ∈ Finset.range 3,
                ((if dL ≤ d + 1 ∧ d + 1 - dL < 3 then
                    pfW a true (d + 1 - dL) * polyGetSum tblPF13 13 3 t true b dL else 0) +
                 (if dL ≤ d ∧ d - dL < 3 then
                    pfW a false (d - dL) * polyGetSum tblPF13 13 3 t false b dL +
                    pfW a true (d - dL) * polyGetSum tblPF13 13 3 t true b dL else 0) +
                 (if dL + 1 ≤ d ∧ d - dL - 1 < 3 then
                    pfW a false (d - dL - 1) * polyGetSum tblPF13 13 3 t false b dL else 0)) * 17 ^ (L - t)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun dL _ => ?_
            dsimp only [pfStep1Term]
            by_cases c1 : dL ≤ d + 1 ∧ d + 1 - dL < 3 <;>
            by_cases c2 : dL ≤ d ∧ d - dL < 3 <;>
            by_cases c3 : dL + 1 ≤ d ∧ d - dL - 1 < 3 <;>
            simp only [c1, c2, c3, ↓reduceIte, and_self] <;> ring
          rw [hsplit]; exact Nat.add_le_add hL_part hR_part
        -- Finally combine E0, E1, and the sum over t in Icc 2 13!
        have hE0 : (if 1 ≤ d then pfW a false (d - 1) else 0) * (4 * 17 ^ 12) * 17 ^ (L - 13) ≤
            945218 * (indepPolyAllSum (L - 1) a false ((d : ℤ) - 1 - 1)).card * 4 ^ L := by
          split_ifs with hd1
          · have h1 := hih_sum (L - 1) (by omega) (by omega) a false (d - 1) (by omega)
            rw [show ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 1 - 1 by omega] at h1
            have h17' : 17 ^ 12 * 17 ^ (L - 13) = 17 ^ (L - 1) := by
              rw [← pow_add, show 12 + (L - 13) = L - 1 by omega]
            have h4' : 4 ^ L = 4 ^ (L - 1) * 4 := by
              conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
            calc pfW a false (d - 1) * (4 * 17 ^ 12) * 17 ^ (L - 13)
                = pfW a false (d - 1) * 17 ^ (L - 1) * 4 := by rw [← h17']; ring
              _ ≤ 945218 * (indepPolyAllSum (L - 1) a false ((d : ℤ) - 1 - 1)).card * 4 ^ (L - 1) * 4 :=
                  Nat.mul_le_mul_right 4 h1
              _ = 945218 * (indepPolyAllSum (L - 1) a false ((d : ℤ) - 1 - 1)).card * 4 ^ L := by
                  rw [h4']; ring
          · simp
        have hE1 : (if b = false then pfW a true d else 0) * (4 * 17 ^ 12) * 17 ^ (L - 13) ≤
            945218 * (if b = false then (indepPolyAllSum (L - 1) a true ((d : ℤ) - 1)).card else 0) * 4 ^ L := by
          cases b
          · simp only [↓reduceIte]
            have h1 := hih_sum (L - 1) (by omega) (by omega) a true d hd
            have h17' : 17 ^ 12 * 17 ^ (L - 13) = 17 ^ (L - 1) := by
              rw [← pow_add, show 12 + (L - 13) = L - 1 by omega]
            have h4' : 4 ^ L = 4 ^ (L - 1) * 4 := by
              conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
            calc pfW a true d * (4 * 17 ^ 12) * 17 ^ (L - 13)
                = pfW a true d * 17 ^ (L - 1) * 4 := by rw [← h17']; ring
              _ ≤ 945218 * (indepPolyAllSum (L - 1) a true ((d : ℤ) - 1)).card * 4 ^ (L - 1) * 4 :=
                  Nat.mul_le_mul_right 4 h1
              _ = 945218 * (indepPolyAllSum (L - 1) a true ((d : ℤ) - 1)).card * 4 ^ L := by
                  rw [h4']; ring
          · simp
        have hchk := Nat.mul_le_mul_right (17 ^ (L - 13)) (pf_step1_check a b ⟨d, hd⟩)
        have hmul := Nat.mul_le_mul_right (4 ^ L) (Nat.mul_le_mul_left 945218 hstep)
        have hsum_t : (∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
            ∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL) * 17 ^ (L - 13) ≤
            945218 * (∑ t ∈ Finset.Icc 2 (L - 2), fTerm t) * 4 ^ L := by
          rw [Finset.sum_mul]
          calc ∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
                (∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL) * 17 ^ (L - 13)
              ≤ ∑ t ∈ Finset.Icc 2 13, 945218 * (fTerm t + fTerm (L - t)) * 4 ^ L :=
                Finset.sum_le_sum ht_bound
            _ = 945218 * (∑ t ∈ Finset.Icc 2 13, (fTerm t + fTerm (L - t))) * 4 ^ L := by
                rw [Finset.mul_sum, Finset.sum_mul]
            _ ≤ 945218 * (∑ t ∈ Finset.Icc 2 (L - 2), fTerm t) * 4 ^ L :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_sub)
        calc pfW1 a b d * 17 ^ L
            = pfW1 a b d * 17 ^ 13 * 17 ^ (L - 13) := by rw [h17pow]; ring
          _ ≤ (((if 1 ≤ d then pfW a false (d - 1) else 0) +
                (if b = false then pfW a true d else 0)) * (4 * 17 ^ 12) +
                ∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
                  ∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL) * 17 ^ (L - 13) := hchk
          _ = (if 1 ≤ d then pfW a false (d - 1) else 0) * (4 * 17 ^ 12) * 17 ^ (L - 13) +
              (if b = false then pfW a true d else 0) * (4 * 17 ^ 12) * 17 ^ (L - 13) +
              (∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
                  ∑ dL ∈ Finset.range 3, pfStep1Term a b d t dL) * 17 ^ (L - 13) := by ring
          _ ≤ 945218 * (indepPolyAllSum (L - 1) a false ((d : ℤ) - 1 - 1)).card * 4 ^ L +
              945218 * (if b = false then (indepPolyAllSum (L - 1) a true ((d : ℤ) - 1)).card else 0) * 4 ^ L +
              945218 * (∑ t ∈ Finset.Icc 2 (L - 2), fTerm t) * 4 ^ L := by
                exact Nat.add_le_add (Nat.add_le_add hE0 hE1) hsum_t
          _ = 945218 * ((indepPolyAllSum (L - 1) a false ((d : ℤ) - 1 - 1)).card +
              (if b = false then (indepPolyAllSum (L - 1) a true ((d : ℤ) - 1)).card else 0) +
              ∑ t ∈ Finset.Icc 2 (L - 2), fTerm t) * 4 ^ L := by ring
          _ ≤ 945218 * (indepPolyAll L a b true ((d : ℤ) - 1)).card * 4 ^ L := hmul

lemma pf_linear_boost_00 (a : ℕ) (ha : 12 ≤ a) :
    8248 * 17 ^ (a + 2) ≤ 945218 * (indepPolyAllSum (a + 2) false false 0).card * 4 ^ (a + 2) := by
  have ⟨h0, h1⟩ := pf_linear_boost (a + 2) (by omega) false false 1 (by omega)
  rw [indepPolyAllSum_card]
  have hzero : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
  rw [hzero] at h0 h1
  dsimp only [pfW0, pfW1] at h0 h1
  linarith

/-! ### Part 4C: Asymptotic Cases (b >= 22 or a >= 125) -/

lemma succ_mul_catalan_le_four_pow (a : ℕ) : (a + 1) * catalan a ≤ 4 ^ a := by
  rw [succ_mul_catalan_eq_choose]
  have hle : Nat.choose (2 * a) a ≤ ∑ k ∈ Finset.range (2 * a + 1), Nat.choose (2 * a) k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose, show 2 ^ (2 * a) = 4 ^ a by rw [pow_mul]; norm_num] at hle
  exact hle

lemma catalan_succ_mul (b : ℕ) : (b + 2) * catalan (b + 1) = (4 * b + 2) * catalan b := by
  have h1 := succ_mul_catalan_eq_choose b
  have h2 := succ_mul_catalan_eq_choose (b + 1)
  have hpas : Nat.choose (2 * (b + 1)) (b + 1) = 2 * Nat.choose (2 * b + 1) b := by
    rw [show 2 * (b + 1) = (2 * b + 1) + 1 by omega, Nat.choose_succ_succ]
    have hsym : Nat.choose (2 * b + 1) (b + 1) = Nat.choose (2 * b + 1) b := by
      rw [show b + 1 = (2 * b + 1) - b by omega]; exact Nat.choose_symm (by omega)
    rw [hsym]; ring
  have hstep : (b + 1) * Nat.choose (2 * b + 1) b = (2 * b + 1) * Nat.choose (2 * b) b := by
    have := Nat.add_one_mul_choose_eq (2 * b) b
    have hsym : Nat.choose (2 * b + 1) (b + 1) = Nat.choose (2 * b + 1) b := by
      rw [show b + 1 = (2 * b + 1) - b by omega]; exact Nat.choose_symm (by omega)
    rw [hsym] at this; linarith
  nlinarith

def catalanFast : ℕ → ℕ
  | 0 => 1
  | n + 1 => (4 * n + 2) * catalanFast n / (n + 2)

lemma catalanFast_eq (n : ℕ) : catalanFast n = catalan n := by
  induction n with
  | zero => simp [catalanFast]
  | succ n ih =>
    rw [catalanFast, ih, ← catalan_succ_mul, Nat.mul_div_right _ (by omega)]

lemma asymp_b_ge_22 : ∀ b, 22 ≤ b → 14 * (2 * b + 3) * (b + 1) * 2 ^ b ≤ catalan b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    rw [← catalanFast_eq]; decide
  | succ b hb ih =>
    have hcat := catalan_succ_mul b
    have hpoly : 2 * (b + 2) * (2 * (b + 1) + 3) * (b + 2) ≤ (4 * b + 2) * (2 * b + 3) * (b + 1) := by
      have h1 : 22 * b ≤ b * b := by nlinarith
      have h2 : 22 * (b * b) ≤ b * b * b := by nlinarith
      nlinarith
    have hstep : (b + 2) * (14 * (2 * (b + 1) + 3) * (b + 2) * 2 ^ (b + 1)) ≤
        (4 * b + 2) * (14 * (2 * b + 3) * (b + 1) * 2 ^ b) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (14 * 2 ^ b) hpoly
      linarith
    have hmul : (b + 2) * (14 * (2 * (b + 1) + 3) * (b + 2) * 2 ^ (b + 1)) ≤
        (b + 2) * catalan (b + 1) := by
      rw [hcat]; exact le_trans hstep (Nat.mul_le_mul_left _ ih)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma asymp_a_ge_125 : ∀ a, 125 ≤ a → 294 * 16 * 945218 * 16 ^ a ≤ 8248 * 17 ^ (a + 2) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    rw [pow_succ, show a + 1 + 2 = (a + 2) + 1 by omega, pow_succ]
    calc 294 * 16 * 945218 * (16 ^ a * 16)
        = (294 * 16 * 945218 * 16 ^ a) * 16 := by ring
      _ ≤ (8248 * 17 ^ (a + 2)) * 17 := Nat.mul_le_mul ih (by omega)
      _ = 8248 * (17 ^ (a + 2) * 17) := by ring

lemma asymp_a_ge_31 : ∀ a, 31 ≤ a → 16 * 945218 * 16 ^ a ≤ 8248 * 17 ^ (a + 2) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    rw [pow_succ, show a + 1 + 2 = (a + 2) + 1 by omega, pow_succ]
    calc 16 * 945218 * (16 ^ a * 16)
        = (16 * 945218 * 16 ^ a) * 16 := by ring
      _ ≤ (8248 * 17 ^ (a + 2)) * 17 := Nat.mul_le_mul ih (by omega)
      _ = 8248 * (17 ^ (a + 2) * 17) := by ring

lemma asymp_a_ge_12_60 : ∀ a, 12 ≤ a → 3 * 16 * 945218 * 16 ^ a ≤ 60 * 8248 * 17 ^ (a + 2) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    rw [pow_succ, show a + 1 + 2 = (a + 2) + 1 by omega, pow_succ]
    calc 3 * 16 * 945218 * (16 ^ a * 16)
        = (3 * 16 * 945218 * 16 ^ a) * 16 := by ring
      _ ≤ (60 * 8248 * 17 ^ (a + 2)) * 17 := Nat.mul_le_mul ih (by omega)
      _ = 60 * 8248 * (17 ^ (a + 2) * 17) := by ring

lemma asymp_b_ge_22_const : ∀ b, 22 ≤ b → 840 * (b + 1) * 2 ^ b ≤ catalan b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    rw [← catalanFast_eq]; decide
  | succ b hb ih =>
    have hcat := catalan_succ_mul b
    have hpoly : 2 * (b + 2) * (b + 2) ≤ (4 * b + 2) * (b + 1) := by nlinarith
    have hstep : (b + 2) * (840 * (b + 2) * 2 ^ (b + 1)) ≤
        (4 * b + 2) * (840 * (b + 1) * 2 ^ b) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (840 * 2 ^ b) hpoly
      linarith
    have hmul : (b + 2) * (840 * (b + 2) * 2 ^ (b + 1)) ≤ (b + 2) * catalan (b + 1) := by
      rw [hcat]; exact le_trans hstep (Nat.mul_le_mul_left _ ih)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma asymp_a_ge_12_cat : ∀ a, 12 ≤ a → 945218 * 4 ^ (a + 2) * catalan a ≤ 8248 * 17 ^ (a + 2) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base =>
    rw [← catalanFast_eq]; decide
  | succ a _ ih =>
    have hcat4 : catalan (a + 1) ≤ 4 * catalan a := by
      have h := catalan_succ_mul a
      have hle : (a + 2) * catalan (a + 1) ≤ (a + 2) * (4 * catalan a) := by nlinarith
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    rw [show a + 1 + 2 = (a + 2) + 1 by omega, pow_succ, pow_succ]
    calc 945218 * (4 ^ (a + 2) * 4) * catalan (a + 1)
        ≤ 945218 * (4 ^ (a + 2) * 4) * (4 * catalan a) := Nat.mul_le_mul_left _ hcat4
      _ = (945218 * 4 ^ (a + 2) * catalan a) * 16 := by ring
      _ ≤ (8248 * 17 ^ (a + 2)) * 17 := Nat.mul_le_mul ih (by omega)
      _ = 8248 * (17 ^ (a + 2) * 17) := by ring

lemma small_a_cat12_check :
    ∀ a ∈ Finset.range 12, catalanFast a ≤ polyGetSum tblPF13 13 3 (a + 2) false false 1 := by
  decide

lemma catalan_le_polyAllSum (a : ℕ) :
    catalan a ≤ (indepPolyAllSum (a + 2) false false 0).card := by
  rcases lt_or_ge a 12 with hlt | hge
  · have hchk := small_a_cat12_check a (Finset.mem_range.mpr hlt)
    rw [catalanFast_eq] at hchk
    have htbl : polyGetSum tblPF13 13 3 (a + 2) false false 1 ≤
        (indepPolyAllSum (a + 2) false false 0).card := by
      rw [polyGetSum, indepPolyAllSum_card]
      have h0 := polyTblRev_le_indepPolyAll 1 3 (by omega) 13 (a + 2) (by omega) false false false 1 (by omega)
      have h1 := polyTblRev_le_indepPolyAll 1 3 (by omega) 13 (a + 2) (by omega) false false true 1 (by omega)
      have hz : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 0 := by norm_num
      rw [hz] at h0 h1; exact Nat.add_le_add h0 h1
    exact le_trans hchk htbl
  · have hpf := pf_linear_boost_00 a hge
    have h12 := asymp_a_ge_12_cat a hge
    have hmul : 945218 * 4 ^ (a + 2) * catalan a ≤
        945218 * 4 ^ (a + 2) * (indepPolyAllSum (a + 2) false false 0).card := by
      calc 945218 * 4 ^ (a + 2) * catalan a
          ≤ 8248 * 17 ^ (a + 2) := h12
        _ ≤ 945218 * (indepPolyAllSum (a + 2) false false 0).card * 4 ^ (a + 2) := hpf
        _ = 945218 * 4 ^ (a + 2) * (indepPolyAllSum (a + 2) false false 0).card := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma linear_catalan_le_sixty_polyAllSum (a : ℕ) (ha : 12 ≤ a) :
    (2 * a + 3) * catalan a ≤ 60 * (indepPolyAllSum (a + 2) false false 0).card := by
  have hpf := pf_linear_boost_00 a ha
  have h12 := asymp_a_ge_12_60 a ha
  have hcat := succ_mul_catalan_le_four_pow a
  have h23 : (2 * a + 3) * catalan a ≤ 3 * ((a + 1) * catalan a) := by nlinarith
  have h4 : 4 ^ a * 4 ^ (a + 2) = 16 * 16 ^ a := by
    rw [← pow_add, show a + (a + 2) = 2 * a + 2 by omega, pow_add, pow_mul]; norm_num; ring
  have hmul : 945218 * 4 ^ (a + 2) * ((2 * a + 3) * catalan a) ≤
      945218 * 4 ^ (a + 2) * (60 * (indepPolyAllSum (a + 2) false false 0).card) := by
    calc 945218 * 4 ^ (a + 2) * ((2 * a + 3) * catalan a)
        ≤ 945218 * 4 ^ (a + 2) * (3 * ((a + 1) * catalan a)) := Nat.mul_le_mul_left _ h23
      _ ≤ 945218 * 4 ^ (a + 2) * (3 * 4 ^ a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hcat)
      _ = 3 * 945218 * (4 ^ a * 4 ^ (a + 2)) := by ring
      _ = 3 * 16 * 945218 * 16 ^ a := by rw [h4]; ring
      _ ≤ 60 * 8248 * 17 ^ (a + 2) := h12
      _ ≤ 60 * (945218 * (indepPolyAllSum (a + 2) false false 0).card * 4 ^ (a + 2)) := by
            have := Nat.mul_le_mul_left 60 hpf; linarith
      _ = 945218 * 4 ^ (a + 2) * (60 * (indepPolyAllSum (a + 2) false false 0).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma H2_asymptotic (n m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n)
    (hasymp : 22 ≤ m - 1 ∨ 125 ≤ n - m) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  set a := n - m
  set b := m - 1
  have hn_eq : n = a + b + 1 := by omega
  have hm_eq : m = b + 1 := by omega
  have hk_eq : n + 2 = a + b + 3 := by omega
  have hn3 : 3 ≤ n := by omega
  have hgap : 3 < n + 2 - (a + 2) / 2 := by omega
  have hr : 2 * (2 * n + 3 + m) - 3 * (n + 3) < (7 + 1) * (n + 2 - (a + 2) / 2 - 3) := by omega
  refine hasGraphInjection_of_indepDrop_card (cmax := (a + 2) / 2) (r := 7)
    hn3 h1 h2 hgap (by omega) hr ?_
  have hps := productSplit_le_indepDrop a b (by omega)
  rw [← hk_eq, ← hm_eq] at hps
  refine le_trans ?_ hps
  have hb_case : 22 ≤ b → 2 * 7 * (n + 2) * ballotC a b ≤
      (indepPolyAllSum (a + 2) false false 0).card * catalan b := by
    intro hb22
    rcases le_or_gt a b with hab | hba
    · have hbal := ballotC_le_two_pow_mul_catalan a b
      have hbnd := asymp_b_ge_22 b hb22
      have hcat := catalan_le_polyAllSum a
      have hk_le : n + 2 ≤ 2 * b + 3 := by omega
      calc 2 * 7 * (n + 2) * ballotC a b
          ≤ 14 * (2 * b + 3) * ((b + 1) * 2 ^ b * catalan a) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hk_le) hbal; linarith
        _ = (14 * (2 * b + 3) * (b + 1) * 2 ^ b) * catalan a := by ring
        _ ≤ catalan b * (indepPolyAllSum (a + 2) false false 0).card := Nat.mul_le_mul hbnd hcat
        _ = (indepPolyAllSum (a + 2) false false 0).card * catalan b := by ring
    · have hbal := ballotC_le_two_pow_mul_catalan a b
      have hbnd := asymp_b_ge_22_const b hb22
      have hlin := linear_catalan_le_sixty_polyAllSum a (by omega)
      have hk_le : n + 2 ≤ 2 * a + 3 := by omega
      have hmul : 60 * (2 * 7 * (n + 2) * ballotC a b) ≤
          60 * ((indepPolyAllSum (a + 2) false false 0).card * catalan b) := by
        calc 60 * (2 * 7 * (n + 2) * ballotC a b)
            ≤ 60 * (14 * (2 * a + 3) * ((b + 1) * 2 ^ b * catalan a)) := by
              have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hk_le) hbal; linarith
          _ = ((2 * a + 3) * catalan a) * (840 * (b + 1) * 2 ^ b) := by ring
          _ ≤ (60 * (indepPolyAllSum (a + 2) false false 0).card) * catalan b :=
              Nat.mul_le_mul hlin hbnd
          _ = 60 * ((indepPolyAllSum (a + 2) false false 0).card * catalan b) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
  rcases hasymp with hb22 | ha125
  · exact hb_case hb22
  · rcases le_or_gt 22 b with hb22 | hb21
    · exact hb_case hb22
    · have hbal := ballotC_le_seven_catalan_mul a b
      have hpf := pf_linear_boost_00 a (by omega)
      have h125 := asymp_a_ge_125 a ha125
      have hcat := succ_mul_catalan_le_four_pow a
      have hk_le : n + 2 ≤ 2 * a + 3 := by omega
      have h23 : 98 * (2 * a + 3) * catalan a ≤ 294 * ((a + 1) * catalan a) := by nlinarith
      have h4 : 4 ^ a * 4 ^ (a + 2) = 16 * 16 ^ a := by
        rw [← pow_add, show a + (a + 2) = 2 * a + 2 by omega, pow_add, pow_mul]; norm_num; ring
      have h98 : 98 * (2 * a + 3) * catalan a ≤ (indepPolyAllSum (a + 2) false false 0).card := by
        have hmul : 945218 * 4 ^ (a + 2) * (98 * (2 * a + 3) * catalan a) ≤
            945218 * 4 ^ (a + 2) * (indepPolyAllSum (a + 2) false false 0).card := by
          calc 945218 * 4 ^ (a + 2) * (98 * (2 * a + 3) * catalan a)
              ≤ 945218 * 4 ^ (a + 2) * (294 * ((a + 1) * catalan a)) := Nat.mul_le_mul_left _ h23
            _ ≤ 945218 * 4 ^ (a + 2) * (294 * 4 ^ a) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 294 hcat)
            _ = 294 * 945218 * (4 ^ a * 4 ^ (a + 2)) := by ring
            _ = 294 * 16 * 945218 * 16 ^ a := by rw [h4]; ring
            _ ≤ 8248 * 17 ^ (a + 2) := h125
            _ ≤ 945218 * (indepPolyAllSum (a + 2) false false 0).card * 4 ^ (a + 2) := hpf
            _ = 945218 * 4 ^ (a + 2) * (indepPolyAllSum (a + 2) false false 0).card := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      calc 2 * 7 * (n + 2) * ballotC a b
          ≤ 14 * (2 * a + 3) * (7 * catalan a * catalan b) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hk_le) hbal; linarith
        _ = (98 * (2 * a + 3) * catalan a) * catalan b := by ring
        _ ≤ (indepPolyAllSum (a + 2) false false 0).card * catalan b := Nat.mul_le_mul_right _ h98

/-! ### Part 4D: Finite Box (n >= 6, a < 125, b < 22) via ballotFast + PF-boost + polyTblRev -/

lemma ballotC_succ_mul (a b : ℕ) :
    (a + 1) * (a + b + 2) * ballotC (a + 1) b = (2 * a + b + 2) * (2 * a + b + 1) * ballotC a b := by
  have h1 := ballotC_mul_eq_choose a b
  have h2 := ballotC_mul_eq_choose (a + 1) b
  have hch1 : (a + 1) * Nat.choose (2 * a + b + 1) (a + 1) =
      (a + b + 1) * Nat.choose (2 * a + b + 1) a := by
    have := Nat.choose_succ_right_eq (2 * a + b + 1) a
    rw [show 2 * a + b + 1 - a = a + b + 1 by omega] at this; linarith
  have hch2 : (a + b + 1) * Nat.choose (2 * a + b + 1) a =
      (2 * a + b + 1) * Nat.choose (2 * a + b) a := by
    have := Nat.add_one_mul_choose_eq (2 * a + b) (a + b)
    have hs1 : Nat.choose (2 * a + b + 1) (a + b + 1) = Nat.choose (2 * a + b + 1) a := by
      have h := Nat.choose_symm (show a + b + 1 ≤ 2 * a + b + 1 by omega)
      rw [show 2 * a + b + 1 - (a + b + 1) = a by omega] at h
      exact h.symm
    have hs2 : Nat.choose (2 * a + b) (a + b) = Nat.choose (2 * a + b) a := by
      have h := Nat.choose_symm (show a + b ≤ 2 * a + b by omega)
      rw [show 2 * a + b - (a + b) = a by omega] at h
      exact h.symm
    rw [hs1, hs2] at this; linarith
  have hch3 : (a + 1) * Nat.choose (2 * a + b + 2) (a + 1) =
      (2 * a + b + 2) * Nat.choose (2 * a + b + 1) a := by
    have := Nat.add_one_mul_choose_eq (2 * a + b + 1) a
    linarith
  have h2' : ballotC (a + 1) b * (a + b + 2) = (b + 1) * Nat.choose (2 * a + b + 2) (a + 1) := by
    simpa [show a + 1 + b + 1 = a + b + 2 by omega, show 2 * (a + 1) + b = 2 * a + b + 2 by omega] using h2
  have hpos : 0 < a + b + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (a + 1) * (a + b + 2) * ballotC (a + 1) b * (a + b + 1)
      = (a + 1) * (ballotC (a + 1) b * (a + b + 2)) * (a + b + 1) := by ring
    _ = (b + 1) * ((a + 1) * Nat.choose (2 * a + b + 2) (a + 1)) * (a + b + 1) := by rw [h2']; ring
    _ = (b + 1) * (2 * a + b + 2) * ((a + b + 1) * Nat.choose (2 * a + b + 1) a) := by rw [hch3]; ring
    _ = (2 * a + b + 2) * (2 * a + b + 1) * ((b + 1) * Nat.choose (2 * a + b) a) := by rw [hch2]; ring
    _ = (2 * a + b + 2) * (2 * a + b + 1) * ballotC a b * (a + b + 1) := by rw [← h1]; ring

def ballotFast : ℕ → ℕ → ℕ
  | 0, _ => 1
  | a + 1, b => (2 * a + b + 2) * (2 * a + b + 1) * ballotFast a b / ((a + 1) * (a + b + 2))

lemma ballotFast_eq (a b : ℕ) : ballotFast a b = ballotC a b := by
  induction a with
  | zero => simp [ballotFast, ballotC_zero_left]
  | succ a ih =>
    rw [ballotFast, ih, ← ballotC_succ_mul, Nat.mul_div_right _ (by positivity)]

-- Tier 1: a in 12..124, b in 0..21 covered by pf_linear_boost_00 + Product Split
def tier1Ok (a b : ℕ) : Bool :=
  let n := a + b + 1
  let m := b + 1
  let k := n + 2
  let cmax := (a + 2) / 2
  let dmin := k - cmax
  let r := (k + 2 * m - 5) / (dmin - 3)
  decide (12 ≤ a) && decide (3 < dmin) && decide (0 < r) &&
  decide (945218 * 4 ^ (a + 2) * (2 * r * k * ballotFast a b) ≤
          8248 * 17 ^ (a + 2) * catalanFast b)

lemma H2_of_tier1 {n m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) (hok : tier1Ok (n - m) (m - 1) = true) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  set a := n - m; set b := m - 1
  have hn_eq : n = a + b + 1 := by omega
  have hm_eq : m = b + 1 := by omega
  have hk_eq : n + 2 = a + b + 3 := by omega
  simp only [tier1Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨ha12, hdmin⟩, hrpos⟩, hineq⟩
  set cmax := (a + 2) / 2
  set dmin := (a + b + 1 + 2) - cmax
  set r := (a + b + 1 + 2 + 2 * (b + 1) - 5) / (dmin - 3)
  have hgap : 3 < n + 2 - cmax := by omega
  have hr : 2 * (2 * n + 3 + m) - 3 * (n + 3) < (r + 1) * (n + 2 - cmax - 3) := by
    have hdiv := Nat.lt_mul_div_succ (n + 2 + 2 * m - 5) (show 0 < n + 2 - cmax - 3 by omega)
    have h1' : 2 * (2 * n + 3 + m) - 3 * (n + 3) = n + 2 + 2 * m - 5 := by omega
    have h2' : (n + 2 + 2 * m - 5) / (n + 2 - cmax - 3) = r := by dsimp only [r, dmin]; congr 1 <;> omega
    rw [h2'] at hdiv; linarith
  refine hasGraphInjection_of_indepDrop_card (cmax := cmax) (r := r) (by omega) h1 h2 hgap hrpos hr ?_
  have hps := productSplit_le_indepDrop a b (by omega)
  rw [← hk_eq, ← hm_eq] at hps
  refine le_trans ?_ hps
  rw [ballotFast_eq, catalanFast_eq] at hineq
  have hpf := pf_linear_boost_00 a ha12
  have hmul : 945218 * 4 ^ (a + 2) * (2 * r * (n + 2) * ballotC a b) ≤
      945218 * 4 ^ (a + 2) * ((indepPolyAllSum (a + 2) false false 0).card * catalan b) := by
    calc 945218 * 4 ^ (a + 2) * (2 * r * (n + 2) * ballotC a b)
        = 945218 * 4 ^ (a + 2) * (2 * r * (a + b + 1 + 2) * ballotC a b) := by rw [← hn_eq]
      _ ≤ 8248 * 17 ^ (a + 2) * catalan b := hineq
      _ ≤ (945218 * (indepPolyAllSum (a + 2) false false 0).card * 4 ^ (a + 2)) * catalan b :=
            Nat.mul_le_mul_right _ hpf
      _ = 945218 * 4 ^ (a + 2) * ((indepPolyAllSum (a + 2) false false 0).card * catalan b) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

-- Tier 2: a in 0..11, b in 0..21 covered by tblPF13 + Product Split
def tier2Ok (a b : ℕ) : Bool :=
  let n := a + b + 1
  let m := b + 1
  let k := n + 2
  let cmax := (a + 2) / 2
  let dmin := k - cmax
  let r := (k + 2 * m - 5) / (dmin - 3)
  decide (a ≤ 11) && decide (2 ≤ a + b) && decide (3 < dmin) && decide (0 < r) &&
  decide (2 * r * k * ballotFast a b ≤ polyGetSum tblPF13 13 3 (a + 2) false false 1 * catalanFast b)

lemma H2_of_tier2 {n m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) (hok : tier2Ok (n - m) (m - 1) = true) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  set a := n - m; set b := m - 1
  have hn_eq : n = a + b + 1 := by omega
  have hm_eq : m = b + 1 := by omega
  have hk_eq : n + 2 = a + b + 3 := by omega
  simp only [tier2Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨ha11, hab2⟩, hdmin⟩, hrpos⟩, hineq⟩
  set cmax := (a + 2) / 2
  set dmin := (a + b + 1 + 2) - cmax
  set r := (a + b + 1 + 2 + 2 * (b + 1) - 5) / (dmin - 3)
  have hgap : 3 < n + 2 - cmax := by omega
  have hr : 2 * (2 * n + 3 + m) - 3 * (n + 3) < (r + 1) * (n + 2 - cmax - 3) := by
    have hdiv := Nat.lt_mul_div_succ (n + 2 + 2 * m - 5) (show 0 < n + 2 - cmax - 3 by omega)
    have h1' : 2 * (2 * n + 3 + m) - 3 * (n + 3) = n + 2 + 2 * m - 5 := by omega
    have h2' : (n + 2 + 2 * m - 5) / (n + 2 - cmax - 3) = r := by dsimp only [r, dmin]; congr 1 <;> omega
    rw [h2'] at hdiv; linarith
  refine hasGraphInjection_of_indepDrop_card (cmax := cmax) (r := r) (by omega) h1 h2 hgap hrpos hr ?_
  have hps := productSplit_le_indepDrop a b hab2
  rw [← hk_eq, ← hm_eq] at hps
  refine le_trans ?_ hps
  rw [ballotFast_eq, catalanFast_eq] at hineq
  have htbl : polyGetSum tblPF13 13 3 (a + 2) false false 1 ≤
      (indepPolyAllSum (a + 2) false false 0).card := by
    rw [polyGetSum, indepPolyAllSum_card]
    have h0 := polyTblRev_le_indepPolyAll 1 3 (by omega) 13 (a + 2) (by omega) false false false 1 (by omega)
    have h1' := polyTblRev_le_indepPolyAll 1 3 (by omega) 13 (a + 2) (by omega) false false true 1 (by omega)
    have hz : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 0 := by norm_num
    rw [hz] at h0 h1'; exact Nat.add_le_add h0 h1'
  have hle : 2 * r * (n + 2) * ballotC a b ≤
      polyGetSum tblPF13 13 3 (a + 2) false false 1 * catalan b := by
    simpa [← hn_eq] using hineq
  exact le_trans hle (Nat.mul_le_mul_right _ htbl)

-- Helper: check tier1Ok / tier2Ok for all a in 44..124, b in 0..21 (instant!)
lemma tier1_a_ge_44_check :
    ∀ a ∈ Finset.Icc 44 124, ∀ b ∈ Finset.range 22, tier1Ok a b = true := by
  decide

lemma tier12_b_ge_9_check :
    ∀ a ∈ Finset.range 44, ∀ b ∈ Finset.Icc 9 21,
      (if 12 ≤ a then tier1Ok a b else tier2Ok a b) = true := by
  decide

-- Tier 3: Full Polygon (D = 1, M = 10) for L <= 41 (handles ALL remaining a < 44, b < 9, n >= 6 except (6,1),(6,2),(7,1),(8,1),(10,1))
def rowFullPolyOk (M L : ℕ) (row : List ℕ) (b : ℕ) : Bool :=
  let k := L + 1
  let n := L - 1
  let m := b + 1
  let a := n - m
  let p00 := if 1 + b < M then
               row.getD (polyIdx M false false false (1 + b)) 0 +
               row.getD (polyIdx M false false true (1 + b)) 0
             else 0
  let p10 := if 2 + b < M then
               row.getD (polyIdx M true false true (2 + b)) 0
             else 0
  let bal := ballotFast a b
  let cmax1 := (k - 1) / 2
  let dmin1 := k - cmax1
  let r1 := (k + 2 * m - 5) / (dmin1 - 3)
  let ok1 := decide (3 < dmin1) && decide (0 < r1) && decide (2 * r1 * k * bal ≤ p00)
  let cmax2 := k / 2
  let dmin2 := k - cmax2
  let r2 := (k + 2 * m - 5) / (dmin2 - 3)
  let ok2 := decide (3 < dmin2) && decide (0 < r2) && decide (2 * r2 * k * bal ≤ p00 + 2 * p10)
  ok1 || ok2

def isSpecial5 (n m : ℕ) : Bool :=
  (n == 6 && m == 1) || (n == 6 && m == 2) || (n == 7 && m == 1) ||
  (n == 8 && m == 1) || (n == 10 && m == 1)

def checkRowTier3 (M L : ℕ) (row : List ℕ) : Bool :=
  if L < 7 then true
  else
    let n := L - 1
    (List.range 9).all fun b =>
      let m := b + 1
      if n < m then true
      else if isSpecial5 n m then true
      else if 12 ≤ n - m && tier1Ok (n - m) b then true
      else rowFullPolyOk M L row b

def checkTblRows (M : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | L, row :: rest => checkRowTier3 M L row && checkTblRows M (L - 1) rest

lemma checkTblRows_spec (M : ℕ) : ∀ N tbl, checkTblRows M N tbl = true →
    ∀ L ≤ N, N < tbl.length → checkRowTier3 M L (tbl.getD (N - L) []) = true := by
  intro N
  induction N with
  | zero =>
    intro tbl h L hL hlen
    cases tbl with
    | nil => simp at hlen
    | cons row rest =>
      have hL0 : L = 0 := by omega
      subst hL0
      simp only [checkTblRows, Bool.and_eq_true] at h
      simpa using h.1
  | succ N ih =>
    intro tbl h L hL hlen
    cases tbl with
    | nil => simp at hlen
    | cons row rest =>
      simp only [checkTblRows, Nat.add_sub_cancel, Bool.and_eq_true] at h
      rcases lt_or_eq_of_le hL with hlt | rfl
      · rw [show N + 1 - L = (N - L) + 1 by omega, List.getD_cons_succ]
        exact ih rest h.2 L (by omega) (by simp at hlen; omega)
      · simp [h.1]

-- Depth-1 table certificate verifier (avoids deep call-by-name dependency chains in kernel decide)
def checkCertRowRange (D M L lo len : ℕ) (row : List ℕ) (prev : List (List ℕ)) : Bool :=
  (List.range len).all fun off =>
    let idx := lo + off
    let d := idx % M
    let q := idx / M
    let has0 := q % 2 == 1
    let b := (q / 2) % 2 == 1
    let a := (q / 4) % 2 == 1
    decide (row.getD idx 0 = polyStepVal D M (L - 1) L prev a b has0 d)

def checkCertRow (D M L : ℕ) (row : List ℕ) (prev : List (List ℕ)) : Bool :=
  checkCertRowRange D M L 0 (8 * M) row prev

lemma checkCertRowRange_split (D M L lo len1 len2 : ℕ) (row : List ℕ) (prev : List (List ℕ))
    (h1 : checkCertRowRange D M L lo len1 row prev = true)
    (h2 : checkCertRowRange D M L (lo + len1) len2 row prev = true) :
    checkCertRowRange D M L lo (len1 + len2) row prev = true := by
  simp only [checkCertRowRange, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1 h2 ⊢
  intro off hoff
  by_cases hlt : off < len1
  · exact h1 off hlt
  · have := h2 (off - len1) (by omega)
    rwa [show lo + len1 + (off - len1) = lo + off by omega] at this

lemma checkCertRow_of_4 (D M L q : ℕ) (hq : 4 * q = 8 * M) (row : List ℕ) (prev : List (List ℕ))
    (h0 : checkCertRowRange D M L 0 q row prev = true)
    (h1 : checkCertRowRange D M L q q row prev = true)
    (h2 : checkCertRowRange D M L (2 * q) q row prev = true)
    (h3 : checkCertRowRange D M L (3 * q) q row prev = true) :
    checkCertRow D M L row prev = true := by
  dsimp only [checkCertRow]
  rw [← hq]
  have h01 := checkCertRowRange_split D M L 0 q q row prev h0 (by simpa using h1)
  have h02 := checkCertRowRange_split D M L 0 (q + q) q row prev h01
    (by rwa [show 0 + (q + q) = 2 * q by omega])
  have h03 := checkCertRowRange_split D M L 0 (q + q + q) q row prev h02
    (by rwa [show 0 + (q + q + q) = 3 * q by omega])
  rwa [show q + q + q + q = 4 * q by omega] at h03

lemma checkCertRow_of_2 (D M L q : ℕ) (hq : 2 * q = 8 * M) (row : List ℕ) (prev : List (List ℕ))
    (h0 : checkCertRowRange D M L 0 q row prev = true)
    (h1 : checkCertRowRange D M L q q row prev = true) :
    checkCertRow D M L row prev = true := by
  dsimp only [checkCertRow]
  rw [← hq]
  have h01 := checkCertRowRange_split D M L 0 q q row prev h0 (by simpa using h1)
  rwa [show q + q = 2 * q by omega] at h01

lemma checkCertRow_spec {D M N : ℕ} (hM : 0 < M) {row : List ℕ} {prev : List (List ℕ)}
    (h : checkCertRow D M (N + 1) row prev = true)
    (a b has0 : Bool) {d : ℕ} (hd : d < M) :
    polyGet (row :: prev) (N + 1) M (N + 1) a b has0 d =
      polyStepVal D M N (N + 1) prev a b has0 d := by
  simp only [checkCertRow, checkCertRowRange, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Nat.add_sub_cancel, Nat.zero_add] at h
  have hlt : polyIdx M a b has0 d < 8 * M := by
    dsimp only [polyIdx]; cases a <;> cases b <;> cases has0 <;> simp <;> omega
  have heq := h (polyIdx M a b has0 d) hlt
  simp only [polyGet, Nat.sub_self, List.getD_cons_zero]
  rw [heq]
  have hdec : polyIdx M a b has0 d =
      ((if a then 4 else 0) + (if b then 2 else 0) + (if has0 then 1 else 0)) * M + d := by
    dsimp only [polyIdx]; cases a <;> cases b <;> cases has0 <;> simp <;> ring
  have hmod : polyIdx M a b has0 d % M = d := by
    rw [hdec, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
  have hq : polyIdx M a b has0 d / M =
      (if a then 4 else 0) + (if b then 2 else 0) + (if has0 then 1 else 0) := by
    rw [hdec, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hd, add_zero]
  have ha : ((polyIdx M a b has0 d / M / 4) % 2 == 1) = a := by
    rw [hq]; cases a <;> cases b <;> cases has0 <;> decide
  have hb : ((polyIdx M a b has0 d / M / 2) % 2 == 1) = b := by
    rw [hq]; cases a <;> cases b <;> cases has0 <;> decide
  have hh : ((polyIdx M a b has0 d / M) % 2 == 1) = has0 := by
    rw [hq]; cases a <;> cases b <;> cases has0 <;> decide
  rw [hmod, ha, hb, hh]

def checkCert (D M : ℕ) : ℕ → List (List ℕ) → Bool
  | 0, [row0] => row0 == List.replicate (8 * M) 0
  | L + 1, row :: prev => checkCertRow D M (L + 1) row prev && checkCert D M L prev
  | _, _ => false

def checkCertSlice (D M : ℕ) : ℕ → ℕ → List (List ℕ) → Bool
  | _, 0, _ => true
  | L + 1, k + 1, row :: prev => checkCertRow D M (L + 1) row prev && checkCertSlice D M L k prev
  | _, _ + 1, _ => false

lemma checkCert_of_split (D M : ℕ) : ∀ k L tbl,
    k ≤ L →
    checkCertSlice D M L k tbl = true →
    checkCert D M (L - k) (tbl.drop k) = true →
    checkCert D M L tbl = true := by
  intro k
  induction k with
  | zero =>
    intro L tbl _ _ h2
    simpa using h2
  | succ k ih =>
    intro L tbl hk h1 h2
    cases L with
    | zero => omega
    | succ L =>
      cases tbl with
      | nil => simp [checkCertSlice] at h1
      | cons row prev =>
        simp only [checkCertSlice, Bool.and_eq_true] at h1
        simp only [checkCert, Bool.and_eq_true]
        refine ⟨h1.1, ih L prev (by omega) h1.2 ?_⟩
        simpa [Nat.succ_sub_succ] using h2

lemma checkCert_cons (D M L : ℕ) (row : List ℕ) (prev : List (List ℕ))
    (h1 : checkCertRow D M (L + 1) row prev = true)
    (h2 : checkCert D M L prev = true) :
    checkCert D M (L + 1) (row :: prev) = true := by
  simp [checkCert, h1, h2]

lemma polyCert_le_indepPolyAll (D M : ℕ) (hM : 0 < M) :
    ∀ N tbl, checkCert D M N tbl = true →
      ∀ L ≤ N, ∀ a b has0, ∀ d < M,
        polyGet tbl N M L a b has0 d ≤ (indepPolyAll L a b has0 ((d : ℤ) - D)).card := by
  intro N
  induction N with
  | zero =>
    intro tbl hcert L hL a b has0 d _
    have hL0 : L = 0 := by omega
    subst hL0
    cases tbl with
    | nil => simp [checkCert] at hcert
    | cons row0 rest =>
      cases rest with
      | cons _ _ => simp [checkCert] at hcert
      | nil =>
        simp only [checkCert, beq_iff_eq] at hcert
        subst hcert
        simp only [polyGet, Nat.sub_self, List.getD_cons_zero]
        by_cases hlt : polyIdx M a b has0 d < 8 * M
        · rw [List.getD_eq_getElem _ _ (by simp [hlt])]; simp
        · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
  | succ N ih =>
    intro tbl hcert L hL a b has0 d hd
    cases tbl with
    | nil => simp [checkCert] at hcert
    | cons row prev =>
      simp only [checkCert, Bool.and_eq_true] at hcert
      rcases lt_or_eq_of_le hL with hlt | rfl
      · rw [polyGet_cons_lt (by omega)]
        exact ih prev hcert.2 L (by omega) a b has0 d hd
      · rw [checkCertRow_spec hM hcert.1 a b has0 hd]
        exact polyStepVal_le_indepPolyAll D M N prev (ih prev hcert.2) a b has0 hd

def cert41_r0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def cert41_r1 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def cert41_r2 : List ℕ := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def cert41_r3 : List ℕ := [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
def cert41_r4 : List ℕ := [1, 6, 7, 2, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 0, 0, 0, 0, 0, 0, 0, 4, 6, 2, 0, 0, 0, 0, 0, 0, 0, 1, 5, 3, 0, 0, 0, 0, 0, 0, 0, 3, 5, 2, 0, 0, 0, 0, 0, 0, 0, 2, 6, 3, 0, 0, 0, 0, 0, 0, 0, 2, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 4, 3, 0, 0, 0, 0, 0, 0]
def cert41_r5 : List ℕ := [3, 21, 37, 24, 5, 0, 0, 0, 0, 0, 0, 10, 34, 33, 9, 0, 0, 0, 0, 0, 1, 12, 27, 21, 5, 0, 0, 0, 0, 0, 0, 4, 21, 27, 9, 0, 0, 0, 0, 0, 1, 10, 23, 19, 5, 0, 0, 0, 0, 0, 0, 6, 25, 29, 9, 0, 0, 0, 0, 0, 0, 5, 16, 16, 5, 0, 0, 0, 0, 0, 0, 2, 15, 23, 9, 0, 0, 0, 0, 0]
def cert41_r6 : List ℕ := [10, 75, 179, 185, 85, 14, 0, 0, 0, 0, 1, 35, 152, 230, 139, 28, 0, 0, 0, 0, 3, 39, 118, 144, 76, 14, 0, 0, 0, 0, 0, 14, 87, 165, 120, 28, 0, 0, 0, 0, 3, 34, 102, 128, 71, 14, 0, 0, 0, 0, 0, 19, 103, 181, 125, 28, 0, 0, 0, 0, 1, 17, 64, 96, 62, 14, 0, 0, 0, 0, 0, 8, 57, 126, 106, 28, 0, 0, 0, 0]
def cert41_r7 : List ℕ := [33, 277, 827, 1180, 863, 308, 42, 0, 0, 0, 5, 130, 659, 1342, 1281, 562, 90, 0, 0, 0, 12, 138, 505, 842, 701, 280, 42, 0, 0, 0, 1, 52, 354, 883, 991, 500, 90, 0, 0, 0, 11, 121, 441, 746, 639, 266, 42, 0, 0, 0, 2, 69, 418, 979, 1053, 514, 90, 0, 0, 0, 3, 56, 258, 514, 505, 238, 42, 0, 0, 0, 0, 25, 217, 627, 797, 452, 90, 0, 0, 0]
def cert41_r8 : List ℕ := [120, 1053, 3731, 6786, 6872, 3884, 1134, 132, 0, 0, 24, 496, 2826, 7161, 9353, 6481, 2232, 297, 0, 0, 41, 501, 2151, 4522, 5171, 3252, 1044, 132, 0, 0, 5, 196, 1452, 4411, 6674, 5253, 2025, 297, 0, 0, 38, 445, 1893, 4008, 4666, 3014, 1002, 132, 0, 0, 8, 252, 1710, 4925, 7179, 5491, 2067, 297, 0, 0, 13, 203, 1049, 2584, 3417, 2472, 912, 132, 0, 0, 2, 98, 852, 2954, 5014, 4380, 1860, 297, 0, 0]
def cert41_r9 : List ℕ := [442, 4100, 16634, 36616, 47508, 37162, 17097, 4224, 429, 0, 100, 1939, 12090, 36274, 59972, 57170, 31006, 8789, 1001, 0, 159, 1896, 9155, 23088, 33589, 29062, 14643, 3927, 429, 0, 25, 764, 5988, 21219, 40168, 43063, 25947, 8085, 1001, 0, 144, 1693, 8106, 20504, 30172, 26590, 13731, 3795, 429, 0, 40, 967, 7037, 23803, 43585, 45535, 26859, 8217, 1001, 0, 46, 743, 4300, 12536, 20778, 20350, 11574, 3498, 429, 0, 8, 360, 3379, 13581, 28583, 33723, 22207, 7513, 1001, 0]
def cert41_r10 : List ℕ := [1693, 16278, 73709, 189506, 299662, 300796, 191242, 74129, 15873, 1430, 422, 7713, 51765, 177920, 354364, 430520, 321655, 143088, 34463, 3432, 598, 7326, 39063, 114150, 201148, 222162, 154009, 64614, 14872, 1430, 107, 3012, 24905, 99792, 225444, 305586, 251902, 122573, 32032, 3432, 542, 6581, 34763, 101614, 180370, 201812, 142435, 61116, 14443, 1430, 161, 3757, 29205, 112328, 246222, 325936, 263476, 126071, 32461, 3432, 184, 2844, 17803, 59450, 118064, 145882, 112715, 52602, 13442, 1430, 43, 1424, 13657, 61506, 153484, 227434, 203568, 106986, 30030, 3432]
def cert41_r11 : List ℕ := [6575, 65649, 325761, 953064, 1773980, 2176566, 1776195, 949762, 317889, 60060, 1737, 31139, 222237, 854412, 1981642, 2922298, 2790801, 1709778, 644111, 134862, 2356, 28968, 167272, 552350, 1139516, 1531224, 1356928, 782716, 280995, 56628, 464, 12094, 104336, 462740, 1207834, 1974180, 2068043, 1378989, 561717, 126360, 2115, 26106, 149465, 492900, 1021452, 1385342, 1244213, 730114, 267553, 55198, 691, 14950, 122143, 522190, 1325898, 2120062, 2180758, 1431591, 575159, 127790, 705, 11043, 74306, 277910, 640534, 954340, 933659, 593098, 234091, 51766, 176, 5577, 55770, 276400, 792386, 1408272, 1593460, 1142025, 497835, 119288]
def cert41_r12 : List ℕ := [26068, 268299, 1438584, 4696462, 10030510, 14540648, 14522422, 9963400, 4592042, 1339910, 7210, 127238, 957227, 4044787, 10657616, 18444398, 21461575, 16826558, 8721544, 2847598, 9278, 116272, 719146, 2633394, 6203632, 9808826, 10599519, 7819634, 3855631, 1196754, 1947, 49059, 440229, 2126549, 6263717, 11947755, 15173814, 12891303, 7198269, 2518698, 8312, 105100, 644786, 2355474, 5563098, 8854486, 9665860, 7226536, 3621540, 1156922, 2826, 60169, 514571, 2404469, 6904251, 12902095, 16107473, 13484401, 7432360, 2570464, 2820, 43882, 312670, 1286698, 3362440, 5852754, 6930375, 5586676, 3004417, 1025700, 780, 22494, 230546, 1236590, 3981334, 8220777, 11228465, 10210664, 6079021, 2259686]
def cert41_r13 : List ℕ := [104585, 1108655, 6355174, 22801254, 54798819, 91537226, 108226777, 90917252, 53727908, 21228480, 29845, 525227, 4137662, 18958410, 55701396, 110369717, 151345445, 144859738, 96115138, 43111590, 37319, 473478, 3104512, 12423940, 32791843, 59525926, 75899418, 68360631, 43107961, 18054738, 8222, 201329, 1869272, 9715815, 31725017, 68949246, 102754487, 106161002, 75622253, 36258732, 33278, 428815, 2791348, 11137060, 29429375, 53673172, 68969043, 62773955, 40103544, 17501094, 11806, 245519, 2182180, 11002639, 35087485, 74802000, 109684862, 111747678, 78626670, 37284432, 11225, 176556, 1324706, 5919318, 17227292, 34223930, 47529914, 46484270, 31764837, 14769352, 3238, 91072, 961273, 5520553, 19620469, 45983439, 73431771, 80918317, 61255357, 31112832]
def cert41_r14 : List ℕ := [425033, 4624826, 28102885, 109479684, 291578739, 550567192, 751880748, 748497515, 541634682, 268968642, 124309, 2187020, 17947977, 88236981, 284904021, 634289570, 1000215357, 1130936095, 916971288, 526051182, 151076, 1949249, 13455123, 58173879, 169487815, 346631172, 509009079, 541833482, 417384873, 218925868, 34495, 833110, 7983155, 44223119, 157878569, 383889006, 655444756, 797240629, 691837713, 423382310, 134430, 1768312, 12126718, 52252500, 152259879, 312407158, 461479165, 495349212, 385620036, 214183116, 48849, 1011024, 9309151, 50143466, 175106325, 418113020, 702974670, 843724899, 723602550, 438163596, 45541, 720348, 5648591, 27113539, 86656615, 192992032, 307129077, 353175538, 293251847, 173043684, 13770, 374115, 4042364, 24624337, 95326349, 249118452, 454336848, 587642270, 540359499, 349383384]
def cert41_r15 : List ℕ := [1743645, 19449675, 124442043, 521269818, 1519678649, 3194834370, 4945131601, 5694206376, 4885425762, 2905972506, 519212, 9175171, 78117021, 408608126, 1433191557, 3532469778, 6286834427, 8196335172, 7861700964, 5507840928, 618997, 8104757, 58535929, 270899501, 860864798, 1954333894, 3244082208, 3984705253, 3631291427, 2273957832, 145366, 3475701, 34270818, 200805127, 775204762, 2078920764, 3992763861, 5582930672, 5715509059, 4264915470, 549342, 7361188, 52862708, 243767527, 774199425, 1761339522, 2936952867, 3631529715, 3338039580, 2253625794, 204057, 4201668, 39925631, 227925339, 861866025, 2271914542, 4299893202, 5936106210, 6008760906, 4438443144, 185571, 2967930, 24220637, 123835276, 429763382, 1057886562, 1894974013, 2503527946, 2448296697, 1751530764, 57638, 1546514, 17115132, 109833124, 458235232, 1316830142, 2694057278, 3995120817, 4322905623, 3400314306]
def cert41_r16 : List ℕ := [7217924, 82376190, 551897588, 2465995899, 7790728142, 18013321620, 31132222455, 40698904407, 40422911904, 27853009098, 2179904, 38746449, 341084657, 1885292100, 7116009224, 19188194536, 37976531689, 56036727627, 62078473002, 51417348914, 2554086, 33974397, 255556098, 1256415007, 4312602944, 10738098200, 19854252835, 27626036380, 29085953037, 21037518858, 613032, 14597125, 147809029, 910456384, 3766931447, 11014243583, 23454484526, 37018202703, 43661876358, 38478488359, 2262857, 30887703, 231183910, 1132437008, 3882748150, 9680174354, 17959270176, 25122507576, 26637668274, 21160940160, 852930, 17587612, 172056854, 1034328833, 4196730711, 12072151171, 25349465183, 39521731507, 46110173055, 40240565515, 764363, 12344821, 104387205, 564511375, 2107774188, 5669324218, 11270100727, 16804481994, 18914436411, 15885673788, 243517, 6449955, 72923251, 490126853, 2184908392, 6827520157, 15449303183, 25800046241, 32091395811, 29753059587]
def cert41_r17 : List ℕ := [30101227, 351052636, 2451674481, 11607766796, 39409655397, 99210044230, 189140737166, 276598798316, 312225423784, 243173248593, 9188870, 164575759, 1493752862, 8675617303, 34966048959, 102150126869, 222158132445, 365598417325, 459245078273, 439008819327, 10624953, 143456667, 1119373958, 5809783138, 21366608519, 57778023732, 117580529295, 182648900490, 218150960287, 177902569987, 2595298, 61684621, 640185462, 4124555883, 18155070924, 57335385848, 133803772822, 234957048182, 313527923111, 318710634746, 9397828, 130520467, 1014104884, 5244270244, 19258025365, 52108253522, 106310270300, 165844386178, 199237016940, 181771742918, 3586456, 74116716, 744680814, 4689250406, 20263078263, 63004900671, 145073967753, 251761555630, 332442362382, 334761066278, 3167118, 51738640, 451936649, 2570236518, 10246405782, 29831876174, 65061079144, 107952976444, 137392068478, 132263836612, 1026705, 27061361, 312384540, 2188893686, 10352564444, 34856893544, 86248342989, 159915124479, 224591379081, 239780557337]
def cert41_r18 : List ℕ := [126391097, 1504236489, 10909091842, 54425410355, 197185092754, 535922997401, 1115804834393, 1803544389442, 2280108163298, 1970185379173, 38908388, 702660659, 6560040969, 39846343478, 170374642432, 534901882824, 1265817349821, 2295758559558, 3222552868644, 3490075535445, 44475435, 609546080, 4917915583, 26805593089, 104911882234, 305572201730, 677722258309, 1161449730793, 1551048836966, 1400336482080, 11017265, 262067771, 2783333048, 18677603226, 86929653683, 294206964364, 745262393193, 1439079533489, 2141532913332, 2465752265660, 39290097, 554918492, 4461055738, 24228811442, 94659088455, 275735875455, 612659040710, 1053496085252, 1413667717698, 1453652569977, 15129128, 314133769, 3235651648, 21248639772, 97177383840, 324040273686, 810324459915, 1547032927142, 2278925103646, 2600089571090, 13220251, 218361539, 1964700708, 11693898441, 49456018464, 154635089023, 366497711697, 668990250789, 949284832070, 1028292088131, 4351226, 114258920, 1344738946, 9785056722, 48811920264, 175741231217, 471061799336, 958645235017, 1498776072896, 1809902668304]
def cert41_r19 : List ℕ := [533852479, 6476900542, 48621377117, 254395721698, 977708235000, 2848485224467, 6422463492206, 11360379249254, 15894646373376, 15016664087627, 165405064, 3013963019, 28884282027, 182757922353, 824482182509, 2762884641256, 7056098837754, 13965727227410, 21648496342706, 26173905889219, 187323097, 2604465956, 21667358858, 123475320373, 511333902177, 1593058821587, 3818968563646, 7149925474486, 10551074587850, 10396865254473, 46936614, 1118879634, 12143056802, 84571654523, 414045285514, 1491875016121, 4069304809211, 8557830250240, 14037482618122, 18044349437879, 165299485, 2372196633, 19676029959, 111740886644, 461831489019, 1438384615411, 3452447064439, 6480925133214, 9601963980942, 10962921946560, 64115907, 1338421198, 14108857034, 96268550205, 463507953563, 1646519454855, 4435811008588, 9226825487400, 14986770293630, 19095014213473, 55492700, 927106551, 8572862482, 53184444946, 237324732232, 791620702011, 2022763817596, 4023513915784, 6293111014580, 7558670498038, 18474328, 484900957, 5813830580, 43789429628, 229253236095, 876980730634, 2526579513969, 5590376130202, 9618387505174, 12952317568840]
def cert41_r20 : List ℕ := [2267094133, 28009595969, 217049959903, 1186176693607, 4811202958997, 14934275362086, 36205015756110, 69499189720868, 106552997680791, 108791648852961, 705944275, 12982246257, 127486670479, 837409093343, 3967329275936, 14108027497092, 38614536538594, 82720536045240, 140221095629496, 187005206044715, 793127696, 11183443389, 95709883940, 568084501225, 2476984861548, 8205493972013, 21112926672332, 42828306648743, 69160129019292, 73540759965202, 200590618, 4798015290, 53144873360, 382985691029, 1963648212112, 7490535151358, 21851802767348, 49646499388535, 88901969001896, 126090257299164, 699257543, 10190121104, 86996522705, 514659303195, 2239344061560, 7413560283232, 19089932195683, 38804668806624, 62869249192746, 78733712692928, 272709960, 5729165239, 61719369053, 436178537892, 2201001975014, 8282209816460, 23874629477664, 53670061695258, 95195127858778, 133863942547474, 234259711, 3957605301, 37533761250, 241857390556, 1133426162587, 4010313025399, 10973207210565, 23596029097583, 40296312930698, 53029771898324, 78742665, 2068023037, 25234222694, 196184847862, 1073395624685, 4339066461110, 13347435277415, 31855679507017, 59745377672622, 88687066848088]
def cert41_r21 : List ℕ := [9674171150, 121603536030, 970422902258, 5519962233433, 23524673874917, 77391234671467, 200496478522487, 414709136421472, 690922138675393, 755168603448365, 3023907300, 56132423406, 563953738381, 3834458926509, 19000686004799, 71343017157334, 208032254175971, 478977608969864, 880594048391354, 1282623996636405, 3374743727, 48235028025, 423789047785, 2611362812657, 11937591514296, 41833476960955, 114837080558048, 250636621754180, 439265661509874, 499409954031966, 860072833, 20658023228, 233264904856, 1734843656037, 9280037637697, 37296741158158, 115694255846580, 282026817560252, 546880687726556, 847502685962658, 2973038408, 43964880634, 385528472608, 2368122417332, 10802118021883, 37820835094111, 103861855153882, 227039278060812, 398993819076395, 542570948207963, 1164474270, 24628411546, 270789281516, 1976705084319, 10413565901671, 41307329467577, 126667875230855, 305623249204360, 587177648505122, 902420249659737, 993718314, 16975176993, 164836215979, 1099924949554, 5391703265914, 20136662197031, 58660758563051, 135439535476958, 250536904058466, 357693115285554, 336566657, 8857853387, 109913605298, 879952216503, 5013317577606, 21315360915621, 69612759071406, 178004971718520, 361028213995052, 585126162257108]
def cert41_r22 : List ℕ := [41464002674, 529816611582, 4345135438518, 25647191203903, 114402794430789, 397055651501060, 1093415964116356, 2422055653860088, 4353794649699337, 5054299985019217, 12997934806, 243549329092, 2499948511077, 17549922843849, 90641089915485, 357797464586460, 1105793790392276, 2719993894614468, 5385728819970057, 8496053441997369, 14422954918, 208874503491, 1880649041674, 11996455164998, 57284217379828, 211412629455164, 615940043876718, 1437667496909590, 2715501068861488, 3275878266773716, 3698987089, 89270547833, 1026572984856, 7861481364274, 43729173868794, 184395800622021, 605175438857054, 1573540047727216, 3281448650016492, 5510842218943355, 12698078450, 190434037886, 1712112600075, 10888797800581, 51879781039658, 191259611708517, 557262984527259, 1302215478089794, 2465202932458083, 3609308787151517, 4989573522, 106280415073, 1191285524032, 8961224095707, 49121071094080, 204533665721011, 663838607785118, 1708982540040330, 3531993047435862, 5883949278716440, 4234816560, 73127867813, 725947003894, 5003260421335, 25563835620687, 100347847271106, 309661554523741, 763194775719060, 1518809788550862, 2333058989231054, 1443357874, 38093343006, 480300624357, 3951374789014, 23367942717509, 104078318939326, 359106454094361, 978155989515200, 2130888950673664, 3740400847325010]
def cert41_r23 : List ℕ := [178430004525, 2315827855145, 19483072110083, 119013290987715, 553775516248775, 2019528885648440, 5884147002948859, 13884450368549174, 26762718276754335, 32783134962553937, 56051198680, 1060093353289, 11103677777703, 80302192269905, 430956176317628, 1781676569357301, 5809969721045249, 15188367617962894, 32194519845036381, 54614031950640718, 61893459447, 907788828507, 8362989495119, 55087736483660, 273881425055416, 1060354441630600, 3263847910944259, 8104562743278502, 16398256850064322, 20857130041151115, 15956109161, 387073622953, 4528900353747, 35640723089623, 205561126918434, 906141816433344, 3132704920879258, 8644011878118184, 19271353030940116, 34826916507799647, 54461937480, 827827878154, 7618449890269, 50042197997347, 248240998394026, 959897000433794, 2954062870596152, 7341259302983188, 14881573018143950, 23289876896685980, 21452237477, 460261712585, 5253904149009, 40642050756819, 231123917898966, 1006493648944469, 3442378941062782, 9407226119301848, 20790239653073158, 37278556876224125, 18121942007, 316266993331, 3205367077854, 22765158555802, 120871327777894, 496821821325807, 1616923912810957, 4232323027370578, 9008157263514786, 14783670204595051, 6207819894, 164418435955, 2105001801272, 17763330529306, 108745449831850, 505578779702972, 1835125905750124, 5298034813576220, 12324654154101890, 23269632335040524]
def cert41_r24 : List ℕ := [770657090747, 10152396151387, 87477075892317, 551710399798538, 2669905741061484, 10194706738013189, 31298990109960631, 78305659785864370, 160980425655744017, 206922838807895476, 242450231507, 4627818605404, 49407810093995, 367383328126516, 2043202357115458, 8817443671137236, 30219298849903425, 83576452503038154, 188655543731293041, 342033511388970950, 266597766464, 3958399250626, 37260451708758, 252894288339107, 1305366568859849, 5283465316816697, 17113133722024762, 45000139448268891, 97020628255058324, 129406958969590775, 69022792000, 1683558733996, 20025271254201, 161662089377740, 964341871563071, 4429657760391501, 16070257076906136, 46846704755549426, 111082588705820237, 214714769113965670, 234481203205, 3610402411639, 33962671096220, 229902233145406, 1184047175824023, 4785937147572144, 15495322178999849, 40766934710506176, 88030056108302784, 146354405034985371, 92521719190, 1999695626367, 23224589468238, 184412636028449, 1085196208587850, 4926483197484400, 17687235595437645, 51079142909613481, 120091462157647367, 230366498193381790, 77849568608, 1372712020068, 14186752300326, 103620349422149, 570171011547133, 2445938810037794, 8363049089887461, 23145127453220203, 52418184502401124, 91353656429955200, 26778682977, 712064339852, 9250520443732, 79942084306208, 505393157550238, 2445104292841127, 9301728943686345, 28338303976522904, 70038613582288875, 141392492129994884]
def cert41_r25 : List ℕ := [3339805871016, 44628009585289, 393264997336010, 2555489691673071, 12827928407998269, 51124914447821556, 164792140053065456, 435337941026533604, 950006098135271523, 1275313222812270645, 1051729057644, 20257562793497, 220225237943584, 1680725487948244, 9663610512809044, 43403519445313760, 155794191918161190, 454013068235108040, 1086350919084225741, 2093725459275095305, 1152313149901, 17312875346738, 166307037997847, 1160797691958401, 6204933280078265, 26175603564196384, 88899595886235806, 246552280014781197, 563799351379381761, 784971093604385090, 299384063318, 7343656698465, 88731114568630, 733674442733748, 4516290400189713, 21556318262667652, 81787602604666372, 250897938705931810, 629900961400106334, 1295393572359946308, 1013107322254, 15793322079045, 151665100743103, 1055978613911366, 5632201826101996, 23725258507327367, 80530439369014481, 223400401248766580, 511518081675939582, 898592319583903484, 400234219581, 8714106643592, 102882328550534, 837198558437560, 5086311621039252, 24002163002005474, 90150823361083757, 274043669230700982, 682325325011637995, 1392840300692426477, 335620558464, 5977578543086, 62927680947581, 471842100679806, 2684264818139767, 11982831517631118, 42896513876139096, 125030235002749215, 299950061164696878, 552224945044435006, 115832100035, 3093408651489, 40753191410205, 360152866661598, 2346291240848828, 11780108894041063, 46813452599848510, 149922691705063687, 391926474546487074, 841617596369497719]
def cert41_r26 : List ℕ := [14518983114087, 196666864580617, 1770121795389577, 11829194208289087, 61448430549575350, 254898217684359227, 859839697825161182, 2389706736723973847, 5512391733861142962, 7696828319583193175, 4574638731606, 88897893159037, 983185722581235, 7689439090152377, 45610627819082605, 212650194203590608, 796953657191192174, 2438491386209621436, 6159902603839880489, 12561247961986232591, 4996558523207, 75932407863202, 743528423631064, 5327796495448858, 29426360767989785, 129029538518652705, 458051778498817507, 1335016818465915161, 3224644663580882773, 4667907520157752218, 1301883669175, 32118507559844, 393932728922898, 3331505894063284, 21120735375282636, 104486782819677207, 413361205765184505, 1329781805841767020, 3520724998609365502, 7667498327537344426, 4391534928660, 69277107307446, 678375807658380, 4849705414900909, 26727754100428628, 117019972813942629, 415114765864361962, 1209937341232868290, 2925708026481138908, 5405395699306863214, 1736202218710, 38078897453984, 456662469658949, 3802761396867068, 23803909199980803, 116468439803870418, 456257702955054627, 1454814699112765669, 3820725070434299606, 8260981400011858639, 1451697213219, 26108229258422, 279694684611680, 2149510287258626, 12615695814960127, 58453145507132014, 218419120317766214, 668137417211615185, 1691150531500201102, 3274064978743819493, 502370591315, 13477513224022, 179952644187811, 1624212620517498, 10883169226746243, 56567087818652999, 234135351765291399, 785537312206611785, 2163587180158812630, 4919550357256621513]
def cert41_r27 : List ℕ := [63300256447047, 868676854005726, 7976671949894863, 54728316828161056, 293577794771379268, 1264353585829475464, 4450528934836485449, 12970468588729882204, 31507906957561915887, 45596747718589171070, 19948553137743, 391032695638504, 4396016810806186, 35183611822408364, 214889685736536024, 1037552672531919636, 4048723759646073792, 12965784977071095631, 34453463345497856137, 74028258035250356244, 21730023220938, 333887744285683, 3329372017293997, 24453655676588471, 139272351393143932, 633219002572678745, 2343021089892001322, 7153473518148723793, 18184456355413565701, 27274390845885785925, 5675044458437, 140824229426803, 1752104965027640, 15136456506415420, 98652534149798781, 504710714303465571, 2076354128680521617, 6983056901718330893, 19428325438044355569, 44623080527112280606, 19093621845693, 304658379585347, 3038872275710466, 22271940816412276, 126577691667099419, 574607470256607790, 2124341766904303191, 6484991477949948639, 16500492460634618734, 31930370619270449217, 7551563464544, 166825761358679, 2030736229226507, 17282566812788354, 111261031433518348, 563153829354715056, 2294766765301130071, 7651202400836222272, 21119859579645864169, 48167970091760351983, 6298442192382, 114349357615428, 1245512067977008, 9796763542066104, 59206398532784563, 284063417481602333, 1104929305602331924, 3536211608571684193, 9410168286497930456, 19080775509885344919, 2184276700933, 58877131925883, 796313117556983, 7332079264026987, 50445281486275949, 270847463042390092, 1164590876655788774, 4080889973521089670, 11801038378121653555, 28298146640774639551]
def cert41_r28 : List ℕ := [276719756253706, 3845178729399553, 35984573628070606, 253100156473989447, 1399371961613817535, 6242901803781763309, 22871469885885609875, 69691559718715572156, 177685946000901584745, 265684716767930100538, 87197616628093, 1723788354125058, 19683411544581670, 161010903287352317, 1010863367018309996, 5043897079474066314, 20442671465428397670, 68324368775915928848, 190365313994781749894, 429392551621599029724, 94764918498573, 1471656648490155, 14930093405595101, 112245713457694568, 658014140787397208, 3095356359598868228, 11907715091227877623, 37974045598654005043, 101258665518719199518, 156889175317115972271, 24795031140974, 618879761892575, 7806189701200667, 68810669581695719, 460319384828067789, 2430511867440748023, 10372946724698762304, 36369123749321624052, 105995144222653900646, 255810666497878305487, 83248809584790, 1342958359229020, 13632398310345279, 102284617411270469, 598379409158484712, 2810373738869310392, 10801158952843954341, 34435506260283537076, 91897623868860749859, 185586376056899299338, 32927282026663, 732625829576532, 9046135294857991, 78588418412055213, 519481151063386321, 2714501673173239040, 11477801033394444400, 39905328092578803774, 115408123742624400746, 276621671465855048974, 27405067679375, 502117041391861, 5556188956034123, 44671589165325528, 277514997725946604, 1375854602419087029, 5557304935448667255, 18555905638439577625, 51749312213324975956, 109510253166455987801, 9519891540165, 257851816404132, 3530811902128375, 33130142251013761, 233687595734148036, 1293562330644430568, 5764509585047499106, 21039833275281445992, 63681651132855805695, 160463236102852850134]
def cert41_r29 : List ℕ := [1212719294069784, 17054603940069953, 162503904273435370, 1170133231820706043, 6656708621788579368, 30699710657324950986, 116785228313387039683, 371079027941432250145, 989994607567655035222, 1525336575907966813213, 382012107544325, 7614525108998648, 88251853353782107, 736979971042459942, 4748813011934652159, 24440605244178495714, 102653966097892711341, 357156949398526745094, 1040370488314534596201, 2455404564191211127806, 414336725263219, 6500877119946645, 67043962626354757, 515281993296673380, 3104154832759380492, 15078128270766097951, 60168177838743868531, 199901221210479098334, 557491178538382361044, 889927140825676215857, 108569570244329, 2725695470145471, 34834772173460595, 312993003807534507, 2145996397212785861, 11672938267637278349, 51568972159546673476, 188026754614452384270, 572402225142840597114, 1446820598537406879774, 363917372881799, 5932884456406410, 61236952256176887, 469779044933994040, 2824346388393469295, 13697034211887957154, 54600940234569837168, 181330069845945508549, 506067188490314835643, 1063128528385212464901, 143912333550446, 3224579437267658, 40362389201349903, 357561064862916014, 2423246453058243323, 13048297061997510751, 57125636362157365541, 206582257679915872012, 624171346636005456209, 1567125018561223287276, 119559949639547, 2210096360022277, 24826819517178498, 203792666146186055, 1299389908654855284, 6644201752655081248, 27806530042966256178, 96623831163902269022, 281596979089348729259, 619953651556367377922, 41585516317741, 1131902063966163, 15684580492330935, 149835649850676738, 1082053875101954719, 6164295298490078957, 28409720817745718684, 107740967528620536132, 340366279620815562240, 898317980704542742982]
def cert41_r30 : List ℕ := [5327140545314012, 75783713545706681, 734585292996728882, 5408455523345536839, 31608524740035620881, 150416805171269511673, 592888344589426272445, 1959758845913105583033, 5455964626909692205790, 8641359782927803324619, 1677160424606265, 33700350186659041, 396184810431512961, 3374071390411582578, 22282737492189399616, 118086546247728365071, 512953079120506746086, 1853536773969746863755, 5629990889296704348677, 13861908891800272162492, 1815953825430999, 28776057801919039, 301452357250093639, 2365835923002840751, 14624165309323263200, 73219435637266421542, 302445434926026429301, 1044396204136560392005, 3038102618920861475243, 4984912775305216174693, 476377342022589, 12029064551740516, 155682582655084984, 1424487140493381884, 9997095225309565272, 55926956248127575065, 255259258233746718091, 965676659276553345386, 3062862952007705911784, 8084189629447699542878, 1594731401614109, 26263860450682710, 275424886676286078, 2157868960490383462, 13312634836586397512, 66545837535226678227, 274579510312783197724, 947675171751238746263, 2758601073222148626662, 6011106235981367572442, 630385197034194, 14222423769164511, 180364968536669149, 1627727796816840309, 11294962729366156343, 62568003115296152363, 283061002109033017534, 1062295928202648097572, 3344594847463119594141, 8770082347514078178112, 522906295507548, 9749478885599664, 111105307389907468, 930153731904023239, 6078426227076374240, 32001217768375542653, 138488216536693918307, 499665125823222024611, 1517821379506154440762, 3466641143044306053789, 182050045257435, 4979650154350137, 69795475251651889, 678245585530193131, 5008414522146512221, 29317413912103640150, 139472188987339732407, 548370194430233491136, 1803594496103959493326, 4971446118624967384712]
def cert41_r31 : List ℕ := [23451841337733091, 337339617458802369, 3323771819190403101, 24993856503858741374, 149849389827230846132, 734569456410778745365, 2994281215753395208105, 10273702991009791903295, 29772529404288595400170, 48370412774429917792132, 7378133149505845, 149419944857575446, 1780709283261287499, 15451146016177946210, 104449680561474231243, 569067659014905542641, 2551855979591063937055, 9556693371478478305418, 30196633007244788068313, 77355627068291215341839, 7976937662568708, 127622057812714833, 1357086430430590666, 10864271842982129849, 68815838259455577718, 354558473087845740289, 1513181684999434285849, 5419407372930301893856, 16403900428576762443218, 27608155237350756543099, 2094346762855188, 53188370356897897, 696758616915197010, 6486704880148832816, 46541630469783584574, 267383092031609415995, 1258556624972446276526, 4930054251183810012997, 16253680622984686919604, 44678071365773599549020, 7004300969920277, 116488364702285999, 1240254167160607565, 9913297017185361260, 62673789145982139914, 322394613651222897241, 1374344775128930895275, 4919137043592785465319, 14899251136089249001255, 33589224190934472041578, 2767119306989301, 62853258158722469, 807142639153725713, 7413964254692871068, 52611527941632087179, 299365045716680741387, 1397011826121919853561, 5429679953188590502660, 17772393955591719822480, 48540057962201912917250, 2292331167453588, 43097453521113143, 497940062258838178, 4247458003401401258, 28411583598129051107, 153767652420026825079, 686851085045167143999, 2567777556572886884783, 8111038434341681124418, 19170067975681483104598, 798602307183376, 21952390686860066, 311093571114582155, 3072724060231347097, 23175186839188340873, 139190890670412832835, 682335009299646878321, 2775773382418725315555, 9483250121741728363271, 27228230323968141512821]
def cert41_r32 : List ℕ := [103454652922870983, 1504073798818350932, 15052601725775272761, 115488272835998697691, 709394435713036733439, 3576707671304212857570, 15050810865209584684662, 53497744510205825144332, 161011261827904535418181, 267824484407390901561282, 32519669867773880, 663620346386094245, 8012766073136928808, 70775388587713140040, 489165659609304027795, 2736007780817037312553, 12644359407355058991498, 48982995668243564419486, 160657080088515944675928, 427167632130535346989041, 35114608586920926, 567025127917591990, 6116413169120167836, 49900190673297839569, 323486106560100349772, 1712592586238780854811, 7538639351854875056534, 27948000994819333032837, 87829561555727112270185, 151342105954335430072360, 9224822584478906, 235604381800541465, 3122520974279234024, 29554750241908054624, 216557381395650771687, 1275899692235166927343, 6183423572434039071131, 25033755451608358096216, 85607393064664614547516, 244474347684533313339476, 30829974487238936, 517589536803616751, 5591240664768068415, 45549483622488378184, 294744072908741764959, 1557936185814389365381, 6849774310770143433166, 25376533557832729353873, 79799558774021653677196, 185695202254254516602454, 12170677911702122, 278281718100651847, 3616894523225356387, 33787239389660262646, 244922152506731522194, 1429553380088711800355, 6870058957746448377112, 27601232764315777148943, 93724175908889249407705, 265975472714568246854879, 10071284425423896, 190881712595036626, 2234655475515400406, 19404821770476750341, 132708445452370124957, 737299033848694318576, 3393679875091335718659, 13121199934085992469228, 43007042675675561269675, 104943807654685805454941, 3510089310494336, 96962774529042690, 1388743304829598001, 13931899400827075554, 107212607241353222850, 659815422420169156557, 3327727355103334536515, 13981066903877279326960, 49513104268071294035503, 147728197622190456835885]
def cert41_r33 : List ℕ := [457256693290237768, 6716434246124715025, 68228436521770334194, 533587904741504202324, 3354043362250237686473, 17368824071093140474205, 75328951757518262805504, 276877852682051789150499, 863648289492349019597707, 1468331133423169492101765, 143591992032979435, 2952066637088168484, 36094519311271069070, 324283132778177595401, 2289089045353909995059, 13126863633518838994082, 62425522217966906298589, 249717161014918169614058, 848490457682813329070977, 2336431858477845955137658, 154883579436360754, 2523556732843210604, 27596861834289609276, 229243203471262344798, 1519234903984849520016, 8253377577801896915261, 37413029336834811491953, 143319190476751171088409, 466667055632756730087817, 821925413536136732520363, 40704243714403604, 1045412447804621668, 14011268582042870534, 134729680667730483784, 1007170126358215215844, 6077910659365612268202, 30282802603561849378215, 126494201929881844663775, 447818455799907476165585, 1325692792243580800930083, 135974322790644863, 2303668467995090040, 25233061944116646746, 209329029222624039300, 1384823756746052598965, 7511275547443590931357, 34007885724685893846283, 130175910451014033239978, 424149082094869869657927, 1016660458454346728644432, 53631708662470750, 1234235063006871580, 16228432486392483292, 154057969222759424692, 1139625923344522866267, 6814552302240235633088, 33675128815156493156440, 139613284285072720576637, 490861645492906695130520, 1444176357358376772604778, 44339431171399832, 846968940889533287, 10041563653117535315, 88693875058605296053, 619498428870957015652, 3528535766429698903613, 16710555202762861909819, 66703819370716605256718, 226418711066819417946754, 569253408259260470229537, 15456532611701997, 429062094821498389, 6208428274503550706, 63216922288227911429, 495897253293713710459, 3123439422741828801564, 16183387248090263843766, 70104059990889587725565, 256866136272528514507389, 794667260262733753308183]
def cert41_r34 : List ℕ := [2024689779783204396, 30035685585930545624, 309510920369522841503, 2465206915142629531248, 15840005427454640577577, 84139776777056446870704, 375546460505012256151740, 1425000327901448576815785, 4597920845818285644826466, 7977738554888901297157317, 635124187828664412, 13151941583224534813, 162759527753016451859, 1486246578857545275270, 10704553196778938799251, 62861208529439286099419, 307181599504881876989558, 1266843713431394653445410, 4451204778350229649820559, 12668291707347011391033805, 684445881755364576, 11249016314013179012, 124644013812829309532, 1053389065195872226333, 7129213019388557092117, 39693055704772365468266, 185025122619306883532781, 731183239981164384112024, 2462251011441378907767912, 4426024385734375963241568, 179910414347159770, 4646105589682499928, 62946216694480198060, 614507251596132714927, 4682319220351474120899, 28908255556255752529349, 147877496924160647441508, 636320058042427570475239, 2328006959992506371949239, 7129619791897659102320880, 600848685323217203, 10269349568536100712, 113991456716254286773, 962193993352723200989, 6501003445123829479257, 36138820112216127149819, 168250161680097148572380, 664349487672455127868650, 2238733760872132307433241, 5516901739076177795908107, 236758979705654308, 5483085376688715509, 72902579435410504401, 702813594502795966485, 5300473257840378587739, 32433077028691972535715, 164579819602766312404770, 703009717308427875102352, 2554648475130845403453014, 7776460334173067650761183, 195587823150764358, 3764557003798596630, 45177099596980312082, 405581014555325308392, 2890377914482057564442, 16857693267510573919323, 82027120177564170053631, 337509224347029676622352, 1184298903839297222005586, 3062103717212381739703848, 68182627398501511, 1901879637862189971, 27792976087884075774, 287064404218353904124, 2293404723282758499684, 14767461186745047641057, 78501528892913481319570, 350081194399550577229799, 1324838173536189207287851, 4241420171549122644571397]
def cert41_r35 : List ℕ := [8980507009329455828, 134502455517402269867, 1405165705946155131458, 11389204787818611855093, 74730565849889934786057, 406697260674403724437255, 1865568743907681202190923, 7296579781454465769826509, 24310812235677403886555658, 42988517959653673429507437, 2813806033914482168, 58678077215997813582, 734643503437391887004, 6813722607017436825366, 50027570989976100719989, 300510682769727153257187, 1507030913196448557989268, 6398110514987545517975730, 23207989425003511585359673, 68141735188221312390348222, 3030006384513980186, 50218890929343065661, 563519832314223478512, 4841536689355752161052, 33430672381041899859459, 190539526847937252090581, 912113774274523877574904, 3712834509849828946701554, 12908318518382086308169248, 23649426037827424729554844, 796476574871724960, 20679993006353430715, 283110008623839305872, 2804227000030659233865, 21760722030037985919978, 137304487093584870835328, 720211553417543202112140, 3187931352607895886859284, 12033400561074162434008940, 38054601528738443255850614, 2659813967611868808, 45847441136766949245, 515458075291694373799, 4423723942122714099880, 30496012118233754183346, 173545543930729312346951, 829729045316389866111421, 3374572101342737363402493, 11740969665501358524908220, 29695155886404427982838147, 1046960491723621831, 24396482679441935927, 327874487523957546935, 3207861876034926423797, 24644031869643285048934, 154141555820757696173319, 802189862901455117869400, 3525349599360193096552699, 13219047611936650695825595, 41555887592708261238632259, 864356296102524346, 16759478199798203286, 203485352411005186532, 1855486547299314448852, 13479428556532036154276, 80412843500768149210631, 401503930804495648971904, 1700405917567059485561552, 6157761269457477234304414, 16345902149065920345279599, 301277503084284394, 8444095373567528053, 124580494416683558825, 1304474806606011641619, 10605465249451932864510, 69742250489629780171477, 379905365010869364935750, 1741697458745859315985756, 6796808380286725719007427, 22476545368134205473013574]
def cert41_r36 : List ℕ := [39897570182021364562, 603093257116810453552, 6384184180967525446442, 52618354292020521271532, 352242664043336819592104, 1961843042936939039590158, 9237076108126298718408153, 37186259266185722203763217, 127729396827269197219083644, 229900098287668590513241396, 12485389793163165185, 262151287045987913780, 3319037544415181371633, 31246889240470638866529, 233677356266402458878971, 1434368830685042109431410, 7373183471772768307784755, 32180773182704494409069945, 120322038163476928150548363, 363850337824927330224393826, 13436212132140041939, 224509434885131491686, 2550069378307459667736, 22257820133681733134282, 156664302396080046364617, 913095867353869303023204, 4483276096194813532506363, 18772002946749436433802617, 67273599959792382002064441, 125468194163222242545876819, 3531483072706804723, 92180137324518837365, 1274704881030673009635, 12803134000706291890918, 101102515318282639260702, 651329174736336384624341, 3499210788753993758936854, 15911813388125114043971786, 61875492317603386324570326, 201713409747933347406886507, 11794313043243937996, 204974845776644021445, 2332989742116947101911, 20342736604219595698921, 142961064234702084186505, 831966080283996913200488, 4079807600548260637874633, 17067289953546141047982430, 61213491957122926759717570, 158649054808555901291770990, 4637210720788724076, 108709828200151983402, 1476201760218774132923, 14648916749731849145073, 114545167608711623444941, 731629177759823075613653, 3900431370219237871192045, 17611652932736424278302476, 68041276345337582860408506, 220517765292156308852721435, 3826482959385705146, 74725366895082201522, 917528724873759280760, 8492393530324474179301, 62837158100466297174354, 383035408352602008705346, 1960169341633589202612953, 8533091190149791913247882, 31842484941913973575739026, 86645746646022116727583646, 1333389219038887048, 37548550755149387026, 559109938724387595546, 5931853601044102025906, 49040296585696587617067, 329042471507899574750171, 1834641462031410464643425, 8635606805931877528050905, 34699710623045018431429071, 118330286222038970619605461]
def cert41_r37 : List ℕ := [177524311939369175221, 2707513938333553034849, 29026574521613075565314, 243105286220536935245071, 1658920673445467221854235, 9446158522194778287498829, 45598363357024970962583630, 188697511260409431825719482, 667191001034253160455312680, 1220968691204054256251759654, 55481764611088976103, 1172704399261790518879, 15008407702177563526413, 143337155834757038630684, 1090982110049732233160648, 6836692322829930588779227, 35982675867472694783760066, 161250698915015306455921783, 620576461357925245221361812, 1929746565546077750798975352, 59676118138420825882, 1005041123789116359807, 11549956096190031908634, 102350272110791321524845, 733747698042813170192111, 4368911201696480421371806, 21977329536635890174398045, 94534711838950045641945478, 348705390399268281431182728, 661306729056612445626587200, 15681156206704965891, 411451226393643356558, 5745266735295613684316, 58483166874968389684400, 469619715099507680107280, 3086173185389018837851679, 16963718739180361655775169, 79148088685405316988331631, 316633787062739127293531594, 1062403060665984361142225089, 52382959975184529747, 917627504137982897079, 10568466269545505185407, 93568465257873866956136, 669785263842230438609136, 3982131893931720427492643, 20006471453521048175214476, 85977292028789283639026070, 317418467439636341982465169, 841801871103342046107267229, 20570852573432223161, 485083951116151488062, 6653253171175780650684, 66927474686613028223431, 532267241107998587506909, 3468599059119762344069748, 18922272409565463574308084, 87677743715512695706964006, 348523302878880390070175513, 1162671648520673290139014692, 16967695204846846662, 333657267414497175713, 4141463831547783006422, 38885728393726157702571, 292827771848750710650519, 1822191859804568373272864, 9546911927039012979090762, 42666303219823357769217620, 163832908612270318804409170, 456330696188551358279398093, 5910339435746048795, 167212521933638068675, 2512172415950813470028, 26991819526251605827748, 226758182704148108618327, 1551017147985814692010032, 8842705540190371127910952, 42682697192904643389262833, 176358594742479435252879198, 619210419234557824593550421]
def cert41_r38 : List ℕ := [791043840215226392294, 12169189040575716740877, 132064394688720296704977, 1123240605331570095653958, 7806996789620484799076431, 45405756991136854677163414, 224470377648121582079108318, 953707588023104773444150550, 3466329091406793166149971131, 6442956238766325748973691419, 246892901692184927104, 5252403925985120481574, 67924569651340316496947, 657719470270305510097488, 5091391937387010594847852, 32543880833132262568336700, 175196868092827233313877789, 805185966470116879467008506, 3185386419732704646235830272, 10171205454047692639979422109, 265447830919356755905, 4504891829826834222554, 52357170955418607613513, 470764392441371228950841, 3434803954666794072787514, 20874366348208574302716724, 107468447323035778585661246, 474331443955379050871809974, 1798423900575670350005830220, 3464590082607713398366475125, 69727996574066156873, 1838925731699346416516, 25920049769221560016339, 267270756252889355594285, 2180937370382801874264386, 14607949654106400808564207, 82071473119810297303577969, 392454890454075394163745433, 1613121004371460569901255706, 5562699914299466236483346902, 233006076550458151324, 4113224414145801705052, 47915200561385982645455, 430477424279084612967482, 3136345225550493428890638, 19032753628519908331292939, 97863890069522374622621752, 431529249399922404027984961, 1637715672567603143958315757, 4438482719142310412727409498, 91387155414439569447, 2167410384669183197569, 30015889051741008470107, 305919493507049548391637, 2472795043145906797651555, 16426885446678059680124297, 91609313303244044278624606, 435100792363803633983478603, 1777225885903376645303470105, 6093819773460124035770768019, 75357274345125791773, 1491849624527885508138, 18711715181668405309315, 178128661817245356802195, 1364200852128080561508636, 8658451800227820109522876, 46396132662901751089396699, 212623848800171614460450323, 839021977986362771354991431, 2389048967184604215493526611, 26236334193050675627, 745672658606743387576, 11300085859182907506743, 122899504044347263472343, 1048503146357014403049456, 7305125699804139889723901, 42544975321103839675940673, 210358068719668391859008943, 892627810542374370059497343, 3222258258843303254613953791]
def cert41_r39 : List ℕ := [3529740358541492237738, 54756053559024241914577, 601261140426797989931574, 5190141000873977177964044, 36715374517983830906342219, 217916978929718624929466239, 1102190879301787985523211182, 4802416727901273151619078832, 17919370397563823290329514340, 33798179696555950649837092448, 1100142893823684307786, 23552405019787048349404, 307661416918837468495029, 3018924771040638926306891, 23751694235098139677336388, 154731518136650060904392319, 851203346875150396158460076, 4007707419939659302026756491, 16278038845865573187879792689, 53301911689247891076899061386, 1182442094638342767754, 20216601531337139954305, 237532343371364924557323, 2165843681637507775498972, 16071606172033091385879019, 99606610148500370733520281, 524321413148835033624866461, 2371935982914514897303751231, 9232239286728625760971083898, 18050142127882218024864388355, 310468511556718298144, 8229013036525645802779, 117048817649330056915281, 1222003720469411210466843, 10126683717094783608161787, 69079265653372005237001553, 396327767368198125554505347, 1940322109716578301188518556, 8184530622769862148748228783, 28967867425620918644316338851, 1037936741907411319398, 18459529708468248541849, 217410557306621450424375, 1980949039941936218953370, 14679348802609370999675729, 90848026551276612639424397, 477616883565217932638486221, 2158560800234170468304145163, 8410609065632719465296960459, 23265877203953516201338914931, 406561289540334054767, 9696465353901759876849, 135543079874329184100949, 1398969941666787926772742, 11485956438328052396337572, 77720493586111972278153685, 442673642959342342653197022, 2152827047074701855441196592, 9025106011032270724188532963, 31764023659860946006482991217, 335175827493422912778, 6678993389019603551848, 84621038286166348268922, 816312369418900752174978, 6353776473743856531597026, 41098057327364571058332831, 225022236445161051000520146, 1056326254852300520924794622, 4278331239356585364942641333, 12438834901854310554756907953, 116627494778560987490, 3329676400994137381215, 50882799575032386916109, 559930484172594570634512, 4848219199174221110905934, 34381022529385804277010445, 204363782603311277030834461, 1033981672264710319473480225, 4500744896654808925842836147, 16681879546322120312158218607]
def cert41_r40 : List ℕ := [15770846637714681796538, 246637416767875659329152, 2739154594772185309988650, 23983863749197028104761222, 172561933352045982362116528, 1044357728916181583988312269, 5399160296842569198248409651, 24100012232359013883261381299, 92207272127796265127823626991, 176327401493047700412767367011, 4908463543018447910465, 105729549927404138627815, 1394627185311109134414157, 13860947172515683874085174, 110767055292172245818230694, 734881561617424319342715688, 4127489123347757598588206246, 19888644121156988831656069230, 82843038285401734757017228412, 277839916806558175261634085716, 5274390329461182347381, 90829994539103974672154, 1078461097622351073049231, 9966890615893330401153843, 75169155493538675899520026, 474727028151061903330740377, 2552702747632088182654728474, 11823960096919946123912752589, 47189983684463095711155278555, 93555493911178055445815166447, 1384152562941985214872, 36867517139136002519680, 529036508002778834416798, 5589703564020251738980771, 47014443486134205002760116, 326386050382264148949225870, 1910607523200847095802978178, 9567273015157464380127006212, 41368440354114762740255283485, 150091312202291302920091596845, 4629883252365176545524, 82938341831176466809505, 987231015924446748690584, 9117988329260251562697538, 68676134524996586687949542, 433115565819450656417537165, 2326042723243307067515529816, 10763518374017870835327506581, 43007533391270328931855142352, 121297500629233238204945460863, 1811120726669655710869, 43431793140762381558333, 612624006623326790344182, 6400338267307891641541739, 53343340052557126491320301, 367393785748389711906427729, 2135354608012141987374934516, 10622917188086995326262322282, 45655544331661942450624904932, 164728895302667614630304201285, 1492910606195061065898, 29938525174057846822982, 383026775588557767229688, 3742428563127613967438419, 29586137291234793980006621, 194884165691000250964562640, 1089335056318905535149893642, 5232907273148126357671641595, 21729028002129581108211582468, 64434779463001624578900039887, 519133844277292587006, 14886854030266526251300, 229348437080919310969825, 2552550949231656480612332, 22418577294339672239973166, 161703619706461065356060126, 980186967414941517317649803, 5069917481809103779294490579, 22613195361380173851666985528, 85952134023139778180007614850]
def cert41_r41 : List ℕ := [70552107300530343521729, 1112040418471278566375990, 12486342036634239422936279, 110840259350921276118808781, 810587059891874365244891190, 4998432238757806487210274589, 26390203230066377081320430468, 120557285667473138123968800221, 472430939792313888612542554501, 915244024644704728394491970278, 21926713045113495102333, 475137741962310214584950, 6326568442014787643431286, 63659257946316553486155062, 516417836140456707706733070, 3486772410927486051624515839, 19977843573877461443243418657, 98427769719306153138805821835, 420001780214390019102979625026, 1441097993688606687093655835707, 23557441373142047466457, 408529870855886828798194, 4900121279204503443469708, 45877648592237654735624560, 351448527451621994618454669, 2260071430325401766820518958, 12403862854909212162499706923, 58770563499247749771130583155, 240244014537304802095336503687, 482592143638188619576224980069, 6178494868483177342531, 165359523743976481723007, 2393176633772206048321877, 25579669750646948163349220, 218246150888598345185144289, 1540895109160657244368107450, 9196030422233255260859310337, 47056412409082175943091495769, 208358691972298547038356397527, 774032919667305295894509050238, 20679310180733129707003, 373046276876012927663970, 4486148746778574242359774, 41978592701796006423249203, 321173799565930940159193618, 2062568279177824131511375179, 11305888710723932700167643854, 53515305773706329511754066426, 219038966766714002599758305932, 629217628712803875559242308130, 8078366831417929094255, 194760051907184431097651, 2771303006562944497751141, 29294471417794153207828856, 247707376344796595781304593, 1735309285352878867832303258, 10283874766363360557149424377, 52285461787830221411939596720, 230136753004515442954008709527, 850257437925734700996140714992, 6658542892403167562253, 134356054570643144754087, 1735195117303369884657863, 17164091785538712047600643, 137740193159586463042414756, 923296677512998933182246389, 5264423349366261330737672899, 25854543382910345782497465453, 109949657150655268955450320841, 332205230152047216817317325332, 2313734229150279227188, 66638552001668127141543, 1034751843295899917617141, 11642918678450030849582552, 103670117952349381760200488, 760076308632691419640367069, 4694769514065594502321589744, 24802909126515412618961086942, 113243753546852134335568770118, 440903828616070933692855088653]
def certTbl41 : List (List ℕ) := [cert41_r41, cert41_r40, cert41_r39, cert41_r38, cert41_r37, cert41_r36, cert41_r35, cert41_r34, cert41_r33, cert41_r32, cert41_r31, cert41_r30, cert41_r29, cert41_r28, cert41_r27, cert41_r26, cert41_r25, cert41_r24, cert41_r23, cert41_r22, cert41_r21, cert41_r20, cert41_r19, cert41_r18, cert41_r17, cert41_r16, cert41_r15, cert41_r14, cert41_r13, cert41_r12, cert41_r11, cert41_r10, cert41_r9, cert41_r8, cert41_r7, cert41_r6, cert41_r5, cert41_r4, cert41_r3, cert41_r2, cert41_r1, cert41_r0]

lemma certTbl41_c0 : checkCert 1 10 10 (certTbl41.drop 31) = true := by decide
lemma certTbl41_c1 : checkCertSlice 1 10 13 3 (certTbl41.drop 28) = true := by decide
lemma certTbl41_c2 : checkCertSlice 1 10 16 3 (certTbl41.drop 25) = true := by decide
lemma certTbl41_r17_0 : checkCertRowRange 1 10 17 0 40 cert41_r17 (certTbl41.drop 25) = true := by decide
lemma certTbl41_r17_1 : checkCertRowRange 1 10 17 40 40 cert41_r17 (certTbl41.drop 25) = true := by decide
lemma certTbl41_r18_0 : checkCertRowRange 1 10 18 0 40 cert41_r18 (certTbl41.drop 24) = true := by decide
lemma certTbl41_r18_1 : checkCertRowRange 1 10 18 40 40 cert41_r18 (certTbl41.drop 24) = true := by decide
lemma certTbl41_r19_0 : checkCertRowRange 1 10 19 0 40 cert41_r19 (certTbl41.drop 23) = true := by decide
lemma certTbl41_r19_1 : checkCertRowRange 1 10 19 40 40 cert41_r19 (certTbl41.drop 23) = true := by decide
lemma certTbl41_r20_0 : checkCertRowRange 1 10 20 0 40 cert41_r20 (certTbl41.drop 22) = true := by decide
lemma certTbl41_r20_1 : checkCertRowRange 1 10 20 40 40 cert41_r20 (certTbl41.drop 22) = true := by decide
lemma certTbl41_r21_0 : checkCertRowRange 1 10 21 0 40 cert41_r21 (certTbl41.drop 21) = true := by decide
lemma certTbl41_r21_1 : checkCertRowRange 1 10 21 40 40 cert41_r21 (certTbl41.drop 21) = true := by decide
lemma certTbl41_r22_0 : checkCertRowRange 1 10 22 0 40 cert41_r22 (certTbl41.drop 20) = true := by decide
lemma certTbl41_r22_1 : checkCertRowRange 1 10 22 40 40 cert41_r22 (certTbl41.drop 20) = true := by decide
lemma certTbl41_r23_0 : checkCertRowRange 1 10 23 0 40 cert41_r23 (certTbl41.drop 19) = true := by decide
lemma certTbl41_r23_1 : checkCertRowRange 1 10 23 40 40 cert41_r23 (certTbl41.drop 19) = true := by decide
lemma certTbl41_r24_0 : checkCertRowRange 1 10 24 0 40 cert41_r24 (certTbl41.drop 18) = true := by decide
lemma certTbl41_r24_1 : checkCertRowRange 1 10 24 40 40 cert41_r24 (certTbl41.drop 18) = true := by decide
lemma certTbl41_r25_0 : checkCertRowRange 1 10 25 0 40 cert41_r25 (certTbl41.drop 17) = true := by decide
lemma certTbl41_r25_1 : checkCertRowRange 1 10 25 40 40 cert41_r25 (certTbl41.drop 17) = true := by decide
lemma certTbl41_r26_0 : checkCertRowRange 1 10 26 0 20 cert41_r26 (certTbl41.drop 16) = true := by decide
lemma certTbl41_r26_1 : checkCertRowRange 1 10 26 20 20 cert41_r26 (certTbl41.drop 16) = true := by decide
lemma certTbl41_r26_2 : checkCertRowRange 1 10 26 40 20 cert41_r26 (certTbl41.drop 16) = true := by decide
lemma certTbl41_r26_3 : checkCertRowRange 1 10 26 60 20 cert41_r26 (certTbl41.drop 16) = true := by decide
lemma certTbl41_r27_0 : checkCertRowRange 1 10 27 0 20 cert41_r27 (certTbl41.drop 15) = true := by decide
lemma certTbl41_r27_1 : checkCertRowRange 1 10 27 20 20 cert41_r27 (certTbl41.drop 15) = true := by decide
lemma certTbl41_r27_2 : checkCertRowRange 1 10 27 40 20 cert41_r27 (certTbl41.drop 15) = true := by decide
lemma certTbl41_r27_3 : checkCertRowRange 1 10 27 60 20 cert41_r27 (certTbl41.drop 15) = true := by decide
lemma certTbl41_r28_0 : checkCertRowRange 1 10 28 0 20 cert41_r28 (certTbl41.drop 14) = true := by decide
lemma certTbl41_r28_1 : checkCertRowRange 1 10 28 20 20 cert41_r28 (certTbl41.drop 14) = true := by decide
lemma certTbl41_r28_2 : checkCertRowRange 1 10 28 40 20 cert41_r28 (certTbl41.drop 14) = true := by decide
lemma certTbl41_r28_3 : checkCertRowRange 1 10 28 60 20 cert41_r28 (certTbl41.drop 14) = true := by decide
lemma certTbl41_r29_0 : checkCertRowRange 1 10 29 0 20 cert41_r29 (certTbl41.drop 13) = true := by decide
lemma certTbl41_r29_1 : checkCertRowRange 1 10 29 20 20 cert41_r29 (certTbl41.drop 13) = true := by decide
lemma certTbl41_r29_2 : checkCertRowRange 1 10 29 40 20 cert41_r29 (certTbl41.drop 13) = true := by decide
lemma certTbl41_r29_3 : checkCertRowRange 1 10 29 60 20 cert41_r29 (certTbl41.drop 13) = true := by decide
lemma certTbl41_r30_0 : checkCertRowRange 1 10 30 0 20 cert41_r30 (certTbl41.drop 12) = true := by decide
lemma certTbl41_r30_1 : checkCertRowRange 1 10 30 20 20 cert41_r30 (certTbl41.drop 12) = true := by decide
lemma certTbl41_r30_2 : checkCertRowRange 1 10 30 40 20 cert41_r30 (certTbl41.drop 12) = true := by decide
lemma certTbl41_r30_3 : checkCertRowRange 1 10 30 60 20 cert41_r30 (certTbl41.drop 12) = true := by decide
lemma certTbl41_r31_0 : checkCertRowRange 1 10 31 0 20 cert41_r31 (certTbl41.drop 11) = true := by decide
lemma certTbl41_r31_1 : checkCertRowRange 1 10 31 20 20 cert41_r31 (certTbl41.drop 11) = true := by decide
lemma certTbl41_r31_2 : checkCertRowRange 1 10 31 40 20 cert41_r31 (certTbl41.drop 11) = true := by decide
lemma certTbl41_r31_3 : checkCertRowRange 1 10 31 60 20 cert41_r31 (certTbl41.drop 11) = true := by decide
lemma certTbl41_r32_0 : checkCertRowRange 1 10 32 0 20 cert41_r32 (certTbl41.drop 10) = true := by decide
lemma certTbl41_r32_1 : checkCertRowRange 1 10 32 20 20 cert41_r32 (certTbl41.drop 10) = true := by decide
lemma certTbl41_r32_2 : checkCertRowRange 1 10 32 40 20 cert41_r32 (certTbl41.drop 10) = true := by decide
lemma certTbl41_r32_3 : checkCertRowRange 1 10 32 60 20 cert41_r32 (certTbl41.drop 10) = true := by decide
lemma certTbl41_r33_0 : checkCertRowRange 1 10 33 0 20 cert41_r33 (certTbl41.drop 9) = true := by decide
lemma certTbl41_r33_1 : checkCertRowRange 1 10 33 20 20 cert41_r33 (certTbl41.drop 9) = true := by decide
lemma certTbl41_r33_2 : checkCertRowRange 1 10 33 40 20 cert41_r33 (certTbl41.drop 9) = true := by decide
lemma certTbl41_r33_3 : checkCertRowRange 1 10 33 60 20 cert41_r33 (certTbl41.drop 9) = true := by decide
lemma certTbl41_r34_0 : checkCertRowRange 1 10 34 0 20 cert41_r34 (certTbl41.drop 8) = true := by decide
lemma certTbl41_r34_1 : checkCertRowRange 1 10 34 20 20 cert41_r34 (certTbl41.drop 8) = true := by decide
lemma certTbl41_r34_2 : checkCertRowRange 1 10 34 40 20 cert41_r34 (certTbl41.drop 8) = true := by decide
lemma certTbl41_r34_3 : checkCertRowRange 1 10 34 60 20 cert41_r34 (certTbl41.drop 8) = true := by decide
lemma certTbl41_r35_0 : checkCertRowRange 1 10 35 0 20 cert41_r35 (certTbl41.drop 7) = true := by decide
lemma certTbl41_r35_1 : checkCertRowRange 1 10 35 20 20 cert41_r35 (certTbl41.drop 7) = true := by decide
lemma certTbl41_r35_2 : checkCertRowRange 1 10 35 40 20 cert41_r35 (certTbl41.drop 7) = true := by decide
lemma certTbl41_r35_3 : checkCertRowRange 1 10 35 60 20 cert41_r35 (certTbl41.drop 7) = true := by decide
lemma certTbl41_r36_0 : checkCertRowRange 1 10 36 0 20 cert41_r36 (certTbl41.drop 6) = true := by decide
lemma certTbl41_r36_1 : checkCertRowRange 1 10 36 20 20 cert41_r36 (certTbl41.drop 6) = true := by decide
lemma certTbl41_r36_2 : checkCertRowRange 1 10 36 40 20 cert41_r36 (certTbl41.drop 6) = true := by decide
lemma certTbl41_r36_3 : checkCertRowRange 1 10 36 60 20 cert41_r36 (certTbl41.drop 6) = true := by decide
lemma certTbl41_r37_0 : checkCertRowRange 1 10 37 0 20 cert41_r37 (certTbl41.drop 5) = true := by decide
lemma certTbl41_r37_1 : checkCertRowRange 1 10 37 20 20 cert41_r37 (certTbl41.drop 5) = true := by decide
lemma certTbl41_r37_2 : checkCertRowRange 1 10 37 40 20 cert41_r37 (certTbl41.drop 5) = true := by decide
lemma certTbl41_r37_3 : checkCertRowRange 1 10 37 60 20 cert41_r37 (certTbl41.drop 5) = true := by decide
lemma certTbl41_r38_0 : checkCertRowRange 1 10 38 0 20 cert41_r38 (certTbl41.drop 4) = true := by decide
lemma certTbl41_r38_1 : checkCertRowRange 1 10 38 20 20 cert41_r38 (certTbl41.drop 4) = true := by decide
lemma certTbl41_r38_2 : checkCertRowRange 1 10 38 40 20 cert41_r38 (certTbl41.drop 4) = true := by decide
lemma certTbl41_r38_3 : checkCertRowRange 1 10 38 60 20 cert41_r38 (certTbl41.drop 4) = true := by decide
lemma certTbl41_r39_0 : checkCertRowRange 1 10 39 0 20 cert41_r39 (certTbl41.drop 3) = true := by decide
lemma certTbl41_r39_1 : checkCertRowRange 1 10 39 20 20 cert41_r39 (certTbl41.drop 3) = true := by decide
lemma certTbl41_r39_2 : checkCertRowRange 1 10 39 40 20 cert41_r39 (certTbl41.drop 3) = true := by decide
lemma certTbl41_r39_3 : checkCertRowRange 1 10 39 60 20 cert41_r39 (certTbl41.drop 3) = true := by decide
lemma certTbl41_r40_0 : checkCertRowRange 1 10 40 0 20 cert41_r40 (certTbl41.drop 2) = true := by decide
lemma certTbl41_r40_1 : checkCertRowRange 1 10 40 20 20 cert41_r40 (certTbl41.drop 2) = true := by decide
lemma certTbl41_r40_2 : checkCertRowRange 1 10 40 40 20 cert41_r40 (certTbl41.drop 2) = true := by decide
lemma certTbl41_r40_3 : checkCertRowRange 1 10 40 60 20 cert41_r40 (certTbl41.drop 2) = true := by decide
lemma certTbl41_r41_0 : checkCertRowRange 1 10 41 0 20 cert41_r41 (certTbl41.drop 1) = true := by decide
lemma certTbl41_r41_1 : checkCertRowRange 1 10 41 20 20 cert41_r41 (certTbl41.drop 1) = true := by decide
lemma certTbl41_r41_2 : checkCertRowRange 1 10 41 40 20 cert41_r41 (certTbl41.drop 1) = true := by decide
lemma certTbl41_r41_3 : checkCertRowRange 1 10 41 60 20 cert41_r41 (certTbl41.drop 1) = true := by decide
lemma certTbl41_valid : checkCert 1 10 41 certTbl41 = true := by
  have h13 : checkCert 1 10 13 (certTbl41.drop 28) = true := by
    refine checkCert_of_split 1 10 3 13 (certTbl41.drop 28) (by omega) certTbl41_c1 ?_
    simpa [List.drop_drop] using certTbl41_c0
  have h16 : checkCert 1 10 16 (certTbl41.drop 25) = true := by
    refine checkCert_of_split 1 10 3 16 (certTbl41.drop 25) (by omega) certTbl41_c2 ?_
    simpa [List.drop_drop] using h13
  have h17 : checkCert 1 10 17 (certTbl41.drop 24) = true := checkCert_cons 1 10 16 cert41_r17 (certTbl41.drop 25) (checkCertRow_of_2 1 10 17 40 (by omega) cert41_r17 (certTbl41.drop 25) certTbl41_r17_0 certTbl41_r17_1) h16
  have h18 : checkCert 1 10 18 (certTbl41.drop 23) = true := checkCert_cons 1 10 17 cert41_r18 (certTbl41.drop 24) (checkCertRow_of_2 1 10 18 40 (by omega) cert41_r18 (certTbl41.drop 24) certTbl41_r18_0 certTbl41_r18_1) h17
  have h19 : checkCert 1 10 19 (certTbl41.drop 22) = true := checkCert_cons 1 10 18 cert41_r19 (certTbl41.drop 23) (checkCertRow_of_2 1 10 19 40 (by omega) cert41_r19 (certTbl41.drop 23) certTbl41_r19_0 certTbl41_r19_1) h18
  have h20 : checkCert 1 10 20 (certTbl41.drop 21) = true := checkCert_cons 1 10 19 cert41_r20 (certTbl41.drop 22) (checkCertRow_of_2 1 10 20 40 (by omega) cert41_r20 (certTbl41.drop 22) certTbl41_r20_0 certTbl41_r20_1) h19
  have h21 : checkCert 1 10 21 (certTbl41.drop 20) = true := checkCert_cons 1 10 20 cert41_r21 (certTbl41.drop 21) (checkCertRow_of_2 1 10 21 40 (by omega) cert41_r21 (certTbl41.drop 21) certTbl41_r21_0 certTbl41_r21_1) h20
  have h22 : checkCert 1 10 22 (certTbl41.drop 19) = true := checkCert_cons 1 10 21 cert41_r22 (certTbl41.drop 20) (checkCertRow_of_2 1 10 22 40 (by omega) cert41_r22 (certTbl41.drop 20) certTbl41_r22_0 certTbl41_r22_1) h21
  have h23 : checkCert 1 10 23 (certTbl41.drop 18) = true := checkCert_cons 1 10 22 cert41_r23 (certTbl41.drop 19) (checkCertRow_of_2 1 10 23 40 (by omega) cert41_r23 (certTbl41.drop 19) certTbl41_r23_0 certTbl41_r23_1) h22
  have h24 : checkCert 1 10 24 (certTbl41.drop 17) = true := checkCert_cons 1 10 23 cert41_r24 (certTbl41.drop 18) (checkCertRow_of_2 1 10 24 40 (by omega) cert41_r24 (certTbl41.drop 18) certTbl41_r24_0 certTbl41_r24_1) h23
  have h25 : checkCert 1 10 25 (certTbl41.drop 16) = true := checkCert_cons 1 10 24 cert41_r25 (certTbl41.drop 17) (checkCertRow_of_2 1 10 25 40 (by omega) cert41_r25 (certTbl41.drop 17) certTbl41_r25_0 certTbl41_r25_1) h24
  have h26 : checkCert 1 10 26 (certTbl41.drop 15) = true := checkCert_cons 1 10 25 cert41_r26 (certTbl41.drop 16) (checkCertRow_of_4 1 10 26 20 (by omega) cert41_r26 (certTbl41.drop 16) certTbl41_r26_0 certTbl41_r26_1 certTbl41_r26_2 certTbl41_r26_3) h25
  have h27 : checkCert 1 10 27 (certTbl41.drop 14) = true := checkCert_cons 1 10 26 cert41_r27 (certTbl41.drop 15) (checkCertRow_of_4 1 10 27 20 (by omega) cert41_r27 (certTbl41.drop 15) certTbl41_r27_0 certTbl41_r27_1 certTbl41_r27_2 certTbl41_r27_3) h26
  have h28 : checkCert 1 10 28 (certTbl41.drop 13) = true := checkCert_cons 1 10 27 cert41_r28 (certTbl41.drop 14) (checkCertRow_of_4 1 10 28 20 (by omega) cert41_r28 (certTbl41.drop 14) certTbl41_r28_0 certTbl41_r28_1 certTbl41_r28_2 certTbl41_r28_3) h27
  have h29 : checkCert 1 10 29 (certTbl41.drop 12) = true := checkCert_cons 1 10 28 cert41_r29 (certTbl41.drop 13) (checkCertRow_of_4 1 10 29 20 (by omega) cert41_r29 (certTbl41.drop 13) certTbl41_r29_0 certTbl41_r29_1 certTbl41_r29_2 certTbl41_r29_3) h28
  have h30 : checkCert 1 10 30 (certTbl41.drop 11) = true := checkCert_cons 1 10 29 cert41_r30 (certTbl41.drop 12) (checkCertRow_of_4 1 10 30 20 (by omega) cert41_r30 (certTbl41.drop 12) certTbl41_r30_0 certTbl41_r30_1 certTbl41_r30_2 certTbl41_r30_3) h29
  have h31 : checkCert 1 10 31 (certTbl41.drop 10) = true := checkCert_cons 1 10 30 cert41_r31 (certTbl41.drop 11) (checkCertRow_of_4 1 10 31 20 (by omega) cert41_r31 (certTbl41.drop 11) certTbl41_r31_0 certTbl41_r31_1 certTbl41_r31_2 certTbl41_r31_3) h30
  have h32 : checkCert 1 10 32 (certTbl41.drop 9) = true := checkCert_cons 1 10 31 cert41_r32 (certTbl41.drop 10) (checkCertRow_of_4 1 10 32 20 (by omega) cert41_r32 (certTbl41.drop 10) certTbl41_r32_0 certTbl41_r32_1 certTbl41_r32_2 certTbl41_r32_3) h31
  have h33 : checkCert 1 10 33 (certTbl41.drop 8) = true := checkCert_cons 1 10 32 cert41_r33 (certTbl41.drop 9) (checkCertRow_of_4 1 10 33 20 (by omega) cert41_r33 (certTbl41.drop 9) certTbl41_r33_0 certTbl41_r33_1 certTbl41_r33_2 certTbl41_r33_3) h32
  have h34 : checkCert 1 10 34 (certTbl41.drop 7) = true := checkCert_cons 1 10 33 cert41_r34 (certTbl41.drop 8) (checkCertRow_of_4 1 10 34 20 (by omega) cert41_r34 (certTbl41.drop 8) certTbl41_r34_0 certTbl41_r34_1 certTbl41_r34_2 certTbl41_r34_3) h33
  have h35 : checkCert 1 10 35 (certTbl41.drop 6) = true := checkCert_cons 1 10 34 cert41_r35 (certTbl41.drop 7) (checkCertRow_of_4 1 10 35 20 (by omega) cert41_r35 (certTbl41.drop 7) certTbl41_r35_0 certTbl41_r35_1 certTbl41_r35_2 certTbl41_r35_3) h34
  have h36 : checkCert 1 10 36 (certTbl41.drop 5) = true := checkCert_cons 1 10 35 cert41_r36 (certTbl41.drop 6) (checkCertRow_of_4 1 10 36 20 (by omega) cert41_r36 (certTbl41.drop 6) certTbl41_r36_0 certTbl41_r36_1 certTbl41_r36_2 certTbl41_r36_3) h35
  have h37 : checkCert 1 10 37 (certTbl41.drop 4) = true := checkCert_cons 1 10 36 cert41_r37 (certTbl41.drop 5) (checkCertRow_of_4 1 10 37 20 (by omega) cert41_r37 (certTbl41.drop 5) certTbl41_r37_0 certTbl41_r37_1 certTbl41_r37_2 certTbl41_r37_3) h36
  have h38 : checkCert 1 10 38 (certTbl41.drop 3) = true := checkCert_cons 1 10 37 cert41_r38 (certTbl41.drop 4) (checkCertRow_of_4 1 10 38 20 (by omega) cert41_r38 (certTbl41.drop 4) certTbl41_r38_0 certTbl41_r38_1 certTbl41_r38_2 certTbl41_r38_3) h37
  have h39 : checkCert 1 10 39 (certTbl41.drop 2) = true := checkCert_cons 1 10 38 cert41_r39 (certTbl41.drop 3) (checkCertRow_of_4 1 10 39 20 (by omega) cert41_r39 (certTbl41.drop 3) certTbl41_r39_0 certTbl41_r39_1 certTbl41_r39_2 certTbl41_r39_3) h38
  have h40 : checkCert 1 10 40 (certTbl41.drop 1) = true := checkCert_cons 1 10 39 cert41_r40 (certTbl41.drop 2) (checkCertRow_of_4 1 10 40 20 (by omega) cert41_r40 (certTbl41.drop 2) certTbl41_r40_0 certTbl41_r40_1 certTbl41_r40_2 certTbl41_r40_3) h39
  exact checkCert_cons 1 10 40 cert41_r41 (certTbl41.drop 1) (checkCertRow_of_4 1 10 41 20 (by omega) cert41_r41 (certTbl41.drop 1) certTbl41_r41_0 certTbl41_r41_1 certTbl41_r41_2 certTbl41_r41_3) h40

lemma certTbl41_len : 41 < certTbl41.length := by decide

lemma certTbl41_tier3_check : checkTblRows 10 41 certTbl41 = true := by decide

lemma H2_of_rowFullPolyOk {n m : ℕ} (hn6 : 6 ≤ n) (hn40 : n ≤ 40) (h1 : 1 ≤ m) (h2 : m ≤ n)
    (hok : rowFullPolyOk 10 (n + 1) (certTbl41.getD (41 - (n + 1)) []) (m - 1) = true) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  set L := n + 1
  set b := m - 1
  have hm_eq : b + 1 = m := by omega
  have hL_le : L ≤ 41 := by omega
  have hk_eq : L + 1 = n + 2 := by omega
  have hn_eq : L - 1 = n := by omega
  have hcert := polyCert_le_indepPolyAll 1 10 (by omega) 41 certTbl41 certTbl41_valid
  set row := certTbl41.getD (41 - L) []
  have hp00_le : (if 1 + b < 10 then
      row.getD (polyIdx 10 false false false (1 + b)) 0 +
      row.getD (polyIdx 10 false false true (1 + b)) 0 else 0) ≤
      (indepPolyAllSum L false false ((m : ℤ) - 1)).card := by
    split_ifs with hb
    · rw [indepPolyAllSum_card]
      have h0 := hcert L hL_le false false false (1 + b) hb
      have h1' := hcert L hL_le false false true (1 + b) hb
      have hz : ((1 + b : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hz] at h0 h1'
      exact Nat.add_le_add h0 h1'
    · exact Nat.zero_le _
  have hp10_le : (if 2 + b < 10 then
      row.getD (polyIdx 10 true false true (2 + b)) 0 else 0) ≤
      (indepPolyAll L true false true (m : ℤ)).card := by
    split_ifs with hb
    · have h0 := hcert L hL_le true false true (2 + b) hb
      have hz : ((2 + b : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (m : ℤ) := by omega
      rwa [hz] at h0
    · exact Nat.zero_le _
  dsimp only [rowFullPolyOk] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hdmin1, hr1pos⟩, hineq1⟩ | ⟨⟨hdmin2, hr2pos⟩, hineq2⟩
  · set cmax := (L + 1 - 1) / 2
    set r := (L + 1 + 2 * (b + 1) - 5) / (L + 1 - cmax - 3)
    have hcmax_eq : cmax = L / 2 := by omega
    have hgap : 3 < n + 2 - cmax := by omega
    have hr : 2 * (2 * n + 3 + m) - 3 * (n + 3) < (r + 1) * (n + 2 - cmax - 3) := by
      have hdiv := Nat.lt_mul_div_succ (n + 2 + 2 * m - 5) (show 0 < n + 2 - cmax - 3 by omega)
      have h1' : 2 * (2 * n + 3 + m) - 3 * (n + 3) = n + 2 + 2 * m - 5 := by omega
      have h2' : (n + 2 + 2 * m - 5) / (n + 2 - cmax - 3) = r := by dsimp only [r]; congr 1 <;> omega
      rw [h2'] at hdiv; linarith
    refine hasGraphInjection_of_indepDrop_card (cmax := cmax) (r := r) (by omega) h1 h2 hgap hr1pos hr ?_
    rw [ballotFast_eq] at hineq1
    have hbr := indepPolyAllSum_le_indepDrop (k := n + 2) (m := m) (by omega) h1
    rw [show n + 2 - 1 = L by omega, ← hcmax_eq] at hbr
    refine le_trans ?_ (le_trans hp00_le hbr)
    simpa [hk_eq, hn_eq, hm_eq] using hineq1
  · set cmax := (L + 1) / 2
    set r := (L + 1 + 2 * (b + 1) - 5) / (L + 1 - cmax - 3)
    have hcmax_eq : cmax = (n + 2) / 2 := by omega
    have hgap : 3 < n + 2 - cmax := by omega
    have hr : 2 * (2 * n + 3 + m) - 3 * (n + 3) < (r + 1) * (n + 2 - cmax - 3) := by
      have hdiv := Nat.lt_mul_div_succ (n + 2 + 2 * m - 5) (show 0 < n + 2 - cmax - 3 by omega)
      have h1' : 2 * (2 * n + 3 + m) - 3 * (n + 3) = n + 2 + 2 * m - 5 := by omega
      have h2' : (n + 2 + 2 * m - 5) / (n + 2 - cmax - 3) = r := by dsimp only [r]; congr 1 <;> omega
      rw [h2'] at hdiv; linarith
    refine hasGraphInjection_of_indepDrop_card (cmax := cmax) (r := r) (by omega) h1 h2 hgap hr2pos hr ?_
    rw [ballotFast_eq] at hineq2
    have hbr := indepPolyAll_drop0L_le_indepDrop (k := n + 2) (m := m) (by omega) h1
    rw [show n + 2 - 1 = L by omega, ← hcmax_eq] at hbr
    refine le_trans ?_ (le_trans (Nat.add_le_add hp00_le (Nat.mul_le_mul_left 2 hp10_le)) hbr)
    simpa [hk_eq, hn_eq, hm_eq] using hineq2

-- Tiny M = 3 certificate up to L = 45 for Product Split on n >= 41, a < 44, b < 9
def certM3_r0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def certM3_r1 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def certM3_r2 : List ℕ := [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
def certM3_r3 : List ℕ := [0, 2, 1, 0, 1, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1]
def certM3_r4 : List ℕ := [1, 6, 7, 0, 3, 7, 0, 4, 6, 0, 1, 5, 0, 3, 5, 0, 2, 6, 0, 2, 4, 0, 1, 4]
def certM3_r5 : List ℕ := [3, 21, 34, 0, 10, 34, 1, 12, 24, 0, 4, 21, 1, 10, 23, 0, 6, 25, 0, 5, 16, 0, 2, 15]
def certM3_r6 : List ℕ := [10, 75, 147, 1, 35, 149, 3, 39, 92, 0, 14, 87, 3, 34, 99, 0, 19, 103, 1, 17, 61, 0, 8, 57]
def certM3_r7 : List ℕ := [33, 277, 608, 5, 130, 630, 12, 138, 350, 1, 52, 351, 11, 121, 406, 2, 69, 415, 3, 56, 232, 0, 25, 217]
def certM3_r8 : List ℕ := [120, 1050, 2466, 24, 496, 2633, 41, 501, 1340, 5, 196, 1420, 38, 445, 1645, 8, 252, 1678, 13, 203, 891, 2, 98, 846]
def certM3_r9 : List ℕ := [442, 4065, 9968, 100, 1939, 10959, 159, 1890, 5194, 25, 764, 5752, 144, 1690, 6645, 40, 967, 6795, 46, 743, 3457, 8, 360, 3321]
def certM3_r10 : List ℕ := [1693, 15998, 40371, 422, 7704, 45602, 598, 7262, 20378, 107, 3012, 23439, 542, 6546, 26931, 161, 3757, 27675, 184, 2838, 13600, 43, 1424, 13243]
def certM3_r11 : List ℕ := [6575, 63795, 164281, 1737, 31028, 190105, 2356, 28484, 80934, 464, 12082, 96030, 2115, 25817, 109675, 691, 14938, 113358, 705, 10979, 54091, 176, 5577, 53252]
def certM3_r12 : List ℕ := [26056, 257248, 672242, 7210, 126297, 794728, 9278, 113194, 324873, 1947, 48913, 395779, 8312, 103135, 449209, 2826, 60023, 467080, 2820, 43386, 217530, 780, 22476, 216426]
def certM3_r13 : List ℕ := [104427, 1047049, 2766804, 29845, 518637, 3333286, 37301, 455620, 1316715, 8222, 200092, 1640187, 33266, 416811, 1850515, 11806, 244250, 1935433, 11225, 173332, 882759, 3238, 90862, 886150]
def certM3_r14 : List ℕ := [423594, 4296452, 11451724, 124282, 2145609, 14028458, 150848, 1851579, 5381523, 34495, 824450, 6832963, 134272, 1699958, 7665776, 48849, 1001960, 8062011, 45523, 701235, 3612614, 13770, 372328, 3656109]
def certM3_r15 : List ℕ := [1732957, 17753866, 47650030, 518828, 8932812, 59241463, 616964, 7591044, 22159238, 145336, 3421154, 28603441, 547876, 6989937, 31922243, 204018, 4143563, 33746022, 185343, 2861372, 14890515, 57638, 1533946, 15176727]
def certM3_r16 : List ℕ := [7147242, 73817985, 199246436, 2176160, 37395765, 250996501, 2539227, 31346543, 91842119, 612604, 14276857, 120269192, 2251785, 28938463, 133578171, 852388, 17241602, 141883489, 762300, 11774498, 61774877, 243469, 6370067, 63363879]
def certM3_r17 : List ℕ := [29669177, 308600706, 836918347, 9159278, 157310927, 1066763488, 10527667, 130283675, 382873467, 2591097, 59892415, 507756931, 9323402, 120537152, 561456687, 3581123, 72157785, 598983441, 3151831, 48775231, 257734711, 1026049, 26588078, 265856190]
def certM3_r18 : List ℕ := [123890765, 1296418466, 3530033596, 38701336, 664609344, 4547251003, 43884722, 544514353, 1604397389, 10983892, 252385031, 2151659951, 38828455, 504740088, 2369593468, 15086678, 303448910, 2538145842, 13118764, 203294854, 1080806488, 4344818, 111585728, 1120523101]
def certM3_r19 : List ℕ := [519956144, 5469954751, 14946051719, 164073102, 2818687406, 19437090953, 183917924, 2287171681, 6754286313, 46701978, 1067925307, 9148993242, 162592101, 2123619911, 10038312409, 63816264, 1281747085, 10792055182, 54868614, 851767998, 4552956724, 18423604, 470330641, 4741743349]
def certM3_r20 : List ℕ := [2192184696, 23170093581, 63502152420, 697871264, 11996034670, 83298552785, 774242761, 9649558878, 28553076616, 199074648, 4535279984, 39024087516, 684029246, 8972671403, 42671784829, 270767337, 5435004830, 46031320789, 230619902, 3585716890, 19258376543, 78385619, 1990700444, 20139472867]
def certM3_r21 : List ℕ := [9279857373, 98495181233, 270669939074, 2977120656, 51215053326, 357844107982, 3273023374, 40874046472, 121159852404, 850846677, 19324855947, 166933377270, 2890055960, 38056184211, 181966833456, 1152613521, 23127486452, 196904623245, 973317409, 15158156271, 81762002994, 334255340, 8456003930, 85821439213]
def certM3_r22 : List ℕ := [39427133962, 420055506496, 1157095738316, 12735967427, 219283899630, 1540746834547, 13887446730, 173758371884, 515875574300, 3645309312, 82592562317, 715989317187, 12256978029, 161967212588, 778224281615, 4920382274, 98726693615, 844525547966, 4123870051, 64322772470, 348292132093, 1429250537, 36039200023, 366825963625]
def certM3_r23 : List ℕ := [168067155307, 1796721961684, 4959931808570, 54623835785, 941369000838, 6647915831428, 59125076653, 741071626361, 2203333921406, 15654438755, 353972969238, 3078473024078, 52163101389, 691502507515, 3337181978989, 21062495553, 422669730713, 3631086225364, 17532756042, 273883690243, 1488215825688, 6125490333, 154058133260, 1572269687515]
def certM3_r24 : List ℕ := [718586318747, 7706040417206, 21314206806873, 234841742987, 4051031301002, 28740692944309, 252495895043, 3170035622025, 9437337054286, 67373263289, 1520909856521, 13266333136332, 222690991092, 2960781953614, 14345938602520, 90386630816, 1814338870353, 15647615739147, 74779515408, 1169824111007, 6376851541083, 26314497563, 660382237125, 6756176461797]
def certM3_r25 : List ℕ := [3080844553995, 33133236343056, 91805525811057, 1011893703144, 17472010862735, 124483528450351, 1081345408428, 13597197446807, 40527643672044, 290561456298, 6550222366790, 57290496724097, 953428061734, 12710499779942, 61811971469390, 388797023396, 7807194124686, 67573580881943, 319869158332, 5010814636878, 27394615669164, 113285889758, 2837939529748, 29100119781850]
def certM3_r26 : List ℕ := [13242157466955, 142789260249501, 396279853818532, 4369153361199, 75512731478578, 540106413334813, 4643001442564, 58468200626799, 174460295660752, 1255541679070, 28271621023697, 247894426357258, 4092738257139, 54697985462930, 266894301467199, 1676051953404, 33670374827200, 292387636224723, 1371906864726, 21519326678323, 117965560209738, 488709961317, 12224360101621, 125612383814282]
def certM3_r27 : List ℕ := [57050475865897, 616669299071086, 1713970196573346, 18901717869280, 326989292878683, 2347218602903674, 19983520049298, 251994435366356, 752672487692526, 5435254426850, 122269983660662, 1074597956100559, 17611310828154, 235913302556233, 1154688258881424, 7240012217951, 145514172194611, 1267467619288114, 5898543121634, 92638364772130, 509094543668506, 2112310258941, 52769912002207, 543307249952323]
def certM3_r28 : List ℕ := [246317688975893, 2668505879723904, 7427003269596327, 81920555562334, 1418488284945136, 10216266937098040, 86199539858930, 1088398720229826, 3253936656440932, 23569819349937, 529788380782778, 4666253715974470, 75952193735177, 1019610785684946, 5004847391426789, 31334131754623, 630089296694795, 5503746718471422, 25418774476148, 399683193503166, 2201534862820103, 9146464317545, 228253500626846, 2354360600361006]
def certM3_r29 : List ℕ := [1065613866722822, 11568679210058430, 32238858481261618, 355649304155235, 6163754835665311, 44530398121277723, 372588098629406, 4710253754712489, 14094272936609115, 102375901238607, 2299555576569512, 20294886903430471, 328238244538227, 4415232409207267, 21730264371363407, 135853586136870, 2733258708541327, 23937372522010463, 109769359208867, 1727956460221471, 9538377473428006, 39672408757500, 989141124499554, 10220211738774749]
def certM3_r30 : List ℕ := [4618613710094481, 50239560856360855, 140169327541636952, 1546476235423493, 26825378961750012, 194361775366898668, 1613546892333934, 20422082654645788, 61157558383524342, 445352255448130, 9997581363261267, 88401164087062381, 1421263170878057, 19153697216601798, 94501690648263082, 589997840416562, 11876519069096776, 104267274595497346, 474963999868013, 7484773331150014, 41398969171321587, 172354675607337, 4293928740154692, 44438229882923499]
def certM3_r31 : List ℕ := [20052870025909369, 218527520644824761, 610365007970406915, 6734650903078866, 116919014891545490, 849419409886166459, 7000146563412106, 88695495119917324, 265815585542738864, 1940157283291197, 43532235201092065, 385605568951595777, 6165089945517974, 83230029763628841, 411596042726646487, 2566325949758636, 51686910099347894, 454814087225027324, 2058899147782064, 32478563165689119, 179978386488493778, 749921943592384, 18670586648289803, 193516805669568949]
def certM3_r32 : List ℕ := [87205846923612739, 951965083553362545, 2661641083344617436, 29369698282319349, 510299206119249440, 3716723227347702898, 30419711586367554, 385833989651260563, 1157144076973406757, 8463750832006489, 189824136740513844, 1684251096118567835, 26787520928988235, 362234056465358486, 1795230953392943625, 11179297804562257, 225274721893119140, 1986544693736654693, 8940303846703303, 141168034167712692, 783648884815344030, 3267618652247324, 81306148804828815, 843927230129785104]
def certM3_r33 : List ℕ := [379817085832601720, 4152893306973676392, 11622404247494530637, 128251216140946856, 2230129867910654555, 16281596139296198371, 132397533722153485, 1680943001912475061, 5044629414428878133, 36970001807547791, 828856689595310658, 7365731257986284513, 116575545205932088, 1578839834878544073, 7840628600364932319, 48766493665165950, 983209995465010717, 8687774335356302181, 38883462418374043, 614541588810148450, 3417053299483748999, 14257209959206017, 354577152964980579, 3685348820656061752]
def certM3_r34 : List ℕ := [1656620336309657331, 18140915642557736494, 50815426497396294455, 560749679657402815, 9758183167900183450, 71401371401432815262, 577085360872261915, 7333634789468677776, 22022562484062759116, 161683978913526672, 3623775426799786898, 32250787763514659532, 508068301973548576, 6891091476857879523, 34287023561675059955, 213009328044303736, 4296817057861682242, 38039462867238692982, 169367535529701276, 2679167227037486995, 14920160363922948365, 62286529563251417, 1548400661976650977, 16114084041155318849]
def certM3_r35 : List ℕ := [7235264703846594700, 79343840228383234837, 222442383138200782598, 2454666775592508299, 42747626548396130468, 313447610336611501306, 2518824066855392257, 32037831486223710082, 96265004868924150536, 707926012652440532, 15862295105807532908, 141368466976787274654, 2217370015967060146, 30116468826424980090, 150115896709287029661, 931567716475129206, 18801047660076537424, 166743215586416147181, 738769339785788587, 11696179556054253261, 65230760463845883322, 272446150976091770, 6770295347384515400, 70543183297383930891]
def certM3_r36 : List ℕ := [31639916871957829775, 347442130329136132999, 974840572547294826051, 10757336592137786368, 187470231869743124233, 1377367906100695867040, 11008260917654228546, 140136534872361775331, 421307542198972482393, 3103033794603655940, 69512885205767369533, 620336051979201298239, 9689931479439102999, 131781398256218468304, 657981460251591649209, 4078871026095263372, 82361143382011134572, 731685380975636068613, 3226750079507832789, 51126876671539075779, 285533598437742668180, 1193072882740718692, 29638267383271026470, 309170761064608912593]
def certM3_r37 : List ℕ := [138527199351641117086, 1523137538276840544864, 4276787682074097668145, 47193312783600409368, 823009876525207083539, 6058161859688788579969, 48169385057777462437, 613696619909806044192, 1845997373758654506269, 13615672687447634954, 304953074849611582028, 2724834778789380989877, 42397253464095616143, 577309615662974873375, 2887120840846869950323, 17879218207763371902, 361194163321893613368, 3213952039255559290008, 14111294712257884486, 223760714790387029350, 1251293014256302925496, 5230313002773937115, 129894478730935787401, 1356467847402039675726]
def certM3_r38 : List ℕ := [607191147128994127867, 6684323745177716931608, 18782169836667363116848, 207250852180838199665, 3616656357995631253412, 26669720954278536065760, 211021144191192706393, 2690557793428005216088, 8097242708965795723588, 59803075059917702904, 1339198705447336163490, 11980368591115389796040, 185720512135241526454, 2531867926937289154857, 12681096956564933876517, 78454045177940419590, 1585667628505242177799, 14130950169362098936807, 61785057745225097391, 980434752504642723611, 5489481847307453122366, 22952989780753414091, 569895533199990721134, 5957501390261253361396]
def certM3_r39 : List ℕ := [2664284185128256451375, 29363907827287810782015, 82564918020046280180952, 911025828352324138620, 15908076348414813476027, 117507297372967127420012, 925457799977079641913, 11808412394092338595016, 35554351036525233382968, 262917273223801027453, 5886796632469217965882, 52722597216449022925726, 814441999309832327532, 11115422102483180512552, 55752870894119247367628, 344601770716631201403, 6968088048767107527273, 62187061225981838437233, 270824219251110409297, 4300580718126451788875, 24107367798956526899206, 100827686182786428144, 2502894236014054518163, 26190272703851576053473]
def certM3_r40 : List ℕ := [11702441832274151646203, 129117865566415331325095, 363284131688817117663867, 4008329774685110427359, 70035237495785566700508, 518159243209779596726401, 4062921214648832024970, 51877331757754519590775, 156269797782343915822271, 1156928910132194658359, 25900872546234107044012, 232220851280980435392453, 3575310013480580589995, 48847294189183204848037, 245344199568716031859006, 1515073627009380940649, 30649529098927704041973, 273909169138899637548581, 1188375073200880669366, 18883584099762437230264, 105972157279535812869592, 443331789907958216670, 11002977794848369481530, 115243494443103347853640]
def certM3_r41 : List ℕ := [51450684346376927646179, 568269867096170706537756, 1599849846668413281823458, 17651266480896803250624, 308592774678574877319460, 2286641509106341931154636, 17854534782738235050895, 228128110766483807883550, 687484505089952138572743, 5095281875054786737951, 114059622507249512948192, 1023684013371789235721483, 15710771606959262073562, 214863874669160160099165, 1080596477960797612415871, 6667212010064463916695, 134934472863176143154766, 1207461943744845854859334, 5219850124781026683329, 82998054428769653318116, 466268853367312977849511, 1951045630447485927198, 48414773529600517803033, 507544524760692855766695]
def certM3_r42 : List ℕ := [226414407307473600041826, 2503224883879201472867284, 7051412419255144264110515, 77794792064594630744493, 1360843133445502469750754, 10098449942172208726706027, 78535485942622052202406, 1004094902650589369508432, 3027169629863480528742174, 22458820639108139676092, 502705692397446950195068, 4516214889216737067626312, 69101950827273730896803, 945964592602019314754019, 4763353997549500796835310, 29365044912770931227153, 594555762171650012214674, 5327020173926689014616379, 22949816657793021788846, 365137549931526342620588, 2053356251735474695125968, 8593650017885119841626, 213219250667538768862494, 2237151301927480826394626]
def certM3_r43 : List ℕ := [997231957283762905124949, 11035817745397130514989429, 31104304550228246744886269, 343139819461665634630824, 6005755570032349642430520, 44629236133308718033958928, 345757023924947102371464, 4423303004156312449459706, 13340692667791209437592580, 99071137746574172647987, 2217396709293930460323125, 19939396179619972102431856, 304209199372068230786319, 4168277216696772173404357, 21013930378752056933434580, 129442167912298116676304, 2621897680796754596473545, 23519278081743305689716738, 100994306581730191878498, 1607794901629766511581998, 9050185114128253916071986, 37882875746352172149817, 939805549996261540045046, 9868779059009143241942212]
def certM3_r44 : List ℕ := [4395920824826549483691941, 48691398071411741156770362, 137308322459461807559416464, 1514685372187133628250431, 26524650558382116120524601, 197369227509013434085322195, 1523510893995865179092812, 19501907385756935478371538, 58839752733998821607821465, 437354998271142101986451, 9788253589868337760906679, 88097560093568651031414288, 1340371776745428539755773, 18381945092174908697175722, 92775113998966444936265146, 571036085447367184352167, 11571147300462812252002711, 103914972121226597398321892, 444828161671521275019451, 7085527875121764184802282, 39920788560861424449807267, 167127407545986176874481, 4145683480672326981723385, 43567520928530470387304325]
def certM3_r45 : List ℕ := [19393161359669291088053023, 214994719340671858736737660, 606583684718462141256620660, 6690987418362906012841542, 117230397888529430944990425, 873418946857258864802242016, 6718504942156841714696580, 86049759152216842074187472, 259715783292584640715625562, 1932119381009200568765237, 43239907208039797370449278, 389508450202421777754468227, 5910606197013683111942372, 81126654826807540389237335, 409893598598269098922033622, 2521035712657770560164096, 51104572696943924297754555, 459444862980730741830550846, 1960865892267007281079263, 31251026867892280520357480, 176227473803192745878513970, 737865609951324943177746, 18301445080596661903208315, 192477131119961059261042985]
def certTblM3 : List (List ℕ) := [certM3_r45, certM3_r44, certM3_r43, certM3_r42, certM3_r41, certM3_r40, certM3_r39, certM3_r38, certM3_r37, certM3_r36, certM3_r35, certM3_r34, certM3_r33, certM3_r32, certM3_r31, certM3_r30, certM3_r29, certM3_r28, certM3_r27, certM3_r26, certM3_r25, certM3_r24, certM3_r23, certM3_r22, certM3_r21, certM3_r20, certM3_r19, certM3_r18, certM3_r17, certM3_r16, certM3_r15, certM3_r14, certM3_r13, certM3_r12, certM3_r11, certM3_r10, certM3_r9, certM3_r8, certM3_r7, certM3_r6, certM3_r5, certM3_r4, certM3_r3, certM3_r2, certM3_r1, certM3_r0]
lemma certTblM3_c0 : checkCert 1 3 15 (certTblM3.drop 30) = true := by decide
lemma certTblM3_c1 : checkCertSlice 1 3 20 5 (certTblM3.drop 25) = true := by decide
lemma certTblM3_c2 : checkCertSlice 1 3 25 5 (certTblM3.drop 20) = true := by decide
lemma certTblM3_c3 : checkCertSlice 1 3 30 5 (certTblM3.drop 15) = true := by decide
lemma certTblM3_c4 : checkCertSlice 1 3 35 5 (certTblM3.drop 10) = true := by decide
lemma certTblM3_c5 : checkCertSlice 1 3 40 5 (certTblM3.drop 5) = true := by decide
lemma certTblM3_c6 : checkCertSlice 1 3 45 5 certTblM3 = true := by decide
lemma certTblM3_valid : checkCert 1 3 45 certTblM3 = true := by
  have h20 : checkCert 1 3 20 (certTblM3.drop 25) = true := by
    refine checkCert_of_split 1 3 5 20 (certTblM3.drop 25) (by omega) certTblM3_c1 ?_
    simpa [List.drop_drop] using certTblM3_c0
  have h25 : checkCert 1 3 25 (certTblM3.drop 20) = true := by
    refine checkCert_of_split 1 3 5 25 (certTblM3.drop 20) (by omega) certTblM3_c2 ?_
    simpa [List.drop_drop] using h20
  have h30 : checkCert 1 3 30 (certTblM3.drop 15) = true := by
    refine checkCert_of_split 1 3 5 30 (certTblM3.drop 15) (by omega) certTblM3_c3 ?_
    simpa [List.drop_drop] using h25
  have h35 : checkCert 1 3 35 (certTblM3.drop 10) = true := by
    refine checkCert_of_split 1 3 5 35 (certTblM3.drop 10) (by omega) certTblM3_c4 ?_
    simpa [List.drop_drop] using h30
  have h40 : checkCert 1 3 40 (certTblM3.drop 5) = true := by
    refine checkCert_of_split 1 3 5 40 (certTblM3.drop 5) (by omega) certTblM3_c5 ?_
    simpa [List.drop_drop] using h35
  exact checkCert_of_split 1 3 5 45 certTblM3 (by omega) certTblM3_c6 h40

def tier2M3Ok (a b : ℕ) : Bool :=
  let n := a + b + 1
  let k := n + 2
  let m := b + 1
  let cmax := (a + 2) / 2
  let dmin := k - cmax
  let r := (k + 2 * m - 5) / (dmin - 3)
  let p00 := polyGetSum certTblM3 45 3 (a + 2) false false 1
  decide (a ≤ 43) && decide (2 ≤ a + b) && decide (3 < dmin) && decide (0 < r) &&
    decide (2 * r * k * ballotFast a b ≤ p00 * catalanFast b)

lemma H2_of_tier2M3 {n m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n)
    (hok : tier2M3Ok (n - m) (m - 1) = true) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  set a := n - m
  set b := m - 1
  have hn_eq : a + b + 1 = n := by omega
  have hm_eq : b + 1 = m := by omega
  have hk_eq : a + b + 3 = n + 2 := by omega
  dsimp only [tier2M3Ok] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨ha43, hab2⟩, hdmin⟩, hrpos⟩, hineq⟩
  set cmax := (a + 2) / 2
  set dmin := (a + b + 1 + 2) - cmax
  set r := (a + b + 1 + 2 + 2 * (b + 1) - 5) / (dmin - 3)
  have hgap : 3 < n + 2 - cmax := by omega
  have hr : 2 * (2 * n + 3 + m) - 3 * (n + 3) < (r + 1) * (n + 2 - cmax - 3) := by
    have hdiv := Nat.lt_mul_div_succ (n + 2 + 2 * m - 5) (show 0 < n + 2 - cmax - 3 by omega)
    have h1' : 2 * (2 * n + 3 + m) - 3 * (n + 3) = n + 2 + 2 * m - 5 := by omega
    have h2' : (n + 2 + 2 * m - 5) / (n + 2 - cmax - 3) = r := by dsimp only [r, dmin]; congr 1 <;> omega
    rw [h2'] at hdiv; linarith
  refine hasGraphInjection_of_indepDrop_card (cmax := cmax) (r := r) (by omega) h1 h2 hgap hrpos hr ?_
  have hps := productSplit_le_indepDrop a b hab2
  rw [hk_eq, hm_eq] at hps
  refine le_trans ?_ hps
  rw [ballotFast_eq, catalanFast_eq] at hineq
  have hcert := polyCert_le_indepPolyAll 1 3 (by omega) 45 certTblM3 certTblM3_valid
  have htbl : polyGetSum certTblM3 45 3 (a + 2) false false 1 ≤
      (indepPolyAllSum (a + 2) false false 0).card := by
    rw [polyGetSum, indepPolyAllSum_card]
    have h0 := hcert (a + 2) (by omega) false false false 1 (by omega)
    have h1' := hcert (a + 2) (by omega) false false true 1 (by omega)
    have hz : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 0 := by norm_num
    rw [hz] at h0 h1'
    exact Nat.add_le_add h0 h1'
  have hle : 2 * r * (n + 2) * ballotC a b ≤
      polyGetSum certTblM3 45 3 (a + 2) false false 1 * catalan b := by
    simpa [← hn_eq] using hineq
  exact le_trans hle (Nat.mul_le_mul_right _ htbl)

lemma tier2M3_n_ge_41_check :
    ∀ a ∈ Finset.Icc 32 43, ∀ b ∈ Finset.range 9,
      (if 40 ≤ a + b then tier2M3Ok a b else true) = true := by
  decide

lemma H2_tier3 {n m : ℕ} (hn6 : 6 ≤ n) (h1 : 1 ≤ m) (h2 : m ≤ n)
    (ha : n - m < 44) (hb : m - 1 < 9) (hns : isSpecial5 n m = false) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  by_cases hn40 : n ≤ 40
  · have hrow := checkTblRows_spec 10 41 certTbl41 certTbl41_tier3_check (n + 1) (by omega) certTbl41_len
    dsimp only [checkRowTier3] at hrow
    rw [if_neg (by omega), List.all_eq_true] at hrow
    have hmem := hrow (m - 1) (List.mem_range.mpr hb)
    simp only [Nat.add_sub_cancel, show m - 1 + 1 = m by omega, if_neg (by omega : ¬ n < m),
      hns, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases ht1 : (12 ≤ n - m ∧ tier1Ok (n - m) (m - 1) = true)
    · exact H2_of_tier1 h1 h2 ht1.2
    · have hcond : (decide (12 ≤ n - m) && tier1Ok (n - m) (m - 1)) = false := by
        cases h12 : decide (12 ≤ n - m) <;> cases ht : tier1Ok (n - m) (m - 1)
        · rfl
        · rfl
        · rfl
        · exact False.elim (ht1 ⟨of_decide_eq_true h12, ht⟩)
      rw [hcond] at hmem
      exact H2_of_rowFullPolyOk hn6 hn40 h1 h2 hmem
  · have hchk := tier2M3_n_ge_41_check (n - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (m - 1) (Finset.mem_range.mpr hb)
    rw [if_pos (by omega)] at hchk
    exact H2_of_tier2M3 h1 h2 hchk


/-! ### Part 4E: Tier 4 (`certTblC11` with `c`-tracking for `(6,2)`, `(8,1)`, `(10,1)`) -/

def polyIdxC (M C : ℕ) (a b has0 : Bool) (d c : ℕ) : ℕ :=
  (((if a then 4 else 0) + (if b then 2 else 0) + (if has0 then 1 else 0)) * M + d) * C + c

def polyGetC (tbl : List (List ℕ)) (N M C L : ℕ) (a b has0 : Bool) (d c : ℕ) : ℕ :=
  (tbl.getD (N - L) []).getD (polyIdxC M C a b has0 d c) 0

def polyGetSumC (tbl : List (List ℕ)) (N M C L : ℕ) (a b : Bool) (d c : ℕ) : ℕ :=
  polyGetC tbl N M C L a b false d c + polyGetC tbl N M C L a b true d c

def polyStepValC (D M C N L : ℕ) (prev : List (List ℕ)) (a b has0 : Bool) (d c : ℕ) : ℕ :=
  if L < 2 then 0
  else if L = 2 then (if has0 = false ∧ d = D ∧ c = 0 then 1 else 0)
  else if has0 = false then
    polyGetSumC prev N M C (L - 1) false b d c +
    (if a = false ∧ 1 ≤ c ∧ d + 1 < M then polyGetC prev N M C (L - 1) true b true (d + 1) (c - 1) else 0) +
    (if 1 ≤ d then polyGetSumC prev N M C (L - 1) false b (d - 1) c else 0) +
    (if a = false ∧ 1 ≤ c then polyGetSumC prev N M C (L - 1) true b d (c - 1) else 0)
  else
    (if 1 ≤ d then polyGetSumC prev N M C (L - 1) a false (d - 1) c else 0) +
    (if b = false ∧ 1 ≤ c then polyGetSumC prev N M C (L - 1) a true d (c - 1) else 0) +
    ((List.range (L - 3)).map fun i =>
      let t := i + 2
      ((List.range M).map fun dL =>
        ((List.range (c + 1)).map fun cL =>
          (if 1 ≤ c ∧ cL ≤ c - 1 ∧ dL ≤ d + D ∧ d + D - dL < M then
            polyGetSumC prev N M C t a true dL cL *
              polyGetSumC prev N M C (L - t) true b (d + D - dL) (c - 1 - cL)
           else 0) +
          (if dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
            polyGetSumC prev N M C t a false dL cL *
              polyGetSumC prev N M C (L - t) false b (d + D - dL - 1) (c - cL)
           else 0) +
          (if 1 ≤ c ∧ cL ≤ c - 1 ∧ dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
            polyGetSumC prev N M C t a true dL cL *
              polyGetSumC prev N M C (L - t) true b (d + D - dL - 1) (c - 1 - cL)
           else 0) +
          (if dL + 2 ≤ d + D ∧ d + D - dL - 2 < M then
            polyGetSumC prev N M C t a false dL cL *
              polyGetSumC prev N M C (L - t) false b (d + D - dL - 2) (c - cL)
           else 0)).sum).sum).sum

lemma polyGetC_cons_lt {row : List ℕ} {prev : List (List ℕ)} {N M C L : ℕ} (hL : L ≤ N)
    (a b has0 : Bool) (d c : ℕ) :
    polyGetC (row :: prev) (N + 1) M C L a b has0 d c = polyGetC prev N M C L a b has0 d c := by
  simp only [polyGetC, show N + 1 - L = (N - L) + 1 by omega, List.getD_cons_succ]

def checkCertCRowRange (D M C L lo len : ℕ) (row : List ℕ) (prev : List (List ℕ)) : Bool :=
  (List.range len).all fun off =>
    let idx := lo + off
    let c := idx % C
    let q1 := idx / C
    let d := q1 % M
    let q2 := q1 / M
    let has0 := q2 % 2 == 1
    let b := (q2 / 2) % 2 == 1
    let a := (q2 / 4) % 2 == 1
    decide (row.getD idx 0 = polyStepValC D M C (L - 1) L prev a b has0 d c)

def checkCertCRow (D M C L : ℕ) (row : List ℕ) (prev : List (List ℕ)) : Bool :=
  checkCertCRowRange D M C L 0 (8 * M * C) row prev

lemma checkCertCRowRange_split (D M C L lo len1 len2 : ℕ) (row : List ℕ) (prev : List (List ℕ))
    (h1 : checkCertCRowRange D M C L lo len1 row prev = true)
    (h2 : checkCertCRowRange D M C L (lo + len1) len2 row prev = true) :
    checkCertCRowRange D M C L lo (len1 + len2) row prev = true := by
  simp only [checkCertCRowRange, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1 h2 ⊢
  intro off hoff
  by_cases hlt : off < len1
  · exact h1 off hlt
  · have := h2 (off - len1) (by omega)
    rwa [show lo + len1 + (off - len1) = lo + off by omega] at this

lemma checkCertCRow_of_4 (D M C L q : ℕ) (hq : 4 * q = 8 * M * C) (row : List ℕ) (prev : List (List ℕ))
    (h0 : checkCertCRowRange D M C L 0 q row prev = true)
    (h1 : checkCertCRowRange D M C L q q row prev = true)
    (h2 : checkCertCRowRange D M C L (2 * q) q row prev = true)
    (h3 : checkCertCRowRange D M C L (3 * q) q row prev = true) :
    checkCertCRow D M C L row prev = true := by
  dsimp only [checkCertCRow]
  rw [← hq]
  have h01 := checkCertCRowRange_split D M C L 0 q q row prev h0 (by simpa using h1)
  have h02 := checkCertCRowRange_split D M C L 0 (q + q) q row prev h01
    (by rwa [show 0 + (q + q) = 2 * q by omega])
  have h03 := checkCertCRowRange_split D M C L 0 (q + q + q) q row prev h02
    (by rwa [show 0 + (q + q + q) = 3 * q by omega])
  rwa [show q + q + q + q = 4 * q by omega] at h03

lemma checkCertCRow_spec {D M C N : ℕ} (hM : 0 < M) (hC : 0 < C) {row : List ℕ} {prev : List (List ℕ)}
    (h : checkCertCRow D M C (N + 1) row prev = true)
    (a b has0 : Bool) {d c : ℕ} (hd : d < M) (hc : c < C) :
    polyGetC (row :: prev) (N + 1) M C (N + 1) a b has0 d c =
      polyStepValC D M C N (N + 1) prev a b has0 d c := by
  simp only [checkCertCRow, checkCertCRowRange, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Nat.add_sub_cancel, Nat.zero_add] at h
  have hlt : polyIdxC M C a b has0 d c < 8 * M * C := by
    dsimp only [polyIdxC]
    have hq : ((if a then 4 else 0) + (if b then 2 else 0) + (if has0 then 1 else 0)) * M + d < 8 * M := by
      cases a <;> cases b <;> cases has0 <;> simp <;> nlinarith
    nlinarith
  have heq := h (polyIdxC M C a b has0 d c) hlt
  simp only [polyGetC, Nat.sub_self, List.getD_cons_zero]
  rw [heq]
  set k0 := (if a then 4 else 0) + (if b then 2 else 0) + (if has0 then 1 else 0)
  have hdec : polyIdxC M C a b has0 d c = (k0 * M + d) * C + c := rfl
  have hmodC : polyIdxC M C a b has0 d c % C = c := by
    rw [hdec, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
  have hdivC : polyIdxC M C a b has0 d c / C = k0 * M + d := by
    rw [hdec, Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hc, add_zero]
  have hmodM : (polyIdxC M C a b has0 d c / C) % M = d := by
    rw [hdivC, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
  have hdivM : (polyIdxC M C a b has0 d c / C) / M = k0 := by
    rw [hdivC, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hd, add_zero]
  have ha : ((polyIdxC M C a b has0 d c / C / M / 4) % 2 == 1) = a := by
    rw [hdivM]; dsimp only [k0]; cases a <;> cases b <;> cases has0 <;> decide
  have hb : ((polyIdxC M C a b has0 d c / C / M / 2) % 2 == 1) = b := by
    rw [hdivM]; dsimp only [k0]; cases a <;> cases b <;> cases has0 <;> decide
  have hh : ((polyIdxC M C a b has0 d c / C / M) % 2 == 1) = has0 := by
    rw [hdivM]; dsimp only [k0]; cases a <;> cases b <;> cases has0 <;> decide
  rw [hmodC, hmodM, ha, hb, hh]

def checkCertC (D M C : ℕ) : ℕ → List (List ℕ) → Bool
  | 0, [row0] => row0 == List.replicate (8 * M * C) 0
  | L + 1, row :: prev => checkCertCRow D M C (L + 1) row prev && checkCertC D M C L prev
  | _, _ => false

lemma checkCertC_cons (D M C L : ℕ) (row : List ℕ) (prev : List (List ℕ))
    (h1 : checkCertCRow D M C (L + 1) row prev = true)
    (h2 : checkCertC D M C L prev = true) :
    checkCertC D M C (L + 1) (row :: prev) = true := by
  simp [checkCertC, h1, h2]

lemma polyStepValC_le_indepPolySet (D M C N : ℕ) (prev : List (List ℕ))
    (hprev : ∀ L' ≤ N, ∀ a' b' has0', ∀ d' < M, ∀ c' < C,
      polyGetC prev N M C L' a' b' has0' d' c' ≤ (indepPolySet L' a' b' has0' ((d' : ℤ) - D) c').card)
    (a b has0 : Bool) {d c : ℕ} (hd : d < M) (hc : c < C) :
    polyStepValC D M C N (N + 1) prev a b has0 d c ≤
      (indepPolySet (N + 1) a b has0 ((d : ℤ) - D) c).card := by
  have hih_sum : ∀ L' ≤ N, ∀ a' b', ∀ d' < M, ∀ c' < C,
      polyGetSumC prev N M C L' a' b' d' c' ≤
        (indepPolySum L' a' b' ((d' : ℤ) - D) c').card := fun L' hL' a' b' d' hd' c' hc' => by
    rw [polyGetSumC, indepPolySum_card]
    exact Nat.add_le_add (hprev L' hL' a' b' false d' hd' c' hc') (hprev L' hL' a' b' true d' hd' c' hc')
  dsimp only [polyStepValC]
  by_cases h2 : N + 1 < 2
  · rw [if_pos h2]; exact Nat.zero_le _
  · rw [if_neg h2]
    by_cases heq2 : N + 1 = 2
    · rw [if_pos heq2]
      split_ifs with hcond
      · rw [heq2, hcond.1, hcond.2.1, hcond.2.2, sub_self]; exact indepPolySet_base 2 a b
      · exact Nat.zero_le _
    · rw [if_neg heq2]
      have hL3 : 3 ≤ N + 1 := by omega
      cases has0
      · simp only [↓reduceIte, Nat.add_sub_cancel]
        refine le_trans ?_ (indepPolySet_P0_step hL3 a b ((d : ℤ) - D) c)
        simp only [Nat.add_sub_cancel]
        have h1 : polyGetSumC prev N M C N false b d c ≤
            (indepPolySet N false b false ((d : ℤ) - D) c).card +
            (indepPolySet N false b true ((d : ℤ) - D) c).card :=
          Nat.add_le_add (hprev N le_rfl false b false d hd c hc) (hprev N le_rfl false b true d hd c hc)
        have h2' : (if a = false ∧ 1 ≤ c ∧ d + 1 < M then polyGetC prev N M C N true b true (d + 1) (c - 1) else 0) ≤
            (if a = false ∧ 1 ≤ c then (indepPolySet N true b true ((d : ℤ) - D + 1) (c - 1)).card else 0) := by
          by_cases hac : a = false ∧ 1 ≤ c
          · rw [if_pos hac]
            split_ifs with hd1
            · have := hprev N le_rfl true b true (d + 1) hd1.2.2 (c - 1) (by omega)
              rwa [show ((d + 1 : ℕ) : ℤ) - D = (d : ℤ) - D + 1 by omega] at this
            · exact Nat.zero_le _
          · rw [if_neg (fun h => hac ⟨h.1, h.2.1⟩), if_neg hac]
        have h3 : (if 1 ≤ d then polyGetSumC prev N M C N false b (d - 1) c else 0) ≤
            (indepPolySet N false b false ((d : ℤ) - D - 1) c).card +
            (indepPolySet N false b true ((d : ℤ) - D - 1) c).card := by
          split_ifs with hd1
          · have h3a := hprev N le_rfl false b false (d - 1) (by omega) c hc
            have h3b := hprev N le_rfl false b true (d - 1) (by omega) c hc
            have hz : ((d - 1 : ℕ) : ℤ) - D = (d : ℤ) - D - 1 := by omega
            rw [hz] at h3a h3b; exact Nat.add_le_add h3a h3b
          · exact Nat.zero_le _
        have h4 : (if a = false ∧ 1 ≤ c then polyGetSumC prev N M C N true b d (c - 1) else 0) ≤
            (if a = false ∧ 1 ≤ c then
              (indepPolySet N true b false ((d : ℤ) - D) (c - 1)).card +
              (indepPolySet N true b true ((d : ℤ) - D) (c - 1)).card else 0) := by
          split_ifs with hac
          · exact Nat.add_le_add (hprev N le_rfl true b false d hd (c - 1) (by omega))
              (hprev N le_rfl true b true d hd (c - 1) (by omega))
          · exact Nat.zero_le _
        omega
      · simp only [Bool.true_eq_false, ↓reduceIte, Nat.add_sub_cancel]
        let Rd : Finset ℤ := (Finset.range M).image fun dL : ℕ => (dL : ℤ) - D
        refine le_trans ?_ (indepPolySet_P1_step hL3 a b ((d : ℤ) - D) c Rd)
        simp only [Nat.add_sub_cancel]
        have hE0 : (if 1 ≤ d then polyGetSumC prev N M C N a false (d - 1) c else 0) ≤
            (indepPolySum N a false ((d : ℤ) - D - 1) c).card := by
          split_ifs with hd1
          · have := hih_sum N le_rfl a false (d - 1) (by omega) c hc
            rwa [show ((d - 1 : ℕ) : ℤ) - D = (d : ℤ) - D - 1 by omega] at this
          · exact Nat.zero_le _
        have hE1 : (if b = false ∧ 1 ≤ c then polyGetSumC prev N M C N a true d (c - 1) else 0) ≤
            (if b = false ∧ 1 ≤ c then (indepPolySum N a true ((d : ℤ) - D) (c - 1)).card else 0) := by
          split_ifs with hbc
          · exact hih_sum N le_rfl a true d hd (c - 1) (by omega)
          · exact Nat.zero_le _
        have hSp : ((List.range (N + 1 - 3)).map fun i =>
            let t := i + 2
            ((List.range M).map fun dL =>
              ((List.range (c + 1)).map fun cL =>
                (if 1 ≤ c ∧ cL ≤ c - 1 ∧ dL ≤ d + D ∧ d + D - dL < M then
                  polyGetSumC prev N M C t a true dL cL *
                    polyGetSumC prev N M C (N + 1 - t) true b (d + D - dL) (c - 1 - cL)
                 else 0) +
                (if dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
                  polyGetSumC prev N M C t a false dL cL *
                    polyGetSumC prev N M C (N + 1 - t) false b (d + D - dL - 1) (c - cL)
                 else 0) +
                (if 1 ≤ c ∧ cL ≤ c - 1 ∧ dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
                  polyGetSumC prev N M C t a true dL cL *
                    polyGetSumC prev N M C (N + 1 - t) true b (d + D - dL - 1) (c - 1 - cL)
                 else 0) +
                (if dL + 2 ≤ d + D ∧ d + D - dL - 2 < M then
                  polyGetSumC prev N M C t a false dL cL *
                    polyGetSumC prev N M C (N + 1 - t) false b (d + D - dL - 2) (c - cL)
                 else 0)).sum).sum).sum ≤
            ∑ t ∈ Finset.Icc 2 (N + 1 - 2),
              ∑ dL ∈ Rd, ∑ cL ∈ Finset.range (c + 1),
                ((if 1 ≤ c ∧ cL ≤ c - 1 then
                    (indepPolySum t a true dL cL).card *
                      (indepPolySum (N + 1 - t) true b (((d : ℤ) - D) - dL) (c - 1 - cL)).card
                  else 0) +
                 (indepPolySum t a false dL cL).card *
                   (indepPolySum (N + 1 - t) false b (((d : ℤ) - D) - dL - 1) (c - cL)).card +
                 (if 1 ≤ c ∧ cL ≤ c - 1 then
                    (indepPolySum t a true dL cL).card *
                      (indepPolySum (N + 1 - t) true b (((d : ℤ) - D) - dL - 1) (c - 1 - cL)).card
                  else 0) +
                 (indepPolySum t a false dL cL).card *
                   (indepPolySum (N + 1 - t) false b (((d : ℤ) - D) - dL - 2) (c - cL)).card) := by
          rw [list_sum_range_eq_finset_sum]
          have hIcc : Finset.Icc 2 (N + 1 - 2) = (Finset.range (N + 1 - 3)).image (fun i => i + 2) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨ht2, htN⟩; exact ⟨t - 2, by omega, by omega⟩
            · rintro ⟨i, hi, rfl⟩; omega
          rw [hIcc, Finset.sum_image (by intro i _ j _ h; dsimp at h; omega)]
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < N + 1 - 3 := Finset.mem_range.mp hi
          set t := i + 2
          have htN : t ≤ N := by omega
          have hLtN : N + 1 - t ≤ N := by omega
          rw [list_sum_range_eq_finset_sum]
          have hinj : Set.InjOn (fun dL : ℕ => (dL : ℤ) - D) (Finset.range M : Set ℕ) := by
            intro x _ y _ h; dsimp at h; omega
          dsimp only [Rd]
          rw [Finset.sum_image hinj]
          refine Finset.sum_le_sum fun dL hdL => ?_
          have hdL' : dL < M := Finset.mem_range.mp hdL
          rw [list_sum_range_eq_finset_sum]
          refine Finset.sum_le_sum fun cL hcL => ?_
          have hcL' : cL ≤ c := by have := Finset.mem_range.mp hcL; omega
          have hA : (if 1 ≤ c ∧ cL ≤ c - 1 ∧ dL ≤ d + D ∧ d + D - dL < M then
              polyGetSumC prev N M C t a true dL cL *
                polyGetSumC prev N M C (N + 1 - t) true b (d + D - dL) (c - 1 - cL) else 0) ≤
              (if 1 ≤ c ∧ cL ≤ c - 1 then
                (indepPolySum t a true ((dL : ℤ) - D) cL).card *
                  (indepPolySum (N + 1 - t) true b (((d : ℤ) - D) - ((dL : ℤ) - D)) (c - 1 - cL)).card
               else 0) := by
            by_cases hcc : 1 ≤ c ∧ cL ≤ c - 1
            · rw [if_pos hcc]
              split_ifs with hdd
              · have hL := hih_sum t htN a true dL hdL' cL (by omega)
                have hR := hih_sum (N + 1 - t) hLtN true b (d + D - dL) hdd.2.2.2 (c - 1 - cL) (by omega)
                have hz : ((d + D - dL : ℕ) : ℤ) - D = ((d : ℤ) - D) - ((dL : ℤ) - D) := by omega
                rw [hz] at hR; exact Nat.mul_le_mul hL hR
              · exact Nat.zero_le _
            · rw [if_neg (fun h => hcc ⟨h.1, h.2.1⟩), if_neg hcc]
          have hB : (if dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
              polyGetSumC prev N M C t a false dL cL *
                polyGetSumC prev N M C (N + 1 - t) false b (d + D - dL - 1) (c - cL) else 0) ≤
              (indepPolySum t a false ((dL : ℤ) - D) cL).card *
                (indepPolySum (N + 1 - t) false b (((d : ℤ) - D) - ((dL : ℤ) - D) - 1) (c - cL)).card := by
            split_ifs with hdd
            · have hL := hih_sum t htN a false dL hdL' cL (by omega)
              have hR := hih_sum (N + 1 - t) hLtN false b (d + D - dL - 1) hdd.2 (c - cL) (by omega)
              have hz : ((d + D - dL - 1 : ℕ) : ℤ) - D = ((d : ℤ) - D) - ((dL : ℤ) - D) - 1 := by omega
              rw [hz] at hR; exact Nat.mul_le_mul hL hR
            · exact Nat.zero_le _
          have hC' : (if 1 ≤ c ∧ cL ≤ c - 1 ∧ dL + 1 ≤ d + D ∧ d + D - dL - 1 < M then
              polyGetSumC prev N M C t a true dL cL *
                polyGetSumC prev N M C (N + 1 - t) true b (d + D - dL - 1) (c - 1 - cL) else 0) ≤
              (if 1 ≤ c ∧ cL ≤ c - 1 then
                (indepPolySum t a true ((dL : ℤ) - D) cL).card *
                  (indepPolySum (N + 1 - t) true b (((d : ℤ) - D) - ((dL : ℤ) - D) - 1) (c - 1 - cL)).card
               else 0) := by
            by_cases hcc : 1 ≤ c ∧ cL ≤ c - 1
            · rw [if_pos hcc]
              split_ifs with hdd
              · have hL := hih_sum t htN a true dL hdL' cL (by omega)
                have hR := hih_sum (N + 1 - t) hLtN true b (d + D - dL - 1) hdd.2.2.2 (c - 1 - cL) (by omega)
                have hz : ((d + D - dL - 1 : ℕ) : ℤ) - D = ((d : ℤ) - D) - ((dL : ℤ) - D) - 1 := by omega
                rw [hz] at hR; exact Nat.mul_le_mul hL hR
              · exact Nat.zero_le _
            · rw [if_neg (fun h => hcc ⟨h.1, h.2.1⟩), if_neg hcc]
          have hD' : (if dL + 2 ≤ d + D ∧ d + D - dL - 2 < M then
              polyGetSumC prev N M C t a false dL cL *
                polyGetSumC prev N M C (N + 1 - t) false b (d + D - dL - 2) (c - cL) else 0) ≤
              (indepPolySum t a false ((dL : ℤ) - D) cL).card *
                (indepPolySum (N + 1 - t) false b (((d : ℤ) - D) - ((dL : ℤ) - D) - 2) (c - cL)).card := by
            split_ifs with hdd
            · have hL := hih_sum t htN a false dL hdL' cL (by omega)
              have hR := hih_sum (N + 1 - t) hLtN false b (d + D - dL - 2) hdd.2 (c - cL) (by omega)
              have hz : ((d + D - dL - 2 : ℕ) : ℤ) - D = ((d : ℤ) - D) - ((dL : ℤ) - D) - 2 := by omega
              rw [hz] at hR; exact Nat.mul_le_mul hL hR
            · exact Nat.zero_le _
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hC') hD'
        exact Nat.add_le_add (Nat.add_le_add hE0 hE1) hSp

lemma polyCertC_le_indepPolySet (D M C : ℕ) (hM : 0 < M) (hC : 0 < C) :
    ∀ N tbl, checkCertC D M C N tbl = true →
      ∀ L ≤ N, ∀ a b has0, ∀ d < M, ∀ c < C,
        polyGetC tbl N M C L a b has0 d c ≤ (indepPolySet L a b has0 ((d : ℤ) - D) c).card := by
  intro N
  induction N with
  | zero =>
    intro tbl hcert L hL a b has0 d _ c _
    have hL0 : L = 0 := by omega
    subst hL0
    cases tbl with
    | nil => simp [checkCertC] at hcert
    | cons row0 rest =>
      cases rest with
      | cons _ _ => simp [checkCertC] at hcert
      | nil =>
        simp only [checkCertC, beq_iff_eq] at hcert
        subst hcert
        simp only [polyGetC, Nat.sub_self, List.getD_cons_zero]
        by_cases hlt : polyIdxC M C a b has0 d c < 8 * M * C
        · rw [List.getD_eq_getElem _ _ (by simp [hlt])]; simp
        · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
  | succ N ih =>
    intro tbl hcert L hL a b has0 d hd c hc
    cases tbl with
    | nil => simp [checkCertC] at hcert
    | cons row prev =>
      simp only [checkCertC, Bool.and_eq_true] at hcert
      rcases lt_or_eq_of_le hL with hlt | rfl
      · rw [polyGetC_cons_lt (by omega)]
        exact ih prev hcert.2 L (by omega) a b has0 d hd c hc
      · rw [checkCertCRow_spec hM hC hcert.1 a b has0 hd hc]
        exact polyStepValC_le_indepPolySet D M C N prev (ih prev hcert.2) a b has0 hd hc

def certC11_r0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def certC11_r1 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def certC11_r2 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def certC11_r3 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def certC11_r4 : List ℕ := [0, 0, 1, 0, 0, 0, 1, 4, 1, 0, 0, 0, 3, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 5, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]
def certC11_r5 : List ℕ := [0, 0, 3, 0, 0, 0, 1, 9, 11, 0, 0, 0, 6, 23, 8, 0, 0, 0, 10, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 0, 0, 0, 3, 21, 10, 0, 0, 0, 11, 22, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 7, 4, 0, 0, 0, 6, 18, 3, 0, 0, 0, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 3, 15, 3, 0, 0, 0, 11, 16, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 6, 3, 0, 0, 0, 6, 15, 2, 0, 0, 0, 10, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 3, 18, 4, 0, 0, 0, 11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 6, 10, 0, 0, 0, 0, 10, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 12, 0, 0, 0, 0, 11, 12, 0, 0, 0, 0]
def certC11_r6 : List ℕ := [0, 0, 6, 4, 0, 0, 1, 16, 48, 10, 0, 0, 10, 76, 87, 6, 0, 0, 30, 101, 45, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 24, 7, 0, 0, 4, 54, 87, 7, 0, 0, 26, 135, 69, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 13, 25, 0, 0, 0, 10, 62, 46, 0, 0, 0, 30, 81, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 11, 0, 0, 0, 4, 42, 41, 0, 0, 0, 26, 106, 33, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 12, 21, 0, 0, 0, 10, 56, 36, 0, 0, 0, 30, 80, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 15, 0, 0, 0, 4, 48, 51, 0, 0, 0, 26, 116, 39, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 9, 7, 0, 0, 0, 10, 42, 12, 0, 0, 0, 30, 60, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0, 4, 36, 17, 0, 0, 0, 26, 87, 13, 0, 0, 0]
def certC11_r7 : List ℕ := [0, 0, 10, 23, 0, 0, 1, 25, 142, 109, 0, 0, 15, 190, 466, 156, 0, 0, 70, 422, 484, 70, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 58, 67, 0, 0, 5, 110, 384, 160, 0, 0, 50, 480, 701, 102, 0, 0, 0, 0, 6, 6, 0, 0, 1, 21, 87, 29, 0, 0, 15, 160, 288, 42, 0, 0, 70, 347, 291, 19, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 33, 15, 0, 0, 5, 90, 222, 37, 0, 0, 50, 395, 414, 24, 0, 0, 0, 0, 6, 5, 0, 0, 1, 20, 78, 22, 0, 0, 15, 150, 246, 30, 0, 0, 70, 366, 288, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5, 42, 22, 0, 0, 5, 100, 264, 49, 0, 0, 50, 425, 474, 30, 0, 0, 0, 0, 3, 0, 0, 0, 1, 16, 39, 0, 0, 0, 15, 120, 123, 0, 0, 0, 70, 291, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 21, 0, 0, 0, 5, 80, 132, 0, 0, 0, 50, 340, 237, 0, 0, 0]
def certC11_r8 : List ℕ := [0, 0, 15, 76, 29, 0, 1, 36, 335, 588, 93, 0, 21, 400, 1725, 1476, 109, 0, 140, 1322, 2826, 1250, 43, 0, 0, 0, 0, 14, 10, 0, 0, 6, 115, 312, 63, 0, 6, 195, 1200, 1314, 111, 0, 85, 1295, 3743, 1855, 59, 0, 0, 0, 10, 31, 0, 0, 1, 31, 226, 243, 0, 0, 21, 345, 1170, 615, 0, 0, 140, 1112, 1846, 503, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 74, 117, 0, 0, 6, 165, 780, 501, 0, 0, 85, 1100, 2481, 736, 0, 0, 0, 0, 10, 28, 0, 0, 1, 30, 210, 204, 0, 0, 21, 330, 1050, 492, 0, 0, 140, 1202, 2035, 488, 0, 0, 0, 0, 0, 8, 0, 0, 0, 6, 90, 156, 0, 0, 6, 180, 900, 624, 0, 0, 85, 1170, 2781, 880, 0, 0, 0, 0, 6, 7, 0, 0, 1, 25, 126, 51, 0, 0, 21, 275, 630, 123, 0, 0, 140, 992, 1215, 122, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5, 54, 39, 0, 0, 6, 150, 540, 156, 0, 0, 85, 975, 1674, 220, 0, 0]
def certC11_r9 : List ℕ := [0, 0, 21, 190, 231, 0, 1, 49, 681, 2190, 1179, 0, 28, 749, 5055, 8421, 2372, 0, 252, 3437, 11866, 10711, 1690, 0, 0, 0, 0, 30, 70, 0, 0, 7, 201, 1010, 721, 0, 7, 315, 3030, 6550, 2188, 0, 133, 2940, 14175, 15471, 2483, 0, 0, 0, 15, 96, 48, 0, 1, 43, 490, 1116, 246, 0, 28, 658, 3650, 4320, 499, 0, 252, 2947, 8244, 5244, 342, 0, 0, 0, 0, 14, 11, 0, 0, 6, 140, 484, 134, 0, 7, 273, 2125, 3170, 413, 0, 133, 2555, 10109, 7791, 498, 0, 0, 0, 15, 90, 39, 0, 1, 42, 465, 990, 195, 0, 28, 637, 3375, 3690, 376, 0, 252, 3212, 9494, 5895, 322, 0, 0, 0, 0, 20, 20, 0, 0, 7, 165, 610, 185, 0, 7, 294, 2400, 3800, 536, 0, 133, 2695, 11159, 9063, 620, 0, 0, 0, 10, 36, 0, 0, 1, 36, 310, 396, 0, 0, 28, 546, 2250, 1476, 0, 0, 252, 2722, 6277, 2355, 0, 0, 0, 0, 0, 8, 0, 0, 0, 6, 110, 244, 0, 0, 7, 252, 1600, 1520, 0, 0, 133, 2310, 7472, 3648, 0, 0]
def certC11_r10 : List ℕ := [0, 0, 28, 400, 1021, 244, 1, 64, 1246, 6450, 7601, 916, 36, 1288, 12593, 35105, 23013, 1532, 420, 7826, 40033, 61806, 23691, 942, 0, 0, 0, 55, 271, 96, 0, 8, 322, 2615, 4162, 606, 8, 476, 6615, 24100, 19140, 1426, 196, 5922, 43027, 84136, 35679, 1338, 0, 0, 21, 230, 347, 0, 1, 57, 939, 3730, 2599, 0, 36, 1148, 9513, 20412, 7936, 0, 420, 6818, 29160, 34274, 7755, 0, 0, 0, 0, 30, 77, 0, 0, 7, 237, 1450, 1318, 0, 8, 420, 4893, 13450, 6134, 0, 196, 5236, 32282, 48664, 12177, 0, 0, 0, 21, 220, 301, 0, 1, 56, 903, 3420, 2201, 0, 36, 1120, 8967, 18171, 6460, 0, 420, 7441, 34126, 41153, 8733, 0, 0, 0, 0, 40, 121, 0, 0, 8, 273, 1760, 1716, 0, 8, 448, 5439, 15700, 7610, 0, 196, 5488, 35222, 55505, 14661, 0, 0, 0, 15, 110, 59, 0, 1, 49, 645, 1710, 439, 0, 36, 980, 6405, 9090, 1292, 0, 420, 6433, 24128, 20525, 1752, 0, 0, 0, 0, 20, 23, 0, 0, 7, 195, 880, 342, 0, 8, 392, 3885, 7850, 1522, 0, 196, 4802, 25276, 28026, 2958, 0]
def certC11_r11 : List ℕ := [0, 0, 36, 749, 3312, 2478, 1, 81, 2108, 16135, 33935, 13389, 45, 2076, 27832, 117898, 143292, 33211, 660, 16128, 115197, 274495, 198181, 28632, 0, 0, 0, 91, 776, 870, 0, 9, 484, 5817, 16672, 8157, 9, 684, 12992, 72177, 107660, 28688, 276, 10920, 111717, 346476, 292993, 43503, 0, 0, 28, 470, 1434, 424, 1, 73, 1645, 10165, 14781, 2303, 45, 1872, 21756, 74608, 62953, 5772, 660, 14238, 87083, 166204, 82553, 4710, 0, 0, 0, 55, 296, 113, 0, 8, 371, 3555, 6878, 1282, 9, 612, 9996, 44310, 44843, 4566, 276, 9786, 87007, 219498, 129328, 7566, 0, 0, 28, 455, 1292, 340, 1, 72, 1596, 9520, 13055, 1862, 45, 1836, 20776, 68270, 53916, 4480, 660, 15512, 102268, 205147, 101523, 5238, 0, 0, 0, 70, 426, 195, 0, 9, 420, 4200, 8598, 1723, 9, 648, 10976, 50715, 53937, 5858, 276, 10206, 94063, 246642, 152019, 9420, 0, 0, 21, 260, 424, 0, 1, 64, 1197, 5440, 4341, 0, 45, 1632, 15582, 39042, 17987, 0, 660, 13622, 75848, 116800, 34002, 0, 0, 0, 0, 40, 136, 0, 0, 8, 315, 2400, 2854, 0, 9, 576, 8232, 28980, 17973, 0, 276, 9072, 70872, 142522, 51432, 0]
def certTblC11 : List (List ℕ) := [certC11_r11, certC11_r10, certC11_r9, certC11_r8, certC11_r7, certC11_r6, certC11_r5, certC11_r4, certC11_r3, certC11_r2, certC11_r1, certC11_r0]

lemma certTblC11_c0 : checkCertC 1 4 6 0 (certTblC11.drop 11) = true := by decide
lemma certTblC11_r1_0 : checkCertCRowRange 1 4 6 1 0 48 certC11_r1 (certTblC11.drop 11) = true := by decide
lemma certTblC11_r1_1 : checkCertCRowRange 1 4 6 1 48 48 certC11_r1 (certTblC11.drop 11) = true := by decide
lemma certTblC11_r1_2 : checkCertCRowRange 1 4 6 1 96 48 certC11_r1 (certTblC11.drop 11) = true := by decide
lemma certTblC11_r1_3 : checkCertCRowRange 1 4 6 1 144 48 certC11_r1 (certTblC11.drop 11) = true := by decide
lemma certTblC11_r2_0 : checkCertCRowRange 1 4 6 2 0 48 certC11_r2 (certTblC11.drop 10) = true := by decide
lemma certTblC11_r2_1 : checkCertCRowRange 1 4 6 2 48 48 certC11_r2 (certTblC11.drop 10) = true := by decide
lemma certTblC11_r2_2 : checkCertCRowRange 1 4 6 2 96 48 certC11_r2 (certTblC11.drop 10) = true := by decide
lemma certTblC11_r2_3 : checkCertCRowRange 1 4 6 2 144 48 certC11_r2 (certTblC11.drop 10) = true := by decide
lemma certTblC11_r3_0 : checkCertCRowRange 1 4 6 3 0 48 certC11_r3 (certTblC11.drop 9) = true := by decide
lemma certTblC11_r3_1 : checkCertCRowRange 1 4 6 3 48 48 certC11_r3 (certTblC11.drop 9) = true := by decide
lemma certTblC11_r3_2 : checkCertCRowRange 1 4 6 3 96 48 certC11_r3 (certTblC11.drop 9) = true := by decide
lemma certTblC11_r3_3 : checkCertCRowRange 1 4 6 3 144 48 certC11_r3 (certTblC11.drop 9) = true := by decide
lemma certTblC11_r4_0 : checkCertCRowRange 1 4 6 4 0 48 certC11_r4 (certTblC11.drop 8) = true := by decide
lemma certTblC11_r4_1 : checkCertCRowRange 1 4 6 4 48 48 certC11_r4 (certTblC11.drop 8) = true := by decide
lemma certTblC11_r4_2 : checkCertCRowRange 1 4 6 4 96 48 certC11_r4 (certTblC11.drop 8) = true := by decide
lemma certTblC11_r4_3 : checkCertCRowRange 1 4 6 4 144 48 certC11_r4 (certTblC11.drop 8) = true := by decide
lemma certTblC11_r5_0 : checkCertCRowRange 1 4 6 5 0 48 certC11_r5 (certTblC11.drop 7) = true := by decide
lemma certTblC11_r5_1 : checkCertCRowRange 1 4 6 5 48 48 certC11_r5 (certTblC11.drop 7) = true := by decide
lemma certTblC11_r5_2 : checkCertCRowRange 1 4 6 5 96 48 certC11_r5 (certTblC11.drop 7) = true := by decide
lemma certTblC11_r5_3 : checkCertCRowRange 1 4 6 5 144 48 certC11_r5 (certTblC11.drop 7) = true := by decide
lemma certTblC11_r6_0 : checkCertCRowRange 1 4 6 6 0 48 certC11_r6 (certTblC11.drop 6) = true := by decide
lemma certTblC11_r6_1 : checkCertCRowRange 1 4 6 6 48 48 certC11_r6 (certTblC11.drop 6) = true := by decide
lemma certTblC11_r6_2 : checkCertCRowRange 1 4 6 6 96 48 certC11_r6 (certTblC11.drop 6) = true := by decide
lemma certTblC11_r6_3 : checkCertCRowRange 1 4 6 6 144 48 certC11_r6 (certTblC11.drop 6) = true := by decide
lemma certTblC11_r7_0 : checkCertCRowRange 1 4 6 7 0 48 certC11_r7 (certTblC11.drop 5) = true := by decide
lemma certTblC11_r7_1 : checkCertCRowRange 1 4 6 7 48 48 certC11_r7 (certTblC11.drop 5) = true := by decide
lemma certTblC11_r7_2 : checkCertCRowRange 1 4 6 7 96 48 certC11_r7 (certTblC11.drop 5) = true := by decide
lemma certTblC11_r7_3 : checkCertCRowRange 1 4 6 7 144 48 certC11_r7 (certTblC11.drop 5) = true := by decide
lemma certTblC11_r8_0 : checkCertCRowRange 1 4 6 8 0 48 certC11_r8 (certTblC11.drop 4) = true := by decide
lemma certTblC11_r8_1 : checkCertCRowRange 1 4 6 8 48 48 certC11_r8 (certTblC11.drop 4) = true := by decide
lemma certTblC11_r8_2 : checkCertCRowRange 1 4 6 8 96 48 certC11_r8 (certTblC11.drop 4) = true := by decide
lemma certTblC11_r8_3 : checkCertCRowRange 1 4 6 8 144 48 certC11_r8 (certTblC11.drop 4) = true := by decide
lemma certTblC11_r9_0 : checkCertCRowRange 1 4 6 9 0 48 certC11_r9 (certTblC11.drop 3) = true := by decide
lemma certTblC11_r9_1 : checkCertCRowRange 1 4 6 9 48 48 certC11_r9 (certTblC11.drop 3) = true := by decide
lemma certTblC11_r9_2 : checkCertCRowRange 1 4 6 9 96 48 certC11_r9 (certTblC11.drop 3) = true := by decide
lemma certTblC11_r9_3 : checkCertCRowRange 1 4 6 9 144 48 certC11_r9 (certTblC11.drop 3) = true := by decide
lemma certTblC11_r10_0 : checkCertCRowRange 1 4 6 10 0 48 certC11_r10 (certTblC11.drop 2) = true := by decide
lemma certTblC11_r10_1 : checkCertCRowRange 1 4 6 10 48 48 certC11_r10 (certTblC11.drop 2) = true := by decide
lemma certTblC11_r10_2 : checkCertCRowRange 1 4 6 10 96 48 certC11_r10 (certTblC11.drop 2) = true := by decide
lemma certTblC11_r10_3 : checkCertCRowRange 1 4 6 10 144 48 certC11_r10 (certTblC11.drop 2) = true := by decide
lemma certTblC11_r11_0 : checkCertCRowRange 1 4 6 11 0 48 certC11_r11 (certTblC11.drop 1) = true := by decide
lemma certTblC11_r11_1 : checkCertCRowRange 1 4 6 11 48 48 certC11_r11 (certTblC11.drop 1) = true := by decide
lemma certTblC11_r11_2 : checkCertCRowRange 1 4 6 11 96 48 certC11_r11 (certTblC11.drop 1) = true := by decide
lemma certTblC11_r11_3 : checkCertCRowRange 1 4 6 11 144 48 certC11_r11 (certTblC11.drop 1) = true := by decide
lemma certTblC11_valid : checkCertC 1 4 6 11 certTblC11 = true := by
  have h0 : checkCertC 1 4 6 0 (certTblC11.drop 11) = true := certTblC11_c0
  have h1 : checkCertC 1 4 6 1 (certTblC11.drop 10) = true := checkCertC_cons 1 4 6 0 certC11_r1 (certTblC11.drop 11) (checkCertCRow_of_4 1 4 6 1 48 (by omega) certC11_r1 (certTblC11.drop 11) certTblC11_r1_0 certTblC11_r1_1 certTblC11_r1_2 certTblC11_r1_3) h0
  have h2 : checkCertC 1 4 6 2 (certTblC11.drop 9) = true := checkCertC_cons 1 4 6 1 certC11_r2 (certTblC11.drop 10) (checkCertCRow_of_4 1 4 6 2 48 (by omega) certC11_r2 (certTblC11.drop 10) certTblC11_r2_0 certTblC11_r2_1 certTblC11_r2_2 certTblC11_r2_3) h1
  have h3 : checkCertC 1 4 6 3 (certTblC11.drop 8) = true := checkCertC_cons 1 4 6 2 certC11_r3 (certTblC11.drop 9) (checkCertCRow_of_4 1 4 6 3 48 (by omega) certC11_r3 (certTblC11.drop 9) certTblC11_r3_0 certTblC11_r3_1 certTblC11_r3_2 certTblC11_r3_3) h2
  have h4 : checkCertC 1 4 6 4 (certTblC11.drop 7) = true := checkCertC_cons 1 4 6 3 certC11_r4 (certTblC11.drop 8) (checkCertCRow_of_4 1 4 6 4 48 (by omega) certC11_r4 (certTblC11.drop 8) certTblC11_r4_0 certTblC11_r4_1 certTblC11_r4_2 certTblC11_r4_3) h3
  have h5 : checkCertC 1 4 6 5 (certTblC11.drop 6) = true := checkCertC_cons 1 4 6 4 certC11_r5 (certTblC11.drop 7) (checkCertCRow_of_4 1 4 6 5 48 (by omega) certC11_r5 (certTblC11.drop 7) certTblC11_r5_0 certTblC11_r5_1 certTblC11_r5_2 certTblC11_r5_3) h4
  have h6 : checkCertC 1 4 6 6 (certTblC11.drop 5) = true := checkCertC_cons 1 4 6 5 certC11_r6 (certTblC11.drop 6) (checkCertCRow_of_4 1 4 6 6 48 (by omega) certC11_r6 (certTblC11.drop 6) certTblC11_r6_0 certTblC11_r6_1 certTblC11_r6_2 certTblC11_r6_3) h5
  have h7 : checkCertC 1 4 6 7 (certTblC11.drop 4) = true := checkCertC_cons 1 4 6 6 certC11_r7 (certTblC11.drop 5) (checkCertCRow_of_4 1 4 6 7 48 (by omega) certC11_r7 (certTblC11.drop 5) certTblC11_r7_0 certTblC11_r7_1 certTblC11_r7_2 certTblC11_r7_3) h6
  have h8 : checkCertC 1 4 6 8 (certTblC11.drop 3) = true := checkCertC_cons 1 4 6 7 certC11_r8 (certTblC11.drop 4) (checkCertCRow_of_4 1 4 6 8 48 (by omega) certC11_r8 (certTblC11.drop 4) certTblC11_r8_0 certTblC11_r8_1 certTblC11_r8_2 certTblC11_r8_3) h7
  have h9 : checkCertC 1 4 6 9 (certTblC11.drop 2) = true := checkCertC_cons 1 4 6 8 certC11_r9 (certTblC11.drop 3) (checkCertCRow_of_4 1 4 6 9 48 (by omega) certC11_r9 (certTblC11.drop 3) certTblC11_r9_0 certTblC11_r9_1 certTblC11_r9_2 certTblC11_r9_3) h8
  have h10 : checkCertC 1 4 6 10 (certTblC11.drop 1) = true := checkCertC_cons 1 4 6 9 certC11_r10 (certTblC11.drop 2) (checkCertCRow_of_4 1 4 6 10 48 (by omega) certC11_r10 (certTblC11.drop 2) certTblC11_r10_0 certTblC11_r10_1 certTblC11_r10_2 certTblC11_r10_3) h9
  exact checkCertC_cons 1 4 6 10 certC11_r11 (certTblC11.drop 1) (checkCertCRow_of_4 1 4 6 11 48 (by omega) certC11_r11 (certTblC11.drop 1) certTblC11_r11_0 certTblC11_r11_1 certTblC11_r11_2 certTblC11_r11_3) h10

lemma H2_of_certC11 {n m cmax r : ℕ} (hn3 : 3 ≤ n) (hn10 : n ≤ 10) (h1 : 1 ≤ m) (h2 : m ≤ n)
    (hm2 : m ≤ 2) (hcmax : cmax < 6)
    (hgap : 3 < n + 2 - cmax) (hrpos : 0 < r)
    (hr : 2 * (2 * n + 3 + m) - 3 * (n + 3) < (r + 1) * (n + 2 - cmax - 3))
    (hineq : 2 * r * (n + 2) * ballotFast (n - m) (m - 1) ≤
      (∑ c ∈ Finset.range (cmax + 1), polyGetSumC certTblC11 11 4 6 (n + 1) false false m c) +
      2 * (∑ c ∈ Finset.range cmax, polyGetC certTblC11 11 4 6 (n + 1) true false true (m + 1) c)) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  refine hasGraphInjection_of_indepDrop_card (cmax := cmax) (r := r) hn3 h1 h2 hgap hrpos hr ?_
  rw [ballotFast_eq] at hineq
  have hcert := polyCertC_le_indepPolySet 1 4 6 (by omega) (by omega) 11 certTblC11 certTblC11_valid
  have hbr := indepPoly_drop0L_le_indepDrop (k := n + 2) (m := m) (cmax := cmax) (by omega) h1
  rw [show n + 2 - 1 = n + 1 by omega] at hbr
  refine le_trans hineq (le_trans ?_ hbr)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 ?_)
  · refine Finset.sum_le_sum fun c hc => ?_
    have hc' : c < 6 := by have := Finset.mem_range.mp hc; omega
    rw [polyGetSumC, indepPolySum_card]
    have h0 := hcert (n + 1) (by omega) false false false m (by omega) c hc'
    have h1' := hcert (n + 1) (by omega) false false true m (by omega) c hc'
    have hz : (m : ℤ) - ((1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hz] at h0 h1'; exact Nat.add_le_add h0 h1'
  · refine Finset.sum_le_sum fun c hc => ?_
    have hc' : c < 6 := by have := Finset.mem_range.mp hc; omega
    have h0 := hcert (n + 1) (by omega) true false true (m + 1) (by omega) c hc'
    have hz : ((m + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (m : ℤ) := by omega
    rwa [hz] at h0

lemma H2_6_2 : HasGraphInjection {p : DyckWord // p.semilength = 6 ∧ returnCount p = 2} 9 (fun e => e = 17) :=
  H2_of_certC11 (n := 6) (m := 2) (cmax := 2) (r := 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)

lemma H2_8_1 : HasGraphInjection {p : DyckWord // p.semilength = 8 ∧ returnCount p = 1} 11 (fun e => e = 20) :=
  H2_of_certC11 (n := 8) (m := 1) (cmax := 4) (r := 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)

lemma H2_10_1 : HasGraphInjection {p : DyckWord // p.semilength = 10 ∧ returnCount p = 1} 13 (fun e => e = 24) :=
  H2_of_certC11 (n := 10) (m := 1) (cmax := 5) (r := 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)

/-! ### Part 4F: Small Cases (`n = 1..5`, `(6, 1)`, `(7, 1)`) and Final Assembly -/

lemma apexGraph_threeConnected_of_empty_drop {k : ℕ} (hk : 3 ≤ k)
    (D : Finset (Fin k × Fin k)) (hD : IsDissection k D) :
    ThreeConnected (apexGraph k hk D hD.1 Finset.univ) := by
  set G := apexGraph k hk D hD.1 Finset.univ
  refine ⟨by omega, fun S hS => ?_⟩
  have hne : Nonempty ↥((S : Set (Fin (k + 1)))ᶜ) := by
    have hlt : S.card < Fintype.card (Fin (k + 1)) := by simp; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨x, hx.2⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, hne⟩
  by_cases hapex : apexV k ∈ S
  · let S0 : Finset (Fin k) := Finset.univ.filter fun u => (⟨u.val, by omega⟩ : Fin (k + 1)) ∈ S
    have hS0_card : S0.card ≤ 1 := by
      have hmap : S0.map Fin.castSuccEmb ⊆ S.erase (apexV k) := by
        intro x hx
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, S0, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx
        rcases hx with ⟨u, hu, rfl⟩
        rw [Finset.mem_erase]
        exact ⟨fun heq => by have := congrArg Fin.val heq; simp [apexV] at this; omega, hu⟩
      have hc1 : S0.card ≤ (S.erase (apexV k)).card := by
        simpa [Finset.card_map] using Finset.card_le_card hmap
      have hc2 : (S.erase (apexV k)).card = S.card - 1 := Finset.card_erase_of_mem hapex
      omega
    have hconn0 := outer_connected_minus_le_one hk D hD.1 S0 hS0_card
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have hu_lt : u.val < k := by
      by_contra hge
      have : u = apexV k := Fin.ext (by have := u.isLt; simp [apexV]; omega)
      exact hu (this ▸ hapex)
    have hv_lt : v.val < k := by
      by_contra hge
      have : v = apexV k := Fin.ext (by have := v.isLt; simp [apexV]; omega)
      exact hv (this ▸ hapex)
    have hu0 : (⟨u.val, hu_lt⟩ : Fin k) ∉ S0 := by simp [S0]; exact hu
    have hv0 : (⟨v.val, hv_lt⟩ : Fin k) ∉ S0 := by simp [S0]; exact hv
    obtain ⟨w⟩ := hconn0 ⟨⟨u.val, hu_lt⟩, hu0⟩ ⟨⟨v.val, hv_lt⟩, hv0⟩
    let f : (outerGraph k hk D hD.1).induce (S0 : Set (Fin k))ᶜ →g
        G.induce (S : Set (Fin (k + 1)))ᶜ :=
      { toFun := fun x => ⟨x.1.castSucc, fun hx => x.2 (Finset.mem_coe.mpr (by simp [S0]; exact hx))⟩
        map_rel' := fun {x y} hxy => by
          show G.Adj x.1.castSucc y.1.castSucc
          simp [G, apexGraph, x.1.isLt, y.1.isLt]; exact hxy }
    exact ⟨w.map f⟩
  · have ha_mem : apexV k ∈ (S : Set (Fin (k + 1)))ᶜ := hapex
    have hreach_apex : ∀ x : ↥((S : Set (Fin (k + 1)))ᶜ),
        (G.induce (S : Set (Fin (k + 1)))ᶜ).Reachable x ⟨apexV k, ha_mem⟩ := by
      intro ⟨u, hu⟩
      by_cases hu_lt : u.val < k
      · refine SimpleGraph.Adj.reachable ?_
        show G.Adj u (apexV k)
        simp [G, apexGraph, apexV, hu_lt]
      · have : u = apexV k := Fin.ext (by have := u.isLt; simp [apexV]; omega)
        subst this; exact SimpleGraph.Reachable.refl _
    intro x y
    exact (hreach_apex x).trans (hreach_apex y).symm

lemma H2_of_single_empty_drop {n m : ℕ} (hn1 : 1 ≤ n) (h1 : 1 ≤ m) (h2 : m ≤ n)
    (hbal : ballotFast (n - m) (m - 1) ≤ 1)
    (D : Finset (Fin (n + 2) × Fin (n + 2))) (hD : IsDissection (n + 2) D)
    (hcard : D.card = m - 1) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  set G := apexGraph (n + 2) (by omega) D hD.1 Finset.univ
  rw [ballotFast_eq] at hbal
  have hle1 : Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m} ≤ 1 :=
    le_trans (card_dyck_returnCount_le_ballotC m n h1 h2) hbal
  refine ⟨fun _ => G, fun _ =>
    ⟨apexGraph_threeConnected_of_empty_drop (by omega) D hD,
     apexGraph_hasPlaneDrawing (n + 2) (by omega) D hD Finset.univ,
     by rw [apexGraph_edgeSet_ncard (by omega) D hD.1 Finset.univ, Finset.card_univ, Fintype.card_fin]; omega⟩,
    fun x y _ => ?_⟩
  by_contra hne
  have h2card : 2 ≤ Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m} := by
    have hsub : ({x, y} : Finset _).card ≤ Fintype.card _ := Finset.card_le_univ _
    rw [Finset.card_pair hne] at hsub; exact hsub
  omega

lemma H2_1_1 : HasGraphInjection {p : DyckWord // p.semilength = 1 ∧ returnCount p = 1} 4 (fun e => e = 6) :=
  H2_of_single_empty_drop (by omega) (by omega) (by omega) (by decide) ∅ (by decide) (by decide)

lemma H2_2_1 : HasGraphInjection {p : DyckWord // p.semilength = 2 ∧ returnCount p = 1} 5 (fun e => e = 8) :=
  H2_of_single_empty_drop (by omega) (by omega) (by omega) (by decide) ∅ (by decide) (by decide)

lemma H2_2_2 : HasGraphInjection {p : DyckWord // p.semilength = 2 ∧ returnCount p = 2} 5 (fun e => e = 9) :=
  H2_of_single_empty_drop (by omega) (by omega) (by omega) (by decide) {(0, 2)} (by decide) (by decide)

-- Isomorphism-invariant 1-step degree profile hash for small cases (n = 3..5, (6,1), (7,1))
instance (k : ℕ) (D : Finset (Fin k × Fin k)) (dr : Finset (Fin k)) : Decidable (IsIndepDrop k D dr) := by
  unfold IsIndepDrop; infer_instance

instance (m : ℕ) (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) : DecidableRel (outerGraph m hm D hD).Adj := by
  intro i j; unfold outerGraph; dsimp; infer_instance

instance (m : ℕ) (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) (A : Finset (Fin m)) : DecidableRel (apexGraph m hm D hD A).Adj := by
  intro u v; unfold apexGraph; dsimp; infer_instance

def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

lemma insertNat_perm (x : ℕ) : ∀ l, (insertNat x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp only [insertNat]
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertNat_perm x ys).cons y).trans (List.Perm.swap x y ys)

lemma sortNat_perm : ∀ l, (sortNat l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertNat_perm x (sortNat xs)).trans ((sortNat_perm xs).cons x)

lemma insertNat_sorted (x : ℕ) : ∀ {l}, l.Pairwise (· ≤ ·) → (insertNat x l).Pairwise (· ≤ ·)
  | [], _ => by simp [insertNat]
  | y :: ys, h => by
    dsimp only [insertNat]
    split_ifs with hxy
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy (h.1 z hz')
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, insertNat_sorted x h.2⟩
      have hmem := (insertNat_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hz'
      · omega
      · exact h.1 z hz'

lemma sortNat_sorted : ∀ l, (sortNat l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => insertNat_sorted x (sortNat_sorted xs)

lemma sortNat_eq_of_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : sortNat l₁ = sortNat l₂ :=
  ((sortNat_perm l₁).trans (h.trans (sortNat_perm l₂).symm)).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (sortNat_sorted l₁) (sortNat_sorted l₂)

def adjDeg {v : ℕ} (adj : Fin v → Fin v → Bool) (u : Fin v) : ℕ :=
  ((List.finRange v).filter (adj u)).length

def adjRowHash {v : ℕ} (adj : Fin v → Fin v → Bool) (u : Fin v) : ℕ :=
  let d := adjDeg adj u
  let ns := sortNat (((List.finRange v).filter (adj u)).map (adjDeg adj))
  (d + 1) + 16 * ns.foldr (fun x acc => x + 1 + 16 * acc) 0

def adjHash {v : ℕ} (adj : Fin v → Fin v → Bool) : List ℕ :=
  sortNat ((List.finRange v).map (adjRowHash adj))

lemma adjHash_iso {v : ℕ} {G₁ G₂ : SimpleGraph (Fin v)} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    adjHash (fun u w => decide (G₁.Adj u w)) = adjHash (fun u w => decide (G₂.Adj u w)) := by
  have hperm_fin : ((List.finRange v).map e).Perm (List.finRange v) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange v).map e.injective) (List.nodup_finRange v)]
    intro x
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨e.symm x, by simp⟩
  have hfilter_perm : ∀ u, (((List.finRange v).filter (fun w => decide (G₁.Adj u w))).map e).Perm
      ((List.finRange v).filter (fun w => decide (G₂.Adj (e u) w))) := by
    intro u
    rw [List.perm_ext_iff_of_nodup
      (((List.nodup_finRange v).filter _).map e.injective)
      ((List.nodup_finRange v).filter _)]
    intro y
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact e.map_rel_iff.mpr hw
    · intro hy; exact ⟨e.symm y, (e.map_rel_iff (a := u) (b := e.symm y)).mp (by simpa using hy), by simp⟩
  have hdeg : ∀ u, adjDeg (fun a b => decide (G₂.Adj a b)) (e u) =
      adjDeg (fun a b => decide (G₁.Adj a b)) u := by
    intro u
    dsimp only [adjDeg]
    rw [← (hfilter_perm u).length_eq, List.length_map]
  have hrow : ∀ u, adjRowHash (fun a b => decide (G₂.Adj a b)) (e u) =
      adjRowHash (fun a b => decide (G₁.Adj a b)) u := by
    intro u
    dsimp only [adjRowHash]
    rw [hdeg u]
    have hns : sortNat (((List.finRange v).filter (fun w => decide (G₂.Adj (e u) w))).map
        (adjDeg (fun a b => decide (G₂.Adj a b)))) =
        sortNat (((List.finRange v).filter (fun w => decide (G₁.Adj u w))).map
        (adjDeg (fun a b => decide (G₁.Adj a b)))) := by
      refine sortNat_eq_of_perm ?_
      have h1 := (hfilter_perm u).symm.map (adjDeg (fun a b => decide (G₂.Adj a b)))
      rw [List.map_map] at h1
      have h2 : (adjDeg (fun a b => decide (G₂.Adj a b)) ∘ ⇑e) =
          adjDeg (fun a b => decide (G₁.Adj a b)) := funext hdeg
      rwa [h2] at h1
    rw [hns]
  dsimp only [adjHash]
  refine sortNat_eq_of_perm ?_
  have h1 := hperm_fin.symm.map (adjRowHash (fun a b => decide (G₂.Adj a b)))
  rw [List.map_map] at h1
  have h2 : (adjRowHash (fun a b => decide (G₂.Adj a b)) ∘ ⇑e) =
      adjRowHash (fun a b => decide (G₁.Adj a b)) := funext hrow
  rw [h2] at h1
  exact h1.symm

def apexAdjBool (k : ℕ) (D : List (Fin k × Fin k)) (dr : List (Fin k))
    (u v : Fin (k + 1)) : Bool :=
  if hu : u.val < k then
    if hv : v.val < k then
      let i : Fin k := ⟨u.val, hu⟩
      let j : Fin k := ⟨v.val, hv⟩
      decide ((i.val + 1) % k = j.val) || decide ((j.val + 1) % k = i.val) ||
        D.contains (i, j) || D.contains (j, i)
    else
      !(dr.contains ⟨u.val, hu⟩)
  else
    if hv : v.val < k then
      !(dr.contains ⟨v.val, hv⟩)
    else
      false

lemma apexAdjBool_eq_decide {k : ℕ} (hk : 3 ≤ k)
    (D : List (Fin k × Fin k)) (hD : ∀ e ∈ D.toFinset, isChord k e.1 e.2)
    (dr : List (Fin k)) :
    apexAdjBool k D dr = fun u v =>
      decide ((apexGraph k hk D.toFinset hD (Finset.univ \ dr.toFinset)).Adj u v) := by
  funext u v
  dsimp only [apexAdjBool, apexGraph, outerGraph, cycleAdj]
  by_cases hu : u.val < k <;> by_cases hv : v.val < k <;>
    simp only [hu, hv, dite_true, dite_false, Finset.mem_sdiff, Finset.mem_univ, true_and,
      List.mem_toFinset, List.contains_eq_mem]
  · simp [Bool.or_assoc]
  · simp
  · simp
  · rfl

def ltNatList : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then ltNatList as bs else false

lemma ltNatList_irrefl : ∀ l, ltNatList l l = false
  | [] => rfl
  | a :: as => by simp [ltNatList, ltNatList_irrefl as]

lemma ltNatList_trans : ∀ l₁ l₂ l₃, ltNatList l₁ l₂ = true → ltNatList l₂ l₃ = true → ltNatList l₁ l₃ = true
  | [], [], _ => by simp [ltNatList]
  | [], _ :: _, [] => by simp [ltNatList]
  | [], _ :: _, _ :: _ => by simp [ltNatList]
  | _ :: _, [], _ => by simp [ltNatList]
  | _ :: _, _ :: _, [] => by simp [ltNatList]
  | a :: as, b :: bs, c :: cs => by
    intro h12 h23
    simp only [ltNatList] at h12 h23 ⊢
    split_ifs at h12 h23 ⊢
    all_goals try simp_all
    all_goals try omega
    exact ltNatList_trans as bs cs h12 h23

def chainLt : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => ltNatList a b && chainLt (b :: rest)

lemma chainLt_getElem_lt : ∀ (ls : List (List ℕ)), chainLt ls = true →
    ∀ i j (hi : i < ls.length) (hj : j < ls.length), i < j → ltNatList ls[i] ls[j] = true
  | [], _, _, _, hi, _, _ => by simp at hi
  | [_], _, i, j, hi, hj, hij => by simp at hi hj; omega
  | a :: b :: rest, hc, i, j, hi, hj, hij => by
    simp only [chainLt, Bool.and_eq_true] at hc
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => exact hc.1
        | succ j'' =>
          have hj' : j'' + 1 < (b :: rest).length := by simpa using hj
          have hbj := chainLt_getElem_lt (b :: rest) hc.2 0 (j'' + 1) (by simp) hj' (by omega)
          exact ltNatList_trans a b ((b :: rest)[j'' + 1]'hj') hc.1 hbj
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact chainLt_getElem_lt (b :: rest) hc.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)

lemma chainLt_ne {ls : List (List ℕ)} (hc : chainLt ls = true)
    {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length) (hne : i ≠ j) :
    ls[i] ≠ ls[j] := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro heq
    have := chainLt_getElem_lt ls hc i j hi hj hlt
    rw [heq, ltNatList_irrefl] at this; exact Bool.false_ne_true this
  · intro heq
    have := chainLt_getElem_lt ls hc j i hj hi hgt
    rw [heq, ltNatList_irrefl] at this; exact Bool.false_ne_true this

lemma chainLt_append : ∀ (l₁ l₂ : List (List ℕ)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
    chainLt l₁ = true → chainLt l₂ = true →
    ltNatList (l₁.getLast h₁) (l₂.head h₂) = true →
    chainLt (l₁ ++ l₂) = true
  | [], _, h₁, _, _, _, _ => absurd rfl h₁
  | [a], b :: bs, _, _, _, hc2, hbd => by
    simp only [List.getLast_singleton, List.head_cons] at hbd
    simp [chainLt, hbd, hc2]
  | a :: c :: cs, l₂, _, h₂, hc1, hc2, hbd => by
    simp only [chainLt, Bool.and_eq_true] at hc1
    simp only [List.cons_append, chainLt, Bool.and_eq_true]
    exact ⟨hc1.1, chainLt_append (c :: cs) l₂ (by simp) h₂ hc1.2 hc2 hbd⟩

def apexItemValid (n m : ℕ)
    (item : List (Fin (n + 2) × Fin (n + 2)) × List (Fin (n + 2))) : Bool :=
  let k := n + 2
  let D := item.1
  let dr := item.2
  decide D.Nodup && decide dr.Nodup &&
  (D.all fun e => decide (e.1.val + 2 ≤ e.2.val ∧ ¬ (e.1.val = 0 ∧ e.2.val + 1 = k))) &&
  (D.all fun e₁ => D.all fun e₂ =>
    decide (¬ ((e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val) ∨
               (e₂.1.val < e₁.1.val ∧ e₁.1.val < e₂.2.val ∧ e₂.2.val < e₁.2.val)))) &&
  (dr.all fun u => dr.all fun v => decide (¬ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val))) &&
  (dr.all fun v => D.any fun e => decide (e.1 = v ∨ e.2 = v)) &&
  decide (D.length + k = dr.length + (n + 1 + m))

lemma apexItemValid_spec {n m : ℕ}
    {item : List (Fin (n + 2) × Fin (n + 2)) × List (Fin (n + 2))}
    (hv : apexItemValid n m item = true) :
    IsIndepDrop (n + 2) item.1.toFinset item.2.toFinset ∧
    n + 2 + item.1.toFinset.card + (Finset.univ \ item.2.toFinset).card = 2 * n + 3 + m := by
  dsimp only [apexItemValid] at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hDn, hdrn⟩, hch⟩, hcr⟩, hind⟩, hinc⟩, hlen⟩
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro e he; exact hch e (List.mem_toFinset.mp he)
  · intro e₁ h₁ e₂ h₂; exact hcr e₁ (List.mem_toFinset.mp h₁) e₂ (List.mem_toFinset.mp h₂)
  · intro u hu v hv'; exact hind u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv')
  · intro v hv'
    obtain ⟨e, he, hve⟩ := hinc v (List.mem_toFinset.mp hv')
    rcases hve with rfl | rfl
    · exact ⟨e.2, Or.inl (List.mem_toFinset.mpr he)⟩
    · exact ⟨e.1, Or.inr (List.mem_toFinset.mpr he)⟩
  · have hDcard : item.1.toFinset.card = item.1.length := List.toFinset_card_of_nodup hDn
    have hdrcard : item.2.toFinset.card = item.2.length := List.toFinset_card_of_nodup hdrn
    have hsdiff : (Finset.univ \ item.2.toFinset).card = n + 2 - item.2.length := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hdrcard]
    have hdr_le : item.2.length ≤ n + 2 := by
      have : item.2.toFinset.card ≤ (Finset.univ : Finset (Fin (n + 2))).card :=
        Finset.card_le_univ _
      rw [hdrcard, Finset.card_univ, Fintype.card_fin] at this; exact this
    omega

def smallListValid (n m : ℕ) (_hn3 : 3 ≤ n)
    (ls : List (List (Fin (n + 2) × Fin (n + 2)) × List (Fin (n + 2)))) : Bool :=
  ls.all (apexItemValid n m)

lemma smallListValid_append (n m : ℕ) (hn3 : 3 ≤ n) (l₁ l₂) :
    smallListValid n m hn3 (l₁ ++ l₂) = (smallListValid n m hn3 l₁ && smallListValid n m hn3 l₂) := by
  simp [smallListValid, List.all_append]

def apexItemHash (n : ℕ) (_hn3 : 3 ≤ n)
    (item : List (Fin (n + 2) × Fin (n + 2)) × List (Fin (n + 2))) : List ℕ :=
  adjHash (apexAdjBool (n + 2) item.1 item.2)

def smallListSorted (n : ℕ) (hn3 : 3 ≤ n)
    (ls : List (List (Fin (n + 2) × Fin (n + 2)) × List (Fin (n + 2)))) : Bool :=
  chainLt (ls.map (apexItemHash n hn3))

lemma smallListSorted_append (n : ℕ) (hn3 : 3 ≤ n) (l₁ l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hs1 : smallListSorted n hn3 l₁ = true)
    (hs2 : smallListSorted n hn3 l₂ = true)
    (hbd : ltNatList (apexItemHash n hn3 (l₁.getLast h₁)) (apexItemHash n hn3 (l₂.head h₂)) = true) :
    smallListSorted n hn3 (l₁ ++ l₂) = true := by
  dsimp only [smallListSorted] at hs1 hs2 ⊢
  rw [List.map_append]
  refine chainLt_append _ _ (by simp [h₁]) (by simp [h₂]) hs1 hs2 ?_
  simpa [List.getLast_map, List.head_map] using hbd

lemma smallListSorted_append_cons (n : ℕ) (hn3 : 3 ≤ n) (l₁ l₂ l₃)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hs1 : smallListSorted n hn3 l₁ = true)
    (hs23 : smallListSorted n hn3 (l₂ ++ l₃) = true)
    (hbd : ltNatList (apexItemHash n hn3 (l₁.getLast h₁)) (apexItemHash n hn3 (l₂.head h₂)) = true) :
    smallListSorted n hn3 (l₁ ++ (l₂ ++ l₃)) = true := by
  cases l₂ with
  | nil => exact absurd rfl h₂
  | cons x xs =>
    exact smallListSorted_append n hn3 l₁ (x :: (xs ++ l₃)) h₁ (List.cons_ne_nil _ _) hs1 hs23 hbd

lemma H2_of_smallList {n m : ℕ} (hn3 : 3 ≤ n) (h1 : 1 ≤ m) (h2 : m ≤ n)
    (ls : List (List (Fin (n + 2) × Fin (n + 2)) × List (Fin (n + 2))))
    (hcard : ballotFast (n - m) (m - 1) ≤ ls.length)
    (hvalid : smallListValid n m hn3 ls = true)
    (hsorted : smallListSorted n hn3 ls = true) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  rw [ballotFast_eq] at hcard
  have hle : Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m} ≤ ls.length :=
    le_trans (card_dyck_returnCount_le_ballotC m n h1 h2) hcard
  let eFin := Fintype.equivFin {p : DyckWord // p.semilength = n ∧ returnCount p = m}
  have hget_valid : ∀ i (hi : i < ls.length),
      IsIndepDrop (n + 2) ls[i].1.toFinset ls[i].2.toFinset ∧
      n + 2 + ls[i].1.toFinset.card + (Finset.univ \ ls[i].2.toFinset).card = 2 * n + 3 + m := by
    intro i hi
    have hmem : ls[i] ∈ ls := List.getElem_mem hi
    exact apexItemValid_spec (List.all_eq_true.mp hvalid ls[i] hmem)
  let mkG : Fin ls.length → SimpleGraph (Fin (n + 3)) := fun i =>
    apexGraph (n + 2) (by omega) ls[i.val].1.toFinset (hget_valid i.val i.isLt).1.1.1
      (Finset.univ \ ls[i.val].2.toFinset)
  let emb : {p : DyckWord // p.semilength = n ∧ returnCount p = m} → Fin ls.length :=
    fun x => ⟨(eFin x).val, lt_of_lt_of_le (eFin x).isLt hle⟩
  refine ⟨fun x => mkG (emb x), fun x =>
    ⟨apexGraph_threeConnected_of_indep (by omega) _ _ (hget_valid _ _).1,
     apexGraph_hasPlaneDrawing (n + 2) (by omega) _ (hget_valid _ _).1.1 _,
     by rw [apexGraph_edgeSet_ncard (by omega)]; exact (hget_valid _ _).2⟩,
    fun x y ⟨iso⟩ => ?_⟩
  by_contra hne
  have hne_i : (emb x).val ≠ (emb y).val := by
    intro h; exact hne (eFin.injective (Fin.ext h))
  have hhash_eq : adjHash (fun u v => decide ((mkG (emb x)).Adj u v)) =
      adjHash (fun u v => decide ((mkG (emb y)).Adj u v)) := adjHash_iso iso
  have hhash_x : (ls.map (apexItemHash n hn3))[(emb x).val]'(by simp) =
      adjHash (fun u v => decide ((mkG (emb x)).Adj u v)) := by
    simp only [List.getElem_map, apexItemHash, mkG]
    rw [apexAdjBool_eq_decide]
  have hhash_y : (ls.map (apexItemHash n hn3))[(emb y).val]'(by simp) =
      adjHash (fun u v => decide ((mkG (emb y)).Adj u v)) := by
    simp only [List.getElem_map, apexItemHash, mkG]
    rw [apexAdjBool_eq_decide]
  have hhash_ne := chainLt_ne hsorted (i := (emb x).val) (j := (emb y).val) (by simp) (by simp) hne_i
  rw [hhash_x, hhash_y] at hhash_ne
  exact hhash_ne hhash_eq

def smallList_3_1 : List (List (Fin 5 × Fin 5) × List (Fin 5)) := [
  ([(0, 2)], [2]), ([], [])
]

def smallList_3_2 : List (List (Fin 5 × Fin 5) × List (Fin 5)) := [
  ([(0, 2), (0, 3)], [0]), ([(0, 2)], [])
]

def smallList_3_3 : List (List (Fin 5 × Fin 5) × List (Fin 5)) := [
  ([(0, 2), (0, 3)], [])
]

def smallList_4_1 : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
  ([(0, 2), (0, 4), (2, 4)], [0, 2, 4]), ([(0, 2), (3, 5)], [3, 5]), ([(0, 2), (0, 3)], [0, 3]), ([(0, 2)], [2]),
  ([(0, 2), (0, 3)], [0, 2])
]

def smallList_4_2 : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
  ([(0, 2), (0, 3), (3, 5)], [3, 5]), ([(0, 2), (0, 3), (3, 5)], [0, 3]), ([(0, 2), (0, 4), (2, 4)], [2, 4]), ([(0, 2), (0, 3)], [3]),
  ([(0, 2), (0, 3)], [0])
]

def smallList_4_3 : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
  ([(0, 2), (0, 3), (3, 5)], [3]), ([(0, 2), (0, 3), (3, 5)], [5]), ([(0, 2), (0, 4), (2, 4)], [4])
]

def smallList_4_4 : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
  ([(0, 2), (0, 3), (3, 5)], [])
]

def smallList_5_1 : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
  ([(0, 2), (3, 5)], [3, 5]), ([(0, 2), (3, 6)], [3, 6]), ([(0, 2), (0, 3), (4, 6)], [2, 4, 6]), ([(0, 2), (0, 3), (3, 5)], [0, 3, 5]),
  ([(0, 2), (3, 5)], [2, 5]), ([(0, 2), (0, 3), (0, 5)], [0, 3, 5]), ([(0, 2), (0, 3), (0, 4)], [0, 2, 4]), ([(0, 2)], [2]),
  ([(0, 2), (0, 3), (4, 6)], [0, 2, 4]), ([(0, 2), (0, 4), (2, 4)], [0, 2, 4]), ([(0, 2), (0, 5), (2, 4)], [0, 2, 5]), ([(0, 2), (0, 3), (3, 5)], [0, 2, 5]),
  ([(0, 2), (0, 3)], [0, 3]), ([(0, 2), (0, 3)], [0, 2])
]

def smallList_5_2 : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
  ([(0, 2), (0, 3), (4, 6)], [4, 6]), ([(0, 2), (0, 3), (3, 5)], [3, 5]), ([(0, 2), (3, 5)], [5]), ([(0, 2), (0, 3), (3, 6), (4, 6)], [2, 4, 6]),
  ([(0, 2), (0, 3), (4, 6)], [0, 2]), ([(0, 2), (0, 3), (4, 6)], [0, 4]), ([(0, 2), (0, 5), (2, 4)], [2, 4]), ([(0, 2), (3, 6)], [6]),
  ([(0, 2), (0, 3), (0, 4), (4, 6)], [2, 4, 6]), ([(0, 2), (3, 5)], [3]), ([(0, 2), (0, 3), (0, 4), (4, 6)], [0, 2, 4]), ([(0, 2), (0, 3), (0, 5), (3, 5)], [0, 3, 5]),
  ([(0, 2), (0, 3), (4, 6)], [0, 3]), ([(0, 2), (0, 3), (3, 6)], [3, 6])
]

def smallList_5_3 : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
  ([(0, 2), (0, 3), (4, 6)], [4]), ([(0, 2), (0, 3), (3, 5)], [5]), ([(0, 2), (0, 3), (3, 6), (4, 6)], [4, 6]), ([(0, 2), (0, 3), (0, 4), (4, 6)], [0, 2]),
  ([(0, 2), (0, 3), (0, 4), (4, 6)], [4, 6]), ([(0, 2), (0, 3), (4, 6)], [2]), ([(0, 2), (0, 5), (2, 4)], [5]), ([(0, 2), (0, 3), (3, 6), (4, 6)], [2, 6]),
  ([(0, 2), (0, 3), (3, 6), (4, 6)], [3, 6])
]

def smallList_5_4 : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
  ([(0, 2), (0, 3), (3, 6), (4, 6)], [4]), ([(0, 2), (0, 3), (0, 4), (4, 6)], [2]), ([(0, 2), (0, 3), (3, 6), (4, 6)], [6]), ([(0, 2), (0, 3), (0, 4), (4, 6)], [4])
]

def smallList_5_5 : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
  ([(0, 2), (0, 3), (3, 6), (4, 6)], [])
]

def smallList_6_1_c0 : List (List (Fin 8 × Fin 8) × List (Fin 8)) := [
  ([(1, 7), (3, 5)], [3, 5]), ([(1, 7), (3, 5), (3, 6)], [1, 3, 7]), ([(1, 7), (3, 5), (3, 6)], [1, 5, 7]), ([(0, 6), (1, 4)], [1, 4]),
  ([(0, 6), (1, 4)], [0, 6]), ([(0, 5), (0, 6), (1, 3)], [1, 3, 5]), ([(0, 5), (0, 6), (1, 3)], [1, 3, 6]), ([(1, 7), (2, 6), (3, 5)], [3, 5, 7]),
  ([(0, 6), (1, 3), (3, 5)], [0, 3, 6]), ([(0, 2), (3, 7)], [3, 7]), ([(0, 2), (3, 7)], [0, 2]), ([(1, 7), (3, 5)], [5, 7]),
  ([(1, 7), (3, 5)], [3, 7]), ([(0, 4), (1, 3), (4, 6)], [0, 4, 6])
]

def smallList_6_1_c1 : List (List (Fin 8 × Fin 8) × List (Fin 8)) := [
  ([(0, 5), (0, 6), (1, 3)], [0, 3, 5]), ([(0, 6), (1, 6), (2, 4), (2, 6)], [0, 2, 4, 6]), ([(0, 4), (1, 3), (4, 6)], [1, 4, 6]), ([(0, 6), (1, 4)], [1, 6]),
  ([(1, 7), (3, 5), (3, 6)], [1, 3, 6]), ([(0, 4), (1, 3), (4, 6)], [1, 3, 6]), ([(1, 3), (1, 7), (5, 7)], [3, 5, 7]), ([(0, 2), (0, 3), (3, 6)], [0, 3, 6]),
  ([(1, 3), (3, 7), (5, 7)], [1, 5, 7]), ([(0, 3), (0, 4), (4, 6)], [0, 4, 6]), ([(1, 3), (1, 7), (5, 7)], [1, 5, 7]), ([(1, 3), (3, 6)], [3, 6]),
  ([(1, 3), (3, 6)], [1, 3]), ([(2, 4)], [4])
]

def smallList_6_1_c2 : List (List (Fin 8 × Fin 8) × List (Fin 8)) := [
  ([(0, 2), (0, 3), (4, 6), (4, 7)], [0, 2, 4, 6]), ([(1, 3), (1, 4), (4, 7), (5, 7)], [1, 3, 5, 7]), ([(0, 5), (1, 5), (2, 4)], [0, 2, 5]), ([(0, 6), (1, 3), (3, 5)], [1, 3, 5]),
  ([(1, 7), (3, 5), (3, 6)], [3, 5, 7]), ([(0, 2), (3, 7)], [2, 7]), ([(0, 2), (0, 4), (0, 6), (2, 4)], [0, 2, 4, 6]), ([(0, 2), (0, 6), (2, 5)], [0, 2, 5]),
  ([(0, 2), (2, 5), (5, 7)], [2, 5, 7]), ([(3, 6), (4, 6)], [3, 6]), ([(3, 6), (4, 6)], [4, 6]), ([(0, 2), (0, 6), (2, 4), (4, 6)], [0, 2, 4, 6]),
  ([(0, 3), (3, 5), (3, 6)], [0, 3, 6]), ([(0, 2), (0, 3), (3, 6)], [0, 2, 6])
]

def smallList_6_1 : List (List (Fin 8 × Fin 8) × List (Fin 8)) := smallList_6_1_c0 ++ smallList_6_1_c1 ++ smallList_6_1_c2

def smallList_7_1_c0 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(1, 7), (1, 8), (3, 5)], [3, 5, 7]), ([(1, 7), (1, 8), (3, 5)], [3, 5, 8]), ([(1, 7), (1, 8), (3, 5)], [1, 3, 5]), ([(1, 3), (5, 8)], [5, 8]),
  ([(1, 3), (5, 8)], [1, 3]), ([(0, 7), (1, 6), (3, 5)], [1, 3, 5]), ([(0, 7), (1, 6), (3, 5)], [3, 5, 7]), ([(0, 6), (0, 7), (1, 6), (2, 4)], [0, 2, 4, 7]),
  ([(0, 6), (0, 7), (1, 6), (2, 4)], [0, 2, 4, 6]), ([(0, 4), (1, 4), (2, 4), (6, 8)], [2, 4, 6, 8]), ([(0, 4), (1, 4), (2, 4), (6, 8)], [1, 4, 6, 8]), ([(1, 8), (3, 5), (6, 8)], [1, 3, 5]),
  ([(1, 8), (2, 6), (4, 6)], [1, 4, 8]), ([(0, 7), (1, 7), (2, 4)], [0, 2, 4])
]

def smallList_7_1_c1 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(0, 7), (1, 7), (2, 4)], [2, 4, 7]), ([(0, 5), (1, 3), (5, 8)], [1, 3, 5]), ([(1, 8), (3, 5), (6, 8)], [3, 5, 8]), ([(0, 2), (3, 7)], [3, 7]),
  ([(0, 2), (3, 7)], [0, 2]), ([(0, 5), (2, 4), (5, 8), (6, 8)], [0, 2, 4, 6]), ([(0, 5), (2, 4), (5, 8), (6, 8)], [2, 4, 6, 8]), ([(1, 6), (1, 8), (2, 4), (6, 8)], [2, 4, 6, 8]),
  ([(0, 2), (3, 5), (3, 7)], [0, 2, 7]), ([(0, 2), (3, 5), (3, 7)], [0, 2, 5]), ([(1, 7), (2, 4), (2, 5)], [1, 5, 7]), ([(1, 7), (2, 4), (2, 5)], [1, 4, 7]),
  ([(0, 7), (1, 6), (3, 5)], [0, 3, 7]), ([(0, 6), (0, 7), (1, 5), (2, 4)], [0, 2, 4, 7])
]

def smallList_7_1_c2 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(1, 8), (2, 7), (3, 6)], [3, 6, 8]), ([(0, 7), (1, 6), (3, 5)], [1, 3, 6]), ([(0, 6), (0, 7), (1, 5), (2, 4)], [0, 2, 4, 6]), ([(0, 7), (1, 5), (1, 6), (2, 4)], [0, 2, 4, 7]),
  ([(1, 3), (3, 8), (4, 8), (5, 7)], [1, 3, 5, 7]), ([(0, 2), (2, 4), (2, 5), (6, 8)], [2, 4, 6, 8]), ([(0, 2), (2, 4), (5, 8)], [2, 5, 8]), ([(0, 2), (3, 5), (3, 7)], [3, 5, 7]),
  ([(0, 7), (1, 4), (4, 6)], [0, 4, 7]), ([(1, 8), (2, 6), (4, 6)], [4, 6, 8]), ([(0, 2), (3, 5), (3, 7)], [0, 3, 5]), ([(0, 5), (6, 8)], [0, 5]),
  ([(0, 2), (3, 7)], [0, 7]), ([(1, 3), (5, 8)], [3, 5])
]

def smallList_7_1_c3 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(1, 3), (5, 8)], [3, 8]), ([(0, 7), (1, 6), (3, 5)], [1, 3, 7]), ([(0, 7), (1, 6), (3, 5)], [0, 3, 6]), ([(0, 5), (1, 3), (3, 5), (6, 8)], [1, 3, 6, 8]),
  ([(0, 2), (0, 3), (4, 8), (6, 8)], [2, 4, 6, 8]), ([(1, 6), (1, 8), (2, 5), (3, 5)], [1, 3, 5, 8]), ([(1, 3), (3, 8), (4, 8), (5, 7)], [1, 3, 5, 8]), ([(0, 2), (0, 5), (6, 8)], [0, 2, 5]),
  ([(1, 7), (2, 4), (2, 5)], [2, 5, 7]), ([(1, 6), (1, 8), (2, 5)], [1, 6, 8]), ([(1, 6), (1, 8), (2, 5)], [1, 5, 8]), ([(1, 8), (2, 6), (4, 6)], [2, 4, 6]),
  ([(1, 7), (1, 8), (3, 5)], [1, 5, 7]), ([(1, 8), (3, 5), (6, 8)], [1, 6, 8])
]

def smallList_7_1_c4 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(1, 7), (1, 8), (3, 5)], [1, 5, 8]), ([(0, 2), (3, 7)], [2, 7]), ([(0, 7), (1, 7), (2, 4)], [1, 4, 7]), ([(0, 5), (1, 3), (5, 8)], [0, 3, 5]),
  ([(1, 6), (1, 7), (2, 6), (3, 5)], [1, 3, 5, 7]), ([(0, 2), (3, 6), (3, 8), (4, 6)], [0, 2, 4, 6]), ([(0, 7), (2, 4), (4, 7), (5, 7)], [0, 2, 4, 7]), ([(1, 6), (1, 8), (2, 5)], [2, 5, 8]),
  ([(1, 6), (1, 8), (2, 5), (3, 5)], [1, 3, 6, 8]), ([(0, 2), (0, 4), (4, 8), (6, 8)], [2, 4, 6, 8]), ([(1, 6), (1, 7), (1, 8), (2, 4)], [1, 4, 6, 8]), ([(0, 2), (2, 7), (2, 8), (5, 7)], [0, 2, 5, 7]),
  ([(0, 7), (2, 5), (3, 5), (5, 7)], [0, 2, 5, 7]), ([(1, 5), (1, 6), (2, 4)], [2, 4, 6])
]

def smallList_7_1_c5 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(1, 8), (3, 5), (6, 8)], [1, 3, 6]), ([(0, 2), (2, 4), (4, 7)], [0, 4, 7]), ([(2, 4), (4, 8), (6, 8)], [2, 6, 8]), ([(1, 4), (1, 8), (2, 4), (6, 8)], [2, 4, 6, 8]),
  ([(0, 5), (0, 7), (2, 4), (2, 5)], [0, 2, 4, 7]), ([(0, 6), (2, 4), (2, 6), (6, 8)], [0, 2, 4, 6]), ([(1, 4), (1, 8), (2, 4), (6, 8)], [1, 4, 6, 8]), ([(0, 2), (0, 7), (3, 5), (3, 7)], [0, 3, 5, 7]),
  ([(1, 6), (1, 8), (2, 4), (6, 8)], [1, 4, 6, 8]), ([(0, 4), (1, 4), (2, 4), (6, 8)], [0, 2, 4, 6]), ([(2, 4), (2, 5), (5, 7)], [2, 5, 7]), ([(0, 4), (4, 8), (6, 8)], [4, 6, 8]),
  ([(2, 4), (4, 8), (6, 8)], [2, 4, 8]), ([(2, 4), (4, 8), (6, 8)], [4, 6, 8])
]

def smallList_7_1_c6 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(1, 3), (1, 5)], [1, 5]), ([(1, 3), (1, 5)], [1, 3]), ([(4, 7)], [7]), ([(0, 7), (1, 6), (3, 5)], [1, 5, 7]),
  ([(0, 6), (0, 7), (1, 5), (2, 4)], [0, 2, 5, 7]), ([(1, 8), (2, 7), (3, 6)], [2, 6, 8]), ([(0, 3), (0, 4), (5, 7), (5, 8)], [0, 3, 5, 7]), ([(0, 2), (0, 3), (4, 7), (5, 7)], [0, 2, 5, 7]),
  ([(0, 2), (0, 7), (3, 6), (4, 6)], [0, 2, 4, 6]), ([(0, 5), (1, 3), (3, 5), (6, 8)], [1, 3, 5, 8]), ([(1, 5), (1, 6), (2, 4)], [1, 4, 6]), ([(0, 7), (1, 4), (4, 6)], [1, 4, 6]),
  ([(0, 7), (1, 4), (4, 6)], [1, 4, 7]), ([(0, 2), (2, 4), (5, 8)], [0, 2, 4])
]

def smallList_7_1_c7 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(0, 7), (1, 4), (4, 6)], [0, 4, 6]), ([(0, 5), (6, 8)], [5, 8]), ([(0, 2), (0, 3), (4, 7), (5, 7)], [0, 3, 5, 7]), ([(0, 2), (0, 3), (4, 8), (6, 8)], [0, 2, 4, 6]),
  ([(1, 8), (2, 4), (2, 6), (2, 7)], [2, 4, 6, 8]), ([(0, 2), (2, 6), (4, 6), (6, 8)], [0, 2, 4, 6]), ([(0, 2), (0, 7), (3, 6), (4, 6)], [0, 2, 4, 7]), ([(0, 2), (0, 3), (0, 6), (4, 6)], [0, 2, 4, 6]),
  ([(0, 2), (0, 7), (3, 5), (5, 7)], [0, 3, 5, 7]), ([(1, 6), (2, 4), (4, 6)], [1, 4, 6]), ([(1, 6), (2, 4), (4, 6)], [2, 4, 6]), ([(0, 2), (2, 5), (5, 8)], [0, 2, 5]),
  ([(5, 7), (5, 8)], [5, 8]), ([(5, 7), (5, 8)], [5, 7])
]

def smallList_7_1_c8 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(0, 5), (2, 4), (2, 5), (5, 7)], [0, 2, 5, 7]), ([(0, 2), (0, 4), (0, 5), (5, 7)], [0, 2, 4, 7]), ([(0, 2), (0, 4), (0, 7), (2, 4)], [0, 2, 4, 7]), ([(0, 2), (0, 7), (2, 4), (2, 6)], [0, 2, 4, 6]),
  ([(0, 2), (3, 5), (3, 7)], [2, 5, 7]), ([(1, 3), (1, 5), (1, 8)], [1, 5, 8]), ([(1, 3), (1, 5), (1, 8)], [1, 3, 8]), ([(1, 3), (1, 5)], [3, 5]),
  ([(0, 3), (3, 8), (5, 7), (5, 8)], [0, 3, 5, 7]), ([(0, 2), (0, 7), (3, 5), (3, 7)], [0, 2, 5, 7]), ([(1, 4), (1, 8), (4, 8), (6, 8)], [1, 4, 6, 8]), ([(1, 4), (1, 6), (1, 8), (4, 6)], [1, 4, 6, 8]),
  ([(0, 2), (2, 6), (4, 6), (6, 8)], [2, 4, 6, 8]), ([(1, 6), (1, 8), (2, 5)], [2, 6, 8])
]

def smallList_7_1_c9 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
  ([(1, 4), (2, 4), (4, 8)], [1, 4, 8]), ([(0, 4), (4, 8), (6, 8)], [0, 4, 6]), ([(0, 5), (2, 5), (5, 8)], [2, 5, 8]), ([(0, 7), (1, 4), (1, 7), (2, 4)], [0, 2, 4, 7]),
  ([(0, 2), (3, 6), (3, 8), (4, 6)], [2, 4, 6, 8]), ([(2, 4), (2, 8), (4, 6), (6, 8)], [2, 4, 6, 8])
]

def smallList_7_1 : List (List (Fin 9 × Fin 9) × List (Fin 9)) := smallList_7_1_c0 ++ smallList_7_1_c1 ++ smallList_7_1_c2 ++ smallList_7_1_c3 ++ smallList_7_1_c4 ++ smallList_7_1_c5 ++ smallList_7_1_c6 ++ smallList_7_1_c7 ++ smallList_7_1_c8 ++ smallList_7_1_c9

lemma H2_small_3_1 : HasGraphInjection {p : DyckWord // p.semilength = 3 ∧ returnCount p = 1} (3 + 3) (fun e => e = 2 * 3 + 3 + 1) :=
  H2_of_smallList (n := 3) (m := 1) (by omega) (by omega) (by omega) smallList_3_1 (by decide) (by decide) (by decide)

lemma H2_small_3_2 : HasGraphInjection {p : DyckWord // p.semilength = 3 ∧ returnCount p = 2} (3 + 3) (fun e => e = 2 * 3 + 3 + 2) :=
  H2_of_smallList (n := 3) (m := 2) (by omega) (by omega) (by omega) smallList_3_2 (by decide) (by decide) (by decide)

lemma H2_small_3_3 : HasGraphInjection {p : DyckWord // p.semilength = 3 ∧ returnCount p = 3} (3 + 3) (fun e => e = 2 * 3 + 3 + 3) :=
  H2_of_smallList (n := 3) (m := 3) (by omega) (by omega) (by omega) smallList_3_3 (by decide) (by decide) (by decide)

lemma H2_small_4_1 : HasGraphInjection {p : DyckWord // p.semilength = 4 ∧ returnCount p = 1} (4 + 3) (fun e => e = 2 * 4 + 3 + 1) :=
  H2_of_smallList (n := 4) (m := 1) (by omega) (by omega) (by omega) smallList_4_1 (by decide) (by decide) (by decide)

lemma H2_small_4_2 : HasGraphInjection {p : DyckWord // p.semilength = 4 ∧ returnCount p = 2} (4 + 3) (fun e => e = 2 * 4 + 3 + 2) :=
  H2_of_smallList (n := 4) (m := 2) (by omega) (by omega) (by omega) smallList_4_2 (by decide) (by decide) (by decide)

lemma H2_small_4_3 : HasGraphInjection {p : DyckWord // p.semilength = 4 ∧ returnCount p = 3} (4 + 3) (fun e => e = 2 * 4 + 3 + 3) :=
  H2_of_smallList (n := 4) (m := 3) (by omega) (by omega) (by omega) smallList_4_3 (by decide) (by decide) (by decide)

lemma H2_small_4_4 : HasGraphInjection {p : DyckWord // p.semilength = 4 ∧ returnCount p = 4} (4 + 3) (fun e => e = 2 * 4 + 3 + 4) :=
  H2_of_smallList (n := 4) (m := 4) (by omega) (by omega) (by omega) smallList_4_4 (by decide) (by decide) (by decide)

lemma H2_small_5_1 : HasGraphInjection {p : DyckWord // p.semilength = 5 ∧ returnCount p = 1} (5 + 3) (fun e => e = 2 * 5 + 3 + 1) :=
  H2_of_smallList (n := 5) (m := 1) (by omega) (by omega) (by omega) smallList_5_1 (by decide) (by decide) (by decide)

lemma H2_small_5_2 : HasGraphInjection {p : DyckWord // p.semilength = 5 ∧ returnCount p = 2} (5 + 3) (fun e => e = 2 * 5 + 3 + 2) :=
  H2_of_smallList (n := 5) (m := 2) (by omega) (by omega) (by omega) smallList_5_2 (by decide) (by decide) (by decide)

lemma H2_small_5_3 : HasGraphInjection {p : DyckWord // p.semilength = 5 ∧ returnCount p = 3} (5 + 3) (fun e => e = 2 * 5 + 3 + 3) :=
  H2_of_smallList (n := 5) (m := 3) (by omega) (by omega) (by omega) smallList_5_3 (by decide) (by decide) (by decide)

lemma H2_small_5_4 : HasGraphInjection {p : DyckWord // p.semilength = 5 ∧ returnCount p = 4} (5 + 3) (fun e => e = 2 * 5 + 3 + 4) :=
  H2_of_smallList (n := 5) (m := 4) (by omega) (by omega) (by omega) smallList_5_4 (by decide) (by decide) (by decide)

lemma H2_small_5_5 : HasGraphInjection {p : DyckWord // p.semilength = 5 ∧ returnCount p = 5} (5 + 3) (fun e => e = 2 * 5 + 3 + 5) :=
  H2_of_smallList (n := 5) (m := 5) (by omega) (by omega) (by omega) smallList_5_5 (by decide) (by decide) (by decide)

lemma smallList_6_1_ok : smallListValid 6 1 (by omega) smallList_6_1 = true := by
  have h_smallList_6_1_c0 : smallListValid 6 1 (by omega) smallList_6_1_c0 = true := by decide
  have h_smallList_6_1_c1 : smallListValid 6 1 (by omega) smallList_6_1_c1 = true := by decide
  have h_smallList_6_1_c2 : smallListValid 6 1 (by omega) smallList_6_1_c2 = true := by decide
  dsimp only [smallList_6_1]
  simp only [smallListValid_append, h_smallList_6_1_c0, h_smallList_6_1_c1, h_smallList_6_1_c2, Bool.and_self]

lemma smallList_6_1_sorted : smallListSorted 6 (by omega) smallList_6_1 = true := by
  have h_smallList_6_1_c0 : smallListSorted 6 (by omega) smallList_6_1_c0 = true := by decide
  have h_smallList_6_1_c1 : smallListSorted 6 (by omega) smallList_6_1_c1 = true := by decide
  have h_smallList_6_1_c2 : smallListSorted 6 (by omega) smallList_6_1_c2 = true := by decide
  have hb_1 : ltNatList (apexItemHash 6 (by omega) (smallList_6_1_c1.getLast (by decide))) (apexItemHash 6 (by omega) (smallList_6_1_c2.head (by decide))) = true := by decide
  have hb_0 : ltNatList (apexItemHash 6 (by omega) (smallList_6_1_c0.getLast (by decide))) (apexItemHash 6 (by omega) (smallList_6_1_c1.head (by decide))) = true := by decide
  have hs_1 : smallListSorted 6 (by omega) (smallList_6_1_c1 ++ smallList_6_1_c2) = true := smallListSorted_append 6 (by omega) smallList_6_1_c1 smallList_6_1_c2 (by decide) (by decide) h_smallList_6_1_c1 h_smallList_6_1_c2 hb_1
  have hs_0 : smallListSorted 6 (by omega) (smallList_6_1_c0 ++ (smallList_6_1_c1 ++ smallList_6_1_c2)) = true := smallListSorted_append_cons 6 (by omega) smallList_6_1_c0 smallList_6_1_c1 smallList_6_1_c2 (by decide) (by decide) h_smallList_6_1_c0 hs_1 hb_0
  exact hs_0

lemma smallList_6_1_len : ballotFast (6 - 1) (1 - 1) ≤ smallList_6_1.length := by
  have hlen : smallList_6_1.length = 42 := by
    dsimp only [smallList_6_1]; simp only [List.length_append]; decide
  rw [hlen]; decide

lemma H2_small_6_1 : HasGraphInjection {p : DyckWord // p.semilength = 6 ∧ returnCount p = 1} (6 + 3) (fun e => e = 2 * 6 + 3 + 1) :=
  H2_of_smallList (n := 6) (m := 1) (by omega) (by omega) (by omega) smallList_6_1 smallList_6_1_len smallList_6_1_ok smallList_6_1_sorted

lemma smallList_7_1_ok : smallListValid 7 1 (by omega) smallList_7_1 = true := by
  have h_smallList_7_1_c0 : smallListValid 7 1 (by omega) smallList_7_1_c0 = true := by decide
  have h_smallList_7_1_c1 : smallListValid 7 1 (by omega) smallList_7_1_c1 = true := by decide
  have h_smallList_7_1_c2 : smallListValid 7 1 (by omega) smallList_7_1_c2 = true := by decide
  have h_smallList_7_1_c3 : smallListValid 7 1 (by omega) smallList_7_1_c3 = true := by decide
  have h_smallList_7_1_c4 : smallListValid 7 1 (by omega) smallList_7_1_c4 = true := by decide
  have h_smallList_7_1_c5 : smallListValid 7 1 (by omega) smallList_7_1_c5 = true := by decide
  have h_smallList_7_1_c6 : smallListValid 7 1 (by omega) smallList_7_1_c6 = true := by decide
  have h_smallList_7_1_c7 : smallListValid 7 1 (by omega) smallList_7_1_c7 = true := by decide
  have h_smallList_7_1_c8 : smallListValid 7 1 (by omega) smallList_7_1_c8 = true := by decide
  have h_smallList_7_1_c9 : smallListValid 7 1 (by omega) smallList_7_1_c9 = true := by decide
  dsimp only [smallList_7_1]
  simp only [smallListValid_append, h_smallList_7_1_c0, h_smallList_7_1_c1, h_smallList_7_1_c2, h_smallList_7_1_c3, h_smallList_7_1_c4, h_smallList_7_1_c5, h_smallList_7_1_c6, h_smallList_7_1_c7, h_smallList_7_1_c8, h_smallList_7_1_c9, Bool.and_self]

lemma smallList_7_1_sorted : smallListSorted 7 (by omega) smallList_7_1 = true := by
  have h_smallList_7_1_c0 : smallListSorted 7 (by omega) smallList_7_1_c0 = true := by decide
  have h_smallList_7_1_c1 : smallListSorted 7 (by omega) smallList_7_1_c1 = true := by decide
  have h_smallList_7_1_c2 : smallListSorted 7 (by omega) smallList_7_1_c2 = true := by decide
  have h_smallList_7_1_c3 : smallListSorted 7 (by omega) smallList_7_1_c3 = true := by decide
  have h_smallList_7_1_c4 : smallListSorted 7 (by omega) smallList_7_1_c4 = true := by decide
  have h_smallList_7_1_c5 : smallListSorted 7 (by omega) smallList_7_1_c5 = true := by decide
  have h_smallList_7_1_c6 : smallListSorted 7 (by omega) smallList_7_1_c6 = true := by decide
  have h_smallList_7_1_c7 : smallListSorted 7 (by omega) smallList_7_1_c7 = true := by decide
  have h_smallList_7_1_c8 : smallListSorted 7 (by omega) smallList_7_1_c8 = true := by decide
  have h_smallList_7_1_c9 : smallListSorted 7 (by omega) smallList_7_1_c9 = true := by decide
  have hb_8 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c8.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c9.head (by decide))) = true := by decide
  have hb_7 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c7.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c8.head (by decide))) = true := by decide
  have hb_6 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c6.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c7.head (by decide))) = true := by decide
  have hb_5 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c5.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c6.head (by decide))) = true := by decide
  have hb_4 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c4.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c5.head (by decide))) = true := by decide
  have hb_3 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c3.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c4.head (by decide))) = true := by decide
  have hb_2 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c2.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c3.head (by decide))) = true := by decide
  have hb_1 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c1.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c2.head (by decide))) = true := by decide
  have hb_0 : ltNatList (apexItemHash 7 (by omega) (smallList_7_1_c0.getLast (by decide))) (apexItemHash 7 (by omega) (smallList_7_1_c1.head (by decide))) = true := by decide
  have hs_8 : smallListSorted 7 (by omega) (smallList_7_1_c8 ++ smallList_7_1_c9) = true := smallListSorted_append 7 (by omega) smallList_7_1_c8 smallList_7_1_c9 (by decide) (by decide) h_smallList_7_1_c8 h_smallList_7_1_c9 hb_8
  have hs_7 : smallListSorted 7 (by omega) (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9)) = true := smallListSorted_append_cons 7 (by omega) smallList_7_1_c7 smallList_7_1_c8 smallList_7_1_c9 (by decide) (by decide) h_smallList_7_1_c7 hs_8 hb_7
  have hs_6 : smallListSorted 7 (by omega) (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9))) = true := smallListSorted_append_cons 7 (by omega) smallList_7_1_c6 smallList_7_1_c7 (smallList_7_1_c8 ++ smallList_7_1_c9) (by decide) (by decide) h_smallList_7_1_c6 hs_7 hb_6
  have hs_5 : smallListSorted 7 (by omega) (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9)))) = true := smallListSorted_append_cons 7 (by omega) smallList_7_1_c5 smallList_7_1_c6 (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9)) (by decide) (by decide) h_smallList_7_1_c5 hs_6 hb_5
  have hs_4 : smallListSorted 7 (by omega) (smallList_7_1_c4 ++ (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9))))) = true := smallListSorted_append_cons 7 (by omega) smallList_7_1_c4 smallList_7_1_c5 (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9))) (by decide) (by decide) h_smallList_7_1_c4 hs_5 hb_4
  have hs_3 : smallListSorted 7 (by omega) (smallList_7_1_c3 ++ (smallList_7_1_c4 ++ (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9)))))) = true := smallListSorted_append_cons 7 (by omega) smallList_7_1_c3 smallList_7_1_c4 (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9)))) (by decide) (by decide) h_smallList_7_1_c3 hs_4 hb_3
  have hs_2 : smallListSorted 7 (by omega) (smallList_7_1_c2 ++ (smallList_7_1_c3 ++ (smallList_7_1_c4 ++ (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9))))))) = true := smallListSorted_append_cons 7 (by omega) smallList_7_1_c2 smallList_7_1_c3 (smallList_7_1_c4 ++ (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9))))) (by decide) (by decide) h_smallList_7_1_c2 hs_3 hb_2
  have hs_1 : smallListSorted 7 (by omega) (smallList_7_1_c1 ++ (smallList_7_1_c2 ++ (smallList_7_1_c3 ++ (smallList_7_1_c4 ++ (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9)))))))) = true := smallListSorted_append_cons 7 (by omega) smallList_7_1_c1 smallList_7_1_c2 (smallList_7_1_c3 ++ (smallList_7_1_c4 ++ (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9)))))) (by decide) (by decide) h_smallList_7_1_c1 hs_2 hb_1
  have hs_0 : smallListSorted 7 (by omega) (smallList_7_1_c0 ++ (smallList_7_1_c1 ++ (smallList_7_1_c2 ++ (smallList_7_1_c3 ++ (smallList_7_1_c4 ++ (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9))))))))) = true := smallListSorted_append_cons 7 (by omega) smallList_7_1_c0 smallList_7_1_c1 (smallList_7_1_c2 ++ (smallList_7_1_c3 ++ (smallList_7_1_c4 ++ (smallList_7_1_c5 ++ (smallList_7_1_c6 ++ (smallList_7_1_c7 ++ (smallList_7_1_c8 ++ smallList_7_1_c9))))))) (by decide) (by decide) h_smallList_7_1_c0 hs_1 hb_0
  exact hs_0

lemma smallList_7_1_len : ballotFast (7 - 1) (1 - 1) ≤ smallList_7_1.length := by
  have hlen : smallList_7_1.length = 132 := by
    dsimp only [smallList_7_1]; simp only [List.length_append]; decide
  rw [hlen]; decide

lemma H2_small_7_1 : HasGraphInjection {p : DyckWord // p.semilength = 7 ∧ returnCount p = 1} (7 + 3) (fun e => e = 2 * 7 + 3 + 1) :=
  H2_of_smallList (n := 7) (m := 1) (by omega) (by omega) (by omega) smallList_7_1 smallList_7_1_len smallList_7_1_ok smallList_7_1_sorted

-- Empty case: m = 0 or n < m
lemma H2_empty {n m : ℕ} (hn : 1 ≤ n) (hempty : m = 0 ∨ n < m) :
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2 * n + 3 + m) := by
  have hno : ∀ x : {p : DyckWord // p.semilength = n ∧ returnCount p = m}, False := by
    rintro ⟨p, hlen, hret⟩
    rcases hempty with rfl | hgt
    · have hp0 : p ≠ 0 := by
        intro h; rw [h] at hlen; simp at hlen; omega
      have := returnCount_pos_of_ne_zero hp0
      omega
    · have := returnCount_le_semilength p
      omega
  exact ⟨fun x => (hno x).elim, fun x => (hno x).elim, fun x _ _ => (hno x).elim⟩

lemma H2_main : OMA.R_mo_458525_R1.H2 := by
  intro n m hn
  by_cases h1 : 1 ≤ m
  · by_cases h2 : m ≤ n
    · by_cases hn5 : n ≤ 5
      · interval_cases n <;> interval_cases m
        · exact H2_1_1
        · exact H2_2_1
        · exact H2_2_2
        · exact H2_small_3_1
        · exact H2_small_3_2
        · exact H2_small_3_3
        · exact H2_small_4_1
        · exact H2_small_4_2
        · exact H2_small_4_3
        · exact H2_small_4_4
        · exact H2_small_5_1
        · exact H2_small_5_2
        · exact H2_small_5_3
        · exact H2_small_5_4
        · exact H2_small_5_5
      · by_cases hasymp : 22 ≤ m - 1 ∨ 125 ≤ n - m
        · exact H2_asymptotic n m h1 h2 hasymp
        · push Not at hasymp
          rcases hasymp with ⟨hb22, ha125⟩
          by_cases ha44 : 44 ≤ n - m
          · exact H2_of_tier1 h1 h2
              (tier1_a_ge_44_check (n - m) (Finset.mem_Icc.mpr ⟨ha44, by omega⟩)
                (m - 1) (Finset.mem_range.mpr hb22))
          · by_cases hb9 : 9 ≤ m - 1
            · have hchk := tier12_b_ge_9_check (n - m) (Finset.mem_range.mpr (by omega))
                (m - 1) (Finset.mem_Icc.mpr ⟨hb9, by omega⟩)
              by_cases ha12 : 12 ≤ n - m
              · rw [if_pos ha12] at hchk; exact H2_of_tier1 h1 h2 hchk
              · rw [if_neg ha12] at hchk; exact H2_of_tier2 h1 h2 hchk
            · by_cases hsp : isSpecial5 n m = true
              · simp only [isSpecial5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
                rcases hsp with ((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
                · exact H2_small_6_1
                · exact H2_6_2
                · exact H2_small_7_1
                · exact H2_8_1
                · exact H2_10_1
              · have hns : isSpecial5 n m = false := by
                  cases h : isSpecial5 n m <;> simp_all
                exact H2_tier3 (by omega) h1 h2 (by omega) (by omega) hns
    · exact H2_empty hn (Or.inr (by omega))
  · exact H2_empty hn (Or.inl (by omega))

end OMA_mo_458525_H2

theorem OMA.solution : OMA.R_mo_458525_R1.H2 := OMA_mo_458525_H2.H2_main
