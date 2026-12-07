import OMAReductions.R_mo_458525_R1

open OMA.S_mo_458525

namespace OMA_mo_458525_H1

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

def apexAdjSet {m : ℕ} (b : Option (Fin m)) : Finset (Fin m) :=
  match b with
  | none => Finset.univ
  | some v => Finset.univ.erase v

lemma apexGraph_threeConnected {m : ℕ} (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) (b : Option (Fin m))
    (hb : ∀ v, b = some v → ∃ w, (v, w) ∈ D ∨ (w, v) ∈ D) :
    ThreeConnected (apexGraph m hm D hD (apexAdjSet b)) := by
  refine ⟨by omega, ?_⟩
  intro S hS
  by_cases hapex : apexV m ∈ S
  · set S' : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 1)) ∈ S)
    have hS'_card : S'.card ≤ 1 := by
      have hinj : (S'.image (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 1)))).card = S'.card :=
        Finset.card_image_of_injective S' (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
      have hsub : S'.image (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 1))) ⊆ S.erase (apexV m) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨?_, (Finset.mem_filter.mp hi).2⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp [apexV] at this; omega
      have h1 := Finset.card_le_card hsub
      rw [hinj, Finset.card_erase_of_mem hapex] at h1
      omega
    have hconn := outer_connected_minus_le_one hm D hD S' hS'_card
    have hne : Nonempty ↥((S : Set (Fin (m + 1)))ᶜ) := by
      obtain ⟨⟨i, hi⟩⟩ := hconn.nonempty
      refine ⟨⟨⟨i.val, by omega⟩, ?_⟩⟩
      intro hmem
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, hne⟩
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have hu_lt : u.val < m := by
      by_contra h
      have : u = apexV m := Fin.ext (by dsimp [apexV]; omega)
      subst this; exact hu hapex
    have hv_lt : v.val < m := by
      by_contra h
      have : v = apexV m := Fin.ext (by dsimp [apexV]; omega)
      subst this; exact hv hapex
    have hu' : (⟨u.val, hu_lt⟩ : Fin m) ∉ S' := by
      intro h; exact hu (Finset.mem_filter.mp h).2
    have hv' : (⟨v.val, hv_lt⟩ : Fin m) ∉ S' := by
      intro h; exact hv (Finset.mem_filter.mp h).2
    obtain ⟨walk⟩ := hconn.preconnected ⟨⟨u.val, hu_lt⟩, hu'⟩ ⟨⟨v.val, hv_lt⟩, hv'⟩
    have hlift : ∀ {x y : ↥((S' : Set (Fin m))ᶜ)},
        ((outerGraph m hm D hD).induce (S' : Set (Fin m))ᶜ).Walk x y →
        ((apexGraph m hm D hD (apexAdjSet b)).induce (S : Set (Fin (m + 1)))ᶜ).Reachable
          ⟨⟨x.val.val, by omega⟩, fun h => x.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          ⟨⟨y.val.val, by omega⟩, fun h => y.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩ := by
      intro x y w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hpq _ ih =>
        refine (SimpleGraph.Adj.reachable ?_).trans ih
        show (apexGraph m hm D hD (apexAdjSet b)).Adj ⟨p.val.val, by omega⟩ ⟨q.val.val, by omega⟩
        simp only [apexGraph, p.val.isLt, q.val.isLt, dite_true]
        exact hpq
    have hres := hlift walk
    simpa using hres
  · rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨apexV m, hapex⟩⟩⟩
    have htoApex : ∀ u : Fin (m + 1), (hu : u ∉ S) →
        ((apexGraph m hm D hD (apexAdjSet b)).induce (S : Set (Fin (m + 1)))ᶜ).Reachable
          ⟨u, hu⟩ ⟨apexV m, hapex⟩ := by
      intro u hu
      by_cases hu_lt : u.val < m
      · set ui : Fin m := ⟨u.val, hu_lt⟩
        by_cases hmem : ui ∈ apexAdjSet b
        · refine SimpleGraph.Adj.reachable ?_
          show (apexGraph m hm D hD (apexAdjSet b)).Adj u (apexV m)
          simp [apexGraph, hu_lt, apexV, ui, hmem]
        · cases hb_eq : b with
          | none => simp [apexAdjSet, hb_eq] at hmem
          | some v0 =>
            have hv0 : ui = v0 := by
              simp [apexAdjSet, hb_eq] at hmem
              exact hmem
            subst hv0
            obtain ⟨w, hw⟩ := hb ui hb_eq
            set n1 : Fin m := ⟨(ui.val + 1) % m, Nat.mod_lt _ (by omega)⟩
            set n2 : Fin m := ⟨(ui.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
            have hne1 : n1 ≠ ui := by
              intro h; exact mod_add_ne_self ui.isLt (by omega) (by omega) (congrArg Fin.val h)
            have hne2 : n2 ≠ ui := by
              intro h
              have h1 : (ui.val + (m - 1)) % m = ui.val := by
                have := congrArg Fin.val h; dsimp [n2] at this
                rwa [show ui.val + m - 1 = ui.val + (m - 1) by omega] at this
              exact mod_add_ne_self ui.isLt (by omega) (by omega) h1
            have hne12 : n1 ≠ n2 := by
              intro h
              have h1 : (ui.val + 1) % m = (ui.val + (m - 1)) % m := by
                have := congrArg Fin.val h; dsimp [n1, n2] at this
                rwa [show ui.val + m - 1 = ui.val + (m - 1) by omega] at this
              have h2 : (n2.val + 2) % m = n2.val := by
                dsimp [n2]
                rw [Nat.mod_add_mod, show ui.val + m - 1 + 2 = (ui.val + 1) + m by omega,
                  Nat.add_mod_right, h1, show ui.val + (m - 1) = ui.val + m - 1 by omega]
              exact mod_add_ne_self n2.isLt (by omega) (by omega) h2
            have hw_ne_ui : w ≠ ui := by
              intro h; subst h
              rcases hw with hw | hw <;> { have h1 := (hD _ hw).1; dsimp at h1; omega }
            have hw_ne_n1 : w ≠ n1 := by
              intro h; subst h
              rcases hw with hw | hw
              · have h1 := hD _ hw; dsimp [isChord, n1] at h1
                by_cases hlt : ui.val + 1 < m
                · rw [Nat.mod_eq_of_lt hlt] at h1; omega
                · rw [show ui.val + 1 = m by omega, Nat.mod_self] at h1; omega
              · have h1 := hD _ hw; dsimp [isChord, n1] at h1
                by_cases hlt : ui.val + 1 < m
                · rw [Nat.mod_eq_of_lt hlt] at h1; omega
                · rw [show ui.val + 1 = m by omega, Nat.mod_self] at h1; omega
            have hw_ne_n2 : w ≠ n2 := by
              intro h; subst h
              rcases hw with hw | hw
              · have h1 := hD _ hw; dsimp [isChord, n2] at h1
                by_cases h0 : ui.val = 0
                · rw [h0, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)] at h1; omega
                · rw [show ui.val + m - 1 = (ui.val - 1) + m by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)] at h1; omega
              · have h1 := hD _ hw; dsimp [isChord, n2] at h1
                by_cases h0 : ui.val = 0
                · rw [h0, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)] at h1; omega
                · rw [show ui.val + m - 1 = (ui.val - 1) + m by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)] at h1; omega
            set N3 : Finset (Fin (m + 1)) :=
              {⟨n1.val, by omega⟩, ⟨n2.val, by omega⟩, ⟨w.val, by omega⟩}
            have hN3_card : N3.card = 3 := by
              dsimp [N3]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Fin.ext_iff]; exact fun h => hw_ne_n2 (Fin.ext h.symm)
              · simp [Fin.ext_iff]
                exact ⟨fun h => hne12 (Fin.ext h), fun h => hw_ne_n1 (Fin.ext h.symm)⟩
            have hlt_card : S.card < N3.card := by omega
            obtain ⟨z, hzN3, hzS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
            have hz_lt : z.val < m := by
              simp only [N3, Finset.mem_insert, Finset.mem_singleton] at hzN3
              rcases hzN3 with rfl | rfl | rfl
              · exact n1.isLt
              · exact n2.isLt
              · exact w.isLt
            have hz_ne_ui : (⟨z.val, hz_lt⟩ : Fin m) ≠ ui := by
              simp only [N3, Finset.mem_insert, Finset.mem_singleton] at hzN3
              rcases hzN3 with rfl | rfl | rfl
              · exact hne1
              · exact hne2
              · exact hw_ne_ui
            have hadj_uz : ((apexGraph m hm D hD (apexAdjSet (some ui))).induce (S : Set (Fin (m + 1)))ᶜ).Adj
                ⟨u, hu⟩ ⟨z, hzS⟩ := by
              show (apexGraph m hm D hD (apexAdjSet (some ui))).Adj u z
              simp only [apexGraph, hu_lt, hz_lt, dite_true]
              simp only [N3, Finset.mem_insert, Finset.mem_singleton] at hzN3
              rcases hzN3 with rfl | rfl | rfl
              · left; left; rfl
              · left; right
                show ((n2.val + 1) % m) = ui.val
                dsimp [n2]
                rw [Nat.mod_add_mod, show ui.val + m - 1 + 1 = ui.val + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt ui.isLt]
              · right; exact hw
            have hadj_za : ((apexGraph m hm D hD (apexAdjSet (some ui))).induce (S : Set (Fin (m + 1)))ᶜ).Adj
                ⟨z, hzS⟩ ⟨apexV m, hapex⟩ := by
              show (apexGraph m hm D hD (apexAdjSet (some ui))).Adj z (apexV m)
              simp [apexGraph, hz_lt, apexV, apexAdjSet, hz_ne_ui]
            exact (SimpleGraph.Adj.reachable hadj_uz).trans (SimpleGraph.Adj.reachable hadj_za)
      · have : u = apexV m := Fin.ext (by dsimp [apexV]; omega)
        subst this
        exact SimpleGraph.Reachable.refl _
    intro ⟨u, hu⟩ ⟨v, hv⟩
    exact (htoApex u hu).trans (htoApex v hv).symm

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
noncomputable def isGoodPair (m : ℕ) (hm : 3 ≤ m)
    (p : Finset (Fin m × Fin m) × Option (Fin m)) : Prop :=
  ∃ (hD : IsDissection m p.1),
    (∀ v, p.2 = some v → ∃ w, (v, w) ∈ p.1 ∨ (w, v) ∈ p.1) ∧
    (∀ u : Fin m,
      (apexGraph m hm p.1 hD.1 (apexAdjSet p.2)).degree ⟨u.val, by omega⟩ < (apexAdjSet p.2).card)

open Classical in
def goodGraph (m : ℕ) (hm : 3 ≤ m)
    (x : {p : Finset (Fin m × Fin m) × Option (Fin m) // isGoodPair m hm p}) :
    SimpleGraph (Fin (m + 1)) :=
  apexGraph m hm x.val.1 x.property.choose.1 (apexAdjSet x.val.2)

open Classical in
lemma goodGraph_iso_fix_apex {m : ℕ} {hm : 3 ≤ m}
    (x y : {p : Finset (Fin m × Fin m) × Option (Fin m) // isGoodPair m hm p})
    (φ : goodGraph m hm x ≃g goodGraph m hm y) :
    φ (apexV m) = apexV m := by
  by_contra hne
  have h1 : (φ (apexV m)).val < m := by
    have hlt := (φ (apexV m)).isLt
    by_contra hge
    exact hne (Fin.ext (show (φ (apexV m)).val = m by omega))
  have hdeg1 : (goodGraph m hm y).degree (φ (apexV m)) = (apexAdjSet x.val.2).card := by
    rw [φ.degree_eq (apexV m)]
    exact apexGraph_degree_apex m hm x.val.1 x.property.choose.1 (apexAdjSet x.val.2)
  have hlt1 : (apexAdjSet x.val.2).card < (apexAdjSet y.val.2).card := by
    rw [← hdeg1]
    exact y.property.choose_spec.2 ⟨(φ (apexV m)).val, h1⟩
  have hne2 : φ.symm (apexV m) ≠ apexV m := by
    intro h
    have h' := congrArg φ h
    rw [φ.apply_symm_apply] at h'
    exact hne h'.symm
  have h2 : (φ.symm (apexV m)).val < m := by
    have hlt := (φ.symm (apexV m)).isLt
    by_contra hge
    exact hne2 (Fin.ext (show (φ.symm (apexV m)).val = m by omega))
  have hdeg2 : (goodGraph m hm x).degree (φ.symm (apexV m)) = (apexAdjSet y.val.2).card := by
    rw [φ.symm.degree_eq (apexV m)]
    exact apexGraph_degree_apex m hm y.val.1 y.property.choose.1 (apexAdjSet y.val.2)
  have hlt2 : (apexAdjSet y.val.2).card < (apexAdjSet x.val.2).card := by
    rw [← hdeg2]
    exact x.property.choose_spec.2 ⟨(φ.symm (apexV m)).val, h2⟩
  omega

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
lemma goodPair_iso_class_le {m : ℕ} (hm : 3 ≤ m)
    (x : {p : Finset (Fin m × Fin m) × Option (Fin m) // isGoodPair m hm p}) :
    (Finset.univ.filter (fun y => Nonempty (goodGraph m hm x ≃g goodGraph m hm y))).card ≤ 2 * m := by
  set S := Finset.univ.filter (fun y : {p : Finset (Fin m × Fin m) × Option (Fin m) // isGoodPair m hm p} =>
    Nonempty (goodGraph m hm x ≃g goodGraph m hm y))
  set T := Finset.univ.filter (fun p : Fin m × Fin m => cycleAdj m p.1 p.2)
  have hrestrict : ∀ y ∈ S,
      ∃ ψ : Fin m ≃ Fin m,
        (∀ i j, cycleAdj m i j ↔ cycleAdj m (ψ i) (ψ j)) ∧
        (∀ i j, (outerGraph m hm x.val.1 x.property.choose.1).Adj i j ↔
                (outerGraph m hm y.val.1 y.property.choose.1).Adj (ψ i) (ψ j)) ∧
        (∀ i : Fin m, i ∈ apexAdjSet x.val.2 ↔ ψ i ∈ apexAdjSet y.val.2) := by
    intro y hy
    obtain ⟨φ⟩ := (Finset.mem_filter.mp hy).2
    have hfix : φ (apexV m) = apexV m := goodGraph_iso_fix_apex x y φ
    have hfix_symm : φ.symm (apexV m) = apexV m := by
      have := congrArg φ.symm hfix
      simpa using this.symm
    have hlt_to : ∀ i : Fin m, (φ ⟨i.val, by omega⟩).val < m := by
      intro i
      have hlt := (φ ⟨i.val, by omega⟩).isLt
      by_contra hge
      have heq : φ ⟨i.val, by omega⟩ = apexV m := Fin.ext (show (φ ⟨i.val, by omega⟩).val = m by omega)
      have := φ.injective (heq.trans hfix.symm)
      have hval := congrArg Fin.val this; dsimp [apexV] at hval; omega
    have hlt_inv : ∀ i : Fin m, (φ.symm ⟨i.val, by omega⟩).val < m := by
      intro i
      have hlt := (φ.symm ⟨i.val, by omega⟩).isLt
      by_contra hge
      have heq : φ.symm ⟨i.val, by omega⟩ = apexV m := Fin.ext (show (φ.symm ⟨i.val, by omega⟩).val = m by omega)
      have := φ.symm.injective (heq.trans hfix_symm.symm)
      have hval := congrArg Fin.val this; dsimp [apexV] at hval; omega
    let ψ : Fin m ≃ Fin m :=
      { toFun := fun i => ⟨(φ ⟨i.val, by omega⟩).val, hlt_to i⟩
        invFun := fun i => ⟨(φ.symm ⟨i.val, by omega⟩).val, hlt_inv i⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp; rw [φ.symm_apply_apply]
        right_inv := fun i => by
          apply Fin.ext; dsimp; rw [φ.apply_symm_apply] }
    have hadj : ∀ i j : Fin m,
        (outerGraph m hm x.val.1 x.property.choose.1).Adj i j ↔
        (outerGraph m hm y.val.1 y.property.choose.1).Adj (ψ i) (ψ j) := by
      intro i j
      have h := φ.map_rel_iff (a := (⟨i.val, by omega⟩ : Fin (m + 1))) (b := (⟨j.val, by omega⟩ : Fin (m + 1)))
      have h1 : (goodGraph m hm x).Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
          (outerGraph m hm x.val.1 x.property.choose.1).Adj i j := by
        simp [goodGraph, apexGraph, i.isLt, j.isLt]
      have h2 : (goodGraph m hm y).Adj (φ ⟨i.val, by omega⟩) (φ ⟨j.val, by omega⟩) ↔
          (outerGraph m hm y.val.1 y.property.choose.1).Adj (ψ i) (ψ j) := by
        show (if hu : (φ ⟨i.val, by omega⟩).val < m then
          if hv : (φ ⟨j.val, by omega⟩).val < m then
            (outerGraph m hm y.val.1 y.property.choose.1).Adj ⟨_, hu⟩ ⟨_, hv⟩
          else _ else _) ↔ _
        rw [dif_pos (hlt_to i), dif_pos (hlt_to j)]
        rfl
      exact h1.symm.trans (h.symm.trans h2)
    have hA : ∀ i : Fin m, i ∈ apexAdjSet x.val.2 ↔ ψ i ∈ apexAdjSet y.val.2 := by
      intro i
      have h := φ.map_rel_iff (a := (⟨i.val, by omega⟩ : Fin (m + 1))) (b := apexV m)
      rw [hfix] at h
      have h1 : (goodGraph m hm x).Adj ⟨i.val, by omega⟩ (apexV m) ↔ i ∈ apexAdjSet x.val.2 := by
        simp [goodGraph, apexGraph, i.isLt, apexV]
      have h2 : (goodGraph m hm y).Adj (φ ⟨i.val, by omega⟩) (apexV m) ↔ ψ i ∈ apexAdjSet y.val.2 := by
        show (if hu : (φ ⟨i.val, by omega⟩).val < m then
          if hv : (apexV m).val < m then _ else ⟨_, hu⟩ ∈ apexAdjSet y.val.2
          else _) ↔ _
        rw [dif_pos (hlt_to i), dif_neg (by simp [apexV])]
        rfl
      exact h1.symm.trans (h.symm.trans h2)
    let ψiso : outerGraph m hm x.val.1 x.property.choose.1 ≃g
               outerGraph m hm y.val.1 y.property.choose.1 :=
      { toEquiv := ψ
        map_rel_iff' := fun {i j} => (hadj i j).symm }
    have hcyc_fwd : ∀ i j, cycleAdj m i j → cycleAdj m (ψ i) (ψ j) := by
      intro i j hcij
      have hxy : (outerGraph m hm y.val.1 y.property.choose.1).Adj (ψ i) (ψ j) :=
        (hadj i j).mp (Or.inl hcij)
      rcases hxy with hc | hd | hd
      · exact hc
      · exact False.elim (outer_disconnected_minus_chord hm y.val.1 y.property.choose hd
          (iso_connected_minus_pair ψiso (outer_connected_minus_cycle_edge hm x.val.1 x.property.choose.1 hcij)))
      · have hconn := iso_connected_minus_pair ψiso (outer_connected_minus_cycle_edge hm x.val.1 x.property.choose.1 hcij)
        rw [Set.pair_comm] at hconn
        exact False.elim (outer_disconnected_minus_chord hm y.val.1 y.property.choose hd hconn)
    have hcyc_bwd : ∀ i j, cycleAdj m (ψ i) (ψ j) → cycleAdj m i j := by
      intro i j hcij
      have hxy : (outerGraph m hm x.val.1 x.property.choose.1).Adj i j :=
        (hadj i j).mpr (Or.inl hcij)
      rcases hxy with hc | hd | hd
      · exact hc
      · have hconn := iso_connected_minus_pair ψiso.symm (outer_connected_minus_cycle_edge hm y.val.1 y.property.choose.1 hcij)
        have h1 : ψiso.symm (ψ i) = i := ψ.symm_apply_apply i
        have h2 : ψiso.symm (ψ j) = j := ψ.symm_apply_apply j
        rw [h1, h2] at hconn
        exact False.elim (outer_disconnected_minus_chord hm x.val.1 x.property.choose hd hconn)
      · have hconn := iso_connected_minus_pair ψiso.symm (outer_connected_minus_cycle_edge hm y.val.1 y.property.choose.1 hcij)
        have h1 : ψiso.symm (ψ i) = i := ψ.symm_apply_apply i
        have h2 : ψiso.symm (ψ j) = j := ψ.symm_apply_apply j
        rw [h1, h2, Set.pair_comm] at hconn
        exact False.elim (outer_disconnected_minus_chord hm x.val.1 x.property.choose hd hconn)
    exact ⟨ψ, fun i j => ⟨hcyc_fwd i j, hcyc_bwd i j⟩, hadj, hA⟩
  choose ψ hψ_cyc hψ_adj hψ_A using hrestrict
  have hle_T : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun y => if hy : y ∈ S then (ψ y hy ⟨0, by omega⟩, ψ y hy ⟨1, by omega⟩) else (⟨0, by omega⟩, ⟨0, by omega⟩))
      ?_ ?_
    · intro y hy
      have hy' : y ∈ S := hy
      dsimp only
      rw [dif_pos hy']
      show ((ψ y hy' ⟨0, by omega⟩, ψ y hy' ⟨1, by omega⟩) : Fin m × Fin m) ∈ T
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hψ_cyc y hy' ⟨0, by omega⟩ ⟨1, by omega⟩).mp (Or.inl (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]))
    · intro y1 hy1 y2 hy2 heq
      have hy1' : y1 ∈ S := hy1
      have hy2' : y2 ∈ S := hy2
      dsimp only at heq
      rw [dif_pos hy1', dif_pos hy2', Prod.mk.injEq] at heq
      have hψeq : ψ y1 hy1' = ψ y2 hy2' :=
        cycle_aut_unique hm (ψ y1 hy1') (ψ y2 hy2') (hψ_cyc y1 hy1') (hψ_cyc y2 hy2') heq.1 heq.2
      apply Subtype.ext
      apply Prod.ext
      · ext ⟨a, b⟩
        constructor
        · intro hab
          have hch : isChord m a b := y1.property.choose.1 (a, b) hab
          have hadj1 : (outerGraph m hm y1.val.1 y1.property.choose.1).Adj a b := Or.inr (Or.inl hab)
          have hadjx : (outerGraph m hm x.val.1 x.property.choose.1).Adj ((ψ y1 hy1').symm a) ((ψ y1 hy1').symm b) := by
            rw [hψ_adj y1 hy1', Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hadj1
          have hadj2 : (outerGraph m hm y2.val.1 y2.property.choose.1).Adj a b := by
            rw [hψeq] at hadjx
            have := (hψ_adj y2 hy2' ((ψ y2 hy2').symm a) ((ψ y2 hy2').symm b)).mp hadjx
            simpa using this
          rcases hadj2 with hc | hd | hd
          · exact absurd hc (isChord_not_cycleAdj hch)
          · exact hd
          · have hch2 := (y2.property.choose.1 (b, a) hd).1; dsimp [isChord] at hch hch2; omega
        · intro hab
          have hch : isChord m a b := y2.property.choose.1 (a, b) hab
          have hadj2 : (outerGraph m hm y2.val.1 y2.property.choose.1).Adj a b := Or.inr (Or.inl hab)
          have hadjx : (outerGraph m hm x.val.1 x.property.choose.1).Adj ((ψ y2 hy2').symm a) ((ψ y2 hy2').symm b) := by
            rw [hψ_adj y2 hy2', Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hadj2
          have hadj1 : (outerGraph m hm y1.val.1 y1.property.choose.1).Adj a b := by
            rw [← hψeq] at hadjx
            have := (hψ_adj y1 hy1' ((ψ y1 hy1').symm a) ((ψ y1 hy1').symm b)).mp hadjx
            simpa using this
          rcases hadj1 with hc | hd | hd
          · exact absurd hc (isChord_not_cycleAdj hch)
          · exact hd
          · have hch1 := (y1.property.choose.1 (b, a) hd).1; dsimp [isChord] at hch hch1; omega
      · have hAeq : apexAdjSet y1.val.2 = apexAdjSet y2.val.2 := by
          ext i
          have h1 := hψ_A y1 hy1' ((ψ y1 hy1').symm i)
          have h2 := hψ_A y2 hy2' ((ψ y2 hy2').symm i)
          rw [Equiv.apply_symm_apply] at h1 h2
          rw [← h1, ← h2, hψeq]
        cases hb1 : y1.val.2 <;> cases hb2 : y2.val.2
        · rfl
        · rename_i v2
          rw [hb1, hb2] at hAeq
          have : v2 ∈ apexAdjSet (some v2) := by rw [← hAeq]; simp [apexAdjSet]
          simp [apexAdjSet] at this
        · rename_i v1
          rw [hb1, hb2] at hAeq
          have : v1 ∈ apexAdjSet (some v1) := by rw [hAeq]; simp [apexAdjSet]
          simp [apexAdjSet] at this
        · rename_i v1 v2
          rw [hb1, hb2] at hAeq
          by_contra hne
          have hv12 : v1 ≠ v2 := fun h => hne (congrArg some h)
          have : v1 ∈ apexAdjSet (some v1) := by rw [hAeq]; simp [apexAdjSet, hv12]
          simp [apexAdjSet] at this
  exact le_trans hle_T (card_cycleAdj_pairs m hm)

open Classical in
lemma exists_injection_of_iso_class_bound {D X : Type} [Fintype D] [Fintype X]
    {n K : ℕ} (hK : 0 < K) (g : X → SimpleGraph (Fin n))
    (hvalid : ∀ x : X, ThreeConnected (g x) ∧ HasPlaneDrawing (g x))
    (hbound : ∀ x : X, (Finset.univ.filter (fun y : X => Nonempty (g x ≃g g y))).card ≤ K)
    (hcard : K * Fintype.card D ≤ Fintype.card X) :
    HasGraphInjection D n (fun _ => True) := by
  let r : Setoid X :=
    { r := fun x y => Nonempty (g x ≃g g y)
      iseqv :=
        { refl := fun x => ⟨SimpleGraph.Iso.refl⟩
          symm := fun ⟨φ⟩ => ⟨φ.symm⟩
          trans := fun ⟨φ₁⟩ ⟨φ₂⟩ => ⟨φ₁.trans φ₂⟩ } }
  let Q := Quotient r
  have hcard_Q : Fintype.card X ≤ K * Fintype.card Q := by
    have hsum : (Finset.univ : Finset X).card =
        ∑ q ∈ (Finset.univ : Finset Q), (Finset.univ.filter (fun y : X => Quotient.mk r y = q)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp
      · intro q1 _ q2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy1 hy2
        exact hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
    have hle : ∑ q ∈ (Finset.univ : Finset Q),
        (Finset.univ.filter (fun y : X => Quotient.mk r y = q)).card ≤
        ∑ _q ∈ (Finset.univ : Finset Q), K := by
      refine Finset.sum_le_sum fun q _ => ?_
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      have hsub : Finset.univ.filter (fun y : X => Quotient.mk r y = Quotient.mk r x) ⊆
          Finset.univ.filter (fun y : X => Nonempty (g x ≃g g y)) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ y, ?_⟩
        exact r.iseqv.symm (Quotient.exact hy.2)
      exact le_trans (Finset.card_le_card hsub) (hbound x)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    rw [Fintype.card, hsum]
    nlinarith
  have hDQ : Fintype.card D ≤ Fintype.card Q := by
    have : K * Fintype.card D ≤ K * Fintype.card Q := le_trans hcard hcard_Q
    exact Nat.le_of_mul_le_mul_left this hK
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hDQ
  refine ⟨fun d => g (Quotient.out (e d)), ?_, ?_⟩
  · intro d
    exact ⟨(hvalid _).1, (hvalid _).2, trivial⟩
  · intro d1 d2 hiso
    have hq : Quotient.mk r (Quotient.out (e d1)) = Quotient.mk r (Quotient.out (e d2)) :=
      Quotient.sound hiso
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact e.injective hq

/-! ### Part 4: Dissection Counting and GoodPair Lower Bound -/

def DissectionType (m : ℕ) := {D : Finset (Fin m × Fin m) // IsDissection m D}

instance (m : ℕ) : Fintype (DissectionType m) := by
  unfold DissectionType; infer_instance

def chordDeg {m : ℕ} (D : Finset (Fin m × Fin m)) (v : Fin m) : ℕ :=
  (D.filter (fun e => e.1 = v ∨ e.2 = v)).card

def IsHighDeg (m : ℕ) (D : Finset (Fin m × Fin m)) : Prop :=
  ∃ v : Fin m, m - 4 ≤ chordDeg D v

instance (m : ℕ) (D : Finset (Fin m × Fin m)) : Decidable (IsHighDeg m D) := by
  unfold IsHighDeg; infer_instance

lemma chord_other_crosses {m : ℕ} {a b v z : Fin m}
    (hab : isChord m a b)
    (hsep : ((a.val < v.val ∧ v.val < b.val) ∧ (z.val < a.val ∨ b.val < z.val)) ∨
            ((v.val < a.val ∨ b.val < v.val) ∧ (a.val < z.val ∧ z.val < b.val))) :
    crosses (a, b) (if v.val < z.val then (v, z) else (z, v)) := by
  dsimp [crosses]
  have h1 := hab.1
  by_cases hvz : v.val < z.val
  · simp only [hvz, ite_true]
    rcases hsep with ⟨⟨_, _⟩, h | h⟩ | ⟨h | h, ⟨_, _⟩⟩ <;> omega
  · simp only [hvz, ite_false]
    rcases hsep with ⟨⟨_, _⟩, h | h⟩ | ⟨h | h, ⟨_, _⟩⟩ <;> omega

lemma highDeg_card_le (m : ℕ) (hm : 7 ≤ m) :
    (Finset.univ.filter (fun D : DissectionType m => IsHighDeg m D.val)).card ≤ 2 * m * (m + 1) := by
  classical
  set H := Finset.univ.filter (fun D : DissectionType m => IsHighDeg m D.val)
  have hnonAdj_card : ∀ v : Fin m,
      (Finset.univ.filter (fun w : Fin m => w ≠ v ∧ ¬ cycleAdj m v w)).card = m - 3 := by
    intro v
    set n1 : Fin m := ⟨(v.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    set n2 : Fin m := ⟨(v.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hcomp : Finset.univ.filter (fun w : Fin m => w ≠ v ∧ ¬ cycleAdj m v w) =
        Finset.univ \ {v, n1, n2} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hwv, hnc⟩
        refine ⟨hwv, ?_, ?_⟩
        · intro h; subst h; exact hnc (Or.inl rfl)
        · intro h; subst h; apply hnc; right
          show ((v.val + m - 1) % m + 1) % m = v.val
          rw [Nat.mod_add_mod, show v.val + m - 1 + 1 = v.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
      · rintro ⟨hwv, hwn1, hwn2⟩
        refine ⟨hwv, ?_⟩
        intro hc
        rcases cycleAdj_cases (by omega) hc with rfl | rfl
        · exact hwn1 rfl
        · exact hwn2 rfl
    have hne1 : n1 ≠ v := fun h => mod_add_ne_self v.isLt (by omega) (by omega) (congrArg Fin.val h)
    have hne2 : n2 ≠ v := fun h => by
      have h1 : (v.val + (m - 1)) % m = v.val := by
        have := congrArg Fin.val h; dsimp [n2] at this
        rwa [show v.val + m - 1 = v.val + (m - 1) by omega] at this
      exact mod_add_ne_self v.isLt (by omega) (by omega) h1
    have hne12 : n1 ≠ n2 := fun h => by
      have h1 : (v.val + 1) % m = (v.val + (m - 1)) % m := by
        have := congrArg Fin.val h; dsimp [n1, n2] at this
        rwa [show v.val + m - 1 = v.val + (m - 1) by omega] at this
      have h2 : (n2.val + 2) % m = n2.val := by
        dsimp [n2]
        rw [Nat.mod_add_mod, show v.val + m - 1 + 2 = (v.val + 1) + m by omega,
          Nat.add_mod_right, h1, show v.val + (m - 1) = v.val + m - 1 by omega]
      exact mod_add_ne_self n2.isLt (by omega) (by omega) h2
    have hcard3 : ({v, n1, n2} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne12]
      · simp [hne1.symm, hne2.symm]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard3]
  have hdata : ∀ D ∈ H,
      ∃ (v : Fin m) (wopt : Option (Fin m)),
        (∀ w : Fin m, (w ≠ v ∧ ¬ cycleAdj m v w ∧ wopt ≠ some w) ↔
          ((v, w) ∈ D.val ∨ (w, v) ∈ D.val)) ∧
        (∀ a b : Fin m, (a, b) ∈ D.val → a ≠ v → b ≠ v →
          ∃ w : Fin m, wopt = some w ∧
            ((a.val + 1) % m = w.val ∧ (w.val + 1) % m = b.val ∨
             (b.val + 1) % m = w.val ∧ (w.val + 1) % m = a.val)) := by
    intro D hDmem
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hDmem).2
    set nonAdj := Finset.univ.filter (fun w : Fin m => w ≠ v ∧ ¬ cycleAdj m v w)
    set Nv := Finset.univ.filter (fun w : Fin m => (v, w) ∈ D.val ∨ (w, v) ∈ D.val)
    have hNv_sub : Nv ⊆ nonAdj := by
      intro w hw
      simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [nonAdj, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with h | h
      · have hc := D.property.1 (v, w) h
        exact ⟨fun heq => by subst heq; have h1 := hc.1; dsimp at h1; omega, isChord_not_cycleAdj hc⟩
      · have hc := D.property.1 (w, v) h
        exact ⟨fun heq => by subst heq; have h1 := hc.1; dsimp at h1; omega, fun hc' => isChord_not_cycleAdj hc (cycleAdj_symm hc')⟩
    have hNv_card : Nv.card = chordDeg D.val v := by
      unfold chordDeg
      refine Finset.card_bij (fun w _ => if v.val < w.val then (v, w) else (w, v)) ?_ ?_ ?_
      · intro w hw
        simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_filter]
        rcases hw with h | h
        · have hlt : v.val < w.val := by have := (D.property.1 (v, w) h).1; dsimp at this; omega
          simp [hlt, h]
        · have hlt : ¬ v.val < w.val := by have := (D.property.1 (w, v) h).1; dsimp at this; omega
          simp [hlt, h]
      · intro w1 hw1 w2 hw2 heq
        simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        have hne1 : v ≠ w1 := by
          rcases hw1 with h | h <;> { have := (D.property.1 _ h).1; dsimp at this; intro he; subst he; omega }
        have hne2 : v ≠ w2 := by
          rcases hw2 with h | h <;> { have := (D.property.1 _ h).1; dsimp at this; intro he; subst he; omega }
        by_cases h1 : v.val < w1.val <;> by_cases h2 : v.val < w2.val <;> simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq] at heq
        · exact heq.2
        · exact absurd heq.1 hne2
        · exact absurd heq.1.symm hne1
        · exact heq.1
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter] at hab
        have hlt : a.val < b.val := by have := (D.property.1 (a, b) hab.1).1; dsimp at this; omega
        rcases hab.2 with rfl | rfl
        · refine ⟨b, ?_, by simp [hlt]⟩
          simp [Nv, hab.1]
        · refine ⟨a, ?_, by simp [show ¬ b.val < a.val by omega]⟩
          simp [Nv, hab.1]
    have hsdiff_le : (nonAdj \ Nv).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hNv_sub, hnonAdj_card v, hNv_card]
      omega
    have hwopt_ex : ∃ wopt : Option (Fin m),
        ∀ w : Fin m, (w ≠ v ∧ ¬ cycleAdj m v w ∧ wopt ≠ some w) ↔ w ∈ Nv := by
      by_cases hemp : nonAdj \ Nv = ∅
      · refine ⟨none, fun w => ?_⟩
        have hsub2 : nonAdj ⊆ Nv := Finset.sdiff_eq_empty_iff_subset.mp hemp
        constructor
        · rintro ⟨h1, h2, _⟩; exact hsub2 (by simp [nonAdj, h1, h2])
        · intro hw
          have hmem := hNv_sub hw
          simp only [nonAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact ⟨hmem.1, hmem.2, by simp⟩
      · obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hsing : nonAdj \ Nv = {w0} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw0) (by simp; omega)).symm
        refine ⟨some w0, fun w => ?_⟩
        constructor
        · rintro ⟨h1, h2, hne⟩
          have hmem : w ∈ nonAdj := by simp [nonAdj, h1, h2]
          by_contra hnot
          have : w ∈ nonAdj \ Nv := Finset.mem_sdiff.mpr ⟨hmem, hnot⟩
          rw [hsing, Finset.mem_singleton] at this
          exact hne (congrArg some this.symm)
        · intro hw
          have hmem := hNv_sub hw
          simp only [nonAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          refine ⟨hmem.1, hmem.2, ?_⟩
          intro heq
          have hw_eq : w = w0 := (Option.some.inj heq).symm
          subst hw_eq
          exact (Finset.mem_sdiff.mp hw0).2 hw
    obtain ⟨wopt, hwopt⟩ := hwopt_ex
    refine ⟨v, wopt, fun w => by simpa [Nv] using hwopt w, ?_⟩
    intro a b hab hav hbv
    have hch := D.property.1 (a, b) hab
    dsimp [isChord] at hch
    have hno_nv : ∀ z : Fin m, z ≠ a → z ≠ b →
        (((a.val < v.val ∧ v.val < b.val) ∧ (z.val < a.val ∨ b.val < z.val)) ∨
         ((v.val < a.val ∨ b.val < v.val) ∧ (a.val < z.val ∧ z.val < b.val))) →
        z ∉ Nv := by
      intro z _ _ hsep hzNv
      have hcr := chord_other_crosses hch hsep
      simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hzNv
      by_cases hvz : v.val < z.val
      · simp only [hvz, ite_true] at hcr
        rcases hzNv with h | h
        · exact D.property.2 (a, b) hab (v, z) h hcr
        · have := (D.property.1 (z, v) h).1; dsimp at this; omega
      · simp only [hvz, ite_false] at hcr
        rcases hzNv with h | h
        · have := (D.property.1 (v, z) h).1; dsimp at this; omega
        · exact D.property.2 (a, b) hab (z, v) h hcr
    have hnot_cyc_sep : ∀ z : Fin m, z ≠ a → z ≠ b →
        (((a.val < v.val ∧ v.val < b.val) ∧ (z.val < a.val ∨ b.val < z.val)) ∨
         ((v.val < a.val ∨ b.val < v.val) ∧ (a.val < z.val ∧ z.val < b.val))) →
        z ≠ v ∧ ¬ cycleAdj m v z := by
      intro z hza hzb hsep
      have hv_ne_a_val : v.val ≠ a.val := fun h => hav (Fin.ext h.symm)
      have hv_ne_b_val : v.val ≠ b.val := fun h => hbv (Fin.ext h.symm)
      have hza_val : z.val ≠ a.val := fun h => hza (Fin.ext h)
      have hzb_val : z.val ≠ b.val := fun h => hzb (Fin.ext h)
      constructor
      · intro h; subst h; omega
      · rintro (hc | hc)
        · by_cases hv1 : v.val + 1 < m
          · rw [Nat.mod_eq_of_lt hv1] at hc; omega
          · have : v.val + 1 = m := by omega
            rw [this, Nat.mod_self] at hc; omega
        · by_cases hz1 : z.val + 1 < m
          · rw [Nat.mod_eq_of_lt hz1] at hc; omega
          · have : z.val + 1 = m := by omega
            rw [this, Nat.mod_self] at hc; omega
    have huniq_z : ∀ z : Fin m, z ≠ a → z ≠ b →
        (((a.val < v.val ∧ v.val < b.val) ∧ (z.val < a.val ∨ b.val < z.val)) ∨
         ((v.val < a.val ∨ b.val < v.val) ∧ (a.val < z.val ∧ z.val < b.val))) →
        wopt = some z := by
      intro z hza hzb hsep
      have ⟨h1, h2⟩ := hnot_cyc_sep z hza hzb hsep
      have h3 := hno_nv z hza hzb hsep
      by_contra hne
      exact h3 ((hwopt z).mp ⟨h1, h2, hne⟩)
    have hv_ne_a_val : v.val ≠ a.val := fun h => hav (Fin.ext h.symm)
    have hv_ne_b_val : v.val ≠ b.val := fun h => hbv (Fin.ext h.symm)
    by_cases hvin : a.val < v.val ∧ v.val < b.val
    · -- v is inside (a, b), so the outside arc has a single vertex w
      by_cases ha0 : a.val = 0
      · -- b.val + 1 < m, outside arc is b+1..m-1
        have hbm : b.val + 1 < m := by omega
        set w : Fin m := ⟨b.val + 1, hbm⟩
        have hw_eq : wopt = some w := huniq_z w (by simp [w, Fin.ext_iff]; omega)
          (by simp [w, Fin.ext_iff]) (Or.inl ⟨hvin, Or.inr (by dsimp [w]; omega)⟩)
        have hbm2 : b.val + 2 = m := by
          by_contra hlt
          set w' : Fin m := ⟨b.val + 2, by omega⟩
          have hw'_eq : wopt = some w' := huniq_z w' (by simp [w', Fin.ext_iff]; omega)
            (by simp [w', Fin.ext_iff]) (Or.inl ⟨hvin, Or.inr (by dsimp [w']; omega)⟩)
          have := Option.some.inj (hw_eq.symm.trans hw'_eq)
          have := congrArg Fin.val this; dsimp [w, w'] at this; omega
        refine ⟨w, hw_eq, Or.inr ⟨?_, ?_⟩⟩
        · dsimp [w]; exact Nat.mod_eq_of_lt hbm
        · dsimp [w]; rw [show b.val + 1 + 1 = m by omega, Nat.mod_self, ha0]
      · -- a.val >= 1, so 0 is in the outside arc
        set w : Fin m := ⟨a.val - 1, by omega⟩
        have hw_eq : wopt = some w := huniq_z w (by simp [w, Fin.ext_iff]; omega)
          (by simp [w, Fin.ext_iff]; omega) (Or.inl ⟨hvin, Or.inl (by dsimp [w]; omega)⟩)
        have ha1 : a.val = 1 := by
          by_contra hne1
          set w' : Fin m := ⟨0, by omega⟩
          have hw'_eq : wopt = some w' := huniq_z w' (by simp [w', Fin.ext_iff]; omega)
            (by simp [w', Fin.ext_iff]; omega) (Or.inl ⟨hvin, Or.inl (by dsimp [w']; omega)⟩)
          have := Option.some.inj (hw_eq.symm.trans hw'_eq)
          have := congrArg Fin.val this; dsimp [w, w'] at this; omega
        have hbm : b.val + 1 = m := by
          by_contra hlt
          set w' : Fin m := ⟨b.val + 1, by omega⟩
          have hw'_eq : wopt = some w' := huniq_z w' (by simp [w', Fin.ext_iff]; omega)
            (by simp [w', Fin.ext_iff]) (Or.inl ⟨hvin, Or.inr (by dsimp [w']; omega)⟩)
          have := Option.some.inj (hw_eq.symm.trans hw'_eq)
          have := congrArg Fin.val this; dsimp [w, w'] at this; omega
        refine ⟨w, hw_eq, Or.inr ⟨?_, ?_⟩⟩
        · dsimp [w]; rw [hbm, Nat.mod_self]; omega
        · dsimp [w]; rw [ha1]; simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
    · -- v is outside (a, b), so the inside arc (a+1..b-1) has a single vertex w = a+1
      have hvout : v.val < a.val ∨ b.val < v.val := by omega
      set w : Fin m := ⟨a.val + 1, by omega⟩
      have hw_eq : wopt = some w := huniq_z w (by simp [w, Fin.ext_iff])
        (by simp [w, Fin.ext_iff]; omega) (Or.inr ⟨hvout, by dsimp [w]; omega⟩)
      have hab2 : b.val = a.val + 2 := by
        by_contra hgt
        set w' : Fin m := ⟨a.val + 2, by omega⟩
        have hw'_eq : wopt = some w' := huniq_z w' (by simp [w', Fin.ext_iff])
          (by simp [w', Fin.ext_iff]; omega) (Or.inr ⟨hvout, by dsimp [w']; omega⟩)
        have := Option.some.inj (hw_eq.symm.trans hw'_eq)
        have := congrArg Fin.val this; dsimp [w, w'] at this; omega
      refine ⟨w, hw_eq, Or.inl ⟨?_, ?_⟩⟩
      · dsimp [w]; exact Nat.mod_eq_of_lt (by omega)
      · dsimp [w]; rw [show a.val + 1 + 1 = b.val by omega]; exact Nat.mod_eq_of_lt b.isLt
  choose fv fw hfv_ch hfv_ex using hdata
  set target : Finset (Fin m × Option (Fin m) × Bool) := Finset.univ
  have hcard_le : H.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn
      (fun D => if h : D ∈ H then
        (fv D h, fw D h, decide (∃ e ∈ D.val, e.1 ≠ fv D h ∧ e.2 ≠ fv D h))
      else (⟨0, by omega⟩, none, false))
      (fun _ _ => Finset.mem_univ _) ?_
    intro D1 h1 D2 h2 heq
    have h1' : D1 ∈ H := h1
    have h2' : D2 ∈ H := h2
    dsimp only at heq
    rw [dif_pos h1', dif_pos h2', Prod.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨hv_eq, hw_eq, hb_eq⟩ := heq
    apply Subtype.ext
    ext ⟨a, b⟩
    have h_symm_mem : ∀ (D : DissectionType m) (hD : D ∈ H) (p q : Fin m),
        (p = fv D hD ∨ q = fv D hD) →
        ((p, q) ∈ D.val ↔ isChord m p q ∧
          (if p = fv D hD then q ≠ fv D hD ∧ ¬ cycleAdj m (fv D hD) q ∧ fw D hD ≠ some q
           else p ≠ fv D hD ∧ ¬ cycleAdj m (fv D hD) p ∧ fw D hD ≠ some p)) := by
      intro D hD p q hpq
      constructor
      · intro hpqm
        have hch := D.property.1 (p, q) hpqm
        refine ⟨hch, ?_⟩
        by_cases hp : p = fv D hD
        · rw [if_pos hp]
          exact (hfv_ch D hD q).mpr (Or.inl (hp ▸ hpqm))
        · rw [if_neg hp]
          have hq : q = fv D hD := hpq.resolve_left hp
          exact (hfv_ch D hD p).mpr (Or.inr (hq ▸ hpqm))
      · rintro ⟨hch, hcond⟩
        by_cases hp : p = fv D hD
        · rw [if_pos hp] at hcond
          have hmem := (hfv_ch D hD q).mp hcond
          rcases hmem with h | h
          · exact hp ▸ h
          · have := (D.property.1 (q, fv D hD) h).1; dsimp [isChord] at hch this; subst hp; omega
        · rw [if_neg hp] at hcond
          have hq : q = fv D hD := hpq.resolve_left hp
          have hmem := (hfv_ch D hD p).mp hcond
          rcases hmem with h | h
          · have := (D.property.1 (fv D hD, p) h).1; dsimp [isChord] at hch this; subst hq; omega
          · exact hq ▸ h
    by_cases hab_v : a = fv D1 h1' ∨ b = fv D1 h1'
    · have hab_v2 : a = fv D2 h2' ∨ b = fv D2 h2' := hv_eq ▸ hab_v
      rw [h_symm_mem D1 h1' a b hab_v, h_symm_mem D2 h2' a b hab_v2, hv_eq, hw_eq]
    · push Not at hab_v
      have hab_v2 : a ≠ fv D2 h2' ∧ b ≠ fv D2 h2' := hv_eq ▸ hab_v
      have hpair_uniq : ∀ (w1 p q r s : Fin m), p.val < q.val → r.val < s.val →
          (((p.val + 1) % m = w1.val ∧ (w1.val + 1) % m = q.val) ∨
           ((q.val + 1) % m = w1.val ∧ (w1.val + 1) % m = p.val)) →
          (((r.val + 1) % m = w1.val ∧ (w1.val + 1) % m = s.val) ∨
           ((s.val + 1) % m = w1.val ∧ (w1.val + 1) % m = r.val)) →
          (p, q) = (r, s) := by
        intro w1 p q r s hpq hrs h1c h2c
        have hp : ∀ x y : Fin m,
            (((x.val + 1) % m = w1.val ∧ (w1.val + 1) % m = y.val) ∨
             ((y.val + 1) % m = w1.val ∧ (w1.val + 1) % m = x.val)) →
            (x = ⟨(w1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ ∧
             y = ⟨(w1.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∨
            (y = ⟨(w1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ ∧
             x = ⟨(w1.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
          intro x y hc
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; refine ⟨?_, Fin.ext h2.symm⟩
            rcases cycleAdj_cases (by omega) (Or.inr h1) with hx | hx
            · exfalso
              have hx_eq : x.val = (w1.val + 1) % m := congrArg Fin.val hx
              rw [hx_eq, Nat.mod_add_mod, Nat.add_assoc] at h1
              exact mod_add_ne_self w1.isLt (by omega) (by omega) h1
            · exact hx
          · right; refine ⟨?_, Fin.ext h2.symm⟩
            rcases cycleAdj_cases (by omega) (Or.inr h1) with hy | hy
            · exfalso
              have hy_eq : y.val = (w1.val + 1) % m := congrArg Fin.val hy
              rw [hy_eq, Nat.mod_add_mod, Nat.add_assoc] at h1
              exact mod_add_ne_self w1.isLt (by omega) (by omega) h1
            · exact hy
        rcases hp p q h1c with ⟨hp1, hq1⟩ | ⟨hq1, hp1⟩ <;>
          rcases hp r s h2c with ⟨hr1, hs1⟩ | ⟨hs1, hr1⟩
        · exact Prod.ext (hp1.trans hr1.symm) (hq1.trans hs1.symm)
        · exfalso
          have h1 := congrArg Fin.val (hp1.trans hs1.symm)
          have h2 := congrArg Fin.val (hq1.trans hr1.symm)
          omega
        · exfalso
          have h1 := congrArg Fin.val (hp1.trans hs1.symm)
          have h2 := congrArg Fin.val (hq1.trans hr1.symm)
          omega
        · exact Prod.ext (hp1.trans hr1.symm) (hq1.trans hs1.symm)
      constructor
      · intro h1ab
        have hex1 : decide (∃ e ∈ D1.val, e.1 ≠ fv D1 h1' ∧ e.2 ≠ fv D1 h1') = true :=
          decide_eq_true ⟨(a, b), h1ab, hab_v.1, hab_v.2⟩
        rw [hb_eq, decide_eq_true_eq] at hex1
        obtain ⟨⟨r, s⟩, hrs, hr, hs⟩ := hex1
        obtain ⟨w1, hw1, h1c⟩ := hfv_ex D1 h1' a b h1ab hab_v.1 hab_v.2
        obtain ⟨w2, hw2, h2c⟩ := hfv_ex D2 h2' r s hrs hr hs
        have hw12 : w1 = w2 := Option.some.inj (hw1.symm.trans (hw_eq.trans hw2))
        subst hw12
        have hlt1 : a.val < b.val := by have := (D1.property.1 (a, b) h1ab).1; dsimp at this; omega
        have hlt2 : r.val < s.val := by have := (D2.property.1 (r, s) hrs).1; dsimp at this; omega
        rw [hpair_uniq w1 a b r s hlt1 hlt2 h1c h2c]
        exact hrs
      · intro h2ab
        have hex2 : decide (∃ e ∈ D2.val, e.1 ≠ fv D2 h2' ∧ e.2 ≠ fv D2 h2') = true :=
          decide_eq_true ⟨(a, b), h2ab, hab_v2.1, hab_v2.2⟩
        rw [← hb_eq, decide_eq_true_eq] at hex2
        obtain ⟨⟨r, s⟩, hrs, hr, hs⟩ := hex2
        obtain ⟨w1, hw1, h1c⟩ := hfv_ex D2 h2' a b h2ab hab_v2.1 hab_v2.2
        obtain ⟨w2, hw2, h2c⟩ := hfv_ex D1 h1' r s hrs hr hs
        have hw12 : w1 = w2 := Option.some.inj (hw1.symm.trans (hw_eq.symm.trans hw2))
        subst hw12
        have hlt1 : a.val < b.val := by have := (D2.property.1 (a, b) h2ab).1; dsimp at this; omega
        have hlt2 : r.val < s.val := by have := (D1.property.1 (r, s) hrs).1; dsimp at this; omega
        rw [hpair_uniq w1 a b r s hlt1 hlt2 h1c h2c]
        exact hrs
  have htcard : target.card = 2 * m * (m + 1) := by
    simp [target]; ring
  omega

open Classical in
lemma apexGraph_degree_cycle_le (m : ℕ) (hm : 3 ≤ m) (D : Finset (Fin m × Fin m))
    (hD : ∀ e ∈ D, isChord m e.1 e.2) (A : Finset (Fin m)) (u : Fin m) :
    (apexGraph m hm D hD A).degree ⟨u.val, by omega⟩ ≤ 3 + chordDeg D u := by
  rw [SimpleGraph.degree]
  set n1 : Fin (m + 1) := ⟨(u.val + 1) % m, by have := Nat.mod_lt (u.val + 1) (by omega : 0 < m); omega⟩
  set n2 : Fin (m + 1) := ⟨(u.val + m - 1) % m, by have := Nat.mod_lt (u.val + m - 1) (by omega : 0 < m); omega⟩
  set C : Finset (Fin (m + 1)) := {apexV m, n1, n2}
  set E : Finset (Fin (m + 1)) :=
    (D.filter (fun e => e.1 = u ∨ e.2 = u)).image
      (fun e => if e.1 = u then ⟨e.2.val, by omega⟩ else ⟨e.1.val, by omega⟩)
  have hsub : (apexGraph m hm D hD A).neighborFinset ⟨u.val, by omega⟩ ⊆ C ∪ E := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rw [Finset.mem_union]
    by_cases hv_lt : v.val < m
    · have hout : (outerGraph m hm D hD).Adj u ⟨v.val, hv_lt⟩ := by
        simpa [apexGraph, u.isLt, hv_lt] using hv
      rcases hout with hcyc | hd | hd
      · left
        rcases cycleAdj_cases hm hcyc with heq | heq
        · simp only [C, Finset.mem_insert, Finset.mem_singleton]
          right; left; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · simp only [C, Finset.mem_insert, Finset.mem_singleton]
          right; right; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · right
        refine Finset.mem_image.mpr ⟨(u, ⟨v.val, hv_lt⟩), ?_, ?_⟩
        · simp [hd]
        · simp
      · right
        have hne : (⟨v.val, hv_lt⟩ : Fin m) ≠ u := by
          intro h
          have h1 := (hD (⟨v.val, hv_lt⟩, u) hd).1; dsimp at h1
          have h2 := congrArg Fin.val h; dsimp at h2; omega
        refine Finset.mem_image.mpr ⟨(⟨v.val, hv_lt⟩, u), ?_, ?_⟩
        · simp [hd]
        · simp [hne]
    · left
      have hv_eq : v = apexV m := Fin.ext (by dsimp [apexV]; omega)
      simp [C, hv_eq]
  have hC : C.card ≤ 3 := by
    dsimp [C]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hE : E.card ≤ chordDeg D u := Finset.card_image_le
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le C E) (by omega))

open Classical in
lemma goodPair_card_ge (m : ℕ) (hm : 7 ≤ m) :
    3 * (Fintype.card (DissectionType m) - 2 * m * (m + 1) - 1) ≤
      Fintype.card {p : Finset (Fin m × Fin m) × Option (Fin m) // isGoodPair m (by omega) p} := by
  set GoodD : Finset (DissectionType m) :=
    Finset.univ.filter (fun D : DissectionType m => ¬ IsHighDeg m D.val ∧ D.val.Nonempty)
  have hGoodD_card : Fintype.card (DissectionType m) - 2 * m * (m + 1) - 1 ≤ GoodD.card := by
    set H := Finset.univ.filter (fun D : DissectionType m => IsHighDeg m D.val)
    set E0 := Finset.univ.filter (fun D : DissectionType m => D.val = ∅)
    have hE0_card : E0.card ≤ 1 := by
      let emptyD : DissectionType m := ⟨∅, ⟨by simp, by simp⟩⟩
      have hsub : E0 ⊆ {emptyD} := by
        intro D hD
        rw [Finset.mem_singleton]
        exact Subtype.ext (Finset.mem_filter.mp hD).2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hunion : (Finset.univ : Finset (DissectionType m)) ⊆ GoodD ∪ (H ∪ E0) := by
      intro D _
      by_cases hH : IsHighDeg m D.val
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩))
      · by_cases hE : D.val = ∅
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, Finset.nonempty_iff_ne_empty.mpr hE⟩)
    have h1 := Finset.card_le_card hunion
    have h2 := Finset.card_union_le GoodD (H ∪ E0)
    have h3 := Finset.card_union_le H E0
    have h4 : H.card ≤ 2 * m * (m + 1) := highDeg_card_le m hm
    rw [Finset.card_univ] at h1
    omega
  have hmk : ∀ D ∈ GoodD,
      ∃ (e : Fin m × Fin m), e ∈ D.val ∧ e.1 ≠ e.2 ∧
        isGoodPair m (by omega) (D.val, none) ∧
        isGoodPair m (by omega) (D.val, some e.1) ∧
        isGoodPair m (by omega) (D.val, some e.2) := by
    intro D hD
    obtain ⟨hnoH, hne⟩ := (Finset.mem_filter.mp hD).2
    obtain ⟨e, he⟩ := hne
    have hne12 : e.1 ≠ e.2 := by
      intro h; have := (D.property.1 e he).1; rw [h] at this; omega
    have hdeg_lt : ∀ b : Option (Fin m), ∀ u : Fin m,
        (apexGraph m (by omega) D.val D.property.1 (apexAdjSet b)).degree ⟨u.val, by omega⟩ <
          (apexAdjSet b).card := by
      intro b u
      have hcd : chordDeg D.val u < m - 4 := by
        by_contra hge
        exact hnoH ⟨u, by omega⟩
      have hle := apexGraph_degree_cycle_le m (by omega) D.val D.property.1 (apexAdjSet b) u
      have hAcard : m - 1 ≤ (apexAdjSet b).card := by
        cases b with
        | none => simp [apexAdjSet]
        | some v => simp [apexAdjSet, Finset.card_erase_of_mem]
      omega
    refine ⟨e, he, hne12, ?_, ?_, ?_⟩
    · exact ⟨D.property, fun _ h => by simp at h, hdeg_lt none⟩
    · refine ⟨D.property, fun v hv => ?_, hdeg_lt (some e.1)⟩
      cases Option.some.inj hv
      exact ⟨e.2, Or.inl he⟩
    · refine ⟨D.property, fun v hv => ?_, hdeg_lt (some e.2)⟩
      cases Option.some.inj hv
      exact ⟨e.1, Or.inr he⟩
  choose fe hfe_mem hfe_ne hg0 hg1 hg2 using hmk
  have hinj : (GoodD.card) * 3 ≤
      Fintype.card {p : Finset (Fin m × Fin m) × Option (Fin m) // isGoodPair m (by omega) p} := by
    set dom : Finset (DissectionType m × Fin 3) := GoodD ×ˢ Finset.univ
    have hdom_card : dom.card = GoodD.card * 3 := by simp [dom]
    rw [← hdom_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun x =>
        if hx : x.1 ∈ GoodD then
          match x.2 with
          | ⟨0, _⟩ => ⟨(x.1.val, none), hg0 x.1 hx⟩
          | ⟨1, _⟩ => ⟨(x.1.val, some (fe x.1 hx).1), hg1 x.1 hx⟩
          | ⟨2, _⟩ => ⟨(x.1.val, some (fe x.1 hx).2), hg2 x.1 hx⟩
        else ⟨(∅, none), by
          refine ⟨⟨by simp, by simp⟩, fun _ h => by simp at h, fun u => ?_⟩
          have hle := apexGraph_degree_cycle_le m (by omega) ∅ (by simp) (apexAdjSet none) u
          simp [chordDeg, apexAdjSet] at hle ⊢; omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro ⟨D1, k1⟩ h1 ⟨D2, k2⟩ h2 heq
    have h1' : D1 ∈ GoodD := (Finset.mem_product.mp h1).1
    have h2' : D2 ∈ GoodD := (Finset.mem_product.mp h2).1
    dsimp only at heq
    rw [dif_pos h1', dif_pos h2'] at heq
    fin_cases k1 <;> fin_cases k2 <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
    · exact Prod.ext (Subtype.ext heq.1) rfl
    · cases heq.2
    · cases heq.2
    · cases heq.2
    · exact Prod.ext (Subtype.ext heq.1) rfl
    · have hD : D1 = D2 := Subtype.ext heq.1
      subst hD
      exact absurd (Option.some.inj heq.2) (hfe_ne D1 h1')
    · cases heq.2
    · have hD : D1 = D2 := Subtype.ext heq.1
      subst hD
      exact absurd (Option.some.inj heq.2).symm (hfe_ne D1 h1')
    · exact Prod.ext (Subtype.ext heq.1) rfl
  omega

/-! ### Part 4b: 2-Way and 3-Way Dissection Recurrence and Growth Bound -/

def dissectCount (m : ℕ) : ℕ := Fintype.card (DissectionType m)

def shiftDissection {k m : ℕ} (off : ℕ) (hoff : off + k ≤ m)
    (D : Finset (Fin k × Fin k)) : Finset (Fin m × Fin m) :=
  D.image (fun e => (⟨off + e.1.val, by omega⟩, ⟨off + e.2.val, by omega⟩))

def addChord {m : ℕ} (a b : Fin m) : Finset (Fin m × Fin m) :=
  if isChord m a b then {(a, b)} else ∅

lemma shiftDissection_mem_bounds {k m : ℕ} {off : ℕ} {hoff : off + k ≤ m}
    {D : Finset (Fin k × Fin k)} (hD : IsDissection k D)
    {e : Fin m × Fin m} (he : e ∈ shiftDissection off hoff D) :
    off ≤ e.1.val ∧ e.1.val + 2 ≤ e.2.val ∧ e.2.val + 1 ≤ off + k ∧
      ¬ (e.1.val = off ∧ e.2.val + 1 = off + k) ∧ isChord m e.1 e.2 := by
  rcases Finset.mem_image.mp he with ⟨⟨i, j⟩, hij, rfl⟩
  have hch := hD.1 (i, j) hij
  dsimp [isChord] at hch ⊢
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma shiftDissection_noncross_self {k m : ℕ} {off : ℕ} {hoff : off + k ≤ m}
    {D : Finset (Fin k × Fin k)} (hD : IsDissection k D)
    {e1 e2 : Fin m × Fin m}
    (h1 : e1 ∈ shiftDissection off hoff D) (h2 : e2 ∈ shiftDissection off hoff D) :
    ¬ crosses e1 e2 := by
  rcases Finset.mem_image.mp h1 with ⟨c1, hc1, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨c2, hc2, rfl⟩
  have hnc := hD.2 c1 hc1 c2 hc2
  dsimp [crosses] at hnc ⊢
  omega

lemma shiftDissection_noncross_disjoint_range {k1 k2 m : ℕ} {off1 off2 : ℕ}
    {h1 : off1 + k1 ≤ m} {h2 : off2 + k2 ≤ m} (hsep : off1 + k1 ≤ off2 + 1)
    {D1 : Finset (Fin k1 × Fin k1)} {D2 : Finset (Fin k2 × Fin k2)}
    (hD1 : IsDissection k1 D1) (hD2 : IsDissection k2 D2)
    {e1 e2 : Fin m × Fin m}
    (he1 : e1 ∈ shiftDissection off1 h1 D1) (he2 : e2 ∈ shiftDissection off2 h2 D2) :
    ¬ crosses e1 e2 := by
  have b1 := shiftDissection_mem_bounds hD1 he1
  have b2 := shiftDissection_mem_bounds hD2 he2
  dsimp [crosses]; omega

lemma shiftDissection_noncross_chord {k m : ℕ} {off : ℕ} {hoff : off + k ≤ m}
    {D : Finset (Fin k × Fin k)} (hD : IsDissection k D)
    {a b : Fin m} (hside : off + k ≤ a.val + 1 ∨ b.val ≤ off ∨ (a.val ≤ off ∧ off + k ≤ b.val + 1))
    {e : Fin m × Fin m} (he : e ∈ shiftDissection off hoff D) :
    ¬ crosses e (a, b) ∧ ¬ crosses (a, b) e := by
  have be := shiftDissection_mem_bounds hD he
  dsimp [crosses]
  constructor <;> omega

lemma shiftDissection_injective {k m : ℕ} (off : ℕ) (hoff : off + k ≤ m) :
    Function.Injective (shiftDissection (k := k) (m := m) off hoff) := by
  intro D1 D2 heq
  ext ⟨i, j⟩
  have hin : ∀ D : Finset (Fin k × Fin k),
      (i, j) ∈ D ↔ (⟨off + i.val, by omega⟩, ⟨off + j.val, by omega⟩) ∈ shiftDissection off hoff D := by
    intro D
    constructor
    · intro h; exact Finset.mem_image.mpr ⟨(i, j), h, rfl⟩
    · intro h
      rcases Finset.mem_image.mp h with ⟨⟨i', j'⟩, h', heq'⟩
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq'
      have hi : i' = i := Fin.ext (by omega)
      have hj : j' = j := Fin.ext (by omega)
      rwa [← hi, ← hj]
  rw [hin D1, hin D2, heq]

def polyAdj {m : ℕ} (D : Finset (Fin m × Fin m)) (i j : Fin m) : Prop :=
  cycleAdj m i j ∨ (i, j) ∈ D ∨ (j, i) ∈ D

lemma dissectCount_two : dissectCount 2 = 1 := by
  unfold dissectCount
  have huniq : Unique (DissectionType 2) :=
    { default := ⟨∅, ⟨by simp, by simp⟩⟩
      uniq := fun ⟨D, hD⟩ => by
        apply Subtype.ext
        ext ⟨i, j⟩
        simp only [Finset.notMem_empty, iff_false]
        intro h
        have := (hD.1 (i, j) h).1; dsimp at this; omega }
  exact Fintype.card_unique

lemma dissectCount_rec (m : ℕ) (hm : 3 ≤ m) :
    (∑ a ∈ Finset.Ico 2 m, dissectCount a * dissectCount (m + 1 - a)) +
    (∑ a ∈ Finset.Ico 2 (m - 1), ∑ b ∈ Finset.Ico 2 (m + 1 - a),
      dissectCount a * dissectCount b * dissectCount (m + 2 - a - b)) ≤ dissectCount m := by
  classical
  let T2 := Σ a : {a : ℕ // a ∈ Finset.Ico 2 m}, DissectionType a.val × DissectionType (m + 1 - a.val)
  let S3 : Finset (ℕ × ℕ) := (Finset.Ico 2 (m - 1)).biUnion (fun a => (Finset.Ico 2 (m + 1 - a)).image (fun b => (a, b)))
  have hmem_S3 : ∀ p : ℕ × ℕ, p ∈ S3 ↔ p.1 ∈ Finset.Ico 2 (m - 1) ∧ p.2 ∈ Finset.Ico 2 (m + 1 - p.1) := by
    intro ⟨a, b⟩
    simp only [S3, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨ha', hb'⟩
    · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩
  let T3 := Σ p : {p : ℕ × ℕ // p ∈ S3},
    DissectionType p.val.1 × DissectionType p.val.2 × DissectionType (m + 2 - p.val.1 - p.val.2)
  have hcard2 : Fintype.card T2 = ∑ a ∈ Finset.Ico 2 m, dissectCount a * dissectCount (m + 1 - a) := by
    simp only [T2, Fintype.card_sigma, Fintype.card_prod, dissectCount]
    rw [Finset.sum_coe_sort (Finset.Ico 2 m) (fun a => Fintype.card (DissectionType a) * Fintype.card (DissectionType (m + 1 - a)))]
  have hcard3 : Fintype.card T3 =
      ∑ a ∈ Finset.Ico 2 (m - 1), ∑ b ∈ Finset.Ico 2 (m + 1 - a),
        dissectCount a * dissectCount b * dissectCount (m + 2 - a - b) := by
    simp only [T3, Fintype.card_sigma, Fintype.card_prod, dissectCount, Nat.mul_assoc]
    rw [Finset.sum_coe_sort S3 (fun p => Fintype.card (DissectionType p.1) *
      (Fintype.card (DissectionType p.2) * Fintype.card (DissectionType (m + 2 - p.1 - p.2))))]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun b1 _ b2 _ h => (Prod.mk.inj h).2)]
    · intro a1 _ a2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨b1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨b2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  -- Define map f2 : T2 → DissectionType m
  let f2 : T2 → DissectionType m := fun ⟨⟨a, ha⟩, D1, D2⟩ =>
    have ha' : 2 ≤ a ∧ a < m := Finset.mem_Ico.mp ha
    let k := a - 1
    let S1 := shiftDissection (m := m) 0 (by dsimp only; omega) D1.val
    let S2 := shiftDissection (m := m) k (by dsimp only; omega) D2.val
    let C1 := addChord (⟨0, by omega⟩ : Fin m) ⟨k, by omega⟩
    let C2 := addChord (⟨k, by omega⟩ : Fin m) ⟨m - 1, by omega⟩
    ⟨S1 ∪ S2 ∪ C1 ∪ C2, by
      have hmem_c : ∀ e ∈ S1 ∪ S2 ∪ C1 ∪ C2, isChord m e.1 e.2 := by
        intro e he
        simp only [Finset.mem_union] at he
        rcases he with ((he | he) | he) | he
        · exact (shiftDissection_mem_bounds D1.property he).2.2.2.2
        · exact (shiftDissection_mem_bounds D2.property he).2.2.2.2
        · dsimp [C1, addChord] at he; split_ifs at he with h
          · rw [Finset.mem_singleton] at he; rw [he]; exact h
          · simp at he
        · dsimp [C2, addChord] at he; split_ifs at he with h
          · rw [Finset.mem_singleton] at he; rw [he]; exact h
          · simp at he
      refine ⟨hmem_c, fun e1 he1 e2 he2 => ?_⟩
      simp only [Finset.mem_union] at he1 he2
      have hc1 : ∀ e ∈ C1, e = (⟨0, by omega⟩, ⟨k, by omega⟩) := by
        intro e he; dsimp [C1, addChord] at he; split_ifs at he
        · exact Finset.mem_singleton.mp he
        · simp at he
      have hc2 : ∀ e ∈ C2, e = (⟨k, by omega⟩, ⟨m - 1, by omega⟩) := by
        intro e he; dsimp [C2, addChord] at he; split_ifs at he
        · exact Finset.mem_singleton.mp he
        · simp at he
      rcases he1 with ((h1 | h1) | h1) | h1 <;> rcases he2 with ((h2 | h2) | h2) | h2
      · exact shiftDissection_noncross_self D1.property h1 h2
      · exact shiftDissection_noncross_disjoint_range (by dsimp only; omega) D1.property D2.property h1 h2
      · rw [hc1 e2 h2]; exact (shiftDissection_noncross_chord D1.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h1).1
      · rw [hc2 e2 h2]; exact (shiftDissection_noncross_chord D1.property (Or.inl (by dsimp; omega)) h1).1
      · intro hcr; exact shiftDissection_noncross_disjoint_range (by dsimp only; omega) D1.property D2.property h2 h1 (by dsimp [crosses] at hcr ⊢; omega)
      · exact shiftDissection_noncross_self D2.property h1 h2
      · rw [hc1 e2 h2]; exact (shiftDissection_noncross_chord D2.property (Or.inr (Or.inl (by dsimp; omega))) h1).1
      · rw [hc2 e2 h2]; exact (shiftDissection_noncross_chord D2.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h1).1
      · rw [hc1 e1 h1]; exact (shiftDissection_noncross_chord D1.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h2).2
      · rw [hc1 e1 h1]; exact (shiftDissection_noncross_chord D2.property (Or.inr (Or.inl (by dsimp; omega))) h2).2
      · rw [hc1 e1 h1, hc1 e2 h2]; dsimp [crosses]; omega
      · rw [hc1 e1 h1, hc2 e2 h2]; dsimp [crosses]; omega
      · rw [hc2 e1 h1]; exact (shiftDissection_noncross_chord D1.property (Or.inl (by dsimp; omega)) h2).2
      · rw [hc2 e1 h1]; exact (shiftDissection_noncross_chord D2.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h2).2
      · rw [hc2 e1 h1, hc1 e2 h2]; dsimp [crosses]; omega
      · rw [hc2 e1 h1, hc2 e2 h2]; dsimp [crosses]; omega⟩
  -- Define map f3 : T3 → DissectionType m
  let f3 : T3 → DissectionType m := fun ⟨⟨⟨a, b⟩, hab⟩, D1, D2, D3⟩ =>
    have ha' : 2 ≤ a ∧ a < m - 1 := Finset.mem_Ico.mp ((hmem_S3 (a, b)).mp hab).1
    have hb' : 2 ≤ b ∧ b < m + 1 - a := Finset.mem_Ico.mp ((hmem_S3 (a, b)).mp hab).2
    let j := a - 1
    let k := a + b - 2
    let S1 := shiftDissection (m := m) 0 (by dsimp only; omega) D1.val
    let S2 := shiftDissection (m := m) j (by dsimp only; omega) D2.val
    let S3 := shiftDissection (m := m) k (by dsimp only; omega) D3.val
    let C1 := addChord (⟨0, by omega⟩ : Fin m) ⟨j, by omega⟩
    let C2 := addChord (⟨j, by omega⟩ : Fin m) ⟨k, by omega⟩
    let C3 := addChord (⟨k, by omega⟩ : Fin m) ⟨m - 1, by omega⟩
    ⟨S1 ∪ S2 ∪ S3 ∪ C1 ∪ C2 ∪ C3, by
      have hc1 : ∀ e ∈ C1, e = (⟨0, by omega⟩, ⟨j, by omega⟩) := by
        intro e he; dsimp [C1, addChord] at he; split_ifs at he
        · exact Finset.mem_singleton.mp he
        · simp at he
      have hc2 : ∀ e ∈ C2, e = (⟨j, by omega⟩, ⟨k, by omega⟩) := by
        intro e he; dsimp [C2, addChord] at he; split_ifs at he
        · exact Finset.mem_singleton.mp he
        · simp at he
      have hc3 : ∀ e ∈ C3, e = (⟨k, by omega⟩, ⟨m - 1, by omega⟩) := by
        intro e he; dsimp [C3, addChord] at he; split_ifs at he
        · exact Finset.mem_singleton.mp he
        · simp at he
      have hmem_c : ∀ e ∈ S1 ∪ S2 ∪ S3 ∪ C1 ∪ C2 ∪ C3, isChord m e.1 e.2 := by
        intro e he
        simp only [Finset.mem_union] at he
        rcases he with ((((he | he) | he) | he) | he) | he
        · exact (shiftDissection_mem_bounds D1.property he).2.2.2.2
        · exact (shiftDissection_mem_bounds D2.property he).2.2.2.2
        · exact (shiftDissection_mem_bounds D3.property he).2.2.2.2
        · dsimp [C1, addChord] at he; split_ifs at he with h
          · rw [Finset.mem_singleton] at he; rw [he]; exact h
          · simp at he
        · dsimp [C2, addChord] at he; split_ifs at he with h
          · rw [Finset.mem_singleton] at he; rw [he]; exact h
          · simp at he
        · dsimp [C3, addChord] at he; split_ifs at he with h
          · rw [Finset.mem_singleton] at he; rw [he]; exact h
          · simp at he
      refine ⟨hmem_c, fun e1 he1 e2 he2 => ?_⟩
      -- Every chord lies inside one of [0,j], [j,k], [k,m-1]
      have hsub : ∀ e ∈ S1 ∪ S2 ∪ S3 ∪ C1 ∪ C2 ∪ C3,
          (e ∈ S1) ∨ (e ∈ S2) ∨ (e ∈ S3) ∨
          (e = (⟨0, by omega⟩, ⟨j, by omega⟩)) ∨
          (e = (⟨j, by omega⟩, ⟨k, by omega⟩)) ∨
          (e = (⟨k, by omega⟩, ⟨m - 1, by omega⟩)) := by
        intro e he; simp only [Finset.mem_union] at he
        rcases he with ((((h | h) | h) | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hc1 e h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hc2 e h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hc3 e h)))))
      have hsymm : ∀ a b : Fin m × Fin m, ¬ crosses a b → ¬ crosses b a := fun a b h h' =>
        h (by dsimp [crosses] at h' ⊢; omega)
      rcases hsub e1 he1 with h1 | h1 | h1 | rfl | rfl | rfl <;>
        rcases hsub e2 he2 with h2 | h2 | h2 | h2 | h2 | h2
      · exact shiftDissection_noncross_self D1.property h1 h2
      · exact shiftDissection_noncross_disjoint_range (by dsimp only; omega) D1.property D2.property h1 h2
      · exact shiftDissection_noncross_disjoint_range (by dsimp only; omega) D1.property D3.property h1 h2
      · rw [h2]; exact (shiftDissection_noncross_chord D1.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h1).1
      · rw [h2]; exact (shiftDissection_noncross_chord D1.property (Or.inl (by dsimp; omega)) h1).1
      · rw [h2]; exact (shiftDissection_noncross_chord D1.property (Or.inl (by dsimp; omega)) h1).1
      · exact hsymm _ _ (shiftDissection_noncross_disjoint_range (by dsimp only; omega) D1.property D2.property h2 h1)
      · exact shiftDissection_noncross_self D2.property h1 h2
      · exact shiftDissection_noncross_disjoint_range (by dsimp only; omega) D2.property D3.property h1 h2
      · rw [h2]; exact (shiftDissection_noncross_chord D2.property (Or.inr (Or.inl (by dsimp; omega))) h1).1
      · rw [h2]; exact (shiftDissection_noncross_chord D2.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h1).1
      · rw [h2]; exact (shiftDissection_noncross_chord D2.property (Or.inl (by dsimp; omega)) h1).1
      · exact hsymm _ _ (shiftDissection_noncross_disjoint_range (by dsimp only; omega) D1.property D3.property h2 h1)
      · exact hsymm _ _ (shiftDissection_noncross_disjoint_range (by dsimp only; omega) D2.property D3.property h2 h1)
      · exact shiftDissection_noncross_self D3.property h1 h2
      · rw [h2]; exact (shiftDissection_noncross_chord D3.property (Or.inr (Or.inl (by dsimp; omega))) h1).1
      · rw [h2]; exact (shiftDissection_noncross_chord D3.property (Or.inr (Or.inl (by dsimp; omega))) h1).1
      · rw [h2]; exact (shiftDissection_noncross_chord D3.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h1).1
      · exact (shiftDissection_noncross_chord D1.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h2).2
      · exact (shiftDissection_noncross_chord D2.property (Or.inr (Or.inl (by dsimp; omega))) h2).2
      · exact (shiftDissection_noncross_chord D3.property (Or.inr (Or.inl (by dsimp; omega))) h2).2
      · rw [h2]; dsimp [crosses]; omega
      · rw [h2]; dsimp [crosses]; omega
      · rw [h2]; dsimp [crosses]; omega
      · exact (shiftDissection_noncross_chord D1.property (Or.inl (by dsimp; omega)) h2).2
      · exact (shiftDissection_noncross_chord D2.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h2).2
      · exact (shiftDissection_noncross_chord D3.property (Or.inr (Or.inl (by dsimp; omega))) h2).2
      · rw [h2]; dsimp [crosses]; omega
      · rw [h2]; dsimp [crosses]; omega
      · rw [h2]; dsimp [crosses]; omega
      · exact (shiftDissection_noncross_chord D1.property (Or.inl (by dsimp; omega)) h2).2
      · exact (shiftDissection_noncross_chord D2.property (Or.inl (by dsimp; omega)) h2).2
      · exact (shiftDissection_noncross_chord D3.property (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)) h2).2
      · rw [h2]; dsimp [crosses]; omega
      · rw [h2]; dsimp [crosses]; omega
      · rw [h2]; dsimp [crosses]; omega⟩
  -- Adjacency helper for f2 and f3
  have hf2_adj : ∀ (x : T2),
      polyAdj (f2 x).val ⟨0, by omega⟩ ⟨x.1.val - 1, by have := (Finset.mem_Ico.mp x.1.property); omega⟩ ∧
      polyAdj (f2 x).val ⟨x.1.val - 1, by have := (Finset.mem_Ico.mp x.1.property); omega⟩ ⟨m - 1, by omega⟩ ∧
      (∀ z : Fin m, 1 ≤ z.val → z.val < x.1.val - 1 → ¬ polyAdj (f2 x).val z ⟨m - 1, by omega⟩) ∧
      (∀ z : Fin m, x.1.val - 1 < z.val → z.val ≤ m - 2 → ¬ polyAdj (f2 x).val ⟨0, by omega⟩ z) := by
    intro ⟨⟨a, ha⟩, D1, D2⟩
    have ha' := Finset.mem_Ico.mp ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases ha2 : a = 2
      · left; left; simp [ha2, Nat.mod_eq_of_lt (by omega : 1 < m)]
      · right; left
        have hch : isChord m ⟨0, by omega⟩ ⟨a - 1, by omega⟩ := ⟨by dsimp; omega, by dsimp; omega⟩
        simp only [f2, Finset.mem_union, addChord, hch, ite_true, Finset.mem_singleton]
        exact Or.inl (Or.inr trivial)
    · by_cases ham : a = m - 1
      · left; left; simp [ham, show m - 1 - 1 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      · right; left
        have hch : isChord m ⟨a - 1, by omega⟩ ⟨m - 1, by omega⟩ := ⟨by dsimp; omega, by dsimp; omega⟩
        simp only [f2, Finset.mem_union, addChord, hch, ite_true, Finset.mem_singleton]
        exact Or.inr trivial
    · intro z hz1 hzk hadj
      dsimp only at hzk
      rcases hadj with (hc | hc) | hm1 | hm1
      · rw [Nat.mod_eq_of_lt (by omega)] at hc; dsimp at hc; omega
      · dsimp at hc; rw [show m - 1 + 1 = m by omega, Nat.mod_self] at hc; omega
      · simp only [f2, Finset.mem_union] at hm1
        rcases hm1 with ((h | h) | h) | h
        · have b := shiftDissection_mem_bounds D1.property h; dsimp at b; omega
        · have b := shiftDissection_mem_bounds D2.property h; dsimp at b; omega
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp at this; omega
          · simp at h
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp at this; omega
          · simp at h
      · have := ((f2 ⟨⟨a, ha⟩, D1, D2⟩).property.1 (⟨m - 1, by omega⟩, z) hm1).1; dsimp at this; omega
    · intro z hzk hzm hadj
      dsimp only at hzk
      rcases hadj with (hc | hc) | hm1 | hm1
      · dsimp at hc; rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
      · dsimp at hc; rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
      · simp only [f2, Finset.mem_union] at hm1
        rcases hm1 with ((h | h) | h) | h
        · have b := shiftDissection_mem_bounds D1.property h; dsimp at b; omega
        · have b := shiftDissection_mem_bounds D2.property h; dsimp at b; omega
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.2; dsimp at this; omega
          · simp at h
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp at this; omega
          · simp at h
      · have := ((f2 ⟨⟨a, ha⟩, D1, D2⟩).property.1 (z, ⟨0, by omega⟩) hm1).1; dsimp at this; omega
  have hf3_adj : ∀ (x : T3),
      polyAdj (f3 x).val ⟨0, by omega⟩ ⟨x.1.val.1 - 1, by have := Finset.mem_Ico.mp ((hmem_S3 x.1.val).mp x.1.property).1; omega⟩ ∧
      polyAdj (f3 x).val ⟨x.1.val.1 + x.1.val.2 - 2, by have := Finset.mem_Ico.mp ((hmem_S3 x.1.val).mp x.1.property).1; have := Finset.mem_Ico.mp ((hmem_S3 x.1.val).mp x.1.property).2; omega⟩ ⟨m - 1, by omega⟩ ∧
      (∀ z : Fin m, x.1.val.1 - 1 < z.val → z.val ≤ m - 2 → ¬ polyAdj (f3 x).val ⟨0, by omega⟩ z) ∧
      (∀ z : Fin m, 1 ≤ z.val → z.val < x.1.val.1 + x.1.val.2 - 2 → ¬ polyAdj (f3 x).val z ⟨m - 1, by omega⟩) := by
    intro ⟨⟨⟨a, b⟩, hab⟩, D1, D2, D3⟩
    have ha' := Finset.mem_Ico.mp ((hmem_S3 (a, b)).mp hab).1
    have hb' := Finset.mem_Ico.mp ((hmem_S3 (a, b)).mp hab).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases ha2 : a = 2
      · left; left; simp [ha2, Nat.mod_eq_of_lt (by omega : 1 < m)]
      · right; left
        have hch : isChord m ⟨0, by omega⟩ ⟨a - 1, by omega⟩ := ⟨by dsimp; omega, by dsimp; omega⟩
        simp only [f3, Finset.mem_union, addChord, hch, ite_true, Finset.mem_singleton]
        exact Or.inl (Or.inl (Or.inr trivial))
    · by_cases hkm : a + b - 2 = m - 2
      · left; left; simp [hkm, show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      · right; left
        have hch : isChord m ⟨a + b - 2, by omega⟩ ⟨m - 1, by omega⟩ := ⟨by dsimp; omega, by dsimp; omega⟩
        simp only [f3, Finset.mem_union, addChord, hch, ite_true, Finset.mem_singleton]
        exact Or.inr trivial
    · intro z hzj hzm hadj
      dsimp only at hzj
      rcases hadj with (hc | hc) | hm1 | hm1
      · dsimp at hc; rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
      · dsimp at hc; rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
      · simp only [f3, Finset.mem_union] at hm1
        rcases hm1 with ((((h | h) | h) | h) | h) | h
        · have bd := shiftDissection_mem_bounds D1.property h; dsimp at bd; omega
        · have bd := shiftDissection_mem_bounds D2.property h; dsimp at bd; omega
        · have bd := shiftDissection_mem_bounds D3.property h; dsimp at bd; omega
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.2; dsimp at this; omega
          · simp at h
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp at this; omega
          · simp at h
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp at this; omega
          · simp at h
      · have := ((f3 ⟨⟨(a, b), hab⟩, D1, D2, D3⟩).property.1 (z, ⟨0, by omega⟩) hm1).1; dsimp at this; omega
    · intro z hz1 hzk hadj
      dsimp only at hzk
      rcases hadj with (hc | hc) | hm1 | hm1
      · dsimp at hc; rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
      · dsimp at hc; rw [show m - 1 + 1 = m by omega, Nat.mod_self] at hc; omega
      · simp only [f3, Finset.mem_union] at hm1
        rcases hm1 with ((((h | h) | h) | h) | h) | h
        · have bd := shiftDissection_mem_bounds D1.property h; dsimp at bd; omega
        · have bd := shiftDissection_mem_bounds D2.property h; dsimp at bd; omega
        · have bd := shiftDissection_mem_bounds D3.property h; dsimp at bd; omega
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp at this; omega
          · simp at h
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.2; dsimp at this; omega
          · simp at h
        · dsimp [addChord] at h; split_ifs at h
          · rw [Finset.mem_singleton, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp at this; omega
          · simp at h
      · have := ((f3 ⟨⟨(a, b), hab⟩, D1, D2, D3⟩).property.1 (⟨m - 1, by omega⟩, z) hm1).1; dsimp at this; omega
  -- Combine f2 and f3 into an injection Sum T2 T3 → DissectionType m
  let f : Sum T2 T3 → DissectionType m := Sum.elim f2 f3
  have hf_inj : Function.Injective f := by
    intro u v huv
    cases u with
    | inl x1 =>
      cases v with
      | inl x2 =>
        congr 1
        rcases x1 with ⟨⟨a1, ha1⟩, D1, D2⟩
        rcases x2 with ⟨⟨a2, ha2⟩, E1, E2⟩
        have ha1' := Finset.mem_Ico.mp ha1
        have ha2' := Finset.mem_Ico.mp ha2
        have h1 := hf2_adj ⟨⟨a1, ha1⟩, D1, D2⟩
        have h2 := hf2_adj ⟨⟨a2, ha2⟩, E1, E2⟩
        have hval : (f2 ⟨⟨a1, ha1⟩, D1, D2⟩).val = (f2 ⟨⟨a2, ha2⟩, E1, E2⟩).val := congrArg Subtype.val huv
        have ha_eq : a1 = a2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact h2.2.2.1 ⟨a1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval ▸ h1.2.1)
          · exact h1.2.2.1 ⟨a2 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval.symm ▸ h2.2.1)
        subst ha_eq
        have hD1 : D1 = E1 := by
          apply Subtype.ext
          apply shiftDissection_injective (m := m) 0 (by dsimp only; omega)
          ext e
          have hfilter : ∀ (X1 : DissectionType a1) (X2 : DissectionType (m + 1 - a1)),
              e ∈ shiftDissection (m := m) 0 (by omega) X1.val ↔
              e ∈ (f2 ⟨⟨a1, ha1⟩, X1, X2⟩).val ∧ e.2.val ≤ a1 - 1 ∧ ¬ (e.1.val = 0 ∧ e.2.val = a1 - 1) := by
            intro X1 X2
            constructor
            · intro he
              have bd := shiftDissection_mem_bounds X1.property he
              refine ⟨by simp only [f2, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl he)), by omega, by omega⟩
            · rintro ⟨he, hle, hne⟩
              simp only [f2, Finset.mem_union] at he
              rcases he with ((h | h) | h) | h
              · exact h
              · have bd := shiftDissection_mem_bounds X2.property h; omega
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hne; exact absurd ⟨rfl, rfl⟩ hne
                · simp at h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hle; dsimp at hle; omega
                · simp at h
          rw [hfilter D1 D2, hfilter E1 E2, hval]
        have hD2 : D2 = E2 := by
          apply Subtype.ext
          apply shiftDissection_injective (m := m) (a1 - 1) (by dsimp only; omega)
          ext e
          have hfilter : ∀ (X1 : DissectionType a1) (X2 : DissectionType (m + 1 - a1)),
              e ∈ shiftDissection (m := m) (a1 - 1) (by omega) X2.val ↔
              e ∈ (f2 ⟨⟨a1, ha1⟩, X1, X2⟩).val ∧ a1 - 1 ≤ e.1.val ∧ ¬ (e.1.val = a1 - 1 ∧ e.2.val = m - 1) := by
            intro X1 X2
            constructor
            · intro he
              have bd := shiftDissection_mem_bounds X2.property he
              refine ⟨by simp only [f2, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr he)), by omega, by omega⟩
            · rintro ⟨he, hge, hne⟩
              simp only [f2, Finset.mem_union] at he
              rcases he with ((h | h) | h) | h
              · have bd := shiftDissection_mem_bounds X1.property h; omega
              · exact h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hge; dsimp at hge; omega
                · simp at h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hne; exact absurd ⟨rfl, rfl⟩ hne
                · simp at h
          rw [hfilter D1 D2, hfilter E1 E2, hval]
        subst hD1; subst hD2; rfl
      | inr x2 =>
        exfalso
        have h1 := hf2_adj x1
        have h2 := hf3_adj x2
        have hval : (f2 x1).val = (f3 x2).val := congrArg Subtype.val huv
        have hx1 := Finset.mem_Ico.mp x1.1.property
        have hx2a := Finset.mem_Ico.mp ((hmem_S3 x2.1.val).mp x2.1.property).1
        have hx2b := Finset.mem_Ico.mp ((hmem_S3 x2.1.val).mp x2.1.property).2
        by_cases hcmp : x1.1.val - 1 ≤ x2.1.val.1 - 1
        · exact h2.2.2.2 ⟨x1.1.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval ▸ h1.2.1)
        · exact h2.2.2.1 ⟨x1.1.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval ▸ h1.1)
    | inr x1 =>
      cases v with
      | inl x2 =>
        exfalso
        have h1 := hf3_adj x1
        have h2 := hf2_adj x2
        have hval : (f3 x1).val = (f2 x2).val := congrArg Subtype.val huv
        have hx2 := Finset.mem_Ico.mp x2.1.property
        have hx1a := Finset.mem_Ico.mp ((hmem_S3 x1.1.val).mp x1.1.property).1
        have hx1b := Finset.mem_Ico.mp ((hmem_S3 x1.1.val).mp x1.1.property).2
        by_cases hcmp : x2.1.val - 1 ≤ x1.1.val.1 - 1
        · exact h1.2.2.2 ⟨x2.1.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval.symm ▸ h2.2.1)
        · exact h1.2.2.1 ⟨x2.1.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval.symm ▸ h2.1)
      | inr x2 =>
        congr 1
        rcases x1 with ⟨⟨⟨a1, b1⟩, hab1⟩, D1, D2, D3⟩
        rcases x2 with ⟨⟨⟨a2, b2⟩, hab2⟩, E1, E2, E3⟩
        have ha1' := Finset.mem_Ico.mp ((hmem_S3 (a1, b1)).mp hab1).1
        have hb1' := Finset.mem_Ico.mp ((hmem_S3 (a1, b1)).mp hab1).2
        have ha2' := Finset.mem_Ico.mp ((hmem_S3 (a2, b2)).mp hab2).1
        have hb2' := Finset.mem_Ico.mp ((hmem_S3 (a2, b2)).mp hab2).2
        have h1 := hf3_adj ⟨⟨(a1, b1), hab1⟩, D1, D2, D3⟩
        have h2 := hf3_adj ⟨⟨(a2, b2), hab2⟩, E1, E2, E3⟩
        have hval : (f3 ⟨⟨(a1, b1), hab1⟩, D1, D2, D3⟩).val =
            (f3 ⟨⟨(a2, b2), hab2⟩, E1, E2, E3⟩).val := congrArg Subtype.val huv
        have ha_eq : a1 = a2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact h1.2.2.1 ⟨a2 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval.symm ▸ h2.1)
          · exact h2.2.2.1 ⟨a1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval ▸ h1.1)
        subst ha_eq
        have hb_eq : b1 = b2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact h2.2.2.2 ⟨a1 + b1 - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval ▸ h1.2.1)
          · exact h1.2.2.2 ⟨a1 + b2 - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hval.symm ▸ h2.2.1)
        subst hb_eq
        have hD1 : D1 = E1 := by
          apply Subtype.ext
          apply shiftDissection_injective (m := m) 0 (by dsimp only; omega)
          ext e
          have hfilter : ∀ (X1 : DissectionType a1) (X2 : DissectionType b1) (X3 : DissectionType (m + 2 - a1 - b1)),
              e ∈ shiftDissection (m := m) 0 (by omega) X1.val ↔
              e ∈ (f3 ⟨⟨(a1, b1), hab1⟩, X1, X2, X3⟩).val ∧ e.2.val ≤ a1 - 1 ∧ ¬ (e.1.val = 0 ∧ e.2.val = a1 - 1) := by
            intro X1 X2 X3
            constructor
            · intro he
              have bd := shiftDissection_mem_bounds X1.property he
              refine ⟨by simp only [f3, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he)))), by omega, by omega⟩
            · rintro ⟨he, hle, hne⟩
              simp only [f3, Finset.mem_union] at he
              rcases he with ((((h | h) | h) | h) | h) | h
              · exact h
              · have bd := shiftDissection_mem_bounds X2.property h; omega
              · have bd := shiftDissection_mem_bounds X3.property h; omega
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hne; exact absurd ⟨rfl, rfl⟩ hne
                · simp at h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hle; dsimp at hle; omega
                · simp at h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hle; dsimp at hle; omega
                · simp at h
          rw [hfilter D1 D2 D3, hfilter E1 E2 E3, hval]
        have hD2 : D2 = E2 := by
          apply Subtype.ext
          apply shiftDissection_injective (m := m) (a1 - 1) (by dsimp only; omega)
          ext e
          have hfilter : ∀ (X1 : DissectionType a1) (X2 : DissectionType b1) (X3 : DissectionType (m + 2 - a1 - b1)),
              e ∈ shiftDissection (m := m) (a1 - 1) (by omega) X2.val ↔
              e ∈ (f3 ⟨⟨(a1, b1), hab1⟩, X1, X2, X3⟩).val ∧ a1 - 1 ≤ e.1.val ∧ e.2.val ≤ a1 + b1 - 2 ∧
                ¬ (e.1.val = a1 - 1 ∧ e.2.val = a1 + b1 - 2) := by
            intro X1 X2 X3
            constructor
            · intro he
              have bd := shiftDissection_mem_bounds X2.property he
              refine ⟨by simp only [f3, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he)))), by omega, by omega, by omega⟩
            · rintro ⟨he, hge, hle, hne⟩
              simp only [f3, Finset.mem_union] at he
              rcases he with ((((h | h) | h) | h) | h) | h
              · have bd := shiftDissection_mem_bounds X1.property h; omega
              · exact h
              · have bd := shiftDissection_mem_bounds X3.property h; omega
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hge; dsimp at hge; omega
                · simp at h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hne; exact absurd ⟨rfl, rfl⟩ hne
                · simp at h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hle; dsimp at hle; omega
                · simp at h
          rw [hfilter D1 D2 D3, hfilter E1 E2 E3, hval]
        have hD3 : D3 = E3 := by
          apply Subtype.ext
          apply shiftDissection_injective (m := m) (a1 + b1 - 2) (by dsimp only; omega)
          ext e
          have hfilter : ∀ (X1 : DissectionType a1) (X2 : DissectionType b1) (X3 : DissectionType (m + 2 - a1 - b1)),
              e ∈ shiftDissection (m := m) (a1 + b1 - 2) (by omega) X3.val ↔
              e ∈ (f3 ⟨⟨(a1, b1), hab1⟩, X1, X2, X3⟩).val ∧ a1 + b1 - 2 ≤ e.1.val ∧
                ¬ (e.1.val = a1 + b1 - 2 ∧ e.2.val = m - 1) := by
            intro X1 X2 X3
            constructor
            · intro he
              have bd := shiftDissection_mem_bounds X3.property he
              refine ⟨by simp only [f3, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr he))), by omega, by omega⟩
            · rintro ⟨he, hge, hne⟩
              simp only [f3, Finset.mem_union] at he
              rcases he with ((((h | h) | h) | h) | h) | h
              · have bd := shiftDissection_mem_bounds X1.property h; omega
              · have bd := shiftDissection_mem_bounds X2.property h; omega
              · exact h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hge; dsimp at hge; omega
                · simp at h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hge; dsimp at hge; omega
                · simp at h
              · dsimp [addChord] at h; split_ifs at h
                · rw [Finset.mem_singleton] at h; rw [h] at hne; exact absurd ⟨rfl, rfl⟩ hne
                · simp at h
          rw [hfilter D1 D2 D3, hfilter E1 E2 E3, hval]
        subst hD1; subst hD2; subst hD3; rfl
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_sum, hcard2, hcard3] at hle
  exact hle

/-! ### Part 4c: Growth Lower Bound for m ≥ 9 -/

def dissectLB : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 10
  | 6 => 38
  | 7 => 154
  | 8 => 654
  | 9 => 2871
  | n + 10 => 2 * dissectLB (n + 9) + 5 * dissectLB (n + 8) + 12 * dissectLB (n + 7) + 41 * dissectLB (n + 6)

set_option maxHeartbeats 600000 in
lemma dissectCount_rec_linear (m : ℕ) (hm : 10 ≤ m)
    (h2 : 1 ≤ dissectCount 2) (h3 : 1 ≤ dissectCount 3)
    (h4 : 3 ≤ dissectCount 4) (h5 : 10 ≤ dissectCount 5) :
    2 * dissectCount (m - 1) + 5 * dissectCount (m - 2) +
    12 * dissectCount (m - 3) + 41 * dissectCount (m - 4) ≤ dissectCount m := by
  have hrec := dissectCount_rec m (by omega)
  -- Pull out 8 distinct terms from the 2-way sum (a ∈ {2, 3, 4, 5, m-4, m-3, m-2, m-1})
  have hsub2 : ({2, 3, 4, 5, m - 4, m - 3, m - 2, m - 1} : Finset ℕ) ⊆ Finset.Ico 2 m := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_Ico]; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hsum2 : 2 * dissectCount (m - 1) + 2 * dissectCount (m - 2) +
      6 * dissectCount (m - 3) + 20 * dissectCount (m - 4) ≤
      ∑ a ∈ Finset.Ico 2 m, dissectCount a * dissectCount (m + 1 - a) := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun a => dissectCount a * dissectCount (m + 1 - a)) hsub2
    repeat rw [Finset.sum_insert (by simp; omega)] at h1
    rw [Finset.sum_singleton] at h1
    have eq1 : m + 1 - 2 = m - 1 := by omega
    have eq2 : m + 1 - 3 = m - 2 := by omega
    have eq3 : m + 1 - 4 = m - 3 := by omega
    have eq4 : m + 1 - 5 = m - 4 := by omega
    have eq5 : m + 1 - (m - 4) = 5 := by omega
    have eq6 : m + 1 - (m - 3) = 4 := by omega
    have eq7 : m + 1 - (m - 2) = 3 := by omega
    have eq8 : m + 1 - (m - 1) = 2 := by omega
    rw [eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8] at h1
    nlinarith
  -- Pull out terms from the 3-way sum: a ∈ {2, 3, 4, m - 4, m - 3, m - 2}
  have ha2 : 2 * dissectCount (m - 2) + 2 * dissectCount (m - 3) + 6 * dissectCount (m - 4) ≤
      ∑ b ∈ Finset.Ico 2 (m + 1 - 2), dissectCount 2 * dissectCount b * dissectCount (m + 2 - 2 - b) := by
    have hs : ({2, 3, 4, m - 4, m - 3, m - 2} : Finset ℕ) ⊆ Finset.Ico 2 (m + 1 - 2) := by
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [Finset.mem_Ico]; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h := Finset.sum_le_sum_of_subset
      (f := fun b => dissectCount 2 * dissectCount b * dissectCount (m + 2 - 2 - b)) hs
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton] at h
    rw [show m + 2 - 2 - 2 = m - 2 by omega, show m + 2 - 2 - 3 = m - 3 by omega,
        show m + 2 - 2 - 4 = m - 4 by omega, show m + 2 - 2 - (m - 4) = 4 by omega,
        show m + 2 - 2 - (m - 3) = 3 by omega, show m + 2 - 2 - (m - 2) = 2 by omega] at h
    rw [dissectCount_two] at h ⊢
    nlinarith
  have ha3 : 2 * dissectCount (m - 3) + 2 * dissectCount (m - 4) ≤
      ∑ b ∈ Finset.Ico 2 (m + 1 - 3), dissectCount 3 * dissectCount b * dissectCount (m + 2 - 3 - b) := by
    have hs : ({2, 3, m - 4, m - 3} : Finset ℕ) ⊆ Finset.Ico 2 (m + 1 - 3) := by
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [Finset.mem_Ico]; rcases hb with rfl | rfl | rfl | rfl <;> omega
    have h := Finset.sum_le_sum_of_subset
      (f := fun b => dissectCount 3 * dissectCount b * dissectCount (m + 2 - 3 - b)) hs
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton] at h
    rw [show m + 2 - 3 - 2 = m - 3 by omega, show m + 2 - 3 - 3 = m - 4 by omega,
        show m + 2 - 3 - (m - 4) = 3 by omega, show m + 2 - 3 - (m - 3) = 2 by omega,
        dissectCount_two] at h
    have h33 : 1 ≤ dissectCount 3 * dissectCount 3 := by nlinarith
    have ht1 : dissectCount (m - 4) ≤ dissectCount 3 * dissectCount 3 * dissectCount (m - 4) := by nlinarith
    have ht2 : dissectCount (m - 4) ≤ dissectCount 3 * dissectCount (m - 4) * dissectCount 3 := by
      have : dissectCount 3 * dissectCount (m - 4) * dissectCount 3 =
          (dissectCount 3 * dissectCount 3) * dissectCount (m - 4) := by ring
      nlinarith
    nlinarith
  have ha4 : 6 * dissectCount (m - 4) ≤
      ∑ b ∈ Finset.Ico 2 (m + 1 - 4), dissectCount 4 * dissectCount b * dissectCount (m + 2 - 4 - b) := by
    have hs : ({2, m - 4} : Finset ℕ) ⊆ Finset.Ico 2 (m + 1 - 4) := by
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [Finset.mem_Ico]; rcases hb with rfl | rfl <;> omega
    have h := Finset.sum_le_sum_of_subset
      (f := fun b => dissectCount 4 * dissectCount b * dissectCount (m + 2 - 4 - b)) hs
    rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at h
    rw [show m + 2 - 4 - 2 = m - 4 by omega, show m + 2 - 4 - (m - 4) = 2 by omega,
        dissectCount_two] at h
    nlinarith
  have ham4 : 7 * dissectCount (m - 4) ≤
      ∑ b ∈ Finset.Ico 2 (m + 1 - (m - 4)), dissectCount (m - 4) * dissectCount b * dissectCount (m + 2 - (m - 4) - b) := by
    have hs : ({2, 3, 4} : Finset ℕ) ⊆ Finset.Ico 2 (m + 1 - (m - 4)) := by
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [Finset.mem_Ico]; rcases hb with rfl | rfl | rfl <;> omega
    have h := Finset.sum_le_sum_of_subset
      (f := fun b => dissectCount (m - 4) * dissectCount b * dissectCount (m + 2 - (m - 4) - b)) hs
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h
    rw [show m + 2 - (m - 4) - 2 = 4 by omega, show m + 2 - (m - 4) - 3 = 3 by omega,
        show m + 2 - (m - 4) - 4 = 2 by omega, dissectCount_two] at h
    have h33 : 1 ≤ dissectCount 3 * dissectCount 3 := by nlinarith
    have ht : dissectCount (m - 4) ≤ dissectCount (m - 4) * dissectCount 3 * dissectCount 3 := by
      have : dissectCount (m - 4) * dissectCount 3 * dissectCount 3 =
          dissectCount (m - 4) * (dissectCount 3 * dissectCount 3) := by ring
      nlinarith
    nlinarith
  have ham3 : 2 * dissectCount (m - 3) ≤
      ∑ b ∈ Finset.Ico 2 (m + 1 - (m - 3)), dissectCount (m - 3) * dissectCount b * dissectCount (m + 2 - (m - 3) - b) := by
    have hs : ({2, 3} : Finset ℕ) ⊆ Finset.Ico 2 (m + 1 - (m - 3)) := by
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [Finset.mem_Ico]; rcases hb with rfl | rfl <;> omega
    have h := Finset.sum_le_sum_of_subset
      (f := fun b => dissectCount (m - 3) * dissectCount b * dissectCount (m + 2 - (m - 3) - b)) hs
    rw [Finset.sum_insert (by simp), Finset.sum_singleton] at h
    rw [show m + 2 - (m - 3) - 2 = 3 by omega, show m + 2 - (m - 3) - 3 = 2 by omega,
        dissectCount_two] at h
    nlinarith
  have ham2 : dissectCount (m - 2) ≤
      ∑ b ∈ Finset.Ico 2 (m + 1 - (m - 2)), dissectCount (m - 2) * dissectCount b * dissectCount (m + 2 - (m - 2) - b) := by
    have hs : ({2} : Finset ℕ) ⊆ Finset.Ico 2 (m + 1 - (m - 2)) := by
      intro b hb; rw [Finset.mem_singleton] at hb; subst hb; rw [Finset.mem_Ico]; omega
    have h := Finset.sum_le_sum_of_subset
      (f := fun b => dissectCount (m - 2) * dissectCount b * dissectCount (m + 2 - (m - 2) - b)) hs
    rw [Finset.sum_singleton, show m + 2 - (m - 2) - 2 = 2 by omega, dissectCount_two] at h
    nlinarith
  have hsub3a : ({2, 3, 4, m - 4, m - 3, m - 2} : Finset ℕ) ⊆ Finset.Ico 2 (m - 1) := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_Ico]; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h1 := Finset.sum_le_sum_of_subset
    (f := fun a => ∑ b ∈ Finset.Ico 2 (m + 1 - a),
      dissectCount a * dissectCount b * dissectCount (m + 2 - a - b)) hsub3a
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton] at h1
  omega

lemma dissectLB_le_dissectCount (m : ℕ) : dissectLB m ≤ dissectCount m := by
  have h2 : 1 ≤ dissectCount 2 := by rw [dissectCount_two]
  have h3 : 1 ≤ dissectCount 3 := by
    have hrec := dissectCount_rec 3 (by decide)
    have h2' : Finset.Ico 2 3 = {2} := by ext x; simp
    have h3' : Finset.Ico 2 (3 - 1) = ∅ := by ext x; simp
    rw [h2', h3', Finset.sum_singleton, Finset.sum_empty] at hrec
    norm_num at hrec
    nlinarith
  have hrec_lb : ∀ n : ℕ, 3 ≤ n → (∀ k < n, dissectLB k ≤ dissectCount k) →
      (∑ a ∈ Finset.Ico 2 n, dissectLB a * dissectLB (n + 1 - a)) +
      (∑ a ∈ Finset.Ico 2 (n - 1), ∑ b ∈ Finset.Ico 2 (n + 1 - a),
        dissectLB a * dissectLB b * dissectLB (n + 2 - a - b)) ≤ dissectCount n := by
    intro n hn ih
    refine le_trans ?_ (dissectCount_rec n hn)
    refine Nat.add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_Ico.mp ha
      exact Nat.mul_le_mul (ih a (by omega)) (ih (n + 1 - a) (by omega))
    · refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
      have ha' := Finset.mem_Ico.mp ha
      have hb' := Finset.mem_Ico.mp hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (ih a (by omega)) (ih b (by omega)))
        (ih (n + 2 - a - b) (by omega))
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [dissectLB]
    | 1 => simp [dissectLB]
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact le_trans (by decide : dissectLB 4 ≤ _) (hrec_lb 4 (by omega) ih)
    | 5 => exact le_trans (by decide : dissectLB 5 ≤ _) (hrec_lb 5 (by omega) ih)
    | 6 => exact le_trans (by decide : dissectLB 6 ≤ _) (hrec_lb 6 (by omega) ih)
    | 7 => exact le_trans (by decide : dissectLB 7 ≤ _) (hrec_lb 7 (by omega) ih)
    | 8 => exact le_trans (by decide : dissectLB 8 ≤ _) (hrec_lb 8 (by omega) ih)
    | 9 => exact le_trans (by decide : dissectLB 9 ≤ _) (hrec_lb 9 (by omega) ih)
    | k + 10 =>
      have h4 : 3 ≤ dissectCount 4 := ih 4 (by omega)
      have h5 : 10 ≤ dissectCount 5 := ih 5 (by omega)
      have hlin := dissectCount_rec_linear (k + 10) (by omega) h2 h3 h4 h5
      have i1 := ih (k + 9) (by omega)
      have i2 := ih (k + 8) (by omega)
      have i3 := ih (k + 7) (by omega)
      have i4 := ih (k + 6) (by omega)
      simp only [dissectLB] at ⊢
      have e1 : k + 10 - 1 = k + 9 := by omega
      have e2 : k + 10 - 2 = k + 8 := by omega
      have e3 : k + 10 - 3 = k + 7 := by omega
      have e4 : k + 10 - 4 = k + 6 := by omega
      rw [e1, e2, e3, e4] at hlin
      omega

lemma dissectLB_growth (m : ℕ) (hm : 9 ≤ m) :
    21 * dissectLB m ≤ 5 * dissectLB (m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 9 => decide
    | 10 => decide
    | 11 => decide
    | 12 => decide
    | k + 13 =>
      have h1 := ih (k + 12) (by omega) (by omega)
      have h2 := ih (k + 11) (by omega) (by omega)
      have h3 := ih (k + 10) (by omega) (by omega)
      have h4 := ih (k + 9) (by omega) (by omega)
      rw [show k + 12 + 1 = k + 13 by omega] at h1
      rw [show k + 11 + 1 = k + 12 by omega] at h2
      rw [show k + 10 + 1 = k + 11 by omega] at h3
      rw [show k + 9 + 1 = k + 10 by omega] at h4
      have hdef1 : dissectLB (k + 14) = 2 * dissectLB (k + 13) + 5 * dissectLB (k + 12) +
          12 * dissectLB (k + 11) + 41 * dissectLB (k + 10) := rfl
      have hdef2 : dissectLB (k + 13) = 2 * dissectLB (k + 12) + 5 * dissectLB (k + 11) +
          12 * dissectLB (k + 10) + 41 * dissectLB (k + 9) := rfl
      rw [show k + 13 + 1 = k + 14 by omega, hdef1, hdef2]
      omega

lemma catalan_mul_succ (k : ℕ) : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom k
  have h2 := succ_mul_catalan_eq_centralBinom (k + 1)
  have hcb := Nat.succ_mul_centralBinom_succ k
  have hpos : 0 < k + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (k + 1).centralBinom := by rw [h2]
    _ = 2 * (2 * k + 1) * k.centralBinom := by linarith [hcb]
    _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [h1]
    _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring

lemma catalan_succ_le_four_mul (k : ℕ) : catalan (k + 1) ≤ 4 * catalan k := by
  have h := catalan_mul_succ k
  nlinarith

lemma catalan_step {k c1 c2 : ℕ} (h1 : catalan k = c1)
    (h2 : (k + 2) * c2 = 2 * (2 * k + 1) * c1) : catalan (k + 1) = c2 := by
  have h := catalan_mul_succ k
  rw [h1] at h
  have hpos : 0 < k + 2 := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos (h.trans h2.symm)

lemma dissectLB_beats_catalan_small (k : ℕ) (hk1 : 9 ≤ k) (hk2 : k ≤ 20) :
    2 * k * catalan (k - 2) + 6 * k * (k + 1) + 3 ≤ 3 * dissectLB k := by
  have hc0 : catalan 0 = 1 := catalan_zero
  have hc1 : catalan 1 = 1 := catalan_step hc0 (by decide)
  have hc2 : catalan 2 = 2 := catalan_step hc1 (by decide)
  have hc3 : catalan 3 = 5 := catalan_step hc2 (by decide)
  have hc4 : catalan 4 = 14 := catalan_step hc3 (by decide)
  have hc5 : catalan 5 = 42 := catalan_step hc4 (by decide)
  have hc6 : catalan 6 = 132 := catalan_step hc5 (by decide)
  have hc7 : catalan 7 = 429 := catalan_step hc6 (by decide)
  have hc8 : catalan 8 = 1430 := catalan_step hc7 (by decide)
  have hc9 : catalan 9 = 4862 := catalan_step hc8 (by decide)
  have hc10 : catalan 10 = 16796 := catalan_step hc9 (by decide)
  have hc11 : catalan 11 = 58786 := catalan_step hc10 (by decide)
  have hc12 : catalan 12 = 208012 := catalan_step hc11 (by decide)
  have hc13 : catalan 13 = 742900 := catalan_step hc12 (by decide)
  have hc14 : catalan 14 = 2674440 := catalan_step hc13 (by decide)
  have hc15 : catalan 15 = 9694845 := catalan_step hc14 (by decide)
  have hc16 : catalan 16 = 35357670 := catalan_step hc15 (by decide)
  have hc17 : catalan 17 = 129644790 := catalan_step hc16 (by decide)
  have hc18 : catalan 18 = 477638700 := catalan_step hc17 (by decide)
  interval_cases k <;>
    simp only [hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18] <;> decide

lemma dissectLB_beats_catalan (m : ℕ) (hm : 9 ≤ m) :
    2 * m * catalan (m - 2) ≤ 3 * (dissectLB m - 2 * m * (m + 1) - 1) := by
  have hge_quad : ∀ k : ℕ, 9 ≤ k → 2 * k * (k + 1) + 1 ≤ dissectLB k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hg := dissectLB_growth k hk
      nlinarith
  have hge20 : ∀ k : ℕ, 20 ≤ k →
      2 * k * catalan (k - 2) + 6 * k * (k + 1) + 3 ≤ 3 * dissectLB k := by
    intro k hk20
    induction k, hk20 using Nat.le_induction with
    | base => exact dissectLB_beats_catalan_small 20 (by omega) (by omega)
    | succ k hk20 ih =>
      have hg := dissectLB_growth k (by omega)
      have hcat := catalan_succ_le_four_mul (k - 2)
      rw [show k + 1 - 2 = k - 2 + 1 by omega]
      have h1 : 21 * (2 * k * catalan (k - 2) + 6 * k * (k + 1) + 3) ≤ 5 * (3 * dissectLB (k + 1)) := by
        nlinarith
      have h2 : 5 * (2 * (k + 1) * catalan (k - 2 + 1) + 6 * (k + 1) * (k + 1 + 1) + 3) ≤
          21 * (2 * k * catalan (k - 2) + 6 * k * (k + 1) + 3) := by
        nlinarith
      nlinarith
  have h1 : 2 * m * catalan (m - 2) + 6 * m * (m + 1) + 3 ≤ 3 * dissectLB m := by
    by_cases hle20 : m ≤ 20
    · exact dissectLB_beats_catalan_small m hm hle20
    · exact hge20 m (by omega)
  have h2 := hge_quad m hm
  have h3 : 6 * m * (m + 1) = 3 * (2 * m * (m + 1)) := by ring
  have h4 : 3 * (dissectLB m - 2 * m * (m + 1) - 1) + 6 * m * (m + 1) + 3 = 3 * dissectLB m := by
    omega
  omega

/-! ### Part 5: Computable Dissection Generator for n = 8 (m = 7) and n = 9 (m = 8) -/

def allChordsList (m : ℕ) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).filter
    (fun e => decide (isChord m e.1 e.2))

def genDissections {m : ℕ} :
    List (Fin m × Fin m) → List (Fin m × Fin m) → List (List (Fin m × Fin m))
  | [], acc => [acc]
  | e :: rest, acc =>
    let without := genDissections rest acc
    if acc.all (fun c => !decide (crosses e c)) then
      without ++ genDissections rest (e :: acc)
    else without

lemma genDissections_mem_subset {m : ℕ} (cs acc : List (Fin m × Fin m)) :
    ∀ L ∈ genDissections cs acc,
      (∀ x ∈ acc, x ∈ L) ∧ (∀ x ∈ L, x ∈ cs ∨ x ∈ acc) := by
  induction cs generalizing acc with
  | nil =>
    intro L hL
    simp only [genDissections, List.mem_singleton] at hL
    subst hL
    exact ⟨fun _ hx => hx, fun _ hx => Or.inr hx⟩
  | cons e rest ih =>
    intro L hL
    dsimp [genDissections] at hL
    split_ifs at hL with hok
    · rw [List.mem_append] at hL
      rcases hL with h1 | h2
      · obtain ⟨ha, hb⟩ := ih acc L h1
        exact ⟨ha, fun x hx => (hb x hx).imp (fun h => List.mem_cons_of_mem e h) id⟩
      · obtain ⟨ha, hb⟩ := ih (e :: acc) L h2
        refine ⟨fun x hx => ha x (List.mem_cons_of_mem e hx), fun x hx => ?_⟩
        rcases hb x hx with h | h
        · exact Or.inl (List.mem_cons_of_mem e h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl List.mem_cons_self
          · exact Or.inr h'
    · obtain ⟨ha, hb⟩ := ih acc L hL
      exact ⟨ha, fun x hx => (hb x hx).imp (fun h => List.mem_cons_of_mem e h) id⟩

lemma genDissections_valid_nodup {m : ℕ} (cs acc : List (Fin m × Fin m))
    (hcs_nd : cs.Nodup) (hdisj : ∀ e ∈ cs, e ∉ acc)
    (hcs_ch : ∀ e ∈ cs, isChord m e.1 e.2)
    (hacc_nd : acc.Nodup) (hacc_dis : IsDissection m acc.toFinset) :
    (∀ L ∈ genDissections cs acc, L.Nodup ∧ IsDissection m L.toFinset) ∧
    ((genDissections cs acc).map List.toFinset).Nodup := by
  induction cs generalizing acc with
  | nil =>
    simp [genDissections, hacc_nd, hacc_dis]
  | cons e rest ih =>
    rw [List.nodup_cons] at hcs_nd
    have he_not_acc : e ∉ acc := hdisj e List.mem_cons_self
    have hrest_disj : ∀ x ∈ rest, x ∉ acc := fun x hx => hdisj x (List.mem_cons_of_mem e hx)
    have hrest_ch : ∀ x ∈ rest, isChord m x.1 x.2 := fun x hx => hcs_ch x (List.mem_cons_of_mem e hx)
    obtain ⟨ih1_v, ih1_nd⟩ := ih acc hcs_nd.2 hrest_disj hrest_ch hacc_nd hacc_dis
    dsimp [genDissections]
    split_ifs with hok
    · have he_ch : isChord m e.1 e.2 := hcs_ch e List.mem_cons_self
      have hacc_dis' : IsDissection m (e :: acc).toFinset := by
        refine ⟨fun x hx => ?_, fun x1 hx1 x2 hx2 => ?_⟩
        · rw [List.mem_toFinset, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact he_ch
          · exact hacc_dis.1 x (List.mem_toFinset.mpr hx)
        · rw [List.mem_toFinset, List.mem_cons] at hx1 hx2
          have hno : ∀ c ∈ acc, ¬ crosses e c := by
            intro c hc
            have h1 := List.all_eq_true.mp hok c hc
            simpa using h1
          rcases hx1 with rfl | h1 <;> rcases hx2 with rfl | h2
          · dsimp [crosses]; omega
          · exact hno x2 h2
          · intro hcr; exact hno x1 h1 (by dsimp [crosses] at hcr ⊢; omega)
          · exact hacc_dis.2 x1 (List.mem_toFinset.mpr h1) x2 (List.mem_toFinset.mpr h2)
      have hrest_disj' : ∀ x ∈ rest, x ∉ e :: acc := by
        intro x hx hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hcs_nd.1 hx
        · exact hrest_disj x hx hm'
      obtain ⟨ih2_v, ih2_nd⟩ := ih (e :: acc) hcs_nd.2 hrest_disj' hrest_ch
        (List.nodup_cons.mpr ⟨he_not_acc, hacc_nd⟩) hacc_dis'
      constructor
      · intro L hL
        rw [List.mem_append] at hL
        rcases hL with h1 | h2
        · exact ih1_v L h1
        · exact ih2_v L h2
      · rw [List.map_append, List.nodup_append]
        refine ⟨ih1_nd, ih2_nd, fun S1 hS1 S2 hS2 heq => ?_⟩
        rw [List.mem_map] at hS1 hS2
        obtain ⟨L1, hL1, rfl⟩ := hS1
        obtain ⟨L2, hL2, rfl⟩ := hS2
        have he_in_L2 : e ∈ L2 := (genDissections_mem_subset rest (e :: acc) L2 hL2).1 e List.mem_cons_self
        have he_in_L1 : e ∈ L1 := by
          rw [← List.mem_toFinset, heq, List.mem_toFinset]; exact he_in_L2
        rcases (genDissections_mem_subset rest acc L1 hL1).2 e he_in_L1 with h | h
        · exact hcs_nd.1 h
        · exact he_not_acc h
    · exact ⟨ih1_v, ih1_nd⟩

lemma allChordsList_props (m : ℕ) :
    (allChordsList m).Nodup ∧ ∀ e ∈ allChordsList m, isChord m e.1 e.2 := by
  constructor
  · apply List.Nodup.filter
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange m).map (fun j1 j2 h => (Prod.mk.inj h).2), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt x hx1 hx2
    rw [List.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    have := (Prod.mk.inj h).1
    simp [List.getElem_finRange, Fin.ext_iff] at this
    omega
  · intro e he
    simp only [allChordsList, List.mem_filter, decide_eq_true_eq] at he
    exact he.2

lemma genDissections_length_le (m : ℕ) :
    (genDissections (allChordsList m) []).length ≤ dissectCount m := by
  have ⟨hnd, hch⟩ := allChordsList_props m
  have ⟨hval, hmap_nd⟩ := genDissections_valid_nodup (allChordsList m) [] hnd
    (by simp) hch List.nodup_nil ⟨by simp, by simp⟩
  set Ls := genDissections (allChordsList m) []
  have h1 : (Ls.map List.toFinset).toFinset.card = Ls.length := by
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
  rw [← h1]
  unfold dissectCount
  have hinj : Function.Injective
      (fun x : {S // S ∈ (Ls.map List.toFinset).toFinset} =>
        (⟨x.1, by
          have hx := x.2
          rw [List.mem_toFinset, List.mem_map] at hx
          obtain ⟨L, hL, hLx⟩ := hx
          rw [← hLx]
          exact (hval L hL).2⟩ : DissectionType m)) := by
    intro a b h
    exact Subtype.ext (Subtype.mk.inj h)
  have hle := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_coe] at hle

set_option maxRecDepth 8192 in
lemma dissectCount_eight_ge : 903 ≤ dissectCount 8 := by
  have hlen : (genDissections (allChordsList 8) []).length = 903 := by decide
  have hle := genDissections_length_le 8
  omega

def goodPairCheck7 (L : List (Fin 7 × Fin 7)) (b : Option (Fin 7)) : Bool :=
  (match b with
   | none => true
   | some v => L.any (fun e => decide (e.1 = v ∨ e.2 = v))) &&
  (List.finRange 7).all (fun u =>
    decide (2 + (L.filter (fun e => decide (e.1 = u ∨ e.2 = u))).length +
      (if b == some u then 0 else 1) < (if b.isNone then 7 else 6)))

def goodPairs7 : List (List (Fin 7 × Fin 7) × Option (Fin 7)) :=
  (genDissections (allChordsList 7) []).flatMap fun L =>
    ((none :: (List.finRange 7).map some).filter (goodPairCheck7 L)).map fun b => (L, b)

set_option maxRecDepth 8192 in
lemma goodPairs7_len : 588 ≤ goodPairs7.length := by decide

set_option maxRecDepth 8192 in
open Classical in
lemma goodPair_card_seven_ge :
    588 ≤ Fintype.card {p : Finset (Fin 7 × Fin 7) × Option (Fin 7) // isGoodPair 7 (by decide) p} := by
  have ⟨hnd, hch⟩ := allChordsList_props 7
  have ⟨hval, hmap_nd⟩ := genDissections_valid_nodup (allChordsList 7) [] hnd
    (by simp) hch List.nodup_nil ⟨by simp, by simp⟩
  have hsound : ∀ L ∈ genDissections (allChordsList 7) [], ∀ b : Option (Fin 7),
      goodPairCheck7 L b = true → isGoodPair 7 (by decide) (L.toFinset, b) := by
    intro L hL b hchk
    obtain ⟨hLnd, hLdis⟩ := hval L hL
    simp only [goodPairCheck7, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    refine ⟨hLdis, ?_, ?_⟩
    · intro v hv
      subst hv
      have h1 := List.any_eq_true.mp hchk.1
      obtain ⟨e, he, hev⟩ := h1
      simp only [decide_eq_true_eq] at hev
      rcases hev with rfl | rfl
      · exact ⟨e.2, Or.inl (List.mem_toFinset.mpr he)⟩
      · exact ⟨e.1, Or.inr (List.mem_toFinset.mpr he)⟩
    · intro u
      have hu := hchk.2 u (List.mem_finRange u)
      have hcd : chordDeg L.toFinset u = (L.filter (fun e => decide (e.1 = u ∨ e.2 = u))).length := by
        unfold chordDeg
        have hfeq : L.toFinset.filter (fun e => e.1 = u ∨ e.2 = u) =
            (L.filter (fun e => decide (e.1 = u ∨ e.2 = u))).toFinset := by
          ext e; simp [List.mem_toFinset]
        rw [hfeq, List.toFinset_card_of_nodup (hLnd.filter _)]
      have hdeg_le : (apexGraph 7 (by decide) L.toFinset hLdis.1 (apexAdjSet b)).degree ⟨u.val, by omega⟩ ≤
          2 + chordDeg L.toFinset u + (if b == some u then 0 else 1) := by
        rw [SimpleGraph.degree]
        set n1 : Fin 8 := ⟨(u.val + 1) % 7, by have := Nat.mod_lt (u.val + 1) (by decide : 0 < 7); omega⟩
        set n2 : Fin 8 := ⟨(u.val + 7 - 1) % 7, by have := Nat.mod_lt (u.val + 7 - 1) (by decide : 0 < 7); omega⟩
        set C : Finset (Fin 8) := {n1, n2}
        set E : Finset (Fin 8) :=
          (L.toFinset.filter (fun e => e.1 = u ∨ e.2 = u)).image
            (fun e => if e.1 = u then ⟨e.2.val, by omega⟩ else ⟨e.1.val, by omega⟩)
        set Ap : Finset (Fin 8) := if b == some u then ∅ else {apexV 7}
        have hsub : (apexGraph 7 (by decide) L.toFinset hLdis.1 (apexAdjSet b)).neighborFinset ⟨u.val, by omega⟩ ⊆
            C ∪ E ∪ Ap := by
          intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          by_cases hv_lt : v.val < 7
          · have hout : (outerGraph 7 (by decide) L.toFinset hLdis.1).Adj u ⟨v.val, hv_lt⟩ := by
              simpa [apexGraph, u.isLt, hv_lt] using hv
            rcases hout with hcyc | hd | hd
            · apply Finset.mem_union_left; apply Finset.mem_union_left
              rcases cycleAdj_cases (by decide) hcyc with heq | heq
              · simp only [C, Finset.mem_insert, Finset.mem_singleton]
                left; exact Fin.ext (by simpa using congrArg Fin.val heq)
              · simp only [C, Finset.mem_insert, Finset.mem_singleton]
                right; exact Fin.ext (by dsimp [n2]; simpa using congrArg Fin.val heq)
            · apply Finset.mem_union_left; apply Finset.mem_union_right
              exact Finset.mem_image.mpr ⟨(u, ⟨v.val, hv_lt⟩), by simp [hd], by simp⟩
            · apply Finset.mem_union_left; apply Finset.mem_union_right
              have hne : (⟨v.val, hv_lt⟩ : Fin 7) ≠ u := by
                intro h; have h1 := (hLdis.1 (⟨v.val, hv_lt⟩, u) hd).1; dsimp at h1
                have h2 := congrArg Fin.val h; dsimp at h2; omega
              exact Finset.mem_image.mpr ⟨(⟨v.val, hv_lt⟩, u), by simp [hd], by simp [hne]⟩
          · apply Finset.mem_union_right
            have hv_eq : v = apexV 7 := Fin.ext (by dsimp [apexV]; omega)
            have hu_in : u ∈ apexAdjSet b := by simpa [apexGraph, u.isLt, hv_lt] using hv
            have hne_b : (b == some u) = false := by
              cases hb : b with
              | none => rfl
              | some w =>
                simp only [apexAdjSet, hb, Finset.mem_erase, Finset.mem_univ, and_true] at hu_in
                simp [hu_in.symm]
            simp [Ap, hne_b, hv_eq]
        have hC : C.card ≤ 2 := Finset.card_le_two
        have hE : E.card ≤ chordDeg L.toFinset u := Finset.card_image_le
        have hAp : Ap.card = if b == some u then 0 else 1 := by
          dsimp [Ap]; split_ifs <;> simp
        calc ((apexGraph 7 (by decide) L.toFinset hLdis.1 (apexAdjSet b)).neighborFinset ⟨u.val, by omega⟩).card
            ≤ (C ∪ E ∪ Ap).card := Finset.card_le_card hsub
          _ ≤ (C ∪ E).card + Ap.card := Finset.card_union_le _ _
          _ ≤ C.card + E.card + Ap.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 2 + chordDeg L.toFinset u + (if b == some u then 0 else 1) := by omega
      have hAcard : (apexAdjSet b).card = if b.isNone then 7 else 6 := by
        cases b with
        | none => simp [apexAdjSet]
        | some v => simp [apexAdjSet, Finset.card_erase_of_mem]
      rw [hAcard]
      rw [hcd] at hdeg_le
      dsimp only
      omega
  have hmap_pair_nd : (goodPairs7.map (fun p => (p.1.toFinset, p.2))).Nodup := by
    unfold goodPairs7
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun L _ => ?_, ?_⟩
    · rw [List.map_map]
      have hb_nd : (none :: (List.finRange 7).map some).Nodup := by
        rw [List.nodup_cons]
        exact ⟨by simp, (List.nodup_finRange 7).map (fun _ _ h => Option.some.inj h)⟩
      exact (hb_nd.filter _).map (fun _ _ h => (Prod.mk.inj h).2)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt p hp1 hp2
      simp only [List.mem_map, List.mem_filter] at hp1 hp2
      obtain ⟨⟨L1, b1⟩, ⟨_, ⟨_, _⟩, h1a⟩, h1b⟩ := hp1
      obtain ⟨⟨L2, b2⟩, ⟨_, ⟨_, _⟩, h2a⟩, h2b⟩ := hp2
      have hL1 : L1 = (genDissections (allChordsList 7) [])[i] := (Prod.mk.inj h1a).1.symm
      have hL2 : L2 = (genDissections (allChordsList 7) [])[j] := (Prod.mk.inj h2a).1.symm
      have hL12 : L1.toFinset = L2.toFinset := (Prod.mk.inj (h1b.trans h2b.symm)).1
      rw [hL1, hL2] at hL12
      rw [List.nodup_iff_injective_getElem] at hmap_nd
      have hij := @hmap_nd ⟨i, by simp [hi]⟩ ⟨j, by simp [hj]⟩ (by simpa using hL12)
      have := congrArg Fin.val hij; dsimp at this; omega
  have hcard1 : (goodPairs7.map (fun p => (p.1.toFinset, p.2))).toFinset.card = goodPairs7.length := by
    rw [List.toFinset_card_of_nodup hmap_pair_nd, List.length_map]
  have hle_gen : ∀ (S : Finset (Finset (Fin 7 × Fin 7) × Option (Fin 7))),
      (∀ p ∈ S, isGoodPair 7 (by decide) p) →
      S.card ≤ Fintype.card {p : Finset (Fin 7 × Fin 7) × Option (Fin 7) // isGoodPair 7 (by decide) p} := by
    intro S hS
    have hinj : Function.Injective
        (fun x : {p // p ∈ S} =>
          (⟨x.1, hS x.1 x.2⟩ : {p : Finset (Fin 7 × Fin 7) × Option (Fin 7) // isGoodPair 7 (by decide) p})) := by
      intro a b h
      exact Subtype.ext (Subtype.mk.inj h)
    have hle := Fintype.card_le_of_injective _ hinj
    rwa [Fintype.card_coe] at hle
  have hle : (goodPairs7.map (fun p => (p.1.toFinset, p.2))).toFinset.card ≤
      Fintype.card {p : Finset (Fin 7 × Fin 7) × Option (Fin 7) // isGoodPair 7 (by decide) p} := by
    apply hle_gen
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨⟨L, b⟩, hmem, rfl⟩ := hp
    simp only [goodPairs7, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at hmem
    obtain ⟨L', hL, b', ⟨_, hchk⟩, rfl, rfl⟩ := hmem
    exact hsound L' hL b' hchk
  have h7len := goodPairs7_len
  omega

/-! ### Part 6: Explicit Apex-Dissection Graphs for n = 4, 5, 6, 7 -/

def apexAdjBool (m : ℕ) (D : List (Fin m × Fin m)) (A : List (Fin m))
    (u v : Fin (m + 1)) : Bool :=
  if hu : u.val < m then
    if hv : v.val < m then
      let ui : Fin m := ⟨u.val, hu⟩
      let vi : Fin m := ⟨v.val, hv⟩
      decide (cycleAdj m ui vi) || D.contains (ui, vi) || D.contains (vi, ui)
    else
      A.contains ⟨u.val, hu⟩
  else
    if hv : v.val < m then
      A.contains ⟨v.val, hv⟩
    else false

lemma apexAdjBool_iff (m : ℕ) (hm : 3 ≤ m) (D : List (Fin m × Fin m))
    (hD : ∀ e ∈ D.toFinset, isChord m e.1 e.2) (A : List (Fin m)) (u v : Fin (m + 1)) :
    apexAdjBool m D A u v = true ↔ (apexGraph m hm D.toFinset hD A.toFinset).Adj u v := by
  unfold apexAdjBool apexGraph outerGraph
  by_cases hu : u.val < m <;> by_cases hv : v.val < m <;>
    simp [hu, hv, List.mem_toFinset, Bool.or_eq_true, or_assoc]

def reachStep (n : ℕ) (adj : Fin n → Fin n → Bool) (s1 s2 : Fin n) (vis : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun w =>
    decide (w ≠ s1 ∧ w ≠ s2) && (vis.contains w || vis.any (fun u => adj u w))

def reachN (n : ℕ) (adj : Fin n → Fin n → Bool) (s1 s2 : Fin n) : ℕ → List (Fin n) → List (Fin n)
  | 0, vis => vis
  | k + 1, vis => reachN n adj s1 s2 k (reachStep n adj s1 s2 vis)

def is3ConnBool (n : ℕ) (adj : Fin n → Fin n → Bool) : Bool :=
  decide (3 < n) &&
  (List.finRange n).all fun s1 =>
    (List.finRange n).all fun s2 =>
      match (List.finRange n).find? (fun r => decide (r ≠ s1 ∧ r ≠ s2)) with
      | none => false
      | some r =>
        let reached := reachN n adj s1 s2 n [r]
        (List.finRange n).all fun w =>
          decide (w = s1 ∨ w = s2) || reached.contains w

lemma reachN_sound {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (s1 s2 : Fin n) (S : Finset (Fin n)) (hS : S ⊆ {s1, s2})
    (r : Fin n) (hr : r ∉ ({s1, s2} : Finset (Fin n))) :
    ∀ k vis, (∀ u ∈ vis, ∃ hu : u ∉ S, (G.induce (S : Set (Fin n))ᶜ).Reachable
      ⟨r, fun h => hr (hS h)⟩ ⟨u, hu⟩) →
    ∀ w ∈ reachN n adj s1 s2 k vis, ∃ hw : w ∉ S,
      (G.induce (S : Set (Fin n))ᶜ).Reachable ⟨r, fun h => hr (hS h)⟩ ⟨w, hw⟩ := by
  intro k
  induction k with
  | zero => exact fun vis hvis w hw => hvis w hw
  | succ k ih =>
    intro vis hvis w hw
    apply ih (reachStep n adj s1 s2 vis) _ w hw
    intro x hx
    simp only [reachStep, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, Bool.or_eq_true, List.elem_eq_mem, List.any_eq_true] at hx
    obtain ⟨⟨hx1, hx2⟩, hprev | ⟨u, hu_vis, hu_adj⟩⟩ := hx
    · exact hvis x hprev
    · obtain ⟨huS, hru⟩ := hvis u hu_vis
      have hxS : x ∉ S := fun h => by
        have := hS h; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      refine ⟨hxS, hru.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact (hadj u x).mp hu_adj

lemma is3ConnBool_sound {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (h : is3ConnBool n adj = true) : ThreeConnected G := by
  simp only [is3ConnBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hn, hall⟩ := h
  refine ⟨hn, fun S hS => ?_⟩
  have hreach_pair : ∀ (s1 s2 : Fin n), S ⊆ {s1, s2} →
      ∀ u v : Fin n, (hu : u ∉ S) → (hv : v ∉ S) →
      u ≠ s1 → u ≠ s2 → v ≠ s1 → v ≠ s2 →
      (G.induce (S : Set (Fin n))ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro s1 s2 hSsub u v hu hv hu1 hu2 hv1 hv2
    have hpair := hall s1 (List.mem_finRange s1) s2 (List.mem_finRange s2)
    cases hfind : (List.finRange n).find? (fun r => decide (r ≠ s1 ∧ r ≠ s2)) with
    | none => rw [hfind] at hpair; simp at hpair
    | some r =>
      rw [hfind] at hpair
      have hr_prop := List.find?_some hfind
      simp only [decide_eq_true_eq] at hr_prop
      have hr_not : r ∉ ({s1, s2} : Finset (Fin n)) := by simp [hr_prop.1, hr_prop.2]
      have hrS : r ∉ S := fun h => hr_not (hSsub h)
      have hru : (G.induce (S : Set (Fin n))ᶜ).Reachable ⟨r, hrS⟩ ⟨u, hu⟩ := by
        have hbool := List.all_eq_true.mp hpair u (List.mem_finRange u)
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.elem_eq_mem] at hbool
        have hmem : u ∈ reachN n adj s1 s2 n [r] := hbool.resolve_left (by tauto)
        obtain ⟨_, hr⟩ := reachN_sound G adj hadj s1 s2 S hSsub r hr_not n [r]
          (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨hrS, SimpleGraph.Reachable.refl _⟩)
          u hmem
        exact hr
      have hrv : (G.induce (S : Set (Fin n))ᶜ).Reachable ⟨r, hrS⟩ ⟨v, hv⟩ := by
        have hbool := List.all_eq_true.mp hpair v (List.mem_finRange v)
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.elem_eq_mem] at hbool
        have hmem : v ∈ reachN n adj s1 s2 n [r] := hbool.resolve_left (by tauto)
        obtain ⟨_, hr⟩ := reachN_sound G adj hadj s1 s2 S hSsub r hr_not n [r]
          (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨hrS, SimpleGraph.Reachable.refl _⟩)
          v hmem
        exact hr
      exact hru.symm.trans hrv
  have hne : Nonempty ↥((S : Set (Fin n))ᶜ) := by
    have hlt : S.card < Fintype.card (Fin n) := by simp; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨x, hx.2⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, hne⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases h0 : S = ∅
  · have hlt : ({u, v} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      have := Finset.card_le_two (a := u) (b := v); simp; omega
    obtain ⟨s0, hs0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hs0
    exact hreach_pair s0 s0 (by simp [h0]) u v hu hv (Ne.symm hs0.1) (Ne.symm hs0.1) (Ne.symm hs0.2) (Ne.symm hs0.2)
  · obtain ⟨s1, hs1⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : S.erase s1 = ∅
    · have hSeq : S = {s1} := by
        ext x; constructor
        · intro hx; rw [Finset.mem_singleton]; by_contra hne
          have : x ∈ S.erase s1 := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [h1] at this; exact Finset.notMem_empty x this
        · intro hx; rw [Finset.mem_singleton] at hx; rwa [hx]
      have hu1 : u ≠ s1 := by intro h; subst h; exact hu hs1
      have hv1 : v ≠ s1 := by intro h; subst h; exact hv hs1
      exact hreach_pair s1 s1 (by simp [hSeq]) u v hu hv hu1 hu1 hv1 hv1
    · obtain ⟨s2, hs2⟩ := Finset.nonempty_iff_ne_empty.mpr h1
      have hsub : {s1, s2} ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hs1
        · exact (Finset.mem_erase.mp hs2).2
      have hcard2 : ({s1, s2} : Finset (Fin n)).card = 2 := by
        rw [Finset.card_pair (Finset.mem_erase.mp hs2).1.symm]
      have hSeq : S = {s1, s2} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hu1 : u ≠ s1 := by intro h; subst h; exact hu hs1
      have hu2 : u ≠ s2 := by intro h; subst h; exact hu (Finset.mem_erase.mp hs2).2
      have hv1 : v ≠ s1 := by intro h; subst h; exact hv hs1
      have hv2 : v ≠ s2 := by intro h; subst h; exact hv (Finset.mem_erase.mp hs2).2
      exact hreach_pair s1 s2 (by rw [hSeq]) u v hu hv hu1 hu2 hv1 hv2

def degProfileBool (n : ℕ) (adj : Fin n → Fin n → Bool) : Multiset (ℕ × Multiset ℕ) :=
  Multiset.ofList ((List.finRange n).map fun v =>
    let nb := (List.finRange n).filter (fun w => adj v w)
    (nb.length, Multiset.ofList (nb.map fun w => ((List.finRange n).filter (fun z => adj w z)).length)))

open Classical in
lemma degProfileBool_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {adj₁ adj₂ : Fin n → Fin n → Bool}
    (h1 : ∀ u v, adj₁ u v = true ↔ G₁.Adj u v)
    (h2 : ∀ u v, adj₂ u v = true ↔ G₂.Adj u v)
    (φ : G₁ ≃g G₂) :
    degProfileBool n adj₁ = degProfileBool n adj₂ := by
  have hnb : ∀ (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      (∀ u v, adj u v = true ↔ G.Adj u v) →
      ∀ v : Fin n, ((List.finRange n).filter (fun w => adj v w)).length = G.degree v := by
    intro G adj ha v
    rw [SimpleGraph.degree]
    have hnd : ((List.finRange n).filter (fun w => adj v w)).Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset, ha]
  have hprof : ∀ (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      (∀ u v, adj u v = true ↔ G.Adj u v) →
      degProfileBool n adj =
        (Finset.univ : Finset (Fin n)).val.map fun v =>
          (G.degree v, (G.neighborFinset v).val.map (fun w => G.degree w)) := by
    intro G adj ha
    unfold degProfileBool
    have huniv : (Finset.univ : Finset (Fin n)).val = Multiset.ofList (List.finRange n) := by
      refine Multiset.ext.mpr fun x => ?_
      rw [Multiset.count_eq_one_of_mem (Finset.univ.nodup) (Finset.mem_univ x),
          Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr (List.nodup_finRange n)) (List.mem_finRange x)]
    rw [huniv, Multiset.map_coe]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    refine Prod.ext (hnb G adj ha v) ?_
    dsimp only
    have hnb_eq : (G.neighborFinset v).val = Multiset.ofList ((List.finRange n).filter (fun w => adj v w)) := by
      have hnd2 : ((List.finRange n).filter (fun w => adj v w)).Nodup := (List.nodup_finRange n).filter _
      exact (Multiset.ext.mpr fun w => by
        by_cases hw : G.Adj v w
        · have hc1 : Multiset.count w (G.neighborFinset v).val = 1 :=
            Multiset.count_eq_one_of_mem (G.neighborFinset v).nodup (by simpa [SimpleGraph.mem_neighborFinset] using hw)
          have hc2 : Multiset.count w (Multiset.ofList ((List.finRange n).filter (fun w => adj v w))) = 1 :=
            Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd2) (by simp [ha, hw])
          omega
        · have hc1 : Multiset.count w (G.neighborFinset v).val = 0 :=
            Multiset.count_eq_zero_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using hw)
          have hc2 : Multiset.count w (Multiset.ofList ((List.finRange n).filter (fun w => adj v w))) = 0 :=
            Multiset.count_eq_zero_of_notMem (by simp [ha, hw])
          omega)
    rw [hnb_eq, Multiset.map_coe]
    congr 1
    exact List.map_congr_left fun w _ => hnb G adj ha w
  rw [hprof G₁ adj₁ h1, hprof G₂ adj₂ h2]
  have hmap_univ : (Finset.univ : Finset (Fin n)).val.map φ = (Finset.univ : Finset (Fin n)).val := by
    have : Finset.univ.map φ.toEquiv.toEmbedding = (Finset.univ : Finset (Fin n)) := by
      ext y; simp
    change (Finset.univ : Finset (Fin n)).val.map φ.toEquiv.toEmbedding = _
    rw [← Finset.map_val]
    exact congrArg Finset.val this
  conv_rhs => rw [← hmap_univ, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => ?_
  dsimp only [Function.comp_apply]
  refine Prod.ext (φ.degree_eq v).symm ?_
  dsimp only
  have hnb_map : (G₁.neighborFinset v).val.map φ = (G₂.neighborFinset (φ v)).val := by
    have : (G₁.neighborFinset v).map φ.toEquiv.toEmbedding = G₂.neighborFinset (φ v) := by
      ext y
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact φ.map_rel_iff.mpr hx
      · intro hy; refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
        rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hy
    change (G₁.neighborFinset v).val.map φ.toEquiv.toEmbedding = _
    rw [← Finset.map_val]
    exact congrArg Finset.val this
  rw [← hnb_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ => (φ.degree_eq w).symm

lemma hasGraphInjection_of_list {m : ℕ} (hm : 3 ≤ m)
    (specs : List (List (Fin m × Fin m) × List (Fin m)))
    (hcard : catalan (m - 2) ≤ specs.length)
    (hdis : specs.all (fun s => decide (IsDissection m s.1.toFinset)) = true)
    (h3c : specs.all (fun s => is3ConnBool (m + 1) (apexAdjBool m s.1 s.2)) = true)
    (hnd : (specs.map (fun s => degProfileBool (m + 1) (apexAdjBool m s.1 s.2))).Nodup) :
    HasGraphInjection {p : DyckWord // p.semilength = m - 2} (m + 1) (fun _ => True) := by
  have hcard_dyck : Fintype.card {p : DyckWord // p.semilength = m - 2} ≤ Fintype.card (Fin specs.length) := by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan, Fintype.card_fin]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard_dyck
  have hdis_get : ∀ i : Fin specs.length, IsDissection m (specs.get i).1.toFinset := by
    intro i
    have h1 := List.all_eq_true.mp hdis (specs.get i) (List.get_mem specs i)
    exact of_decide_eq_true h1
  refine ⟨fun p => apexGraph m hm (specs.get (e p)).1.toFinset (hdis_get (e p)).1 (specs.get (e p)).2.toFinset, ?_, ?_⟩
  · intro p
    refine ⟨?_, apexGraph_hasPlaneDrawing m hm _ (hdis_get (e p)) _, trivial⟩
    have h1 := List.all_eq_true.mp h3c (specs.get (e p)) (List.get_mem specs (e p))
    exact is3ConnBool_sound _ _ (apexAdjBool_iff m hm _ (hdis_get (e p)).1 _) h1
  · intro p q ⟨φ⟩
    have hprof := degProfileBool_eq_of_iso
      (apexAdjBool_iff m hm _ (hdis_get (e p)).1 _)
      (apexAdjBool_iff m hm _ (hdis_get (e q)).1 _) φ
    rw [List.nodup_iff_injective_getElem] at hnd
    have hidx : e p = e q := by
      apply Fin.ext
      have := @hnd ⟨(e p).val, by simp⟩ ⟨(e q).val, by simp⟩ (by simpa using hprof)
      simpa using congrArg Fin.val this
    exact e.injective hidx

def specs4 : List (List (Fin 3 × Fin 3) × List (Fin 3)) :=
  [([], [0, 1, 2])]

def specs5 : List (List (Fin 4 × Fin 4) × List (Fin 4)) :=
  [([], [0, 1, 2, 3]), ([(1, 3)], [0, 1, 2, 3])]

def specs6 : List (List (Fin 5 × Fin 5) × List (Fin 5)) :=
  [([], [0, 1, 2, 3, 4]),
   ([(2, 4)], [0, 1, 2, 3, 4]),
   ([(2, 4)], [0, 1, 3, 4]),
   ([(2, 4)], [0, 1, 3]),
   ([(1, 4), (2, 4)], [0, 1, 2, 3, 4])]

def specs7 : List (List (Fin 6 × Fin 6) × List (Fin 6)) :=
  [([], [0, 1, 2, 3, 4, 5]),
   ([(3, 5)], [0, 1, 2, 3, 4, 5]),
   ([(3, 5)], [0, 1, 2, 4, 5]),
   ([(3, 5)], [0, 1, 2, 4]),
   ([(2, 5)], [0, 1, 2, 3, 4, 5]),
   ([(2, 5), (3, 5)], [0, 1, 2, 3, 4, 5]),
   ([(2, 5), (3, 5)], [0, 1, 3, 4, 5]),
   ([(2, 5), (3, 5)], [0, 1, 2, 4, 5]),
   ([(2, 5), (3, 5)], [0, 1, 2, 3, 4]),
   ([(2, 5), (3, 5)], [0, 1, 3, 4]),
   ([(2, 5), (3, 5)], [0, 1, 2, 4]),
   ([(1, 5), (3, 5)], [0, 1, 2, 3, 4, 5]),
   ([(1, 5), (3, 5)], [0, 1, 2, 3, 4]),
   ([(1, 5), (2, 5), (3, 5)], [0, 1, 2, 3, 4, 5])]

lemma catalan_small_vals :
    catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 := by
  have h0 : catalan 0 = 1 := catalan_zero
  have h1 := catalan_step h0 (by decide : 2 * 1 = 2 * 1 * 1)
  have h2 := catalan_step h1 (by decide : 3 * 2 = 2 * 3 * 1)
  have h3 := catalan_step h2 (by decide : 4 * 5 = 2 * 5 * 2)
  have h4 := catalan_step h3 (by decide : 5 * 14 = 2 * 7 * 5)
  exact ⟨h1, h2, h3, h4⟩

lemma hasGraphInjection_4 :
    HasGraphInjection {p : DyckWord // p.semilength = 1} 4 (fun _ => True) :=
  hasGraphInjection_of_list (m := 3) (by decide) specs4
    (by rw [show 3 - 2 = 1 by decide, catalan_small_vals.1]; decide) (by decide) (by decide) (by decide)

lemma hasGraphInjection_5 :
    HasGraphInjection {p : DyckWord // p.semilength = 2} 5 (fun _ => True) :=
  hasGraphInjection_of_list (m := 4) (by decide) specs5
    (by rw [show 4 - 2 = 2 by decide, catalan_small_vals.2.1]; decide) (by decide) (by decide) (by decide)

lemma hasGraphInjection_6 :
    HasGraphInjection {p : DyckWord // p.semilength = 3} 6 (fun _ => True) :=
  hasGraphInjection_of_list (m := 5) (by decide) specs6
    (by rw [show 5 - 2 = 3 by decide, catalan_small_vals.2.2.1]; decide) (by decide) (by decide) (by decide)

lemma hasGraphInjection_7 :
    HasGraphInjection {p : DyckWord // p.semilength = 4} 7 (fun _ => True) :=
  hasGraphInjection_of_list (m := 6) (by decide) specs7
    (by rw [show 6 - 2 = 4 by decide, catalan_small_vals.2.2.2]; decide) (by decide) (by decide) (by decide)

open Classical in
lemma hasGraphInjection_of_goodPair_card (m : ℕ) (hm : 3 ≤ m)
    (hcard : 2 * m * catalan (m - 2) ≤
      Fintype.card {p : Finset (Fin m × Fin m) × Option (Fin m) // isGoodPair m hm p}) :
    HasGraphInjection {p : DyckWord // p.semilength = m - 2} (m + 1) (fun _ => True) := by
  apply exists_injection_of_iso_class_bound (K := 2 * m) (by omega) (goodGraph m hm)
  · intro x
    exact ⟨apexGraph_threeConnected hm x.val.1 x.property.choose.1 x.val.2 x.property.choose_spec.1,
           apexGraph_hasPlaneDrawing m hm x.val.1 x.property.choose (apexAdjSet x.val.2)⟩
  · intro x
    exact goodPair_iso_class_le hm x
  · rw [DyckWord.card_dyckWord_semilength_eq_catalan]
    exact hcard

end OMA_mo_458525_H1

open Classical in
open OMA_mo_458525_H1 in
theorem OMA.solution : OMA.R_mo_458525_R1.H1 := by
  intro n hn
  match n with
  | 4 => exact hasGraphInjection_4
  | 5 => exact hasGraphInjection_5
  | 6 => exact hasGraphInjection_6
  | 7 => exact hasGraphInjection_7
  | 8 =>
    have hc5 : catalan 5 = 42 := by
      have h0 : catalan 0 = 1 := catalan_zero
      have h1 := catalan_step h0 (by decide : 2 * 1 = 2 * 1 * 1)
      have h2 := catalan_step h1 (by decide : 3 * 2 = 2 * 3 * 1)
      have h3 := catalan_step h2 (by decide : 4 * 5 = 2 * 5 * 2)
      have h4 := catalan_step h3 (by decide : 5 * 14 = 2 * 7 * 5)
      exact catalan_step h4 (by decide : 6 * 42 = 2 * 9 * 14)
    exact hasGraphInjection_of_goodPair_card 7 (by decide) (by rw [show 7 - 2 = 5 by omega, hc5]; exact goodPair_card_seven_ge)
  | 9 =>
    have hc6 : catalan 6 = 132 := by
      have h0 : catalan 0 = 1 := catalan_zero
      have h1 := catalan_step h0 (by decide : 2 * 1 = 2 * 1 * 1)
      have h2 := catalan_step h1 (by decide : 3 * 2 = 2 * 3 * 1)
      have h3 := catalan_step h2 (by decide : 4 * 5 = 2 * 5 * 2)
      have h4 := catalan_step h3 (by decide : 5 * 14 = 2 * 7 * 5)
      have h5 := catalan_step h4 (by decide : 6 * 42 = 2 * 9 * 14)
      exact catalan_step h5 (by decide : 7 * 132 = 2 * 11 * 42)
    have hgp := goodPair_card_ge 8 (by decide)
    have h8 := dissectCount_eight_ge
    unfold dissectCount at h8
    exact hasGraphInjection_of_goodPair_card 8 (by decide) (by rw [show 8 - 2 = 6 by omega, hc6]; omega)
  | m + 10 =>
    have h1 := dissectLB_beats_catalan (m + 9) (by omega)
    have h2 := dissectLB_le_dissectCount (m + 9)
    have h3 := goodPair_card_ge (m + 9) (by omega)
    unfold dissectCount at h2
    have hcard : 2 * (m + 9) * catalan (m + 9 - 2) ≤
        Fintype.card {p : Finset (Fin (m + 9) × Fin (m + 9)) × Option (Fin (m + 9)) // isGoodPair (m + 9) (by omega) p} := by
      omega
    exact hasGraphInjection_of_goodPair_card (m + 9) (by omega) hcard
