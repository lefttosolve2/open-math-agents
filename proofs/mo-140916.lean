import OMAStatements.S_mo_140916

open OMA.S_mo_140916

private lemma max_neg_eq_abs (a : ℝ) : max a (-a) = |a| := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [abs_of_neg ha]
    exact max_eq_right (by linarith)
  · rw [abs_of_nonneg ha]
    exact max_eq_left (by linarith)

private lemma abs_add_abs_eq_max_abs_add_sub (a b : ℝ) :
    |a| + |b| = max |a + b| |a - b| := by
  rcases lt_or_ge a 0 with ha | ha
  · rcases lt_or_ge b 0 with hb | hb
    · have ha' : |a| = -a := abs_of_neg ha
      have hb' : |b| = -b := abs_of_neg hb
      have hab : a + b < 0 := by linarith
      have h1 : |a + b| = -a - b := by
        rw [abs_of_neg hab]; ring
      have hsub : |a - b| ≤ |a + b| := by
        rw [h1, abs_le]; constructor <;> linarith
      calc
        |a| + |b| = (-a) + (-b) := by rw [ha', hb']
        _ = -a - b := by ring
        _ = |a + b| := h1.symm
        _ = max |a + b| |a - b| := (max_eq_left hsub).symm
    · have ha' : |a| = -a := abs_of_neg ha
      have hb' : |b| = b := abs_of_nonneg hb
      have h1' : a - b < 0 := by linarith
      have h1 : |a - b| = b - a := by
        rw [abs_of_neg h1']; ring
      have hsub : |a + b| ≤ |a - b| := by
        rw [h1, abs_le]; constructor <;> linarith
      calc
        |a| + |b| = (-a) + b := by rw [ha', hb']
        _ = b - a := by ring
        _ = |a - b| := h1.symm
        _ = max |a + b| |a - b| := (max_eq_right hsub).symm
  · rcases lt_or_ge b 0 with hb | hb
    · have ha' : |a| = a := abs_of_nonneg ha
      have hb' : |b| = -b := abs_of_neg hb
      have h1' : 0 ≤ a - b := by linarith
      have h1 : |a - b| = a - b := abs_of_nonneg h1'
      have hsub : |a + b| ≤ |a - b| := by
        rw [h1, abs_le]; constructor <;> linarith
      calc
        |a| + |b| = a + (-b) := by rw [ha', hb']
        _ = a - b := by ring
        _ = |a - b| := h1.symm
        _ = max |a + b| |a - b| := (max_eq_right hsub).symm
    · have ha' : |a| = a := abs_of_nonneg ha
      have hb' : |b| = b := abs_of_nonneg hb
      have hab : |a + b| = a + b := abs_of_nonneg (by linarith)
      have hsub : |a - b| ≤ a + b := by
        rw [abs_le]; constructor <;> linarith
      have hsub' : |a - b| ≤ |a + b| := by rw [hab]; exact hsub
      calc
        |a| + |b| = a + b := by rw [ha', hb']
        _ = |a + b| := hab.symm
        _ = max |a + b| |a - b| := (max_eq_left hsub').symm

private lemma max4_true_aux (a b : ℝ) :
    max (max (a + b) (a - b)) (max (-a + b) (-a - b)) = |a| + |b| := by
  have h1 : max (a + b) (-a - b) = |a + b| := by
    have hn : -a - b = -(a + b) := by ring
    rw [hn]; exact max_neg_eq_abs (a + b)
  have h2 : max (a - b) (-a + b) = |a - b| := by
    have hn : -a + b = -(a - b) := by ring
    rw [hn]; exact max_neg_eq_abs (a - b)
  have h3 :
      max (max (a + b) (-a - b)) (max (a - b) (-a + b)) = max |a + b| |a - b| := by
    rw [h1, h2]
  calc
    max (max (a + b) (a - b)) (max (-a + b) (-a - b))
        = max (max (a + b) (-a - b)) (max (a - b) (-a + b)) := by ac_rfl
    _ = max |a + b| |a - b| := h3
    _ = |a| + |b| := (abs_add_abs_eq_max_abs_add_sub a b).symm

private lemma max4_false_aux (a b : ℝ) :
    max (max a (-a)) (max b (-b)) = max |a| |b| := by
  rw [max_neg_eq_abs a, max_neg_eq_abs b]

private lemma le_max4 (f : Fin 4 → ℝ) (k : Fin 4) : f k ≤ max4 f := by
  fin_cases k <;> simp only [max4]
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma max4_eq_of_forall_le (f : Fin 4 → ℝ) (i : Fin 4)
    (h : ∀ k, f k ≤ f i) : max4 f = f i := by
  apply le_antisymm
  · simp only [max4]
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  · exact le_max4 f i

private lemma exists_max4_eq (f : Fin 4 → ℝ) : ∃ k, max4 f = f k := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4)) f ⟨0, Finset.mem_univ _⟩
  exact ⟨i, max4_eq_of_forall_le f i (by simpa using hi)⟩

private lemma max4_eq_iff (f g : Fin 4 → ℝ) :
    max4 f = max4 g ↔
    ∃ i j : Fin 4,
      (∀ k, f k ≤ f i) ∧
      (∀ k, g k ≤ g j) ∧
      f i = g j := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin 4)) f ⟨0, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin 4)) g ⟨0, Finset.mem_univ _⟩
    have hfi : max4 f = f i := max4_eq_of_forall_le f i (by simpa using hi)
    have hgj : max4 g = g j := max4_eq_of_forall_le g j (by simpa using hj)
    exact ⟨i, j, by simpa using hi, by simpa using hj, by rw [← hfi, h, hgj]⟩
  · rintro ⟨i, j, hi, hj, heq⟩
    have hfi : max4 f = f i := max4_eq_of_forall_le f i hi
    have hgj : max4 g = g j := max4_eq_of_forall_le g j hj
    rw [hfi, hgj, heq]

theorem OMA.solution : type_of% @OMA.S_mo_140916.main := by
  have h1 : ∀ (one : Bool) (x p : Point),
      S_mo_140916.dist one x p = max4 (forms one x p) := by
    intro one x p
    cases one
    · change max |x.1 - p.1| |x.2 - p.2| =
        max (max (x.1 - p.1) (-(x.1 - p.1))) (max (x.2 - p.2) (-(x.2 - p.2)))
      exact (max4_false_aux (x.1 - p.1) (x.2 - p.2)).symm
    · change |x.1 - p.1| + |x.2 - p.2| =
        max (max ((x.1 - p.1) + (x.2 - p.2)) ((x.1 - p.1) - (x.2 - p.2)))
             (max (-(x.1 - p.1) + (x.2 - p.2)) (-(x.1 - p.1) - (x.2 - p.2)))
      exact (max4_true_aux (x.1 - p.1) (x.2 - p.2)).symm
  have h2 : ∀ (one : Bool) (p q x : Point),
      S_mo_140916.dist one x p = S_mo_140916.dist one x q ↔
      ∃ i j : Fin 4,
        (∀ k, forms one x p k ≤ forms one x p i) ∧
        (∀ k, forms one x q k ≤ forms one x q j) ∧
        forms one x p i = forms one x q j := by
    intro one p q x
    rw [h1 one x p, h1 one x q]
    exact max4_eq_iff (forms one x p) (forms one x q)
  have h3 : ∀ (one : Bool) (S : Finset Point) (p q : Point), p ∈ S → q ∈ S →
      ∀ x : Point, x ∈ cell one S p ∩ cell one S q ↔
      ∃ i j : Fin 4,
        (∀ k, forms one x p k ≤ forms one x p i) ∧
        (∀ k, forms one x q k ≤ forms one x q j) ∧
        forms one x p i = forms one x q j ∧
        ∀ r ∈ S, ∃ k : Fin 4, forms one x p i ≤ forms one x r k := by
    intro one S p q hp hq x
    constructor
    · intro hx
      have hxp : ∀ r ∈ S, S_mo_140916.dist one x p ≤ S_mo_140916.dist one x r :=
        hx.1
      have hxq : ∀ r ∈ S, S_mo_140916.dist one x q ≤ S_mo_140916.dist one x r :=
        hx.2
      have hpq : S_mo_140916.dist one x p = S_mo_140916.dist one x q :=
        le_antisymm (hxp q hq) (hxq p hp)
      obtain ⟨i, j, hi, hj, heq⟩ := (h2 one p q x).mp hpq
      refine ⟨i, j, hi, hj, heq, ?_⟩
      intro r hr
      obtain ⟨k, hk⟩ := exists_max4_eq (forms one x r)
      refine ⟨k, ?_⟩
      have hpi : forms one x p i = S_mo_140916.dist one x p := by
        rw [h1 one x p]
        exact (max4_eq_of_forall_le (forms one x p) i hi).symm
      have hdr : S_mo_140916.dist one x r = forms one x r k := by
        rw [h1 one x r, hk]
      calc
        forms one x p i = S_mo_140916.dist one x p := hpi
        _ ≤ S_mo_140916.dist one x r := hxp r hr
        _ = forms one x r k := hdr
    · rintro ⟨i, j, hi, hj, heq, hr⟩
      have hpi : forms one x p i = S_mo_140916.dist one x p := by
        rw [h1 one x p]
        exact (max4_eq_of_forall_le (forms one x p) i hi).symm
      have hqj : forms one x q j = S_mo_140916.dist one x q := by
        rw [h1 one x q]
        exact (max4_eq_of_forall_le (forms one x q) j hj).symm
      have hpq : S_mo_140916.dist one x p = S_mo_140916.dist one x q := by
        rw [← hpi, ← hqj, heq]
      constructor
      · intro r hr_mem
        obtain ⟨k, hk⟩ := hr r hr_mem
        have hle : forms one x r k ≤ S_mo_140916.dist one x r := by
          rw [h1 one x r]
          exact le_max4 (forms one x r) k
        calc
          S_mo_140916.dist one x p = forms one x p i := hpi.symm
          _ ≤ forms one x r k := hk
          _ ≤ S_mo_140916.dist one x r := hle
      · intro r hr_mem
        obtain ⟨k, hk⟩ := hr r hr_mem
        have hle : forms one x r k ≤ S_mo_140916.dist one x r := by
          rw [h1 one x r]
          exact le_max4 (forms one x r) k
        calc
          S_mo_140916.dist one x q = S_mo_140916.dist one x p := hpq.symm
          _ = forms one x p i := hpi.symm
          _ ≤ forms one x r k := hk
          _ ≤ S_mo_140916.dist one x r := hle
  have h4 : ∀ x p : Point,
      S_mo_140916.dist true x p =
      S_mo_140916.dist false (S_mo_140916.rotate x) (S_mo_140916.rotate p) := by
    intro x p
    show |x.1 - p.1| + |x.2 - p.2| =
      max |(x.1 + x.2) - (p.1 + p.2)| |(x.1 - x.2) - (p.1 - p.2)|
    rw [show (x.1 + x.2) - (p.1 + p.2) = (x.1 - p.1) + (x.2 - p.2) by ring,
        show (x.1 - x.2) - (p.1 - p.2) = (x.1 - p.1) - (x.2 - p.2) by ring]
    exact abs_add_abs_eq_max_abs_add_sub (x.1 - p.1) (x.2 - p.2)
  exact ⟨h1, h2, h3, h4⟩
