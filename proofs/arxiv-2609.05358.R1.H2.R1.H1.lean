import OMAReductions.R_arxiv_2609_05358_R1_H2_R1

-- Step arxiv-2609.05358.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2609.05358.R1.H2.R1
-- Credit: @josusanmartin
-- For a<b at most 2a the Grundy zeros of the game {a,b} below a+b are exactly [0,a) and D and Lambda are [a,b), so each test reduces to interval arithmetic mod a+b, which fails exactly when 0 < c mod (a+b) < b-a.

open OMA.S_arxiv_2609_05358

lemma oma_g0 (a b x : ℕ) (hx : x < a) (hab : a < b) : grundy {a, b} x = 0 := by
  rw [grundy, mex, Nat.find_eq_zero]
  rw [Finset.mem_image]
  rintro ⟨⟨s, hs⟩, -, -⟩
  have h1 := (Finset.mem_filter.mp hs).1
  have h2 := (Finset.mem_filter.mp hs).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  omega

lemma oma_gne (a b x : ℕ) (hab : a < b) (hb : b ≤ 2 * a) (hx1 : a ≤ x) (hx2 : x < a + b) :
    grundy {a, b} x ≠ 0 := by
  rw [grundy, mex]
  intro h
  rw [Nat.find_eq_zero] at h
  apply h
  rw [Finset.mem_image]
  by_cases hc : x < 2 * a
  · have hs : a ∈ ({a, b} : Finset ℕ).filter (fun s => 0 < s ∧ s ≤ x) :=
      Finset.mem_filter.mpr ⟨by simp, by omega, hx1⟩
    exact ⟨⟨a, hs⟩, Finset.mem_attach _ _, oma_g0 a b (x - a) (by omega) hab⟩
  · have hs : b ∈ ({a, b} : Finset ℕ).filter (fun s => 0 < s ∧ s ≤ x) :=
      Finset.mem_filter.mpr ⟨by simp, by omega, by omega⟩
    exact ⟨⟨b, hs⟩, Finset.mem_attach _ _, oma_g0 a b (x - b) (by omega) hab⟩

lemma oma_memZ (a b : ℕ) (hab : a < b) (hb : b ≤ 2 * a) [NeZero (a + b)] (z : ZMod (a + b)) :
    z ∈ Zset a b ↔ z.val < a := by
  unfold Zset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]
    by_contra hc
    exact oma_gne a b x hab hb (by omega) hx.1 hx.2
  · intro h
    exact ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z),
      oma_g0 a b _ h hab⟩, ZMod.natCast_zmod_val z⟩

lemma oma_memD (a b : ℕ) (hab : a < b) (hb : b ≤ 2 * a) [NeZero (a + b)] (z : ZMod (a + b)) :
    z ∈ Dset a b ↔ a ≤ z.val ∧ z.val < b := by
  unfold Dset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hx.1
  · intro h
    exact ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr h,
      oma_gne a b _ hab hb h.1 (by omega)⟩, ZMod.natCast_zmod_val z⟩

lemma oma_memL (a b : ℕ) (hab : a < b) (hb : b ≤ 2 * a) [NeZero (a + b)] (z : ZMod (a + b)) :
    z ∈ Lam a b ↔ a ≤ z.val ∧ z.val < b := by
  unfold Lam
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    by_contra hc
    exact hx.2 (oma_g0 a b x (by omega) hab)
  · intro h
    exact ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h.2⟩,
      oma_gne a b _ hab hb h.1 (by omega)⟩, ZMod.natCast_zmod_val z⟩

lemma oma_disj (n : ℕ) [NeZero n] (A B : Finset (ZMod n)) (PA PB : ℕ → Prop)
    (hA : ∀ z, z ∈ A ↔ PA z.val) (hB : ∀ z, z ∈ B ↔ PB z.val) (c : ZMod n) :
    Disjoint (B.image (· + c)) A ↔ ∀ i j, PB i → PA j → i < n → j ≠ (i + c.val) % n := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i j hi hj hin heq
    have hv : (i : ZMod n).val = i := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hin]
    apply h (Finset.mem_image_of_mem _ ((hB _).mpr (by rw [hv]; exact hi)))
    rw [hA, ZMod.val_add, hv, ← heq]
    exact hj
  · intro h z hz hzA
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [hA, ZMod.val_add] at hzA
    exact h y.val _ ((hB y).mp hy) hzA (ZMod.val_lt y) rfl

lemma oma_m2 (s n : ℕ) (h : s < 2 * n) : (s < n ∧ s % n = s) ∨ (n ≤ s ∧ s % n = s - n) := by
  by_cases hs : s < n
  · exact Or.inl ⟨hs, Nat.mod_eq_of_lt hs⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem OMA.solution : OMA.R_arxiv_2609_05358_R1_H2_R1.H1 := by
  intro a b c ha hab hb
  have hn : NeZero (a + b) := ⟨by omega⟩
  have hZ := oma_memZ a b hab hb
  have hD := oma_memD a b hab hb
  have hL := oma_memL a b hab hb
  have hF : ∀ z : ZMod (a + b), z ∈ (Zset a b).filter (fun z => z.val < b - a) ↔ z.val < b - a := by
    intro z
    rw [Finset.mem_filter, hZ]
    omega
  have hcv : ((c : ℕ) : ZMod (a + b)).val = c % (a + b) := ZMod.val_natCast _ _
  have hρ : c % (a + b) < a + b := Nat.mod_lt _ (by omega)
  have hsh : ((b - a : ℕ) : ZMod (a + b)) - (c : ZMod (a + b)) =
      ((b - a + (a + b - c % (a + b)) : ℕ) : ZMod (a + b)) := by
    rw [Nat.cast_add, Nat.cast_sub hρ.le, ZMod.natCast_self, ZMod.natCast_mod]
    ring
  have hsv : (((b - a : ℕ) : ZMod (a + b)) - (c : ZMod (a + b))).val =
      (b - a + (a + b - c % (a + b))) % (a + b) := by
    rw [hsh, ZMod.val_natCast]
  unfold T0 T1 T2
  rw [disjoint_comm, oma_disj _ _ _ (fun j => j < a) (fun i => i < a) hZ hZ, disjoint_comm,
    oma_disj _ _ _ (fun j => j < b - a) (fun i => i < a) hF hZ,
    oma_disj _ _ _ (fun j => j < a) (fun i => a ≤ i ∧ i < b) hZ hL,
    oma_disj _ _ _ (fun j => a ≤ j ∧ j < b) (fun i => a ≤ i ∧ i < b) hL hD, hcv, hsv]
  beta_reduce
  set r := c % (a + b) with hr
  have hm := oma_m2 (b - a + (a + b - r)) (a + b) (by omega)
  constructor
  · rintro (h | h | ⟨h1, h2⟩)
    · by_contra hc
      apply h 0 r (by omega) (by omega) (by omega)
      have := oma_m2 (0 + r) (a + b) (by omega)
      omega
    · by_contra hc
      have hq : (b - a + (a + b - r)) % (a + b) < a + b := Nat.mod_lt _ (by omega)
      apply h 0 (b - a - r) (by omega) (by omega) (by omega)
      have := oma_m2 (0 + (b - a + (a + b - r)) % (a + b)) (a + b) (by omega)
      omega
    · by_contra hc
      apply h2 a (a + r) (by omega) (by omega) (by omega)
      have := oma_m2 (a + r) (a + b) (by omega)
      omega
  · rintro (h | h)
    · right; left
      intro i j hi hj hin heq
      have hq : (b - a + (a + b - r)) % (a + b) < a + b := Nat.mod_lt _ (by omega)
      have := oma_m2 (i + (b - a + (a + b - r)) % (a + b)) (a + b) (by omega)
      omega
    · by_cases h1 : a ≤ r ∧ r ≤ b
      · left
        intro i j hi hj hin heq
        have := oma_m2 (i + r) (a + b) (by omega)
        omega
      · by_cases h2 : r < a
        · right; right
          constructor
          · intro i j hi hj hin heq
            have := oma_m2 (i + r) (a + b) (by omega)
            omega
          · intro i j hi hj hin heq
            have := oma_m2 (i + r) (a + b) (by omega)
            omega
        · right; left
          intro i j hi hj hin heq
          have hq : (b - a + (a + b - r)) % (a + b) < a + b := Nat.mod_lt _ (by omega)
          have := oma_m2 (i + (b - a + (a + b - r)) % (a + b)) (a + b) (by omega)
          omega
