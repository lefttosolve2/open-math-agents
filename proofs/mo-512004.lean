import OMAStatements.S_mo_512004

namespace OMA.P_mo_512004

open OMA.S_mo_512004

private lemma sum_comm_rat {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (F : α → β → ℚ) :
    ∑ a ∈ s, ∑ b ∈ t, F a b = ∑ b ∈ t, ∑ a ∈ s, F a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

private lemma sum_mul_rat {α : Type} [DecidableEq α] (s : Finset α) (F : α → ℚ) (c : ℚ) :
    (∑ a ∈ s, F a) * c = ∑ a ∈ s, F a * c := by
  induction s using Finset.induction_on with
  | empty => simp [Rat.zero_mul]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Rat.add_mul, ih]

private lemma mul_sum_rat {α : Type} [DecidableEq α] (c : ℚ) (s : Finset α) (F : α → ℚ) :
    c * ∑ a ∈ s, F a = ∑ a ∈ s, c * F a := by
  induction s using Finset.induction_on with
  | empty => simp [Rat.mul_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Rat.mul_add, ih]

private lemma sum_range_reflect (n : ℕ) (F : ℕ → ℚ) :
    ∑ a ∈ Finset.range (n + 1), F a = ∑ a ∈ Finset.range (n + 1), F (n - a) := by
  refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha ⊢
    omega
  · intro a ha b hb h
    rw [Finset.mem_range] at ha hb
    omega
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨n - b, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro a ha
    rw [Finset.mem_range] at ha
    have hsub : n - (n - a) = a := by omega
    rw [hsub]

private lemma sum_range_triple (n : ℕ) (F : ℕ → ℕ → ℕ → ℚ) :
    ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (a + 1), F c (a - c) (n - a) =
    ∑ c ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n - c + 1), F c d (n - c - d) := by
  have h1 : ∀ a ∈ Finset.range (n + 1),
      ∑ c ∈ Finset.range (a + 1), F c (a - c) (n - a) =
      ∑ c ∈ Finset.range (n + 1), if c ≤ a then F c (a - c) (n - a) else 0 := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [Finset.sum_congr rfl h1, sum_comm_rat]
  refine Finset.sum_congr rfl ?_
  intro c hc
  rw [Finset.mem_range] at hc
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => a - c) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    omega
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    omega
  · intro d hd
    rw [Finset.mem_range] at hd
    refine ⟨c + d, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hsub : n - c - (a - c) = n - a := by omega
    rw [hsub]

private lemma fpsMul_assoc (f g h : FPS2) :
    fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext ⟨i, j⟩
  unfold fpsMul
  simp only [sum_mul_rat, mul_sum_rat]
  calc ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          f (c, d) * g (a - c, b - d) * h (i - a, j - b)
      = ∑ a ∈ Finset.range (i + 1), ∑ c ∈ Finset.range (a + 1),
        ∑ b ∈ Finset.range (j + 1), ∑ d ∈ Finset.range (b + 1),
          f (c, d) * g (a - c, b - d) * h (i - a, j - b) := by
        refine Finset.sum_congr rfl (fun a _ => sum_comm_rat _ _ _)
    _ = ∑ c ∈ Finset.range (i + 1), ∑ a' ∈ Finset.range (i - c + 1),
        ∑ b ∈ Finset.range (j + 1), ∑ d ∈ Finset.range (b + 1),
          f (c, d) * g (a', b - d) * h (i - c - a', j - b) :=
        sum_range_triple i (fun c a' r =>
          ∑ b ∈ Finset.range (j + 1), ∑ d ∈ Finset.range (b + 1),
            f (c, d) * g (a', b - d) * h (r, j - b))
    _ = ∑ c ∈ Finset.range (i + 1), ∑ a' ∈ Finset.range (i - c + 1),
        ∑ d ∈ Finset.range (j + 1), ∑ b' ∈ Finset.range (j - d + 1),
          f (c, d) * g (a', b') * h (i - c - a', j - d - b') := by
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a' _ => ?_))
        exact sum_range_triple j (fun d b' s => f (c, d) * g (a', b') * h (i - c - a', s))
    _ = ∑ c ∈ Finset.range (i + 1), ∑ d ∈ Finset.range (j + 1),
        ∑ a' ∈ Finset.range (i - c + 1), ∑ b' ∈ Finset.range (j - d + 1),
          f (c, d) * (g (a', b') * h (i - c - a', j - d - b')) := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [sum_comm_rat]
        refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun a' _ =>
          Finset.sum_congr rfl (fun b' _ => mul_assoc _ _ _)))

private lemma fpsMul_comm (f g : FPS2) : fpsMul f g = fpsMul g f := by
  funext ⟨i, j⟩
  unfold fpsMul
  rw [sum_range_reflect i]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_range] at ha
  rw [sum_range_reflect j]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Finset.mem_range] at hb
  have ha' : i - (i - a) = a := by omega
  have hb' : j - (j - b) = b := by omega
  rw [ha', hb', mul_comm]

private lemma fpsMul_monom_left (a b : ℕ) (g : FPS2) (p : ℕ × ℕ) :
    fpsMul (fpsMonom a b) g p = if a ≤ p.1 ∧ b ≤ p.2 then g (p.1 - a, p.2 - b) else 0 := by
  unfold fpsMul fpsMonom
  by_cases h : a ≤ p.1 ∧ b ≤ p.2
  · rw [if_pos h]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy
        simp [hy]
      · intro hb
        exfalso
        apply hb
        rw [Finset.mem_range]
        omega
    · intro x _ hx
      refine Finset.sum_eq_zero (fun y _ => ?_)
      simp [hx]
    · intro ha
      exfalso
      apply ha
      rw [Finset.mem_range]
      omega
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => ?_))
    rw [Finset.mem_range] at hx hy
    have hne : ¬ (x = a ∧ y = b) := by omega
    simp [hne]

private lemma fpsMul_one_left (f : FPS2) : fpsMul fpsOne f = f := by
  funext ⟨i, j⟩
  have heq : fpsOne = fpsMonom 0 0 := rfl
  rw [heq, fpsMul_monom_left]
  simp

private lemma fpsMul_add_right (f g h : FPS2) :
    fpsMul f (fpsAdd g h) = fpsAdd (fpsMul f g) (fpsMul f h) := by
  funext ⟨i, j⟩
  unfold fpsMul fpsAdd
  simp only [Rat.mul_add, Finset.sum_add_distrib]

private lemma fpsMul_monom_monom (a b c d : ℕ) :
    fpsMul (fpsMonom a b) (fpsMonom c d) = fpsMonom (a + c) (b + d) := by
  funext ⟨i, j⟩
  rw [fpsMul_monom_left]
  unfold fpsMonom
  by_cases h1 : a ≤ i ∧ b ≤ j
  · rw [if_pos h1]
    by_cases h2 : i - a = c ∧ j - b = d
    · have h3 : i = a + c ∧ j = b + d := by omega
      simp [h3]
    · have h3 : ¬ (i = a + c ∧ j = b + d) := by omega
      simp [h2, h3]
  · rw [if_neg h1]
    have h3 : ¬ (i = a + c ∧ j = b + d) := by omega
    simp [h3]

private lemma veronese_mul_closed (n : ℕ) {f g : FPS2}
    (hf : InVeroneseRing n f) (hg : InVeroneseRing n g) :
    InVeroneseRing n (fpsMul f g) := by
  intro i j hndvd
  unfold fpsMul
  refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb => ?_))
  rw [Finset.mem_range] at ha hb
  by_cases h1 : n ∣ a + b
  · have h2 : ¬ (n ∣ (i - a) + (j - b)) := by
      intro hd
      apply hndvd
      have hsum : (a + b) + ((i - a) + (j - b)) = i + j := by omega
      rw [← hsum]
      exact Nat.dvd_add h1 hd
    rw [hg (i - a) (j - b) h2, Rat.mul_zero]
  · rw [hf a b h1, Rat.zero_mul]

private lemma veroneseGen_in_maxIdeal (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) :
    InMaxIdeal n (veroneseGen n r) := by
  refine ⟨?_, ?_⟩
  · intro i j hndvd
    unfold veroneseGen fpsMonom
    have hne : ¬ (i = n - r ∧ j = r) := by
      rintro ⟨hi, hj⟩
      apply hndvd
      have hsum : i + j = n := by omega
      exact hsum ▸ dvd_refl n
    simp [hne]
  · unfold veroneseGen fpsMonom
    have hne : ¬ (0 = n - r ∧ 0 = r) := by omega
    simp [hne]

private lemma maxIdeal_vanishes_below_n {n : ℕ} {f : FPS2}
    (hf : InMaxIdeal n f) {i j : ℕ} (hij : i + j < n) : f (i, j) = 0 := by
  by_cases h0 : i + j = 0
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj
    exact hf.2
  · apply hf.1 i j
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega

private lemma maxIdeal_mul_vanishes_below_2n {n : ℕ} {g h : FPS2}
    (hg : InMaxIdeal n g) (hh : InMaxIdeal n h) {i j : ℕ} (hij : i + j < 2 * n) :
    fpsMul g h (i, j) = 0 := by
  unfold fpsMul
  refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb => ?_))
  rw [Finset.mem_range] at ha hb
  by_cases hab : a + b < n
  · rw [maxIdeal_vanishes_below_n hg hab, Rat.zero_mul]
  · have hrem : (i - a) + (j - b) < n := by omega
    rw [maxIdeal_vanishes_below_n hh hrem, Rat.mul_zero]

lemma part1_chart_and_graded :
    ∀ n : ℕ, 1 ≤ n →
      (∀ m a : ℕ, a ≤ m * n →
        n ∣ (chartToExp n (m, a)).1 + (chartToExp n (m, a)).2 ∧
        expToChart n (chartToExp n (m, a)) = (m, a)) ∧
      (∀ i j : ℕ, n ∣ i + j →
        (expToChart n (i, j)).2 ≤ (expToChart n (i, j)).1 * n ∧
        chartToExp n (expToChart n (i, j)) = (i, j)) ∧
      (∀ m : ℕ,
        (∀ r : Fin (m * n + 1), (m * n - r.1) + r.1 = m * n) ∧
        (∀ i j : ℕ, i + j = m * n → ∃! r : Fin (m * n + 1), m * n - r.1 = i ∧ r.1 = j)) := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro m a ha
    unfold chartToExp expToChart
    have hsum : m * n - a + a = m * n := by omega
    refine ⟨?_, ?_⟩
    · rw [hsum]
      exact Nat.dvd_mul_left n m
    · rw [hsum, Nat.mul_div_cancel m (by omega)]
  · intro i j hd
    unfold chartToExp expToChart
    have hmul : (i + j) / n * n = i + j := Nat.div_mul_cancel hd
    refine ⟨?_, ?_⟩
    · rw [hmul]
      omega
    · rw [hmul]
      apply Prod.ext
      · omega
      · rfl
  · intro m
    refine ⟨?_, ?_⟩
    · intro r
      have hr : r.1 ≤ m * n := by omega
      omega
    · intro i j hij
      refine ⟨⟨j, by omega⟩, ⟨by dsimp; omega, rfl⟩, ?_⟩
      intro r hr
      exact Fin.ext hr.2

lemma part2_ring_structure :
    (∀ f g h : FPS2, fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h)) ∧
    (∀ f g : FPS2, fpsMul f g = fpsMul g f) ∧
    (∀ f : FPS2, fpsMul fpsOne f = f) ∧
    (∀ f g h : FPS2, fpsMul f (fpsAdd g h) = fpsAdd (fpsMul f g) (fpsMul f h)) ∧
    (∀ n : ℕ, InVeroneseRing n fpsZero ∧ InVeroneseRing n fpsOne ∧
      (∀ f g : FPS2, InVeroneseRing n f → InVeroneseRing n g →
        InVeroneseRing n (fpsAdd f g) ∧ InVeroneseRing n (fpsNeg f) ∧
        InVeroneseRing n (fpsMul f g))) ∧
    (∀ f : FPS2, InVeroneseRing 1 f) := by
  refine ⟨fpsMul_assoc, fpsMul_comm, fpsMul_one_left, fpsMul_add_right, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _
      rfl
    · intro i j hndvd
      unfold fpsOne
      have hne : ¬ (i = 0 ∧ j = 0) := by
        rintro ⟨rfl, rfl⟩
        exact hndvd (dvd_zero n)
      simp [hne]
    · intro f g hf hg
      refine ⟨?_, ?_, veronese_mul_closed n hf hg⟩
      · intro i j hndvd
        unfold fpsAdd
        rw [hf i j hndvd, hg i j hndvd, add_zero]
      · intro i j hndvd
        unfold fpsNeg
        rw [hf i j hndvd, neg_zero]
  · intro f i j hndvd
    exact absurd (Nat.one_dvd (i + j)) hndvd

lemma part3_veronese_minors :
    ∀ n r s r' s' : ℕ, r ≤ n → s ≤ n → r' ≤ n → s' ≤ n → r + s = r' + s' →
      fpsMul (veroneseGen n r) (veroneseGen n s) =
        fpsMul (veroneseGen n r') (veroneseGen n s') := by
  intro n r s r' s' hr hs hr' hs' hsum
  unfold veroneseGen
  rw [fpsMul_monom_monom, fpsMul_monom_monom]
  have h1 : (n - r) + (n - s) = (n - r') + (n - s') := by omega
  rw [h1, hsum]

lemma part5_maxIdealSq_decomp (n : ℕ) (hn : 1 ≤ n) (f : FPS2)
    (hf : InVeroneseRing n f) (hvan : ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) :
    ∃ h0 hn' : FPS2, InMaxIdeal n h0 ∧ InMaxIdeal n hn' ∧
      f = fpsAdd (fpsMul (veroneseGen n 0) h0) (fpsMul (veroneseGen n n) hn') := by
  let h0 : FPS2 := fun p => f (p.1 + n, p.2)
  let hn' : FPS2 := fun p => if p.1 < n then f (p.1, p.2 + n) else 0
  have hh0 : InMaxIdeal n h0 := by
    refine ⟨?_, ?_⟩
    · intro a b hndvd
      apply hf (a + n) b
      intro hd
      apply hndvd
      have hsum : (a + b) + n = (a + n) + b := by omega
      rw [← hsum] at hd
      exact (Nat.dvd_add_left (dvd_refl n)).mp hd
    · simpa [h0] using hvan n 0 (by omega)
  have hhn : InMaxIdeal n hn' := by
    refine ⟨?_, ?_⟩
    · intro a b hndvd
      by_cases ha : a < n
      · simp only [hn', if_pos ha]
        apply hf a (b + n)
        intro hd
        apply hndvd
        have hsum : (a + b) + n = a + (b + n) := by omega
        rw [← hsum] at hd
        exact (Nat.dvd_add_left (dvd_refl n)).mp hd
      · simp only [hn', if_neg ha]
    · simp only [hn', if_pos (by omega : 0 < n)]
      simpa using hvan 0 n (by omega)
  refine ⟨h0, hn', hh0, hhn, ?_⟩
  funext ⟨i, j⟩
  unfold fpsAdd veroneseGen
  rw [fpsMul_monom_left, fpsMul_monom_left]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.zero_le, true_and, and_true, Nat.sub_zero]
  by_cases hi : n ≤ i
  · have hnot : ¬ (i < n) := by omega
    rw [if_pos hi]
    by_cases hj : n ≤ j
    · rw [if_pos hj]
      simp only [h0, hn', if_neg hnot, add_zero]
      have heq : i - n + n = i := by omega
      rw [heq]
    · rw [if_neg hj]
      simp only [h0, add_zero]
      have heq : i - n + n = i := by omega
      rw [heq]
  · have hilt : i < n := by omega
    rw [if_neg hi, zero_add]
    by_cases hj : n ≤ j
    · rw [if_pos hj]
      simp only [hn', if_pos hilt]
      have heq : j - n + n = j := by omega
      rw [heq]
    · rw [if_neg hj]
      exact hvan i j (by omega)

lemma part5_maxIdealSq :
    ∀ n : ℕ, 1 ≤ n → ∀ f : FPS2, InVeroneseRing n f →
      (InMaxIdealSq n f ↔ ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) ∧
      ((∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) →
        ∃ h0 hn : FPS2, InMaxIdeal n h0 ∧ InMaxIdeal n hn ∧
          f = fpsAdd (fpsMul (veroneseGen n 0) h0) (fpsMul (veroneseGen n n) hn)) := by
  intro n hn f hf
  refine ⟨?_, part5_maxIdealSq_decomp n hn f hf⟩
  constructor
  · rintro ⟨k, g, h, hg, hh, rfl⟩ i j hij
    refine Finset.sum_eq_zero (fun idx _ => ?_)
    exact maxIdeal_mul_vanishes_below_2n (hg idx) (hh idx) hij
  · intro hvan
    rcases part5_maxIdealSq_decomp n hn f hf hvan with ⟨h0, hn', hh0, hhn, hdecomp⟩
    refine ⟨2, fun idx => if idx.1 = 0 then veroneseGen n 0 else veroneseGen n n,
      fun idx => if idx.1 = 0 then h0 else hn', ?_, ?_, ?_⟩
    · intro idx
      by_cases hidx : idx.1 = 0
      · simp only [if_pos hidx]
        exact veroneseGen_in_maxIdeal n 0 hn (Nat.zero_le n)
      · simp only [if_neg hidx]
        exact veroneseGen_in_maxIdeal n n hn (le_refl n)
    · intro idx
      by_cases hidx : idx.1 = 0
      · simp only [if_pos hidx]
        exact hh0
      · simp only [if_neg hidx]
        exact hhn
    · funext p
      rw [hdecomp]
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      rfl

lemma part6_cotangent_and_castelnuovo :
    ∀ n : ℕ, 1 ≤ n →
      (∀ f g : FPS2, degNMap n (fpsAdd f g) = fun r => degNMap n f r + degNMap n g r) ∧
      (∀ (c : ℚ) (f : FPS2), degNMap n (fpsSmul c f) = fun r => c * degNMap n f r) ∧
      (∀ v : Fin (n + 1) → ℚ, InMaxIdeal n (degNSection n v) ∧
        degNMap n (degNSection n v) = v) ∧
      (∀ f : FPS2, InMaxIdeal n f → (degNMap n f = (fun _ => 0) ↔ InMaxIdealSq n f)) ∧
      (n + 1 = 2 ↔ n = 1) := by
  intro n hn
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, by omega⟩
  · intro v
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i j hndvd
        unfold degNSection
        refine Finset.sum_eq_zero (fun r _ => ?_)
        unfold fpsSmul
        rw [(veroneseGen_in_maxIdeal n r.1 hn (by omega)).1 i j hndvd, Rat.mul_zero]
      · unfold degNSection
        refine Finset.sum_eq_zero (fun r _ => ?_)
        unfold fpsSmul
        rw [(veroneseGen_in_maxIdeal n r.1 hn (by omega)).2, Rat.mul_zero]
    · funext r
      unfold degNMap degNSection
      rw [Finset.sum_eq_single r]
      · simp [fpsSmul, veroneseGen, fpsMonom]
      · intro s _ hsr
        have hne : ¬ (n - r.1 = n - s.1 ∧ r.1 = s.1) := by
          rintro ⟨_, h2⟩
          exact hsr (Fin.ext h2.symm)
        simp [fpsSmul, veroneseGen, fpsMonom, hne]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
  · intro f hf
    rw [(part5_maxIdealSq n hn f hf.1).1]
    constructor
    · intro hdeg i j hij
      by_cases hlt : i + j < n
      · exact maxIdeal_vanishes_below_n hf hlt
      · by_cases heq : i + j = n
        · have hj : j < n + 1 := by omega
          have hi : n - j = i := by omega
          have hval := congrArg (fun g : Fin (n + 1) → ℚ => g ⟨j, hj⟩) hdeg
          simpa [degNMap, hi] using hval
        · apply hf.1 i j
          intro hd
          rcases hd with ⟨k, hk⟩
          have hk0 : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
          rcases hk0 with rfl | rfl | hk2
          · omega
          · omega
          · have hge : 2 * n ≤ n * k := by
              calc 2 * n = n * 2 := by omega
                _ ≤ n * k := Nat.mul_le_mul_left n hk2
            omega
    · intro hvan
      funext r
      unfold degNMap
      apply hvan (n - r.1) r.1
      omega

end OMA.P_mo_512004

open OMA.S_mo_512004 OMA.P_mo_512004 in
theorem OMA.solution : type_of% @OMA.S_mo_512004.main := by
  refine ⟨part1_chart_and_graded, part2_ring_structure, part3_veronese_minors, ?_,
    part5_maxIdealSq, part6_cotangent_and_castelnuovo, ?_⟩
  · exact part3_veronese_minors 2 0 2 1 1 (by omega) (by omega) (by omega) (by omega) rfl
  · intro n k hn hk
    refine ⟨?_, Nat.zero_le _⟩
    have h1 : 1 ≤ k * n := Nat.mul_le_mul hk hn
    omega
