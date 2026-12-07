import OMAReductions.R_Erdos41_erdos_41_R2

section
open Filter Finset

lemma inj {f : ℕ → ℕ} (hf : StrictMono f) (hB : Erdos41.NtupleCondition (Set.range f) 3)
    {i j k i' j' k' : ℕ} (h1 : j < i) (h2 : i < k) (h3 : j' < i') (h4 : i' < k')
    (h : f i + f j + f k' = f i' + f j' + f k) : i = i' ∧ j = j' ∧ k = k' := by
  have hm : (f i ::ₘ f j ::ₘ {f k'} : Multiset ℕ) = f i' ::ₘ f j' ::ₘ {f k} :=
    hB _ _ (by simp [Set.mem_range]) (by simp [Set.mem_range]) (by simp) (by simp) (by simp; omega)
  have a : f k ∈ (f i ::ₘ f j ::ₘ {f k'} : Multiset ℕ) := by rw [hm]; simp
  have b : f i ∈ (f i' ::ₘ f j' ::ₘ {f k} : Multiset ℕ) := by rw [← hm]; simp
  have c : f i' ∈ (f i ::ₘ f j ::ₘ {f k'} : Multiset ℕ) := by rw [hm]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton, hf.injective.eq_iff] at a b c
  have hk : k = k' := by omega
  subst hk
  have hi : i = i' := by omega
  subst hi
  exact ⟨rfl, hf.injective (by omega), rfl⟩

lemma cbd {f : ℕ → ℕ} (hf : StrictMono f) (hB : Erdos41.NtupleCondition (Set.range f) 3)
    (X : ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ p ∈ T, p.2.1 < p.1 ∧ p.1 < p.2.2 ∧ f p.2.2 < f p.1 + f p.2.1 ∧
      f p.1 + f p.2.1 ≤ f p.2.2 + X) : T.card ≤ X := by
  simpa using card_le_card_of_injOn (t := Ioc 0 X) (fun p => f p.1 + f p.2.1 - f p.2.2)
    (fun p hp => by have := hT p hp; simp only [coe_Ioc, Set.mem_Ioc]; omega)
    (fun ⟨i, j, k⟩ hp ⟨i', j', k'⟩ hp' e => by
      have h1 := hT _ hp; have h2 := hT _ hp'; dsimp only at h1 h2 e
      obtain ⟨rfl, rfl, rfl⟩ := inj hf hB h1.1 h1.2.1 h2.1 h2.2.1 (by omega)
      rfl)

lemma cube {f : ℕ → ℕ} (hf : StrictMono f) (hB : Erdos41.NtupleCondition (Set.range f) 3) (q : ℕ) :
    q ^ 3 ≤ 3 * f (3 * q) + 1 := by
  let S := Ico q (2 * q) ×ˢ (range q ×ˢ Ico (2 * q) (3 * q))
  have hc : S.card = q ^ 3 := by
    simp only [S, card_product, Nat.card_Ico, card_range]
    have : 2 * q - q = q := by omega
    have : 3 * q - 2 * q = q := by omega
    rw [‹2 * q - q = q›, ‹3 * q - 2 * q = q›]; ring
  have k : S.card ≤ (range (3 * f (3 * q) + 1)).card :=
    card_le_card_of_injOn (fun p => f p.1 + f p.2.1 + f (3 * q) - f p.2.2)
      (fun ⟨i, j, k⟩ hp => by
        simp only [S, mem_coe, mem_product, mem_Ico, mem_range] at hp ⊢
        have hi := hf.monotone (show i ≤ 3 * q by omega)
        have hj := hf.monotone (show j ≤ 3 * q by omega)
        omega)
      (fun ⟨i, j, k⟩ hp ⟨i', j', k'⟩ hp' e => by
        simp only [S, mem_coe, mem_product, mem_Ico, mem_range] at hp hp'
        dsimp only at e
        have hk1 := hf.monotone (show k ≤ 3 * q by omega)
        have hk2 := hf.monotone (show k' ≤ 3 * q by omega)
        have ⟨rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ k = k' := inj hf hB (by omega) (by omega) (by omega) (by omega) (by omega)
        rfl)
  simpa [hc] using k

lemma Lpos {f : ℕ → ℕ} (hf : StrictMono f) (hB : Erdos41.NtupleCondition (Set.range f) 3) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (f n : ℝ) / ((n : ℝ) + 1) ^ 3) atTop (nhds L)) : 0 < L := by
  have h3 := hL.comp (tendsto_atTop_mono (fun q : ℕ => (by omega : q ≤ 3 * q)) tendsto_id)
  have hv : ∀ᶠ q : ℕ in atTop, (1 / 384 : ℝ) ≤ (f (3 * q) : ℝ) / ((3 * q : ℕ) + 1 : ℝ) ^ 3 := by
    refine eventually_atTop.2 ⟨2, fun q hq => ?_⟩
    have hc := cube hf hB q
    have hq3 : 8 ≤ q ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hq 3)
    have hR : ((3 * q : ℕ) + 1 : ℝ) ^ 3 ≤ 384 * (f (3 * q) : ℝ) := by exact_mod_cast (show (3 * q + 1) ^ 3 ≤ 384 * f (3 * q) by nlinarith)
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith [ge_of_tendsto h3 hv]

lemma bds {f : ℕ → ℕ} {L : ℝ} (hLp : 0 < L)
    (hL : Tendsto (fun n : ℕ => (f n : ℝ) / ((n : ℝ) + 1) ^ 3) atTop (nhds L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ x ≥ N0, (1 - ε) * L * ((x : ℝ) + 1) ^ 3 ≤ (f x : ℝ) ∧
      (f x : ℝ) ≤ (1 + ε) * L * ((x : ℝ) + 1) ^ 3 := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hL (ε * L) (mul_pos hε hLp)
  refine ⟨N0, fun x hx => ?_⟩
  have h := abs_sub_lt_iff.1 (Real.dist_eq _ _ ▸ hN0 x hx)
  have hp : (0 : ℝ) < ((x : ℝ) + 1) ^ 3 := by positivity
  exact ⟨(lt_div_iff₀ hp).1 (by linarith) |>.le, (div_lt_iff₀ hp).1 (by linarith) |>.le⟩

lemma rF2 {K I r N m ε : ℝ} (hKI : K = I + r) (hr : N ≤ 20 * r) (hI : N ≤ 2 * I)
    (hK : K ≤ 3 * N) (hN : 0 ≤ N) (hm : 1 ≤ m) (hmN : 16 * m ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεn : ε * (108 * N ^ 3) ≤ m ^ 3) :
    (1 + ε) * I ^ 3 + (1 + ε) * (m + 1) ^ 3 ≤ (1 - ε) * K ^ 3 := by
  have hI0 : 0 ≤ I := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h1 : 3 * I ^ 2 * r ≤ K ^ 3 - I ^ 3 := by subst hKI; nlinarith [mul_nonneg (mul_nonneg hI0 hr0) hr0, pow_nonneg hr0 3]
  have h2 := mul_le_mul (show N ^ 2 / 4 ≤ I ^ 2 by nlinarith) (show N / 20 ≤ r by linarith) (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI0 (show I ≤ K by linarith) 3) hε0
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hK 3) hε0
  have h6 : (m + 1) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h7 : (16 * m) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ (by linarith) hmN 3
  have h8 := mul_le_mul (show 1 + ε ≤ 2 by linarith) h6 (by positivity) (by norm_num)
  nlinarith

lemma rF1 {K I r N m ε : ℝ} (hKI : K = I + r) (hr : 10 * r ≤ N) (hNK : N ≤ K) (hN : 0 < N)
    (hm : 1 ≤ m) (hmN : 16 * m ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100) :
    (1 + ε) * K ^ 3 + (1 + ε) * (m + 1) ^ 3 < 2 * ((1 - ε) * I ^ 3) := by
  have h1 : (9 / 10 * K) ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h6 : (m + 1) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h7 : (16 * m) ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h8 := mul_le_mul (show 1 + ε ≤ 2 by linarith) h6 (by positivity) (by norm_num)
  have h9 := mul_le_mul_of_nonneg_right (show 1 + ε ≤ 101 / 100 by linarith) (pow_nonneg (show 0 ≤ K by linarith) 3)
  have h10 := mul_le_mul_of_nonneg_right (show 99 / 100 ≤ 1 - ε by linarith) (pow_nonneg (show 0 ≤ I by linarith) 3)
  have : 0 < K ^ 3 := pow_pos (by linarith) 3
  nlinarith

lemma rF3 {A B t N m ε : ℝ} (hAB : B = A + t) (hA : 0 ≤ A) (ht : 0 ≤ t) (hB : B ≤ 2 * N)
    (htm : 54 * t * N ^ 2 ≤ m ^ 3) (hεn : ε * (108 * N ^ 3) ≤ m ^ 3) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hm : 0 ≤ m) :
    (1 + ε) * B ^ 3 ≤ (1 - ε) * A ^ 3 + (1 - ε) * (m + 1) ^ 3 := by
  have hB0 : 0 ≤ B := by linarith
  have h1 : B ^ 3 - A ^ 3 ≤ 3 * t * B ^ 2 := by
    subst hAB; nlinarith [mul_nonneg (mul_nonneg hA ht) ht, pow_nonneg ht 3, mul_nonneg ht (sq_nonneg A)]
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 2) (show 0 ≤ 3 * t by positivity)
  have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA (show A ≤ B by linarith) 3) hε0
  have h10 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 3) hε0
  have h6 : m ^ 3 ≤ (m + 1) ^ 3 := pow_le_pow_left₀ hm (by linarith) 3
  have h11 := mul_le_mul_of_nonneg_right (show 99 / 100 ≤ 1 - ε by linarith) (pow_nonneg (show 0 ≤ m + 1 by linarith) 3)
  have : 0 ≤ m ^ 3 := by positivity
  nlinarith

lemma win {f : ℕ → ℕ} (hf : StrictMono f) {L ε : ℝ} (hLp : 0 < L) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 100) {N0 m n t : ℕ}
    (hb : ∀ x ≥ N0, (1 - ε) * L * ((x : ℝ) + 1) ^ 3 ≤ (f x : ℝ) ∧
      (f x : ℝ) ≤ (1 + ε) * L * ((x : ℝ) + 1) ^ 3)
    (hN : N0 ≤ m) (hm : 5 ≤ m) (hmn : 16 * m ≤ n) (ht1 : 1 ≤ t) (ht : 54 * t * n ^ 2 ≤ m ^ 3)
    (hεn : ε * (108 * (n : ℝ) ^ 3) ≤ (m : ℝ) ^ 3)
    {k r : ℕ} (hk : n < k) (hk2 : k ≤ 2 * n) (hr : n < 20 * r) (hr2 : 10 * r ≤ n) :
    ∃ a : ℕ, a + t ≤ k - r ∧ ∀ j, a ≤ j → j < a + t →
      f k < f (k - r) + f j ∧ f (k - r) + f j ≤ f k + f m := by
  have htn : 20 * t ≤ n := by
    by_contra h; push Not at h
    have := Nat.pow_le_pow_left hmn 3
    have : n ^ 3 < 20 * t * n ^ 2 := by nlinarith [Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (n := 2) (show 0 < n by omega))]
    nlinarith
  set i := k - r
  obtain ⟨hk_lo, hk_hi⟩ := hb k (by omega)
  obtain ⟨hi_lo, hi_hi⟩ := hb i (by omega)
  obtain ⟨hm_lo, hm_hi⟩ := hb m hN
  have hKI : (k : ℝ) + 1 = ((i : ℝ) + 1) + (r : ℝ) := by rw [Nat.cast_sub (by omega : r ≤ k)]; ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : 16 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have F2 : f i + f m ≤ f k := by
    have := mul_le_mul_of_nonneg_left (rF2 hKI (by exact_mod_cast hr.le)
      (by have : (n : ℝ) ≤ 2 * (i : ℝ) + 2 := by exact_mod_cast (show n ≤ 2 * i + 2 by omega)
          linarith)
      (by have : (k : ℝ) ≤ 2 * n := (by exact_mod_cast hk2)
          linarith)
      hnR.le (by linarith) hmnR hε0.le (by linarith) hεn) hLp.le
    exact_mod_cast (show (f i : ℝ) + f m ≤ f k by nlinarith)
  have F1 : f k + f m < 2 * f i := by
    have := mul_lt_mul_of_pos_left (rF1 hKI (by exact_mod_cast hr2)
      (by have : (n : ℝ) < k := by exact_mod_cast hk
          linarith)
      hnR (by linarith) hmnR hε0.le hε1) hLp
    exact_mod_cast (show (f k : ℝ) + f m < 2 * f i by nlinarith)
  have hex : ∃ j, f k - f i < f j := ⟨i, by omega⟩
  classical
  let a := Nat.find hex
  have ha : f k - f i < f a := Nat.find_spec hex
  have hai : a ≤ i := Nat.find_min' hex (by omega)
  have hma : m < a := by
    by_contra h; push_neg at h; have := hf.monotone h; omega
  have ha1 : f (a - 1) ≤ f k - f i := by have := Nat.find_min hex (show a - 1 < a by omega); omega
  have F3 : f (a + t - 1) ≤ f (a - 1) + f m := by
    obtain ⟨hA_lo, hA_hi⟩ := hb (a - 1) (by omega)
    obtain ⟨hB_lo, hB_hi⟩ := hb (a + t - 1) (by omega)
    rw [show ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ a)]; push_cast; ring] at hA_lo hA_hi
    rw [show ((a + t - 1 : ℕ) : ℝ) + 1 = (a : ℝ) + t by rw [Nat.cast_sub (by omega : 1 ≤ a + t)]; push_cast; ring] at hB_lo hB_hi
    have := mul_le_mul_of_nonneg_left (rF3 (B := (a : ℝ) + t) rfl (by positivity) (by positivity)
      (by exact_mod_cast (show a + t ≤ 2 * n by omega)) (by exact_mod_cast ht) hεn hε0.le hε1 (by positivity)) hLp.le
    exact_mod_cast (show (f (a + t - 1) : ℝ) ≤ f (a - 1) + f m by nlinarith)
  have : a + t - 1 < i := hf.lt_iff_lt.1 (by omega)
  refine ⟨a, by omega, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · have := hf.monotone h1; omega
  · have := hf.monotone (show j ≤ a + t - 1 by omega); omega

lemma scales {f : ℕ → ℕ} (hf : StrictMono f) (hB : Erdos41.NtupleCondition (Set.range f) 3)
    (m J X : ℕ) (t : ℕ → ℕ)
    (hg : ∀ s, 4 ≤ s → s < J + 4 → ∀ k r, 2 ^ s * m < k → k ≤ 2 * (2 ^ s * m) →
      2 ^ s * m < 20 * r → 10 * r ≤ 2 ^ s * m →
      ∃ a, a + t s ≤ k - r ∧ ∀ j, a ≤ j → j < a + t s →
        f k < f (k - r) + f j ∧ f (k - r) + f j ≤ f k + X) :
    ∑ s ∈ Ico 4 (J + 4), (2 ^ s * m) * ((2 ^ s * m) / 10 - (2 ^ s * m) / 20) * t s ≤ X := by
  classical
  have hex : ∀ s k r, ∃ a, (4 ≤ s ∧ s < J + 4 ∧ 2 ^ s * m < k ∧ k ≤ 2 * (2 ^ s * m) ∧
      2 ^ s * m < 20 * r ∧ 10 * r ≤ 2 ^ s * m) → a + t s ≤ k - r ∧ ∀ j, a ≤ j → j < a + t s →
        f k < f (k - r) + f j ∧ f (k - r) + f j ≤ f k + X := fun s k r => by
    by_cases h : 4 ≤ s ∧ s < J + 4 ∧ 2 ^ s * m < k ∧ k ≤ 2 * (2 ^ s * m) ∧ 2 ^ s * m < 20 * r ∧ 10 * r ≤ 2 ^ s * m
    · obtain ⟨a, ha⟩ := hg s h.1 h.2.1 k r h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2; exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using hex
  let N (s : ℕ) := 2 ^ s * m
  let B s k r := (Ico (a s k r) (a s k r + t s)).image (fun j => (k - r, j, k))
  let C s k := (Ioc (N s / 20) (N s / 10)).biUnion (B s k)
  let D s := (Ioc (N s) (2 * N s)).biUnion (C s)
  let T := (Ico 4 (J + 4)).biUnion D
  have hBm : ∀ s k r p, p ∈ B s k r → p.2.2 = k ∧ p.1 = k - r := fun s k r p hp => by
    obtain ⟨j, _, rfl⟩ := mem_image.1 hp; exact ⟨rfl, rfl⟩
  have hCm : ∀ s k p, p ∈ C s k → p.2.2 = k := fun s k p hp => by
    obtain ⟨r, _, hp⟩ := mem_biUnion.1 hp; exact (hBm s k r p hp).1
  have hC : ∀ s k, N s < k → (C s k).card = (N s / 10 - N s / 20) * t s := fun s k hk => by
    rw [card_biUnion]
    · rw [sum_congr rfl (g := fun _ => t s) fun r _ => by
        dsimp only [B]; rw [card_image_of_injective _ (fun _ _ h => by simpa using h), Nat.card_Ico, Nat.add_sub_cancel_left],
        sum_const, Nat.card_Ioc, smul_eq_mul]
    · intro r1 hr1 r2 hr2 hne
      rw [Function.onFun, disjoint_left]
      intro p h1 h2
      have := hBm s k r1 p h1; have := hBm s k r2 p h2
      have := le_trans (mem_Ioc.1 hr1).2 (Nat.div_le_self (N s) 10)
      have := le_trans (mem_Ioc.1 hr2).2 (Nat.div_le_self (N s) 10)
      omega
  have hD : ∀ s, (D s).card = N s * ((N s / 10 - N s / 20) * t s) := fun s => by
    rw [card_biUnion]
    · rw [sum_congr rfl fun k hk => hC s k (mem_Ioc.1 hk).1, sum_const, Nat.card_Ioc, smul_eq_mul]
      congr 1; omega
    · intro k1 _ k2 _ hne
      rw [Function.onFun, disjoint_left]
      exact fun p h1 h2 => hne ((hCm s k1 p h1).symm.trans (hCm s k2 p h2))
  have hTcard : T.card = ∑ s ∈ Ico 4 (J + 4), N s * ((N s / 10 - N s / 20) * t s) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun s _ => hD s
    · intro s1 _ s2 _ hne
      rw [Function.onFun, disjoint_left]
      intro p h1 h2
      obtain ⟨k1, hk1, h1⟩ := mem_biUnion.1 h1
      obtain ⟨k2, hk2, h2⟩ := mem_biUnion.1 h2
      have e : k1 = k2 := (hCm s1 k1 p h1).symm.trans (hCm s2 k2 p h2)
      rw [mem_Ioc] at hk1 hk2
      have mono : ∀ u v, u < v → 2 * N u ≤ N v := fun u v huv => by
        have : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) huv
        rw [pow_succ] at this; dsimp [N]; nlinarith [Nat.zero_le m]
      rcases Nat.lt_or_gt_of_ne hne with h | h <;> have := mono _ _ h <;> omega
  have hle := cbd hf hB X T fun p hp => by
    simp only [T, D, C, B, mem_biUnion, mem_image, mem_Ioc, mem_Ico] at hp
    obtain ⟨s, ⟨hs1, hs2⟩, k, ⟨hk1, hk2⟩, r, ⟨hr1, hr2⟩, j, ⟨hj1, hj2⟩, rfl⟩ := hp
    dsimp only [N] at hk1 hk2 hr1 hr2
    obtain ⟨hA1, hA2⟩ := ha s k r ⟨hs1, hs2, hk1, hk2, by omega, by omega⟩
    obtain ⟨v1, v2⟩ := hA2 j hj1 hj2
    dsimp only; exact ⟨by omega, by omega, v1, v2⟩
  rw [hTcard] at hle
  exact (sum_congr rfl fun s _ => by dsimp [N]; ring).trans_le hle

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R2.H1 := by
  intro f hf hB _ _ ⟨L, hL⟩
  have hLp := Lpos hf hB hL
  obtain ⟨J, hJ⟩ := exists_nat_gt (17280 * L)
  set ε : ℝ := 1 / (108 * 8 ^ (J + 5))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by have : (1 : ℝ) ≤ 8 ^ (J + 5) := one_le_pow₀ (by norm_num); linarith)
  obtain ⟨N0, hb⟩ := bds hLp hL hε0
  set M := 4 ^ (J + 4) * (N0 + 5)
  set m := 1080 * M
  have hMpos : 0 < M := by positivity
  have h41 : 1 ≤ 4 ^ (J + 4) := Nat.one_le_pow _ _ (by norm_num)
  have hmM : N0 + 5 ≤ m := by dsimp [m, M]; nlinarith
  have key := scales hf hB m J (f m) (fun s => m / (54 * 4 ^ s)) fun s hs4 hsJ k r hk hk2 hr hr2 => by
    have h4 : (4 : ℕ) ^ s = 2 ^ s * 2 ^ s := by rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hpow : (4 : ℕ) ^ s ≤ 4 ^ (J + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine win hf hLp hε0 hε1 hb (by omega) (by omega) ?_ ?_ ?_ ?_ hk hk2 hr hr2
    · exact Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) hs4 : 2 ^ 4 ≤ 2 ^ s)
    · rw [Nat.one_le_div_iff (by positivity)]; dsimp [m, M]; nlinarith
    · have hd := Nat.div_mul_le_self m (54 * 4 ^ s)
      calc 54 * (m / (54 * 4 ^ s)) * (2 ^ s * m) ^ 2
          = (m / (54 * 4 ^ s) * (54 * 4 ^ s)) * m ^ 2 := by rw [h4]; ring
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hd
        _ = m ^ 3 := by ring
    · have h8 : ((2 : ℝ) ^ s) ^ 3 ≤ 8 ^ (J + 5) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact pow_le_pow_right₀ (by norm_num) (by omega)
      push_cast; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h8 (show (0 : ℝ) ≤ (m : ℝ) ^ 3 by positivity)]
  have hsum : ∑ s ∈ Ico 4 (J + 4), (2 ^ s * m) * ((2 ^ s * m) / 10 - (2 ^ s * m) / 20) * (m / (54 * 4 ^ s)) =
      J * (1080 ^ 2 * M ^ 3) := by
    have heq : ∑ s ∈ Ico 4 (J + 4), (2 ^ s * m) * ((2 ^ s * m) / 10 - (2 ^ s * m) / 20) * (m / (54 * 4 ^ s)) =
        ∑ _s ∈ Ico 4 (J + 4), 1080 ^ 2 * M ^ 3 := sum_congr rfl fun s hs => by
      obtain ⟨d, hd⟩ : ∃ d, J + 4 = s + d := ⟨J + 4 - s, by have := (mem_Ico.1 hs).2; omega⟩
      have hM : M = 4 ^ s * 4 ^ d * (N0 + 5) := by dsimp [M]; rw [hd, pow_add]
      have h4 : (4 : ℕ) ^ s = 2 ^ s * 2 ^ s := by rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      have e1 : (2 ^ s * m) / 10 = 2 ^ s * (108 * M) := Nat.div_eq_of_eq_mul_left (by norm_num) (by dsimp [m]; ring)
      have e2 : (2 ^ s * m) / 20 = 2 ^ s * (54 * M) := Nat.div_eq_of_eq_mul_left (by norm_num) (by dsimp [m]; ring)
      have e3 : m / (54 * 4 ^ s) = 20 * 4 ^ d * (N0 + 5) := Nat.div_eq_of_eq_mul_left (by positivity) (by dsimp [m]; rw [hM]; ring)
      have e4 : 2 ^ s * (108 * M) - 2 ^ s * (54 * M) = 2 ^ s * (54 * M) := by
        have : 2 ^ s * (108 * M) = 2 ^ s * (54 * M) + 2 ^ s * (54 * M) := by ring
        omega
      rw [e1, e2, e3, e4]; dsimp [m]; rw [hM, h4]; ring
    rw [heq]; simp
  rw [hsum] at key
  have hub := (hb m (by omega)).2
  have keyR : (J : ℝ) * (1080 ^ 2 * (M : ℝ) ^ 3) ≤ (f m : ℝ) := by exact_mod_cast key
  have hw1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  rw [show (m : ℝ) = 1080 * M by dsimp [m]; push_cast; ring] at hub
  have h1 : (1080 * (M : ℝ) + 1) ^ 3 ≤ (1081 * M) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : (1 + ε) * L * (1080 * (M : ℝ) + 1) ^ 3 ≤ (1 + 1 / 100) * L * (1081 * M) ^ 3 := by gcongr
  have h3 : (J : ℝ) * 1080 ^ 2 ≤ (1 + 1 / 100) * L * 1081 ^ 3 :=
    le_of_mul_le_mul_right (by nlinarith : (J : ℝ) * 1080 ^ 2 * (M : ℝ) ^ 3 ≤ (1 + 1 / 100) * L * 1081 ^ 3 * (M : ℝ) ^ 3) (by positivity)
  nlinarith

end
