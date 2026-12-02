import OMAStatements.S_mo_477117

namespace OMA.P_mo_477117

open OMA.S_mo_477117 MeasureTheory

/-- Ternary Cantor map sending `b : ℕ → Bool` to `∑_{n=0}^∞ (if b n then 2 else 0) / 3^{n+1}`. -/
noncomputable def cantorMap (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, (if b n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)

lemma summable_cantorTerm (b : ℕ → Bool) :
    Summable (fun n : ℕ => (if b n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)) := by
  have hgeo : Summable (fun n : ℕ => (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ n)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hgeo
  split_ifs
  · rw [pow_succ', one_div, inv_pow]; ring_nf; rfl
  · rw [zero_div]; positivity

lemma cantorTerm_nonneg (b : ℕ → Bool) (n : ℕ) :
    0 ≤ (if b n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1) := by
  split_ifs <;> positivity

lemma cantorMap_mem_Icc (b : ℕ → Bool) : cantorMap b ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg (cantorTerm_nonneg b)
  · have hsum : (∑' n : ℕ, (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ n)) = 1 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [← hsum]
    refine (summable_cantorTerm b).tsum_le_tsum (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    split_ifs
    · rw [pow_succ', one_div, inv_pow]; ring_nf; rfl
    · rw [zero_div]; positivity

lemma cantor_tail_le (b : ℕ → Bool) (k : ℕ) :
    (∑' m : ℕ, (if b (m + k) then (2 : ℝ) else 0) / (3 : ℝ) ^ (m + k + 1)) ≤ 1 / (3 : ℝ) ^ k := by
  have hsum : (∑' m : ℕ, (2 / 3 ^ (k + 1) : ℝ) * ((1 / 3 : ℝ) ^ m)) = 1 / (3 : ℝ) ^ k := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
    field_simp
    ring
  have hs1 : Summable (fun m : ℕ => (if b (m + k) then (2 : ℝ) else 0) / (3 : ℝ) ^ (m + k + 1)) :=
    (summable_cantorTerm b).comp_injective (add_left_injective k)
  have hs2 : Summable (fun m : ℕ => (2 / 3 ^ (k + 1) : ℝ) * ((1 / 3 : ℝ) ^ m)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← hsum]
  refine hs1.tsum_le_tsum (fun m => ?_) hs2
  split_ifs
  · have heq : (3 : ℝ) ^ (m + k + 1) = (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [heq, one_div, inv_pow]; ring_nf; rfl
  · rw [zero_div]; positivity

lemma cantorMap_eq_sum_add_tail (b : ℕ → Bool) (k : ℕ) :
    cantorMap b =
      (∑ n ∈ Finset.range k, (if b n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)) +
      (∑' m : ℕ, (if b (m + k) then (2 : ℝ) else 0) / (3 : ℝ) ^ (m + k + 1)) := by
  unfold cantorMap
  rw [← (summable_cantorTerm b).sum_add_tsum_nat_add k]

lemma cantorMap_injective : Function.Injective cantorMap := by
  intro b1 b2 h
  by_contra hne
  have hex : ∃ n : ℕ, b1 n ≠ b2 n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let k := Nat.find hex
  have hk_ne : b1 k ≠ b2 k := Nat.find_spec hex
  have hk_lt : ∀ n < k, b1 n = b2 n := fun n hn => by
    by_contra hne'
    exact Nat.find_min hex hn hne'
  have h1 := cantorMap_eq_sum_add_tail b1 (k + 1)
  have h2 := cantorMap_eq_sum_add_tail b2 (k + 1)
  rw [Finset.sum_range_succ] at h1 h2
  have hpref : (∑ n ∈ Finset.range k, (if b1 n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)) =
      (∑ n ∈ Finset.range k, (if b2 n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)) := by
    refine Finset.sum_congr rfl fun n hn => by rw [hk_lt n (Finset.mem_range.mp hn)]
  have ht1_nn : 0 ≤ ∑' m : ℕ, (if b1 (m + (k + 1)) then (2 : ℝ) else 0) / (3 : ℝ) ^ (m + (k + 1) + 1) :=
    tsum_nonneg fun m => cantorTerm_nonneg b1 (m + (k + 1))
  have ht2_nn : 0 ≤ ∑' m : ℕ, (if b2 (m + (k + 1)) then (2 : ℝ) else 0) / (3 : ℝ) ^ (m + (k + 1) + 1) :=
    tsum_nonneg fun m => cantorTerm_nonneg b2 (m + (k + 1))
  have ht1_le := cantor_tail_le b1 (k + 1)
  have ht2_le := cantor_tail_le b2 (k + 1)
  have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (k + 1) := by positivity
  have h2eq : (2 : ℝ) / (3 : ℝ) ^ (k + 1) = 2 * (1 / (3 : ℝ) ^ (k + 1)) := by ring
  cases hb1 : b1 k <;> cases hb2 : b2 k
  · exact hk_ne (by rw [hb1, hb2])
  · rw [hb1] at h1
    rw [hb2] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, zero_div, add_zero] at h1
    simp only [↓reduceIte] at h2
    linarith
  · rw [hb1] at h1
    rw [hb2] at h2
    simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, zero_div, add_zero] at h2
    linarith
  · exact hk_ne (by rw [hb1, hb2])

/-- The ternary Cantor set `Set.range cantorMap`. -/
def cantorSet : Set ℝ := Set.range cantorMap

lemma cantorSet_uncountable : ¬ cantorSet.Countable := by
  intro hc
  have h1 : Countable (ℕ → Bool) := by
    have hbij : Function.Injective (fun b : ℕ → Bool => (⟨cantorMap b, ⟨b, rfl⟩⟩ : cantorSet)) := by
      intro a b hab
      exact cantorMap_injective (congr_arg Subtype.val hab)
    have : Countable cantorSet := hc.to_subtype
    exact hbij.countable
  rcases h1 with ⟨g, hg⟩
  classical
  let d : ℕ → Bool := fun n => if h : ∃ b : ℕ → Bool, g b = n then !(Classical.choose h n) else false
  have hex : ∃ b : ℕ → Bool, g b = g d := ⟨d, rfl⟩
  have hch : Classical.choose hex = d := hg (Classical.choose_spec hex)
  have hdd : d (g d) = !(d (g d)) := by
    change (if h : ∃ b : ℕ → Bool, g b = g d then !(Classical.choose h (g d)) else false) = !(d (g d))
    rw [dif_pos hex, hch]
  cases h : d (g d) <;> simp [h] at hdd

lemma volume_cantorSet : volume cantorSet = 0 := by
  have hle : ∀ k : ℕ, volume cantorSet ≤ ((2 : ENNReal) / 3) ^ k := by
    intro k
    let p : (Fin k → Bool) → ℝ := fun v =>
      ∑ i : Fin k, (if v i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.val + 1)
    have hsub : cantorSet ⊆ ⋃ v : Fin k → Bool, Set.Icc (p v) (p v + 1 / (3 : ℝ) ^ k) := by
      rintro _ ⟨b, rfl⟩
      refine Set.mem_iUnion.mpr ⟨fun i : Fin k => b i.val, ?_⟩
      have heq := cantorMap_eq_sum_add_tail b k
      have hsum_eq : (∑ n ∈ Finset.range k, (if b n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)) =
          p (fun i : Fin k => b i.val) := by
        dsimp [p]
        rw [← Fin.sum_univ_eq_sum_range]
      rw [hsum_eq] at heq
      have hnn : 0 ≤ ∑' m : ℕ, (if b (m + k) then (2 : ℝ) else 0) / (3 : ℝ) ^ (m + k + 1) :=
        tsum_nonneg fun m => cantorTerm_nonneg b (m + k)
      have hbd := cantor_tail_le b k
      exact ⟨by linarith, by linarith⟩
    calc
      volume cantorSet ≤ volume (⋃ v : Fin k → Bool, Set.Icc (p v) (p v + 1 / (3 : ℝ) ^ k)) :=
        measure_mono hsub
      _ ≤ ∑ v : Fin k → Bool, volume (Set.Icc (p v) (p v + 1 / (3 : ℝ) ^ k)) :=
        measure_iUnion_fintype_le _ _
      _ = ∑ _v : Fin k → Bool, ENNReal.ofReal (1 / (3 : ℝ) ^ k) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Real.volume_Icc]
        congr 1
        ring
      _ = (Fintype.card (Fin k → Bool) : ENNReal) * ENNReal.ofReal (1 / (3 : ℝ) ^ k) := by
        simp
      _ = ((2 : ENNReal) / 3) ^ k := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        have h3 : ENNReal.ofReal (1 / (3 : ℝ) ^ k) = ((3 : ENNReal) ^ k)⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 1
          rw [ENNReal.ofReal_pow (by norm_num)]
          norm_num
        have hinv : ∀ n : ℕ, ((3 : ENNReal) ^ n)⁻¹ = (3 : ENNReal)⁻¹ ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, pow_succ, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ih]
        rw [h3, hinv k, div_eq_mul_inv, mul_pow]
  have htend : Filter.Tendsto (fun k : ℕ => ((2 : ENNReal) / 3) ^ k) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num)
  exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle)) zero_le

/-- Our counterexample: the bounded dense null uncountable set `cantorSet ∪ (ℚ ∩ [0, 1])`. -/
def S_counter : Set ℝ :=
  cantorSet ∪ (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1)

lemma S_counter_subset_Icc : S_counter ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x (⟨b, rfl⟩ | ⟨_, hx⟩)
  · exact cantorMap_mem_Icc b
  · exact hx

lemma volume_S_counter : volume S_counter = 0 := by
  refine measure_mono_null (Set.Subset.rfl) ?_
  have h1 : volume cantorSet = 0 := volume_cantorSet
  have h2 : volume (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1) = 0 :=
    ((Set.countable_range _).mono Set.inter_subset_left).measure_zero volume
  exact measure_union_null h1 h2

lemma S_counter_uncountable : ¬ S_counter.Countable :=
  fun hc => cantorSet_uncountable (hc.mono Set.subset_union_left)

end OMA.P_mo_477117

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477117.main) := by
  intro hmain
  obtain ⟨a, b, hab, D, hIoo, hIcc, f, hmono, _, hdense, _, himg⟩ :=
    hmain OMA.P_mo_477117.S_counter OMA.P_mo_477117.volume_S_counter
      OMA.P_mo_477117.S_counter_uncountable
  have hmid : (a + b) / 2 ∈ D := hIoo ⟨by linarith, by linarith⟩
  have hmid_cl : (a + b) / 2 ∈ closure (OMA.S_mo_477117.discontSet f D) := hdense hmid
  obtain ⟨x₀, hx₀_mem, hx₀_disc⟩ :=
    (Metric.mem_closure_iff.mp hmid_cl) ((b - a) / 2) (by linarith)
  -- Actually use open neighborhood `Set.Ioo a b` directly via `mem_closure_iff`
  have hx₀_Ioo : x₀ ∈ Set.Ioo a b := by
    rw [Real.dist_eq, abs_lt] at hx₀_disc
    exact ⟨by linarith, by linarith⟩
  have hx₀_D : x₀ ∈ D := hx₀_mem.1
  have hnotcont : ¬ ContinuousWithinAt f D x₀ := hx₀_mem.2
  have hf_mem : ∀ t ∈ D, f t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    OMA.P_mo_477117.S_counter_subset_Icc (himg ▸ ⟨t, ht, rfl⟩)
  let L : ℝ := sSup (f '' Set.Ioo a x₀)
  let R : ℝ := sInf (f '' Set.Ioo x₀ b)
  have hL_ne : (f '' Set.Ioo a x₀).Nonempty := ⟨f ((a + x₀) / 2), (a + x₀) / 2, ⟨by linarith [hx₀_Ioo.1], by linarith [hx₀_Ioo.1]⟩, rfl⟩
  have hR_ne : (f '' Set.Ioo x₀ b).Nonempty := ⟨f ((x₀ + b) / 2), (x₀ + b) / 2, ⟨by linarith [hx₀_Ioo.2], by linarith [hx₀_Ioo.2]⟩, rfl⟩
  have hL_ub : ∀ y ∈ f '' Set.Ioo a x₀, y ≤ f x₀ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmono (hIoo ⟨ht.1, lt_trans ht.2 hx₀_Ioo.2⟩) hx₀_D (le_of_lt ht.2)
  have hR_lb : ∀ y ∈ f '' Set.Ioo x₀ b, f x₀ ≤ y := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmono hx₀_D (hIoo ⟨lt_trans hx₀_Ioo.1 ht.1, ht.2⟩) (le_of_lt ht.1)
  have hL_bdd : BddAbove (f '' Set.Ioo a x₀) := ⟨f x₀, hL_ub⟩
  have hR_bdd : BddBelow (f '' Set.Ioo x₀ b) := ⟨f x₀, hR_lb⟩
  have hL_le : L ≤ f x₀ := csSup_le hL_ne hL_ub
  have hR_ge : f x₀ ≤ R := le_csInf hR_ne hR_lb
  have hL_ge0 : 0 ≤ L := by
    have hm : f ((a + x₀) / 2) ∈ f '' Set.Ioo a x₀ :=
      ⟨(a + x₀) / 2, ⟨by linarith [hx₀_Ioo.1], by linarith [hx₀_Ioo.1]⟩, rfl⟩
    have h0 : 0 ≤ f ((a + x₀) / 2) := (hf_mem _ (hIoo ⟨by linarith [hx₀_Ioo.1], by linarith [hx₀_Ioo.1, hx₀_Ioo.2]⟩)).1
    exact le_trans h0 (le_csSup hL_bdd hm)
  have hR_le1 : R ≤ 1 := by
    have hm : f ((x₀ + b) / 2) ∈ f '' Set.Ioo x₀ b :=
      ⟨(x₀ + b) / 2, ⟨by linarith [hx₀_Ioo.2], by linarith [hx₀_Ioo.2]⟩, rfl⟩
    have h1 : f ((x₀ + b) / 2) ≤ 1 := (hf_mem _ (hIoo ⟨by linarith [hx₀_Ioo.1, hx₀_Ioo.2], by linarith [hx₀_Ioo.2]⟩)).2
    exact le_trans (csInf_le hR_bdd hm) h1
  have hlt : L < f x₀ ∨ f x₀ < R := by
    by_contra hnot
    push Not at hnot
    have hLeq : L = f x₀ := le_antisymm hL_le hnot.1
    have hReq : R = f x₀ := le_antisymm hnot.2 hR_ge
    apply hnotcont
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨_, ⟨u, hu, rfl⟩, hfu⟩ := exists_lt_of_lt_csSup hL_ne (show f x₀ - ε < L by linarith)
    obtain ⟨_, ⟨v, hv, rfl⟩, hfv⟩ := exists_lt_of_csInf_lt hR_ne (show R < f x₀ + ε by linarith)
    refine ⟨min (x₀ - u) (v - x₀), lt_min (by linarith [hu.2]) (by linarith [hv.1]), ?_⟩
    intro t ht hdist
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have htu : u < t := by linarith [min_le_left (x₀ - u) (v - x₀)]
    have htv : t < v := by linarith [min_le_right (x₀ - u) (v - x₀)]
    have h1 : f u ≤ f t := hmono (hIoo ⟨hu.1, lt_trans hu.2 hx₀_Ioo.2⟩) ht (le_of_lt htu)
    have h2 : f t ≤ f v := hmono ht (hIoo ⟨lt_trans hx₀_Ioo.1 hv.1, hv.2⟩) (le_of_lt htv)
    exact ⟨by linarith, by linarith⟩
  rcases hlt with hLlt | hRlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hLlt
    have hq_mem : (q : ℝ) ∈ OMA.P_mo_477117.S_counter :=
      Or.inr ⟨⟨q, rfl⟩, ⟨by linarith, le_trans (le_of_lt hq2) (hf_mem x₀ hx₀_D).2⟩⟩
    rw [← himg] at hq_mem
    obtain ⟨t, htD, hft⟩ := hq_mem
    rcases lt_or_ge t x₀ with htx | hxt
    · have ht_le_L : f t ≤ L := by
        have ht_ge_a : a ≤ t := (hIcc htD).1
        rcases eq_or_lt_of_le ht_ge_a with rfl | hat
        · have hmid' : (a + x₀) / 2 ∈ Set.Ioo a x₀ := ⟨by linarith [hx₀_Ioo.1], by linarith [hx₀_Ioo.1]⟩
          have h1 : f a ≤ f ((a + x₀) / 2) :=
            hmono htD (hIoo ⟨hmid'.1, lt_trans hmid'.2 hx₀_Ioo.2⟩) (le_of_lt hmid'.1)
          exact le_trans h1 (le_csSup hL_bdd ⟨(a + x₀) / 2, hmid', rfl⟩)
        · exact le_csSup hL_bdd ⟨t, ⟨hat, htx⟩, rfl⟩
      linarith
    · have hfx_le : f x₀ ≤ f t := hmono hx₀_D htD hxt
      linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hRlt
    have hq_mem : (q : ℝ) ∈ OMA.P_mo_477117.S_counter :=
      Or.inr ⟨⟨q, rfl⟩, ⟨le_trans (hf_mem x₀ hx₀_D).1 (le_of_lt hq1), by linarith⟩⟩
    rw [← himg] at hq_mem
    obtain ⟨t, htD, hft⟩ := hq_mem
    rcases le_or_gt t x₀ with htx | hxt
    · have hft_le : f t ≤ f x₀ := hmono htD hx₀_D htx
      linarith
    · have hR_le_ft : R ≤ f t := by
        have ht_le_b : t ≤ b := (hIcc htD).2
        rcases eq_or_lt_of_le ht_le_b with hteq | htb
        · have hmid' : (x₀ + b) / 2 ∈ Set.Ioo x₀ b := ⟨by linarith [hx₀_Ioo.2], by linarith [hx₀_Ioo.2]⟩
          have h1 : f ((x₀ + b) / 2) ≤ f t := by
            rw [hteq]
            exact hmono (hIoo ⟨lt_trans hx₀_Ioo.1 hmid'.1, hmid'.2⟩) (hteq ▸ htD) (le_of_lt hmid'.2)
          exact le_trans (csInf_le hR_bdd ⟨(x₀ + b) / 2, hmid', rfl⟩) h1
        · exact csInf_le hR_bdd ⟨t, ⟨hxt, htb⟩, rfl⟩
      linarith
