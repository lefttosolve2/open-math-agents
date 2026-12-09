import OMAStatements.S_mo_413145

open OMA.S_mo_413145

lemma sum_weight (δ : ℝ) (m : ℕ) :
    ∑ f : Fin m → Bool, ∏ i, (if f i then δ else 1 - δ) = 1 := by
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun (_ : Fin m) (c : Bool) => if c then δ else 1 - δ)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  simp

lemma weight_nonneg (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (m : ℕ) (f : Fin m → Bool) :
    0 ≤ ∏ i, (if f i then δ else 1 - δ) := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

lemma weight_false (δ : ℝ) (m : ℕ) :
    ∏ i : Fin m, (if (fun _ => false : Fin m → Bool) i then δ else 1 - δ) = (1 - δ) ^ m := by
  simp

lemma pathSum_false (m : ℕ) (b : Bool) :
    pathSum m b (fun _ => false) = (if b then (m + 1 : ℤ) else -(m + 1 : ℤ)) := by
  unfold pathSum
  cases b <;> simp

lemma upper (δ ε : ℝ) (m : ℕ) (h0 : 0 < δ) (h1 : δ < 1) (hε : 0 < ε) :
    tailProb δ ε m ≤ 1 - (1 - δ) ^ m := by
  have key : ∀ b : Bool, ∀ f : Fin m → Bool,
      (if |(pathSum m b f : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε then
        (1 / 2) * ∏ i, (if f i then δ else 1 - δ) else 0) ≤
      (1 / 2) * (if f = (fun _ => false) then 0 else ∏ i, (if f i then δ else 1 - δ)) := by
    intro b f
    by_cases hf : f = (fun _ => false)
    · subst hf
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have : ¬ |(pathSum m b (fun _ => false) : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε := by
        have habs : |(-1 + -(m : ℝ))| = (m : ℝ) + 1 := by
          rw [show (-1 + -(m : ℝ)) = -((m : ℝ) + 1) by ring, abs_neg, abs_of_pos hm]
        have habs2 : |(m : ℝ) + 1| = (m : ℝ) + 1 := abs_of_pos hm
        rw [pathSum_false]
        cases b <;> simp [abs_div, habs, habs2, div_self hm.ne'] <;> linarith
      simp [this]
    · have := weight_nonneg δ h0.le h1.le m f
      simp only [hf, if_false]
      split_ifs <;> linarith
  calc tailProb δ ε m
      ≤ ∑ b : Bool, ∑ f : Fin m → Bool,
        (1 / 2) * (if f = (fun _ => false) then 0 else ∏ i, (if f i then δ else 1 - δ)) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun f _ => key b f
    _ = 1 - (1 - δ) ^ m := by
        have e : ∀ b : Bool, ∑ f : Fin m → Bool,
            (1 / 2 : ℝ) * (if f = (fun _ => false) then 0 else ∏ i, (if f i then δ else 1 - δ))
            = (1 / 2) * (1 - (1 - δ) ^ m) := by
          intro b
          rw [← Finset.mul_sum]
          congr 1
          have h2 : ∀ f : Fin m → Bool,
              (if f = (fun _ => false) then (0 : ℝ) else ∏ i, (if f i then δ else 1 - δ))
              = (∏ i, (if f i then δ else 1 - δ)) -
                (if f = (fun _ => false) then ∏ i, (if f i then δ else 1 - δ) else 0) := by
            intro f
            split_ifs <;> simp
          simp_rw [h2]
          rw [Finset.sum_sub_distrib, sum_weight]
          have h3 : ∑ f : Fin m → Bool,
              (if f = (fun _ => false) then ∏ i, (if f i then δ else 1 - δ) else 0) = (1 - δ) ^ m := by
            rw [Finset.sum_ite_eq' Finset.univ (fun _ => false : Fin m → Bool)
              (fun f => ∏ i, (if f i then δ else 1 - δ))]
            simp
          rw [h3]
        rw [Finset.sum_congr rfl (fun b _ => e b)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
        ring

lemma range_sum_aux (k t : ℕ) :
    ∑ j ∈ Finset.range (k + 1 + t), (if k < j then (-1 : ℤ) else 1) = (k : ℤ) + 1 - t := by
  induction t with
  | zero =>
    rw [Nat.add_zero, Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
    · simp
    · intro j hj
      have := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih, if_pos (by omega)]
    push_cast
    ring

lemma pathSum_single (m : ℕ) (b : Bool) (k : Fin m) :
    pathSum m b (fun i => decide (i = k)) =
      (if b then (1 : ℤ) else -1) * ((k : ℤ) + 1 - ((m : ℤ) - k)) := by
  unfold pathSum
  have h : ∀ j : Fin (m + 1),
      ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val),
        (if decide (i = k) = true then (-1 : ℤ) else 1) = if k.val < j.val then -1 else 1 := by
    intro j
    simp only [decide_eq_true_eq]
    rw [Finset.prod_ite_eq' _ k (fun _ => (-1 : ℤ))]
    simp
  simp_rw [h]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => if k.val < j then (-1 : ℤ) else 1) (m + 1)]
  have hk : m + 1 = k.val + 1 + (m - k.val) := by omega
  rw [hk, range_sum_aux]
  have : ((m - k.val : ℕ) : ℤ) = (m : ℤ) - k := by omega
  rw [this]

lemma card_good (ε : ℝ) (m : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hm : 1 ≤ m) :
    (1 - ε) * ((m : ℝ) + 1) - 1 ≤
      ((Finset.univ.filter (fun k : Fin m =>
        |2 * (k.val : ℝ) + 1 - m| ≤ (1 - ε) * ((m : ℝ) + 1))).card : ℝ) := by
  set a : ℝ := ε * ((m : ℝ) + 1) / 2 - 1 with ha
  set L : ℝ := (1 - ε) * ((m : ℝ) + 1) with hL
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha1 : -1 < a := by rw [ha]; nlinarith
  have haL : 0 ≤ a + L := by rw [ha, hL]; nlinarith
  have hsub : Finset.Icc ⌈max a 0⌉₊ ⌊a + L⌋₊ ⊆
      (Finset.univ.filter (fun k : Fin m =>
        |2 * (k.val : ℝ) + 1 - m| ≤ (1 - ε) * ((m : ℝ) + 1))).map Fin.valEmbedding := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : max a 0 ≤ (k : ℝ) := Nat.ceil_le.mp hk.1
    have h2 : (k : ℝ) ≤ a + L := le_trans (by exact_mod_cast hk.2) (Nat.floor_le haL)
    have ha' : a ≤ (k : ℝ) := le_trans (le_max_left _ _) h1
    have hkm : k < m := by
      have : (k : ℝ) < m := by rw [ha, hL] at h2; nlinarith
      exact_mod_cast this
    rw [Finset.mem_map]
    refine ⟨⟨k, hkm⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [abs_le]
    simp only
    constructor <;> (rw [ha, hL] at *; nlinarith)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc] at hcard
  have hc : (⌈max a 0⌉₊ : ℝ) < a + 1 := by
    rcases le_or_gt 0 a with h | h
    · rw [max_eq_left h]
      exact Nat.ceil_lt_add_one h
    · rw [max_eq_right h.le, Nat.ceil_zero]
      simp only [Nat.cast_zero]
      linarith
  have hf : a + L < (⌊a + L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have : ⌊a + L⌋₊ + 1 ≤ (⌊a + L⌋₊ + 1 - ⌈max a 0⌉₊) + ⌈max a 0⌉₊ := by omega
  have hcast : ((⌊a + L⌋₊ : ℝ) + 1) ≤
      ((⌊a + L⌋₊ + 1 - ⌈max a 0⌉₊ : ℕ) : ℝ) + (⌈max a 0⌉₊ : ℝ) := by exact_mod_cast this
  have hcard' : (((⌊a + L⌋₊ + 1 - ⌈max a 0⌉₊ : ℕ)) : ℝ) ≤
      ((Finset.univ.filter (fun k : Fin m =>
        |2 * (k.val : ℝ) + 1 - m| ≤ (1 - ε) * ((m : ℝ) + 1))).card : ℝ) := by exact_mod_cast hcard
  linarith


lemma lower (δ ε : ℝ) (m : ℕ) (h0 : 0 < δ) (h1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm : 1 ≤ m) :
    ((1 - ε) * ((m : ℝ) + 1) - 1) * δ * (1 - δ) ^ (m - 1) ≤ tailProb δ ε m := by
  classical
  set K : Finset (Fin m) := Finset.univ.filter (fun k : Fin m =>
        |2 * (k.val : ℝ) + 1 - m| ≤ (1 - ε) * ((m : ℝ) + 1)) with hK
  set g : Bool → (Fin m → Bool) → ℝ := fun b f =>
    if |(pathSum m b f : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε then
      (1 / 2) * ∏ i, (if f i then δ else 1 - δ) else 0 with hg
  have hgnn : ∀ b f, 0 ≤ g b f := by
    intro b f
    simp only [hg]
    have := weight_nonneg δ h0.le h1.le m f
    split_ifs <;> linarith
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsingle : ∀ b : Bool, ∀ k ∈ K, g b (fun i => decide (i = k)) =
      (1 / 2) * (δ * (1 - δ) ^ (m - 1)) := by
    intro b k hk
    have hk' : |2 * (k.val : ℝ) + 1 - m| ≤ (1 - ε) * ((m : ℝ) + 1) := by
      simpa [hK] using hk
    have hw : ∏ i : Fin m, (if decide (i = k) = true then δ else 1 - δ) =
        δ * (1 - δ) ^ (m - 1) := by
      simp only [decide_eq_true_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      rw [if_pos rfl]
      congr 1
      rw [Finset.prod_congr rfl (g := fun _ => 1 - δ)]
      · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k)]
        simp
      · intro i hi
        rw [if_neg (Finset.ne_of_mem_erase hi)]
    have hcond : |(pathSum m b (fun i => decide (i = k)) : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε := by
      rw [pathSum_single, abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
      have : |((((if b then (1 : ℤ) else -1) * ((k : ℤ) + 1 - ((m : ℤ) - k)) : ℤ)) : ℝ)| =
          |2 * (k.val : ℝ) + 1 - m| := by
        cases b
        · simp only [Bool.false_eq_true, if_false]
          push_cast
          rw [← abs_neg]
          congr 1
          ring
        · simp only [if_true]
          push_cast
          congr 1
          ring
      rw [this]
      exact hk'
    simp only [hg]
    rw [if_pos hcond, hw]
  have hsum : ∀ b : Bool, ((K.card : ℝ) * ((1 / 2) * (δ * (1 - δ) ^ (m - 1)))) ≤
      ∑ f : Fin m → Bool, g b f := by
    intro b
    have hinj : Function.Injective (fun k : Fin m => (fun i : Fin m => decide (i = k))) := by
      intro k k' h
      have := congrFun h k
      simpa using this.symm
    calc (K.card : ℝ) * ((1 / 2) * (δ * (1 - δ) ^ (m - 1)))
        = ∑ k ∈ K, g b (fun i => decide (i = k)) := by
          rw [Finset.sum_congr rfl (fun k hk => hsingle b k hk)]
          simp
      _ = ∑ f ∈ K.image (fun k : Fin m => (fun i : Fin m => decide (i = k))), g b f := by
          rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      _ ≤ ∑ f : Fin m → Bool, g b f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun f _ _ => hgnn b f)
  have hcard := card_good ε m hε0 hε1 hm
  have hpos : 0 ≤ δ * (1 - δ) ^ (m - 1) := by
    have : 0 ≤ (1 - δ) ^ (m - 1) := pow_nonneg (by linarith) _
    positivity
  have hT : tailProb δ ε m = ∑ b : Bool, ∑ f : Fin m → Bool, g b f := rfl
  rw [hT, Fintype.sum_bool]
  have h1' := hsum true
  have h2' := hsum false
  have : ((1 - ε) * ((m : ℝ) + 1) - 1) * (δ * (1 - δ) ^ (m - 1)) ≤
      (K.card : ℝ) * (δ * (1 - δ) ^ (m - 1)) := mul_le_mul_of_nonneg_right hcard hpos
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_413145.main := by
  intro δ ε m h0 h1 hε0 hε1 hm
  refine ⟨?_, lower δ ε m h0 h1 hε0 hε1 hm⟩
  have h := upper δ ε m h0 h1 hε0
  have hb := one_add_mul_le_pow (a := -δ) (by linarith) m
  have h' : (1 - δ) ^ m ≥ 1 - m * δ := by
    have e : (1 + -δ) = 1 - δ := by ring
    rw [e] at hb; linarith
  linarith
