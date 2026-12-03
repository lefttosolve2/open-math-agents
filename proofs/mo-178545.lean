import OMAStatements.S_mo_178545

namespace OMA.X_mo_178545

open OMA.S_mo_178545 SimpleGraph Finset
open scoped BigOperators Classical

abbrev V (k : ℕ) := Fin (k + 2)

lemma fire_nonneg {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (x : A → ℤ) (v : A) (hx : ∀ u, 0 ≤ x u) (hv : (G.degree v : ℤ) ≤ x v) :
    ∀ u, 0 ≤ fire G x v u := by
  classical
  intro u
  by_cases hu : u = v
  · subst u
    simpa [fire] using sub_nonneg.mpr hv
  · unfold fire
    simp only [if_neg hu, sub_zero]
    split <;> linarith [hx u]

lemma fire_total {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (x : A → ℤ) (v : A) : (∑ u, fire G x v u) = ∑ u, x u := by
  classical
  simp only [fire, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true,
    ← G.degree_eq_sum_if_adj]
  ring

lemma tree_critical {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (hG : G.IsTree) : criticalOrder G = 1 := by
  classical
  let T := {T : SimpleGraph A // T ≤ G ∧ T.IsTree}
  let t₀ : T := ⟨G, le_rfl, hG⟩
  have ht (t : T) : t = t₀ := by
    apply Subtype.ext
    change t.val = G
    have he : t.val.edgeFinset = G.edgeFinset := by
      apply Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono t.property.1)
      have h₀ := hG.card_edgeFinset
      have h₁ := t.property.2.card_edgeFinset
      omega
    exact le_antisymm t.property.1 (edgeFinset_subset_edgeFinset.mp he.ge)
  let : Unique T := ⟨⟨t₀⟩, ht⟩
  exact Nat.card_unique

lemma sum_at_val {n : ℕ} (f : Fin n → ℤ) (i : ℕ) :
    (∑ u : Fin n, if u.val = i then f u else 0) = if h : i < n then f ⟨i, h⟩ else 0 := by
  classical
  by_cases h : i < n
  · rw [dif_pos h]
    let v : Fin n := ⟨i, h⟩
    change (∑ u : Fin n, if u.val = v.val then f u else 0) = f v
    simp only [← Fin.ext_iff, sum_ite_eq', mem_univ, if_true]
  · rw [dif_neg h]
    exact sum_eq_zero fun u _ => if_neg (by have hu := u.isLt; omega)

lemma sum_path_neighbors (k : ℕ) (v : V k) (f : ℕ → ℤ) :
    (∑ u : V k, if (pathGraph (k + 2)).Adj v u then f u.val else 0) =
      (if 0 < v.val then f (v.val - 1) else 0) +
        (if v.val + 1 < k + 2 then f (v.val + 1) else 0) := by
  classical
  have h (u : V k) :
      (if (pathGraph (k + 2)).Adj v u then f u.val else 0) =
        (if u.val + 1 = v.val then f u.val else 0) +
          (if u.val = v.val + 1 then f u.val else 0) := by
    rw [pathGraph_adj, eq_comm (a := v.val + 1) (b := u.val)]
    by_cases h₁ : u.val + 1 = v.val
    · have h₂ : u.val ≠ v.val + 1 := by omega
      simp [h₁, h₂]
    · by_cases h₂ : u.val = v.val + 1
      · rw [if_pos (Or.inl h₂), if_neg h₁, if_pos h₂, zero_add]
      · rw [if_neg (fun h => h.elim h₂ h₁), if_neg h₁, if_neg h₂, zero_add]
  simp_rw [h]
  rw [sum_add_distrib, sum_at_val]
  by_cases hv : 0 < v.val
  · have he (u : V k) : u.val + 1 = v.val ↔ u.val = v.val - 1 := by omega
    simp_rw [he]
    rw [sum_at_val]
    simp [hv, show v.val - 1 < k + 2 by have hvl := v.isLt; omega]
  · have he (u : V k) : u.val + 1 ≠ v.val := by omega
    simp [he, hv]

lemma path_degree (k : ℕ) (v : V k) :
    ((pathGraph (k + 2)).degree v : ℤ) =
      (if 0 < v.val then 1 else 0) + (if v.val + 1 < k + 2 then 1 else 0) := by
  classical
  rw [(pathGraph (k + 2)).degree_eq_sum_if_adj]
  exact sum_path_neighbors k v (fun _ => 1)

lemma path_tree (k : ℕ) : (pathGraph (k + 2)).IsTree := by
  classical
  let G := pathGraph (k + 2)
  have hd : (∑ v : V k, (G.degree v : ℤ)) = 2 * (k + 1 : ℤ) := by
    simp_rw [show ∀ v : V k, (G.degree v : ℤ) =
      (if 0 < v.val then 1 else 0) + (if v.val + 1 < k + 2 then 1 else 0) from path_degree k]
    rw [sum_add_distrib]
    have h₀ (v : V k) : (if 0 < v.val then (1 : ℤ) else 0) =
        1 - (if v.val = 0 then 1 else 0) := by split_ifs <;> omega
    have h₁ (v : V k) : (if v.val + 1 < k + 2 then (1 : ℤ) else 0) =
        1 - (if v.val = k + 1 then 1 else 0) := by have hv := v.isLt; split_ifs <;> omega
    simp_rw [h₀, h₁, sum_sub_distrib, sum_at_val]
    simp [show k + 1 < k + 2 by omega]
    ring
  have he := G.sum_degrees_eq_twice_card_edges
  have he' : (∑ v : V k, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast he
  rw [he'] at hd
  apply isTree_iff_connected_and_card.mpr
  refine ⟨pathGraph_connected (k + 1), ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  change G.edgeFinset.card + 1 = k + 2
  omega

noncomputable def prefixMass {k : ℕ} (x : V k → ℤ) (i : ℕ) : ℤ :=
  ∑ u : V k, if u.val ≤ i then x u else 0

lemma prefix_zero {k : ℕ} (x : V k → ℤ) : prefixMass x 0 = x 0 := by
  simp only [prefixMass, Nat.le_zero, sum_at_val]
  rfl

lemma prefix_succ {k : ℕ} (x : V k → ℤ) (i : ℕ) (hi : i + 1 < k + 2) :
    prefixMass x (i + 1) = prefixMass x i + x ⟨i + 1, hi⟩ := by
  have h (u : V k) :
      (if u.val ≤ i + 1 then x u else 0) =
        (if u.val ≤ i then x u else 0) + (if u.val = i + 1 then x u else 0) := by
    split_ifs <;> omega
  simp only [prefixMass, h, sum_add_distrib, sum_at_val, dif_pos hi]

lemma prefix_full {k : ℕ} (x : V k → ℤ) : prefixMass x (k + 1) = ∑ u, x u := by
  unfold prefixMass
  exact sum_congr rfl fun u _ => if_pos (by have hu := u.isLt; omega)

lemma prefix_mono {k : ℕ} (x : V k → ℤ) (hx : ∀ u, 0 ≤ x u) : Monotone (prefixMass x) := by
  intro i j hij
  apply sum_le_sum
  intro u _
  split_ifs <;> grind

lemma prefix_nonneg {k : ℕ} (x : V k → ℤ) (hx : ∀ u, 0 ≤ x u) (i : ℕ) :
    0 ≤ prefixMass x i := by
  exact sum_nonneg fun u _ => by split <;> simp [hx]

lemma prefix_fire {k : ℕ} (x : V k → ℤ) (v : V k) (i : ℕ) (hi : i ≤ k) :
    prefixMass (fire (pathGraph (k + 2)) x v) i =
      prefixMass x i + (if v.val = i + 1 then 1 else 0) - (if v.val = i then 1 else 0) := by
  classical
  let G := pathGraph (k + 2)
  have h (u : V k) :
      (if u.val ≤ i then fire G x v u else 0) =
        (if u.val ≤ i then x u else 0) -
          (if u = v then if v.val ≤ i then (G.degree v : ℤ) else 0 else 0) +
          (if G.Adj v u then if u.val ≤ i then 1 else 0 else 0) := by
    by_cases huv : u = v
    · subst u
      by_cases hvi : v.val ≤ i <;> simp [fire, hvi]
    · simp only [fire, if_neg huv, sub_zero]
      split_ifs <;> simp_all
  have hl :
      (if 0 < v.val then if v.val - 1 ≤ i then (1 : ℤ) else 0 else 0) -
        (if v.val ≤ i then if 0 < v.val then 1 else 0 else 0) =
      (if v.val = i + 1 then 1 else 0) := by
    split_ifs <;> omega
  have hr :
      (if v.val + 1 < k + 2 then if v.val + 1 ≤ i then (1 : ℤ) else 0 else 0) -
        (if v.val ≤ i then if v.val + 1 < k + 2 then 1 else 0 else 0) =
      -(if v.val = i then 1 else 0) := by
    split_ifs <;> omega
  have hd : (if v.val ≤ i then (G.degree v : ℤ) else 0) =
      (if v.val ≤ i then if 0 < v.val then 1 else 0 else 0) +
        (if v.val ≤ i then if v.val + 1 < k + 2 then 1 else 0 else 0) := by
    change (if v.val ≤ i then ((pathGraph (k + 2)).degree v : ℤ) else 0) = _
    rw [path_degree]
    split <;> simp_all
  change (∑ u : V k, if u.val ≤ i then fire G x v u else 0) = _
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ v), hd]
  have hs := sum_path_neighbors k v (fun j => if j ≤ i then 1 else 0)
  change (∑ u : V k, if G.Adj v u then (if u.val ≤ i then 1 else 0) else 0) = _ at hs
  rw [hs]
  change prefixMass x i - _ + _ = _
  linarith only [hl, hr]


/-- The partial chip count minus the partial count of the stable placement. -/
noncomputable def balance {k : ℕ} (x : V k → ℤ) (i : ℕ) : ℤ :=
  prefixMass x i - (i : ℤ)

/-- A positive balance is weighted by its distance to the left exit, and a negative one by its distance to the right exit. -/
def cost (k i : ℕ) (t : ℤ) : ℤ :=
  if 0 ≤ t then (i + 1 : ℤ) * t else (k + 1 - i : ℤ) * (-t)

noncomputable def potential {k : ℕ} (x : V k → ℤ) : ℤ :=
  ∑ i ∈ range (k + 1), cost k i (balance x i)

lemma cost_nonneg (k i : ℕ) (hi : i ≤ k) (t : ℤ) : 0 ≤ cost k i t := by
  unfold cost
  split_ifs with h
  · exact mul_nonneg (by positivity) h
  · exact mul_nonneg (by omega) (by omega)

lemma potential_nonneg {k : ℕ} (x : V k → ℤ) : 0 ≤ potential x :=
  sum_nonneg fun i hi => cost_nonneg k i (by simpa [mem_range] using hi) (balance x i)

lemma cost_of_nonpos (k i : ℕ) (t : ℤ) (ht : t ≤ 0) :
    cost k i t = (k + 1 - i : ℤ) * (-t) := by
  by_cases h : t = 0
  · simp [h, cost]
  · simp [cost, show ¬ 0 ≤ t by omega]

lemma cost_left (k : ℕ) (t : ℤ) (ht : 0 < t) :
    cost k 0 t - cost k 0 (t - 1) = 1 := by
  simp only [cost, if_pos ht.le, if_pos (show 0 ≤ t - 1 by omega), Int.natCast_zero, zero_add, one_mul]
  ring

lemma cost_right (k : ℕ) (t : ℤ) (ht : t < 0) :
    cost k k t - cost k k (t + 1) = 1 := by
  rw [cost_of_nonpos _ _ _ (by omega), cost_of_nonpos _ _ _ (by omega)]
  ring

lemma cost_pair (k i : ℕ) (a b : ℤ) (ht : a < b) :
    let loss := cost k i a + cost k (i + 1) b -
      (cost k i (a + 1) + cost k (i + 1) (b - 1))
    1 ≤ loss ∧ (0 ≤ a → loss = 1) := by
  dsimp
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by omega
    have ha' : 0 ≤ a + 1 := by omega
    have hb' : 0 ≤ b - 1 := by omega
    have he : cost k i a + cost k (i + 1) b -
        (cost k i (a + 1) + cost k (i + 1) (b - 1)) = 1 := by
      simp only [cost, if_pos ha, if_pos hb, if_pos ha', if_pos hb', Nat.cast_add, Nat.cast_one]
      ring
    exact ⟨he.ge, fun _ => he⟩
  · constructor
    · rw [cost_of_nonpos _ _ _ (by omega : a ≤ 0), cost_of_nonpos _ _ _ (by omega : a + 1 ≤ 0)]
      by_cases hb : b ≤ 0
      · rw [cost_of_nonpos _ _ _ hb, cost_of_nonpos _ _ _ (by omega : b - 1 ≤ 0)]
        push_cast
        ring_nf
        omega
      · simp only [cost, if_pos (by omega : 0 ≤ b), if_pos (by omega : 0 ≤ b - 1),
          Nat.cast_add, Nat.cast_one]
        ring_nf
        omega
    · exact fun h => (ha h).elim

lemma cost_chord (k i : ℕ) (hi : i ≤ k) (s : ℤ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ k) :
    (k : ℤ) * cost k i (s - i) ≤
      (k : ℤ) * ((i : ℤ) * (k + 1 - i)) + ((k : ℤ) - 2 * i) * s := by
  unfold cost
  split_ifs with h
  · have hnonneg : 0 ≤ ((k : ℤ) - s) * i * (k + 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hs₁) (by positivity)) (by positivity)
    nlinarith only [hnonneg]
  · have hnonneg : 0 ≤ s * ((k : ℤ) - i) * (k + 2) :=
      mul_nonneg (mul_nonneg hs₀ (by omega)) (by positivity)
    nlinarith only [hnonneg]

lemma sum_linear (k : ℕ) :
    (∑ i ∈ range (k + 1), ((i : ℤ) + 1)) = ((k + 2).choose 2 : ℤ) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, ih]
    have hc : (k + 1 + 2).choose 2 = (k + 2) + (k + 2).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (k + 2) 1
    omega

lemma sum_cubic (k : ℕ) :
    (∑ i ∈ range (k + 1), ((i : ℤ) + 1) * (k - i : ℤ)) = ((k + 2).choose 3 : ℤ) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ]
    have hi (i : ℕ) : ((i : ℤ) + 1) * ((k : ℤ) + 1 - i) =
        ((i : ℤ) + 1) * (k - i : ℤ) + ((i : ℤ) + 1) := by ring
    simp only [Nat.cast_succ, sub_self, mul_zero, add_zero, hi]
    rw [sum_add_distrib, ih, sum_linear]
    have hc : (k + 1 + 2).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 :=
      Nat.choose_succ_succ (k + 2) 2
    omega

lemma sum_cubic_reflect (k : ℕ) :
    (∑ i ∈ range (k + 1), (i : ℤ) * (k + 1 - i)) = ((k + 2).choose 3 : ℤ) := by
  let f : ℕ → ℤ := fun i => ((i : ℤ) + 1) * (k - i : ℤ)
  calc
    _ = ∑ i ∈ range (k + 1), f (k - i) := by
      apply sum_congr rfl
      intro i hi
      have h : i ≤ k := by simpa [mem_range] using hi
      dsimp [f]
      rw [Int.natCast_sub h]
      ring
    _ = ∑ i ∈ range (k + 1), f i := by simpa using sum_range_reflect f (k + 1)
    _ = _ := sum_cubic k

/-- Pairing reflected indices uses that the partial chip counts are nondecreasing. -/
lemma weighted_prefix_nonpos {k : ℕ} (x : V k → ℤ) (hx : ∀ u, 0 ≤ x u) :
    (∑ i ∈ range (k + 1), ((k : ℤ) - 2 * i) * prefixMass x i) ≤ 0 := by
  let f : ℕ → ℤ := fun i => ((k : ℤ) - 2 * i) * prefixMass x i
  have hrefl : (∑ i ∈ range (k + 1), f (k - i)) = ∑ i ∈ range (k + 1), f i := by
    simpa using sum_range_reflect f (k + 1)
  have hp : (∑ i ∈ range (k + 1), (f i + f (k - i))) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have hik : i ≤ k := by simpa [mem_range] using hi
    simp only [f, Int.natCast_sub hik]
    by_cases h : i ≤ k - i
    · have hm := prefix_mono x hx h
      have hh : 0 ≤ (k : ℤ) - 2 * i := by omega
      nlinarith only [mul_nonneg hh (sub_nonneg.mpr hm)]
    · have hm := prefix_mono x hx (show k - i ≤ i by omega)
      have hh : 0 ≤ 2 * (i : ℤ) - k := by omega
      nlinarith only [mul_nonneg hh (sub_nonneg.mpr hm)]
  rw [sum_add_distrib, hrefl] at hp
  change (∑ i ∈ range (k + 1), f i) ≤ 0
  omega

lemma potential_upper {k : ℕ} (x : V k → ℤ) (hx : ∀ u, 0 ≤ x u)
    (hs : ∑ u, x u = (k : ℤ)) : potential x ≤ ((k + 2).choose 3 : ℤ) := by
  have hpref (i : ℕ) (hi : i ≤ k) : prefixMass x i ≤ k := by
    rw [← hs, ← prefix_full]
    exact prefix_mono x hx (by omega)
  by_cases h0 : k = 0
  · subst k
    have he : prefixMass x 0 = 0 := le_antisymm (hpref 0 le_rfl) (prefix_nonneg _ hx _)
    simp [potential, balance, he, cost]
  · have hchord := sum_le_sum (s := range (k + 1)) fun i hi =>
      have hir : i ≤ k := by simpa [mem_range] using hi
      cost_chord k i hir (prefixMass x i) (prefix_nonneg x hx i) (hpref i hir)
    simp only [sum_add_distrib, ← Finset.mul_sum, sum_cubic_reflect] at hchord
    change (k : ℤ) * potential x ≤ _ at hchord
    have h₁ := weighted_prefix_nonpos x hx
    have hpos : 0 < (k : ℤ) := by omega
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hchord, h₁]

def pile (k : ℕ) (v : V k) (u : V k) : ℤ := if u = v then k else 0

lemma pile_nonneg (k : ℕ) (v u : V k) : 0 ≤ pile k v u := by
  unfold pile
  split <;> positivity

lemma pile_total (k : ℕ) (v : V k) : (∑ u, pile k v u) = k := by simp [pile]

lemma pile_prefix (k i : ℕ) : prefixMass (pile k 0) i = k := by
  have h (u : V k) : (if u.val ≤ i then pile k 0 u else 0) = pile k 0 u := by
    by_cases hu : u = 0
    · subst u
      simp [pile]
    · simp [pile, hu]
  simp only [prefixMass, h, pile_total]

lemma pile_balance (k i : ℕ) (hi : i ≤ k) : 0 ≤ balance (pile k 0) i := by
  rw [balance, pile_prefix]
  omega

lemma pile_potential (k : ℕ) : potential (pile k 0) = ((k + 2).choose 3 : ℤ) := by
  rw [← sum_cubic]
  apply sum_congr rfl
  intro i hi
  rw [cost, if_pos (pile_balance k i (by simpa [mem_range] using hi)), balance, pile_prefix]


lemma sum_loss_one (s : Finset ℕ) (f g : ℕ → ℤ) (a : ℕ) (ha : a ∈ s)
    (h : ∀ i ∈ s, i ≠ a → f i = g i) :
    (∑ i ∈ s, f i) - (∑ i ∈ s, g i) = f a - g a := by
  rw [← sum_sub_distrib]
  exact sum_eq_single_of_mem a ha fun i hi hin => sub_eq_zero.mpr (h i hi hin)

lemma sum_loss_two (s : Finset ℕ) (f g : ℕ → ℤ) (a b : ℕ) (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b)
    (h : ∀ i ∈ s, i ≠ a → i ≠ b → f i = g i) :
    (∑ i ∈ s, f i) - (∑ i ∈ s, g i) = f a + f b - (g a + g b) := by
  let d : ℕ → ℤ := fun i => f i - g i
  have he : (∑ i ∈ s.erase a, d i) = d b := by
    apply sum_eq_single_of_mem b (mem_erase.mpr ⟨hab.symm, hb⟩)
    intro i hi hib
    exact sub_eq_zero.mpr (h i (mem_of_mem_erase hi) (ne_of_mem_erase hi) hib)
  rw [← sum_sub_distrib]
  change (∑ i ∈ s, d i) = _
  rw [← sum_erase_add _ _ ha, he]
  dsimp [d]
  ring

lemma balance_fire {k : ℕ} (x : V k → ℤ) (v : V k) (i : ℕ) (hi : i ≤ k) :
    balance (fire (pathGraph (k + 2)) x v) i =
      balance x i + (if v.val = i + 1 then 1 else 0) - (if v.val = i then 1 else 0) := by
  simp only [balance, prefix_fire x v i hi]
  ring

lemma path_step {k : ℕ} (x : V k → ℤ) (v : V k)
    (hchip : (∑ u, x u) = (k : ℤ))
    (hv : ((pathGraph (k + 2)).degree v : ℤ) ≤ x v) :
    let y := fire (pathGraph (k + 2)) x v
    1 ≤ potential x - potential y ∧
      ((∀ i ≤ k, 0 ≤ balance x i) →
        potential x - potential y = 1 ∧ (∀ i ≤ k, 0 ≤ balance y i)) := by
  let y := fire (pathGraph (k + 2)) x v
  have hbal (i : ℕ) (hi : i ≤ k) :
      balance y i = balance x i + (if v.val = i + 1 then 1 else 0) -
        (if v.val = i then 1 else 0) := balance_fire x v i hi
  rw [path_degree] at hv
  by_cases h₀ : v.val = 0
  · have hv₀ : v = 0 := Fin.ext h₀
    have hm : 0 < balance x 0 := by
      have hv₁ : (1 : ℤ) ≤ x 0 := by simpa [hv₀] using hv
      rw [balance, prefix_zero]
      omega
    have hit : balance y 0 = balance x 0 - 1 := by
      simp [hbal 0 (Nat.zero_le k), h₀]
    have hother (i : ℕ) (hi : i ≤ k) (hne : i ≠ 0) : balance y i = balance x i := by
      rw [hbal i hi, h₀]
      simp [hne.symm]
    have hp : potential x - potential y = 1 := by
      unfold potential
      rw [sum_loss_one _ _ _ 0 (by simp) (fun i hi hne => by
        rw [hother i (by simpa [mem_range] using hi) hne]), hit, cost_left _ _ hm]
    refine ⟨hp.ge, fun h => ⟨hp, ?_⟩⟩
    intro i hi
    by_cases hz : i = 0
    · subst i
      rw [hit]
      omega
    · rw [hother i hi hz]
      exact h i hi
  · by_cases hk : v.val = k + 1
    · have hlast : v = ⟨k + 1, by omega⟩ := Fin.ext hk
      have hm : balance x k < 0 := by
        have he := prefix_succ x k (by omega)
        rw [prefix_full, hchip, ← hlast] at he
        have hv₁ : (1 : ℤ) ≤ x v := by simpa [hk] using hv
        unfold balance
        omega
      have hit : balance y k = balance x k + 1 := by
        rw [hbal k le_rfl]
        simp [hk]
      have hother (i : ℕ) (hi : i ≤ k) (hne : i ≠ k) : balance y i = balance x i := by
        rw [hbal i hi, hk]
        simp [hne.symm, show k + 1 ≠ i by omega]
      have hp : potential x - potential y = 1 := by
        unfold potential
        rw [sum_loss_one _ _ _ k (by simp) (fun i hi hne => by
          rw [hother i (by simpa [mem_range] using hi) hne]), hit, cost_right _ _ hm]
      exact ⟨hp.ge, fun h => (not_lt_of_ge (h k le_rfl) hm).elim⟩
    · let i := v.val - 1
      have hiv : i + 1 = v.val := by dsimp [i]; omega
      have hik : i + 1 ≤ k := by have hvl := v.isLt; omega
      have hi' : i ≤ k := by omega
      have ha : balance x i < balance x (i + 1) := by
        have hvi : (⟨i + 1, by omega⟩ : V k) = v := Fin.ext hiv
        have he := prefix_succ x i (by omega)
        rw [hvi] at he
        simp only [show 0 < v.val by omega, show v.val + 1 < k + 2 by omega, if_true] at hv
        simp only [balance, he, Nat.cast_add, Nat.cast_one]
        omega
      have hleft : balance y i = balance x i + 1 := by
        rw [hbal i hi']
        simp [hiv, show v.val ≠ i by omega]
      have hright : balance y (i + 1) = balance x (i + 1) - 1 := by
        rw [hbal _ hik]
        simp [hiv]
      have hother (j : ℕ) (hj : j ≤ k) (hne : j ≠ i) (hne' : j ≠ i + 1) :
          balance y j = balance x j := by
        rw [hbal j hj, ← hiv]
        simp [hne.symm, hne'.symm]
      have hp : potential x - potential y = cost k i (balance x i) +
          cost k (i + 1) (balance x (i + 1)) -
          (cost k i (balance x i + 1) + cost k (i + 1) (balance x (i + 1) - 1)) := by
        unfold potential
        rw [sum_loss_two _ _ _ i (i + 1) (mem_range.mpr (by omega))
          (mem_range.mpr (by omega)) (by omega) (fun j hj hne hne' => by
            rw [hother j (by simpa [mem_range] using hj) hne hne']), hleft, hright]
      have hc := cost_pair k i _ _ ha
      refine ⟨hp ▸ hc.1, fun h => ⟨hp ▸ hc.2 (h i hi'), ?_⟩⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [hleft]
        have := h i hi'
        omega
      · by_cases hji' : j = i + 1
        · subst j
          rw [hright]
          have := h i hi'
          omega
        · rw [hother j hj hji hji']
          exact h j hj

lemma path_ready {k : ℕ} (x : V k → ℤ) (h : 0 < potential x)
    (hbal : ∀ i ≤ k, 0 ≤ balance x i) :
    ∃ v, ((pathGraph (k + 2)).degree v : ℤ) ≤ x v := by
  by_contra hn
  push Not at hn
  have hz : balance x 0 = 0 := by
    have h0 := hn (0 : V k)
    rw [path_degree] at h0
    simp only [Fin.val_zero, Nat.lt_irrefl, if_false, show 0 + 1 < k + 2 by omega, if_true, zero_add] at h0
    have hh := hbal 0 (Nat.zero_le k)
    rw [balance, prefix_zero] at hh ⊢
    omega
  have hall (i : ℕ) (hi : i ≤ k) : balance x i = 0 := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      let v : V k := ⟨i + 1, by omega⟩
      have hv := hn v
      rw [path_degree] at hv
      have hv₁ : 0 < v.val := by dsimp [v]; omega
      have hv₂ : v.val + 1 < k + 2 := by dsimp [v]; omega
      simp only [if_pos hv₁, if_pos hv₂] at hv
      have he : prefixMass x (i + 1) = prefixMass x i + x v := prefix_succ x i _
      have hle := hbal (i + 1) hi
      have heq := ih (by omega)
      simp only [balance, he, Nat.cast_add, Nat.cast_one] at hle heq ⊢
      omega
  have hzero : potential x = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [hall i (by simpa [mem_range] using hi), cost]
  omega

lemma path_play_le {k l : ℕ} {x y : V k → ℤ}
    (hplay : Plays (pathGraph (k + 2)) x l y) (hn : ∀ u, 0 ≤ x u)
    (hm : (∑ u, x u) = (k : ℤ)) : (l : ℤ) ≤ potential x := by
  induction hplay with
  | nil x => simpa using potential_nonneg x
  | @cons x y l v hv htail ih =>
    have hx := fire_nonneg _ x v hn hv
    have hm' := (fire_total (pathGraph (k + 2)) x v).trans hm
    have hl := ih hx hm'
    have hp := (path_step x v hm hv).1
    omega

lemma path_play_realize {k : ℕ} (l : ℕ) (x : V k → ℤ) (hn : ∀ u, 0 ≤ x u)
    (hm : (∑ u, x u) = (k : ℤ)) (hb : ∀ i ≤ k, 0 ≤ balance x i)
    (hl : potential x = l) : ∃ y, Plays (pathGraph (k + 2)) x l y := by
  induction l generalizing x with
  | zero => exact ⟨x, Plays.nil x⟩
  | succ l ih =>
    obtain ⟨v, hv⟩ := path_ready x (by omega) hb
    have hx := fire_nonneg _ x v hn hv
    have hm' := (fire_total (pathGraph (k + 2)) x v).trans hm
    obtain ⟨he, hb'⟩ := (path_step x v hm hv).2 hb
    obtain ⟨y, hy⟩ := ih _ hx hm' hb' (by omega)
    exact ⟨y, Plays.cons v hv hy⟩

lemma path_greatest (k : ℕ) :
    IsGreatest (lengths (pathGraph (k + 2)) k) ((k + 2).choose 3) := by
  constructor
  · obtain ⟨y, hy⟩ := path_play_realize ((k + 2).choose 3) (pile k 0) (pile_nonneg k 0)
      (pile_total k 0) (pile_balance k) (pile_potential k)
    exact ⟨pile k 0, y, pile_nonneg k 0, pile_total k 0, hy⟩
  · rintro l ⟨x, y, hx, hm, h⟩
    have h₀ := path_play_le h hx hm
    have h₁ := potential_upper x hx hm
    exact_mod_cast h₀.trans h₁


abbrev star (k : ℕ) := starGraph (0 : V k)

lemma degree_irrel {A : Type} (G : SimpleGraph A) (v : A)
    (s t : Fintype (G.neighborSet v)) : @SimpleGraph.degree A G v s = @SimpleGraph.degree A G v t := by
  rw [Subsingleton.elim s t]

lemma star_root_degree (k : ℕ) {t : Fintype ((star k).neighborSet 0)} :
    @SimpleGraph.degree (V k) (star k) 0 t = k + 1 := by
  have h := degree_starGraph_center (r := (0 : V k))
  rw [Fintype.card_fin, show k + 2 - 1 = k + 1 by omega] at h
  exact (degree_irrel (star k) 0 t _).trans h

lemma star_leaf_degree {k : ℕ} (v : V k) (hv : v ≠ 0)
    {t : Fintype ((star k).neighborSet v)} :
    @SimpleGraph.degree (V k) (star k) v t = 1 := by
  have h := degree_starGraph_of_ne_center hv
  exact (degree_irrel (star k) v t _).trans h

lemma star_leaf_root {k : ℕ} (x : V k → ℤ) (v : V k) (hv : v ≠ 0) :
    fire (star k) x v 0 = x 0 + 1 := by
  simp [fire, star, starGraph_adj, hv, hv.symm]

lemma star_leaf_self {k : ℕ} (x : V k → ℤ) (v : V k) (hv : v ≠ 0) :
    fire (star k) x v v = x v - 1 := by
  simp [fire, star_leaf_degree v hv]

lemma star_play_le {k l : ℕ} {x y : V k → ℤ}
    (hplay : Plays (star k) x l y) (hn : ∀ u, 0 ≤ x u)
    (hm : (∑ u, x u) = (k : ℤ)) : (l : ℤ) + x 0 ≤ k := by
  induction hplay with
  | nil x =>
    have h₁ : x 0 ≤ ∑ u, x u := single_le_sum (fun u _ => hn u) (mem_univ 0)
    omega
  | @cons x y l v hv htail ih =>
    have he : v ≠ 0 := by
      intro h
      subst v
      rw [star_root_degree k] at hv
      have h₁ : x 0 ≤ ∑ u, x u := single_le_sum (fun u _ => hn u) (mem_univ 0)
      omega
    have h₁ := ih (fire_nonneg _ x v hn hv) ((fire_total (star k) x v).trans hm)
    rw [star_leaf_root x v he] at h₁
    omega

lemma star_play_realize {k : ℕ} (l : ℕ) (x : V k → ℤ) (v : V k) (hv : v ≠ 0)
    (hx : (l : ℤ) ≤ x v) : ∃ y, Plays (star k) x l y := by
  induction l generalizing x with
  | zero => exact ⟨x, Plays.nil x⟩
  | succ l ih =>
    obtain ⟨y, hy⟩ := ih (fire (star k) x v) (by rw [star_leaf_self x v hv]; omega)
    refine ⟨y, Plays.cons v ?_ hy⟩
    rw [star_leaf_degree v hv]
    omega

lemma star_greatest (k : ℕ) : IsGreatest (lengths (star k) k) k := by
  let v : V k := ⟨1, by omega⟩
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    change 1 = 0 at h'
    omega
  constructor
  · obtain ⟨y, hy⟩ := star_play_realize k (pile k v) v hv (by simp [pile])
    exact ⟨pile k v, y, pile_nonneg k v, pile_total k v, hy⟩
  · rintro l ⟨x, y, hx, hm, hp⟩
    have h := star_play_le hp hx hm
    have h₀ := hx 0
    omega

end OMA.X_mo_178545

open OMA.X_mo_178545 OMA.S_mo_178545 SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_178545.main := by
  intro k
  exact ⟨tree_critical _ (path_tree k), tree_critical _ (isTree_starGraph (0 : V k)),
    path_greatest k, star_greatest k⟩
