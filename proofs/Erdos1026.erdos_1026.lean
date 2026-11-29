import FormalConjectures.ErdosProblems.«1026»

open Erdos1026 Filter MeasureTheory

private lemma best_aux {n : ℕ} (x : Fin n → ℝ) (r : ℝ → ℝ → Prop)
    (hr_refl : ∀ a, r a a) (hr_trans : ∀ {a b c}, r a b → r b c → r a c) :
    ∃ f : Fin n → ℝ,
      (∀ i, ∃ I : Finset (Fin n),
        (∀ ⦃a⦄, a ∈ (I : Set (Fin n)) → ∀ ⦃b⦄, b ∈ (I : Set (Fin n)) → a ≤ b → r (x a) (x b)) ∧
        ∑ k ∈ I, x k = f i) ∧
      (∀ i, x i ≤ f i) ∧
      (∀ {i j : Fin n}, i < j → r (x i) (x j) → f i ≤ f j - x j) := by
  classical
  let sets : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.filter fun I => i ∈ I ∧ (∀ k ∈ I, k ≤ i) ∧
      ∀ ⦃a⦄, a ∈ (I : Set (Fin n)) → ∀ ⦃b⦄, b ∈ (I : Set (Fin n)) → a ≤ b → r (x a) (x b)
  have hsing : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ sets i := fun i => by
    simp only [sets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      forall_eq, le_refl, Finset.coe_singleton]
    exact fun a ha b hb _ => by rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]; exact hr_refl _
  have hne : ∀ i : Fin n, ((sets i).image fun I => ∑ k ∈ I, x k).Nonempty :=
    fun i => ⟨x i, Finset.mem_image.mpr ⟨{i}, hsing i, by simp⟩⟩
  let f : Fin n → ℝ := fun i => ((sets i).image fun I => ∑ k ∈ I, x k).max' (hne i)
  refine ⟨f, fun i => ?_, fun i => Finset.le_max' _ _ (Finset.mem_image.mpr ⟨{i}, hsing i, by simp⟩), ?_⟩
  · rcases Finset.mem_image.mp (Finset.max'_mem _ (hne i)) with ⟨I, hI, hsum⟩
    exact ⟨I, (Finset.mem_filter.mp hI).2.2.2, hsum⟩
  · intro i j hij hrij
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hne i)) with ⟨I, hI, hsum⟩
    rcases (Finset.mem_filter.mp hI).2 with ⟨hiI, hIle, hIr⟩
    have hj_not : j ∉ I := fun hjI => not_lt_of_ge (hIle j hjI) hij
    have hI' : insert j I ∈ sets j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j I, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkI
        · exact le_rfl
        · exact le_trans (hIle k hkI) hij.le
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haI <;> rcases hb with rfl | hbI
        · exact hr_refl _
        · exact absurd (lt_of_le_of_lt (hIle b hbI) hij) (not_lt_of_ge hab)
        · exact hr_trans (hIr haI hiI (hIle a haI)) hrij
        · exact hIr haI hbI hab
    have hle : f i + x j ≤ f j := by
      rw [← show ∑ k ∈ insert j I, x k = f i + x j by rw [Finset.sum_insert hj_not, hsum, add_comm]]
      exact Finset.le_max' ((sets j).image fun J => ∑ k ∈ J, x k) _
        (Finset.mem_image.mpr ⟨insert j I, hI', rfl⟩)
    linarith

private lemma one_mem_admissibleConstants : (1 : ℝ) ∈ admissibleConstants := by
  intro ε hε
  refine Filter.Eventually.of_forall fun n x hx hx_pos => ?_
  suffices ∃ S ∈ monotonicSubsequenceSums x, (1 / Real.sqrt (n : ℝ)) * (∑ i, x i) ≤ S by
    rcases this with ⟨S, hS, hle⟩
    exact ⟨S, hS, le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun i _ => (hx_pos i).le)) hle⟩
  classical
  by_cases hn : n = 0
  · subst hn; exact ⟨0, ⟨∅, Or.inl (fun a => a.elim0), by simp⟩, by simp⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨A, hA_mem, hx_le_A, hA_step⟩ := best_aux x (· ≤ ·) le_refl (fun h1 h2 => le_trans h1 h2)
  obtain ⟨B, hB_mem, hx_le_B, hB_step⟩ := best_aux x (· ≥ ·) le_refl (fun h1 h2 => le_trans h2 h1)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  let M_A : ℝ := (Finset.univ.image A).max' (huniv_ne.image A)
  let M_B : ℝ := (Finset.univ.image B).max' (huniv_ne.image B)
  let M : ℝ := max M_A M_B
  have hA_le_M : ∀ i : Fin n, A i ≤ M := fun i =>
    le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem A (Finset.mem_univ i))) (le_max_left _ _)
  have hB_le_M : ∀ i : Fin n, B i ≤ M := fun i =>
    le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem B (Finset.mem_univ i))) (le_max_right _ _)
  have hM_nonneg : 0 ≤ M := by
    let i0 : Fin n := ⟨0, hn_pos⟩
    linarith [hx_pos i0, hx_le_A i0, hA_le_M i0]
  have hM_mem : M ∈ monotonicSubsequenceSums x := by
    rcases max_choice M_A M_B with h | h
    · rw [show M = M_A from h]
      rcases Finset.mem_image.mp (Finset.max'_mem _ (huniv_ne.image A)) with ⟨i, _, hi⟩
      rw [← hi]; rcases hA_mem i with ⟨I, hI, hs⟩; exact ⟨I, Or.inl hI, hs⟩
    · rw [show M = M_B from h]
      rcases Finset.mem_image.mp (Finset.max'_mem _ (huniv_ne.image B)) with ⟨i, _, hi⟩
      rw [← hi]; rcases hB_mem i with ⟨I, hI, hs⟩; exact ⟨I, Or.inr hI, hs⟩
  let R : Fin n → Set (ℝ × ℝ) := fun i => Set.Ioc (A i - x i) (A i) ×ˢ Set.Ioc (B i - x i) (B i)
  have hR_sub : (⋃ i ∈ (Finset.univ : Finset (Fin n)), R i) ⊆ Set.Ioc 0 M ×ˢ Set.Ioc 0 M := by
    intro p hp
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hp
    rcases hp with ⟨i, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨⟨by linarith [hx_le_A i], le_trans hu2 (hA_le_M i)⟩,
      ⟨by linarith [hx_le_B i], le_trans hv2 (hB_le_M i)⟩⟩
  have hR_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint R := by
    intro i _ j _ hij
    have haux : ∀ {a b : Fin n}, a < b → Disjoint (R a) (R b) := fun hab =>
      Set.disjoint_left.mpr fun p hpa hpb => by
        rcases lt_or_gt_of_ne (fun h => hab.ne (hx h)) with h | h
        · have := hA_step hab h.le; linarith [hpa.1.2, hpb.1.1]
        · have := hB_step hab h.le; linarith [hpa.2.2, hpb.2.1]
    rcases lt_or_gt_of_ne hij with h | h
    · exact haux h
    · exact (haux h).symm
  have hvol_le : ∑ i : Fin n, ENNReal.ofReal (x i ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
    calc ∑ i : Fin n, ENNReal.ofReal (x i ^ 2)
      _ = ∑ i ∈ Finset.univ, volume (R i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change ENNReal.ofReal (x i ^ 2) = volume (Set.Ioc (A i - x i) (A i) ×ˢ Set.Ioc (B i - x i) (B i))
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
            sub_sub_cancel, sub_sub_cancel, ← ENNReal.ofReal_mul (hx_pos i).le, sq]
      _ = volume (⋃ i ∈ (Finset.univ : Finset (Fin n)), R i) :=
          (measure_biUnion_finset hR_disj fun _ _ => measurableSet_Ioc.prod measurableSet_Ioc).symm
      _ ≤ volume (Set.Ioc 0 M ×ˢ Set.Ioc 0 M) := measure_mono hR_sub
      _ = ENNReal.ofReal (M ^ 2) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul hM_nonneg, sq]
  have hsum_sq_le : ∑ i : Fin n, x i ^ 2 ≤ M ^ 2 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg (x i)] at hvol_le
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp hvol_le
  have hcs : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x)
  have hsq_bound : (∑ i : Fin n, x i) ^ 2 ≤ (Real.sqrt (n : ℝ) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg n))
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ => (hx_pos i).le
  have hrhs_nonneg : 0 ≤ Real.sqrt (n : ℝ) * M := mul_nonneg (Real.sqrt_nonneg _) hM_nonneg
  refine ⟨M, hM_mem, ?_⟩
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))]
  nlinarith

private lemma one_mem_upperBounds_admissibleConstants :
    (1 : ℝ) ∈ upperBounds admissibleConstants := by
  intro c hc
  by_contra hlt
  have hlt' : 1 < c := lt_of_not_ge hlt
  set δ : ℝ := (c - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  rcases Filter.eventually_atTop.mp (hc δ hδ) with ⟨N0, hN0⟩
  set k : ℕ := N0 + 1
  have hk_pos : 0 < k := Nat.succ_pos N0
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let key : Fin (k ^ 2) → ℕ := fun i => k * (i.val / k) + (k - 1 - i.val % k)
  have hkey_lt : ∀ i : Fin (k ^ 2), key i < k ^ 2 := fun i => by
    have hq : i.val / k < k := Nat.div_lt_of_lt_mul (by simpa [sq] using i.isLt)
    have hr : k - 1 - i.val % k < k := by omega
    have := Nat.mul_le_mul_left k hq
    dsimp only [key]; nlinarith
  have hkey_inj : Function.Injective key := fun i j hij => by
    dsimp only [key] at hij
    have hri : k - 1 - i.val % k < k := by omega
    have hrj : k - 1 - j.val % k < k := by omega
    have h1 : (k * (i.val / k) + (k - 1 - i.val % k)) / k = i.val / k := by
      rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hri, add_zero]
    have h2 : (k * (j.val / k) + (k - 1 - j.val % k)) / k = j.val / k := by
      rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hrj, add_zero]
    have hq : i.val / k = j.val / k := by rw [← h1, hij, h2]
    have hmi : i.val % k < k := Nat.mod_lt _ hk_pos
    have hmj : j.val % k < k := Nat.mod_lt _ hk_pos
    rw [hq] at hij
    have hr : i.val % k = j.val % k := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, hq, hr])
  have hkey_same : ∀ {i j : Fin (k ^ 2)}, i < j → i.val / k = j.val / k → key j < key i := by
    intro i j hij hq
    have hri := Nat.mod_lt i.val hk_pos; have hrj := Nat.mod_lt j.val hk_pos
    have hi := Nat.div_add_mod i.val k; have hj := Nat.div_add_mod j.val k
    have hij_val : i.val < j.val := hij
    rw [hq] at hi; dsimp only [key]; rw [hq]; omega
  have hkey_diff : ∀ {i j : Fin (k ^ 2)}, i.val / k < j.val / k → key i < key j := by
    intro i j hq
    have hri' : k - 1 - i.val % k < k := by omega
    have hmul := Nat.mul_le_mul_left k hq
    dsimp only [key]; nlinarith
  set η : ℝ := δ / (2 * (k ^ 2 : ℝ))
  have hη : 0 < η := by positivity
  let x : Fin (k ^ 2) → ℝ := fun i => 1 + η * (key i : ℝ)
  have hx_inj : Function.Injective x := fun i j hij =>
    hkey_inj (Nat.cast_injective (mul_left_cancel₀ hη.ne' (by dsimp only [x] at hij; linarith)))
  have hx_ge_one : ∀ i : Fin (k ^ 2), 1 ≤ x i := fun i => by
    dsimp only [x]; linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (key i))]
  have hx_le : ∀ i : Fin (k ^ 2), x i ≤ 1 + δ / 2 := fun i => by
    have hki : (key i : ℝ) ≤ (k ^ 2 : ℝ) := by exact_mod_cast (hkey_lt i).le
    have hprod := mul_le_mul_of_nonneg_left hki hη.le
    have hηk : η * (k ^ 2 : ℝ) = δ / 2 := by dsimp only [η]; field_simp
    dsimp only [x]; linarith
  rcases hN0 (k ^ 2) (by dsimp only [k]; nlinarith) x hx_inj (fun i => by linarith [hx_ge_one i]) with
    ⟨S, ⟨I, hmono, hS_eq⟩, hS_ge⟩
  have hI_card : I.card ≤ k := by
    rcases hmono with hinc | hdec
    · have hinj : Set.InjOn (fun i : Fin (k ^ 2) => i.val / k) ↑I := fun i hi j hj hq => by
        dsimp only at hq
        have aux : ∀ {a b : Fin (k ^ 2)}, a ∈ (I : Set _) → b ∈ (I : Set _) →
            a < b → a.val / k = b.val / k → False := fun ha hb hab hq' => by
          have hklt := hkey_same hab hq'
          have hxle : x a ≤ x b := hinc ha hb hab.le
          have : key a ≤ key b := Nat.cast_le.mp (by dsimp only [x] at hxle; nlinarith)
          omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact aux hi hj h hq
        · exact aux hj hi h hq.symm
      exact (Finset.card_image_of_injOn hinj).symm.trans_le
        ((Finset.card_le_card fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa [sq] using i.isLt))).trans_eq
          (Finset.card_range k))
    · have hinj : Set.InjOn (fun i : Fin (k ^ 2) => i.val % k) ↑I := fun i hi j hj hrm => by
        dsimp only at hrm
        have aux : ∀ {a b : Fin (k ^ 2)}, a ∈ (I : Set _) → b ∈ (I : Set _) →
            a < b → a.val / k = b.val / k := fun ha hb hab => by
          by_contra hq_ne
          have hklt := hkey_diff (lt_of_le_of_ne (Nat.div_le_div_right hab.le) hq_ne)
          have hxge : x b ≤ x a := hdec ha hb hab.le
          have : key b ≤ key a := Nat.cast_le.mp (by dsimp only [x] at hxge; nlinarith)
          omega
        by_contra hne
        have hq : i.val / k = j.val / k := by
          rcases lt_or_gt_of_ne hne with h | h
          · exact aux hi hj h
          · exact (aux hj hi h).symm
        exact hne (Fin.ext (by rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, hq, hrm]))
      exact (Finset.card_image_of_injOn hinj).symm.trans_le
        ((Finset.card_le_card fun r hr => by
          rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.mod_lt _ hk_pos)).trans_eq (Finset.card_range k))
  have hS_le : S ≤ (k : ℝ) * (1 + δ / 2) := by
    calc S = ∑ i ∈ I, x i := hS_eq.symm
      _ ≤ ∑ _i ∈ I, (1 + δ / 2) := Finset.sum_le_sum fun i _ => hx_le i
      _ = (I.card : ℝ) * (1 + δ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (1 + δ / 2) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI_card) (by linarith)
  have hsum_ge : (k ^ 2 : ℝ) ≤ ∑ i : Fin (k ^ 2), x i :=
    (by simp : (k ^ 2 : ℝ) = ∑ _i : Fin (k ^ 2), (1 : ℝ)).trans_le (Finset.sum_le_sum fun i _ => hx_ge_one i)
  have hsqrt_eq : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)]
  have hc_sub : c - δ = 1 + δ := by dsimp only [δ]; ring
  rw [hsqrt_eq, hc_sub] at hS_ge
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg (by linarith : 0 ≤ 1 + δ) hk_real_pos.le)
  have hsimp : (1 + δ) / (k : ℝ) * (k ^ 2 : ℝ) = (k : ℝ) * (1 + δ) := by field_simp
  nlinarith

theorem OMA.solution : type_of% @Erdos1026.erdos_1026 :=
  ⟨one_mem_admissibleConstants, one_mem_upperBounds_admissibleConstants⟩
