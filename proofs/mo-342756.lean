import OMAStatements.S_mo_342756

namespace OMA.S_mo_342756

private lemma mem_decTuples {n m : ℕ} {t : Fin n → ℕ} :
    t ∈ decTuples n m ↔
      (∀ i : Fin n, t i ≤ m) ∧ (∀ i j : Fin n, i ≤ j → t j ≤ t i) := by
  induction n generalizing m with
  | zero =>
    simp only [decTuples, Finset.mem_singleton]
    constructor
    · intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · intro _
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    simp only [decTuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, s, hs, rfl⟩
      have hsm := ih.mp hs
      have ham : a ≤ m := Nat.lt_succ_iff.mp ha
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ham (fun k => le_trans (hsm.1 k) ham) i
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => le_refl a) (fun j' _ => hsm.1 j') j
        · refine Fin.cases (fun h => absurd h (by simp))
            (fun j' h => hsm.2 i' j' (Fin.succ_le_succ_iff.mp h)) j
    · rintro ⟨hb, hdec⟩
      refine ⟨t 0, Nat.lt_succ_of_le (hb 0), fun i => t i.succ, ?_, ?_⟩
      · exact ih.mpr ⟨fun i => hdec 0 i.succ (Fin.zero_le _),
          fun i j hij => hdec i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)⟩
      · funext i
        refine Fin.cases rfl (fun _ => rfl) i

private lemma sum_range_choose_add (n m : ℕ) :
    (∑ a ∈ Finset.range (m + 1), Nat.choose (a + n) n) = Nat.choose (m + n + 1) (n + 1) := by
  induction m with
  | zero =>
    simp [Nat.choose_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + n = m + n + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (m + n + 1) n).symm

private lemma card_decTuples (n m : ℕ) : (decTuples n m).card = Nat.choose (m + n) n := by
  induction n generalizing m with
  | zero =>
    simp [decTuples]
  | succ n ih =>
    unfold decTuples
    rw [Finset.card_biUnion]
    · have hterm : ∀ a ∈ Finset.range (m + 1),
          ((decTuples n a).image (Fin.cons (α := fun _ => ℕ) a)).card = Nat.choose (a + n) n := by
        intro a _
        rw [Finset.card_image_of_injective]
        · exact ih a
        · intro s1 s2 h
          funext i
          have hi := congrFun h i.succ
          simpa using hi
      rw [Finset.sum_congr rfl hterm, sum_range_choose_add, add_assoc]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t hta htb
      rcases Finset.mem_image.mp hta with ⟨s1, _, rfl⟩
      rcases Finset.mem_image.mp htb with ⟨s2, _, h2⟩
      have h0 := congrFun h2 0
      simp at h0
      exact hab h0.symm

private lemma card_hilbertSlice (n m : ℕ) : (hilbertSlice n m).card = Nat.choose (m + n) n := by
  unfold hilbertSlice
  rw [Finset.card_image_of_injective]
  · exact card_decTuples n m
  · intro t1 t2 h
    funext i
    have hi := congrFun h i.succ
    simp at hi
    exact hi

private lemma mem_hilbertSlice {n m : ℕ} {v : Fin (n + 1) → ℤ} :
    v ∈ hilbertSlice n m ↔ InDualCone n m v ∧ v 0 = 1 := by
  unfold hilbertSlice
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htd := mem_decTuples.mp ht
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · simp only [Fin.cons_zero]
      decide
    · intro i
      simp
    · intro i
      simp only [Fin.cons_succ, Fin.cons_zero, mul_one]
      exact Int.ofNat_le.mpr (htd.1 i)
    · intro i j hij
      simp only [Fin.cons_succ]
      exact Int.ofNat_le.mpr (htd.2 i j hij)
  · rintro ⟨⟨_, hnonneg, hle, hdec⟩, hv0⟩
    refine ⟨fun i => (v i.succ).toNat, ?_, ?_⟩
    · refine mem_decTuples.mpr ⟨?_, ?_⟩
      · intro i
        have hi := hle i
        rw [hv0, mul_one] at hi
        omega
      · intro i j hij
        have h1 := hnonneg i
        have h2 := hnonneg j
        have h3 := hdec i j hij
        omega
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hv0.symm
      · simp only [Fin.cons_succ]
        exact Int.toNat_of_nonneg (hnonneg i)

private lemma dualCone_v0_zero {n m : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : InDualCone n m v) (hv0 : v 0 = 0) : v = 0 := by
  funext j
  refine Fin.cases hv0 (fun i => ?_) j
  have h1 := hv.2.1 i
  have h2 := hv.2.2.1 i
  rw [hv0, mul_zero] at h2
  exact le_antisymm h2 h1

private lemma hilbertSlice_isHilbert {n m : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : v ∈ hilbertSlice n m) : IsHilbertElem n m v := by
  rcases mem_hilbertSlice.mp hv with ⟨hcone, hv0⟩
  refine ⟨hcone, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    rw [hv0] at this
    exact one_ne_zero this
  · intro u w hu hw hu0 hw0 hsum
    have hu_pos : 1 ≤ u 0 := by
      have hge := hu.1
      by_contra hlt
      have huz : u 0 = 0 := by omega
      exact hu0 (dualCone_v0_zero hu huz)
    have hw_pos : 1 ≤ w 0 := by
      have hge := hw.1
      by_contra hlt
      have hwz : w 0 = 0 := by omega
      exact hw0 (dualCone_v0_zero hw hwz)
    have h0 := congrFun hsum 0
    simp only [Pi.add_apply] at h0
    omega

private lemma inDualCone_zero (n m : ℕ) : InDualCone n m 0 := by
  refine ⟨le_refl 0, fun _ => le_refl 0, fun _ => by simp, fun _ _ _ => le_refl 0⟩

private lemma inDualCone_add {n m : ℕ} {u w : Fin (n + 1) → ℤ}
    (hu : InDualCone n m u) (hw : InDualCone n m w) : InDualCone n m (u + w) := by
  refine ⟨add_nonneg hu.1 hw.1, fun i => add_nonneg (hu.2.1 i) (hw.2.1 i), ?_, ?_⟩
  · intro i
    simp only [Pi.add_apply, mul_add]
    exact add_le_add (hu.2.2.1 i) (hw.2.2.1 i)
  · intro i j hij
    exact add_le_add (hu.2.2.2 i j hij) (hw.2.2.2 i j hij)

private lemma inDualCone_nsmul {n m : ℕ} (k : ℕ) {u : Fin (n + 1) → ℤ}
    (hu : InDualCone n m u) : InDualCone n m (fun j => (k : ℤ) * u j) := by
  have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  refine ⟨mul_nonneg hk hu.1, fun i => mul_nonneg hk (hu.2.1 i), ?_, ?_⟩
  · intro i
    have h := mul_le_mul_of_nonneg_left (hu.2.2.1 i) hk
    simpa [mul_left_comm] using h
  · intro i j hij
    exact mul_le_mul_of_nonneg_left (hu.2.2.2 i j hij) hk

private lemma inDualCone_sum {n m : ℕ} (G : Finset (Fin (n + 1) → ℤ))
    (hG : ∀ g ∈ G, InDualCone n m g) (c : (Fin (n + 1) → ℤ) → ℕ) :
    InDualCone n m (fun j => ∑ g ∈ G, (c g : ℤ) * g j) := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact inDualCone_zero n m
  | insert a s ha ih =>
    have ha_cone : InDualCone n m a := hG a (Finset.mem_insert_self a s)
    have hs_cone : ∀ g ∈ s, InDualCone n m g := fun g hg => hG g (Finset.mem_insert_of_mem hg)
    have hadd := inDualCone_add (inDualCone_nsmul (c a) ha_cone) (ih hs_cone)
    have heq : (fun j => ∑ g ∈ insert a s, (c g : ℤ) * g j) =
        (fun j => (c a : ℤ) * a j) + (fun j => ∑ g ∈ s, (c g : ℤ) * g j) := by
      funext j
      rw [Finset.sum_insert ha]
      rfl
    rw [heq]
    exact hadd

private lemma generating_set_contains_hilbert {n m : ℕ}
    (G : Finset (Fin (n + 1) → ℤ))
    (hG : ∀ g ∈ G, InDualCone n m g)
    (hgen : ∀ v : Fin (n + 1) → ℤ, InDualCone n m v → InAdditiveSubmonoid G v) :
    hilbertSlice n m ⊆ G ∧ (hilbertSlice n m).card ≤ G.card := by
  classical
  have hsub : hilbertSlice n m ⊆ G := by
    intro v hv
    have hhilb := hilbertSlice_isHilbert hv
    have hv0 : v 0 = 1 := (mem_hilbertSlice.mp hv).2
    rcases hgen v hhilb.1 with ⟨c, hc⟩
    have hex : ∃ g₀ ∈ G, c g₀ ≠ 0 ∧ g₀ 0 ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hzero : (∑ g ∈ G, (c g : ℤ) * g 0) = 0 := by
        refine Finset.sum_eq_zero (fun g hg => ?_)
        by_cases hcg : c g = 0
        · simp [hcg]
        · simp [hnone g hg hcg]
      have h0 := hc 0
      rw [hzero, hv0] at h0
      exact zero_ne_one h0
    rcases hex with ⟨g₀, hg₀G, hcg₀, hg₀0⟩
    let c' : (Fin (n + 1) → ℤ) → ℕ := fun g => if g = g₀ then c g - 1 else c g
    let w : Fin (n + 1) → ℤ := fun j => ∑ g ∈ G, (c' g : ℤ) * g j
    have hw_cone : InDualCone n m w := inDualCone_sum G hG c'
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0
      exact hg₀0 (congrFun h0 0)
    have hsum : g₀ + w = v := by
      funext j
      simp only [Pi.add_apply, w]
      rw [← hc j, ← Finset.add_sum_erase G _ hg₀G, ← Finset.add_sum_erase G _ hg₀G]
      have hrest : (∑ g ∈ G.erase g₀, (c' g : ℤ) * g j) =
          (∑ g ∈ G.erase g₀, (c g : ℤ) * g j) := by
        refine Finset.sum_congr rfl (fun g hg => ?_)
        have hne : g ≠ g₀ := (Finset.mem_erase.mp hg).1
        simp [c', hne]
      rw [hrest]
      have hterm : g₀ j + (c' g₀ : ℤ) * g₀ j = (c g₀ : ℤ) * g₀ j := by
        simp only [c', if_pos rfl]
        have h1 : 1 ≤ c g₀ := Nat.pos_of_ne_zero hcg₀
        have hcast : ((c g₀ - 1 : ℕ) : ℤ) = (c g₀ : ℤ) - 1 := Int.ofNat_sub h1
        rw [hcast, sub_mul, one_mul, add_sub_cancel]
      rw [← add_assoc, hterm]
    have hw_zero : w = 0 := by
      by_contra hwnz
      exact hhilb.2.2 g₀ w (hG g₀ hg₀G) hw_cone hg₀_ne hwnz hsum
    rw [hw_zero, add_zero] at hsum
    rw [← hsum]
    exact hg₀G
  exact ⟨hsub, Finset.card_le_card hsub⟩

private lemma rayGen_inDualCone (n m : ℕ) (k : Fin (n + 1)) :
    InDualCone n m (rayGen n m k) := by
  refine ⟨by simp [rayGen], ?_, ?_, ?_⟩
  · intro i
    unfold rayGen
    simp only [Fin.succ_ne_zero, ↓reduceIte]
    split_ifs
    · exact Int.natCast_nonneg m
    · exact le_refl 0
  · intro i
    unfold rayGen
    simp only [Fin.succ_ne_zero, ↓reduceIte, mul_one]
    split_ifs
    · exact le_refl (m : ℤ)
    · exact Int.natCast_nonneg m
  · intro i j hij
    unfold rayGen
    simp only [Fin.succ_ne_zero, ↓reduceIte]
    split_ifs with hj hi
    · exact le_refl (m : ℤ)
    · exact absurd (le_trans (Fin.succ_le_succ_iff.mpr hij) hj) hi
    · exact Int.natCast_nonneg m
    · exact le_refl 0

private lemma rayGen_linIndep {n m : ℕ} (hm : 1 ≤ m) (c : Fin (n + 1) → ℚ)
    (h : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1), c k * (rayGen n m k j : ℚ)) = 0) :
    ∀ k : Fin (n + 1), c k = 0 := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htail : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1), if j ≤ k then c k else 0) = 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h0 := h 0
      simpa [rayGen, Fin.zero_le] using h0
    · have hj_eq : (∑ k : Fin (n + 1), c k * (rayGen n m k j : ℚ)) =
          (∑ k : Fin (n + 1), if j ≤ k then c k else 0) * (m : ℚ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        unfold rayGen
        simp only [hj, ↓reduceIte]
        split_ifs <;> simp
      have h0 := h j
      rw [hj_eq] at h0
      exact (mul_eq_zero.mp h0).resolve_right hm_ne
  intro k
  by_cases hkn : k.val + 1 < n + 1
  · let k' : Fin (n + 1) := ⟨k.val + 1, hkn⟩
    have hdiff : (∑ r : Fin (n + 1), if k ≤ r then c r else 0) -
        (∑ r : Fin (n + 1), if k' ≤ r then c r else 0) = c k := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ r : Fin (n + 1),
          (if k ≤ r then c r else 0) - (if k' ≤ r then c r else 0) =
          if r = k then c k else 0 := by
        intro r
        by_cases hrk : r = k
        · subst hrk
          have hnot : ¬ (k' ≤ r) := by
            simp only [Fin.le_def, k']
            omega
          simp [hnot]
        · have hiff : k ≤ r ↔ k' ≤ r := by
            simp only [Fin.le_def, k']
            have hne : r.val ≠ k.val := fun heq => hrk (Fin.ext heq)
            omega
          by_cases hle : k ≤ r
          · simp [hrk, hle, hiff.mp hle]
          · simp [hrk, hle, mt hiff.mpr hle]
      simp [hpt]
    rw [htail k, htail k', sub_zero] at hdiff
    exact hdiff.symm
  · have honly : (∑ r : Fin (n + 1), if k ≤ r then c r else 0) = c k := by
      have hpt : ∀ r : Fin (n + 1), (if k ≤ r then c r else 0) = if r = k then c k else 0 := by
        intro r
        by_cases hrk : r = k
        · subst hrk
          simp
        · have hnot : ¬ (k ≤ r) := by
            simp only [Fin.le_def]
            have hne : r.val ≠ k.val := fun heq => hrk (Fin.ext heq)
            have hrlt := r.isLt
            omega
          simp [hrk, hnot]
      simp [hpt]
    have hk0 := htail k
    rw [honly] at hk0
    exact hk0

private lemma baryWeight_tail_sum {n m : ℕ} (x : Fin (n + 1) → ℚ) :
    ∀ d : ℕ, ∀ r : ℕ, (hr : r + d = n) → 1 ≤ r →
      (∑ k : Fin (n + 1), if r ≤ k.val then baryWeight n m x k else 0) =
        x ⟨r, by omega⟩ / (m : ℚ) := by
  intro d
  induction d with
  | zero =>
    intro r hr hr1
    let rn : Fin (n + 1) := ⟨r, by omega⟩
    have hpt : ∀ k : Fin (n + 1),
        (if r ≤ k.val then baryWeight n m x k else 0) =
        if k = rn then baryWeight n m x rn else 0 := by
      intro k
      by_cases hkr : k = rn
      · subst hkr
        simp [rn]
      · have hnot : ¬ (r ≤ k.val) := by
          intro hle
          apply hkr
          apply Fin.ext
          have hklt := k.isLt
          simp only [rn]
          omega
        simp [hkr, hnot]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold baryWeight
    have hr0 : ¬ (rn.val = 0) := by
      simp only [rn]
      omega
    have hrlt : ¬ (rn.val + 1 < n + 1) := by
      simp only [rn]
      omega
    simp [hr0, hrlt, rn]
  | succ d ih =>
    intro r hr hr1
    let r0 : Fin (n + 1) := ⟨r, by omega⟩
    have hsplit : ∀ k : Fin (n + 1),
        (if r ≤ k.val then baryWeight n m x k else 0) =
        (if k = r0 then baryWeight n m x r0 else 0) +
        (if r + 1 ≤ k.val then baryWeight n m x k else 0) := by
      intro k
      by_cases hkr : k = r0
      · subst hkr
        have hnot : ¬ (r + 1 ≤ r0.val) := by
          simp only [r0]
          omega
        simp [r0, hnot]
      · have hiff : r ≤ k.val ↔ r + 1 ≤ k.val := by
          have hne : k.val ≠ r := fun heq => hkr (Fin.ext heq)
          omega
        by_cases hle : r ≤ k.val
        · simp [hkr, hle, hiff.mp hle]
        · simp [hkr, hle, mt hiff.mpr hle]
    rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ih (r + 1) (by omega) (by omega)]
    unfold baryWeight
    have hr0 : ¬ (r0.val = 0) := by
      simp only [r0]
      omega
    have hrlt : r0.val + 1 < n + 1 := by
      simp only [r0]
      omega
    simp only [hr0, ↓reduceIte, hrlt, ↓reduceDIte]
    rw [← add_div, sub_add_cancel]

private lemma baryWeight_total_sum {n m : ℕ} (x : Fin (n + 1) → ℚ) :
    (∑ k : Fin (n + 1), baryWeight n m x k) = x 0 := by
  have hsplit : ∀ k : Fin (n + 1),
      baryWeight n m x k =
      (if k = 0 then baryWeight n m x 0 else 0) +
      (if 1 ≤ k.val then baryWeight n m x k else 0) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1 : 1 ≤ k.val := by
        have hne : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        omega
      simp [hk0, hk1]
  rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases n with
  | zero =>
    have hrest : (∑ k : Fin 1, if 1 ≤ k.val then baryWeight 0 m x k else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp
    rw [hrest, add_zero]
    unfold baryWeight
    simp
  | succ n' =>
    have htail := baryWeight_tail_sum (n := n' + 1) (m := m) x n' 1 (by omega) (le_refl 1)
    rw [htail]
    unfold baryWeight
    simp

private lemma baryWeight_props {n m : ℕ} (hm : 1 ≤ m) (x : Fin (n + 1) → ℚ)
    (hx : InPolytope n m x) :
    0 ≤ 1 - x 0 ∧
    (∀ k : Fin (n + 1), 0 ≤ baryWeight n m x k) ∧
    (1 - x 0) + (∑ k : Fin (n + 1), baryWeight n m x k) = 1 ∧
    (∀ j : Fin (n + 1),
      (∑ k : Fin (n + 1), baryWeight n m x k * (rayGen n m k j : ℚ)) = x j) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have htot := baryWeight_total_sum (n := n) (m := m) x
  refine ⟨sub_nonneg.mpr hx.2.1, ?_, ?_, ?_⟩
  · intro k
    unfold baryWeight
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte]
      split_ifs with hlt
      · have hle : x ⟨0 + 1, hlt⟩ ≤ (m : ℚ) * x 0 := by
          have hi : (⟨0 + 1, hlt⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ := by
            ext
            rfl
          rw [hi]
          exact hx.2.2.2.1 ⟨0, by omega⟩
        rw [sub_nonneg, div_le_iff₀ hm_pos, mul_comm]
        exact hle
      · rw [zero_div, sub_zero]
        exact hx.1
    · simp only [hk0, ↓reduceIte]
      refine div_nonneg (sub_nonneg.mpr ?_) (le_of_lt hm_pos)
      split_ifs with hlt
      · let i : Fin n := ⟨k.val - 1, by omega⟩
        let j : Fin n := ⟨k.val, by omega⟩
        have hi : i.succ = k := by
          ext
          simp only [Fin.val_succ, i]
          omega
        have hj : j.succ = ⟨k.val + 1, hlt⟩ := by
          ext
          rfl
        have hdec := hx.2.2.2.2 i j (by simp [Fin.le_def, i, j])
        rw [hi, hj] at hdec
        exact hdec
      · let i : Fin n := ⟨k.val - 1, by omega⟩
        have hi : i.succ = k := by
          ext
          simp only [Fin.val_succ, i]
          omega
        have hnn := hx.2.2.1 i
        rw [hi] at hnn
        exact hnn
  · rw [htot, sub_add_cancel]
  · intro j
    by_cases hj : j = 0
    · subst hj
      simpa [rayGen] using htot
    · have hj1 : 1 ≤ j.val := by
        have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
        omega
      have heq : (∑ k : Fin (n + 1), baryWeight n m x k * (rayGen n m k j : ℚ)) =
          (∑ k : Fin (n + 1), if j.val ≤ k.val then baryWeight n m x k else 0) * (m : ℚ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        unfold rayGen
        simp only [hj, ↓reduceIte, Fin.le_def]
        split_ifs <;> simp
      rw [heq]
      have htail := baryWeight_tail_sum (n := n) (m := m) x (n - j.val) j.val (by omega) hj1
      rw [htail, div_mul_cancel₀ _ hm_ne]

private lemma polytope_int_iff {n m : ℕ} (v : Fin (n + 1) → ℤ) :
    (InPolytope n m (fun j => (v j : ℚ)) ∧ v ≠ 0) ↔ v ∈ hilbertSlice n m := by
  rw [mem_hilbertSlice]
  constructor
  · rintro ⟨⟨h0, h1, hnn, hle, hdec⟩, hvnz⟩
    dsimp only at h0 h1 hnn hle hdec
    have hcone : InDualCone n m v := by
      refine ⟨by exact_mod_cast h0, fun i => by exact_mod_cast hnn i,
        fun i => ?_, fun i j hij => by exact_mod_cast hdec i j hij⟩
      have hi := hle i
      exact_mod_cast hi
    have hv0_ge : 0 ≤ v 0 := by exact_mod_cast h0
    have hv0_le : v 0 ≤ 1 := by exact_mod_cast h1
    have hv0_ne : v 0 ≠ 0 := fun hz => hvnz (dualCone_v0_zero hcone hz)
    exact ⟨hcone, by omega⟩
  · rintro ⟨⟨h0, hnn, hle, hdec⟩, hv0⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only
      exact_mod_cast h0
    · dsimp only
      rw [hv0]
      exact le_refl 1
    · intro i
      dsimp only
      exact_mod_cast hnn i
    · intro i
      dsimp only
      have hi := hle i
      exact_mod_cast hi
    · intro i j hij
      dsimp only
      exact_mod_cast hdec i j hij
    · intro hz
      have h := congrFun hz 0
      rw [hv0] at h
      exact one_ne_zero h

private lemma two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ]
    have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
      have := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
      have hsub : 2 * n + 1 - n = n + 1 := by omega
      rw [hsub] at this
      exact this
    have hle : Nat.choose (2 * n) n ≤ Nat.choose (2 * n + 1) n :=
      Nat.choose_le_choose n (Nat.le_succ (2 * n))
    rw [hsym, pow_succ]
    omega

private lemma four_pow_le_choose_two_mul (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  have h4 : 4 ^ n = 2 ^ (2 * n) := by
    rw [pow_mul]
    rfl
  rw [h4, ← Nat.sum_range_choose (2 * n)]
  have hle : ∀ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k ≤ Nat.choose (2 * n) n := by
    intro k _
    have hm := Nat.choose_le_middle k (2 * n)
    simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using hm
  calc
    ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k
        ≤ ∑ _k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) n := Finset.sum_le_sum hle
    _ = (2 * n + 1) * Nat.choose (2 * n) n := by simp

private lemma sq_le_two_pow_add_two (s : ℕ) : s * s ≤ 2 ^ (s + 2) := by
  induction s with
  | zero => decide
  | succ s ih =>
    match s with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | t + 3 =>
      have hpow : 2 ^ (t + 3 + 1 + 2) = 2 * 2 ^ (t + 3 + 2) := by
        rw [show t + 3 + 1 + 2 = (t + 3 + 2) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]
      have hstep : (t + 3 + 1) * (t + 3 + 1) ≤ 2 * ((t + 3) * (t + 3)) := by
        have h1 : (t + 3 + 1) * (t + 3 + 1) = (t + 3) * (t + 3) + (2 * (t + 3) + 1) := by
          rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
          omega
        have h2 : 3 * (t + 3) ≤ (t + 3) * (t + 3) :=
          Nat.mul_le_mul_right (t + 3) (by omega)
        omega
      exact le_trans hstep (Nat.mul_le_mul_left 2 ih)

private lemma superpoly_choose (C k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ C * (n + 1) ^ k < Nat.choose (2 * n) n := by
  let s : ℕ := 2 * (C + k + 3)
  let n : ℕ := 2 ^ (s + 2)
  refine ⟨n, Nat.one_le_pow _ _ (by decide), ?_⟩
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hn1 : n + 1 ≤ 2 ^ (s + 3) := by
    have hpow : 2 ^ (s + 3) = 2 ^ (s + 2) + 2 ^ (s + 2) := by
      rw [show s + 3 = (s + 2) + 1 by omega, pow_succ, mul_two]
    have hge : 1 ≤ 2 ^ (s + 2) := Nat.one_le_pow _ _ (by decide)
    omega
  have hpowk : (n + 1) ^ k ≤ 2 ^ (k * (s + 3)) := by
    calc
      (n + 1) ^ k ≤ (2 ^ (s + 3)) ^ k := Nat.pow_le_pow_left hn1 k
      _ = 2 ^ ((s + 3) * k) := (pow_mul 2 (s + 3) k).symm
      _ = 2 ^ (k * (s + 3)) := by rw [mul_comm]
  have hprod : C * (n + 1) ^ k < 2 ^ (C + k * (s + 3)) := by
    have hpos : 0 < 2 ^ (k * (s + 3)) := Nat.pow_pos (by decide : 0 < 2)
    calc
      C * (n + 1) ^ k ≤ C * 2 ^ (k * (s + 3)) := Nat.mul_le_mul_left C hpowk
      _ < 2 ^ C * 2 ^ (k * (s + 3)) := Nat.mul_lt_mul_of_pos_right hC hpos
      _ = 2 ^ (C + k * (s + 3)) := (pow_add 2 C (k * (s + 3))).symm
  have hexp : C + k * (s + 3) ≤ n := by
    have hss : C + k * (s + 3) ≤ s * s := by
      have hs3 : 3 ≤ s := by omega
      have h3k : k * 3 ≤ k * s := Nat.mul_le_mul_left k hs3
      have hC6 : C ≤ 6 * s := by omega
      have h2k6 : 2 * k + 6 ≤ s := by omega
      have hmul : (2 * k + 6) * s ≤ s * s := Nat.mul_le_mul_right s h2k6
      have hdist1 : k * (s + 3) = k * s + k * 3 := Nat.mul_add k s 3
      have hdist2 : (2 * k + 6) * s = 2 * (k * s) + 6 * s := by
        rw [Nat.add_mul, Nat.mul_assoc]
      omega
    exact le_trans hss (sq_le_two_pow_add_two s)
  have hmono : 2 ^ (C + k * (s + 3)) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  exact lt_of_lt_of_le (lt_of_lt_of_le hprod hmono) (two_pow_le_choose_two_mul n)

theorem solution :
    (∀ n m : ℕ, 1 ≤ m →
      (∀ k : Fin (n + 1), InDualCone n m (rayGen n m k)) ∧
      (∀ c : Fin (n + 1) → ℚ,
        (∀ j : Fin (n + 1), (∑ k : Fin (n + 1), c k * (rayGen n m k j : ℚ)) = 0) →
        ∀ k : Fin (n + 1), c k = 0) ∧
      (∀ x : Fin (n + 1) → ℚ, InPolytope n m x →
        0 ≤ 1 - x 0 ∧
        (∀ k : Fin (n + 1), 0 ≤ baryWeight n m x k) ∧
        (1 - x 0) + (∑ k : Fin (n + 1), baryWeight n m x k) = 1 ∧
        (∀ j : Fin (n + 1),
          (∑ k : Fin (n + 1), baryWeight n m x k * (rayGen n m k j : ℚ)) = x j)) ∧
      (∀ v : Fin (n + 1) → ℤ,
        (InPolytope n m (fun j => (v j : ℚ)) ∧ v ≠ 0) ↔ v ∈ hilbertSlice n m)) ∧
    (∀ n m : ℕ, 1 ≤ m →
      (∀ v : Fin (n + 1) → ℤ, InDualCone n m v → v 0 = 0 → v = 0) ∧
      (∀ v : Fin (n + 1) → ℤ, v ∈ hilbertSlice n m ↔ InDualCone n m v ∧ v 0 = 1) ∧
      (∀ v ∈ hilbertSlice n m, IsHilbertElem n m v) ∧
      (∀ G : Finset (Fin (n + 1) → ℤ),
        (∀ g ∈ G, InDualCone n m g) →
        (∀ v : Fin (n + 1) → ℤ, InDualCone n m v → InAdditiveSubmonoid G v) →
        hilbertSlice n m ⊆ G ∧ (hilbertSlice n m).card ≤ G.card)) ∧
    (∀ n m : ℕ, (hilbertSlice n m).card = Nat.choose (m + n) n) ∧
    ((∀ n : ℕ, 2 ^ n ≤ (hilbertSlice n n).card ∧
        4 ^ n ≤ (2 * n + 1) * (hilbertSlice n n).card) ∧
     (∀ C k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ C * (n + 1) ^ k < (hilbertSlice n n).card)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m hm
    exact ⟨rayGen_inDualCone n m, rayGen_linIndep hm, baryWeight_props hm, polytope_int_iff⟩
  · intro n m _
    exact ⟨fun _ hv hv0 => dualCone_v0_zero hv hv0, fun _ => mem_hilbertSlice,
      fun _ hv => hilbertSlice_isHilbert hv, generating_set_contains_hilbert⟩
  · exact card_hilbertSlice
  · refine ⟨fun n => ?_, fun C k => ?_⟩
    · rw [card_hilbertSlice, show n + n = 2 * n by omega]
      exact ⟨two_pow_le_choose_two_mul n, four_pow_le_choose_two_mul n⟩
    · rcases superpoly_choose C k with ⟨n, hn1, hlt⟩
      refine ⟨n, hn1, ?_⟩
      rw [card_hilbertSlice, show n + n = 2 * n by omega]
      exact hlt

end OMA.S_mo_342756

theorem OMA.solution : type_of% @OMA.S_mo_342756.main :=
  OMA.S_mo_342756.solution
