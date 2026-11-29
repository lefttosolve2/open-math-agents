import OMAStatements.S_oeis_a238342

namespace OMA.S_oeis_a238342

open Filter Topology
open scoped BigOperators

/-! ### Part 1: Compositions with lower-bounded parts and Fibonacci/tribonacci bounds -/

private def compLists (r : ℕ) (hr : 1 ≤ r) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s + 1 =>
    (Finset.Icc r (s + 1)).biUnion fun p =>
      if h : p ≤ s + 1 ∧ r ≤ p then
        (compLists r hr (s + 1 - p)).image (p :: ·)
      else ∅
termination_by s => s
decreasing_by omega

private lemma mem_compLists {r : ℕ} (hr : 1 ≤ r) :
    ∀ (s : ℕ) (l : List ℕ), l ∈ compLists r hr s ↔ (∀ x ∈ l, r ≤ x) ∧ l.sum = s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro l
    cases s with
    | zero =>
      unfold compLists
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hge, hsum⟩
        cases l with
        | nil => rfl
        | cons x xs =>
          have hx := hge x (by simp)
          simp only [List.sum_cons] at hsum
          omega
    | succ s =>
      unfold compLists
      simp only [Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨p, ⟨hpr, hps⟩, hl⟩
        rw [dif_pos ⟨hps, hpr⟩, Finset.mem_image] at hl
        rcases hl with ⟨t, ht, rfl⟩
        have htm := (ih (s + 1 - p) (by omega) t).mp ht
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hpr
          · exact htm.1 x hx
        · simp only [List.sum_cons, htm.2]; omega
      · rintro ⟨hge, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons p t =>
          have hpr : r ≤ p := hge p (by simp)
          simp only [List.sum_cons] at hsum
          have hps : p ≤ s + 1 := by omega
          refine ⟨p, ⟨hpr, hps⟩, ?_⟩
          rw [dif_pos ⟨hps, hpr⟩, Finset.mem_image]
          refine ⟨t, (ih (s + 1 - p) (by omega) t).mpr ⟨?_, by omega⟩, rfl⟩
          intro x hx; exact hge x (by simp [hx])

private def fGE (r : ℕ) (hr : 1 ≤ r) (s : ℕ) : ℕ := (compLists r hr s).card

private lemma fGE_zero {r : ℕ} (hr : 1 ≤ r) : fGE r hr 0 = 1 := by
  unfold fGE compLists; simp

private lemma fGE_succ {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    fGE r hr (s + 1) = ∑ p ∈ Finset.Icc r (s + 1), fGE r hr (s + 1 - p) := by
  unfold fGE
  conv_lhs => unfold compLists
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Icc] at hp
    rw [dif_pos ⟨hp.2, hp.1⟩, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
  · intro p1 hp1 p2 hp2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_coe, Finset.mem_Icc] at hp1 hp2
    dsimp only at hl1 hl2
    rw [dif_pos ⟨hp1.2, hp1.1⟩, Finset.mem_image] at hl1
    rw [dif_pos ⟨hp2.2, hp2.1⟩, Finset.mem_image] at hl2
    rcases hl1 with ⟨_, _, rfl⟩
    rcases hl2 with ⟨_, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

private lemma fGE_anti {r1 r2 : ℕ} (h1 : 1 ≤ r1) (h2 : 1 ≤ r2) (hle : r1 ≤ r2) (s : ℕ) :
    fGE r2 h2 s ≤ fGE r1 h1 s := by
  unfold fGE
  refine Finset.card_le_card fun l hl => ?_
  rw [mem_compLists] at hl ⊢
  exact ⟨fun x hx => le_trans hle (hl.1 x hx), hl.2⟩

private lemma fGE_rec_step {r : ℕ} (hr : 1 ≤ r) (s : ℕ) (hs1 : 1 ≤ s) (hsr : r ≤ s + 1) :
    fGE r hr (s + 1) = fGE r hr (s + 1 - r) + fGE r hr s := by
  rw [fGE_succ hr s]
  have hsplit : Finset.Icc r (s + 1) = insert r (Finset.Icc (r + 1) (s + 1)) := by
    ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  congr 1
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [fGE_succ hr s']
  refine Finset.sum_nbij (fun p => p - 1) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_Icc] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at hp1 hp2; omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hq
    exact ⟨q + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
  · intro p hp
    rw [Finset.mem_Icc] at hp
    rw [show s' + 1 + 1 - p = s' + 1 - (p - 1) by omega]

private lemma fGE2_rec (s : ℕ) :
    fGE 2 (by omega) (s + 2) = fGE 2 (by omega) s + fGE 2 (by omega) (s + 1) := by
  simpa using fGE_rec_step (r := 2) (by omega) (s + 1) (by omega) (by omega)

private lemma fGE3_rec (s : ℕ) :
    fGE 3 (by omega) (s + 3) = fGE 3 (by omega) s + fGE 3 (by omega) (s + 2) := by
  simpa using fGE_rec_step (r := 3) (by omega) (s + 2) (by omega) (by omega)

private lemma fGE3_le_pow (s : ℕ) : (fGE 3 (by omega) s : ℝ) ≤ (3 / 2 : ℝ) ^ s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases s with _ | _ | _ | s
    · simp [fGE_zero]
    · rw [fGE_succ]; norm_num
    · rw [fGE_succ]; norm_num
    · rw [fGE3_rec, Nat.cast_add]
      have h0 := ih s (by omega)
      have h2 := ih (s + 2) (by omega)
      have hpow : (3 / 2 : ℝ) ^ s + (3 / 2 : ℝ) ^ (s + 2) ≤ (3 / 2 : ℝ) ^ (s + 3) := by
        have hpos : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ s := by positivity
        have h1 : (3 / 2 : ℝ) ^ (s + 3) - ((3 / 2 : ℝ) ^ s + (3 / 2 : ℝ) ^ (s + 2)) =
            (1 / 8 : ℝ) * (3 / 2 : ℝ) ^ s := by ring
        linarith
      linarith

/-! ### Part 2: Exact Binet formula for `fGE 2` -/

private noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2
private noncomputable def coeffA : ℝ := 1 / (phi * Real.sqrt 5)
private noncomputable def coeffB : ℝ := phi / Real.sqrt 5

private lemma sqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma phi_gt_three_halves : (3 / 2 : ℝ) < phi := by
  unfold phi
  have h : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma phi_pos : (0 : ℝ) < phi := by linarith [phi_gt_three_halves]

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi; nlinarith [sqrt5_sq]

private lemma psi_sq : psi ^ 2 = psi + 1 := by
  unfold psi; nlinarith [sqrt5_sq]

private lemma phi_mul_psi : phi * psi = -1 := by
  unfold phi psi; nlinarith [sqrt5_sq]

private lemma abs_psi_lt_one : |psi| < 1 := by
  unfold psi
  have h1 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_lt]
  constructor <;> linarith

private lemma fGE2_closed (s : ℕ) :
    (fGE 2 (by omega) s : ℝ) = coeffA * phi ^ s + coeffB * psi ^ s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hs5 : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
    have hphi : phi ≠ 0 := ne_of_gt phi_pos
    rcases s with _ | _ | s
    · rw [fGE_zero]
      unfold coeffA coeffB
      simp only [pow_zero, mul_one, Nat.cast_one]
      field_simp
      unfold phi; nlinarith [sqrt5_sq]
    · rw [fGE_succ]
      have hemp : Finset.Icc 2 1 = ∅ := by ext p; simp
      rw [hemp, Finset.sum_empty, Nat.cast_zero]
      unfold coeffA coeffB
      simp only [zero_add, pow_one]
      field_simp
      linarith [phi_mul_psi]
    · rw [fGE2_rec, Nat.cast_add, ih s (by omega), ih (s + 1) (by omega)]
      have h1 : phi ^ (s + 2) = phi ^ s * phi ^ 2 := by ring
      have h2 : psi ^ (s + 2) = psi ^ s * psi ^ 2 := by ring
      rw [h1, h2, phi_sq, psi_sq]
      ring

/-! ### Part 3: Decomposing compositions by minimum part `m` and multiplicity `k` -/

private def conv (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => f s
  | k + 1, s => ∑ a ∈ Finset.range (s + 1), f a * conv f k (s - a)

private def splitLists (m : ℕ) (hm : 1 ≤ m) : ℕ → ℕ → Finset (List ℕ)
  | 0, s => compLists (m + 1) (by omega) s
  | k + 1, s =>
    (Finset.range (s + 1)).biUnion fun a =>
      if m ≤ s - a then
        (compLists (m + 1) (by omega) a ×ˢ splitLists m hm k (s - a - m)).image
          fun p => p.1 ++ (m :: p.2)
      else ∅

private lemma list_split_first_eq {m : ℕ} {l₁ l₂ l₁' l₂' : List ℕ}
    (h1 : ∀ x ∈ l₁, x ≠ m) (h1' : ∀ x ∈ l₁', x ≠ m)
    (heq : l₁ ++ m :: l₂ = l₁' ++ m :: l₂') : l₁ = l₁' ∧ l₂ = l₂' := by
  induction l₁ generalizing l₁' with
  | nil =>
    cases l₁' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons a t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd heq.1.symm (h1' a (by simp))
  | cons a t ih =>
    cases l₁' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd heq.1 (h1 a (by simp))
    | cons a' t' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hrec := ih (fun x hx => h1 x (by simp [hx])) (fun x hx => h1' x (by simp [hx])) htail
      exact ⟨congrArg (a :: ·) hrec.1, hrec.2⟩

private lemma list_exists_first_split {m : ℕ} {l : List ℕ} (hmem : m ∈ l) :
    ∃ l₁ l₂ : List ℕ, (∀ x ∈ l₁, x ≠ m) ∧ l = l₁ ++ m :: l₂ := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
    by_cases ham : a = m
    · subst ham
      exact ⟨[], t, by simp, rfl⟩
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | ht
      · exact absurd rfl ham
      · rcases ih ht with ⟨l₁, l₂, hl1, rfl⟩
        exact ⟨a :: l₁, l₂, fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ham
          · exact hl1 x hx, rfl⟩

private lemma mem_splitLists {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k s : ℕ) (l : List ℕ),
      l ∈ splitLists m hm k s ↔ (∀ x ∈ l, m ≤ x) ∧ l.count m = k ∧ l.sum = s := by
  intro k
  induction k with
  | zero =>
    intro s l
    unfold splitLists
    rw [mem_compLists]
    constructor
    · rintro ⟨hge, hsum⟩
      refine ⟨fun x hx => by have := hge x hx; omega, ?_, hsum⟩
      rw [List.count_eq_zero]
      intro hmem; have := hge m hmem; omega
    · rintro ⟨hge, hcnt, hsum⟩
      rw [List.count_eq_zero] at hcnt
      refine ⟨fun x hx => ?_, hsum⟩
      have h1 := hge x hx
      have h2 : x ≠ m := fun heq => hcnt (heq ▸ hx)
      omega
  | succ k ih =>
    intro s l
    unfold splitLists
    simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, hl⟩
      split_ifs at hl with hma
      · rcases Finset.mem_image.mp hl with ⟨⟨l₁, l₂⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨hl1, hl2⟩
        rw [mem_compLists] at hl1
        rw [ih] at hl2
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | rfl | h2
          · have := hl1.1 x h1; omega
          · exact le_rfl
          · exact hl2.1 x h2
        · rw [List.count_append, List.count_cons_self]
          have hc1 : l₁.count m = 0 := by
            rw [List.count_eq_zero]; intro hmem; have := hl1.1 m hmem; omega
          rw [hc1, zero_add, hl2.2.1]
        · simp only [List.sum_append, List.sum_cons, hl1.2, hl2.2.2]
          omega
      · exact absurd hl (Finset.notMem_empty _)
    · rintro ⟨hge, hcnt, hsum⟩
      have hmem : m ∈ l := List.count_pos_iff.mp (by omega)
      rcases list_exists_first_split hmem with ⟨l₁, l₂, hl1_ne, rfl⟩
      have hsum_eq : l₁.sum + (m + l₂.sum) = s := by
        simpa [List.sum_append, List.sum_cons] using hsum
      refine ⟨l₁.sum, by omega, ?_⟩
      rw [if_pos (by omega)]
      refine Finset.mem_image.mpr ⟨(l₁, l₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [mem_compLists]
        refine ⟨fun x hx => ?_, rfl⟩
        have h1 := hge x (by simp [hx])
        have h2 := hl1_ne x hx
        omega
      · rw [ih]
        dsimp only
        refine ⟨fun x hx => hge x (by simp [hx]), ?_, by omega⟩
        rw [List.count_append, List.count_cons_self] at hcnt
        have hc1 : l₁.count m = 0 := List.count_eq_zero.mpr (fun hm' => hl1_ne m hm' rfl)
        omega

private lemma card_splitLists {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k s : ℕ),
      (splitLists m hm k s).card =
        if k * m ≤ s then conv (fGE (m + 1) (by omega)) k (s - k * m) else 0 := by
  intro k
  induction k with
  | zero =>
    intro s
    simp [splitLists, conv, fGE]
  | succ k ih =>
    intro s
    unfold splitLists
    rw [Finset.card_biUnion]
    · have heach : ∀ a ∈ Finset.range (s + 1),
          (if m ≤ s - a then
              (compLists (m + 1) (by omega) a ×ˢ splitLists m hm k (s - a - m)).image
                fun p => p.1 ++ (m :: p.2)
            else ∅).card =
          if a + (k + 1) * m ≤ s then
            fGE (m + 1) (by omega) a * conv (fGE (m + 1) (by omega)) k (s - (k + 1) * m - a)
          else 0 := by
        intro a ha
        rw [Finset.mem_range] at ha
        split_ifs with h1 h2 h2
        · rw [Finset.card_image_of_injOn]
          · rw [Finset.card_product, ih]
            have hm_mul : (k + 1) * m = k * m + m := by ring
            have hkm : k * m ≤ s - a - m := by omega
            rw [if_pos hkm, show s - a - m - k * m = s - (k + 1) * m - a by omega]
            rfl
          · intro p1 hp1 p2 hp2 heq
            simp only [Finset.mem_coe, Finset.mem_product] at hp1 hp2
            have hne1 : ∀ x ∈ p1.1, x ≠ m := by
              intro x hx; have := ((mem_compLists _ _ _).mp hp1.1).1 x hx; omega
            have hne2 : ∀ x ∈ p2.1, x ≠ m := by
              intro x hx; have := ((mem_compLists _ _ _).mp hp2.1).1 x hx; omega
            have hs := list_split_first_eq hne1 hne2 heq
            exact Prod.ext hs.1 hs.2
        · rw [Finset.card_image_of_injOn]
          · rw [Finset.card_product, ih, if_neg (by
              have : (k + 1) * m = k * m + m := by ring
              omega), mul_zero]
          · intro p1 hp1 p2 hp2 heq
            simp only [Finset.mem_coe, Finset.mem_product] at hp1 hp2
            have hne1 : ∀ x ∈ p1.1, x ≠ m := by
              intro x hx; have := ((mem_compLists _ _ _).mp hp1.1).1 x hx; omega
            have hne2 : ∀ x ∈ p2.1, x ≠ m := by
              intro x hx; have := ((mem_compLists _ _ _).mp hp2.1).1 x hx; omega
            have hs := list_split_first_eq hne1 hne2 heq
            exact Prod.ext hs.1 hs.2
        · exfalso
          have : (k + 1) * m = k * m + m := by ring
          omega
        · simp
      rw [Finset.sum_congr rfl heach]
      by_cases hkm : (k + 1) * m ≤ s
      · rw [if_pos hkm, conv]
        symm
        refine (Finset.sum_congr rfl fun a ha => ?_).trans
          (Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_)
        · rw [Finset.mem_range] at ha
          rw [if_pos (by omega)]
        · rw [Finset.mem_range] at ha
          rw [if_neg (by omega)]
      · rw [if_neg hkm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg (by omega)]
    · intro a1 ha1 a2 ha2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      dsimp only at hl1 hl2
      split_ifs at hl1 with h1
      · split_ifs at hl2 with h2
        · rcases Finset.mem_image.mp hl1 with ⟨p1, hp1, rfl⟩
          rcases Finset.mem_image.mp hl2 with ⟨p2, hp2, heq⟩
          rcases Finset.mem_product.mp hp1 with ⟨hp1_1, _⟩
          rcases Finset.mem_product.mp hp2 with ⟨hp2_1, _⟩
          rw [mem_compLists] at hp1_1 hp2_1
          have hne1 : ∀ x ∈ p1.1, x ≠ m := fun x hx => by have := hp1_1.1 x hx; omega
          have hne2 : ∀ x ∈ p2.1, x ≠ m := fun x hx => by have := hp2_1.1 x hx; omega
          have hsp := list_split_first_eq hne1 hne2 heq.symm
          exact hne (by rw [← hp1_1.2, hsp.1, hp2_1.2])
        · exact absurd hl2 (Finset.notMem_empty _)
      · exact absurd hl1 (Finset.notMem_empty _)

private lemma count_eq_sum_splitLists (n k : ℕ) (hk : 0 < k) :
    count n k =
      ∑ m ∈ Finset.Icc 1 n,
        if k * m ≤ n then conv (fGE (m + 1) (by omega)) k (n - k * m) else 0 := by
  have hcard :
      count n k =
        ((Finset.Icc 1 n).biUnion fun m =>
          if hm : 1 ≤ m then splitLists m hm k n else ∅).card := by
    unfold count
    refine Finset.card_bij (fun c _ => c.blocks) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨m, hm_in, hm_min, hm_cnt⟩
      have hm1 : 1 ≤ m := c.blocks_pos hm_in
      have hmn : m ≤ n := by
        have hle : m ≤ c.blocks.sum := List.le_sum_of_mem hm_in
        rw [c.blocks_sum] at hle
        exact hle
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmn⟩, ?_⟩
      rw [dif_pos hm1, mem_splitLists]
      exact ⟨hm_min, hm_cnt, c.blocks_sum⟩
    · intro c1 _ c2 _ heq
      exact Composition.ext heq
    · intro l hl
      rcases Finset.mem_biUnion.mp hl with ⟨m, hm_Icc, hl_in⟩
      rw [Finset.mem_Icc] at hm_Icc
      rw [dif_pos hm_Icc.1, mem_splitLists] at hl_in
      rcases hl_in with ⟨hge, hcnt, hsum⟩
      let c : Composition n :=
        { blocks := l
          blocks_pos := fun {x} hx => by have := hge x hx; omega
          blocks_sum := hsum }
      refine ⟨c, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hm_in : m ∈ l := List.count_pos_iff.mp (by omega)
      exact ⟨m, hm_in, hge, hcnt⟩
  rw [hcard, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [dif_pos hm.1, card_splitLists]
  · intro m1 hm1 m2 hm2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2
    dsimp only at hl1 hl2
    rw [dif_pos hm1.1, mem_splitLists] at hl1
    rw [dif_pos hm2.1, mem_splitLists] at hl2
    have h1 : m1 ∈ l := List.count_pos_iff.mp (by omega)
    have h2 : m2 ∈ l := List.count_pos_iff.mp (by omega)
    have hle1 : m1 ≤ m2 := hl1.1 m2 h2
    have hle2 : m2 ≤ m1 := hl2.1 m1 h1
    omega

/-! ### Part 4: Convolution asymptotics for `m = 1` and exponential tail bound for `m ≥ 2` -/

private noncomputable def convR (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => f s
  | k + 1, s => ∑ a ∈ Finset.range (s + 1), f a * convR f k (s - a)

private lemma conv_cast (f : ℕ → ℕ) (k s : ℕ) :
    (conv f k s : ℝ) = convR (fun x => (f x : ℝ)) k s := by
  induction k generalizing s with
  | zero => simp [conv, convR]
  | succ k ih =>
    simp only [conv, convR, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun a _ => by rw [ih]

private lemma sum_range_add_choose (k s : ℕ) :
    ∑ a ∈ Finset.range (s + 1), (s - a + k).choose k = (s + k + 1).choose (k + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih, add_comm]
    have h1 : s + 1 + k + 1 = (s + k + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ (s + k + 1) k]
    have h2 : s + 1 + k = s + k + 1 := by omega
    rw [h2]

private lemma pow_sub_div {x : ℝ} (hx : x ≠ 0) {m n : ℕ} (h : n ≤ m) :
    x ^ (m - n) = x ^ m / x ^ n := by
  rw [eq_div_iff (pow_ne_zero n hx), ← pow_add, Nat.sub_add_cancel h]

private lemma choose_le_pow (k s : ℕ) : ((s + k).choose k : ℝ) ≤ ((s + 1 : ℝ)) ^ k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have h1 : ((s + (k + 1)).choose (k + 1) : ℝ) =
        ∑ a ∈ Finset.range (s + 1), ((s - a + k).choose k : ℝ) := by
      have := sum_range_add_choose k s
      rw [show s + k + 1 = s + (k + 1) by omega] at this
      rw [← this, Nat.cast_sum]
    rw [h1]
    have hle : ∑ a ∈ Finset.range (s + 1), ((s - a + k).choose k : ℝ) ≤
        ∑ _a ∈ Finset.range (s + 1), ((s + 1 : ℝ)) ^ k := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mem_range] at ha
      calc ((s - a + k).choose k : ℝ) ≤ (((s - a : ℕ) : ℝ) + 1) ^ k := ih (s - a)
        _ ≤ ((s + 1 : ℝ)) ^ k := by
          gcongr
          exact_mod_cast Nat.sub_le s a
    calc ∑ a ∈ Finset.range (s + 1), ((s - a + k).choose k : ℝ)
        ≤ ∑ _a ∈ Finset.range (s + 1), ((s + 1 : ℝ)) ^ k := hle
      _ = ((s + 1 : ℝ)) ^ (k + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          pow_succ']

private lemma conv_fGE3_bound (k s : ℕ) :
    (conv (fGE 3 (by omega)) k s : ℝ) ≤ ((s + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ s := by
  induction k generalizing s with
  | zero =>
    simp only [conv, pow_zero, one_mul]
    exact fGE3_le_pow s
  | succ k ih =>
    simp only [conv, Nat.cast_sum, Nat.cast_mul]
    calc ∑ a ∈ Finset.range (s + 1),
            (fGE 3 (by omega) a : ℝ) * (conv (fGE 3 (by omega)) k (s - a) : ℝ)
        ≤ ∑ a ∈ Finset.range (s + 1),
            ((3 / 2 : ℝ) ^ a) * ((((s - a : ℕ) : ℝ) + 1) ^ k * (3 / 2 : ℝ) ^ (s - a)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact mul_le_mul (fGE3_le_pow a) (ih (s - a)) (by positivity) (by positivity)
      _ ≤ ∑ _a ∈ Finset.range (s + 1), ((s + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ s := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [Finset.mem_range] at ha
          have hpow : (3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (s - a) = (3 / 2 : ℝ) ^ s := by
            rw [← pow_add, show a + (s - a) = s by omega]
          have hbase : (((s - a : ℕ) : ℝ) + 1) ^ k ≤ ((s + 1 : ℝ)) ^ k := by
            gcongr
            exact_mod_cast Nat.sub_le s a
          have : (3 / 2 : ℝ) ^ a * ((((s - a : ℕ) : ℝ) + 1) ^ k * (3 / 2 : ℝ) ^ (s - a)) =
              (((s - a : ℕ) : ℝ) + 1) ^ k * (3 / 2 : ℝ) ^ s := by
            rw [← hpow]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = ((s + 1 : ℝ)) ^ (k + 1) * (3 / 2 : ℝ) ^ s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring

private lemma conv_mono {f g : ℕ → ℕ} (hfg : ∀ x, f x ≤ g x) (k s : ℕ) :
    conv f k s ≤ conv g k s := by
  induction k generalizing s with
  | zero => exact hfg s
  | succ k ih =>
    unfold conv
    exact Finset.sum_le_sum fun a _ => Nat.mul_le_mul (hfg a) (ih (s - a))

private lemma geom_sum_ratio_le (s : ℕ) :
    ∑ a ∈ Finset.range (s + 1), (|psi| / phi) ^ a ≤ 4 := by
  have hr_nn : 0 ≤ |psi| / phi := div_nonneg (abs_nonneg _) (le_of_lt phi_pos)
  have hr_lt : |psi| / phi < 3 / 4 := by
    rw [div_lt_iff₀ phi_pos]
    have h1 := abs_psi_lt_one
    have h2 := phi_gt_three_halves
    linarith
  calc ∑ a ∈ Finset.range (s + 1), (|psi| / phi) ^ a
      ≤ ∑ a ∈ Finset.range (s + 1), (3 / 4 : ℝ) ^ a := by
        refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ hr_nn (le_of_lt hr_lt) a
    _ = (1 - (3 / 4 : ℝ) ^ (s + 1)) / (1 - 3 / 4) := by
        rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
        have h1 : (3 / 4 : ℝ) ^ (s + 1) - 1 = -(1 - (3 / 4 : ℝ) ^ (s + 1)) := by ring
        have h2 : (3 / 4 : ℝ) - 1 = -(1 - 3 / 4) := by ring
        rw [h1, h2, neg_div_neg_eq]
    _ ≤ 1 / (1 - 3 / 4) := by
        gcongr
        have : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (s + 1) := by positivity
        linarith
    _ = 4 := by norm_num

private lemma convR_fGE2_err :
    ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ,
        |convR (fun x => (fGE 2 (by omega) x : ℝ)) k s -
          coeffA ^ (k + 1) * ((s + k).choose k : ℝ) * phi ^ s| ≤
        C * ((s + 1 : ℝ)) ^ (k - 1) * phi ^ s := by
  set f : ℕ → ℝ := fun x => (fGE 2 (by omega) x : ℝ)
  have hf_eq : ∀ x, f x = coeffA * phi ^ x + coeffB * psi ^ x := fGE2_closed
  have hA_nn : 0 ≤ coeffA := by
    unfold coeffA
    have := phi_pos
    have := sqrt5_pos
    positivity
  have hphi_pos : 0 < phi := phi_pos
  have hphi_nn : 0 ≤ phi := le_of_lt phi_pos
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨8 * coeffA * |coeffB| + |coeffB| ^ 2, by positivity, fun s => ?_⟩
      simp only [zero_add, Nat.sub_self, pow_zero, mul_one, convR, Nat.choose_one_right]
      have hexp :
          ∑ a ∈ Finset.range (s + 1), f a * f (s - a) -
            coeffA ^ 2 * ((s + 1 : ℕ) : ℝ) * phi ^ s =
          ∑ a ∈ Finset.range (s + 1),
            (coeffA * coeffB * phi ^ a * psi ^ (s - a) +
             coeffB * coeffA * psi ^ a * phi ^ (s - a) +
             coeffB ^ 2 * psi ^ s) := by
        have hmain : coeffA ^ 2 * ((s + 1 : ℕ) : ℝ) * phi ^ s =
            ∑ a ∈ Finset.range (s + 1), coeffA ^ 2 * phi ^ a * phi ^ (s - a) := by
          have hterm : ∀ a ∈ Finset.range (s + 1),
              coeffA ^ 2 * phi ^ a * phi ^ (s - a) = coeffA ^ 2 * phi ^ s := by
            intro a ha
            rw [Finset.mem_range] at ha
            rw [mul_assoc, ← pow_add, show a + (s - a) = s by omega]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        rw [hmain, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_range] at ha
        rw [hf_eq a, hf_eq (s - a)]
        have hpsi : psi ^ a * psi ^ (s - a) = psi ^ s := by
          rw [← pow_add, show a + (s - a) = s by omega]
        calc (coeffA * phi ^ a + coeffB * psi ^ a) *
              (coeffA * phi ^ (s - a) + coeffB * psi ^ (s - a)) -
              coeffA ^ 2 * phi ^ a * phi ^ (s - a)
            = coeffA * coeffB * phi ^ a * psi ^ (s - a) +
              coeffB * coeffA * psi ^ a * phi ^ (s - a) +
              coeffB ^ 2 * (psi ^ a * psi ^ (s - a)) := by ring
          _ = _ := by rw [hpsi]
      rw [hexp]
      calc |∑ a ∈ Finset.range (s + 1),
              (coeffA * coeffB * phi ^ a * psi ^ (s - a) +
               coeffB * coeffA * psi ^ a * phi ^ (s - a) +
               coeffB ^ 2 * psi ^ s)|
          ≤ ∑ a ∈ Finset.range (s + 1),
              (|coeffA * coeffB * phi ^ a * psi ^ (s - a)| +
               |coeffB * coeffA * psi ^ a * phi ^ (s - a)| +
               |coeffB ^ 2 * psi ^ s|) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = (∑ a ∈ Finset.range (s + 1), coeffA * |coeffB| * phi ^ s * (|psi| / phi) ^ (s - a)) +
            (∑ a ∈ Finset.range (s + 1), coeffA * |coeffB| * phi ^ s * (|psi| / phi) ^ a) +
            (∑ _a ∈ Finset.range (s + 1), |coeffB| ^ 2 * |psi| ^ s) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            congr 1
            · congr 1
              · refine Finset.sum_congr rfl fun a ha => ?_
                rw [Finset.mem_range] at ha
                simp only [abs_mul, abs_pow, abs_of_nonneg hA_nn, abs_of_pos hphi_pos]
                rw [div_pow, show coeffA * |coeffB| * phi ^ s * (|psi| ^ (s - a) / phi ^ (s - a)) =
                    coeffA * |coeffB| * (phi ^ s / phi ^ (s - a)) * |psi| ^ (s - a) by ring,
                  ← pow_sub_div (ne_of_gt hphi_pos) (Nat.sub_le s a),
                  show s - (s - a) = a by omega]
              · refine Finset.sum_congr rfl fun a ha => ?_
                rw [Finset.mem_range] at ha
                simp only [abs_mul, abs_pow, abs_of_nonneg hA_nn, abs_of_pos hphi_pos]
                rw [div_pow, show coeffA * |coeffB| * phi ^ s * (|psi| ^ a / phi ^ a) =
                    coeffA * |coeffB| * (phi ^ s / phi ^ a) * |psi| ^ a by ring,
                  ← pow_sub_div (ne_of_gt hphi_pos) (by omega)]
                ring
            · refine Finset.sum_congr rfl fun a _ => ?_
              simp only [abs_mul, abs_pow]
        _ ≤ 4 * (coeffA * |coeffB| * phi ^ s) + 4 * (coeffA * |coeffB| * phi ^ s) +
            |coeffB| ^ 2 * phi ^ s := by
            have hsum1 : ∑ a ∈ Finset.range (s + 1),
                coeffA * |coeffB| * phi ^ s * (|psi| / phi) ^ (s - a) ≤
                4 * (coeffA * |coeffB| * phi ^ s) := by
              rw [← Finset.mul_sum]
              have hrev : ∑ a ∈ Finset.range (s + 1), (|psi| / phi) ^ (s - a) =
                  ∑ b ∈ Finset.range (s + 1), (|psi| / phi) ^ b := by
                refine Finset.sum_nbij (fun a => s - a) ?_ ?_ ?_ ?_
                · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
                · intro a1 ha1 a2 ha2 h
                  dsimp only at h; simp only [Finset.mem_coe, Finset.mem_range] at ha1 ha2; omega
                · intro b hb
                  simp only [Finset.mem_coe, Finset.mem_range] at hb
                  exact ⟨s - b, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
                · intro _ _; rfl
              rw [hrev]
              have := geom_sum_ratio_le s
              nlinarith [mul_nonneg (mul_nonneg hA_nn (abs_nonneg coeffB)) (pow_nonneg hphi_nn s)]
            have hsum2 : ∑ a ∈ Finset.range (s + 1),
                coeffA * |coeffB| * phi ^ s * (|psi| / phi) ^ a ≤
                4 * (coeffA * |coeffB| * phi ^ s) := by
              rw [← Finset.mul_sum]
              have := geom_sum_ratio_le s
              nlinarith [mul_nonneg (mul_nonneg hA_nn (abs_nonneg coeffB)) (pow_nonneg hphi_nn s)]
            have hsum3 : ∑ _a ∈ Finset.range (s + 1), |coeffB| ^ 2 * |psi| ^ s ≤
                |coeffB| ^ 2 * phi ^ s := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              -- Need (s + 1) * |psi|^s ≤ phi^s, i.e., (s + 1) * (|psi|/phi)^s ≤ 1!
              have hkey : ((s + 1 : ℕ) : ℝ) * |psi| ^ s ≤ phi ^ s := by
                have hrat : |psi| / phi ≤ 1 / 2 := by
                  rw [div_le_iff₀ phi_pos]
                  have h1 : Real.sqrt 5 - 1 < 1.5 := by
                    have : Real.sqrt 5 < 5 / 2 := by
                      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
                      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
                    linarith
                  have h2 : |psi| = (Real.sqrt 5 - 1) / 2 := by
                    unfold psi
                    have : (2 : ℝ) < Real.sqrt 5 := by
                      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
                    rw [abs_of_neg (by linarith)]; ring
                  rw [h2]; linarith [phi_gt_three_halves]
                have h2s : ((s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
                  clear hrat hsum1 hsum2 hexp
                  induction s with
                  | zero => norm_num
                  | succ s ihs =>
                    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
                    push_cast at ihs ⊢
                    rw [pow_succ']
                    linarith
                have hmul : ((s + 1 : ℕ) : ℝ) * (|psi| / phi) ^ s ≤ 1 := by
                  calc ((s + 1 : ℕ) : ℝ) * (|psi| / phi) ^ s
                      ≤ (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s :=
                        mul_le_mul h2s (pow_le_pow_left₀ (by positivity) hrat s)
                          (by positivity) (by positivity)
                    _ = 1 := by rw [← mul_pow]; norm_num
                have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hphi_nn s)
                rw [one_mul, mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero s (ne_of_gt hphi_pos))] at hmul2
                exact hmul2
              nlinarith [sq_nonneg |coeffB|]
            linarith
        _ = (8 * coeffA * |coeffB| + |coeffB| ^ 2) * phi ^ s := by ring
    | succ k' =>
      set m := k' + 1
      obtain ⟨C, hC_nn, hC⟩ := ih (by omega)
      refine ⟨4 * |coeffB| * coeffA ^ (m + 1) + coeffA * C + 4 * |coeffB| * C, by positivity,
        fun s => ?_⟩
      simp only [convR, Nat.add_sub_cancel]
      set E : ℕ → ℝ := fun t =>
        convR f m t - coeffA ^ (m + 1) * ((t + m).choose m : ℝ) * phi ^ t
      have hconv_split :
          convR f (m + 1) s -
            coeffA ^ (m + 2) * ((s + (m + 1)).choose (m + 1) : ℝ) * phi ^ s =
          ∑ a ∈ Finset.range (s + 1),
            (coeffB * psi ^ a * (coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a)) +
             coeffA * phi ^ a * E (s - a) +
             coeffB * psi ^ a * E (s - a)) := by
        have hmain : coeffA ^ (m + 2) * ((s + (m + 1)).choose (m + 1) : ℝ) * phi ^ s =
            ∑ a ∈ Finset.range (s + 1),
              coeffA * phi ^ a * (coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a)) := by
          have hch := sum_range_add_choose m s
          rw [show s + m + 1 = s + (m + 1) by omega] at hch
          rw [← hch, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_range] at ha
          have hpow : phi ^ a * phi ^ (s - a) = phi ^ s := by
            rw [← pow_add, show a + (s - a) = s by omega]
          calc coeffA ^ (m + 2) * ((s - a + m).choose m : ℝ) * phi ^ s
              = coeffA ^ (m + 2) * ((s - a + m).choose m : ℝ) * (phi ^ a * phi ^ (s - a)) := by
                rw [hpow]
            _ = coeffA * phi ^ a *
                  (coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a)) := by ring
        unfold convR
        rw [hmain, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hfb : convR f m (s - a) =
            coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a) + E (s - a) := by
          dsimp only [E]; ring
        rw [hf_eq a, hfb]
        ring
      change |convR f (m + 1) s -
          coeffA ^ (m + 2) * ((s + (m + 1)).choose (m + 1) : ℝ) * phi ^ s| ≤ _
      rw [hconv_split]
      calc |∑ a ∈ Finset.range (s + 1),
              (coeffB * psi ^ a * (coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a)) +
               coeffA * phi ^ a * E (s - a) +
               coeffB * psi ^ a * E (s - a))|
          ≤ (∑ a ∈ Finset.range (s + 1),
              |coeffB * psi ^ a * (coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a))|) +
            (∑ a ∈ Finset.range (s + 1), |coeffA * phi ^ a * E (s - a)|) +
            (∑ a ∈ Finset.range (s + 1), |coeffB * psi ^ a * E (s - a)|) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 4 * |coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ s +
            coeffA * C * ((s + 1 : ℝ)) ^ m * phi ^ s +
            4 * |coeffB| * C * ((s + 1 : ℝ)) ^ m * phi ^ s := by
            have hT1 : ∑ a ∈ Finset.range (s + 1),
                |coeffB * psi ^ a * (coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a))| ≤
                4 * |coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ s := by
              have hstep : ∀ a ∈ Finset.range (s + 1),
                  |coeffB * psi ^ a * (coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a))| ≤
                  (|coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ s) * (|psi| / phi) ^ a := by
                intro a ha
                rw [Finset.mem_range] at ha
                simp only [abs_mul, abs_pow, abs_of_nonneg hA_nn, abs_of_pos hphi_pos,
                  Nat.abs_cast]
                have hch_le : ((s - a + m).choose m : ℝ) ≤ ((s + 1 : ℝ)) ^ m :=
                  (choose_le_pow m (s - a)).trans (by
                    gcongr
                    exact_mod_cast Nat.sub_le s a)
                have hpow : phi ^ s * (|psi| / phi) ^ a = |psi| ^ a * phi ^ (s - a) := by
                  rw [div_pow, show phi ^ s * (|psi| ^ a / phi ^ a) =
                    (phi ^ s / phi ^ a) * |psi| ^ a by ring,
                    ← pow_sub_div (ne_of_gt hphi_pos) (by omega)]
                  ring
                have hR : |coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ s *
                    (|psi| / phi) ^ a =
                    |coeffB| * |psi| ^ a * (coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ (s - a)) := by
                  rw [mul_assoc (|coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m), hpow]; ring
                rw [hR]
                gcongr
              calc ∑ a ∈ Finset.range (s + 1),
                    |coeffB * psi ^ a * (coeffA ^ (m + 1) * ((s - a + m).choose m : ℝ) * phi ^ (s - a))|
                  ≤ ∑ a ∈ Finset.range (s + 1),
                    (|coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ s) * (|psi| / phi) ^ a :=
                    Finset.sum_le_sum hstep
                _ = (|coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ s) *
                    ∑ a ∈ Finset.range (s + 1), (|psi| / phi) ^ a := (Finset.mul_sum _ _ _).symm
                _ ≤ (|coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ s) * 4 := by
                    gcongr; exact geom_sum_ratio_le s
                _ = 4 * |coeffB| * coeffA ^ (m + 1) * ((s + 1 : ℝ)) ^ m * phi ^ s := by ring
            have hT2 : ∑ a ∈ Finset.range (s + 1), |coeffA * phi ^ a * E (s - a)| ≤
                coeffA * C * ((s + 1 : ℝ)) ^ m * phi ^ s := by
              have hstep : ∀ a ∈ Finset.range (s + 1),
                  |coeffA * phi ^ a * E (s - a)| ≤
                  coeffA * C * ((s + 1 : ℝ)) ^ (m - 1) * phi ^ s := by
                intro a ha
                rw [Finset.mem_range] at ha
                simp only [abs_mul, abs_pow, abs_of_nonneg hA_nn, abs_of_pos hphi_pos]
                have hE := hC (s - a)
                have hpow : phi ^ a * phi ^ (s - a) = phi ^ s := by
                  rw [← pow_add, show a + (s - a) = s by omega]
                have hbase : (((s - a : ℕ) : ℝ) + 1) ^ (m - 1) ≤ ((s + 1 : ℝ)) ^ (m - 1) := by
                  gcongr
                  exact_mod_cast Nat.sub_le s a
                calc coeffA * phi ^ a * |E (s - a)|
                    ≤ coeffA * phi ^ a * (C * (((s - a : ℕ) : ℝ) + 1) ^ (m - 1) * phi ^ (s - a)) :=
                      mul_le_mul_of_nonneg_left hE (by positivity)
                  _ = coeffA * C * (((s - a : ℕ) : ℝ) + 1) ^ (m - 1) * (phi ^ a * phi ^ (s - a)) := by
                      ring
                  _ = coeffA * C * (((s - a : ℕ) : ℝ) + 1) ^ (m - 1) * phi ^ s := by rw [hpow]
                  _ ≤ coeffA * C * ((s + 1 : ℝ)) ^ (m - 1) * phi ^ s := by gcongr
              calc ∑ a ∈ Finset.range (s + 1), |coeffA * phi ^ a * E (s - a)|
                  ≤ ∑ _a ∈ Finset.range (s + 1),
                      coeffA * C * ((s + 1 : ℝ)) ^ (m - 1) * phi ^ s := Finset.sum_le_sum hstep
                _ = ((s + 1 : ℝ)) * (coeffA * C * ((s + 1 : ℝ)) ^ (m - 1) * phi ^ s) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
                _ = coeffA * C * ((s + 1 : ℝ)) ^ m * phi ^ s := by
                    have hm1 : m = (m - 1) + 1 := by omega
                    conv_rhs => rw [hm1, pow_succ']
                    ring
            have hT3 : ∑ a ∈ Finset.range (s + 1), |coeffB * psi ^ a * E (s - a)| ≤
                4 * |coeffB| * C * ((s + 1 : ℝ)) ^ m * phi ^ s := by
              have hstep : ∀ a ∈ Finset.range (s + 1),
                  |coeffB * psi ^ a * E (s - a)| ≤
                  (|coeffB| * C * ((s + 1 : ℝ)) ^ m * phi ^ s) * (|psi| / phi) ^ a := by
                intro a ha
                rw [Finset.mem_range] at ha
                simp only [abs_mul, abs_pow]
                have hE := hC (s - a)
                have hpow : phi ^ s * (|psi| / phi) ^ a = |psi| ^ a * phi ^ (s - a) := by
                  rw [div_pow, show phi ^ s * (|psi| ^ a / phi ^ a) =
                    (phi ^ s / phi ^ a) * |psi| ^ a by ring,
                    ← pow_sub_div (ne_of_gt hphi_pos) (by omega)]
                  ring
                have hbase : (((s - a : ℕ) : ℝ) + 1) ^ (m - 1) ≤ ((s + 1 : ℝ)) ^ m := by
                  calc (((s - a : ℕ) : ℝ) + 1) ^ (m - 1)
                      ≤ ((s + 1 : ℝ)) ^ (m - 1) := by
                        gcongr
                        exact_mod_cast Nat.sub_le s a
                    _ ≤ ((s + 1 : ℝ)) ^ m :=
                        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (s : ℝ) + 1) (by omega)
                calc |coeffB| * |psi| ^ a * |E (s - a)|
                    ≤ |coeffB| * |psi| ^ a * (C * (((s - a : ℕ) : ℝ) + 1) ^ (m - 1) * phi ^ (s - a)) :=
                      mul_le_mul_of_nonneg_left hE (by positivity)
                  _ ≤ |coeffB| * |psi| ^ a * (C * ((s + 1 : ℝ)) ^ m * phi ^ (s - a)) := by
                      gcongr
                  _ = (|coeffB| * C * ((s + 1 : ℝ)) ^ m * phi ^ s) * (|psi| / phi) ^ a := by
                      rw [mul_assoc (|coeffB| * C * ((s + 1 : ℝ)) ^ m), hpow]; ring
              calc ∑ a ∈ Finset.range (s + 1), |coeffB * psi ^ a * E (s - a)|
                  ≤ ∑ a ∈ Finset.range (s + 1),
                      (|coeffB| * C * ((s + 1 : ℝ)) ^ m * phi ^ s) * (|psi| / phi) ^ a :=
                    Finset.sum_le_sum hstep
                _ = (|coeffB| * C * ((s + 1 : ℝ)) ^ m * phi ^ s) *
                    ∑ a ∈ Finset.range (s + 1), (|psi| / phi) ^ a := (Finset.mul_sum _ _ _).symm
                _ ≤ (|coeffB| * C * ((s + 1 : ℝ)) ^ m * phi ^ s) * 4 := by
                    gcongr; exact geom_sum_ratio_le s
                _ = 4 * |coeffB| * C * ((s + 1 : ℝ)) ^ m * phi ^ s := by ring
            linarith
        _ = (4 * |coeffB| * coeffA ^ (m + 1) + coeffA * C + 4 * |coeffB| * C) *
              ((s + 1 : ℝ)) ^ m * phi ^ s := by ring

/-! ### Part 5: Final asymptotic equivalence -/

private lemma choose_tendsto_one (k : ℕ) :
    Tendsto (fun n : ℕ => ((n.choose k : ℝ) * (k.factorial : ℝ)) / (n : ℝ) ^ k) atTop (𝓝 1) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      ((n.choose k : ℝ) * (k.factorial : ℝ)) / (n : ℝ) ^ k =
      ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
      exact_mod_cast (by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose])
    rw [hdesc]
    have hprod : (n.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) := by
      clear hdesc
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), Finset.prod_range_succ, mul_comm]
        congr 1
        rw [Nat.cast_sub (by omega)]
    rw [hprod]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpow : (n : ℝ) ^ k = ∏ _j ∈ Finset.range k, (n : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [sub_div, div_self hn0]
  rw [Filter.tendsto_congr' heq]
  have h1 : (1 : ℝ) = ∏ _j ∈ Finset.range k, (1 : ℝ) := by simp
  rw [h1]
  refine tendsto_finsetProd _ fun j _ => ?_
  have h0 : Tendsto (fun n : ℕ => (j : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub h0

private lemma poly_mul_ratio_pow_tendsto_zero (k : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) * ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n) /
      ((n : ℝ) ^ k * phi ^ n)) atTop (𝓝 0) := by
  have hr_pos : 0 < (3 / 2 : ℝ) / phi := div_pos (by norm_num) phi_pos
  have hr_lt : (3 / 2 : ℝ) / phi < 1 := (div_lt_one phi_pos).mpr phi_gt_three_halves
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ((3 / 2 : ℝ) / phi) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (by rw [abs_of_pos hr_pos]; exact hr_lt)
    simpa [pow_one] using h
  have h2 : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) ^ k) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        rw [add_div, div_self hn0]
      rw [Filter.tendsto_congr' hev]
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add h0
    simpa [one_pow] using hdiv.pow k
  have hmul : Tendsto (fun n : ℕ =>
      (((n : ℝ) + 1) / (n : ℝ)) ^ k * ((n : ℝ) * ((3 / 2 : ℝ) / phi) ^ n)) atTop (𝓝 0) := by
    simpa using h2.mul h1
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hphi0 : phi ≠ 0 := ne_of_gt phi_pos
  rw [div_pow, div_pow]
  field_simp

end OMA.S_oeis_a238342

theorem OMA.solution : type_of% @OMA.S_oeis_a238342.main := by
  intro k hk
  open OMA.S_oeis_a238342 Filter Topology in
  set denomC : ℝ := phi ^ (2 * k + 1) * (Real.sqrt 5) ^ (k + 1) * (k.factorial : ℝ)
  have hdenomC_pos : 0 < denomC := by
    dsimp only [denomC]
    have h1 := phi_pos
    have h2 := sqrt5_pos
    have h3 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    positivity
  have hA_pow : coeffA ^ (k + 1) / phi ^ k = 1 / (phi ^ (2 * k + 1) * (Real.sqrt 5) ^ (k + 1)) := by
    unfold coeffA
    rw [div_pow, one_pow, mul_pow]
    have h1 : phi ≠ 0 := ne_of_gt phi_pos
    have h2 : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
    rw [show 2 * k + 1 = (k + 1) + k by omega, pow_add]
    field_simp; ring
  obtain ⟨C, hC_nn, hC⟩ := convR_fGE2_err k hk
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · -- Show (count n k : ℝ) / (n^k * phi^n / denomC) → 1!
    have htarget : ∀ᶠ n : ℕ in atTop,
        |(count n k : ℝ) / ((n : ℝ) ^ k * phi ^ n / denomC) -
          ((n.choose k : ℝ) * (k.factorial : ℝ)) / (n : ℝ) ^ k| ≤
        (denomC * C / phi ^ k) * (((n : ℝ) + 1) ^ (k - 1) / (n : ℝ) ^ k) +
          denomC * (((n : ℝ) * ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n) / ((n : ℝ) ^ k * phi ^ n)) := by
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hphi_pos : 0 < phi := phi_pos
      have hmain_pos : 0 < (n : ℝ) ^ k * phi ^ n / denomC := by positivity
      -- Split count n k into m = 1 and m ≥ 2!
      have hsplit : count n k =
          conv (fGE 2 (by omega)) k (n - k) +
          ∑ m ∈ Finset.Icc 2 n,
            if k * m ≤ n then conv (fGE (m + 1) (by omega)) k (n - k * m) else 0 := by
        rw [count_eq_sum_splitLists n k hk]
        have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [mul_one, show k ≤ n by omega, ↓reduceIte]
      set tail : ℕ := ∑ m ∈ Finset.Icc 2 n,
        if k * m ≤ n then conv (fGE (m + 1) (by omega)) k (n - k * m) else 0
      have htail_le : (tail : ℝ) ≤ (n : ℝ) * ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n := by
        dsimp only [tail]
        rw [Nat.cast_sum]
        have heach : ∀ m ∈ Finset.Icc 2 n,
            ((if k * m ≤ n then conv (fGE (m + 1) (by omega)) k (n - k * m) else 0 : ℕ) : ℝ) ≤
            ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          split_ifs with hkm
          · have hmono : conv (fGE (m + 1) (by omega)) k (n - k * m) ≤
                conv (fGE 3 (by omega)) k (n - k * m) :=
              conv_mono (fun x => fGE_anti (by omega) (by omega) (by omega) x) k (n - k * m)
            calc (conv (fGE (m + 1) (by omega)) k (n - k * m) : ℝ)
                ≤ (conv (fGE 3 (by omega)) k (n - k * m) : ℝ) := by exact_mod_cast hmono
              _ ≤ (((n - k * m : ℕ) + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ (n - k * m) :=
                  conv_fGE3_bound k (n - k * m)
              _ ≤ ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n := by
                  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                  · gcongr; exact_mod_cast Nat.sub_le n (k * m)
                  · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le n (k * m))
          · simp only [Nat.cast_zero]; positivity
        calc ∑ m ∈ Finset.Icc 2 n, _
            ≤ ∑ _m ∈ Finset.Icc 2 n, ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n :=
              Finset.sum_le_sum heach
          _ = ((Finset.Icc 2 n).card : ℝ) * (((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n) := by
              gcongr
              rw [Nat.card_Icc]
              exact_mod_cast (show n + 1 - 2 ≤ n by omega)
          _ = (n : ℝ) * ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n := by ring
      have hterm1 :
          ((n.choose k : ℝ) * (k.factorial : ℝ)) / (n : ℝ) ^ k =
          (coeffA ^ (k + 1) * (n.choose k : ℝ) * phi ^ (n - k)) / ((n : ℝ) ^ k * phi ^ n / denomC) := by
        have hpow : phi ^ (n - k) = phi ^ n / phi ^ k :=
          pow_sub_div (ne_of_gt hphi_pos) (by omega)
        rw [hpow]
        have h1 : coeffA ^ (k + 1) * (n.choose k : ℝ) * (phi ^ n / phi ^ k) =
            (coeffA ^ (k + 1) / phi ^ k) * (n.choose k : ℝ) * phi ^ n := by ring
        rw [h1, hA_pow]
        dsimp only [denomC]
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hphi0 : phi ≠ 0 := ne_of_gt hphi_pos
        have hs5 : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
        have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        field_simp
      rw [hterm1, hsplit, Nat.cast_add, add_div, add_sub_right_comm, ← sub_div]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos hmain_pos, conv_cast]
        have hE := hC (n - k)
        rw [show n - k + k = n by omega] at hE
        have hbase : (((n - k : ℕ) + 1 : ℝ)) ^ (k - 1) ≤ ((n : ℝ) + 1) ^ (k - 1) := by
          gcongr; exact_mod_cast Nat.sub_le n k
        have hE2 : |convR (fun x => (fGE 2 (by omega) x : ℝ)) k (n - k) -
              coeffA ^ (k + 1) * (n.choose k : ℝ) * phi ^ (n - k)| ≤
            C * ((n : ℝ) + 1) ^ (k - 1) * phi ^ (n - k) := by
          refine hE.trans ?_
          gcongr
        have hpow : phi ^ (n - k) = phi ^ n / phi ^ k :=
          pow_sub_div (ne_of_gt hphi_pos) (by omega)
        calc |convR (fun x => (fGE 2 (by omega) x : ℝ)) k (n - k) -
                coeffA ^ (k + 1) * (n.choose k : ℝ) * phi ^ (n - k)| /
                ((n : ℝ) ^ k * phi ^ n / denomC)
            ≤ (C * ((n : ℝ) + 1) ^ (k - 1) * phi ^ (n - k)) /
                ((n : ℝ) ^ k * phi ^ n / denomC) :=
              div_le_div_of_nonneg_right hE2 (le_of_lt hmain_pos)
          _ = (denomC * C / phi ^ k) * (((n : ℝ) + 1) ^ (k - 1) / (n : ℝ) ^ k) := by
              rw [hpow]
              have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
              have hphi0 : phi ≠ 0 := ne_of_gt hphi_pos
              have hd0 : denomC ≠ 0 := ne_of_gt hdenomC_pos
              field_simp
      · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hmain_pos))]
        calc (tail : ℝ) / ((n : ℝ) ^ k * phi ^ n / denomC)
            ≤ ((n : ℝ) * ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n) /
                ((n : ℝ) ^ k * phi ^ n / denomC) :=
              div_le_div_of_nonneg_right htail_le (le_of_lt hmain_pos)
          _ = denomC * (((n : ℝ) * ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n) /
                ((n : ℝ) ^ k * phi ^ n)) := by
              have hd0 : denomC ≠ 0 := ne_of_gt hdenomC_pos
              have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
              have hphi0 : phi ≠ 0 := ne_of_gt hphi_pos
              field_simp
    -- Show RHS tends to 0!
    have herr1 : Tendsto (fun n : ℕ =>
        (denomC * C / phi ^ k) * (((n : ℝ) + 1) ^ (k - 1) / (n : ℝ) ^ k)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (k - 1) / (n : ℝ) ^ k) atTop (𝓝 0) := by
        have hratio : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) ^ (k - 1)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
            have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
              filter_upwards [Filter.eventually_ge_atTop 1] with n hn
              have hn0 : (n : ℝ) ≠ 0 := by positivity
              rw [add_div, div_self hn0]
            rw [Filter.tendsto_congr' hev]
            have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
            simpa using tendsto_const_nhds.add h0
          simpa [one_pow] using h1.pow (k - 1)
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hmul : Tendsto (fun n : ℕ =>
            (((n : ℝ) + 1) / (n : ℝ)) ^ (k - 1) * (1 / (n : ℝ))) atTop (𝓝 0) := by
          simpa using hratio.mul hinv
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        rw [div_pow, show (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]]
        field_simp
      simpa using tendsto_const_nhds.mul hdiv
    have herr2 : Tendsto (fun n : ℕ =>
        denomC * (((n : ℝ) * ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n) /
          ((n : ℝ) ^ k * phi ^ n))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (poly_mul_ratio_pow_tendsto_zero k)
    have herr : Tendsto (fun n : ℕ =>
        (denomC * C / phi ^ k) * (((n : ℝ) + 1) ^ (k - 1) / (n : ℝ) ^ k) +
          denomC * (((n : ℝ) * ((n + 1 : ℝ)) ^ k * (3 / 2 : ℝ) ^ n) /
            ((n : ℝ) ^ k * phi ^ n))) atTop (𝓝 0) := by
      simpa using herr1.add herr2
    have hdiff0 : Tendsto (fun n : ℕ =>
        (count n k : ℝ) / ((n : ℝ) ^ k * phi ^ n / denomC) -
          ((n.choose k : ℝ) * (k.factorial : ℝ)) / (n : ℝ) ^ k) atTop (𝓝 0) :=
      squeeze_zero_norm' htarget herr
    have hsum := hdiff0.add (choose_tendsto_one k)
    change Tendsto (fun n : ℕ => (count n k : ℝ) / ((n : ℝ) ^ k * phi ^ n / denomC)) atTop (𝓝 1)
    simpa [sub_add_cancel] using hsum
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hphi_pos : 0 < phi := phi_pos
    exact ne_of_gt (by positivity)
