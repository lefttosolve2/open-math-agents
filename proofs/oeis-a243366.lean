import OMAStatements.S_oeis_a243366

-- Problem: A243366: Number T(n,k) of Dyck paths of semilength n having exactly k (possibly overlapping) occurrences of the consecutive steps UDUUDU
-- Upstream: formal-conjectures statements/oeis-a243366.lean:0 (declaration OMA.S_oeis_a243366.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Complete proof of OMA.S_oeis_a243366.main.

namespace A243366Proof

open OMA.S_oeis_a243366 Filter Topology MeasureTheory BigOperators

-- Section 1: Cycle Lemma, 6-state Automaton, Rank-1 Convolution, and Fourier Extraction

def stepVal (b : Bool) : ℤ := if b then 1 else -1

def uCount {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => w i = true)).card

def prefSum {L : ℕ} (w : Fin L → Bool) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < m), stepVal (w i)

lemma height_eq_sum_ofFn {L : ℕ} (w : Fin L → Bool) :
    height (List.ofFn w) = ∑ i : Fin L, stepVal (w i) := by
  unfold height stepVal
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

lemma prefSum_zero {L : ℕ} (w : Fin L → Bool) : prefSum w 0 = 0 := by
  simp [prefSum]

lemma prefSum_succ {L : ℕ} (w : Fin L → Bool) {m : ℕ} (hm : m < L) :
    prefSum w (m + 1) = prefSum w m + stepVal (w ⟨m, hm⟩) := by
  unfold prefSum
  have hset : Finset.univ.filter (fun i : Fin L => i.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin L => i.val < m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp

lemma prefSum_full {L : ℕ} (w : Fin L → Bool) :
    prefSum w L = ∑ i : Fin L, stepVal (w i) := by
  unfold prefSum
  congr 1
  ext i
  simp

lemma prefSum_eq_height_take {L : ℕ} (w : Fin L → Bool) (m : ℕ) (hm : m ≤ L) :
    prefSum w m = height ((List.ofFn w).take m) := by
  induction m with
  | zero => simp [prefSum, height]
  | succ m ih =>
    have hm' : m < L := Nat.lt_of_succ_le hm
    rw [prefSum_succ w hm', ih (Nat.le_of_lt hm')]
    have htake : (List.ofFn w).take (m + 1) = (List.ofFn w).take m ++ [w ⟨m, hm'⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn, dif_pos hm']
      simp
    rw [htake]
    simp [height, stepVal]

lemma prefSum_full_eq_uCount {L : ℕ} (w : Fin L → Bool) :
    prefSum w L = 2 * (uCount w : ℤ) - (L : ℤ) := by
  rw [prefSum_full]
  have h1 : ∀ i : Fin L, stepVal (w i) = (if w i = true then (2 : ℤ) else 0) - 1 := by
    intro i; cases w i <;> simp [stepVal]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold uCount
  ring

lemma uCount_eq_iff_prefSum {n : ℕ} (w : Fin (2 * n + 1) → Bool) :
    uCount w = n ↔ prefSum w (2 * n + 1) = -1 := by
  rw [prefSum_full_eq_uCount]
  omega

def rot {L : ℕ} [NeZero L] (r : Fin L) (w : Fin L → Bool) : Fin L → Bool :=
  fun i => w (i + r)

lemma rot_rot {L : ℕ} [NeZero L] (r₁ r₂ : Fin L) (w : Fin L → Bool) :
    rot r₁ (rot r₂ w) = rot (r₁ + r₂) w := by
  ext i; simp [rot, add_assoc]

lemma rot_zero {L : ℕ} [NeZero L] (w : Fin L → Bool) : rot 0 w = w := by
  ext i; simp [rot]

lemma uCount_rot {L : ℕ} [NeZero L] (r : Fin L) (w : Fin L → Bool) :
    uCount (rot r w) = uCount w := by
  unfold uCount rot
  refine Finset.card_bij (fun i _ => i + r) ?_ ?_ ?_
  · intro i hi; simp at hi ⊢; exact hi
  · intro i₁ _ i₂ _ h; exact add_right_cancel h
  · intro j hj; refine ⟨j - r, ?_, sub_add_cancel j r⟩; simp at hj ⊢; simpa using hj

def finShift {L : ℕ} [NeZero L] (m : ℕ) : Fin L :=
  ⟨m % L, Nat.mod_lt m (NeZero.pos L)⟩

lemma finShift_add {L : ℕ} [NeZero L] (a b : ℕ) :
    finShift (L := L) (a + b) = finShift a + finShift b := by
  apply Fin.ext
  simp [finShift, Fin.val_add, Nat.add_mod]

lemma finShift_add_L {L : ℕ} [NeZero L] (a : ℕ) :
    finShift (L := L) (a + L) = finShift a := by
  apply Fin.ext
  simp [finShift]

lemma finShift_zero {L : ℕ} [NeZero L] : finShift (L := L) 0 = 0 := by
  apply Fin.ext
  simp [finShift]

lemma finShift_of_lt {L : ℕ} [NeZero L] {m : ℕ} (hm : m < L) :
    (finShift (L := L) m).val = m := by
  simp [finShift, Nat.mod_eq_of_lt hm]

def pat : Fin 6 → Bool := ![true, false, true, true, false, true]

def matchAt {L : ℕ} [NeZero L] (w : Fin L → Bool) (i : Fin L) : Prop :=
  ∀ j : Fin 6, w (i + finShift j.val) = pat j

instance {L : ℕ} [NeZero L] (w : Fin L → Bool) (i : Fin L) : Decidable (matchAt w i) :=
  inferInstanceAs (Decidable (∀ j : Fin 6, w (i + finShift j.val) = pat j))

def cycOcc {L : ℕ} [NeZero L] (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => matchAt w i)).card

lemma cycOcc_rot {L : ℕ} [NeZero L] (r : Fin L) (w : Fin L → Bool) :
    cycOcc (rot r w) = cycOcc w := by
  unfold cycOcc
  refine Finset.card_bij (fun i _ => i + r) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have h := hi.2 j
    simp only [rot] at h
    rwa [add_right_comm] at h
  · intro i₁ _ i₂ _ h; exact add_right_cancel h
  · intro j hj
    refine ⟨j - r, ?_, sub_add_cancel j r⟩
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, fun t => ?_⟩
    have h := hj.2 t
    simp only [rot]
    rwa [add_right_comm, sub_add_cancel]

def extD {n : ℕ} (w : Fin (2 * n) → Bool) : Fin (2 * n + 1) → Bool :=
  fun i => if h : i.val < 2 * n then w ⟨i.val, h⟩ else false

lemma prefSum_extD_le {n : ℕ} (w : Fin (2 * n) → Bool) {m : ℕ} (hm : m ≤ 2 * n) :
    prefSum (extD w) m = prefSum w m := by
  induction m with
  | zero => simp [prefSum]
  | succ m ih =>
    have hm' : m < 2 * n := Nat.lt_of_succ_le hm
    rw [prefSum_succ (extD w) (by omega), prefSum_succ w hm', ih (Nat.le_of_lt hm')]
    simp [extD, hm']

lemma prefSum_extD_full {n : ℕ} (w : Fin (2 * n) → Bool) :
    prefSum (extD w) (2 * n + 1) = prefSum w (2 * n) - 1 := by
  rw [prefSum_succ (extD w) (by omega), prefSum_extD_le w (le_refl _)]
  simp [extD, stepVal]
  ring

lemma prefSum_rot_sub {L : ℕ} [NeZero L] (v : Fin L → Bool) (r j : Fin L) :
    (r.val ≤ j.val → prefSum (rot (-r) v) j.val - prefSum (rot (-r) v) r.val =
      prefSum v (j.val - r.val)) ∧
    (j.val < r.val → prefSum (rot (-r) v) j.val - prefSum (rot (-r) v) r.val =
      prefSum v (L - r.val + j.val) - prefSum v L) := by
  have hsub : ∀ a b : ℕ, a ≤ b → b ≤ L →
      prefSum (rot (-r) v) b - prefSum (rot (-r) v) a =
        ∑ i ∈ Finset.univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val < b),
          stepVal (rot (-r) v i) := by
    intro a b hab hb
    unfold prefSum
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin L => i.val < a))
        (Finset.univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val < b)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : Finset.univ.filter (fun i : Fin L => i.val < b) =
        Finset.univ.filter (fun i : Fin L => i.val < a) ∪
        Finset.univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val < b) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  have hsub_v : ∀ a b : ℕ, a ≤ b → b ≤ L →
      prefSum v b - prefSum v a =
        ∑ i ∈ Finset.univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val < b), stepVal (v i) := by
    intro a b hab hb
    unfold prefSum
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin L => i.val < a))
        (Finset.univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val < b)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : Finset.univ.filter (fun i : Fin L => i.val < b) =
        Finset.univ.filter (fun i : Fin L => i.val < a) ∪
        Finset.univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val < b) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  constructor
  · intro hrj
    rw [hsub r.val j.val hrj (le_of_lt j.isLt)]
    unfold prefSum
    refine Finset.sum_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hval : (i - r).val = i.val - r.val := by
        rw [Fin.sub_def]
        dsimp only
        have h1 : L - r.val + i.val = L + (i.val - r.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro i₁ _ i₂ _ h; exact sub_left_inj.mp h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨k.val + r.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; change r.val ≤ k.val + r.val ∧ k.val + r.val < j.val; omega
      · apply Fin.ext
        rw [Fin.sub_def]
        dsimp only
        have h1 : L - r.val + (k.val + r.val) = L + k.val := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    · intro i _; simp [rot, sub_eq_add_neg]
  · intro hjr
    have hneg : prefSum (rot (-r) v) j.val - prefSum (rot (-r) v) r.val =
        -(prefSum (rot (-r) v) r.val - prefSum (rot (-r) v) j.val) := by ring
    rw [hneg, hsub j.val r.val (le_of_lt hjr) (le_of_lt r.isLt)]
    have hneg2 : prefSum v (L - r.val + j.val) - prefSum v L =
        -(prefSum v L - prefSum v (L - r.val + j.val)) := by ring
    rw [hneg2, hsub_v (L - r.val + j.val) L (by omega) (le_refl L)]
    congr 1
    refine Finset.sum_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hval : (i - r).val = L - r.val + i.val := by
        simp only [Fin.sub_def]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · intro i₁ _ i₂ _ h; exact sub_left_inj.mp h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hkL : k.val < L := k.isLt
      have hrL : r.val < L := r.isLt
      refine ⟨⟨k.val + r.val - L, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Fin.ext
        simp only [Fin.sub_def]
        have h1 : L - r.val + (k.val + r.val - L) = k.val := by omega
        rw [h1]
        exact Nat.mod_eq_of_lt hkL
    · intro i _; simp [rot, sub_eq_add_neg]

def isFirstMin {L : ℕ} (w : Fin L → Bool) (r : Fin L) : Prop :=
  (∀ j : Fin L, prefSum w r.val ≤ prefSum w j.val) ∧
  (∀ j : Fin L, j.val < r.val → prefSum w r.val < prefSum w j.val)

lemma existsUnique_isFirstMin {L : ℕ} [NeZero L] (w : Fin L → Bool) :
    ∃! r : Fin L, isFirstMin w r := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := Finset.univ_nonempty
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_min_image Finset.univ (fun j : Fin L => prefSum w j.val) hne
  let S := Finset.univ.filter (fun j : Fin L => prefSum w j.val = prefSum w m₀.val)
  have hSne : S.Nonempty := ⟨m₀, by simp [S]⟩
  obtain ⟨r, hrS, hrmin⟩ := Finset.exists_min_image S (fun j : Fin L => j.val) hSne
  have hr_eq : prefSum w r.val = prefSum w m₀.val := (Finset.mem_filter.mp hrS).2
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · intro j; rw [hr_eq]; exact hm₀ j (Finset.mem_univ j)
  · intro j hj
    have hle : prefSum w r.val ≤ prefSum w j.val := by rw [hr_eq]; exact hm₀ j (Finset.mem_univ j)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm.trans hr_eq⟩
    have := hrmin j hjS
    omega
  · intro r' ⟨hle', hlt'⟩
    by_contra hne'
    have hcases : r'.val < r.val ∨ r.val < r'.val := by
      have : r'.val ≠ r.val := fun h => hne' (Fin.ext h)
      omega
    rcases hcases with h1 | h2
    · have hlt := (show prefSum w r.val < prefSum w r'.val by
        have hle : prefSum w r.val ≤ prefSum w r'.val := by rw [hr_eq]; exact hm₀ r' (Finset.mem_univ r')
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hr'S : r' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r', heq.symm.trans hr_eq⟩
        have := hrmin r' hr'S
        omega)
      have := hle' r
      omega
    · have hlt := hlt' r h2
      have hle : prefSum w r.val ≤ prefSum w r'.val := by rw [hr_eq]; exact hm₀ r' (Finset.mem_univ r')
      omega

def IsDyck {n : ℕ} (w : Fin (2 * n) → Bool) : Prop :=
  height (List.ofFn w) = 0 ∧ ∀ i : ℕ, 0 ≤ height ((List.ofFn w).take i)

lemma isFirstMin_rot_extD {n : ℕ} {w₀ : Fin (2 * n) → Bool} (hD : IsDyck w₀) (r : Fin (2 * n + 1)) :
    isFirstMin (rot (-r) (extD w₀)) r := by
  have hfull : prefSum (extD w₀) (2 * n + 1) = -1 := by
    rw [prefSum_extD_full, prefSum_full, ← height_eq_sum_ofFn, hD.1]
    ring
  have hnn : ∀ t : ℕ, t ≤ 2 * n → 0 ≤ prefSum (extD w₀) t := by
    intro t ht
    rw [prefSum_extD_le w₀ ht, prefSum_eq_height_take w₀ t ht]
    exact hD.2 t
  constructor
  · intro j
    by_cases h : r.val ≤ j.val
    · have := (prefSum_rot_sub (extD w₀) r j).1 h
      have := hnn (j.val - r.val) (by omega)
      omega
    · have hjr : j.val < r.val := by omega
      have := (prefSum_rot_sub (extD w₀) r j).2 hjr
      have := hnn (2 * n + 1 - r.val + j.val) (by omega)
      omega
  · intro j hjr
    have := (prefSum_rot_sub (extD w₀) r j).2 hjr
    have := hnn (2 * n + 1 - r.val + j.val) (by omega)
    omega

lemma cycOcc_extD_eq_occurrences {n : ℕ} (hn : 3 ≤ n) {w₀ : Fin (2 * n) → Bool} (hD : IsDyck w₀) :
    cycOcc (extD w₀) = occurrences (List.ofFn w₀) := by
  unfold cycOcc occurrences
  rw [List.length_ofFn]
  have hpat_nn : ∀ m : ℕ, 2 ≤ m → m ≤ 6 →
      0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val < m), stepVal (pat j) := by
    decide
  have hno_wrap : ∀ i : Fin (2 * n + 1), 2 * n - 5 ≤ i.val → ¬ matchAt (extD w₀) i := by
    intro i hi hmatch
    by_cases he : i.val = 2 * n
    · have h0 := hmatch 0
      simp only [Fin.val_zero, finShift_zero, add_zero, pat, Matrix.cons_val_zero] at h0
      simp [extD, he] at h0
    · have hilt : i.val < 2 * n := by omega
      let m := 2 * n + 1 - i.val
      have hm2 : 2 ≤ m := by omega
      have hm6 : m ≤ 6 := by omega
      have hsum_pat : ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val < m), stepVal (pat j) =
          prefSum (extD w₀) (2 * n + 1) - prefSum (extD w₀) i.val := by
        have hsub : prefSum (extD w₀) (2 * n + 1) - prefSum (extD w₀) i.val =
            ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n + 1) => i.val ≤ t.val),
              stepVal (extD w₀ t) := by
          unfold prefSum
          have hdisj : Disjoint (Finset.univ.filter (fun t : Fin (2 * n + 1) => t.val < i.val))
              (Finset.univ.filter (fun t : Fin (2 * n + 1) => i.val ≤ t.val)) := by
            rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
          have hunion : Finset.univ.filter (fun t : Fin (2 * n + 1) => t.val < 2 * n + 1) =
              Finset.univ.filter (fun t : Fin (2 * n + 1) => t.val < i.val) ∪
              Finset.univ.filter (fun t : Fin (2 * n + 1) => i.val ≤ t.val) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
          rw [hunion, Finset.sum_union hdisj]; ring
        rw [hsub]
        refine Finset.sum_bij (fun j _ => i + finShift j.val) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hval : (i + finShift j.val).val = i.val + j.val := by
            rw [Fin.val_add, finShift_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have h1 : (i + finShift j₁.val).val = i.val + j₁.val := by
            rw [Fin.val_add, finShift_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have h2 : (i + finShift j₂.val).val = i.val + j₂.val := by
            rw [Fin.val_add, finShift_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hval := congrArg Fin.val heq
          rw [h1, h2] at hval
          exact Fin.ext (by omega)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have htlt : t.val < 2 * n + 1 := t.isLt
          refine ⟨⟨t.val - i.val, by omega⟩, by simp; omega, ?_⟩
          apply Fin.ext
          rw [Fin.val_add]
          dsimp only
          rw [finShift_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · intro j _
          rw [← hmatch j]
      have hfull : prefSum (extD w₀) (2 * n + 1) = -1 := by
        rw [prefSum_extD_full, prefSum_full, ← height_eq_sum_ofFn, hD.1]; ring
      have hi_nn : 0 ≤ prefSum (extD w₀) i.val := by
        rw [prefSum_extD_le w₀ (le_of_lt hilt), prefSum_eq_height_take w₀ i.val (le_of_lt hilt)]
        exact hD.2 i.val
      have hpat0 := hpat_nn m hm2 hm6
      omega
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hilt : i.val < 2 * n - 5 := by
      by_contra hge
      exact hno_wrap i (by omega) hi
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hilt, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      have hj6 : j < 6 := by simp at hj2; exact hj2
      have h := hi ⟨j, hj6⟩
      have hval : (i + finShift j).val = i.val + j := by
        rw [Fin.val_add, finShift_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hext : extD w₀ (i + finShift j) = w₀ ⟨i.val + j, by omega⟩ := by
        simp [extD, hval, show i.val + j < 2 * n by omega]
      rw [hext] at h
      rw [h]
      interval_cases j <;> rfl
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨⟨m, by omega⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro j
    have hval : (⟨m, by omega⟩ + finShift j.val : Fin (2 * n + 1)).val = m + j.val := by
      rw [Fin.val_add, finShift_of_lt (by omega)]
      dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]
    have hext : extD w₀ (⟨m, by omega⟩ + finShift j.val) = w₀ ⟨m + j.val, by omega⟩ := by
      unfold extD
      simp only [hval, show m + j.val < 2 * n by omega, dite_true]
    rw [hext]
    have hget := congrArg (fun l : List Bool => l[j.val]?) hm.2
    have hlt : j.val < (((List.ofFn w₀).drop m).take 6).length := by simp; omega
    have hlt2 : j.val < ([true, false, true, true, false, true] : List Bool).length := j.isLt
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2] at hget
    have hget' := Option.some.inj hget
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn] at hget'
    rw [hget']
    fin_cases j <;> rfl

lemma rot_isFirstMin_spec {n : ℕ} (w : Fin (2 * n + 1) → Bool) (hu : uCount w = n)
    {r : Fin (2 * n + 1)} (hr : isFirstMin w r) :
    let w₀ : Fin (2 * n) → Bool := fun i => rot r w ⟨i.val, by omega⟩
    extD w₀ = rot r w ∧ IsDyck w₀ := by
  have hfull : prefSum (rot r w) (2 * n + 1) = -1 := by
    rw [← uCount_eq_iff_prefSum, uCount_rot, hu]
  have hnn : ∀ t : ℕ, t ≤ 2 * n → 0 ≤ prefSum (rot r w) t := by
    intro t ht
    have hwr : w = rot (-r) (rot r w) := by rw [rot_rot, neg_add_cancel, rot_zero]
    by_cases h0 : t = 0
    · simp [h0, prefSum]
    · by_cases hlt : r.val + t < 2 * n + 1
      · let j : Fin (2 * n + 1) := ⟨r.val + t, hlt⟩
        have hsub := (prefSum_rot_sub (rot r w) r j).1 (by simp [j])
        rw [← hwr] at hsub
        have hdiff : j.val - r.val = t := by simp [j]
        rw [hdiff] at hsub
        have := hr.1 j
        omega
      · let j : Fin (2 * n + 1) := ⟨r.val + t - (2 * n + 1), by omega⟩
        have hjr : j.val < r.val := by simp [j]; omega
        have hsub := (prefSum_rot_sub (rot r w) r j).2 hjr
        rw [← hwr] at hsub
        have hdiff : 2 * n + 1 - r.val + j.val = t := by simp [j]; omega
        rw [hdiff, hfull] at hsub
        have := hr.2 j hjr
        omega
  have hlast : rot r w ⟨2 * n, by omega⟩ = false := by
    have h1 := prefSum_succ (rot r w) (by omega : 2 * n < 2 * n + 1)
    have h2 := hnn (2 * n) (le_refl _)
    rw [hfull] at h1
    cases hval : rot r w ⟨2 * n, by omega⟩
    · rfl
    · simp [hval, stepVal] at h1; omega
  have h2n : prefSum (rot r w) (2 * n) = 0 := by
    have h1 := prefSum_succ (rot r w) (by omega : 2 * n < 2 * n + 1)
    rw [hfull, hlast] at h1
    simp [stepVal] at h1; omega
  intro w₀
  have hext : extD w₀ = rot r w := by
    ext i
    by_cases hi : i.val < 2 * n
    · simp [extD, w₀, hi]
    · have hilt : i.val < 2 * n + 1 := i.isLt
      have hi2 : i = ⟨2 * n, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi2]
      simp [extD, hlast]
  refine ⟨hext, ?_, ?_⟩
  · rw [height_eq_sum_ofFn, ← prefSum_full, ← prefSum_extD_le w₀ (le_refl _), hext, h2n]
  · intro i
    by_cases hi : i ≤ 2 * n
    · rw [← prefSum_eq_height_take w₀ i hi, ← prefSum_extD_le w₀ hi, hext]
      exact hnn i hi
    · rw [List.take_of_length_le (by simp; omega), height_eq_sum_ofFn, ← prefSum_full,
        ← prefSum_extD_le w₀ (le_refl _), hext, h2n]

theorem cycle_lemma_count {n k : ℕ} (hn : 3 ≤ n) :
    (2 * n + 1) * T n k =
      (Finset.univ.filter (fun w : Fin (2 * n + 1) → Bool => uCount w = n ∧ cycOcc w = k)).card := by
  classical
  unfold T
  let D := {w : Fin (2 * n) → Bool // IsDyck w ∧ occurrences (List.ofFn w) = k}
  have hT : Fintype.card {w : Fin (2 * n) → Bool //
      let p := List.ofFn w
      height p = 0 ∧ (∀ i : ℕ, 0 ≤ height (p.take i)) ∧ occurrences p = k} = Fintype.card D := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨w, h1, h2, h3⟩ => ⟨w, ⟨h1, h2⟩, h3⟩
        invFun := fun ⟨w, ⟨h1, h2⟩, h3⟩ => ⟨w, h1, h2, h3⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl }
  rw [hT]
  let W := {w : Fin (2 * n + 1) → Bool // uCount w = n ∧ cycOcc w = k}
  rw [← Fintype.card_subtype]
  have hprod : (2 * n + 1) * Fintype.card D = Fintype.card (D × Fin (2 * n + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [hprod]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨⟨w₀, hD, hocc⟩, r⟩ =>
        ⟨rot (-r) (extD w₀), ?_, ?_⟩
      invFun := fun ⟨w, hu, hc⟩ =>
        let r := Classical.choose (existsUnique_isFirstMin w)
        ⟨⟨fun i => rot r w ⟨i.val, by omega⟩, ?_, ?_⟩, r⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [uCount_rot, uCount_eq_iff_prefSum, prefSum_extD_full, prefSum_full, ← height_eq_sum_ofFn, hD.1]
    ring
  · rw [cycOcc_rot, cycOcc_extD_eq_occurrences hn hD, hocc]
  · exact (rot_isFirstMin_spec w hu (Classical.choose_spec (existsUnique_isFirstMin w)).1).2
  · have hspec := rot_isFirstMin_spec w hu (Classical.choose_spec (existsUnique_isFirstMin w)).1
    rw [← cycOcc_extD_eq_occurrences hn hspec.2, hspec.1, cycOcc_rot, hc]
  · rintro ⟨⟨w₀, hD, hocc⟩, r⟩
    have huniq := (Classical.choose_spec (existsUnique_isFirstMin (rot (-r) (extD w₀)))).2
    have hr_eq : Classical.choose (existsUnique_isFirstMin (rot (-r) (extD w₀))) = r := by
      have h2 := isFirstMin_rot_extD hD r
      exact (huniq r h2).symm
    apply Prod.ext
    · apply Subtype.ext
      ext i
      simp only [hr_eq, rot_rot, add_neg_cancel, rot_zero, extD, i.isLt, dite_true]
    · exact hr_eq
  · rintro ⟨w, hu, hc⟩
    apply Subtype.ext
    dsimp only
    have hspec := rot_isFirstMin_spec w hu (Classical.choose_spec (existsUnique_isFirstMin w)).1
    rw [hspec.1, rot_rot, neg_add_cancel, rot_zero]

/-! #### Section 1b: 6-State Automaton, Rank-1 Convolution, and Fourier Extraction -/

def stepState (s : Fin 6) (b : Bool) : Fin 6 :=
  match s.val, b with
  | 0, true  => 1
  | 0, false => 0
  | 1, true  => 1
  | 1, false => 2
  | 2, true  => 3
  | 2, false => 0
  | 3, true  => 4
  | 3, false => 2
  | 4, true  => 1
  | 4, false => 5
  | 5, true  => 3
  | 5, false => 0
  | _, _     => 0

def run5 (s : Fin 6) (b0 b1 b2 b3 b4 : Bool) : Fin 6 :=
  stepState (stepState (stepState (stepState (stepState s b0) b1) b2) b3) b4

lemma run5_sync : ∀ (s : Fin 6) (b0 b1 b2 b3 b4 : Bool),
    run5 s b0 b1 b2 b3 b4 = run5 0 b0 b1 b2 b3 b4 := by decide

lemma run5_eq_five_iff : ∀ (b0 b1 b2 b3 b4 : Bool),
    run5 0 b0 b1 b2 b3 b4 = 5 ↔
      b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = false := by decide

def runSteps (s : Fin 6) (f : ℕ → Bool) : ℕ → Fin 6
  | 0 => s
  | t + 1 => stepState (runSteps s f t) (f t)

lemma runSteps_add (s : Fin 6) (f : ℕ → Bool) (a b : ℕ) :
    runSteps s f (a + b) = runSteps (runSteps s f a) (fun t => f (a + t)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, runSteps, runSteps, ih]

lemma runSteps_five (s : Fin 6) (f : ℕ → Bool) :
    runSteps s f 5 = run5 s (f 0) (f 1) (f 2) (f 3) (f 4) := rfl

lemma runSteps_congr (s : Fin 6) {f g : ℕ → Bool} {t : ℕ} (h : ∀ r < t, f r = g r) :
    runSteps s f t = runSteps s g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runSteps, ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h t (Nat.lt_succ_self t)]

def edgeWeight (s : Fin 6) (b : Bool) (z u : ℂ) : ℂ :=
  (if b then z else 1) * (if s = 5 ∧ b = true then u else 1)

def stepMat (b : Bool) (z u : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => if stepState i b = j then edgeWeight i b z u else 0

def matA (z : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    (if stepState i false = j then (1 : ℂ) else 0) +
    (if stepState i true = j ∧ i ≠ 5 then z else 0)

def matE (z : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => if i = 5 ∧ j = 3 then z else 0

def matM (z u : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := matA z + u • matE z

lemma matM_eq_add_stepMat (z u : ℂ) : matM z u = stepMat false z u + stepMat true z u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [matM, matA, matE, stepMat, edgeWeight, stepState]; try ring)

def wordProd0 : ∀ {L : ℕ}, (Fin L → Bool) → ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ
  | 0, _, _, _ => 1
  | _ + 1, w, z, u => stepMat (w 0) z u * wordProd0 (fun i => w i.succ) z u

def runState (s : Fin 6) : ∀ {L : ℕ}, (Fin L → Bool) → Fin 6
  | 0, _ => s
  | _ + 1, w => runState (stepState s (w 0)) (fun i => w i.succ)

def runWeight (s : Fin 6) : ∀ {L : ℕ}, (Fin L → Bool) → ℂ → ℂ → ℂ
  | 0, _, _, _ => 1
  | _ + 1, w, z, u => edgeWeight s (w 0) z u * runWeight (stepState s (w 0)) (fun i => w i.succ) z u

def markCount (s : Fin 6) : ∀ {L : ℕ}, (Fin L → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, w => (if s = 5 ∧ w 0 = true then 1 else 0) + markCount (stepState s (w 0)) (fun i => w i.succ)

lemma uCount_succ {L : ℕ} (w : Fin (L + 1) → Bool) :
    uCount w = (if w 0 = true then 1 else 0) + uCount (fun i : Fin L => w i.succ) := by
  unfold uCount
  have hcard : ∀ (P : Fin (L + 1) → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (if P 0 then 1 else 0) + (Finset.univ.filter (fun i : Fin L => P i.succ)).card := by
    intro P _
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  exact hcard (fun i => w i = true)

lemma runWeight_eq {L : ℕ} (s : Fin 6) (w : Fin L → Bool) (z u : ℂ) :
    runWeight s w z u = z ^ uCount w * u ^ markCount s w := by
  induction L generalizing s with
  | zero => simp [runWeight, uCount, markCount]
  | succ L ih =>
    simp only [runWeight, markCount, uCount_succ, ih, edgeWeight]
    cases w 0 <;> by_cases hs : s = 5 <;> simp [hs, pow_add] <;> ring

lemma wordProd0_entry {L : ℕ} (w : Fin L → Bool) (z u : ℂ) (i j : Fin 6) :
    wordProd0 w z u i j = if runState i w = j then runWeight i w z u else 0 := by
  induction L generalizing i with
  | zero =>
    simp only [wordProd0, runState, runWeight, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  | succ L ih =>
    simp only [wordProd0, runState, runWeight, Matrix.mul_apply, stepMat, Matrix.of_apply, ih]
    rw [Finset.sum_eq_single (stepState i (w 0))]
    · simp only [ite_true]
      by_cases h : runState (stepState i (w 0)) (fun i => w i.succ) = j <;> simp [h]
    · intro k _ hk
      simp [hk.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma matM_pow_eq_sum_wordProd0 (L : ℕ) (z u : ℂ) :
    matM z u ^ L = ∑ w : Fin L → Bool, wordProd0 w z u := by
  induction L with
  | zero =>
    simp only [pow_zero]
    rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
    · rfl
    · intro w _ hw; exfalso; apply hw; ext i; exact Fin.elim0 i
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ L ih =>
    rw [pow_succ', ih, matM_eq_add_stepMat, add_mul, Finset.mul_sum, Finset.mul_sum]
    let e : (Bool × (Fin L → Bool)) ≃ (Fin (L + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun i => w i.succ)
        left_inv := fun ⟨b, w⟩ => by ext <;> simp
        right_inv := fun w => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, wordProd0, Fin.cons_zero, Fin.cons_succ]
    rw [add_comm]

lemma runState_eq_runSteps {L : ℕ} (s : Fin 6) (w : Fin L → Bool) :
    runState s w = runSteps s (fun r => if h : r < L then w ⟨r, h⟩ else false) L := by
  induction L generalizing s with
  | zero => rfl
  | succ L ih =>
    simp only [runState]
    rw [ih (stepState s (w 0)) (fun i => w i.succ)]
    have h1 : runSteps s (fun r => if h : r < L + 1 then w ⟨r, h⟩ else false) (1 + L) =
        runSteps (runSteps s (fun r => if h : r < L + 1 then w ⟨r, h⟩ else false) 1)
          (fun t => if h : 1 + t < L + 1 then w ⟨1 + t, h⟩ else false) L :=
      runSteps_add s _ 1 L
    rw [Nat.add_comm 1 L] at h1
    rw [h1]
    have hstep : runSteps s (fun r => if h : r < L + 1 then w ⟨r, h⟩ else false) 1 =
        stepState s (w 0) := by
      simp [runSteps]
    rw [hstep]
    apply runSteps_congr
    intro r hr
    have hlt : 1 + r < L + 1 := by omega
    simp only [hr, hlt, dite_true]
    congr 1
    apply Fin.ext
    simp [Nat.add_comm]

lemma markCount_eq_card {L : ℕ} (s : Fin 6) (w : Fin L → Bool) :
    markCount s w =
      ((Finset.range L).filter (fun t =>
        runSteps s (fun r => if h : r < L then w ⟨r, h⟩ else false) t = 5 ∧
        (if h : t < L then w ⟨t, h⟩ else false) = true)).card := by
  induction L generalizing s with
  | zero => simp [markCount]
  | succ L ih =>
    simp only [markCount, ih (stepState s (w 0)) (fun i => w i.succ)]
    let g : ℕ → Bool := fun r => if h : r < L + 1 then w ⟨r, h⟩ else false
    let g' : ℕ → Bool := fun r => if h : r < L then w (⟨r, h⟩ : Fin L).succ else false
    have hrange : Finset.range (L + 1) = insert 0 ((Finset.range L).image (· + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        cases x with
        | zero => exact Or.inl rfl
        | succ x => exact Or.inr ⟨x, by omega, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
    have h0_notin : 0 ∉ (Finset.range L).image (· + 1) := by
      simp
    have hstep0 : runSteps s g 0 = s := rfl
    have hg0 : g 0 = w 0 := by simp [g]
    have himg : ((Finset.range L).image (· + 1)).filter (fun t => runSteps s g t = 5 ∧ g t = true) =
        ((Finset.range L).filter (fun t => runSteps (stepState s (w 0)) g' t = 5 ∧ g' t = true)).image (· + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h5, hg1⟩
        refine ⟨y, ⟨hy, ?_, ?_⟩, rfl⟩
        · have hadd : runSteps s g (1 + y) = runSteps (stepState s (w 0)) (fun r => g (1 + r)) y := by
            rw [runSteps_add]; simp [runSteps, g]
          rw [Nat.add_comm] at hadd
          rw [hadd] at h5
          rwa [runSteps_congr (stepState s (w 0)) (f := g') (g := fun r => g (1 + r))]
          intro r hr
          have hrL : r < L := lt_trans hr hy
          have h1r : 1 + r < L + 1 := by omega
          simp only [g', g, hrL, h1r, dite_true]
          congr 1; apply Fin.ext; simp [Nat.add_comm]
        · have h1y : y + 1 < L + 1 := by omega
          simp only [g', g, hy, h1y, dite_true] at hg1 ⊢
          exact hg1
      · rintro ⟨y, ⟨hy, h5, hg'⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, ?_, ?_⟩
        · have hadd : runSteps s g (1 + y) = runSteps (stepState s (w 0)) (fun r => g (1 + r)) y := by
            rw [runSteps_add]; simp [runSteps, g]
          rw [Nat.add_comm] at hadd
          rw [hadd]
          rw [runSteps_congr (stepState s (w 0)) (f := fun r => g (1 + r)) (g := g')]
          · exact h5
          · intro r hr
            have hrL : r < L := lt_trans hr hy
            have h1r : 1 + r < L + 1 := by omega
            simp only [g', g, hrL, h1r, dite_true]
            congr 1; apply Fin.ext; simp [Nat.add_comm]
        · have h1y : y + 1 < L + 1 := by omega
          simp only [g', g, hy, h1y, dite_true] at hg' ⊢
          exact hg'
    have hcard_img :
        (((Finset.range L).filter (fun t => runSteps (stepState s (w 0)) g' t = 5 ∧ g' t = true)).image (· + 1)).card =
        ((Finset.range L).filter (fun t => runSteps (stepState s (w 0)) g' t = 5 ∧ g' t = true)).card :=
      Finset.card_image_of_injective _ Nat.succ_injective
    have hmain : (if s = 5 ∧ w 0 = true then 1 else 0) +
        ((Finset.range L).filter (fun t => runSteps (stepState s (w 0)) g' t = 5 ∧ g' t = true)).card =
      ((Finset.range (L + 1)).filter (fun t => runSteps s g t = 5 ∧ g t = true)).card := by
      rw [hrange, Finset.filter_insert]
      by_cases hcond : s = 5 ∧ w 0 = true
      · have hcondg : runSteps s g 0 = 5 ∧ g 0 = true := by rwa [hstep0, hg0]
        rw [if_pos hcond, if_pos hcondg,
          Finset.card_insert_of_notMem (by intro hm; exact h0_notin (Finset.mem_filter.mp hm).1),
          himg, hcard_img, add_comm]
      · have hcondg : ¬(runSteps s g 0 = 5 ∧ g 0 = true) := by rwa [hstep0, hg0]
        rw [if_neg hcond, if_neg hcondg, zero_add, himg, hcard_img]
    convert hmain

lemma trace_matM_pow_eq {L : ℕ} [NeZero L] (hL : 6 ≤ L) (z u : ℂ) :
    Matrix.trace (matM z u ^ L) = ∑ w : Fin L → Bool, z ^ uCount w * u ^ cycOcc w := by
  rw [matM_pow_eq_sum_wordProd0, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.sum_apply, wordProd0_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro w _
  let fw : ℕ → Bool := fun r => w (finShift r)
  have hfw_per : ∀ r : ℕ, fw (L + r) = fw r := by
    intro r; simp only [fw, Nat.add_comm L r, finShift_add_L]
  let sStar : Fin 6 := run5 0 (fw (L - 5)) (fw (L - 4)) (fw (L - 3)) (fw (L - 2)) (fw (L - 1))
  have hrun_eq : ∀ s : Fin 6, runState s w = sStar := by
    intro s
    rw [runState_eq_runSteps]
    rw [runSteps_congr s (g := fw) (fun r hr => by
      simp only [hr, dite_true, fw]
      congr 1; apply Fin.ext; exact (finShift_of_lt hr).symm)]
    have hsplit : L = (L - 5) + 5 := by omega
    conv_lhs => rw [hsplit]
    rw [runSteps_add, runSteps_five, run5_sync]
    simp only [sStar]
    congr 1 <;> (congr 1; omega)
  rw [Finset.sum_eq_single sStar]
  · simp only [hrun_eq, ite_true, runWeight_eq]
    congr 2
    rw [markCount_eq_card]
    unfold cycOcc
    refine Finset.card_bij (fun t _ => finShift (L + t - 5)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨htL, h5, hwt⟩ := ht
      have h5' : runSteps sStar fw t = 5 := by
        rw [← runSteps_congr sStar (f := fun r => if h : r < L then w ⟨r, h⟩ else false) (g := fw)]
        · exact h5
        · intro r hr
          have hrL : r < L := lt_trans hr htL
          simp only [hrL, dite_true, fw]
          congr 1; apply Fin.ext; exact (finShift_of_lt hrL).symm
      have hself : runSteps sStar fw L = sStar := by
        have h1 := hrun_eq sStar
        rw [runState_eq_runSteps] at h1
        rw [← runSteps_congr sStar (f := fun r => if h : r < L then w ⟨r, h⟩ else false) (g := fw)]
        · exact h1
        · intro r hr
          simp only [hr, dite_true, fw]
          congr 1; apply Fin.ext; exact (finShift_of_lt hr).symm
      have hLt : runSteps sStar fw (L + t) = 5 := by
        rw [runSteps_add, hself]
        rw [runSteps_congr sStar (g := fw) (fun r _ => hfw_per r)]
        exact h5'
      have hsplit : L + t = (L + t - 5) + 5 := by omega
      rw [hsplit, runSteps_add, runSteps_five, run5_sync, run5_eq_five_iff] at hLt
      obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hLt
      have hwt' : fw (L + t) = true := by
        rw [hfw_per]
        simp only [htL, dite_true] at hwt
        have hft : finShift (L := L) t = ⟨t, htL⟩ := Fin.ext (finShift_of_lt htL)
        simpa [fw, hft] using hwt
      intro j
      have hidx : finShift (L := L) (L + t - 5) + finShift j.val = finShift (L + t - 5 + j.val) :=
        (finShift_add (L + t - 5) j.val).symm
      rw [hidx]
      fin_cases j
      · simpa [pat, fw] using hb0
      · simpa [pat, fw, show L + t - 5 + 1 = L + t - 4 by omega] using hb1
      · simpa [pat, fw, show L + t - 5 + 2 = L + t - 3 by omega] using hb2
      · simpa [pat, fw, show L + t - 5 + 3 = L + t - 2 by omega] using hb3
      · simpa [pat, fw, show L + t - 5 + 4 = L + t - 1 by omega] using hb4
      · simpa [pat, fw, show L + t - 5 + 5 = L + t by omega] using hwt'
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
      have h1 : finShift (L := L) (L + t₁ - 5) + finShift 5 = finShift t₁ := by
        rw [← finShift_add, show L + t₁ - 5 + 5 = t₁ + L by omega, finShift_add_L]
      have h2 : finShift (L := L) (L + t₂ - 5) + finShift 5 = finShift t₂ := by
        rw [← finShift_add, show L + t₂ - 5 + 5 = t₂ + L by omega, finShift_add_L]
      have h3 : finShift (L := L) t₁ = finShift t₂ := by rw [← h1, ← h2, heq]
      have h4 := congrArg Fin.val h3
      rw [finShift_of_lt ht₁.1, finShift_of_lt ht₂.1] at h4
      exact h4
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let t := (i + finShift 5).val
      have htL : t < L := (i + finShift 5).isLt
      have h5Lt : 5 ≤ L + t := le_trans (by omega : 5 ≤ L) (Nat.le_add_right L t)
      have hti : finShift (L := L) (L + t - 5) = i := by
        have h1 : finShift (L := L) (L + t - 5) + finShift 5 = i + finShift 5 := by
          rw [← finShift_add, Nat.sub_add_cancel h5Lt, Nat.add_comm L t, finShift_add_L]
          apply Fin.ext; exact finShift_of_lt htL
        exact add_right_cancel h1
      refine ⟨t, ?_, hti⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨htL, ?_, ?_⟩
      · have hself : runSteps sStar fw L = sStar := by
          have h1 := hrun_eq sStar
          rw [runState_eq_runSteps] at h1
          rw [← runSteps_congr sStar (f := fun r => if h : r < L then w ⟨r, h⟩ else false) (g := fw)]
          · exact h1
          · intro r hr
            simp only [hr, dite_true, fw]
            congr 1; apply Fin.ext; exact (finShift_of_lt hr).symm
        rw [runSteps_congr sStar (g := fw) (fun r hr => by
          have hrL : r < L := lt_trans hr htL
          simp only [hrL, dite_true, fw]
          congr 1; apply Fin.ext; exact (finShift_of_lt hrL).symm)]
        have hEq : runSteps sStar fw t = runSteps sStar fw (L + t) := by
          rw [runSteps_add, hself, runSteps_congr sStar (g := fw) (fun r _ => hfw_per r)]
        rw [hEq, ← Nat.sub_add_cancel h5Lt, runSteps_add, runSteps_five, run5_sync,
          run5_eq_five_iff]
        have hm : ∀ j : Fin 6, fw (L + t - 5 + j.val) = pat j := by
          intro j
          have := hi j
          rw [← hti, ← finShift_add] at this
          exact this
        exact ⟨hm 0, hm 1, hm 2, hm 3, hm 4⟩
      · simp only [htL, dite_true]
        have h5 := hi 5
        rw [← hti, ← finShift_add] at h5
        change w (finShift (L + t - 5 + 5)) = true at h5
        rw [Nat.sub_add_cancel h5Lt, Nat.add_comm L t, finShift_add_L] at h5
        have hft : finShift (L := L) t = ⟨t, htL⟩ := Fin.ext (finShift_of_lt htL)
        rwa [hft] at h5
  · intro s _ hs
    simp [hrun_eq s, hs.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

def prodAE : ∀ {L : ℕ}, (Fin L → Bool) → ℂ → Matrix (Fin 6) (Fin 6) ℂ
  | 0, _, _ => 1
  | _ + 1, b, z => (if b 0 then matE z else matA z) * prodAE (fun i => b i.succ) z

lemma prodAE_cast {L₁ L₂ : ℕ} (h : L₁ = L₂) (b : Fin L₂ → Bool) (z : ℂ) :
    prodAE (fun i : Fin L₁ => b (i.cast h)) z = prodAE b z := by
  subst h; rfl

lemma prodAE_append {a c : ℕ} (b : Fin (a + c) → Bool) (z : ℂ) :
    prodAE b z =
      prodAE (fun i : Fin a => b ⟨i.val, by omega⟩) z *
      prodAE (fun j : Fin c => b ⟨a + j.val, by omega⟩) z := by
  induction a with
  | zero =>
    simp only [prodAE, one_mul]
    have h0 := (prodAE_cast (Nat.zero_add c).symm b z).symm
    convert h0 using 2
    ext j; congr 1; exact Fin.ext (by simp)
  | succ a ih =>
    have hsplit : (a + 1) + c = (a + c) + 1 := by omega
    let b' : Fin ((a + c) + 1) → Bool := fun i => b ⟨i.val, by omega⟩
    have hbe : prodAE b z = prodAE b' z := by
      have h1 := prodAE_cast hsplit b' z
      have hfn : (fun i : Fin ((a + 1) + c) => b' (i.cast hsplit)) = b := by
        ext i; simp [b']
      rwa [hfn] at h1
    rw [hbe]
    simp only [prodAE, Matrix.mul_assoc]
    have h0eq : b' 0 = b ⟨0, by omega⟩ := rfl
    rw [h0eq]
    congr 1
    have ih' := ih (fun i : Fin (a + c) => b' i.succ)
    convert ih' using 2
    · ext i; simp [b']
    · congr 1; ext j; simp only [b', Fin.val_succ]; congr 1; exact Fin.ext (by dsimp only; omega)

lemma prodAE_const_false (m : ℕ) (z : ℂ) :
    prodAE (fun _ : Fin m => false) z = matA z ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodAE, Bool.false_eq_true, ite_false, ih, pow_succ']

lemma trace_prodAE_rot {L : ℕ} [NeZero L] (r : Fin L) (b : Fin L → Bool) (z : ℂ) :
    Matrix.trace (prodAE (rot r b) z) = Matrix.trace (prodAE b z) := by
  have h1 : L = r.val + (L - r.val) := by omega
  have h2 : L = (L - r.val) + r.val := by omega
  let b1 : Fin (r.val + (L - r.val)) → Bool := fun i => b (i.cast h1.symm)
  let b2 : Fin ((L - r.val) + r.val) → Bool := fun i => rot r b (i.cast h2.symm)
  have heq1 : prodAE b z = prodAE b1 z := (prodAE_cast h1.symm b z).symm
  have heq2 : prodAE (rot r b) z = prodAE b2 z := (prodAE_cast h2.symm (rot r b) z).symm
  rw [heq1, heq2, prodAE_append b1, prodAE_append b2, Matrix.trace_mul_comm]
  congr 1
  congr 1
  · congr 1
    ext i
    simp only [b1, b2, rot, Fin.cast_mk]
    congr 1; apply Fin.ext
    rw [Fin.val_add]
    have hL : (L - r.val + i.val) + r.val = L + i.val := by omega
    rw [hL, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · congr 1
    ext j
    simp only [b1, b2, rot, Fin.cast_mk]
    congr 1; apply Fin.ext
    rw [Fin.val_add]
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma matM_pow_eq_sum_prodAE (L : ℕ) (z u : ℂ) :
    matM z u ^ L = ∑ b : Fin L → Bool, u ^ uCount b • prodAE b z := by
  induction L with
  | zero =>
    simp only [pow_zero]
    rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
    · simp [uCount, prodAE]
    · intro w _ hw; exfalso; apply hw; ext i; exact Fin.elim0 i
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ L ih =>
    rw [pow_succ', ih, matM, add_mul, Finset.mul_sum, Finset.mul_sum]
    let e : (Bool × (Fin L → Bool)) ≃ (Fin (L + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun i => w i.succ)
        left_inv := fun ⟨b, w⟩ => by ext <;> simp
        right_inv := fun w => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, prodAE, Fin.cons_zero, Fin.cons_succ,
      uCount_succ]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro b _
      simp only [ite_true, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add, pow_one, mul_comm]
    · refine Finset.sum_congr rfl ?_
      intro b _
      simp only [Bool.false_eq_true, ite_false, zero_add, Matrix.mul_smul]

lemma trace_matE_mul (z : ℂ) (X : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix.trace (matE z * X) = z * X 3 5 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, matE, Matrix.of_apply]
  rw [Finset.sum_eq_single (5 : Fin 6)]
  · rw [Finset.sum_eq_single (3 : Fin 6)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi; simp [hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma mul_matE_mul_entry (z : ℂ) (X Y : Matrix (Fin 6) (Fin 6) ℂ) :
    (X * matE z * Y) 3 5 = X 3 5 * z * Y 3 5 := by
  simp only [Matrix.mul_apply, matE, Matrix.of_apply]
  rw [Finset.sum_eq_single (3 : Fin 6)]
  · rw [Finset.sum_eq_single (5 : Fin 6)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro j _ hj
    have : ∑ k : Fin 6, X 3 k * (if k = 5 ∧ j = 3 then z else 0) = 0 :=
      Finset.sum_eq_zero (fun k _ => by simp [hj])
    rw [this, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

def compSum : ℕ → ℕ → (ℕ → ℂ) → ℂ
  | 0, M, _ => if M = 0 then 1 else 0
  | k + 1, M, f => ∑ m ∈ Finset.range (M + 1), f m * compSum k (M - m) f

lemma sum_prodAE_entry_35 (j : ℕ) :
    ∀ (M : ℕ) (z : ℂ), j ≤ M →
      ∑ b ∈ Finset.univ.filter (fun b : Fin M → Bool => uCount b = j), prodAE b z 3 5 =
        z ^ j * compSum (j + 1) (M - j) (fun m => (matA z ^ m) 3 5) := by
  induction j with
  | zero =>
    intro M z _
    have huniq : Finset.univ.filter (fun b : Fin M → Bool => uCount b = 0) = {fun _ => false} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h0
        ext i
        by_contra hne
        have ht : b i = true := by cases hb : b i <;> simp_all
        have hpos : 0 < uCount b := Finset.card_pos.mpr ⟨i, by simp [ht]⟩
        omega
      · rintro rfl
        simp [uCount]
    rw [huniq, Finset.sum_singleton, prodAE_const_false, pow_zero, one_mul, Nat.sub_zero]
    simp only [compSum]
    rw [Finset.sum_eq_single M]
    · simp
    · intro m hm hne
      simp only [Finset.mem_range] at hm
      have : M - m ≠ 0 := by omega
      simp [this]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self M))).elim
  | succ j ih =>
    intro M z hjM
    -- Partition by first index m where b m = true; m ranges in 0..M-(j+1)
    let S := Finset.univ.filter (fun b : Fin M → Bool => uCount b = j + 1)
    let firstT (b : Fin M → Bool) : ℕ :=
      if h : ∃ i : Fin M, b i = true then
        (Finset.univ.filter (fun i : Fin M => b i = true)).min'
          (Finset.nonempty_iff_ne_empty.mpr (by
            intro hemp
            obtain ⟨i, hi⟩ := h
            have : i ∈ (∅ : Finset (Fin M)) := by rw [← hemp]; simp [hi]
            simp at this)) |>.val
      else M
    have hfirst_lt : ∀ b ∈ S, firstT b < M - j := by
      intro b hb
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hne : (Finset.univ.filter (fun i : Fin M => b i = true)).Nonempty :=
        Finset.card_pos.mp (by rw [← uCount]; omega)
      have hex : ∃ i : Fin M, b i = true := by
        obtain ⟨i, hi⟩ := hne; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      simp only [firstT, dif_pos hex]
      let i0 := (Finset.univ.filter (fun i : Fin M => b i = true)).min' hne
      have hsub : Finset.univ.filter (fun i : Fin M => b i = true) ⊆
          Finset.univ.filter (fun i : Fin M => i0.val ≤ i.val) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.min'_le _ i hi
      have hcard_le := Finset.card_le_card hsub
      have hcard_ge : (Finset.univ.filter (fun i : Fin M => i0.val ≤ i.val)).card = M - i0.val := by
        rw [← Finset.card_range (M - i0.val)]
        refine Finset.card_bij (fun (i : Fin M) _ => i.val - i0.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact Fin.ext (by omega)
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          refine ⟨⟨i0.val + t, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i0.val ≤ i0.val + t; omega⟩,
            by dsimp only; omega⟩
      have hle : j + 1 ≤ M - i0.val := by
        rw [← hcard_ge, ← hb]; exact hcard_le
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := firstT) (t := Finset.range (M - j))
      (fun b hb => Finset.mem_range.mpr (hfirst_lt b hb))]
    rw [compSum]
    rw [show M - (j + 1) + 1 = M - j by omega]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hm_lt : m < M - j := Finset.mem_range.mp hm
    let M' := M - (m + 1)
    have hM' : j ≤ M' := by omega
    have hsplit : M = m + (1 + M') := by omega
    have hsub_eq : M - (j + 1) - m = M' - j := by omega
    rw [hsub_eq]
    have hrhs : z ^ (j + 1) * ((matA z ^ m) 3 5 *
        compSum (j + 1) (M' - j) (fun r => (matA z ^ r) 3 5)) =
        ∑ b' ∈ Finset.univ.filter (fun b' : Fin M' → Bool => uCount b' = j),
          ((matA z ^ m) 3 5 * z * prodAE b' z 3 5) := by
      rw [← Finset.mul_sum, ih M' z hM']
      ring
    rw [hrhs]
    refine Finset.sum_bij
      (fun b _ => fun i : Fin M' => b ⟨m + 1 + i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hb ⊢
      obtain ⟨hu, hft⟩ := hb
      have hne : (Finset.univ.filter (fun i : Fin M => b i = true)).Nonempty :=
        Finset.card_pos.mp (by rw [← uCount]; omega)
      have hex : ∃ i : Fin M, b i = true := by
        obtain ⟨i, hi⟩ := hne; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      simp only [firstT, dif_pos hex] at hft
      let i0 := (Finset.univ.filter (fun i : Fin M => b i = true)).min' hne
      have hi0_val : i0.val = m := hft
      have hi0_true : b i0 = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hbm : b ⟨m, by omega⟩ = true := by
        have hm_eq : (⟨m, by omega⟩ : Fin M) = i0 := Fin.ext hi0_val.symm
        rw [hm_eq]; exact hi0_true
      have hbelow : ∀ i : Fin M, i.val < m → b i = false := by
        intro i hi
        by_contra hnt
        have ht : b i = true := by cases hb' : b i <;> simp_all
        have hle := Finset.min'_le (Finset.univ.filter (fun i : Fin M => b i = true)) i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        change i0.val ≤ i.val at hle
        omega
      have hcard : uCount (fun i : Fin M' => b ⟨m + 1 + i.val, by omega⟩) + 1 = uCount b := by
        unfold uCount
        have hpart : Finset.univ.filter (fun i : Fin M => b i = true) =
            insert ⟨m, by omega⟩
              ((Finset.univ.filter (fun i : Fin M' => b ⟨m + 1 + i.val, by omega⟩ = true)).image
                (fun i : Fin M' => (⟨m + 1 + i.val, by omega⟩ : Fin M))) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, Fin.ext_iff]
          constructor
          · intro hbi
            by_cases hm_eq : i.val = m
            · exact Or.inl hm_eq
            · have hgt : m < i.val := by
                by_contra hle
                have hlt : i.val < m := by omega
                have := hbelow i hlt
                simp [this] at hbi
              refine Or.inr ⟨⟨i.val - (m + 1), by omega⟩, ?_, by dsimp only; omega⟩
              have hi_eq : (⟨m + 1 + (⟨i.val - (m + 1), by omega⟩ : Fin M').val, by omega⟩ : Fin M) = i :=
                Fin.ext (by dsimp only; omega)
              rw [hi_eq]; exact hbi
          · rintro (heq | ⟨i', hi', heq⟩)
            · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext heq
              rw [hi_eq]; exact hbm
            · have hi_eq : i = ⟨m + 1 + i'.val, by omega⟩ := Fin.ext heq.symm
              rw [hi_eq]; exact hi'
        have hnotmem : (⟨m, by omega⟩ : Fin M) ∉
            (Finset.univ.filter (fun i : Fin M' => b ⟨m + 1 + i.val, by omega⟩ = true)).image
              (fun i : Fin M' => (⟨m + 1 + i.val, by omega⟩ : Fin M)) := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          intro i' _ heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        have hinj : Function.Injective (fun i : Fin M' => (⟨m + 1 + i.val, by omega⟩ : Fin M)) := by
          intro i₁ i₂ heq
          have := congrArg Fin.val heq
          dsimp only at this
          exact Fin.ext (by omega)
        rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj]
      omega
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hb₁ hb₂
      have hspec : ∀ b, uCount b = j + 1 → firstT b = m →
          b ⟨m, by omega⟩ = true ∧ ∀ i : Fin M, i.val < m → b i = false := by
        intro b hu hft
        have hne : (Finset.univ.filter (fun i : Fin M => b i = true)).Nonempty :=
          Finset.card_pos.mp (by rw [← uCount]; omega)
        have hex : ∃ i : Fin M, b i = true := by
          obtain ⟨i, hi⟩ := hne; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        simp only [firstT, dif_pos hex] at hft
        let i0 := (Finset.univ.filter (fun i : Fin M => b i = true)).min' hne
        have hi0_true : b i0 = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        refine ⟨by
          have hm_eq : (⟨m, by omega⟩ : Fin M) = i0 := Fin.ext hft.symm
          rw [hm_eq]; exact hi0_true, fun i hi => ?_⟩
        by_contra hnt
        have ht : b i = true := by cases hb' : b i <;> simp_all
        have hle := Finset.min'_le (Finset.univ.filter (fun i : Fin M => b i = true)) i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        change i0.val ≤ i.val at hle
        omega
      have hs1 := hspec b₁ hb₁.1 hb₁.2
      have hs2 := hspec b₂ hb₂.1 hb₂.2
      ext i
      by_cases hlt : i.val < m
      · rw [hs1.2 i hlt, hs2.2 i hlt]
      · by_cases heqm : i.val = m
        · have hi : i = ⟨m, by omega⟩ := Fin.ext heqm
          rw [hi, hs1.1, hs2.1]
        · have hgt : m + 1 ≤ i.val := by omega
          have hi : i = ⟨m + 1 + (i.val - (m + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi]
          exact congrFun heq ⟨i.val - (m + 1), by omega⟩
    · intro b' hb'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
      let b : Fin M → Bool := fun i =>
        if h1 : i.val < m then false
        else if h2 : i.val = m then true
        else b' ⟨i.val - (m + 1), by omega⟩
      have hbm : b ⟨m, by omega⟩ = true := by simp [b]
      have hbelow : ∀ i : Fin M, i.val < m → b i = false := fun i hi => by simp [b, hi]
      have htail : ∀ i : Fin M', b ⟨m + 1 + i.val, by omega⟩ = b' i := by
        intro i
        have h1 : ¬(m + 1 + i.val < m) := by omega
        have h2 : ¬(m + 1 + i.val = m) := by omega
        simp only [b, h1, h2, dite_false]
        congr 1; apply Fin.ext; simp
      have hft : firstT b = m := by
        have hex : ∃ i : Fin M, b i = true := ⟨⟨m, by omega⟩, hbm⟩
        simp only [firstT, dif_pos hex]
        let S' := Finset.univ.filter (fun i : Fin M => b i = true)
        have hne' : S'.Nonempty := ⟨⟨m, by omega⟩, by simp [S', hbm]⟩
        apply le_antisymm
        · exact Finset.min'_le S' ⟨m, by omega⟩ (by simp [S', hbm])
        · by_contra hlt
          let i0 : Fin M := S'.min' hne'
          have hmem : i0 ∈ S' := Finset.min'_mem S' hne'
          have hbt : b i0 = true := (Finset.mem_filter.mp hmem).2
          have hlt' : i0.val < m := by
            change ¬m ≤ i0.val at hlt
            omega
          have hbf := hbelow i0 hlt'
          simp [hbf] at hbt
      have hu : uCount b = j + 1 := by
        have hpart : Finset.univ.filter (fun i : Fin M => b i = true) =
            insert ⟨m, by omega⟩
              ((Finset.univ.filter (fun i : Fin M' => b' i = true)).image
                (fun i : Fin M' => (⟨m + 1 + i.val, by omega⟩ : Fin M))) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, Fin.ext_iff]
          constructor
          · intro hbi
            by_cases hm_eq : i.val = m
            · exact Or.inl hm_eq
            · have hiM : i.val < M := i.isLt
              have hgt : m < i.val := by
                by_contra hle
                have := hbelow i (by omega)
                simp [this] at hbi
              let idx : Fin M' := ⟨i.val - (m + 1), by omega⟩
              refine Or.inr ⟨idx, ?_, by simp [idx]; omega⟩
              have hi' : i = ⟨m + 1 + idx.val, by omega⟩ := Fin.ext (by simp [idx]; omega)
              rw [hi', htail idx] at hbi
              exact hbi
          · rintro (heq | ⟨i', hbi', heq⟩)
            · have : i = ⟨m, by omega⟩ := Fin.ext heq
              rw [this]; exact hbm
            · have hi' : i = ⟨m + 1 + i'.val, by omega⟩ := Fin.ext heq.symm
              rw [hi', htail i']; exact hbi'
        have hnotmem : (⟨m, by omega⟩ : Fin M) ∉
            (Finset.univ.filter (fun i : Fin M' => b' i = true)).image
              (fun i : Fin M' => (⟨m + 1 + i.val, by omega⟩ : Fin M)) := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          intro i' _ heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        have hinj : Function.Injective (fun i : Fin M' => (⟨m + 1 + i.val, by omega⟩ : Fin M)) := by
          intro i₁ i₂ heq
          have := congrArg Fin.val heq
          dsimp only at this
          exact Fin.ext (by omega)
        unfold uCount
        rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj]
        unfold uCount at hb'; omega
      refine ⟨b, ?_, ?_⟩
      · simp [S, hu, hft]
      · ext i; exact htail i
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hb
      obtain ⟨hu, hft⟩ := hb
      have hne : (Finset.univ.filter (fun i : Fin M => b i = true)).Nonempty :=
        Finset.card_pos.mp (by rw [← uCount]; omega)
      have hex : ∃ i : Fin M, b i = true := by
        obtain ⟨i, hi⟩ := hne; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      simp only [firstT, dif_pos hex] at hft
      let i0 := (Finset.univ.filter (fun i : Fin M => b i = true)).min' hne
      have hi0_true : b i0 = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hi0_eq : (⟨m, by omega⟩ : Fin M) = i0 := Fin.ext hft.symm
      have hbm : b ⟨m, by omega⟩ = true := by rw [hi0_eq]; exact hi0_true
      have hbelow : ∀ i : Fin M, i.val < m → b i = false := by
        intro i hi
        by_contra hnt
        have ht : b i = true := by cases hb' : b i <;> simp_all
        have hle := Finset.min'_le (Finset.univ.filter (fun i : Fin M => b i = true)) i (by simp [ht])
        change i0.val ≤ i.val at hle
        omega
      let b1 : Fin (m + (1 + M')) → Bool := fun i => b (i.cast hsplit.symm)
      have heq1 : prodAE b z = prodAE b1 z := (prodAE_cast hsplit.symm b z).symm
      have hpref : (fun i : Fin m => b1 ⟨i.val, by omega⟩) = fun _ => false := by
        ext i; exact hbelow ⟨i.val, by omega⟩ i.isLt
      have hsuf : prodAE (fun j : Fin (1 + M') => b1 ⟨m + j.val, by omega⟩) z =
          matE z * prodAE (fun i : Fin M' => b ⟨m + 1 + i.val, by omega⟩) z := by
        have h1 : 1 + M' = M' + 1 := Nat.add_comm 1 M'
        let b2 : Fin (M' + 1) → Bool := fun j => b1 ⟨m + j.val, by omega⟩
        have heq2 : prodAE (fun j : Fin (1 + M') => b1 ⟨m + j.val, by omega⟩) z = prodAE b2 z := by
          have h := prodAE_cast h1 b2 z
          have hfn : (fun j : Fin (1 + M') => b2 (j.cast h1)) =
              (fun j : Fin (1 + M') => b1 ⟨m + j.val, by omega⟩) := by
            ext j; simp [b2]
          rwa [hfn] at h
        rw [heq2]
        simp only [prodAE]
        have hb20 : b2 0 = true := by simpa [b2, b1] using hbm
        rw [hb20, if_pos rfl]
        congr 1
        congr 1
        ext i; simp [b2, b1, Nat.add_assoc, Nat.add_comm 1 i.val]
      rw [heq1, prodAE_append b1, hpref, prodAE_const_false, hsuf, ← Matrix.mul_assoc,
        mul_matE_mul_entry]

def S0 (L : ℕ) (z : ℂ) : ℂ := Matrix.trace (matA z ^ L)

noncomputable def S (k L : ℕ) (z : ℂ) : ℂ :=
  if k = 0 then S0 L z
  else if k ≤ L then ((L : ℂ) / (k : ℂ)) * z ^ k * compSum k (L - k) (fun m => (matA z ^ m) 3 5)
  else 0

lemma sum_trace_prodAE_eq_S {L : ℕ} [NeZero L] (k : ℕ) (z : ℂ) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool => uCount b = k), Matrix.trace (prodAE b z) =
      S k L z := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [S, ite_true, S0]
    have huniq : Finset.univ.filter (fun b : Fin L → Bool => uCount b = 0) = {fun _ => false} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h0; ext i; by_contra hne
        have ht : b i = true := by cases hb : b i <;> simp_all
        have hpos : 0 < uCount b := Finset.card_pos.mpr ⟨i, by simp [ht]⟩
        omega
      · rintro rfl; simp [uCount]
    rw [huniq, Finset.sum_singleton, prodAE_const_false]
  · by_cases hkL : k ≤ L
    · simp only [S, hk0, hkL, ite_false, ite_true]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      apply mul_left_cancel₀ hk_ne
      have hrhs : (k : ℂ) * (((L : ℂ) / (k : ℂ)) * z ^ k *
          compSum k (L - k) (fun m => (matA z ^ m) 3 5)) =
          (L : ℂ) * (z ^ k * compSum k (L - k) (fun m => (matA z ^ m) 3 5)) := by
        field_simp [hk_ne]
      rw [hrhs]
      -- Double counting: k * ∑_{uCount b = k} tr(prodAE b) = ∑_{r : Fin L} ∑_{uCount b = k ∧ b r = true} tr(prodAE b)
      have hdouble :
          (k : ℂ) * ∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool => uCount b = k),
            Matrix.trace (prodAE b z) =
          ∑ r : Fin L, ∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool => uCount b = k ∧ b r = true),
            Matrix.trace (prodAE b z) := by
        rw [Finset.mul_sum]
        have h1 : ∀ b ∈ Finset.univ.filter (fun b : Fin L → Bool => uCount b = k),
            (k : ℂ) * Matrix.trace (prodAE b z) =
            ∑ r : Fin L, (if b r = true then Matrix.trace (prodAE b z) else 0) := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          unfold uCount at hb
          rw [hb]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [← Finset.sum_filter]
        congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdouble]
      have hrot_eq : ∀ r : Fin L,
          ∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool => uCount b = k ∧ b r = true),
            Matrix.trace (prodAE b z) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool => uCount b = k ∧ b 0 = true),
            Matrix.trace (prodAE b z) := by
        intro r
        refine Finset.sum_bij (fun b _ => rot r b) ?_ ?_ ?_ ?_
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact ⟨by rw [uCount_rot]; exact hb.1, by simp [rot, hb.2]⟩
        · intro b₁ _ b₂ _ heq
          have := congrArg (rot (-r)) heq
          simpa [rot_rot, rot_zero] using this
        · intro b' hb'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
          refine ⟨rot (-r) b', ?_, by rw [rot_rot, add_neg_cancel, rot_zero]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [uCount_rot]; exact hb'.1, by simp [rot, hb'.2]⟩
        · intro b _; exact (trace_prodAE_rot r b z).symm
      simp_rw [hrot_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      -- Now evaluate ∑_{uCount b = k ∧ b 0 = true} trace (prodAE b z)
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hjM : j ≤ M := by omega
      have hsub : (M + 1) - (j + 1) = M - j := by omega
      rw [hsub]
      have hbij :
          ∑ b ∈ Finset.univ.filter (fun b : Fin (M + 1) → Bool => uCount b = j + 1 ∧ b 0 = true),
            Matrix.trace (prodAE b z) =
          ∑ b' ∈ Finset.univ.filter (fun b' : Fin M → Bool => uCount b' = j),
            (z * prodAE b' z 3 5) := by
        refine Finset.sum_bij (fun b _ => fun i : Fin M => b i.succ) ?_ ?_ ?_ ?_
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          have := uCount_succ b
          simp [hb.2] at this
          omega
        · intro b₁ hb₁ b₂ hb₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
          ext i
          refine Fin.cases ?_ ?_ i
          · rw [hb₁.2, hb₂.2]
          · intro j'; exact congrFun heq j'
        · intro b' hb'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
          refine ⟨Fin.cons true b', ?_, by ext i; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
          refine ⟨?_, trivial⟩
          rw [uCount_succ]
          simp [hb']
          omega
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp only [prodAE, hb.2, ite_true, trace_matE_mul]
      rw [hbij, ← Finset.mul_sum, sum_prodAE_entry_35 j M z hjM]
      rw [Nat.succ_eq_add_one, pow_succ']
      ring
    · simp only [S, hk0, hkL, ite_false]
      apply Finset.sum_eq_zero
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hle : uCount b ≤ L := by
        unfold uCount
        calc (Finset.univ.filter (fun i : Fin L => b i = true)).card
            ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = L := by simp
      omega

lemma trace_matM_pow_eq_sum_S {L : ℕ} [NeZero L] (z u : ℂ) :
    Matrix.trace (matM z u ^ L) = ∑ k ∈ Finset.range (L + 1), S k L z * u ^ k := by
  rw [matM_pow_eq_sum_prodAE, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := uCount) (t := Finset.range (L + 1))]
  · refine Finset.sum_congr rfl ?_
    intro k _
    have h1 : ∑ x ∈ Finset.univ.filter (fun b : Fin L → Bool => uCount b = k),
        u ^ uCount x * Matrix.trace (prodAE x z) =
        (∑ x ∈ Finset.univ.filter (fun b : Fin L → Bool => uCount b = k),
          Matrix.trace (prodAE x z)) * u ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx, mul_comm]
    rw [h1, sum_trace_prodAE_eq_S]
  · intro b _
    rw [Finset.mem_range]
    have hle : uCount b ≤ L := by
      unfold uCount
      calc (Finset.univ.filter (fun i : Fin L => b i = true)).card
          ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = L := by simp
    omega

lemma S_eq_sum_words {L : ℕ} [NeZero L] (hL : 6 ≤ L) (k : ℕ) (z : ℂ) :
    S k L z = ∑ w ∈ Finset.univ.filter (fun w : Fin L → Bool => cycOcc w = k), z ^ uCount w := by
  let c1 : ℕ → ℂ := fun j => S j L z
  let c2 : ℕ → ℂ := fun j =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin L → Bool => cycOcc w = j), z ^ uCount w
  have heval : ∀ u : ℂ,
      Polynomial.eval u (∑ j ∈ Finset.range (L + 1), Polynomial.C (c1 j) * Polynomial.X ^ j) =
      Polynomial.eval u (∑ j ∈ Finset.range (L + 1), Polynomial.C (c2 j) * Polynomial.X ^ j) := by
    intro u
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, c1, c2]
    rw [← trace_matM_pow_eq_sum_S, trace_matM_pow_eq hL]
    rw [← Finset.sum_fiberwise_of_maps_to (g := cycOcc) (t := Finset.range (L + 1))]
    · refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hw]
    · intro w _
      rw [Finset.mem_range]
      have hle : cycOcc w ≤ L := by
        unfold cycOcc
        calc (Finset.univ.filter (fun i : Fin L => matchAt w i)).card
            ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = L := by simp
      omega
  have hpoly : (∑ j ∈ Finset.range (L + 1), Polynomial.C (c1 j) * Polynomial.X ^ j) =
      (∑ j ∈ Finset.range (L + 1), Polynomial.C (c2 j) * Polynomial.X ^ j) :=
    Polynomial.funext heval
  have hcoeff := congrArg (fun p => p.coeff k) hpoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  by_cases hk : k ≤ L
  · have hmem : k ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at hcoeff
    · simpa [c1, c2] using hcoeff
    · intro j _ hj; simp [hj.symm]
    · intro h; exact (h hmem).elim
    · intro j _ hj; simp [hj.symm]
    · intro h; exact (h hmem).elim
  · have hS0 : S k L z = 0 := by
      have hk0 : k ≠ 0 := by omega
      simp [S, hk0, hk]
    rw [hS0]
    symm
    apply Finset.sum_eq_zero
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hle : cycOcc w ≤ L := by
      unfold cycOcc
      calc (Finset.univ.filter (fun i : Fin L => matchAt w i)).card
          ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = L := by simp
    omega

lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast
    ring
  · have hmC : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) / ((m : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have := (h1.const_mul (m : ℂ)).mul_const Complex.I
        simpa [mul_one] using this
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) * ((m : ℂ) * Complex.I)) θ := h2.cexp
      have h4 := h3.div_const ((m : ℂ) * Complex.I)
      simpa [F, mul_div_cancel_right₀ _ hmC] using h4
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have hexp_eq : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (m : ℂ) * (Real.pi : ℂ) * Complex.I =
          (m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self]

theorem fourier_extract_T {n k : ℕ} (hn : 3 ≤ n) {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    (((2 * n + 1) * T n k : ℕ) : ℂ) =
      ((z₀ : ℂ) ^ n)⁻¹ * (2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) *
            S k (2 * n + 1) ((z₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hL6 : 6 ≤ 2 * n + 1 := by omega
  have hS : ∀ θ : ℝ,
      Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) *
        S k (2 * n + 1) ((z₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (2 * n + 1) → Bool => cycOcc w = k),
        (z₀ : ℂ) ^ uCount w *
          Complex.exp (((uCount w : ℤ) - (n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [S_eq_sum_words hL6, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [mul_pow, ← Complex.exp_nat_mul]
    have : Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) *
        ((z₀ : ℂ) ^ uCount w * Complex.exp ((uCount w : ℂ) * ((θ : ℂ) * Complex.I))) =
        (z₀ : ℂ) ^ uCount w *
          (Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((uCount w : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
    rw [this, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hS]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ w ∈ Finset.univ.filter (fun w : Fin (2 * n + 1) → Bool => cycOcc w = k),
        ∫ θ in (-Real.pi)..Real.pi, (z₀ : ℂ) ^ uCount w *
          Complex.exp (((uCount w : ℤ) - (n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        if uCount w = n then (z₀ : ℂ) ^ n * (2 * (Real.pi : ℂ)) else 0 := by
      intro w _
      rw [intervalIntegral.integral_const_mul]
      have hint := integral_exp_int_mul_I ((uCount w : ℤ) - (n : ℤ))
      have hcast : (((uCount w : ℤ) - (n : ℤ) : ℤ) : ℂ) = ((uCount w : ℤ) : ℂ) - ((n : ℤ) : ℂ) := by
        push_cast; rfl
      rw [hcast] at hint
      rw [hint]
      split_ifs with h1 h2 h2
      · rw [h2]
      · omega
      · omega
      · simp
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter, Finset.filter_filter]
    have hfilt : Finset.univ.filter (fun w : Fin (2 * n + 1) → Bool => cycOcc w = k ∧ uCount w = n) =
        Finset.univ.filter (fun w : Fin (2 * n + 1) → Bool => uCount w = n ∧ cycOcc w = k) := by
      ext w; simp [and_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← cycle_lemma_count hn]
    have hz_ne : (z₀ : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hz₀)
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hz_ne, hpi_ne]
  · intro w _
    apply Continuous.intervalIntegrable
    fun_prop

/-! ### Section 2: Octic Root, Saddle-Point Algebra, Eigenvectors, Projector, and Certified Interval Bounds -/

def octic (d : ℝ) : ℝ :=
  d ^ 8 - 2 * d ^ 7 - 10 * d ^ 6 + 12 * d ^ 5 - 5 * d ^ 4 - 2 * d ^ 3 - 5 * d ^ 2 - 8 * d - 3

def charP (z lam : ℂ) : ℂ :=
  lam ^ 6 - (z + 1) * lam ^ 5 + z ^ 2 * lam ^ 3 - (z ^ 3 + z ^ 2) * lam ^ 2 + z ^ 3 * lam - z ^ 3

def charPz (z lam : ℂ) : ℂ :=
  -lam ^ 5 + 2 * z * lam ^ 3 - (3 * z ^ 2 + 2 * z) * lam ^ 2 + 3 * z ^ 2 * lam - 3 * z ^ 2

def charPl (z lam : ℂ) : ℂ :=
  6 * lam ^ 5 - 5 * (z + 1) * lam ^ 4 + 3 * z ^ 2 * lam ^ 2 - 2 * (z ^ 3 + z ^ 2) * lam + z ^ 3

def charPll (z lam : ℂ) : ℂ :=
  30 * lam ^ 4 - 20 * (z + 1) * lam ^ 3 + 6 * z ^ 2 * lam - 2 * (z ^ 3 + z ^ 2)

def charPlz (z lam : ℂ) : ℂ :=
  -5 * lam ^ 4 + 6 * z * lam ^ 2 - 2 * (3 * z ^ 2 + 2 * z) * lam + 3 * z ^ 2

def charPzz (z lam : ℂ) : ℂ :=
  2 * lam ^ 3 - (6 * z + 2) * lam ^ 2 + 6 * z * lam - 6 * z

def charPr (z lam : ℝ) : ℝ :=
  lam ^ 6 - (z + 1) * lam ^ 5 + z ^ 2 * lam ^ 3 - (z ^ 3 + z ^ 2) * lam ^ 2 + z ^ 3 * lam - z ^ 3

def charPzr (z lam : ℝ) : ℝ :=
  -lam ^ 5 + 2 * z * lam ^ 3 - (3 * z ^ 2 + 2 * z) * lam ^ 2 + 3 * z ^ 2 * lam - 3 * z ^ 2

def charPlr (z lam : ℝ) : ℝ :=
  6 * lam ^ 5 - 5 * (z + 1) * lam ^ 4 + 3 * z ^ 2 * lam ^ 2 - 2 * (z ^ 3 + z ^ 2) * lam + z ^ 3

def charPllr (z lam : ℝ) : ℝ :=
  30 * lam ^ 4 - 20 * (z + 1) * lam ^ 3 + 6 * z ^ 2 * lam - 2 * (z ^ 3 + z ^ 2)

def charPlzr (z lam : ℝ) : ℝ :=
  -5 * lam ^ 4 + 6 * z * lam ^ 2 - 2 * (3 * z ^ 2 + 2 * z) * lam + 3 * z ^ 2

def charPzzr (z lam : ℝ) : ℝ :=
  2 * lam ^ 3 - (6 * z + 2) * lam ^ 2 + 6 * z * lam - 6 * z

lemma charP_ofReal (z lam : ℝ) : charP (z : ℂ) (lam : ℂ) = (charPr z lam : ℂ) := by
  simp [charP, charPr]

lemma charPz_ofReal (z lam : ℝ) : charPz (z : ℂ) (lam : ℂ) = (charPzr z lam : ℂ) := by
  simp [charPz, charPzr]

lemma charPl_ofReal (z lam : ℝ) : charPl (z : ℂ) (lam : ℂ) = (charPlr z lam : ℂ) := by
  simp [charPl, charPlr]

lemma charPll_ofReal (z lam : ℝ) : charPll (z : ℂ) (lam : ℂ) = (charPllr z lam : ℂ) := by
  simp [charPll, charPllr]

lemma charPlz_ofReal (z lam : ℝ) : charPlz (z : ℂ) (lam : ℂ) = (charPlzr z lam : ℂ) := by
  simp [charPlz, charPlzr]

lemma charPzz_ofReal (z lam : ℝ) : charPzz (z : ℂ) (lam : ℂ) = (charPzzr z lam : ℂ) := by
  simp [charPzz, charPzzr]

lemma exists_octic_root :
    ∃ d : ℝ, (3882159 : ℝ) / 1000000 ≤ d ∧ d ≤ (3882160 : ℝ) / 1000000 ∧ octic d = 0 := by
  have hlo : octic ((3882159 : ℝ) / 1000000) ≤ 0 := by
    unfold octic; norm_num
  have hhi : 0 ≤ octic ((3882160 : ℝ) / 1000000) := by
    unfold octic; norm_num
  have hcont : ContinuousOn octic (Set.Icc ((3882159 : ℝ) / 1000000) ((3882160 : ℝ) / 1000000)) := by
    unfold octic; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (octic ((3882159 : ℝ) / 1000000)) (octic ((3882160 : ℝ) / 1000000)) :=
    ⟨hlo, hhi⟩
  obtain ⟨d, hd, h0⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  exact ⟨d, hd.1, hd.2, h0⟩

noncomputable def d0 : ℝ := Classical.choose exists_octic_root

lemma d0_lo : (3882159 : ℝ) / 1000000 ≤ d0 := (Classical.choose_spec exists_octic_root).1
lemma d0_hi : d0 ≤ (3882160 : ℝ) / 1000000 := (Classical.choose_spec exists_octic_root).2.1
lemma octic_d0 : octic d0 = 0 := (Classical.choose_spec exists_octic_root).2.2

lemma d0_bounds : 3.88 < d0 ∧ d0 < 3.89 := by
  have h1 := d0_lo
  have h2 := d0_hi
  constructor <;> linarith

noncomputable def lam0Num (d : ℝ) : ℝ := d ^ 5 - d ^ 4 + 7 * d ^ 3 + 2 * d + 1
noncomputable def lam0Den (d : ℝ) : ℝ := 2 * (d ^ 4 + d ^ 3 - d ^ 2 - d - 2)
noncomputable def lam0 : ℝ := lam0Num d0 / lam0Den d0
noncomputable def z0 : ℝ := lam0 ^ 2 / d0
noncomputable def sig2 : ℝ :=
  -((lam0 ^ 2 / 4 * charPllr z0 lam0 + lam0 * z0 * charPlzr z0 lam0 +
    z0 ^ 2 * charPzzr z0 lam0 + z0 * charPzr z0 lam0) / (lam0 * charPlr z0 lam0)) - 1 / 4

/-! #### Certified Fixed-Scale Integer Interval Arithmetic (Scale 10^6) -/

def ivScale : ℤ := 1000000

def ivMem (a : ℤ × ℤ) (x : ℝ) : Prop :=
  (a.1 : ℝ) / (ivScale : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ) / (ivScale : ℝ)

def ivInt (n : ℤ) : ℤ × ℤ := (n * ivScale, n * ivScale)
def ivAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)

def ivFdiv (a b : ℤ) : ℤ := a / b
def ivCdiv (a b : ℤ) : ℤ := (a + b - 1) / b

def ivMin4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
def ivMax4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)

def ivMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (ivFdiv (ivMin4 p1 p2 p3 p4) ivScale, ivCdiv (ivMax4 p1 p2 p3 p4) ivScale)

def ivDiv (a b : ℤ × ℤ) : ℤ × ℤ :=
  (min (ivFdiv (a.1 * ivScale) b.2) (ivFdiv (a.1 * ivScale) b.1),
   max (ivCdiv (a.2 * ivScale) b.2) (ivCdiv (a.2 * ivScale) b.1))

def ivSmul (c : ℤ) (a : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

def ivPow (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => ivInt 1
  | k + 1 => ivMul (ivPow a k) a

def ivAbsHi (a : ℤ × ℤ) : ℤ := max (-a.1) a.2

lemma ivFdiv_le (a b : ℤ) (hb : 0 < b) : ((ivFdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h : ivFdiv a b * b ≤ a := by
    unfold ivFdiv
    have h1 := Int.mul_ediv_add_emod a b
    have h2 := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  exact_mod_cast h

lemma le_ivCdiv (a b : ℤ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((ivCdiv a b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have h : a ≤ ivCdiv a b * b := by
    unfold ivCdiv
    have h1 := Int.mul_ediv_add_emod (a + b - 1) b
    have h2 := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  exact_mod_cast h

lemma ivMem_int (n : ℤ) : ivMem (ivInt n) (n : ℝ) := by
  unfold ivMem ivInt ivScale
  push_cast
  constructor <;> linarith

lemma ivMem_add {a b : ℤ × ℤ} {x y : ℝ} (hx : ivMem a x) (hy : ivMem b y) :
    ivMem (ivAdd a b) (x + y) := by
  unfold ivMem ivAdd at *
  push_cast
  have hS : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
  constructor <;> (rw [add_div]; linarith)

lemma ivMem_sub {a b : ℤ × ℤ} {x y : ℝ} (hx : ivMem a x) (hy : ivMem b y) :
    ivMem (ivSub a b) (x - y) := by
  unfold ivMem ivSub at *
  push_cast
  constructor <;> (rw [sub_div]; linarith)

lemma ivMem_smul (c : ℤ) {a : ℤ × ℤ} {x : ℝ} (hx : ivMem a x) :
    ivMem (ivSmul c a) ((c : ℝ) * x) := by
  unfold ivMem ivSmul at *
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hcR, mul_le_mul_of_nonneg_left hx.2 hcR⟩
  · have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast (show c ≤ 0 by omega)
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hcR, mul_le_mul_of_nonpos_left hx.1 hcR⟩

lemma ivMem_mul {a b : ℤ × ℤ} {x y : ℝ} (hx : ivMem a x) (hy : ivMem b y) :
    ivMem (ivMul a b) (x * y) := by
  unfold ivMem ivMul at *
  have hS : (0 : ℤ) < ivScale := by decide
  have hSR : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
  have hlo1 : (a.1 : ℝ) ≤ (ivScale : ℝ) * x := by linarith [(div_le_iff₀ hSR).mp hx.1]
  have hhi1 : (ivScale : ℝ) * x ≤ (a.2 : ℝ) := by linarith [(le_div_iff₀ hSR).mp hx.2]
  have hlo2 : (b.1 : ℝ) ≤ (ivScale : ℝ) * y := by linarith [(div_le_iff₀ hSR).mp hy.1]
  have hhi2 : (ivScale : ℝ) * y ≤ (b.2 : ℝ) := by linarith [(le_div_iff₀ hSR).mp hy.2]
  have hmin : ((ivMin4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℤ) : ℝ) ≤
      ((ivScale : ℝ) * x) * ((ivScale : ℝ) * y) := by
    have h1 : (ivMin4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℝ) ≤ (a.1 : ℝ) * (b.1 : ℝ) := by
      exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : (ivMin4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℝ) ≤ (a.1 : ℝ) * (b.2 : ℝ) := by
      exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
    have h3 : (ivMin4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℝ) ≤ (a.2 : ℝ) * (b.1 : ℝ) := by
      exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
    have h4 : (ivMin4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℝ) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
      exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
    rcases le_total 0 ((ivScale : ℝ) * y) with hy0 | hy0 <;>
    rcases le_total 0 (a.1 : ℝ) with ha1 | ha1 <;>
    rcases le_total 0 (a.2 : ℝ) with ha2 | ha2 <;> nlinarith
  have hmax : ((ivScale : ℝ) * x) * ((ivScale : ℝ) * y) ≤
      ((ivMax4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℤ) : ℝ) := by
    have h1 : (a.1 : ℝ) * (b.1 : ℝ) ≤ (ivMax4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (a.1 : ℝ) * (b.2 : ℝ) ≤ (ivMax4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (a.2 : ℝ) * (b.1 : ℝ) ≤ (ivMax4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have h4 : (a.2 : ℝ) * (b.2 : ℝ) ≤ (ivMax4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    rcases le_total 0 ((ivScale : ℝ) * y) with hy0 | hy0 <;>
    rcases le_total 0 (a.1 : ℝ) with ha1 | ha1 <;>
    rcases le_total 0 (a.2 : ℝ) with ha2 | ha2 <;> nlinarith
  constructor
  · have hf := ivFdiv_le (ivMin4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2)) ivScale hS
    rw [div_le_iff₀ hSR]
    have h1 : ((ivMin4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℤ) : ℝ) / (ivScale : ℝ) ≤
        x * y * (ivScale : ℝ) := by
      rw [div_le_iff₀ hSR]; nlinarith
    linarith
  · have hc := le_ivCdiv (ivMax4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2)) ivScale hS
    rw [le_div_iff₀ hSR]
    have h1 : x * y * (ivScale : ℝ) ≤
        ((ivMax4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : ℤ) : ℝ) / (ivScale : ℝ) := by
      rw [le_div_iff₀ hSR]; nlinarith
    linarith

lemma ivMem_div {a b : ℤ × ℤ} {x y : ℝ} (hx : ivMem a x) (hy : ivMem b y) (hb : 0 < b.1) :
    ivMem (ivDiv a b) (x / y) := by
  unfold ivMem ivDiv at *
  have hSR : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
  have hb1 : (0 : ℝ) < (b.1 : ℝ) := Int.cast_pos.mpr hb
  have hb1le : b.1 ≤ b.2 := by
    have : (b.1 : ℝ) / (ivScale : ℝ) ≤ (b.2 : ℝ) / (ivScale : ℝ) := le_trans hy.1 hy.2
    have : (b.1 : ℝ) ≤ (b.2 : ℝ) := (div_le_div_iff_of_pos_right hSR).mp this
    exact_mod_cast this
  have hb2Z : 0 < b.2 := lt_of_lt_of_le hb hb1le
  have hb2 : (0 : ℝ) < (b.2 : ℝ) := Int.cast_pos.mpr hb2Z
  have hypos : 0 < y := lt_of_lt_of_le (div_pos hb1 hSR) hy.1
  have hlo_y : (b.1 : ℝ) ≤ (ivScale : ℝ) * y := by linarith [(div_le_iff₀ hSR).mp hy.1]
  have hhi_y : (ivScale : ℝ) * y ≤ (b.2 : ℝ) := by linarith [(le_div_iff₀ hSR).mp hy.2]
  have hlo_x : (a.1 : ℝ) ≤ (ivScale : ℝ) * x := by linarith [(div_le_iff₀ hSR).mp hx.1]
  have hhi_x : (ivScale : ℝ) * x ≤ (a.2 : ℝ) := by linarith [(le_div_iff₀ hSR).mp hx.2]
  constructor
  · rw [div_le_iff₀ hSR]
    have h1 := ivFdiv_le (a.1 * ivScale) b.2 hb2Z
    have h2 := ivFdiv_le (a.1 * ivScale) b.1 hb
    have hmin1 : ((min (ivFdiv (a.1 * ivScale) b.2) (ivFdiv (a.1 * ivScale) b.1) : ℤ) : ℝ) ≤
        ((ivFdiv (a.1 * ivScale) b.2 : ℤ) : ℝ) := by exact_mod_cast min_le_left _ _
    have hmin2 : ((min (ivFdiv (a.1 * ivScale) b.2) (ivFdiv (a.1 * ivScale) b.1) : ℤ) : ℝ) ≤
        ((ivFdiv (a.1 * ivScale) b.1 : ℤ) : ℝ) := by exact_mod_cast min_le_right _ _
    push_cast at h1 h2
    rcases le_total 0 (a.1 : ℝ) with ha | ha
    · have h3 : (a.1 : ℝ) * (ivScale : ℝ) / (b.2 : ℝ) ≤ x / y * (ivScale : ℝ) := by
        rw [div_le_iff₀ hb2]
        have : (a.1 : ℝ) * (ivScale : ℝ) ≤ (x / y) * (ivScale : ℝ) * ((ivScale : ℝ) * y) := by
          have hxy : (x / y) * (ivScale : ℝ) * ((ivScale : ℝ) * y) = ((ivScale : ℝ) * x) * (ivScale : ℝ) := by
            field_simp [ne_of_gt hypos]
          rw [hxy]; nlinarith
        have hxy_nn : 0 ≤ x / y * (ivScale : ℝ) := by
          have hx_nn : 0 ≤ x := by nlinarith
          positivity
        nlinarith
      linarith
    · have h3 : (a.1 : ℝ) * (ivScale : ℝ) / (b.1 : ℝ) ≤ x / y * (ivScale : ℝ) := by
        have hposSy : 0 < (ivScale : ℝ) * y := mul_pos hSR hypos
        have hA : (a.1 : ℝ) * (ivScale : ℝ) ≤ (x / y) * (ivScale : ℝ) * ((ivScale : ℝ) * y) := by
          have hxy : (x / y) * (ivScale : ℝ) * ((ivScale : ℝ) * y) = ((ivScale : ℝ) * x) * (ivScale : ℝ) := by
            field_simp [ne_of_gt hypos]
          rw [hxy]; nlinarith
        have hB : (a.1 : ℝ) * (ivScale : ℝ) / (b.1 : ℝ) * ((ivScale : ℝ) * y) ≤ (a.1 : ℝ) * (ivScale : ℝ) := by
          have hnp : (a.1 : ℝ) * (ivScale : ℝ) ≤ 0 := by nlinarith
          have hrat : 1 ≤ ((ivScale : ℝ) * y) / (b.1 : ℝ) := by rw [one_le_div hb1]; exact hlo_y
          have hmul := mul_le_mul_of_nonpos_left hrat hnp
          have heq : (a.1 : ℝ) * (ivScale : ℝ) * ((ivScale : ℝ) * y / (b.1 : ℝ)) =
              (a.1 : ℝ) * (ivScale : ℝ) / (b.1 : ℝ) * ((ivScale : ℝ) * y) := by ring
          linarith
        nlinarith
      linarith
  · rw [le_div_iff₀ hSR]
    have h1 := le_ivCdiv (a.2 * ivScale) b.2 hb2Z
    have h2 := le_ivCdiv (a.2 * ivScale) b.1 hb
    have hmax1 : ((ivCdiv (a.2 * ivScale) b.2 : ℤ) : ℝ) ≤
        ((max (ivCdiv (a.2 * ivScale) b.2) (ivCdiv (a.2 * ivScale) b.1) : ℤ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have hmax2 : ((ivCdiv (a.2 * ivScale) b.1 : ℤ) : ℝ) ≤
        ((max (ivCdiv (a.2 * ivScale) b.2) (ivCdiv (a.2 * ivScale) b.1) : ℤ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    push_cast at h1 h2
    have hposSy : 0 < (ivScale : ℝ) * y := mul_pos hSR hypos
    have hxy_id : (x / y) * (ivScale : ℝ) * ((ivScale : ℝ) * y) = ((ivScale : ℝ) * x) * (ivScale : ℝ) := by
      field_simp [ne_of_gt hypos]
    rcases le_total 0 (a.2 : ℝ) with ha | ha
    · have h3 : x / y * (ivScale : ℝ) ≤ (a.2 : ℝ) * (ivScale : ℝ) / (b.1 : ℝ) := by
        have hrat : 1 ≤ ((ivScale : ℝ) * y) / (b.1 : ℝ) := by rw [one_le_div hb1]; exact hlo_y
        have hnn : 0 ≤ (a.2 : ℝ) * (ivScale : ℝ) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hrat hnn
        have heq : (a.2 : ℝ) * (ivScale : ℝ) * ((ivScale : ℝ) * y / (b.1 : ℝ)) =
            (a.2 : ℝ) * (ivScale : ℝ) / (b.1 : ℝ) * ((ivScale : ℝ) * y) := by ring
        nlinarith
      linarith
    · have h3 : x / y * (ivScale : ℝ) ≤ (a.2 : ℝ) * (ivScale : ℝ) / (b.2 : ℝ) := by
        have hrat : ((ivScale : ℝ) * y) / (b.2 : ℝ) ≤ 1 := by rw [div_le_one hb2]; exact hhi_y
        have hnp : (a.2 : ℝ) * (ivScale : ℝ) ≤ 0 := by nlinarith
        have hmul := mul_le_mul_of_nonpos_left hrat hnp
        have heq : (a.2 : ℝ) * (ivScale : ℝ) * ((ivScale : ℝ) * y / (b.2 : ℝ)) =
            (a.2 : ℝ) * (ivScale : ℝ) / (b.2 : ℝ) * ((ivScale : ℝ) * y) := by ring
        nlinarith
      linarith

lemma ivMem_pow {a : ℤ × ℤ} {x : ℝ} (hx : ivMem a x) (k : ℕ) :
    ivMem (ivPow a k) (x ^ k) := by
  induction k with
  | zero => simpa [ivPow] using ivMem_int 1
  | succ k ih =>
    rw [pow_succ, ivPow]
    exact ivMem_mul ih hx

lemma abs_le_of_ivMem {a : ℤ × ℤ} {x : ℝ} (hx : ivMem a x) :
    |x| ≤ (ivAbsHi a : ℝ) / (ivScale : ℝ) := by
  have hSR : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
  unfold ivAbsHi
  have h1 : (-a.1 : ℝ) ≤ (max (-a.1) a.2 : ℤ) := by exact_mod_cast le_max_left (-a.1) a.2
  have h2 : (a.2 : ℝ) ≤ (max (-a.1) a.2 : ℤ) := by exact_mod_cast le_max_right (-a.1) a.2
  rw [abs_le]
  constructor
  · have : -((max (-a.1) a.2 : ℤ) : ℝ) / (ivScale : ℝ) ≤ (a.1 : ℝ) / (ivScale : ℝ) := by
      rw [div_le_div_iff_of_pos_right hSR]; linarith
    have heq : -(((max (-a.1) a.2 : ℤ) : ℝ) / (ivScale : ℝ)) =
        -((max (-a.1) a.2 : ℤ) : ℝ) / (ivScale : ℝ) := by ring
    linarith [hx.1]
  · have : (a.2 : ℝ) / (ivScale : ℝ) ≤ ((max (-a.1) a.2 : ℤ) : ℝ) / (ivScale : ℝ) := by
      rw [div_le_div_iff_of_pos_right hSR]; exact h2
    linarith [hx.2]

-- Concrete computable interval enclosures for d0, lam0, z0, charP derivatives
def d0_iv : ℤ × ℤ := (3882159, 3882160)
def lam0Num_iv : ℤ × ℤ :=
  ivAdd (ivSub (ivPow d0_iv 5) (ivPow d0_iv 4))
    (ivAdd (ivSmul 7 (ivPow d0_iv 3)) (ivAdd (ivSmul 2 d0_iv) (ivInt 1)))
def lam0Den_iv : ℤ × ℤ :=
  ivSmul 2 (ivSub (ivAdd (ivPow d0_iv 4) (ivPow d0_iv 3))
    (ivAdd (ivPow d0_iv 2) (ivAdd d0_iv (ivInt 2))))
def lam0_iv : ℤ × ℤ := ivDiv lam0Num_iv lam0Den_iv
def z0_iv : ℤ × ℤ := ivDiv (ivPow lam0_iv 2) d0_iv

def lam0_c : ℤ × ℤ := (2026815, 2026822)
def z0_c : ℤ × ℤ := (1058168, 1058177)

lemma lam0_iv_eq : lam0_iv = lam0_c := by decide
lemma z0_iv_eq : z0_iv = z0_c := by decide

def charPl_iv : ℤ × ℤ :=
  ivAdd (ivSub (ivSmul 6 (ivPow lam0_c 5))
      (ivSmul 5 (ivMul (ivAdd z0_c (ivInt 1)) (ivPow lam0_c 4))))
    (ivAdd (ivSub (ivSmul 3 (ivMul (ivPow z0_c 2) (ivPow lam0_c 2)))
        (ivSmul 2 (ivMul (ivAdd (ivPow z0_c 3) (ivPow z0_c 2)) lam0_c)))
      (ivPow z0_c 3))

def charPz_iv : ℤ × ℤ :=
  ivAdd (ivSub (ivSmul (-1) (ivPow lam0_c 5))
      (ivMul (ivAdd (ivSmul 3 (ivPow z0_c 2)) (ivSmul 2 z0_c)) (ivPow lam0_c 2)))
    (ivAdd (ivSmul 2 (ivMul z0_c (ivPow lam0_c 3)))
      (ivSub (ivSmul 3 (ivMul (ivPow z0_c 2) lam0_c)) (ivSmul 3 (ivPow z0_c 2))))

def charPll_iv : ℤ × ℤ :=
  ivAdd (ivSub (ivSmul 30 (ivPow lam0_c 4))
      (ivSmul 20 (ivMul (ivAdd z0_c (ivInt 1)) (ivPow lam0_c 3))))
    (ivSub (ivSmul 6 (ivMul (ivPow z0_c 2) lam0_c))
      (ivSmul 2 (ivAdd (ivPow z0_c 3) (ivPow z0_c 2))))

def charPlz_iv : ℤ × ℤ :=
  ivAdd (ivSmul (-5) (ivPow lam0_c 4))
    (ivAdd (ivSmul 6 (ivMul z0_c (ivPow lam0_c 2)))
      (ivAdd (ivSmul (-2) (ivMul (ivAdd (ivSmul 3 (ivPow z0_c 2)) (ivSmul 2 z0_c)) lam0_c))
        (ivSmul 3 (ivPow z0_c 2))))

def charPzz_iv : ℤ × ℤ :=
  ivAdd (ivSmul 2 (ivPow lam0_c 3))
    (ivAdd (ivSmul (-1) (ivMul (ivAdd (ivSmul 6 z0_c) (ivInt 2)) (ivPow lam0_c 2)))
      (ivSub (ivSmul 6 (ivMul z0_c lam0_c)) (ivSmul 6 z0_c)))

def sig2_iv : ℤ × ℤ :=
  let snum := ivAdd (ivMul (ivDiv (ivPow lam0_c 2) (ivInt 4)) charPll_iv)
    (ivAdd (ivMul (ivMul lam0_c z0_c) charPlz_iv)
      (ivAdd (ivMul (ivPow z0_c 2) charPzz_iv) (ivMul z0_c charPz_iv)))
  ivSub (ivSmul (-1) (ivDiv snum (ivMul lam0_c charPl_iv))) (250000, 250000)

lemma d0_ivMem : ivMem d0_iv d0 := ⟨d0_lo, d0_hi⟩

lemma lam0Den_iv_pos : 0 < lam0Den_iv.1 := by decide
lemma d0_iv_pos : 0 < d0_iv.1 := by decide
lemma lam0_charPl_iv_pos : 0 < (ivMul lam0_c charPl_iv).1 := by decide

lemma lam0Num_ivMem : ivMem lam0Num_iv (lam0Num d0) := by
  have h1 := ivMem_add (ivMem_sub (ivMem_pow d0_ivMem 5) (ivMem_pow d0_ivMem 4))
    (ivMem_add (ivMem_smul 7 (ivMem_pow d0_ivMem 3))
      (ivMem_add (ivMem_smul 2 d0_ivMem) (ivMem_int 1)))
  have heq : lam0Num d0 = (d0 ^ 5 - d0 ^ 4) + ((7 : ℤ) * d0 ^ 3 + ((2 : ℤ) * d0 + ((1 : ℤ) : ℝ))) := by
    unfold lam0Num; push_cast; ring
  rw [heq]; exact h1

lemma lam0Den_ivMem : ivMem lam0Den_iv (lam0Den d0) := by
  have h1 := ivMem_smul 2 (ivMem_sub (ivMem_add (ivMem_pow d0_ivMem 4) (ivMem_pow d0_ivMem 3))
    (ivMem_add (ivMem_pow d0_ivMem 2) (ivMem_add d0_ivMem (ivMem_int 2))))
  have heq : lam0Den d0 = (2 : ℤ) * ((d0 ^ 4 + d0 ^ 3) - (d0 ^ 2 + (d0 + ((2 : ℤ) : ℝ)))) := by
    unfold lam0Den; push_cast; ring
  rw [heq]; exact h1

lemma lam0_ivMem : ivMem lam0_iv lam0 :=
  ivMem_div lam0Num_ivMem lam0Den_ivMem lam0Den_iv_pos

lemma z0_ivMem : ivMem z0_iv z0 :=
  ivMem_div (ivMem_pow lam0_ivMem 2) d0_ivMem d0_iv_pos

lemma lam0_cMem : ivMem lam0_c lam0 := by rw [← lam0_iv_eq]; exact lam0_ivMem
lemma z0_cMem : ivMem z0_c z0 := by rw [← z0_iv_eq]; exact z0_ivMem

lemma charPl_ivMem : ivMem charPl_iv (charPlr z0 lam0) := by
  have h := ivMem_add (ivMem_sub (ivMem_smul 6 (ivMem_pow lam0_cMem 5))
      (ivMem_smul 5 (ivMem_mul (ivMem_add z0_cMem (ivMem_int 1)) (ivMem_pow lam0_cMem 4))))
    (ivMem_add (ivMem_sub (ivMem_smul 3 (ivMem_mul (ivMem_pow z0_cMem 2) (ivMem_pow lam0_cMem 2)))
        (ivMem_smul 2 (ivMem_mul (ivMem_add (ivMem_pow z0_cMem 3) (ivMem_pow z0_cMem 2)) lam0_cMem)))
      (ivMem_pow z0_cMem 3))
  have heq : charPlr z0 lam0 =
      ((6 : ℤ) * lam0 ^ 5 - (5 : ℤ) * ((z0 + ((1 : ℤ) : ℝ)) * lam0 ^ 4)) +
      (((3 : ℤ) * (z0 ^ 2 * lam0 ^ 2) - (2 : ℤ) * ((z0 ^ 3 + z0 ^ 2) * lam0)) + z0 ^ 3) := by
    unfold charPlr; push_cast; ring
  rw [heq]; exact h

lemma charPz_ivMem : ivMem charPz_iv (charPzr z0 lam0) := by
  have h := ivMem_add (ivMem_sub (ivMem_smul (-1) (ivMem_pow lam0_cMem 5))
      (ivMem_mul (ivMem_add (ivMem_smul 3 (ivMem_pow z0_cMem 2)) (ivMem_smul 2 z0_cMem))
        (ivMem_pow lam0_cMem 2)))
    (ivMem_add (ivMem_smul 2 (ivMem_mul z0_cMem (ivMem_pow lam0_cMem 3)))
      (ivMem_sub (ivMem_smul 3 (ivMem_mul (ivMem_pow z0_cMem 2) lam0_cMem))
        (ivMem_smul 3 (ivMem_pow z0_cMem 2))))
  have heq : charPzr z0 lam0 =
      (((-1 : ℤ) : ℝ) * lam0 ^ 5 - ((3 : ℤ) * z0 ^ 2 + (2 : ℤ) * z0) * lam0 ^ 2) +
      ((2 : ℤ) * (z0 * lam0 ^ 3) + ((3 : ℤ) * (z0 ^ 2 * lam0) - (3 : ℤ) * z0 ^ 2)) := by
    unfold charPzr; push_cast; ring
  rw [heq]; exact h

lemma charPll_ivMem : ivMem charPll_iv (charPllr z0 lam0) := by
  have h := ivMem_add (ivMem_sub (ivMem_smul 30 (ivMem_pow lam0_cMem 4))
      (ivMem_smul 20 (ivMem_mul (ivMem_add z0_cMem (ivMem_int 1)) (ivMem_pow lam0_cMem 3))))
    (ivMem_sub (ivMem_smul 6 (ivMem_mul (ivMem_pow z0_cMem 2) lam0_cMem))
      (ivMem_smul 2 (ivMem_add (ivMem_pow z0_cMem 3) (ivMem_pow z0_cMem 2))))
  have heq : charPllr z0 lam0 =
      ((30 : ℤ) * lam0 ^ 4 - (20 : ℤ) * ((z0 + ((1 : ℤ) : ℝ)) * lam0 ^ 3)) +
      ((6 : ℤ) * (z0 ^ 2 * lam0) - (2 : ℤ) * (z0 ^ 3 + z0 ^ 2)) := by
    unfold charPllr; push_cast; ring
  rw [heq]; exact h

lemma charPlz_ivMem : ivMem charPlz_iv (charPlzr z0 lam0) := by
  have h := ivMem_add (ivMem_smul (-5) (ivMem_pow lam0_cMem 4))
    (ivMem_add (ivMem_smul 6 (ivMem_mul z0_cMem (ivMem_pow lam0_cMem 2)))
      (ivMem_add (ivMem_smul (-2) (ivMem_mul (ivMem_add (ivMem_smul 3 (ivMem_pow z0_cMem 2))
          (ivMem_smul 2 z0_cMem)) lam0_cMem))
        (ivMem_smul 3 (ivMem_pow z0_cMem 2))))
  have heq : charPlzr z0 lam0 =
      (((-5 : ℤ) : ℝ) * lam0 ^ 4) +
      ((6 : ℤ) * (z0 * lam0 ^ 2) +
        ((((-2 : ℤ) : ℝ) * (((3 : ℤ) * z0 ^ 2 + (2 : ℤ) * z0) * lam0)) + (3 : ℤ) * z0 ^ 2)) := by
    unfold charPlzr; push_cast; ring
  rw [heq]; exact h

lemma charPzz_ivMem : ivMem charPzz_iv (charPzzr z0 lam0) := by
  have h := ivMem_add (ivMem_smul 2 (ivMem_pow lam0_cMem 3))
    (ivMem_add (ivMem_smul (-1) (ivMem_mul (ivMem_add (ivMem_smul 6 z0_cMem) (ivMem_int 2))
        (ivMem_pow lam0_cMem 2)))
      (ivMem_sub (ivMem_smul 6 (ivMem_mul z0_cMem lam0_cMem)) (ivMem_smul 6 z0_cMem)))
  have heq : charPzzr z0 lam0 =
      (2 : ℤ) * lam0 ^ 3 +
      ((((-1 : ℤ) : ℝ) * (((6 : ℤ) * z0 + ((2 : ℤ) : ℝ)) * lam0 ^ 2)) +
        ((6 : ℤ) * (z0 * lam0) - (6 : ℤ) * z0)) := by
    unfold charPzzr; push_cast; ring
  rw [heq]; exact h

lemma sig2_ivMem : ivMem sig2_iv sig2 := by
  have hsnum := ivMem_add
    (ivMem_mul (ivMem_div (ivMem_pow lam0_cMem 2) (ivMem_int 4) (by decide)) charPll_ivMem)
    (ivMem_add (ivMem_mul (ivMem_mul lam0_cMem z0_cMem) charPlz_ivMem)
      (ivMem_add (ivMem_mul (ivMem_pow z0_cMem 2) charPzz_ivMem)
        (ivMem_mul z0_cMem charPz_ivMem)))
  have hq : ivMem (250000, 250000) ((1 : ℝ) / 4) := by
    unfold ivMem ivScale; norm_num
  have h := ivMem_sub (ivMem_smul (-1) (ivMem_div hsnum (ivMem_mul lam0_cMem charPl_ivMem)
    lam0_charPl_iv_pos)) hq
  have heq : sig2 =
      (((-1 : ℤ) : ℝ) * ((lam0 ^ 2 / ((4 : ℤ) : ℝ) * charPllr z0 lam0 +
        (lam0 * z0 * charPlzr z0 lam0 + (z0 ^ 2 * charPzzr z0 lam0 + z0 * charPzr z0 lam0))) /
        (lam0 * charPlr z0 lam0))) - 1 / 4 := by
    unfold sig2; push_cast; ring
  rw [heq]; exact h

lemma lam0_bounds : 2.026 < lam0 ∧ lam0 < 2.027 := by
  have h1 : 2026000 < lam0_c.1 := by decide
  have h2 : lam0_c.2 < 2027000 := by decide
  have hm := lam0_cMem
  unfold ivMem ivScale at hm
  have h1R : (2026000 : ℝ) < (lam0_c.1 : ℝ) := by exact_mod_cast h1
  have h2R : (lam0_c.2 : ℝ) < (2027000 : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

lemma z0_bounds : 1.058 < z0 ∧ z0 < 1.059 := by
  have h1 : 1058000 < z0_c.1 := by decide
  have h2 : z0_c.2 < 1059000 := by decide
  have hm := z0_cMem
  unfold ivMem ivScale at hm
  have h1R : (1058000 : ℝ) < (z0_c.1 : ℝ) := by exact_mod_cast h1
  have h2R : (z0_c.2 : ℝ) < (1059000 : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

lemma lam0Den_ne_zero : lam0Den d0 ≠ 0 := by
  have h1 : 0 < lam0Den_iv.1 := lam0Den_iv_pos
  have hm := lam0Den_ivMem
  unfold ivMem ivScale at hm
  have h1R : (0 : ℝ) < (lam0Den_iv.1 : ℝ) := by exact_mod_cast h1
  linarith

lemma d0_pos : 0 < d0 := by linarith [d0_bounds.1]
lemma lam0_pos : 0 < lam0 := by linarith [lam0_bounds.1]
lemma z0_pos : 0 < z0 := by linarith [z0_bounds.1]

lemma charPl_pos : 30 < charPlr z0 lam0 := by
  have h1 : 30000000 < charPl_iv.1 := by decide
  have hm := charPl_ivMem
  unfold ivMem ivScale at hm
  have h1R : (30000000 : ℝ) < (charPl_iv.1 : ℝ) := by exact_mod_cast h1
  linarith

lemma sig2_pos : (1 : ℝ) / 5 < sig2 := by
  have h1 : 200000 < sig2_iv.1 := by decide
  have hm := sig2_ivMem
  unfold ivMem ivScale at hm
  have h1R : (200000 : ℝ) < (sig2_iv.1 : ℝ) := by exact_mod_cast h1
  linarith

lemma charPr_z0_lam0 : charPr z0 lam0 = 0 := by
  have hden : lam0Den d0 ≠ 0 := lam0Den_ne_zero
  have hd : d0 ≠ 0 := ne_of_gt d0_pos
  have hoct : octic d0 = 0 := octic_d0
  have hF : -(lam0 ^ 3) + (1 + d0 - d0 ^ 2) * lam0 ^ 2 + (d0 ^ 3 - d0 - 1) * lam0 - d0 ^ 3 = 0 := by
    unfold lam0
    field_simp [hden]
    unfold lam0Num lam0Den
    unfold octic at hoct
    linear_combination
      (2 * d0 ^ 8 + 3 * d0 ^ 7 - 7 * d0 ^ 6 + 22 * d0 ^ 5 - 9 * d0 ^ 4 + 31 * d0 ^ 3 +
        7 * d0 ^ 2 + 12 * d0 + 7) * hoct
  unfold charPr z0
  field_simp [hd]
  linear_combination lam0 ^ 5 * hF

lemma saddle_z0_lam0 : 2 * z0 * charPzr z0 lam0 + lam0 * charPlr z0 lam0 = 0 := by
  have hden : lam0Den d0 ≠ 0 := lam0Den_ne_zero
  have hd : d0 ≠ 0 := ne_of_gt d0_pos
  have hoct : octic d0 = 0 := octic_d0
  have hF : -(lam0 ^ 3) + (1 + d0 - d0 ^ 2) * lam0 ^ 2 + (d0 ^ 3 - d0 - 1) * lam0 - d0 ^ 3 = 0 := by
    unfold lam0
    field_simp [hden]
    unfold lam0Num lam0Den
    unfold octic at hoct
    linear_combination
      (2 * d0 ^ 8 + 3 * d0 ^ 7 - 7 * d0 ^ 6 + 22 * d0 ^ 5 - 9 * d0 ^ 4 + 31 * d0 ^ 3 +
        7 * d0 ^ 2 + 12 * d0 + 7) * hoct
  have hFt : -3 * lam0 ^ 2 + 2 * (1 + d0 - d0 ^ 2) * lam0 + (d0 ^ 3 - d0 - 1) = 0 := by
    unfold lam0
    field_simp [hden]
    unfold lam0Num lam0Den
    unfold octic at hoct
    linear_combination 9 * (d0 ^ 2 + 1) * hoct
  unfold charPzr charPlr z0
  field_simp [hd]
  linear_combination lam0 ^ 6 * hFt + 5 * lam0 ^ 5 * hF

lemma charP_z0_lam0 : charP (z0 : ℂ) (lam0 : ℂ) = 0 := by
  rw [charP_ofReal, charPr_z0_lam0, Complex.ofReal_zero]

lemma saddle_z0_lam0_C :
    2 * (z0 : ℂ) * charPz (z0 : ℂ) (lam0 : ℂ) + (lam0 : ℂ) * charPl (z0 : ℂ) (lam0 : ℂ) = 0 := by
  rw [charPz_ofReal, charPl_ofReal]
  exact_mod_cast saddle_z0_lam0

/-! #### Explicit Eigenvectors, Rank-1 Projector, and Spectral Remainder -/

noncomputable def rvec (z lam : ℂ) : Fin 6 → ℂ := fun i =>
  let v1 := (lam - 1) / z
  let v2 := (lam - z) * v1
  let v3 := (lam * v2 - 1) / z
  let v4 := (lam * v3 - v2) / z
  match i.val with
  | 0 => 1
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | _ => 1 / lam

noncomputable def lvec (z lam : ℂ) : Fin 6 → ℂ := fun i =>
  let w4 := lam
  let w3 := lam ^ 2 / z
  let w2 := lam ^ 3 / z ^ 2
  let w1 := lam * w2 - w3
  let w0 := lam * w1 / z - w1 - w4
  match i.val with
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | 3 => w3
  | 4 => w4
  | _ => 1

noncomputable def dotVW (z lam : ℂ) : ℂ := ∑ i : Fin 6, lvec z lam i * rvec z lam i

noncomputable def projPi (z lam : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => rvec z lam i * lvec z lam j / dotVW z lam

noncomputable def matB (z lam : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  matA z - lam • projPi z lam

lemma matA_mul_rvec {z lam : ℂ} (hz : z ≠ 0) (hlam : lam ≠ 0) (hP : charP z lam = 0) (i : Fin 6) :
    ∑ k : Fin 6, matA z i k * rvec z lam k = lam * rvec z lam i := by
  rw [Fin.sum_univ_six]
  simp only [matA, Matrix.of_apply, stepState]
  fin_cases i
  · simp [rvec]; field_simp [hz]; ring
  · simp [rvec]; field_simp [hz]; ring
  · simp [rvec]; field_simp [hz]; ring
  · simp [rvec]; field_simp [hz]; ring
  · simp [rvec]
    field_simp [hz, hlam]
    unfold charP at hP
    linear_combination -hP
  · simp [rvec]; field_simp [hlam]

lemma lvec_mul_matA {z lam : ℂ} (hz : z ≠ 0) (hP : charP z lam = 0) (j : Fin 6) :
    ∑ k : Fin 6, lvec z lam k * matA z k j = lam * lvec z lam j := by
  rw [Fin.sum_univ_six]
  simp only [matA, Matrix.of_apply, stepState]
  fin_cases j
  · simp [lvec]
    field_simp [hz]
    unfold charP at hP
    linear_combination -hP
  · simp [lvec]; field_simp [hz]; ring
  · simp [lvec]
  · simp [lvec]; field_simp [hz]
  · simp [lvec]; field_simp [hz]
  · simp [lvec]

lemma projPi_mul_projPi {z lam : ℂ} (hdot : dotVW z lam ≠ 0) :
    projPi z lam * projPi z lam = projPi z lam := by
  ext i j
  simp only [Matrix.mul_apply, projPi, Matrix.of_apply]
  have h1 : ∑ k : Fin 6, (rvec z lam i * lvec z lam k / dotVW z lam) *
      (rvec z lam k * lvec z lam j / dotVW z lam) =
      (rvec z lam i * lvec z lam j / (dotVW z lam) ^ 2) *
        ∑ k : Fin 6, lvec z lam k * rvec z lam k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _; ring
  rw [h1]
  change (rvec z lam i * lvec z lam j / (dotVW z lam) ^ 2) * dotVW z lam =
    rvec z lam i * lvec z lam j / dotVW z lam
  field_simp [hdot]

lemma trace_projPi {z lam : ℂ} (hdot : dotVW z lam ≠ 0) :
    Matrix.trace (projPi z lam) = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, projPi, Matrix.of_apply, ← Finset.sum_div]
  have h1 : ∑ i : Fin 6, rvec z lam i * lvec z lam i = dotVW z lam := by
    unfold dotVW; refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [h1, div_self hdot]

lemma matA_mul_projPi {z lam : ℂ} (hz : z ≠ 0) (hlam : lam ≠ 0) (hP : charP z lam = 0) :
    matA z * projPi z lam = lam • projPi z lam := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, projPi, Matrix.of_apply]
  have h1 : ∑ k : Fin 6, matA z i k * (rvec z lam k * lvec z lam j / dotVW z lam) =
      (∑ k : Fin 6, matA z i k * rvec z lam k) * (lvec z lam j / dotVW z lam) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [h1, matA_mul_rvec hz hlam hP]; ring

lemma projPi_mul_matA {z lam : ℂ} (hz : z ≠ 0) (hP : charP z lam = 0) :
    projPi z lam * matA z = lam • projPi z lam := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, projPi, Matrix.of_apply]
  have h1 : ∑ k : Fin 6, (rvec z lam i * lvec z lam k / dotVW z lam) * matA z k j =
      (rvec z lam i / dotVW z lam) * (∑ k : Fin 6, lvec z lam k * matA z k j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [h1, lvec_mul_matA hz hP]; ring

lemma matB_mul_projPi {z lam : ℂ} (hz : z ≠ 0) (hlam : lam ≠ 0) (hP : charP z lam = 0)
    (hdot : dotVW z lam ≠ 0) :
    matB z lam * projPi z lam = 0 := by
  unfold matB
  rw [sub_mul, Matrix.smul_mul, matA_mul_projPi hz hlam hP, projPi_mul_projPi hdot, sub_self]

lemma projPi_mul_matB {z lam : ℂ} (hz : z ≠ 0) (hP : charP z lam = 0)
    (hdot : dotVW z lam ≠ 0) :
    projPi z lam * matB z lam = 0 := by
  unfold matB
  rw [mul_sub, Matrix.mul_smul, projPi_mul_matA hz hP, projPi_mul_projPi hdot, sub_self]

lemma matA_pow_decomp {z lam : ℂ} (hz : z ≠ 0) (hlam : lam ≠ 0) (hP : charP z lam = 0)
    (hdot : dotVW z lam ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → matA z ^ m = lam ^ m • projPi z lam + matB z lam ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [zero_add, pow_one, matB, add_sub_cancel]
    | succ m =>
      have ih' := ih (by omega)
      rw [pow_succ, ih', show matA z = lam • projPi z lam + matB z lam by simp [matB]]
      rw [add_mul, mul_add, mul_add]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, projPi_mul_projPi hdot]
      rw [Matrix.smul_mul, projPi_mul_matB hz hP hdot, smul_zero, add_zero]
      have hBmPi : matB z lam ^ (m + 1) * projPi z lam = 0 := by
        rw [pow_succ, Matrix.mul_assoc, matB_mul_projPi hz hlam hP hdot, Matrix.mul_zero]
      rw [Matrix.mul_smul, hBmPi, smul_zero, zero_add, ← pow_succ, ← pow_succ]

/-! #### Real Eigenvectors at (z0, lam0) and Interval-Certified Bounds for v0, w0, dot0, Pi0, and B0^2 -/

noncomputable def rvecR (z lam : ℝ) : Fin 6 → ℝ := fun i =>
  let v1 := (lam - 1) / z
  let v2 := (lam - z) * v1
  let v3 := (lam * v2 - 1) / z
  let v4 := (lam * v3 - v2) / z
  match i.val with
  | 0 => 1
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | _ => 1 / lam

noncomputable def lvecR (z lam : ℝ) : Fin 6 → ℝ := fun i =>
  let w4 := lam
  let w3 := lam ^ 2 / z
  let w2 := lam ^ 3 / z ^ 2
  let w1 := lam * w2 - w3
  let w0 := lam * w1 / z - w1 - w4
  match i.val with
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | 3 => w3
  | 4 => w4
  | _ => 1

noncomputable def dotVWR (z lam : ℝ) : ℝ := ∑ i : Fin 6, lvecR z lam i * rvecR z lam i

noncomputable def projPiR (z lam : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => rvecR z lam i * lvecR z lam j / dotVWR z lam

noncomputable def matAR (z : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    (if stepState i false = j then (1 : ℝ) else 0) +
    (if stepState i true = j ∧ i ≠ 5 then z else 0)

noncomputable def matBR (z lam : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  matAR z - lam • projPiR z lam

lemma rvec_ofReal (z lam : ℝ) (i : Fin 6) : rvec (z : ℂ) (lam : ℂ) i = (rvecR z lam i : ℂ) := by
  fin_cases i <;> simp [rvec, rvecR]

lemma lvec_ofReal (z lam : ℝ) (i : Fin 6) : lvec (z : ℂ) (lam : ℂ) i = (lvecR z lam i : ℂ) := by
  fin_cases i <;> simp [lvec, lvecR]

lemma dotVW_ofReal (z lam : ℝ) : dotVW (z : ℂ) (lam : ℂ) = (dotVWR z lam : ℂ) := by
  unfold dotVW dotVWR
  push_cast
  refine Finset.sum_congr rfl (fun i _ => by rw [lvec_ofReal, rvec_ofReal])

lemma projPi_ofReal (z lam : ℝ) (i j : Fin 6) :
    projPi (z : ℂ) (lam : ℂ) i j = (projPiR z lam i j : ℂ) := by
  simp [projPi, projPiR, rvec_ofReal, lvec_ofReal, dotVW_ofReal]

lemma matA_ofReal (z : ℝ) (i j : Fin 6) : matA (z : ℂ) i j = (matAR z i j : ℂ) := by
  simp [matA, matAR]; split_ifs <;> simp

lemma matB_ofReal (z lam : ℝ) (i j : Fin 6) :
    matB (z : ℂ) (lam : ℂ) i j = (matBR z lam i j : ℂ) := by
  simp [matB, matBR, matA_ofReal, projPi_ofReal]

lemma matB_sq_ofReal (z lam : ℝ) (i j : Fin 6) :
    (matB (z : ℂ) (lam : ℂ) ^ 2) i j = ((matBR z lam ^ 2) i j : ℂ) := by
  simp only [sq, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl (fun k _ => by rw [matB_ofReal, matB_ofReal])

-- Pre-baked concrete intervals for v0, w0, dot0, B0
def v0_c : Fin 6 → ℤ × ℤ :=
  ![(1000000, 1000000), (970362, 970378), (939929, 939961),
    (855303, 855379), (749949, 750138), (493383, 493385)]

def w0_c : Fin 6 → ℤ × ℤ :=
  ![(8214609, 8216460), (11188724, 11189268), (7435762, 7435974),
    (3882128, 3882189), (2026815, 2026822), (1000000, 1000000)]

def dot0_c : ℤ × ℤ := (31394594, 31398331)

def Pi0_c (i j : Fin 6) : ℤ × ℤ := ivDiv (ivMul (v0_c i) (w0_c j)) dot0_c

def A0_c (i j : Fin 6) : ℤ × ℤ :=
  ivAdd (if stepState i false = j then ivInt 1 else ivInt 0)
    (if stepState i true = j ∧ i ≠ 5 then z0_c else ivInt 0)

def B0_c : Fin 6 → Fin 6 → ℤ × ℤ := fun i =>
  match i.val with
  | 0 => ![(469548, 469735), (335792, 335928), (-480065, -479990), (-250633, -250597), (-130852, -130832), (-64561, -64550)]
  | 1 => ![(-514740, -514549), (357191, 357333), (534155, 534236), (-243209, -243169), (-126977, -126955), (-62650, -62636)]
  | 2 => ![(501395, 501588), (-679006, -678863), (-451242, -451156), (822582, 822635), (-122996, -122972), (-60686, -60672)]
  | 3 => ![(-453739, -453538), (-617906, -617742), (589361, 589463), (-214388, -214335), (946240, 946275), (-55225, -55210)]
  | 4 => ![(-397912, -397671), (516287, 516527), (-360116, -359968), (-188011, -187934), (-98157, -98118), (951571, 951592)]
  | _ => ![(738282, 738377), (-356411, -356344), (-236857, -236819), (-123659, -123639), (-64561, -64550), (-31854, -31847)]

def B0_sq_c (i j : Fin 6) : ℤ × ℤ :=
  ivAdd (ivAdd (ivAdd (ivMul (B0_c i 0) (B0_c 0 j)) (ivMul (B0_c i 1) (B0_c 1 j)))
      (ivAdd (ivMul (B0_c i 2) (B0_c 2 j)) (ivMul (B0_c i 3) (B0_c 3 j))))
    (ivAdd (ivMul (B0_c i 4) (B0_c 4 j)) (ivMul (B0_c i 5) (B0_c 5 j)))

lemma ivMem_one : ivMem (ivInt 1) (1 : ℝ) := by simpa using ivMem_int 1
lemma ivMem_zero : ivMem (ivInt 0) (0 : ℝ) := by simpa using ivMem_int 0

lemma v0_cMem (i : Fin 6) : ivMem (v0_c i) (rvecR z0 lam0 i) := by
  have hv1 : ivMem (v0_c 1) ((lam0 - 1) / z0) := by
    have h := ivMem_div (ivMem_sub lam0_cMem ivMem_one) z0_cMem (by decide)
    have heq : ivDiv (ivSub lam0_c (ivInt 1)) z0_c = v0_c 1 := by decide
    rwa [heq] at h
  have hv2 : ivMem (v0_c 2) ((lam0 - z0) * ((lam0 - 1) / z0)) := by
    have h := ivMem_mul (ivMem_sub lam0_cMem z0_cMem) hv1
    have heq : ivMul (ivSub lam0_c z0_c) (v0_c 1) = v0_c 2 := by decide
    rwa [heq] at h
  have hv3 : ivMem (v0_c 3) ((lam0 * ((lam0 - z0) * ((lam0 - 1) / z0)) - 1) / z0) := by
    have h := ivMem_div (ivMem_sub (ivMem_mul lam0_cMem hv2) ivMem_one) z0_cMem (by decide)
    have heq : ivDiv (ivSub (ivMul lam0_c (v0_c 2)) (ivInt 1)) z0_c = v0_c 3 := by decide
    rwa [heq] at h
  have hv4 : ivMem (v0_c 4) ((lam0 * ((lam0 * ((lam0 - z0) * ((lam0 - 1) / z0)) - 1) / z0) -
      (lam0 - z0) * ((lam0 - 1) / z0)) / z0) := by
    have h := ivMem_div (ivMem_sub (ivMem_mul lam0_cMem hv3) hv2) z0_cMem (by decide)
    have heq : ivDiv (ivSub (ivMul lam0_c (v0_c 3)) (v0_c 2)) z0_c = v0_c 4 := by decide
    rwa [heq] at h
  have hv5 : ivMem (v0_c 5) (1 / lam0) := by
    have h := ivMem_div ivMem_one lam0_cMem (by decide)
    have heq : ivDiv (ivInt 1) lam0_c = v0_c 5 := by decide
    rwa [heq] at h
  fin_cases i
  · simpa [v0_c, rvecR, ivInt, ivScale] using ivMem_one
  · exact hv1
  · exact hv2
  · exact hv3
  · exact hv4
  · exact hv5

lemma w0_cMem (i : Fin 6) : ivMem (w0_c i) (lvecR z0 lam0 i) := by
  have hw4 : ivMem (w0_c 4) lam0 := lam0_cMem
  have hw3 : ivMem (w0_c 3) (lam0 ^ 2 / z0) := by
    have h := ivMem_div (ivMem_pow lam0_cMem 2) z0_cMem (by decide)
    have heq : ivDiv (ivPow lam0_c 2) z0_c = w0_c 3 := by decide
    rwa [heq] at h
  have hw2 : ivMem (w0_c 2) (lam0 ^ 3 / z0 ^ 2) := by
    have h := ivMem_div (ivMem_pow lam0_cMem 3) (ivMem_pow z0_cMem 2) (by decide)
    have heq : ivDiv (ivPow lam0_c 3) (ivPow z0_c 2) = w0_c 2 := by decide
    rwa [heq] at h
  have hw1 : ivMem (w0_c 1) (lam0 * (lam0 ^ 3 / z0 ^ 2) - lam0 ^ 2 / z0) := by
    have h := ivMem_sub (ivMem_mul lam0_cMem hw2) hw3
    have heq : ivSub (ivMul lam0_c (w0_c 2)) (w0_c 3) = w0_c 1 := by decide
    rwa [heq] at h
  have hw0 : ivMem (w0_c 0)
      (lam0 * (lam0 * (lam0 ^ 3 / z0 ^ 2) - lam0 ^ 2 / z0) / z0 -
        (lam0 * (lam0 ^ 3 / z0 ^ 2) - lam0 ^ 2 / z0) - lam0) := by
    have h := ivMem_sub (ivMem_sub (ivMem_div (ivMem_mul lam0_cMem hw1) z0_cMem (by decide)) hw1) hw4
    have heq : ivSub (ivSub (ivDiv (ivMul lam0_c (w0_c 1)) z0_c) (w0_c 1)) (w0_c 4) = w0_c 0 := by decide
    rwa [heq] at h
  fin_cases i
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3
  · exact hw4
  · simpa [w0_c, lvecR, ivInt, ivScale] using ivMem_one

lemma dot0_cMem : ivMem dot0_c (dotVWR z0 lam0) := by
  have h := ivMem_add
    (ivMem_add (ivMem_add (ivMem_mul (w0_cMem 0) (v0_cMem 0)) (ivMem_mul (w0_cMem 1) (v0_cMem 1)))
      (ivMem_add (ivMem_mul (w0_cMem 2) (v0_cMem 2)) (ivMem_mul (w0_cMem 3) (v0_cMem 3))))
    (ivMem_add (ivMem_mul (w0_cMem 4) (v0_cMem 4)) (ivMem_mul (w0_cMem 5) (v0_cMem 5)))
  have heq : ivAdd (ivAdd (ivAdd (ivMul (w0_c 0) (v0_c 0)) (ivMul (w0_c 1) (v0_c 1)))
      (ivAdd (ivMul (w0_c 2) (v0_c 2)) (ivMul (w0_c 3) (v0_c 3))))
    (ivAdd (ivMul (w0_c 4) (v0_c 4)) (ivMul (w0_c 5) (v0_c 5))) = dot0_c := by decide
  rw [heq] at h
  convert h using 1
  unfold dotVWR
  rw [Fin.sum_univ_six]
  ring

lemma Pi0_cMem (i j : Fin 6) : ivMem (Pi0_c i j) (projPiR z0 lam0 i j) := by
  simpa [Pi0_c, projPiR] using ivMem_div (ivMem_mul (v0_cMem i) (w0_cMem j)) dot0_cMem (by decide)

lemma A0_cMem (i j : Fin 6) : ivMem (A0_c i j) (matAR z0 i j) := by
  unfold A0_c matAR
  simp only [Matrix.of_apply]
  refine ivMem_add ?_ ?_
  · split_ifs
    · exact ivMem_one
    · exact ivMem_zero
  · split_ifs
    · exact z0_cMem
    · exact ivMem_zero

lemma B0_cMem (i j : Fin 6) : ivMem (B0_c i j) (matBR z0 lam0 i j) := by
  have h : ivMem (ivSub (A0_c i j) (ivMul lam0_c (Pi0_c i j))) (matBR z0 lam0 i j) := by
    change ivMem _ (matAR z0 i j - lam0 * projPiR z0 lam0 i j)
    exact ivMem_sub (A0_cMem i j) (ivMem_mul lam0_cMem (Pi0_cMem i j))
  have heq : ∀ a b : Fin 6, ivSub (A0_c a b) (ivMul lam0_c (Pi0_c a b)) = B0_c a b := by decide
  rwa [heq i j] at h

lemma B0_sq_cMem (i j : Fin 6) : ivMem (B0_sq_c i j) ((matBR z0 lam0 ^ 2) i j) := by
  have h := ivMem_add
    (ivMem_add (ivMem_add (ivMem_mul (B0_cMem i 0) (B0_cMem 0 j))
        (ivMem_mul (B0_cMem i 1) (B0_cMem 1 j)))
      (ivMem_add (ivMem_mul (B0_cMem i 2) (B0_cMem 2 j))
        (ivMem_mul (B0_cMem i 3) (B0_cMem 3 j))))
    (ivMem_add (ivMem_mul (B0_cMem i 4) (B0_cMem 4 j))
      (ivMem_mul (B0_cMem i 5) (B0_cMem 5 j)))
  have heq : (matBR z0 lam0 ^ 2) i j =
      ((matBR z0 lam0 i 0 * matBR z0 lam0 0 j + matBR z0 lam0 i 1 * matBR z0 lam0 1 j) +
        (matBR z0 lam0 i 2 * matBR z0 lam0 2 j + matBR z0 lam0 i 3 * matBR z0 lam0 3 j)) +
      (matBR z0 lam0 i 4 * matBR z0 lam0 4 j + matBR z0 lam0 i 5 * matBR z0 lam0 5 j) := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_six]; ring
  rw [heq]; exact h

lemma v0_pos (i : Fin 6) : (2 : ℝ) / 5 < rvecR z0 lam0 i := by
  have hall : ∀ k : Fin 6, 400000 < (v0_c k).1 := by decide
  have hm := v0_cMem i
  unfold ivMem ivScale at hm
  have hR : (400000 : ℝ) < ((v0_c i).1 : ℝ) := by exact_mod_cast hall i
  linarith

lemma v0_le_two (i : Fin 6) : rvecR z0 lam0 i ≤ 2 := by
  have hall : ∀ k : Fin 6, (v0_c k).2 ≤ 2000000 := by decide
  have hm := v0_cMem i
  unfold ivMem ivScale at hm
  have hR : ((v0_c i).2 : ℝ) ≤ (2000000 : ℝ) := by exact_mod_cast hall i
  linarith

lemma dot0_pos : 30 < dotVWR z0 lam0 := by
  have h1 : 30000000 < dot0_c.1 := by decide
  have hm := dot0_cMem
  unfold ivMem ivScale at hm
  have hR : (30000000 : ℝ) < (dot0_c.1 : ℝ) := by exact_mod_cast h1
  linarith

lemma Pi0_35_pos : (1 : ℝ) / 40 < projPiR z0 lam0 3 5 := by
  have h1 : 25000 < (Pi0_c 3 5).1 := by decide
  have hm := Pi0_cMem 3 5
  unfold ivMem ivScale at hm
  have hR : (25000 : ℝ) < ((Pi0_c 3 5).1 : ℝ) := by exact_mod_cast h1
  linarith

lemma B0_sq_row_sum_lt (i : Fin 6) :
    ∑ j : Fin 6, ‖(matB (z0 : ℂ) (lam0 : ℂ) ^ 2) i j‖ < (324 : ℝ) / 100 := by
  have hall : ∀ k : Fin 6, (∑ j : Fin 6, ivAbsHi (B0_sq_c k j)) < 3240000 := by decide
  have hle : ∑ j : Fin 6, ‖(matB (z0 : ℂ) (lam0 : ℂ) ^ 2) i j‖ ≤
      ((∑ j : Fin 6, ivAbsHi (B0_sq_c i j) : ℤ) : ℝ) / (ivScale : ℝ) := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum ?_
    intro j _
    rw [matB_sq_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le_of_ivMem (B0_sq_cMem i j)
  have hR : ((∑ j : Fin 6, ivAbsHi (B0_sq_c i j) : ℤ) : ℝ) < (3240000 : ℝ) := by
    exact_mod_cast hall i
  unfold ivScale at hle
  linarith

/-! ### Section 3: Global Spectral Damping on |θ| ≥ δ -/

lemma matA_eq_matM_zero (z : ℂ) : matA z = matM z 0 := by
  simp [matM]

lemma matA_pow_entry_eq_sum_avoid (L : ℕ) (z : ℂ) (i j : Fin 6) :
    (matA z ^ L) i j =
      ∑ w ∈ Finset.univ.filter (fun w : Fin L → Bool => runState i w = j ∧ markCount i w = 0),
        z ^ uCount w := by
  rw [matA_eq_matM_zero, matM_pow_eq_sum_wordProd0, Matrix.sum_apply]
  simp only [wordProd0_entry, runWeight_eq]
  have hEq : ∀ w : Fin L → Bool,
      (if runState i w = j then z ^ uCount w * (0 : ℂ) ^ markCount i w else 0) =
      (if runState i w = j ∧ markCount i w = 0 then z ^ uCount w else 0) := by
    intro w
    by_cases h1 : runState i w = j
    · by_cases h2 : markCount i w = 0
      · simp [h1, h2]
      · simp [h1, h2, zero_pow h2]
    · simp [h1]
  simp_rw [hEq, ← Finset.sum_filter]

lemma matA_pow_ofReal (L : ℕ) (z : ℝ) (i j : Fin 6) :
    (matA (z : ℂ) ^ L) i j = ((matAR z ^ L) i j : ℂ) := by
  induction L generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ L ih =>
    simp only [pow_succ', Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => by rw [matA_ofReal, ih])

lemma matAR_nonneg {z : ℝ} (hz : 0 ≤ z) (i j : Fin 6) : 0 ≤ matAR z i j := by
  unfold matAR
  simp only [Matrix.of_apply]
  split_ifs <;> linarith

lemma matAR_pow_mul_v0 (L : ℕ) (i : Fin 6) :
    ∑ j : Fin 6, (matAR z0 ^ L) i j * rvecR z0 lam0 j = lam0 ^ L * rvecR z0 lam0 i := by
  have hC : (∑ j : Fin 6, ((matAR z0 ^ L) i j * rvecR z0 lam0 j : ℝ) : ℂ) =
      ((lam0 ^ L * rvecR z0 lam0 i : ℝ) : ℂ) := by
    induction L generalizing i with
    | zero =>
      simp only [pow_zero, one_mul, Matrix.one_apply, ite_mul, zero_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ L ih =>
      simp only [pow_succ', Matrix.mul_apply]
      push_cast
      have hswap : ∑ j : Fin 6, (∑ k : Fin 6, (matAR z0 i k : ℂ) * ((matAR z0 ^ L) k j : ℂ)) *
          (rvecR z0 lam0 j : ℂ) =
          ∑ k : Fin 6, (matAR z0 i k : ℂ) *
            ∑ j : Fin 6, ((matAR z0 ^ L) k j : ℂ) * (rvecR z0 lam0 j : ℂ) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
      rw [hswap]
      have ih' : ∀ k : Fin 6,
          ∑ j : Fin 6, ((matAR z0 ^ L) k j : ℂ) * (rvecR z0 lam0 j : ℂ) =
            (lam0 : ℂ) ^ L * (rvecR z0 lam0 k : ℂ) := by
        intro k
        have := ih k
        push_cast at this
        exact this
      simp_rw [ih']
      have hfactor : ∑ k : Fin 6, (matAR z0 i k : ℂ) * ((lam0 : ℂ) ^ L * (rvecR z0 lam0 k : ℂ)) =
          (lam0 : ℂ) ^ L * ∑ k : Fin 6, matA (z0 : ℂ) i k * rvec (z0 : ℂ) (lam0 : ℂ) k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by rw [matA_ofReal, rvec_ofReal]; ring)
      rw [hfactor, matA_mul_rvec (Complex.ofReal_ne_zero.mpr (ne_of_gt z0_pos))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt lam0_pos)) charP_z0_lam0 i, rvec_ofReal]
      ring
  exact_mod_cast hC

lemma norm_one_add_mul_exp_le {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    ‖(1 : ℂ) + (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤
      (1 + b) - (b / (1 + b)) * (1 - Real.cos θ) := by
  set rhs := (1 + b) - (b / (1 + b)) * (1 - Real.cos θ)
  have h1b : 0 < 1 + b := by linarith
  have hcos_le : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
  have hcos_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hrhs_nn : 0 ≤ rhs := by
    dsimp only [rhs]
    have h1 : b / (1 + b) * (1 - Real.cos θ) ≤ b / (1 + b) * 2 :=
      mul_le_mul_of_nonneg_left hcos_le (by positivity)
    have h2 : b / (1 + b) * 2 ≤ 1 + b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1b]
      nlinarith
    linarith
  have hnorm_sq : ‖(1 : ℂ) + (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 + b) ^ 2 - 2 * b * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hsq_le : ‖(1 : ℂ) + (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤ rhs ^ 2 := by
    rw [hnorm_sq]
    have hrhs_sq : rhs ^ 2 = (1 + b) ^ 2 - 2 * b * (1 - Real.cos θ) +
        (b / (1 + b) * (1 - Real.cos θ)) ^ 2 := by
      dsimp only [rhs]
      field_simp [ne_of_gt h1b]
      ring
    rw [hrhs_sq]
    nlinarith [sq_nonneg (b / (1 + b) * (1 - Real.cos θ))]
  nlinarith [norm_nonneg ((1 : ℂ) + (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))]

def maskWord (m : ℕ) : Fin 8 → Bool := fun t => Nat.testBit m t.val

def baseMask (j : Fin 6) : ℕ :=
  match j.val with
  | 0 => 0
  | 1 => 128
  | 2 => 64
  | 3 => 160
  | 4 => 208
  | _ => 104

def dampW1 (_i j : Fin 6) : Fin 8 → Bool := maskWord (baseMask j)

def dampW2 (i j : Fin 6) : Fin 8 → Bool :=
  maskWord (baseMask j + if i = 5 then 2 else 1)

lemma damp_spec : ∀ i j : Fin 6,
    runState i (dampW1 i j) = j ∧ markCount i (dampW1 i j) = 0 ∧
    runState i (dampW2 i j) = j ∧ markCount i (dampW2 i j) = 0 ∧
    uCount (dampW2 i j) = uCount (dampW1 i j) + 1 ∧
    dampW1 i j ≠ dampW2 i j := by decide

lemma matA_pow8_entry_damped (θ : ℝ) (i j : Fin 6) :
    ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 8) i j‖ ≤
      (matAR z0 ^ 8) i j - (1 / 3 : ℝ) * (1 - Real.cos θ) := by
  let z : ℂ := (z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm_z : ‖z‖ = z0 := by
    simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos z0_pos]
  rw [matA_pow_entry_eq_sum_avoid]
  let S := Finset.univ.filter (fun w : Fin 8 → Bool => runState i w = j ∧ markCount i w = 0)
  have hspec := damp_spec i j
  let w1 := dampW1 i j
  let w2 := dampW2 i j
  have hw1S : w1 ∈ S := by simp [S, w1, hspec.1, hspec.2.1]
  have hw2S : w2 ∈ S := by simp [S, w2, hspec.2.2.1, hspec.2.2.2.1]
  have hwne : w1 ≠ w2 := hspec.2.2.2.2.2
  have hsub : ({w1, w2} : Finset (Fin 8 → Bool)) ⊆ S := by
    intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
  rw [← Finset.sum_sdiff hsub]
  have hpair : ∑ w ∈ ({w1, w2} : Finset (Fin 8 → Bool)), z ^ uCount w =
      z ^ uCount w1 + z ^ uCount w2 := Finset.sum_pair hwne
  rw [hpair]
  have hpair_norm : ‖z ^ uCount w1 + z ^ uCount w2‖ ≤
      z0 ^ uCount w1 + z0 ^ uCount w2 - (1 / 3 : ℝ) * (1 - Real.cos θ) := by
    have hu2 : uCount w2 = uCount w1 + 1 := hspec.2.2.2.2.1
    rw [hu2, pow_succ, pow_succ]
    have hfac : z ^ uCount w1 + z ^ uCount w1 * z =
        z ^ uCount w1 * ((1 : ℂ) + (z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      dsimp only [z]; ring
    rw [hfac, norm_mul, norm_pow, hnorm_z]
    have h1 := norm_one_add_mul_exp_le z0_pos θ
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt z0_pos) (uCount w1))
    have hge1 : (1 : ℝ) ≤ z0 ^ uCount w1 := one_le_pow₀ (by linarith [z0_bounds.1])
    have hz_frac : (1 : ℝ) / 3 ≤ z0 ^ uCount w1 * (z0 / (1 + z0)) := by
      have hz1 : (1 : ℝ) / 3 ≤ z0 / (1 + z0) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [z0_bounds.1])]
        linarith [z0_bounds.1]
      have hz0_nn : 0 ≤ z0 ^ uCount w1 := pow_nonneg (le_of_lt z0_pos) _
      calc (1 : ℝ) / 3 = 1 * ((1 : ℝ) / 3) := by ring
        _ ≤ z0 ^ uCount w1 * (z0 / (1 + z0)) := mul_le_mul hge1 hz1 (by norm_num) hz0_nn
    have hcos_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have hsub_le : (1 / 3 : ℝ) * (1 - Real.cos θ) ≤
        z0 ^ uCount w1 * (z0 / (1 + z0) * (1 - Real.cos θ)) := by
      have : z0 ^ uCount w1 * (z0 / (1 + z0) * (1 - Real.cos θ)) =
          (z0 ^ uCount w1 * (z0 / (1 + z0))) * (1 - Real.cos θ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hz_frac hcos_nn
    have hexp : z0 ^ uCount w1 * (1 + z0 - z0 / (1 + z0) * (1 - Real.cos θ)) =
        z0 ^ uCount w1 + z0 ^ uCount w1 * z0 - z0 ^ uCount w1 * (z0 / (1 + z0) * (1 - Real.cos θ)) := by
      ring
    linarith
  have hrest_norm : ‖∑ w ∈ S \ {w1, w2}, z ^ uCount w‖ ≤ ∑ w ∈ S \ {w1, w2}, z0 ^ uCount w := by
    calc ‖∑ w ∈ S \ {w1, w2}, z ^ uCount w‖
        ≤ ∑ w ∈ S \ {w1, w2}, ‖z ^ uCount w‖ := norm_sum_le _ _
      _ = ∑ w ∈ S \ {w1, w2}, z0 ^ uCount w := by
          refine Finset.sum_congr rfl (fun w _ => by rw [norm_pow, hnorm_z])
  have hreal_sum : (matAR z0 ^ 8) i j = ∑ w ∈ S, z0 ^ uCount w := by
    have hC : (((matAR z0 ^ 8) i j : ℝ) : ℂ) = ((∑ w ∈ S, z0 ^ uCount w : ℝ) : ℂ) := by
      rw [← matA_pow_ofReal, matA_pow_entry_eq_sum_avoid]
      push_cast; rfl
    exact_mod_cast hC
  have hsplit_R : ∑ w ∈ S, z0 ^ uCount w =
      (∑ w ∈ S \ {w1, w2}, z0 ^ uCount w) + (z0 ^ uCount w1 + z0 ^ uCount w2) := by
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hwne]
  have htri := norm_add_le (∑ w ∈ S \ {w1, w2}, z ^ uCount w) (z ^ uCount w1 + z ^ uCount w2)
  linarith

lemma matA_pow8_v0_contract (θ : ℝ) (i : Fin 6) :
    ∑ j : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 8) i j‖ * rvecR z0 lam0 j ≤
      (1 - (1 / 20000 : ℝ) * (1 - Real.cos θ)) * lam0 ^ 8 * rvecR z0 lam0 i := by
  have h1 : ∑ j : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 8) i j‖ *
        rvecR z0 lam0 j ≤
      ∑ j : Fin 6, ((matAR z0 ^ 8) i j - (1 / 3 : ℝ) * (1 - Real.cos θ)) * rvecR z0 lam0 j := by
    refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (matA_pow8_entry_damped θ i j)
      (le_of_lt (lt_trans (by norm_num) (v0_pos j))))
  have h2 : ∑ j : Fin 6, ((matAR z0 ^ 8) i j - (1 / 3 : ℝ) * (1 - Real.cos θ)) * rvecR z0 lam0 j =
      lam0 ^ 8 * rvecR z0 lam0 i - (1 / 3 : ℝ) * (1 - Real.cos θ) * ∑ j : Fin 6, rvecR z0 lam0 j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, matAR_pow_mul_v0]
  have hsum_v : (12 / 5 : ℝ) ≤ ∑ j : Fin 6, rvecR z0 lam0 j := by
    have hle : ∑ _j : Fin 6, (2 / 5 : ℝ) ≤ ∑ j : Fin 6, rvecR z0 lam0 j :=
      Finset.sum_le_sum (fun j _ => le_of_lt (v0_pos j))
    have h6 : ∑ _j : Fin 6, (2 / 5 : ℝ) = 12 / 5 := by norm_num
    linarith
  have hlam8 : lam0 ^ 8 ≤ 6561 := by
    have hlt : lam0 ≤ 3 := by linarith [lam0_bounds.2]
    have hnn : 0 ≤ lam0 := le_of_lt lam0_pos
    calc lam0 ^ 8 ≤ (3 : ℝ) ^ 8 := pow_le_pow_left₀ hnn hlt 8
      _ = 6561 := by norm_num
  have hvi : rvecR z0 lam0 i ≤ 2 := v0_le_two i
  have hvi_nn : 0 ≤ rvecR z0 lam0 i := le_of_lt (lt_trans (by norm_num) (v0_pos i))
  have hprod_le : (1 / 20000 : ℝ) * lam0 ^ 8 * rvecR z0 lam0 i ≤
      (1 / 3 : ℝ) * ∑ j : Fin 6, rvecR z0 lam0 j := by
    have hA : lam0 ^ 8 * rvecR z0 lam0 i ≤ 6561 * 2 :=
      mul_le_mul hlam8 hvi hvi_nn (by norm_num)
    linarith
  have hcos_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hterm_le : (1 / 20000 : ℝ) * (1 - Real.cos θ) * (lam0 ^ 8 * rvecR z0 lam0 i) ≤
      (1 / 3 : ℝ) * (1 - Real.cos θ) * ∑ j : Fin 6, rvecR z0 lam0 j := by
    have hL : (1 / 20000 : ℝ) * (1 - Real.cos θ) * (lam0 ^ 8 * rvecR z0 lam0 i) =
        (1 - Real.cos θ) * ((1 / 20000 : ℝ) * lam0 ^ 8 * rvecR z0 lam0 i) := by ring
    have hR : (1 / 3 : ℝ) * (1 - Real.cos θ) * ∑ j : Fin 6, rvecR z0 lam0 j =
        (1 - Real.cos θ) * ((1 / 3 : ℝ) * ∑ j : Fin 6, rvecR z0 lam0 j) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hprod_le hcos_nn
  linarith

lemma matA_pow_v0_le (θ : ℝ) (m : ℕ) (i : Fin 6) :
    ∑ j : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i j‖ * rvecR z0 lam0 j ≤
      lam0 ^ m * rvecR z0 lam0 i := by
  have hentry : ∀ a b : Fin 6,
      ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) a b‖ ≤ (matAR z0 ^ m) a b := by
    intro a b
    rw [matA_pow_entry_eq_sum_avoid]
    have hreal : (matAR z0 ^ m) a b =
        ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => runState a w = b ∧ markCount a w = 0),
          z0 ^ uCount w := by
      have hC : (((matAR z0 ^ m) a b : ℝ) : ℂ) =
          ((∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => runState a w = b ∧ markCount a w = 0),
            z0 ^ uCount w : ℝ) : ℂ) := by
        rw [← matA_pow_ofReal, matA_pow_entry_eq_sum_avoid]; push_cast; rfl
      exact_mod_cast hC
    rw [hreal]
    calc ‖∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => runState a w = b ∧ markCount a w = 0),
            ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ uCount w‖
        ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => runState a w = b ∧ markCount a w = 0),
            ‖((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ uCount w‖ := norm_sum_le _ _
      _ = ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => runState a w = b ∧ markCount a w = 0),
            z0 ^ uCount w := by
          refine Finset.sum_congr rfl (fun w _ => by
            rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z0_pos,
              Complex.norm_exp_ofReal_mul_I, mul_one])
  calc ∑ j : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i j‖ * rvecR z0 lam0 j
      ≤ ∑ j : Fin 6, (matAR z0 ^ m) i j * rvecR z0 lam0 j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hentry i j)
          (le_of_lt (lt_trans (by norm_num) (v0_pos j))))
    _ = lam0 ^ m * rvecR z0 lam0 i := matAR_pow_mul_v0 m i

lemma mat_mul_v0_bound {X Y : Matrix (Fin 6) (Fin 6) ℂ} {cX cY : ℝ} (_hcX : 0 ≤ cX)
    (hX : ∀ i : Fin 6, ∑ k : Fin 6, ‖X i k‖ * rvecR z0 lam0 k ≤ cX * rvecR z0 lam0 i)
    (hY : ∀ k : Fin 6, ∑ j : Fin 6, ‖Y k j‖ * rvecR z0 lam0 j ≤ cY * rvecR z0 lam0 k)
    (i : Fin 6) :
    ∑ j : Fin 6, ‖(X * Y) i j‖ * rvecR z0 lam0 j ≤ (cX * cY) * rvecR z0 lam0 i := by
  have h1 : ∑ j : Fin 6, ‖(X * Y) i j‖ * rvecR z0 lam0 j ≤
      ∑ j : Fin 6, (∑ k : Fin 6, ‖X i k‖ * ‖Y k j‖) * rvecR z0 lam0 j := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (lt_trans (by norm_num) (v0_pos j)))
    rw [Matrix.mul_apply]
    calc ‖∑ k : Fin 6, X i k * Y k j‖
        ≤ ∑ k : Fin 6, ‖X i k * Y k j‖ := norm_sum_le _ _
      _ = ∑ k : Fin 6, ‖X i k‖ * ‖Y k j‖ := Finset.sum_congr rfl (fun k _ => norm_mul _ _)
  have h2 : ∑ j : Fin 6, (∑ k : Fin 6, ‖X i k‖ * ‖Y k j‖) * rvecR z0 lam0 j =
      ∑ k : Fin 6, ‖X i k‖ * ∑ j : Fin 6, ‖Y k j‖ * rvecR z0 lam0 j := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
  calc ∑ j : Fin 6, ‖(X * Y) i j‖ * rvecR z0 lam0 j
      ≤ ∑ k : Fin 6, ‖X i k‖ * ∑ j : Fin 6, ‖Y k j‖ * rvecR z0 lam0 j := by linarith
    _ ≤ ∑ k : Fin 6, ‖X i k‖ * (cY * rvecR z0 lam0 k) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hY k) (norm_nonneg _))
    _ = cY * ∑ k : Fin 6, ‖X i k‖ * rvecR z0 lam0 k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    _ ≤ cY * (cX * rvecR z0 lam0 i) := by
        by_cases hcY : 0 ≤ cY
        · exact mul_le_mul_of_nonneg_left (hX i) hcY
        · exfalso
          have hY0 := hY 0
          have hnn : 0 ≤ ∑ j : Fin 6, ‖Y 0 j‖ * rvecR z0 lam0 j :=
            Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _)
              (le_of_lt (lt_trans (by norm_num) (v0_pos j))))
          have hv0 : 0 < rvecR z0 lam0 0 := lt_trans (by norm_num) (v0_pos 0)
          nlinarith
    _ = (cX * cY) * rvecR z0 lam0 i := by ring

lemma outer_arc_matA_bound {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
        ∀ m : ℕ, ∀ i j : Fin 6,
          ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i j‖ ≤ C * (η * lam0) ^ m := by
  let ρ : ℝ := 1 - (1 / 20000 : ℝ) * (1 - Real.cos δ)
  have hcos_lt : Real.cos δ < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨le_of_lt hδ0, hδpi⟩ hδ0
    simpa [Real.cos_zero] using this
  have hcos_ge : -1 ≤ Real.cos δ := Real.neg_one_le_cos δ
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  let η : ℝ := ρ ^ ((1 : ℝ) / 8)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hρ_pos _
  have hη_lt : η < 1 := Real.rpow_lt_one hρ_pos.le hρ_lt (by norm_num)
  have hη8 : η ^ 8 = ρ := by
    dsimp only [η]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    norm_num
  refine ⟨η, hη_pos, hη_lt, 5 * η⁻¹ ^ 8, by positivity, ?_⟩
  intro θ hδθ hθpi m i j
  have hcos_le : Real.cos θ ≤ Real.cos δ := by
    rw [← Real.cos_abs θ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hδ0, hδpi⟩ ⟨le_trans (le_of_lt hδ0) hδθ, hθpi⟩ hδθ
  have h8 : ∀ a : Fin 6,
      ∑ b : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 8) a b‖ * rvecR z0 lam0 b ≤
        (ρ * lam0 ^ 8) * rvecR z0 lam0 a := by
    intro a
    have h1 := matA_pow8_v0_contract θ a
    have hfac : 1 - (1 / 20000 : ℝ) * (1 - Real.cos θ) ≤ ρ := by dsimp only [ρ]; linarith
    have hpos : 0 ≤ lam0 ^ 8 * rvecR z0 lam0 a :=
      mul_nonneg (pow_nonneg (le_of_lt lam0_pos) 8) (le_of_lt (lt_trans (by norm_num) (v0_pos a)))
    calc ∑ b : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 8) a b‖ * rvecR z0 lam0 b
        ≤ (1 - (1 / 20000 : ℝ) * (1 - Real.cos θ)) * (lam0 ^ 8 * rvecR z0 lam0 a) := by
          simpa [mul_assoc] using h1
      _ ≤ ρ * (lam0 ^ 8 * rvecR z0 lam0 a) := mul_le_mul_of_nonneg_right hfac hpos
      _ = (ρ * lam0 ^ 8) * rvecR z0 lam0 a := by ring
  have h8q : ∀ q : ℕ, ∀ a : Fin 6,
      ∑ b : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (8 * q)) a b‖ * rvecR z0 lam0 b ≤
        (ρ * lam0 ^ 8) ^ q * rvecR z0 lam0 a := by
    intro q
    induction q with
    | zero =>
      intro a
      simp only [mul_zero, pow_zero, one_mul, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ q ih =>
      intro a
      rw [Nat.mul_succ, pow_add, pow_succ]
      exact mat_mul_v0_bound (pow_nonneg (mul_nonneg hρ_pos.le (pow_nonneg (le_of_lt lam0_pos) 8)) q)
        ih h8 a
  let q := m / 8
  let r := m % 8
  have hm_eq : m = 8 * q + r := (Nat.div_add_mod m 8).symm
  have hr_lt : r < 8 := Nat.mod_lt m (by norm_num)
  have hm_v0 : ∑ b : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i b‖ * rvecR z0 lam0 b ≤
      ((ρ * lam0 ^ 8) ^ q * lam0 ^ r) * rvecR z0 lam0 i := by
    rw [hm_eq, pow_add]
    exact mat_mul_v0_bound (pow_nonneg (mul_nonneg hρ_pos.le (pow_nonneg (le_of_lt lam0_pos) 8)) q)
      (h8q q) (matA_pow_v0_le θ r) i
  have hsingle : ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i j‖ * rvecR z0 lam0 j ≤
      ∑ b : Fin 6, ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i b‖ * rvecR z0 lam0 b :=
    Finset.single_le_sum (fun b _ => mul_nonneg (norm_nonneg _)
      (le_of_lt (lt_trans (by norm_num) (v0_pos b)))) (Finset.mem_univ j)
  have hlam_pos := lam0_pos
  have hcoeff : (ρ * lam0 ^ 8) ^ q * lam0 ^ r ≤ η⁻¹ ^ 8 * (η * lam0) ^ m := by
    have hpow_m : (η * lam0) ^ m = η ^ (8 * q) * η ^ r * (lam0 ^ (8 * q) * lam0 ^ r) := by
      rw [hm_eq, mul_pow, pow_add, pow_add]
    rw [hpow_m]
    have hρ_eq : (ρ * lam0 ^ 8) ^ q = η ^ (8 * q) * lam0 ^ (8 * q) := by
      rw [mul_pow, ← hη8, ← pow_mul, ← pow_mul]
    rw [hρ_eq]
    have hη_r : 1 ≤ η⁻¹ ^ 8 * η ^ r := by
      have h1 : η ^ 8 ≤ η ^ r := pow_le_pow_of_le_one hη_pos.le hη_lt.le (le_of_lt hr_lt)
      have h2 : η⁻¹ ^ 8 * η ^ 8 = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hη_pos), one_pow]
      nlinarith [pow_nonneg (inv_nonneg.mpr hη_pos.le) 8]
    have hnn : 0 ≤ η ^ (8 * q) * (lam0 ^ (8 * q) * lam0 ^ r) := by positivity
    nlinarith
  have hvj : (2 / 5 : ℝ) < rvecR z0 lam0 j := v0_pos j
  have hvi : rvecR z0 lam0 i ≤ 2 := v0_le_two i
  have hnn_rhs : 0 ≤ (ρ * lam0 ^ 8) ^ q * lam0 ^ r := by positivity
  have h1 : ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i j‖ * (2 / 5 : ℝ) ≤
      ((ρ * lam0 ^ 8) ^ q * lam0 ^ r) * 2 := by
    have hA : ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i j‖ * (2 / 5 : ℝ) ≤
        ‖(matA ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m) i j‖ * rvecR z0 lam0 j :=
      mul_le_mul_of_nonneg_left (le_of_lt hvj) (norm_nonneg _)
    have hB : ((ρ * lam0 ^ 8) ^ q * lam0 ^ r) * rvecR z0 lam0 i ≤
        ((ρ * lam0 ^ 8) ^ q * lam0 ^ r) * 2 :=
      mul_le_mul_of_nonneg_left hvi hnn_rhs
    linarith
  nlinarith

lemma norm_compSum_le_pow (k : ℕ) :
    ∀ (M : ℕ) (f : ℕ → ℂ) (C r : ℝ), 0 ≤ C → 0 ≤ r →
      (∀ m : ℕ, m ≤ M → ‖f m‖ ≤ C * r ^ m) →
      ‖compSum k M f‖ ≤ ((M + 1 : ℝ) ^ k) * C ^ k * r ^ M := by
  induction k with
  | zero =>
    intro M f C r _ hr _
    simp only [compSum, pow_zero, one_mul]
    split_ifs with hM
    · subst hM; simp
    · simp; positivity
  | succ k ih =>
    intro M f C r hC hr hf
    simp only [compSum]
    calc ‖∑ m ∈ Finset.range (M + 1), f m * compSum k (M - m) f‖
        ≤ ∑ m ∈ Finset.range (M + 1), ‖f m * compSum k (M - m) f‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (M + 1), (C * r ^ m) * ((((M - m : ℕ) : ℝ) + 1) ^ k * C ^ k * r ^ (M - m)) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [norm_mul]
          refine mul_le_mul (hf m hmM) (ih (M - m) f C r hC hr (fun t ht => hf t (by omega)))
            (norm_nonneg _) (mul_nonneg hC (pow_nonneg hr m))
      _ ≤ ∑ _m ∈ Finset.range (M + 1), (((M + 1 : ℝ) ^ k) * C ^ (k + 1) * r ^ M) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hpow : r ^ m * r ^ (M - m) = r ^ M := by rw [← pow_add, Nat.add_sub_of_le hmM]
          have hMm : (((M - m : ℕ) : ℝ) + 1) ^ k ≤ (M + 1 : ℝ) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            have : ((M - m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M m
            linarith
          have heq : (C * r ^ m) * ((((M - m : ℕ) : ℝ) + 1) ^ k * C ^ k * r ^ (M - m)) =
              ((((M - m : ℕ) : ℝ) + 1) ^ k) * (C ^ (k + 1) * r ^ M) := by
            rw [pow_succ, ← hpow]; ring
          rw [heq, mul_assoc]
          exact mul_le_mul_of_nonneg_right hMm (by positivity)
      _ = ((M + 1 : ℝ) ^ (k + 1)) * C ^ (k + 1) * r ^ M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          rw [pow_succ]
          ring

lemma outer_arc_S_bound {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (k : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi → ∀ L : ℕ, 1 ≤ L →
        ‖S k L ((z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          C * ((L + 1 : ℝ) ^ (k + 1)) * (η * lam0) ^ L := by
  have hlam_pos := lam0_pos
  have hz_pos := z0_pos
  obtain ⟨η, hη0, hη1, C0, hC0, hA⟩ := outer_arc_matA_bound hδ0 hδpi
  refine ⟨η, hη0, hη1, max (6 * C0) ((z0 / (η * lam0)) ^ k * C0 ^ k), by positivity, ?_⟩
  intro θ hδθ hθpi L hL
  let z : ℂ := (z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm_z : ‖z‖ = z0 := by simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos z0_pos]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [S, ite_true, S0, zero_add, pow_one, Matrix.trace, Matrix.diag_apply]
    calc ‖∑ i : Fin 6, (matA z ^ L) i i‖
        ≤ ∑ i : Fin 6, ‖(matA z ^ L) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 6, C0 * (η * lam0) ^ L :=
          Finset.sum_le_sum (fun i _ => hA θ hδθ hθpi L i i)
      _ = 6 * C0 * (η * lam0) ^ L := by simp; ring
      _ ≤ max (6 * C0) ((z0 / (η * lam0)) ^ 0 * C0 ^ 0) * ((L + 1 : ℝ)) * (η * lam0) ^ L := by
          have hL1 : (1 : ℝ) ≤ (L + 1 : ℝ) := by
            have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
            linarith
          have hmax : 6 * C0 ≤ max (6 * C0) ((z0 / (η * lam0)) ^ 0 * C0 ^ 0) := le_max_left _ _
          have hnn : 0 ≤ (η * lam0) ^ L := by positivity
          have h1 : 6 * C0 ≤ max (6 * C0) ((z0 / (η * lam0)) ^ 0 * C0 ^ 0) * (L + 1 : ℝ) := by
            calc 6 * C0 = (6 * C0) * 1 := by ring
              _ ≤ max (6 * C0) ((z0 / (η * lam0)) ^ 0 * C0 ^ 0) * (L + 1 : ℝ) :=
                mul_le_mul hmax hL1 zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hnn
  · by_cases hkL : k ≤ L
    · simp only [S, hk0, hkL, ite_false, ite_true]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
        norm_pow, hnorm_z]
      have hcomp := norm_compSum_le_pow k (L - k) (fun m => (matA z ^ m) 3 5) C0 (η * lam0)
        hC0.le (mul_nonneg hη0.le lam0_pos.le) (fun m _ => hA θ hδθ hθpi m 3 5)
      have hLk : (((L - k : ℕ) : ℝ) + 1) ^ k ≤ ((L + 1 : ℝ) ^ k) := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        have : ((L - k : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L k
        linarith
      have hdivk : (L : ℝ) / (k : ℝ) ≤ (L + 1 : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        have : (L : ℝ) / (k : ℝ) ≤ (L : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg L) zero_lt_one hk1
        linarith
      have hpow_eq : z0 ^ k * (η * lam0) ^ (L - k) = (z0 / (η * lam0)) ^ k * (η * lam0) ^ L := by
        have hne : η * lam0 ≠ 0 := ne_of_gt (mul_pos hη0 lam0_pos)
        rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k hne)]
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkL]
      calc (L : ℝ) / (k : ℝ) * z0 ^ k * ‖compSum k (L - k) (fun m => (matA z ^ m) 3 5)‖
          ≤ (L + 1 : ℝ) * z0 ^ k * (((L + 1 : ℝ) ^ k) * C0 ^ k * (η * lam0) ^ (L - k)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hdivk (pow_nonneg z0_pos.le k))
              (le_trans hcomp (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLk (pow_nonneg hC0.le k))
                (by positivity))) (norm_nonneg _) (by positivity)
        _ = (z0 ^ k * (η * lam0) ^ (L - k)) * (C0 ^ k * ((L + 1 : ℝ) ^ k * (L + 1 : ℝ))) := by ring
        _ = ((z0 / (η * lam0)) ^ k * C0 ^ k) * ((L + 1 : ℝ) ^ (k + 1)) * (η * lam0) ^ L := by
            rw [hpow_eq, pow_succ]; ring
        _ ≤ max (6 * C0) ((z0 / (η * lam0)) ^ k * C0 ^ k) * ((L + 1 : ℝ) ^ (k + 1)) * (η * lam0) ^ L := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
              (by positivity)
    · simp only [S, hk0, hkL, ite_false, norm_zero]
      positivity

/-! ### Section 4: Local Smooth Eigenvalue Branch λ(θ), Taylor Expansion, and Spectral Remainder Bound -/

noncomputable def zArc (θ : ℝ) : ℂ := (z0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

lemma zArc_zero : zArc 0 = (z0 : ℂ) := by simp [zArc]

lemma norm_zArc (θ : ℝ) : ‖zArc θ‖ = z0 := by
  simp [zArc, Complex.norm_exp_ofReal_mul_I, abs_of_pos z0_pos]

lemma zArc_ne_zero (θ : ℝ) : zArc θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_zArc]
  exact ne_of_gt z0_pos

lemma continuous_zArc : Continuous zArc := by
  unfold zArc; fun_prop

private lemma hda_eq {f : ℝ → ℂ} {a b : ℂ} {x : ℝ} (h : HasDerivAt f a x) (heq : a = b) :
    HasDerivAt f b x := heq ▸ h

lemma hasDerivAt_zArc (θ : ℝ) : HasDerivAt zArc (Complex.I * zArc θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ :=
    hda_eq (h1.mul_const Complex.I) (one_mul _)
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := h2.cexp
  exact hda_eq (h3.const_mul (z0 : ℂ)) (by unfold zArc; ring)

def charQw (z w2 w1 : ℂ) : ℂ :=
  (w2 ^ 5 + w2 ^ 4 * w1 + w2 ^ 3 * w1 ^ 2 + w2 ^ 2 * w1 ^ 3 + w2 * w1 ^ 4 + w1 ^ 5) -
  (z + 1) * (w2 ^ 4 + w2 ^ 3 * w1 + w2 ^ 2 * w1 ^ 2 + w2 * w1 ^ 3 + w1 ^ 4) +
  z ^ 2 * (w2 ^ 2 + w2 * w1 + w1 ^ 2) -
  (z ^ 3 + z ^ 2) * (w2 + w1) +
  z ^ 3

def charQz (z2 z1 w : ℂ) : ℂ :=
  -w ^ 5 + (z2 + z1) * w ^ 3 - ((z2 ^ 2 + z2 * z1 + z1 ^ 2) + (z2 + z1)) * w ^ 2 +
  (z2 ^ 2 + z2 * z1 + z1 ^ 2) * w - (z2 ^ 2 + z2 * z1 + z1 ^ 2)

lemma charP_sub_eq (z2 z1 w2 w1 : ℂ) :
    charP z2 w2 - charP z1 w1 = (w2 - w1) * charQw z2 w2 w1 + (z2 - z1) * charQz z2 z1 w1 := by
  unfold charP charQw charQz; ring

lemma charQw_diag (z w : ℂ) : charQw z w w = charPl z w := by
  unfold charQw charPl; ring

lemma charQz_diag (z w : ℂ) : charQz z z w = charPz z w := by
  unfold charQz charPz; ring

lemma charPl_z0_lam0_ne : charPl (z0 : ℂ) (lam0 : ℂ) ≠ 0 := by
  rw [charPl_ofReal, Complex.ofReal_ne_zero]
  linarith [charPl_pos]

lemma hasDerivAt_charPz_comp {lam : ℝ → ℂ} {θ : ℝ} {lam' : ℂ}
    (hlam : HasDerivAt lam lam' θ) :
    HasDerivAt (fun t => charPz (zArc t) (lam t))
      (charPzz (zArc θ) (lam θ) * (Complex.I * zArc θ) + charPlz (zArc θ) (lam θ) * lam') θ := by
  have hz := hasDerivAt_zArc θ
  unfold charPz
  have h1 : HasDerivAt (fun t => -(lam t) ^ 5) (-(5 * (lam θ) ^ 4 * lam')) θ :=
    hda_eq (hlam.pow 5).neg (by simp only [Nat.cast_ofNat])
  have h2 : HasDerivAt (fun t => 2 * zArc t * (lam t) ^ 3)
      (2 * (Complex.I * zArc θ) * (lam θ) ^ 3 + 2 * zArc θ * (3 * (lam θ) ^ 2 * lam')) θ :=
    hda_eq ((hz.const_mul 2).mul (hlam.pow 3)) (by simp only [Nat.cast_ofNat])
  have h3a : HasDerivAt (fun t => 3 * (zArc t) ^ 2 + 2 * zArc t)
      (6 * zArc θ * (Complex.I * zArc θ) + 2 * (Complex.I * zArc θ)) θ :=
    hda_eq (((hz.pow 2).const_mul 3).add (hz.const_mul 2)) (by simp only [Nat.cast_ofNat]; ring)
  have h3 : HasDerivAt (fun t => (3 * (zArc t) ^ 2 + 2 * zArc t) * (lam t) ^ 2)
      ((6 * zArc θ * (Complex.I * zArc θ) + 2 * (Complex.I * zArc θ)) * (lam θ) ^ 2 +
        (3 * (zArc θ) ^ 2 + 2 * zArc θ) * (2 * lam θ * lam')) θ :=
    hda_eq (h3a.mul (hlam.pow 2)) (by simp only [Nat.cast_ofNat]; ring)
  have h4 : HasDerivAt (fun t => 3 * (zArc t) ^ 2 * lam t)
      (6 * zArc θ * (Complex.I * zArc θ) * lam θ + 3 * (zArc θ) ^ 2 * lam') θ :=
    hda_eq (((hz.pow 2).const_mul 3).mul hlam) (by simp only [Nat.cast_ofNat, Pi.pow_apply]; ring)
  have h5 : HasDerivAt (fun t => 3 * (zArc t) ^ 2) (6 * zArc θ * (Complex.I * zArc θ)) θ :=
    hda_eq ((hz.pow 2).const_mul 3) (by simp only [Nat.cast_ofNat]; ring)
  exact hda_eq ((((h1.add h2).sub h3).add h4).sub h5) (by unfold charPzz charPlz; ring)

lemma hasDerivAt_charPl_comp {lam : ℝ → ℂ} {θ : ℝ} {lam' : ℂ}
    (hlam : HasDerivAt lam lam' θ) :
    HasDerivAt (fun t => charPl (zArc t) (lam t))
      (charPlz (zArc θ) (lam θ) * (Complex.I * zArc θ) + charPll (zArc θ) (lam θ) * lam') θ := by
  have hz := hasDerivAt_zArc θ
  unfold charPl
  have h1 : HasDerivAt (fun t => 6 * (lam t) ^ 5) (30 * (lam θ) ^ 4 * lam') θ :=
    hda_eq ((hlam.pow 5).const_mul 6) (by simp only [Nat.cast_ofNat]; ring)
  have h2 : HasDerivAt (fun t => 5 * (zArc t + 1) * (lam t) ^ 4)
      (5 * (Complex.I * zArc θ) * (lam θ) ^ 4 + 5 * (zArc θ + 1) * (4 * (lam θ) ^ 3 * lam')) θ :=
    hda_eq (((hz.add_const 1).const_mul 5).mul (hlam.pow 4)) (by simp only [Nat.cast_ofNat])
  have h3 : HasDerivAt (fun t => 3 * (zArc t) ^ 2 * (lam t) ^ 2)
      (6 * zArc θ * (Complex.I * zArc θ) * (lam θ) ^ 2 + 3 * (zArc θ) ^ 2 * (2 * lam θ * lam')) θ :=
    hda_eq (((hz.pow 2).const_mul 3).mul (hlam.pow 2)) (by simp only [Nat.cast_ofNat, Pi.pow_apply]; ring)
  have h4a : HasDerivAt (fun t => (zArc t) ^ 3 + (zArc t) ^ 2)
      (3 * (zArc θ) ^ 2 * (Complex.I * zArc θ) + 2 * zArc θ * (Complex.I * zArc θ)) θ :=
    hda_eq ((hz.pow 3).add (hz.pow 2)) (by simp only [Nat.cast_ofNat]; ring)
  have h4 : HasDerivAt (fun t => 2 * ((zArc t) ^ 3 + (zArc t) ^ 2) * lam t)
      (2 * (3 * (zArc θ) ^ 2 * (Complex.I * zArc θ) + 2 * zArc θ * (Complex.I * zArc θ)) * lam θ +
        2 * ((zArc θ) ^ 3 + (zArc θ) ^ 2) * lam') θ :=
    hda_eq ((h4a.const_mul 2).mul hlam) rfl
  have h5 : HasDerivAt (fun t => (zArc t) ^ 3) (3 * (zArc θ) ^ 2 * (Complex.I * zArc θ)) θ :=
    hda_eq (hz.pow 3) (by simp only [Nat.cast_ofNat])
  exact hda_eq ((((h1.sub h2).add h3).sub h4).add h5) (by unfold charPlz charPll; ring)

lemma matB_row_sum_mul {X Y : Matrix (Fin 6) (Fin 6) ℂ} {cX cY : ℝ} (hcY : 0 ≤ cY)
    (hX : ∀ i : Fin 6, ∑ k : Fin 6, ‖X i k‖ ≤ cX)
    (hY : ∀ k : Fin 6, ∑ j : Fin 6, ‖Y k j‖ ≤ cY) (i : Fin 6) :
    ∑ j : Fin 6, ‖(X * Y) i j‖ ≤ cX * cY := by
  calc ∑ j : Fin 6, ‖(X * Y) i j‖
      ≤ ∑ j : Fin 6, ∑ k : Fin 6, ‖X i k‖ * ‖Y k j‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [Matrix.mul_apply]
        calc ‖∑ k : Fin 6, X i k * Y k j‖
            ≤ ∑ k : Fin 6, ‖X i k * Y k j‖ := norm_sum_le _ _
          _ = ∑ k : Fin 6, ‖X i k‖ * ‖Y k j‖ := Finset.sum_congr rfl (fun k _ => norm_mul _ _)
    _ = ∑ k : Fin 6, ‖X i k‖ * ∑ j : Fin 6, ‖Y k j‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ k : Fin 6, ‖X i k‖ * cY :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hY k) (norm_nonneg _))
    _ = (∑ k : Fin 6, ‖X i k‖) * cY := (Finset.sum_mul _ _ _).symm
    _ ≤ cX * cY := mul_le_mul_of_nonneg_right (hX i) hcY

lemma mat_pow_entry_bound_of_sq {X : Matrix (Fin 6) (Fin 6) ℂ} {rB M : ℝ}
    (hrB : 0 < rB) (hM : 0 ≤ M)
    (hX : ∀ i : Fin 6, ∑ j : Fin 6, ‖X i j‖ ≤ M)
    (hX2 : ∀ i : Fin 6, ∑ j : Fin 6, ‖(X ^ 2) i j‖ ≤ rB ^ 2) :
    ∀ m : ℕ, 1 ≤ m → ∀ i j : Fin 6, ‖(X ^ m) i j‖ ≤ max 1 (M / rB) * rB ^ m := by
  have heven : ∀ q : ℕ, ∀ i : Fin 6, ∑ j : Fin 6, ‖(X ^ (2 * q)) i j‖ ≤ rB ^ (2 * q) := by
    intro q
    induction q with
    | zero =>
      intro i
      simp only [mul_zero, pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ q ih =>
      intro i
      rw [Nat.mul_succ, pow_add, pow_add]
      exact matB_row_sum_mul (pow_nonneg hrB.le 2) ih hX2 i
  intro m hm i j
  have hsingle : ‖(X ^ m) i j‖ ≤ ∑ k : Fin 6, ‖(X ^ m) i k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg _) (Finset.mem_univ j)
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h2q : q + q = 2 * q := by omega
    rw [h2q] at hsingle ⊢
    have h1 := le_trans hsingle (heven q i)
    calc ‖(X ^ (2 * q)) i j‖ ≤ 1 * rB ^ (2 * q) := by linarith
      _ ≤ max 1 (M / rB) * rB ^ (2 * q) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hrB.le _)
  · rw [pow_succ] at hsingle ⊢
    have hrow : ∑ k : Fin 6, ‖(X ^ (2 * q) * X) i k‖ ≤ rB ^ (2 * q) * M :=
      matB_row_sum_mul hM (heven q) hX i
    have h1 := le_trans hsingle hrow
    have hEq : rB ^ (2 * q) * M = (M / rB) * (rB ^ (2 * q) * rB) := by
      field_simp [ne_of_gt hrB]
    rw [hEq] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem exists_local_branch :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi / 2 ∧
      ∃ lam : ℝ → ℂ,
        lam 0 = (lam0 : ℂ) ∧
        ContinuousOn lam (Set.Icc (-δ) δ) ∧
        (∀ θ ∈ Set.Icc (-δ) δ,
          charP (zArc θ) (lam θ) = 0 ∧
          (195 / 100 : ℝ) ≤ ‖lam θ‖ ∧
          ‖lam θ / (lam0 : ℂ)‖ ≤ Real.exp (-(sig2 / 4) * θ ^ 2) ∧
          dotVW (zArc θ) (lam θ) ≠ 0) ∧
        (∃ C_R : ℝ, 0 < C_R ∧ ∀ θ ∈ Set.Icc (-δ) δ, ∀ m : ℕ,
          ‖(matA (zArc θ) ^ m) 3 5 - lam θ ^ m * projPi (zArc θ) (lam θ) 3 5‖ ≤
            C_R * ((185 / 100 : ℝ) ^ m)) ∧
        (∃ C_B : ℝ, 0 < C_B ∧ ∀ θ ∈ Set.Icc (-δ) δ, ∀ m : ℕ, 1 ≤ m →
          ‖Matrix.trace (matB (zArc θ) (lam θ) ^ m)‖ ≤ C_B * ((185 / 100 : ℝ) ^ m)) ∧
        (∃ M_Pi : ℝ, 0 < M_Pi ∧ ∀ θ ∈ Set.Icc (-δ) δ,
          ‖projPi (zArc θ) (lam θ) 3 5‖ ≤ M_Pi) ∧
        (∀ s : ℝ, Tendsto (fun L : ℕ =>
            Complex.exp (-(L : ℂ) * (((s / Real.sqrt L : ℝ) : ℂ) * Complex.I / 2)) *
              (lam (s / Real.sqrt L) / (lam0 : ℂ)) ^ L)
          atTop (𝓝 (Complex.exp ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ)))) := by
  let c0 : ℂ := charPl (z0 : ℂ) (lam0 : ℂ)
  have hc0 : c0 ≠ 0 := charPl_z0_lam0_ne
  -- Step 1: Contraction neighborhood via continuity of 1 - charQw / c0
  let Fq : ℝ × ℂ × ℂ → ℂ := fun p => 1 - charQw (zArc p.1) p.2.1 p.2.2 / c0
  have hFq_cont : Continuous Fq := by
    unfold Fq charQw
    have hz : Continuous (fun p : ℝ × ℂ × ℂ => zArc p.1) := continuous_zArc.comp continuous_fst
    have hw1 : Continuous (fun p : ℝ × ℂ × ℂ => p.2.1) := continuous_fst.comp continuous_snd
    have hw2 : Continuous (fun p : ℝ × ℂ × ℂ => p.2.2) := continuous_snd.comp continuous_snd
    fun_prop
  have hFq0 : Fq (0, (lam0 : ℂ), (lam0 : ℂ)) = 0 := by
    simp only [Fq, zArc_zero, charQw_diag, c0, div_self hc0, sub_self]
  obtain ⟨ε1, hε1, hFq_le⟩ :=
    Metric.continuousAt_iff.mp hFq_cont.continuousAt (1 / 2) (by norm_num)
  let r : ℝ := min (ε1 / 2) (1 / 100)
  have hr_pos : 0 < r := lt_min (half_pos hε1) (by norm_num)
  have hr_lt_ε1 : r < ε1 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε1)
  have hr_le_cent : r ≤ 1 / 100 := min_le_right _ _
  -- Step 2: Shrink δ1 so T_θ(lam0) stays inside closedBall lam0 (r / 2)
  have hP0_cont : Continuous (fun θ : ℝ => charP (zArc θ) (lam0 : ℂ) / c0) := by
    unfold charP
    have hz := continuous_zArc
    fun_prop
  have hP0_zero : charP (zArc 0) (lam0 : ℂ) / c0 = 0 := by
    simp [zArc_zero, charP_z0_lam0]
  obtain ⟨δ1_raw, hδ1_raw, hP0_le⟩ :=
    Metric.continuousAt_iff.mp hP0_cont.continuousAt (r / 2) (half_pos hr_pos)
  let δ1 : ℝ := min (min (δ1_raw / 2) (ε1 / 2)) (Real.pi / 4)
  have hδ1_pos : 0 < δ1 :=
    lt_min (lt_min (half_pos hδ1_raw) (half_pos hε1)) (by linarith [Real.pi_pos])
  have hδ1_lt_raw : δ1 < δ1_raw :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ1_raw)
  have hδ1_lt_ε1 : δ1 < ε1 :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hε1)
  have hδ1_le_pi : δ1 ≤ Real.pi / 4 := min_le_right _ _
  -- Contraction bound on closedBall (lam0 : ℂ) r for |θ| ≤ δ1
  have hFq_ball : ∀ θ : ℝ, |θ| ≤ δ1 →
      ∀ w1 w2 : ℂ, w1 ∈ Metric.closedBall (lam0 : ℂ) r → w2 ∈ Metric.closedBall (lam0 : ℂ) r →
        ‖1 - charQw (zArc θ) w1 w2 / c0‖ ≤ 1 / 2 := by
    intro θ hθ w1 w2 hw1 hw2
    have hdist : dist (θ, w1, w2) (0, (lam0 : ℂ), (lam0 : ℂ)) < ε1 := by
      rw [Prod.dist_eq, Prod.dist_eq]
      rw [Real.dist_eq, sub_zero]
      simp only [Metric.mem_closedBall] at hw1 hw2
      exact max_lt (lt_of_le_of_lt hθ hδ1_lt_ε1)
        (max_lt (lt_of_le_of_lt hw1 hr_lt_ε1) (lt_of_le_of_lt hw2 hr_lt_ε1))
    have h := hFq_le hdist
    rw [hFq0, dist_zero_right] at h
    exact le_of_lt h
  -- Step 3: Banach fixed point on closedBall (lam0 : ℂ) r for each θ ∈ [-δ1, δ1]
  let Bball := Metric.closedBall (lam0 : ℂ) r
  have : CompleteSpace Bball := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty Bball := ⟨⟨(lam0 : ℂ), Metric.mem_closedBall_self hr_pos.le⟩⟩
  let Tmap (θ : ℝ) (hθ : |θ| ≤ δ1) : Bball → Bball := fun w =>
    ⟨w.1 - charP (zArc θ) w.1 / c0, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : (w.1 - charP (zArc θ) w.1 / c0) - (lam0 : ℂ) =
          (w.1 - (lam0 : ℂ)) * (1 - charQw (zArc θ) w.1 (lam0 : ℂ) / c0) -
            charP (zArc θ) (lam0 : ℂ) / c0 := by
        have h1 := charP_sub_eq (zArc θ) (zArc θ) w.1 (lam0 : ℂ)
        simp only [sub_self, zero_mul, add_zero] at h1
        have h2 : charP (zArc θ) w.1 =
            (w.1 - (lam0 : ℂ)) * charQw (zArc θ) w.1 (lam0 : ℂ) + charP (zArc θ) (lam0 : ℂ) := by
          linear_combination h1
        rw [h2]; ring
      rw [hsub]
      have hq := hFq_ball θ hθ w.1 (lam0 : ℂ) w.2 (Metric.mem_closedBall_self hr_pos.le)
      have hw_le : ‖w.1 - (lam0 : ℂ)‖ ≤ r := by
        have h1 : dist w.1 (lam0 : ℂ) ≤ r := Metric.mem_closedBall.mp w.2
        rwa [dist_eq_norm] at h1
      have h0 : ‖charP (zArc θ) (lam0 : ℂ) / c0‖ ≤ r / 2 := by
        have hdist : dist θ 0 < δ1_raw := by
          rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hθ hδ1_lt_raw
        have h := hP0_le hdist
        rw [hP0_zero, dist_zero_right] at h
        exact le_of_lt h
      calc ‖(w.1 - (lam0 : ℂ)) * (1 - charQw (zArc θ) w.1 (lam0 : ℂ) / c0) -
              charP (zArc θ) (lam0 : ℂ) / c0‖
          ≤ ‖(w.1 - (lam0 : ℂ)) * (1 - charQw (zArc θ) w.1 (lam0 : ℂ) / c0)‖ +
              ‖charP (zArc θ) (lam0 : ℂ) / c0‖ := norm_sub_le _ _
        _ = ‖w.1 - (lam0 : ℂ)‖ * ‖1 - charQw (zArc θ) w.1 (lam0 : ℂ) / c0‖ +
              ‖charP (zArc θ) (lam0 : ℂ) / c0‖ := by rw [norm_mul]
        _ ≤ r * (1 / 2) + r / 2 := by
            have := mul_le_mul hw_le hq (norm_nonneg _) hr_pos.le
            linarith
        _ = r := by ring⟩
  have hT_contr : ∀ θ (hθ : |θ| ≤ δ1), ContractingWith (1 / 2 : NNReal) (Tmap θ hθ) := by
    intro θ hθ
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro w1 w2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    dsimp only [Tmap]
    have hdiff : (w1.1 - charP (zArc θ) w1.1 / c0) - (w2.1 - charP (zArc θ) w2.1 / c0) =
        (w1.1 - w2.1) * (1 - charQw (zArc θ) w1.1 w2.1 / c0) := by
      have h1 := charP_sub_eq (zArc θ) (zArc θ) w1.1 w2.1
      simp only [sub_self, zero_mul, add_zero] at h1
      have h2 : charP (zArc θ) w1.1 - charP (zArc θ) w2.1 =
          (w1.1 - w2.1) * charQw (zArc θ) w1.1 w2.1 := h1
      have : (w1.1 - charP (zArc θ) w1.1 / c0) - (w2.1 - charP (zArc θ) w2.1 / c0) =
          (w1.1 - w2.1) - (charP (zArc θ) w1.1 - charP (zArc θ) w2.1) / c0 := by ring
      rw [this, h2]; ring
    rw [hdiff, norm_mul]
    have hq := hFq_ball θ hθ w1.1 w2.1 w1.2 w2.2
    push_cast
    have := mul_le_mul_of_nonneg_left hq (norm_nonneg (w1.1 - w2.1))
    linarith
  let lam : ℝ → ℂ := fun θ =>
    if hθ : |θ| ≤ δ1 then (ContractingWith.fixedPoint (Tmap θ hθ) (hT_contr θ hθ)).1
    else (lam0 : ℂ)
  have hlam_ball : ∀ θ : ℝ, |θ| ≤ δ1 → lam θ ∈ Metric.closedBall (lam0 : ℂ) r := by
    intro θ hθ; simp only [lam, dif_pos hθ]
    exact (ContractingWith.fixedPoint (Tmap θ hθ) (hT_contr θ hθ)).2
  have hlam_root : ∀ θ : ℝ, |θ| ≤ δ1 → charP (zArc θ) (lam θ) = 0 := by
    intro θ hθ
    have hfp := ContractingWith.fixedPoint_isFixedPt (hT_contr θ hθ)
    have hval := congrArg Subtype.val hfp
    have hlam_eq : lam θ = (ContractingWith.fixedPoint (Tmap θ hθ) (hT_contr θ hθ)).1 := by
      simp only [lam, dif_pos hθ]
    dsimp only [Tmap] at hval
    rw [← hlam_eq] at hval
    have hdiv : charP (zArc θ) (lam θ) / c0 = 0 := by linear_combination -hval
    exact (div_eq_zero_iff.mp hdiv).resolve_right hc0
  have hlam_zero : lam 0 = (lam0 : ℂ) := by
    have h0 : |(0 : ℝ)| ≤ δ1 := by simp [hδ1_pos.le]
    simp only [lam, dif_pos h0]
    have hfp0 : Function.IsFixedPt (Tmap 0 h0) ⟨(lam0 : ℂ), Metric.mem_closedBall_self hr_pos.le⟩ := by
      apply Subtype.ext
      change (lam0 : ℂ) - charP (zArc 0) (lam0 : ℂ) / c0 = (lam0 : ℂ)
      simp [zArc_zero, charP_z0_lam0]
    have huniq := ContractingWith.fixedPoint_unique (hT_contr 0 h0) hfp0
    exact (congrArg Subtype.val huniq).symm
  -- Basic norm / slitPlane properties on [-δ1, δ1]
  have hlam_norm_ge : ∀ θ : ℝ, |θ| ≤ δ1 → (195 / 100 : ℝ) ≤ ‖lam θ‖ := by
    intro θ hθ
    have hb : ‖lam θ - (lam0 : ℂ)‖ ≤ 1 / 100 :=
      le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hlam_ball θ hθ) hr_le_cent
    have htri : ‖(lam0 : ℂ)‖ - ‖lam θ‖ ≤ ‖lam θ - (lam0 : ℂ)‖ := by
      have := norm_sub_norm_le (lam0 : ℂ) (lam θ)
      rwa [norm_sub_rev] at this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos lam0_pos] at htri
    linarith [lam0_bounds.1]
  have hlam_slit : ∀ θ : ℝ, |θ| ≤ δ1 → lam θ / (lam0 : ℂ) ∈ Complex.slitPlane := by
    intro θ hθ
    rw [Complex.mem_slitPlane_iff]
    left
    have hb : ‖lam θ - (lam0 : ℂ)‖ ≤ 1 / 100 :=
      le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hlam_ball θ hθ) hr_le_cent
    have hre : |(lam θ - (lam0 : ℂ)).re| ≤ 1 / 100 := le_trans (Complex.abs_re_le_norm _) hb
    have hre_ge : 1 ≤ (lam θ).re := by
      rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hre
      linarith [lam0_bounds.1]
    have hdiv_re : (lam θ / (lam0 : ℂ)).re = (lam θ).re / lam0 := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hdiv_re]
    exact div_pos (by linarith) lam0_pos
  -- Step 4: Continuity of lam on [-δ1, δ1]
  have hlam_cont : ContinuousOn lam (Set.Icc (-δ1) δ1) := by
    intro θ hθ
    have hθa : |θ| ≤ δ1 := abs_le.mpr hθ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- Bound ‖lam t - lam θ‖ ≤ 2 * ‖zArc t - zArc θ‖ * ‖charQz (zArc t) (zArc θ) (lam θ) / c0‖
    have hQz_cont : Continuous (fun t : ℝ => charQz (zArc t) (zArc θ) (lam θ) / c0) := by
      unfold charQz; have := continuous_zArc; fun_prop
    have hM_bound : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc (-δ1) δ1,
        ‖charQz (zArc t) (zArc θ) (lam θ) / c0‖ ≤ M := by
      have hcomp : IsCompact (Set.Icc (-δ1) δ1) := isCompact_Icc
      obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn hQz_cont.continuousOn
      exact ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
        fun t ht => le_trans (hM0 t ht) (le_max_left _ _)⟩
    obtain ⟨M, hM, hQz_le⟩ := hM_bound
    obtain ⟨η, hη, hz_close⟩ :=
      Metric.continuousAt_iff.mp (continuous_zArc.continuousAt (x := θ)) (ε / (4 * M)) (by positivity)
    refine ⟨η, hη, ?_⟩
    intro t ht hdt
    have hta : |t| ≤ δ1 := abs_le.mpr ht
    have hPdiff := charP_sub_eq (zArc t) (zArc θ) (lam t) (lam θ)
    rw [hlam_root t hta, hlam_root θ hθa, sub_self] at hPdiff
    have hQw_ge : (1 / 2 : ℝ) ≤ ‖charQw (zArc t) (lam t) (lam θ) / c0‖ := by
      have h1 := hFq_ball t hta (lam t) (lam θ) (hlam_ball t hta) (hlam_ball θ hθa)
      have h2 : 1 - ‖charQw (zArc t) (lam t) (lam θ) / c0‖ ≤ ‖1 - charQw (zArc t) (lam t) (lam θ) / c0‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (charQw (zArc t) (lam t) (lam θ) / c0)
      linarith
    have heq : (lam t - lam θ) * (charQw (zArc t) (lam t) (lam θ) / c0) =
        -((zArc t - zArc θ) * (charQz (zArc t) (zArc θ) (lam θ) / c0)) := by
      have : (lam t - lam θ) * charQw (zArc t) (lam t) (lam θ) =
          -((zArc t - zArc θ) * charQz (zArc t) (zArc θ) (lam θ)) := by
        linear_combination -hPdiff
      calc (lam t - lam θ) * (charQw (zArc t) (lam t) (lam θ) / c0)
          = ((lam t - lam θ) * charQw (zArc t) (lam t) (lam θ)) / c0 := by ring
        _ = (-((zArc t - zArc θ) * charQz (zArc t) (zArc θ) (lam θ))) / c0 := by rw [this]
        _ = -((zArc t - zArc θ) * (charQz (zArc t) (zArc θ) (lam θ) / c0)) := by ring
    have hnorm_eq := congrArg norm heq
    rw [norm_mul, norm_neg, norm_mul] at hnorm_eq
    have hz_lt : ‖zArc t - zArc θ‖ < ε / (4 * M) := by
      simpa [dist_eq_norm] using hz_close hdt
    have hQ_le := hQz_le t ht
    rw [dist_eq_norm]
    have hprod_le : ‖zArc t - zArc θ‖ * ‖charQz (zArc t) (zArc θ) (lam θ) / c0‖ ≤
        (ε / (4 * M)) * M :=
      mul_le_mul hz_lt.le hQ_le (norm_nonneg _) (by positivity)
    have h1 : (1 / 2 : ℝ) * ‖lam t - lam θ‖ ≤ ‖lam t - lam θ‖ * ‖charQw (zArc t) (lam t) (lam θ) / c0‖ := by
      have := mul_le_mul_of_nonneg_left hQw_ge (norm_nonneg (lam t - lam θ))
      linarith
    have h2 : (ε / (4 * M)) * M = ε / 4 := by field_simp [ne_of_gt hM]
    linarith
  -- Step 5: Exact HasDerivAt for lam on (-δ1, δ1)
  have hcharPl_ne : ∀ θ : ℝ, |θ| ≤ δ1 → charPl (zArc θ) (lam θ) ≠ 0 := by
    intro θ hθ h0
    have h1 := hFq_ball θ hθ (lam θ) (lam θ) (hlam_ball θ hθ) (hlam_ball θ hθ)
    rw [charQw_diag, h0, zero_div, sub_zero, norm_one] at h1
    norm_num at h1
  let lamDeriv : ℝ → ℂ := fun θ =>
    -(Complex.I * zArc θ * charPz (zArc θ) (lam θ)) / charPl (zArc θ) (lam θ)
  have hlam_deriv : ∀ θ ∈ Set.Ioo (-δ1) δ1, HasDerivAt lam (lamDeriv θ) θ := by
    intro θ hθ
    have hθa : |θ| ≤ δ1 := abs_le.mpr ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
    rw [hasDerivAt_iff_tendsto_slope]
    have hnhds : Set.Ioo (-δ1) δ1 ∈ 𝓝 θ := Ioo_mem_nhds hθ.1 hθ.2
    have hlam_ca : ContinuousAt lam θ := hlam_cont.continuousAt (Icc_mem_nhds hθ.1 hθ.2)
    have hslope_eq : slope lam θ =ᶠ[𝓝[≠] θ] fun t =>
        -(slope zArc θ t * charQz (zArc t) (zArc θ) (lam θ) / charQw (zArc t) (lam t) (lam θ)) := by
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht hne
      have hta : |t| ≤ δ1 := abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hQw_ne : charQw (zArc t) (lam t) (lam θ) ≠ 0 := by
        intro h0
        have h1 := hFq_ball t hta (lam t) (lam θ) (hlam_ball t hta) (hlam_ball θ hθa)
        rw [h0, zero_div, sub_zero, norm_one] at h1
        norm_num at h1
      have hPdiff := charP_sub_eq (zArc t) (zArc θ) (lam t) (lam θ)
      rw [hlam_root t hta, hlam_root θ hθa, sub_self] at hPdiff
      have hlin : (lam t - lam θ) * charQw (zArc t) (lam t) (lam θ) =
          -((zArc t - zArc θ) * charQz (zArc t) (zArc θ) (lam θ)) := by
        linear_combination -hPdiff
      simp only [slope_def_module, Complex.real_smul]
      have hdiv : lam t - lam θ =
          -((zArc t - zArc θ) * charQz (zArc t) (zArc θ) (lam θ)) / charQw (zArc t) (lam t) (lam θ) := by
        rw [eq_div_iff hQw_ne]; exact hlin
      rw [hdiv]
      ring
    rw [tendsto_congr' hslope_eq]
    have hz_tend : Tendsto (slope zArc θ) (𝓝[≠] θ) (𝓝 (Complex.I * zArc θ)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_zArc θ))
    have hQz_tend : Tendsto (fun t => charQz (zArc t) (zArc θ) (lam θ)) (𝓝[≠] θ)
        (𝓝 (charPz (zArc θ) (lam θ))) := by
      have h1 : ContinuousAt (fun t => charQz (zArc t) (zArc θ) (lam θ)) θ := by
        unfold charQz; have := continuous_zArc; fun_prop
      rw [← charQz_diag]
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have hQw_tend : Tendsto (fun t => charQw (zArc t) (lam t) (lam θ)) (𝓝[≠] θ)
        (𝓝 (charPl (zArc θ) (lam θ))) := by
      have h1 : ContinuousAt (fun t => charQw (zArc t) (lam t) (lam θ)) θ := by
        unfold charQw
        have hz := continuous_zArc.continuousAt (x := θ)
        fun_prop
      rw [← charQw_diag]
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have hquot := ((hz_tend.mul hQz_tend).div hQw_tend (hcharPl_ne θ hθa)).neg
    simpa [lamDeriv, neg_div] using hquot
  -- Step 6: Second derivative of phi(θ) = log(lam θ / lam0) - (I/2)*θ at 0
  let phi : ℝ → ℂ := fun θ => Complex.log (lam θ / (lam0 : ℂ)) - (Complex.I / 2) * (θ : ℂ)
  let phi' : ℝ → ℂ := fun θ => lamDeriv θ / lam θ - Complex.I / 2
  have hphi0 : phi 0 = 0 := by
    simp [phi, hlam_zero, div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt lam0_pos))]
  have hphi_deriv : ∀ θ ∈ Set.Ioo (-δ1) δ1, HasDerivAt phi (phi' θ) θ := by
    intro θ hθ
    have hθa : |θ| ≤ δ1 := abs_le.mpr ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
    have hl := hlam_deriv θ hθ
    have hlam0_ne : (lam0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt lam0_pos)
    have hlamθ_ne : lam θ ≠ 0 := by
      intro h0; have := hlam_norm_ge θ hθa; rw [h0, norm_zero] at this; norm_num at this
    have hdiv : HasDerivAt (fun t => lam t / (lam0 : ℂ)) (lamDeriv θ / (lam0 : ℂ)) θ :=
      hl.div_const (lam0 : ℂ)
    have hlog : HasDerivAt (fun t => Complex.log (lam t / (lam0 : ℂ)))
        ((lamDeriv θ / (lam0 : ℂ)) * (lam θ / (lam0 : ℂ))⁻¹) θ := by
      have h1 := (Complex.hasDerivAt_log (hlam_slit θ hθa)).scomp θ hdiv
      exact hda_eq h1 (by simp [smul_eq_mul])
    have hlin : HasDerivAt (fun t : ℝ => (Complex.I / 2) * (t : ℂ)) (Complex.I / 2) θ :=
      hda_eq ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I / 2)) (by simp)
    exact hda_eq (hlog.sub hlin) (by dsimp only [phi']; field_simp [hlam0_ne, hlamθ_ne])
  have hlamDeriv0 : lamDeriv 0 = Complex.I * (lam0 : ℂ) / 2 := by
    dsimp only [lamDeriv]
    rw [zArc_zero, hlam_zero]
    have hs := saddle_z0_lam0_C
    have hPl := charPl_z0_lam0_ne
    field_simp [hPl]
    linear_combination -hs
  have hphi'0 : phi' 0 = 0 := by
    dsimp only [phi']
    rw [hlamDeriv0, hlam_zero]
    have hlam0_ne : (lam0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt lam0_pos)
    field_simp [hlam0_ne]
    ring
  have hphi'_deriv0 : HasDerivAt phi' (-(sig2 : ℂ)) 0 := by
    have hlam0_deriv : HasDerivAt lam (Complex.I * (lam0 : ℂ) / 2) 0 := by
      rw [← hlamDeriv0]; exact hlam_deriv 0 ⟨by linarith, hδ1_pos⟩
    have hz0_deriv : HasDerivAt zArc (Complex.I * (z0 : ℂ)) 0 := by
      simpa [zArc_zero] using hasDerivAt_zArc 0
    have hPz_deriv : HasDerivAt (fun t => charPz (zArc t) (lam t))
        (charPzz (z0 : ℂ) (lam0 : ℂ) * (Complex.I * (z0 : ℂ)) +
          charPlz (z0 : ℂ) (lam0 : ℂ) * (Complex.I * (lam0 : ℂ) / 2)) 0 := by
      simpa [zArc_zero, hlam_zero] using hasDerivAt_charPz_comp hlam0_deriv
    have hPl_deriv : HasDerivAt (fun t => charPl (zArc t) (lam t))
        (charPlz (z0 : ℂ) (lam0 : ℂ) * (Complex.I * (z0 : ℂ)) +
          charPll (z0 : ℂ) (lam0 : ℂ) * (Complex.I * (lam0 : ℂ) / 2)) 0 := by
      simpa [zArc_zero, hlam_zero] using hasDerivAt_charPl_comp hlam0_deriv
    have hnum : HasDerivAt (fun t => -(Complex.I * zArc t * charPz (zArc t) (lam t)))
        ((z0 : ℂ) * charPz (z0 : ℂ) (lam0 : ℂ) +
          (z0 : ℂ) ^ 2 * charPzz (z0 : ℂ) (lam0 : ℂ) +
          (lam0 : ℂ) * (z0 : ℂ) / 2 * charPlz (z0 : ℂ) (lam0 : ℂ)) 0 := by
      have h1 := ((hz0_deriv.const_mul Complex.I).mul hPz_deriv).neg
      have hd : -(Complex.I * (Complex.I * (z0 : ℂ)) * charPz (zArc 0) (lam 0) +
          Complex.I * zArc 0 * (charPzz (z0 : ℂ) (lam0 : ℂ) * (Complex.I * (z0 : ℂ)) +
            charPlz (z0 : ℂ) (lam0 : ℂ) * (Complex.I * (lam0 : ℂ) / 2))) =
        (z0 : ℂ) * charPz (z0 : ℂ) (lam0 : ℂ) +
          (z0 : ℂ) ^ 2 * charPzz (z0 : ℂ) (lam0 : ℂ) +
          (lam0 : ℂ) * (z0 : ℂ) / 2 * charPlz (z0 : ℂ) (lam0 : ℂ) := by
        rw [zArc_zero, hlam_zero]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [hd] at h1
      exact h1
    have hden : HasDerivAt (fun t => lam t * charPl (zArc t) (lam t))
        (Complex.I * ((lam0 : ℂ) / 2 * charPl (z0 : ℂ) (lam0 : ℂ) +
          (lam0 : ℂ) * (z0 : ℂ) * charPlz (z0 : ℂ) (lam0 : ℂ) +
          (lam0 : ℂ) ^ 2 / 2 * charPll (z0 : ℂ) (lam0 : ℂ))) 0 := by
      have h1 := hlam0_deriv.mul hPl_deriv
      have hd : Complex.I * (lam0 : ℂ) / 2 * charPl (zArc 0) (lam 0) +
          lam 0 * (charPlz (z0 : ℂ) (lam0 : ℂ) * (Complex.I * (z0 : ℂ)) +
            charPll (z0 : ℂ) (lam0 : ℂ) * (Complex.I * (lam0 : ℂ) / 2)) =
        Complex.I * ((lam0 : ℂ) / 2 * charPl (z0 : ℂ) (lam0 : ℂ) +
          (lam0 : ℂ) * (z0 : ℂ) * charPlz (z0 : ℂ) (lam0 : ℂ) +
          (lam0 : ℂ) ^ 2 / 2 * charPll (z0 : ℂ) (lam0 : ℂ)) := by
        rw [zArc_zero, hlam_zero]
        ring
      rw [hd] at h1
      exact h1
    have hden_ne : (lam0 : ℂ) * charPl (z0 : ℂ) (lam0 : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt lam0_pos)) charPl_z0_lam0_ne
    have hquot := (hnum.div hden (by simpa [zArc_zero, hlam_zero] using hden_ne)).sub_const (Complex.I / 2)
    have hfn_eq : phi' = fun t => -(Complex.I * zArc t * charPz (zArc t) (lam t)) /
        (lam t * charPl (zArc t) (lam t)) - Complex.I / 2 := by
      ext t; simp only [phi', lamDeriv, div_div, mul_comm]
    rw [hfn_eq]
    have hd : (((z0 : ℂ) * charPz (z0 : ℂ) (lam0 : ℂ) +
            (z0 : ℂ) ^ 2 * charPzz (z0 : ℂ) (lam0 : ℂ) +
            (lam0 : ℂ) * (z0 : ℂ) / 2 * charPlz (z0 : ℂ) (lam0 : ℂ)) *
          (lam 0 * charPl (zArc 0) (lam 0)) -
        -(Complex.I * zArc 0 * charPz (zArc 0) (lam 0)) *
          (Complex.I * ((lam0 : ℂ) / 2 * charPl (z0 : ℂ) (lam0 : ℂ) +
            (lam0 : ℂ) * (z0 : ℂ) * charPlz (z0 : ℂ) (lam0 : ℂ) +
            (lam0 : ℂ) ^ 2 / 2 * charPll (z0 : ℂ) (lam0 : ℂ)))) /
        (lam 0 * charPl (zArc 0) (lam 0)) ^ 2 = -(sig2 : ℂ) := by
      rw [zArc_zero, hlam_zero]
      unfold sig2
      push_cast
      rw [← charPll_ofReal, ← charPlz_ofReal, ← charPzz_ofReal, ← charPz_ofReal, ← charPl_ofReal]
      have hs := saddle_z0_lam0_C
      have hzPz : (z0 : ℂ) * charPz (z0 : ℂ) (lam0 : ℂ) =
          -((lam0 : ℂ) / 2) * charPl (z0 : ℂ) (lam0 : ℂ) := by
        linear_combination (1 / 2 : ℂ) * hs
      have hlam0_ne : (lam0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt lam0_pos)
      have hPl_ne : charPl (z0 : ℂ) (lam0 : ℂ) ≠ 0 := charPl_z0_lam0_ne
      rw [mul_assoc Complex.I (z0 : ℂ), hzPz]
      field_simp [hlam0_ne, hPl_ne]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hd] at hquot
    exact hquot
  -- Step 7: 2nd-order Taylor bound for phi via Mean Value Inequality
  have hphi_taylor : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < δ1 ∧
      ∀ θ : ℝ, |θ| ≤ η → ‖phi θ + ((sig2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ ≤ ε * θ ^ 2 := by
    intro ε hε
    have hlim := hasDerivAt_iff_isLittleO.mp hphi'_deriv0
    rw [Asymptotics.isLittleO_iff] at hlim
    have hev := hlim hε
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨η0, hη0, hη0_spec⟩ := hev
    let η := min (η0 / 2) (δ1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hη0) (half_pos hδ1_pos)
    have hη_lt_δ1 : η < δ1 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ1_pos)
    have hη_lt_η0 : η < η0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη0)
    refine ⟨η, hη_pos, hη_lt_δ1, ?_⟩
    intro θ hθη
    let ψ : ℝ → ℂ := fun t => phi t + ((sig2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2
    have hψ_deriv : ∀ t ∈ Set.uIcc 0 θ, HasDerivAt ψ (phi' t + (sig2 : ℂ) * (t : ℂ)) t := by
      intro t ht
      have ht_abs : |t| ≤ |θ| := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          [exact ⟨by linarith [abs_nonneg θ, le_abs_self θ], le_trans h2 (le_abs_self θ)⟩;
           exact ⟨by linarith [neg_abs_le θ], by linarith [abs_nonneg θ]⟩]
      have ht_oo : t ∈ Set.Ioo (-δ1) δ1 := by
        have hlt : |t| < δ1 := lt_of_le_of_lt (le_trans ht_abs hθη) hη_lt_δ1
        exact abs_lt.mp hlt
      have h1 := hphi_deriv t ht_oo
      have h2 : HasDerivAt (fun s : ℝ => ((sig2 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2) ((sig2 : ℂ) * (t : ℂ)) t := by
        have hsq := (Complex.ofRealCLM.hasDerivAt (x := t)).pow 2
        have hmul := hsq.const_mul ((sig2 / 2 : ℝ) : ℂ)
        exact hda_eq hmul (by
          simp only [Complex.ofRealCLM_apply, Nat.cast_ofNat, mul_one, Complex.ofReal_div,
            Complex.ofReal_ofNat, Complex.ofReal_one]
          ring)
      exact h1.add h2
    have hbound : ∀ t ∈ Set.uIcc 0 θ, ‖deriv ψ t‖ ≤ ε * |θ| := by
      intro t ht
      have ht_abs : |t| ≤ |θ| := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          [exact ⟨by linarith [abs_nonneg θ, le_abs_self θ], le_trans h2 (le_abs_self θ)⟩;
           exact ⟨by linarith [neg_abs_le θ], by linarith [abs_nonneg θ]⟩]
      rw [(hψ_deriv t ht).deriv]
      have ht_η0 : dist t 0 < η0 := by
        rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (le_trans ht_abs hθη) hη_lt_η0
      have hspec := hη0_spec ht_η0
      simp only [hphi'0, sub_zero, Complex.real_smul, Real.norm_eq_abs] at hspec
      have heq : phi' t + (sig2 : ℂ) * (t : ℂ) = phi' t - (t : ℂ) * -(sig2 : ℂ) := by ring
      rw [heq]
      exact le_trans hspec (mul_le_mul_of_nonneg_left ht_abs hε.le)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hψ_deriv t ht).differentiableAt) hbound (convex_uIcc 0 θ)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have hψ0 : ψ 0 = 0 := by simp [ψ, hphi0]
    rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    calc ‖phi θ + ((sig2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖
        ≤ ε * |θ| * |θ| := hmvt
      _ = ε * θ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  -- Step 8: Gaussian upper bound ‖lam θ / lam0‖ ≤ exp(-(sig2/4) θ^2) on [-δ2, δ2]
  obtain ⟨δ2, hδ2_pos, hδ2_lt_δ1, hphi_q⟩ := hphi_taylor (sig2 / 4) (by linarith [sig2_pos])
  -- Step 9: Continuity of dotVW, projPi, matB, matB^2 at 0 to pick final δ ∈ (0, δ2]
  have hdot_cont : ContinuousOn (fun θ => dotVW (zArc θ) (lam θ)) (Set.Icc (-δ1) δ1) := by
    intro θ hθ
    have hθa : |θ| ≤ δ1 := abs_le.mpr hθ
    have hz_ne : zArc θ ≠ 0 := zArc_ne_zero θ
    have hl_ne : lam θ ≠ 0 := by
      intro h0; have := hlam_norm_ge θ hθa; rw [h0, norm_zero] at this; norm_num at this
    have hsum_eq : (fun t => dotVW (zArc t) (lam t)) =
        (fun t => lvec (zArc t) (lam t) 0 * rvec (zArc t) (lam t) 0 +
          lvec (zArc t) (lam t) 1 * rvec (zArc t) (lam t) 1 +
          lvec (zArc t) (lam t) 2 * rvec (zArc t) (lam t) 2 +
          lvec (zArc t) (lam t) 3 * rvec (zArc t) (lam t) 3 +
          lvec (zArc t) (lam t) 4 * rvec (zArc t) (lam t) 4 +
          lvec (zArc t) (lam t) 5 * rvec (zArc t) (lam t) 5) := by
      ext t; unfold dotVW; rw [Fin.sum_univ_six]
    rw [hsum_eq]
    have hz_c := continuous_zArc.continuousWithinAt (s := Set.Icc (-δ1) δ1) (x := θ)
    have hl_c := hlam_cont θ hθ
    have hrc : ∀ i : Fin 6, ContinuousWithinAt (fun t => rvec (zArc t) (lam t) i) (Set.Icc (-δ1) δ1) θ := by
      have hv1 : ContinuousWithinAt (fun t => (lam t - 1) / zArc t) (Set.Icc (-δ1) δ1) θ :=
        (hl_c.sub continuousWithinAt_const).div hz_c hz_ne
      have hv2 : ContinuousWithinAt (fun t => (lam t - zArc t) * ((lam t - 1) / zArc t)) (Set.Icc (-δ1) δ1) θ :=
        (hl_c.sub hz_c).mul hv1
      have hv3 : ContinuousWithinAt (fun t => (lam t * ((lam t - zArc t) * ((lam t - 1) / zArc t)) - 1) / zArc t)
          (Set.Icc (-δ1) δ1) θ :=
        ((hl_c.mul hv2).sub continuousWithinAt_const).div hz_c hz_ne
      have hv4 : ContinuousWithinAt (fun t => (lam t * ((lam t * ((lam t - zArc t) * ((lam t - 1) / zArc t)) - 1) / zArc t) -
          (lam t - zArc t) * ((lam t - 1) / zArc t)) / zArc t) (Set.Icc (-δ1) δ1) θ :=
        ((hl_c.mul hv3).sub hv2).div hz_c hz_ne
      have hv5 : ContinuousWithinAt (fun t => 1 / lam t) (Set.Icc (-δ1) δ1) θ :=
        continuousWithinAt_const.div hl_c hl_ne
      intro i; unfold rvec
      fin_cases i
      · exact continuousWithinAt_const
      · exact hv1
      · exact hv2
      · exact hv3
      · exact hv4
      · exact hv5
    have hwc : ∀ i : Fin 6, ContinuousWithinAt (fun t => lvec (zArc t) (lam t) i) (Set.Icc (-δ1) δ1) θ := by
      have hw3 : ContinuousWithinAt (fun t => lam t ^ 2 / zArc t) (Set.Icc (-δ1) δ1) θ :=
        (hl_c.pow 2).div hz_c hz_ne
      have hw2 : ContinuousWithinAt (fun t => lam t ^ 3 / zArc t ^ 2) (Set.Icc (-δ1) δ1) θ :=
        (hl_c.pow 3).div (hz_c.pow 2) (pow_ne_zero 2 hz_ne)
      have hw1 : ContinuousWithinAt (fun t => lam t * (lam t ^ 3 / zArc t ^ 2) - lam t ^ 2 / zArc t)
          (Set.Icc (-δ1) δ1) θ :=
        (hl_c.mul hw2).sub hw3
      have hw0 : ContinuousWithinAt (fun t => lam t * (lam t * (lam t ^ 3 / zArc t ^ 2) - lam t ^ 2 / zArc t) / zArc t -
          (lam t * (lam t ^ 3 / zArc t ^ 2) - lam t ^ 2 / zArc t) - lam t) (Set.Icc (-δ1) δ1) θ :=
        (((hl_c.mul hw1).div hz_c hz_ne).sub hw1).sub hl_c
      intro i; unfold lvec
      fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
      · exact hl_c
      · exact continuousWithinAt_const
    have h0 := (hwc 0).mul (hrc 0)
    have h1 := (hwc 1).mul (hrc 1)
    have h2 := (hwc 2).mul (hrc 2)
    have h3 := (hwc 3).mul (hrc 3)
    have h4 := (hwc 4).mul (hrc 4)
    have h5 := (hwc 5).mul (hrc 5)
    exact ((((h0.add h1).add h2).add h3).add h4).add h5
  have hdot0_ne : dotVW (zArc 0) (lam 0) ≠ 0 := by
    rw [zArc_zero, hlam_zero, dotVW_ofReal, Complex.ofReal_ne_zero]
    linarith [dot0_pos]
  have hdot_ca0 : ContinuousAt (fun θ => dotVW (zArc θ) (lam θ)) 0 :=
    hdot_cont.continuousAt (Icc_mem_nhds (by linarith) hδ1_pos)
  obtain ⟨δ3, hδ3_pos, hdot_ne_ball⟩ :=
    Metric.continuousAt_iff.mp hdot_ca0 (‖dotVW (zArc 0) (lam 0)‖ / 2)
      (half_pos (norm_pos_iff.mpr hdot0_ne))
  let δ3' := min δ2 (δ3 / 2)
  have hδ3'_pos : 0 < δ3' := lt_min hδ2_pos (half_pos hδ3_pos)
  have hdot_ne_on : ∀ θ ∈ Set.Icc (-δ3') δ3', dotVW (zArc θ) (lam θ) ≠ 0 := by
    intro θ hθ h0
    have hdt : dist θ 0 < δ3 := by
      rw [Real.dist_eq, sub_zero]
      have h1 : |θ| ≤ δ3' := abs_le.mpr hθ
      have h2 : δ3' < δ3 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ3_pos)
      exact lt_of_le_of_lt h1 h2
    have h := hdot_ne_ball hdt
    rw [h0, dist_zero_left] at h
    linarith [norm_pos_iff.mpr hdot0_ne]
  -- Continuity of matB and matB^2 at 0
  have hPi_cont_at0 : ∀ i j : Fin 6, ContinuousAt (fun θ => projPi (zArc θ) (lam θ) i j) 0 := by
    intro i j
    have hz_c := continuous_zArc.continuousAt (x := 0)
    have hl_c := hlam_cont.continuousAt (Icc_mem_nhds (by linarith) hδ1_pos)
    have hz0ne : zArc 0 ≠ 0 := zArc_ne_zero 0
    have hl0ne : lam 0 ≠ 0 := by rw [hlam_zero]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt lam0_pos)
    unfold projPi
    simp only [Matrix.of_apply]
    have hr_c : ContinuousAt (fun θ => rvec (zArc θ) (lam θ) i) 0 := by
      unfold rvec
      fin_cases i <;> (dsimp only; fun_prop (disch := simp [hz0ne, hl0ne]))
    have hw_c : ContinuousAt (fun θ => lvec (zArc θ) (lam θ) j) 0 := by
      unfold lvec
      fin_cases j <;> (dsimp only; fun_prop (disch := simp [hz0ne]))
    exact (hr_c.mul hw_c).div hdot_ca0 hdot0_ne
  have hB_cont_at0 : ∀ i j : Fin 6, ContinuousAt (fun θ => matB (zArc θ) (lam θ) i j) 0 := by
    intro i j
    have hz_c := continuous_zArc.continuousAt (x := 0)
    have hl_c := hlam_cont.continuousAt (Icc_mem_nhds (by linarith) hδ1_pos)
    have hA_c : ContinuousAt (fun θ => matA (zArc θ) i j) 0 := by
      unfold matA; simp only [Matrix.of_apply]
      split_ifs <;> fun_prop
    exact hA_c.sub (hl_c.mul (hPi_cont_at0 i j))
  have hB2_entry_cont : ∀ i j : Fin 6, ContinuousAt (fun θ => (matB (zArc θ) (lam θ) ^ 2) i j) 0 := by
    intro i j
    have hsq : (fun θ => (matB (zArc θ) (lam θ) ^ 2) i j) =
        (fun θ => matB (zArc θ) (lam θ) i 0 * matB (zArc θ) (lam θ) 0 j +
          matB (zArc θ) (lam θ) i 1 * matB (zArc θ) (lam θ) 1 j +
          matB (zArc θ) (lam θ) i 2 * matB (zArc θ) (lam θ) 2 j +
          matB (zArc θ) (lam θ) i 3 * matB (zArc θ) (lam θ) 3 j +
          matB (zArc θ) (lam θ) i 4 * matB (zArc θ) (lam θ) 4 j +
          matB (zArc θ) (lam θ) i 5 * matB (zArc θ) (lam θ) 5 j) := by
      ext θ; simp [sq, Matrix.mul_apply, Fin.sum_univ_six]
    rw [hsq]
    exact ((((((hB_cont_at0 i 0).mul (hB_cont_at0 0 j)).add ((hB_cont_at0 i 1).mul (hB_cont_at0 1 j))).add
      ((hB_cont_at0 i 2).mul (hB_cont_at0 2 j))).add ((hB_cont_at0 i 3).mul (hB_cont_at0 3 j))).add
      ((hB_cont_at0 i 4).mul (hB_cont_at0 4 j))).add ((hB_cont_at0 i 5).mul (hB_cont_at0 5 j))
  have hB2_row_cont : ∀ i : Fin 6,
      ContinuousAt (fun θ => ∑ j : Fin 6, ‖(matB (zArc θ) (lam θ) ^ 2) i j‖) 0 := by
    intro i
    have heq : (fun θ => ∑ j : Fin 6, ‖(matB (zArc θ) (lam θ) ^ 2) i j‖) =
        (fun θ => ‖(matB (zArc θ) (lam θ) ^ 2) i 0‖ + ‖(matB (zArc θ) (lam θ) ^ 2) i 1‖ +
          ‖(matB (zArc θ) (lam θ) ^ 2) i 2‖ + ‖(matB (zArc θ) (lam θ) ^ 2) i 3‖ +
          ‖(matB (zArc θ) (lam θ) ^ 2) i 4‖ + ‖(matB (zArc θ) (lam θ) ^ 2) i 5‖) := by
      ext θ; rw [Fin.sum_univ_six]
    rw [heq]
    exact (((((hB2_entry_cont i 0).norm.add (hB2_entry_cont i 1).norm).add
      (hB2_entry_cont i 2).norm).add (hB2_entry_cont i 3).norm).add
      (hB2_entry_cont i 4).norm).add (hB2_entry_cont i 5).norm
  have hB_row_cont : ∀ i : Fin 6,
      ContinuousAt (fun θ => ∑ j : Fin 6, ‖matB (zArc θ) (lam θ) i j‖) 0 := by
    intro i
    have heq : (fun θ => ∑ j : Fin 6, ‖matB (zArc θ) (lam θ) i j‖) =
        (fun θ => ‖matB (zArc θ) (lam θ) i 0‖ + ‖matB (zArc θ) (lam θ) i 1‖ +
          ‖matB (zArc θ) (lam θ) i 2‖ + ‖matB (zArc θ) (lam θ) i 3‖ +
          ‖matB (zArc θ) (lam θ) i 4‖ + ‖matB (zArc θ) (lam θ) i 5‖) := by
      ext θ; rw [Fin.sum_univ_six]
    rw [heq]
    exact (((((hB_cont_at0 i 0).norm.add (hB_cont_at0 i 1).norm).add
      (hB_cont_at0 i 2).norm).add (hB_cont_at0 i 3).norm).add
      (hB_cont_at0 i 4).norm).add (hB_cont_at0 i 5).norm
  -- Pick δ ∈ (0, δ3'] so all 6 row sums of |B^2| ≤ (185/100)^2, all 6 row sums of |B| ≤ M_B, and |Pi[3,5]| ≤ M_Pi
  have hB2_ev : ∀ i : Fin 6, ∀ᶠ θ in 𝓝 (0 : ℝ),
      ∑ j : Fin 6, ‖(matB (zArc θ) (lam θ) ^ 2) i j‖ ≤ ((185 / 100 : ℝ) ^ 2) := by
    intro i
    have hlt : ∑ j : Fin 6, ‖(matB (zArc 0) (lam 0) ^ 2) i j‖ < ((185 / 100 : ℝ) ^ 2) := by
      rw [zArc_zero, hlam_zero]
      have := B0_sq_row_sum_lt i
      linarith
    exact (hB2_row_cont i).eventually (ge_mem_nhds hlt)
  let M_B : ℝ := 1 + ∑ i : Fin 6, ∑ j : Fin 6, ‖matB (z0 : ℂ) (lam0 : ℂ) i j‖
  have hMB_pos : 0 < M_B := by
    have : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, ‖matB (z0 : ℂ) (lam0 : ℂ) i j‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    linarith
  have hB_ev : ∀ i : Fin 6, ∀ᶠ θ in 𝓝 (0 : ℝ),
      ∑ j : Fin 6, ‖matB (zArc θ) (lam θ) i j‖ ≤ M_B := by
    intro i
    have hlt : ∑ j : Fin 6, ‖matB (zArc 0) (lam 0) i j‖ < M_B := by
      rw [zArc_zero, hlam_zero]
      have hsingle : ∑ j : Fin 6, ‖matB (z0 : ℂ) (lam0 : ℂ) i j‖ ≤
          ∑ a : Fin 6, ∑ j : Fin 6, ‖matB (z0 : ℂ) (lam0 : ℂ) a j‖ :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
      linarith
    exact (hB_row_cont i).eventually (ge_mem_nhds hlt)
  let M_Pi : ℝ := 1 + ‖projPi (z0 : ℂ) (lam0 : ℂ) 3 5‖
  have hMPi_pos : 0 < M_Pi := by linarith [norm_nonneg (projPi (z0 : ℂ) (lam0 : ℂ) 3 5)]
  have hPi_ev : ∀ᶠ θ in 𝓝 (0 : ℝ), ‖projPi (zArc θ) (lam θ) 3 5‖ ≤ M_Pi := by
    have hlt : ‖projPi (zArc 0) (lam 0) 3 5‖ < M_Pi := by
      rw [zArc_zero, hlam_zero]; linarith
    exact (hPi_cont_at0 3 5).norm.eventually (ge_mem_nhds hlt)
  have hall_ev : ∀ᶠ θ in 𝓝 (0 : ℝ),
      (∀ i : Fin 6, ∑ j : Fin 6, ‖(matB (zArc θ) (lam θ) ^ 2) i j‖ ≤ ((185 / 100 : ℝ) ^ 2)) ∧
      (∀ i : Fin 6, ∑ j : Fin 6, ‖matB (zArc θ) (lam θ) i j‖ ≤ M_B) ∧
      ‖projPi (zArc θ) (lam θ) 3 5‖ ≤ M_Pi :=
    (Filter.eventually_all.mpr hB2_ev).and ((Filter.eventually_all.mpr hB_ev).and hPi_ev)
  rw [Metric.eventually_nhds_iff] at hall_ev
  obtain ⟨δ4, hδ4_pos, hδ4_spec⟩ := hall_ev
  let δ : ℝ := min δ3' (δ4 / 2)
  have hδ_pos : 0 < δ := lt_min hδ3'_pos (half_pos hδ4_pos)
  have hδ_le_δ3' : δ ≤ δ3' := min_le_left _ _
  have hδ_le_δ2 : δ ≤ δ2 := le_trans hδ_le_δ3' (min_le_left _ _)
  have hδ_le_δ1 : δ ≤ δ1 := le_trans hδ_le_δ2 (le_of_lt hδ2_lt_δ1)
  have hδ_le_pi2 : δ ≤ Real.pi / 2 := by linarith [hδ_le_δ1, hδ1_le_pi, Real.pi_pos]
  have hδ_lt_δ4 : δ < δ4 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ4_pos)
  let C_B0 : ℝ := max 1 (M_B / (185 / 100 : ℝ))
  have hCB0_pos : 0 < C_B0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ, hδ_pos, hδ_le_pi2, lam, hlam_zero,
    hlam_cont.mono (Set.Icc_subset_Icc (by linarith) hδ_le_δ1), ?_, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    have hθa : |θ| ≤ δ := abs_le.mpr hθ
    have hθ1 : |θ| ≤ δ1 := le_trans hθa hδ_le_δ1
    have hθ2 : |θ| ≤ δ2 := le_trans hθa hδ_le_δ2
    have hθ3' : θ ∈ Set.Icc (-δ3') δ3' := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine ⟨hlam_root θ hθ1, hlam_norm_ge θ hθ1, ?_, hdot_ne_on θ hθ3'⟩
    -- ‖lam θ / lam0‖ = exp((phi θ).re) ≤ exp(-(sig2/4) θ^2)
    have hne : lam θ / (lam0 : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (hlam_slit θ hθ1)
    have hexp : ‖lam θ / (lam0 : ℂ)‖ = Real.exp (phi θ).re := by
      have h1 : Complex.exp (Complex.log (lam θ / (lam0 : ℂ))) = lam θ / (lam0 : ℂ) :=
        Complex.exp_log hne
      have hre : (phi θ).re = (Complex.log (lam θ / (lam0 : ℂ))).re := by
        simp [phi, Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
      rw [hre, ← Complex.norm_exp, h1]
    rw [hexp]
    apply Real.exp_le_exp.mpr
    have hq := hphi_q θ hθ2
    have hre_le : (phi θ + ((sig2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2).re ≤ (sig2 / 4) * θ ^ 2 :=
      le_trans (Complex.re_le_norm _) hq
    have hre_eq : (phi θ + ((sig2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2).re = (phi θ).re + (sig2 / 2) * θ ^ 2 := by
      have hsq : ((θ : ℂ) ^ 2) = ((θ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.add_re, hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  · -- C_R bound on ‖(matA (zArc θ) ^ m) 3 5 - lam θ ^ m * projPi (zArc θ) (lam θ) 3 5‖
    refine ⟨max C_B0 M_Pi, lt_of_lt_of_le hCB0_pos (le_max_left _ _), ?_⟩
    intro θ hθ m
    have hθa : |θ| ≤ δ := abs_le.mpr hθ
    have hθ1 : |θ| ≤ δ1 := le_trans hθa hδ_le_δ1
    have hθ3' : θ ∈ Set.Icc (-δ3') δ3' := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hspec := hδ4_spec (by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hθa hδ_lt_δ4)
    cases m with
    | zero =>
      simp only [pow_zero, one_mul, Matrix.one_apply, show (3 : Fin 6) ≠ 5 by decide, ite_false,
        zero_sub, norm_neg, mul_one]
      exact le_trans hspec.2.2 (le_max_right _ _)
    | succ m =>
      have hl_ne : lam θ ≠ 0 := by
        intro h0; have := hlam_norm_ge θ hθ1; rw [h0, norm_zero] at this; norm_num at this
      have hdec := matA_pow_decomp (zArc_ne_zero θ) hl_ne (hlam_root θ hθ1)
        (hdot_ne_on θ hθ3') (m + 1) (Nat.succ_pos m)
      have hsub : (matA (zArc θ) ^ (m + 1)) 3 5 - lam θ ^ (m + 1) * projPi (zArc θ) (lam θ) 3 5 =
          (matB (zArc θ) (lam θ) ^ (m + 1)) 3 5 := by
        rw [hdec]; simp
      rw [hsub]
      have hB := mat_pow_entry_bound_of_sq (by norm_num : (0 : ℝ) < 185 / 100) hMB_pos.le
        hspec.2.1 hspec.1 (m + 1) (Nat.succ_pos m) 3 5
      exact le_trans hB (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · -- C_B bound on trace (matB^m) for m ≥ 1
    refine ⟨6 * C_B0, by positivity, ?_⟩
    intro θ hθ m hm
    have hθa : |θ| ≤ δ := abs_le.mpr hθ
    have hspec := hδ4_spec (by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hθa hδ_lt_δ4)
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    calc ‖∑ i : Fin 6, (matB (zArc θ) (lam θ) ^ m) i i‖
        ≤ ∑ i : Fin 6, ‖(matB (zArc θ) (lam θ) ^ m) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 6, C_B0 * ((185 / 100 : ℝ) ^ m) :=
          Finset.sum_le_sum (fun i _ =>
            mat_pow_entry_bound_of_sq (by norm_num : (0 : ℝ) < 185 / 100) hMB_pos.le
              hspec.2.1 hspec.1 m hm i i)
      _ = 6 * C_B0 * ((185 / 100 : ℝ) ^ m) := by simp; ring
  · -- M_Pi bound on projPi 3 5
    refine ⟨M_Pi, hMPi_pos, ?_⟩
    intro θ hθ
    have hθa : |θ| ≤ δ := abs_le.mpr hθ
    exact (hδ4_spec (by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hθa hδ_lt_δ4)).2.2
  · -- Pointwise convergence exp(-L * (s/√L) * I / 2) * (lam(s/√L)/lam0)^L → exp(-(sig2/2) * s^2)
    intro s
    have harg_tend : Tendsto (fun L : ℕ => (L : ℂ) * phi (s / Real.sqrt L)) atTop
        (𝓝 ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let ε' : ℝ := ε / (2 * (s ^ 2 + 1))
      have hε' : 0 < ε' := by positivity
      obtain ⟨η, hη_pos, hη_lt, hη_spec⟩ := hphi_taylor ε' hε'
      have hsqrt_tend : Tendsto (fun L : ℕ => |s| / Real.sqrt L) atTop (𝓝 0) := by
        have h1 : Tendsto (fun L : ℕ => Real.sqrt L) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.div_atTop h1
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hsqrt_tend) η hη_pos
      refine ⟨max N0 1, ?_⟩
      intro L hL
      have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hdist := hN0 L (le_trans (le_max_left _ _) hL)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have hθ_le : |s / Real.sqrt L| ≤ η := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hLpos)]
        exact le_of_lt hdist
      have hT := hη_spec (s / Real.sqrt L) hθ_le
      have hsq_eq : (s / Real.sqrt L) ^ 2 = s ^ 2 / (L : ℝ) := by
        rw [div_pow, Real.sq_sqrt hLpos.le]
      have hdiff_eq : (L : ℂ) * phi (s / Real.sqrt L) - ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ) =
          (L : ℂ) * (phi (s / Real.sqrt L) + ((sig2 / 2 : ℝ) : ℂ) * ((s / Real.sqrt L : ℝ) : ℂ) ^ 2) := by
        have hsqC : (((s / Real.sqrt L : ℝ) : ℂ) ^ 2) = (((s ^ 2 / (L : ℝ) : ℝ) : ℂ)) := by
          rw [← hsq_eq]; push_cast; rfl
        rw [hsqC]
        push_cast
        have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hLne]
        ring
      rw [dist_eq_norm, hdiff_eq, norm_mul, Complex.norm_natCast]
      calc (L : ℝ) * ‖phi (s / Real.sqrt L) + ((sig2 / 2 : ℝ) : ℂ) * ((s / Real.sqrt L : ℝ) : ℂ) ^ 2‖
          ≤ (L : ℝ) * (ε' * (s / Real.sqrt L) ^ 2) := mul_le_mul_of_nonneg_left hT hLpos.le
        _ = ε' * s ^ 2 := by rw [hsq_eq]; field_simp [ne_of_gt hLpos]
        _ < ε := by
            dsimp only [ε']
            have hlt : s ^ 2 / (2 * (s ^ 2 + 1)) < 1 :=
              (div_lt_one (by positivity)).mpr (by linarith [sq_nonneg s])
            have heq : ε / (2 * (s ^ 2 + 1)) * s ^ 2 = ε * (s ^ 2 / (2 * (s ^ 2 + 1))) := by ring
            rw [heq]
            exact mul_lt_of_lt_one_right hε hlt
    have hexp_tend := (Complex.continuous_exp.tendsto _).comp harg_tend
    refine hexp_tend.congr' ?_
    have hsqrt_tend : Tendsto (fun L : ℕ => |s| / Real.sqrt L) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℕ => Real.sqrt L) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop h1
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hsqrt_tend) δ1 hδ1_pos
    filter_upwards [Filter.eventually_ge_atTop (max N0 1)] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hL)
    have hdist := hN0 L (le_trans (le_max_left _ _) hL)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hθ1 : |s / Real.sqrt L| ≤ δ1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hLpos)]; exact le_of_lt hdist
    have hne : lam (s / Real.sqrt L) / (lam0 : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero (hlam_slit _ hθ1)
    dsimp only [Function.comp_apply, phi]
    rw [mul_sub, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_log hne,
      div_eq_mul_inv, ← Complex.exp_neg, mul_comm]
    congr 2
    ring

/-! ### Section 5: Rank-1 Convolution Error, Gaussian Dominated Convergence, and Final Proof -/

lemma hockey_stick {k : ℕ} (hk : 1 ≤ k) :
    ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), Nat.choose (M - m + k - 1) (k - 1) = Nat.choose (M + k) k := by
  intro M
  induction M with
  | zero =>
    simp [Nat.choose_self]
  | succ M ih =>
    have hsplit : Finset.range (M + 2) = insert 0 ((Finset.range (M + 1)).image (· + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx; cases x with
        | zero => exact Or.inl rfl
        | succ x => exact Or.inr ⟨x, by omega, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    have hshift : ∑ x ∈ Finset.range (M + 1), Nat.choose (M + 1 - (x + 1) + k - 1) (k - 1) =
        Nat.choose (M + k) k := by
      have : ∀ x ∈ Finset.range (M + 1), M + 1 - (x + 1) + k - 1 = M - x + k - 1 := fun x _ => by omega
      rw [Finset.sum_congr rfl (fun x hx => by rw [this x hx])]
      exact ih
    rw [hshift]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h0 : M + 1 - 0 + (k' + 1) - 1 = M + (k' + 1) := by omega
    have h1 : M + 1 + (k' + 1) = (M + (k' + 1)) + 1 := by omega
    have hk' : k'.succ - 1 = k' := rfl
    have hk'2 : k'.succ = k' + 1 := rfl
    rw [h0, h1, hk', hk'2, Nat.choose_succ_succ]

lemma compSum_geom {k : ℕ} (hk : 1 ≤ k) :
    ∀ (M : ℕ) (p lam : ℂ),
      compSum k M (fun m => p * lam ^ m) =
        (Nat.choose (M + k - 1) (k - 1) : ℂ) * p ^ k * lam ^ M := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro M p lam
    cases k with
    | zero =>
      simp only [compSum, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [Finset.sum_eq_single M]
      · simp
      · intro m hm hne
        have : M - m ≠ 0 := by have := Finset.mem_range.mp hm; omega
        simp [this]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self M))).elim
    | succ k =>
      rw [compSum]
      have hterm : ∀ m ∈ Finset.range (M + 1),
          p * lam ^ m * compSum (k + 1) (M - m) (fun r => p * lam ^ r) =
            (Nat.choose (M - m + (k + 1) - 1) k : ℂ) * (p ^ (k + 2) * lam ^ M) := by
        intro m hm
        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [ih (Nat.succ_pos k) (M - m) p lam, Nat.add_sub_cancel]
        have hpow : lam ^ m * lam ^ (M - m) = lam ^ M := by rw [← pow_add, Nat.add_sub_of_le hmM]
        calc p * lam ^ m * ((Nat.choose (M - m + (k + 1) - 1) k : ℂ) * p ^ (k + 1) * lam ^ (M - m))
            = (Nat.choose (M - m + (k + 1) - 1) k : ℂ) * ((p * p ^ (k + 1)) * (lam ^ m * lam ^ (M - m))) := by ring
          _ = (Nat.choose (M - m + (k + 1) - 1) k : ℂ) * (p ^ (k + 2) * lam ^ M) := by
              rw [hpow, ← pow_succ']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum]
      have hhs := hockey_stick (show 1 ≤ k + 1 by omega) M
      simp only [Nat.add_sub_cancel] at hhs ⊢
      rw [hhs]
      have hM : M + (k + 1 + 1) - 1 = M + (k + 1) := by omega
      rw [hM]; ring

lemma choose_add_le_pow (k M : ℕ) : (Nat.choose (M + k) k : ℝ) ≤ ((M + 1 : ℝ) ^ k) * ((k + 1 : ℝ) ^ k) := by
  have h1 : Nat.choose (M + k) k ≤ (M + k) ^ k := Nat.choose_le_pow (M + k) k
  have h2 : (M + k : ℝ) ≤ (M + 1 : ℝ) * (k + 1 : ℝ) := by
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  calc (Nat.choose (M + k) k : ℝ)
      ≤ ((M + k : ℕ) : ℝ) ^ k := by exact_mod_cast h1
    _ = ((M : ℝ) + (k : ℝ)) ^ k := by push_cast; rfl
    _ ≤ ((M + 1 : ℝ) * (k + 1 : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h2 k
    _ = ((M + 1 : ℝ) ^ k) * ((k + 1 : ℝ) ^ k) := mul_pow _ _ _

lemma sum_poly_geom_bound (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ G : ℝ, 0 < G ∧ ∀ M : ℕ, ∑ t ∈ Finset.range (M + 1), ((t + 1 : ℝ) ^ k) * q ^ t ≤ G := by
  let q2 : ℝ := (1 + q) / 2
  have hq2_gt : q < q2 := by dsimp only [q2]; linarith
  have hq2_lt : q2 < 1 := by dsimp only [q2]; linarith
  have hq2_pos : 0 < q2 := lt_trans hq0 hq2_gt
  let r : ℝ := q2 / q
  have hr1 : 1 < r := (one_lt_div hq0).mpr hq2_gt
  have htend : Tendsto (fun t : ℕ => ((t + 1 : ℝ) ^ k) / r ^ t) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt k hr1
    have hshift : Tendsto (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ k / r ^ (t + 1)) atTop (𝓝 0) :=
      h0.comp (tendsto_add_atTop_nat 1)
    have hmul := hshift.const_mul r
    rw [mul_zero] at hmul
    refine hmul.congr ?_
    intro t
    have hrne : r ≠ 0 := by linarith
    push_cast
    rw [pow_succ]
    field_simp [hrne]
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let C : ℝ := max 1 (∑ t ∈ Finset.range N0, ((t + 1 : ℝ) ^ k) / r ^ t)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_bound : ∀ t : ℕ, ((t + 1 : ℝ) ^ k) / r ^ t ≤ C := by
    intro t
    by_cases ht : t < N0
    · have hsingle : ((t + 1 : ℝ) ^ k) / r ^ t ≤ ∑ j ∈ Finset.range N0, ((j + 1 : ℝ) ^ k) / r ^ j :=
        Finset.single_le_sum (f := fun j : ℕ => ((j + 1 : ℝ) ^ k) / r ^ j)
          (fun j _ => by positivity) (Finset.mem_range.mpr ht)
      exact le_trans hsingle (le_max_right _ _)
    · have h1 := hN0 t (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact le_trans h1.le (le_max_left _ _)
  refine ⟨C / (1 - q2), div_pos hC_pos (by linarith), ?_⟩
  intro M
  have hterm : ∀ t ∈ Finset.range (M + 1), ((t + 1 : ℝ) ^ k) * q ^ t ≤ C * q2 ^ t := by
    intro t _
    have h1 := hC_bound t
    have hr_pos : 0 < r ^ t := pow_pos (by linarith) t
    have h2 : ((t + 1 : ℝ) ^ k) ≤ C * r ^ t := (div_le_iff₀ hr_pos).mp h1
    have h3 : r ^ t * q ^ t = q2 ^ t := by
      rw [← mul_pow]; dsimp only [r]; rw [div_mul_cancel₀ _ (ne_of_gt hq0)]
    calc ((t + 1 : ℝ) ^ k) * q ^ t ≤ (C * r ^ t) * q ^ t :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hq0.le t)
      _ = C * (r ^ t * q ^ t) := by ring
      _ = C * q2 ^ t := by rw [h3]
  calc ∑ t ∈ Finset.range (M + 1), ((t + 1 : ℝ) ^ k) * q ^ t
      ≤ ∑ t ∈ Finset.range (M + 1), C * q2 ^ t := Finset.sum_le_sum hterm
    _ = C * ∑ t ∈ Finset.range (M + 1), q2 ^ t := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (1 / (1 - q2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        rw [geom_sum_eq (ne_of_lt hq2_lt)]
        have h1q : 0 < 1 - q2 := by linarith
        have heq : (q2 ^ (M + 1) - 1) / (q2 - 1) = (1 - q2 ^ (M + 1)) / (1 - q2) := by
          have : q2 - 1 = -(1 - q2) := by ring
          have : q2 ^ (M + 1) - 1 = -(1 - q2 ^ (M + 1)) := by ring
          rw [‹q2 - 1 = _›, ‹q2 ^ (M + 1) - 1 = _›, neg_div_neg_eq]
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ h1q.le
        linarith [pow_nonneg hq2_pos.le (M + 1)]
    _ = C / (1 - q2) := by ring

lemma compSum_err_bound (k : ℕ) (hk : 1 ≤ k) {P C_R ρ L0 : ℝ}
    (hP : 0 < P) (hCR : 0 < C_R) (hρ : 0 < ρ) (hρL0 : ρ < L0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (M : ℕ) (p lam : ℂ) (f : ℕ → ℂ),
        ‖p‖ ≤ P → L0 ≤ ‖lam‖ → (∀ m ≤ M, ‖f m - p * lam ^ m‖ ≤ C_R * ρ ^ m) →
        ‖compSum k M f - (Nat.choose (M + k - 1) (k - 1) : ℂ) * p ^ k * lam ^ M‖ ≤
          (if k = 1 then 0 else A * ((M + 1 : ℝ) ^ (k - 2)) * ‖lam‖ ^ M) +
          B * ((M + 1 : ℝ) ^ k) * ρ ^ M := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, C_R, le_rfl, hCR.le, ?_⟩
      intro M p lam f _ _ hR
      simp only [ite_true, zero_add, pow_one, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, one_mul]
      have hcs : compSum 1 M f = f M := by
        simp only [compSum]
        rw [Finset.sum_eq_single M]
        · simp
        · intro m hm hne
          have : M - m ≠ 0 := by have := Finset.mem_range.mp hm; omega
          simp [this]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self M))).elim
      rw [hcs]
      have h1 := hR M (le_refl M)
      have hM1 : (1 : ℝ) ≤ (M + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      calc ‖f M - p * lam ^ M‖ ≤ C_R * ρ ^ M := h1
        _ = C_R * 1 * ρ ^ M := by ring
        _ ≤ C_R * (M + 1 : ℝ) * ρ ^ M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 hCR.le) (pow_nonneg hρ.le M)
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      obtain ⟨A0, B0, hA0, hB0, hIH⟩ := ih hk1
      let q : ℝ := ρ / L0
      have hL0 : 0 < L0 := lt_trans hρ hρL0
      have hq0 : 0 < q := div_pos hρ hL0
      have hq1 : q < 1 := (div_lt_one hL0).mpr hρL0
      obtain ⟨G0, hG0, hG0_bound⟩ := sum_poly_geom_bound 0 hq0 hq1
      obtain ⟨Gk, hGk, hGk_bound⟩ := sum_poly_geom_bound (k + 1) hq0 hq1
      let A1 : ℝ := P * A0 + P * B0 * Gk + C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * G0 + C_R * A0 * G0
      let B1 : ℝ := C_R * B0
      refine ⟨A1, B1, by positivity, by positivity, ?_⟩
      intro M p lam f hp hlam hR
      have hne1 : k + 1 + 1 ≠ 1 := by omega
      simp only [hne1, ite_false, Nat.add_sub_cancel]
      have hlam_pos : 0 < ‖lam‖ := lt_of_lt_of_le hL0 hlam
      have hq_le : ρ / ‖lam‖ ≤ q := div_le_div_of_nonneg_left hρ.le hL0 hlam
      let g : ℕ → ℂ := fun m => p * lam ^ m
      let R : ℕ → ℂ := fun m => f m - g m
      let Main : ℕ → ℂ := fun N => (Nat.choose (N + k) k : ℂ) * p ^ (k + 1) * lam ^ N
      let Err : ℕ → ℂ := fun N => compSum (k + 1) N f - Main N
      have hMain_sum : ∑ m ∈ Finset.range (M + 1), g m * Main (M - m) =
          (Nat.choose (M + (k + 1)) (k + 1) : ℂ) * p ^ (k + 2) * lam ^ M := by
        have h1 := compSum_geom (show 1 ≤ k + 2 by omega) M p lam
        have h2 : compSum (k + 2) M g = ∑ m ∈ Finset.range (M + 1), g m * Main (M - m) := by
          rw [compSum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          have hsub := compSum_geom hk1 (M - m) p lam
          simp only [Nat.add_sub_cancel] at hsub
          have hm_eq : M - m + (k + 1) - 1 = M - m + k := by omega
          rw [hsub, hm_eq]
        have hM2 : M + (k + 2) - 1 = M + (k + 1) := by omega
        have hk2 : k + 2 - 1 = k + 1 := by omega
        rw [← h2, h1, hM2, hk2]
      have hdiff : compSum (k + 2) M f - (Nat.choose (M + (k + 1)) (k + 1) : ℂ) * p ^ (k + 2) * lam ^ M =
          (∑ m ∈ Finset.range (M + 1), g m * Err (M - m)) +
          (∑ m ∈ Finset.range (M + 1), R m * Main (M - m)) +
          (∑ m ∈ Finset.range (M + 1), R m * Err (M - m)) := by
        rw [← hMain_sum, compSum]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        dsimp only [R, Err]
        ring
      have hM_eq : M + (k + 1 + 1) - 1 = M + (k + 1) := by omega
      rw [hM_eq]
      change ‖compSum (k + 2) M f - (Nat.choose (M + (k + 1)) (k + 1) : ℂ) * p ^ (k + 2) * lam ^ M‖ ≤
        A1 * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M + B1 * ((M + 1 : ℝ) ^ (k + 2)) * ρ ^ M
      rw [hdiff]
      have hErr_le : ∀ N ≤ M,
          ‖Err N‖ ≤ (if k = 0 then 0 else A0 * ((N + 1 : ℝ) ^ (k - 1)) * ‖lam‖ ^ N) +
            B0 * ((N + 1 : ℝ) ^ (k + 1)) * ρ ^ N := by
        intro N hNM
        have h := hIH N p lam f hp hlam (fun m hm => hR m (le_trans hm hNM))
        have h1 : (k + 1 = 1) ↔ (k = 0) := by omega
        have h2 : k + 1 - 2 = k - 1 := by omega
        have h3 : N + (k + 1) - 1 = N + k := by omega
        simpa only [Err, Main, h1, h2, h3, Nat.add_sub_cancel] using h
      -- Bound Term 1: ∑ g m * Err (M - m)
      have hT1 : ‖∑ m ∈ Finset.range (M + 1), g m * Err (M - m)‖ ≤
          (P * A0 + P * B0 * Gk) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M := by
        calc ‖∑ m ∈ Finset.range (M + 1), g m * Err (M - m)‖
            ≤ ∑ m ∈ Finset.range (M + 1), ‖g m * Err (M - m)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range (M + 1),
                (P * ‖lam‖ ^ m) * ((if k = 0 then 0 else A0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * ‖lam‖ ^ (M - m)) +
                  B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m)) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rw [norm_mul]
              have hgm : ‖g m‖ ≤ P * ‖lam‖ ^ m := by
                dsimp only [g]; rw [norm_mul, norm_pow]
                exact mul_le_mul_of_nonneg_right hp (pow_nonneg (norm_nonneg _) m)
              exact mul_le_mul hgm (hErr_le (M - m) (Nat.sub_le M m)) (norm_nonneg _) (by positivity)
          _ = (∑ m ∈ Finset.range (M + 1),
                (P * ‖lam‖ ^ m) * (if k = 0 then 0 else A0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * ‖lam‖ ^ (M - m))) +
              (∑ m ∈ Finset.range (M + 1),
                (P * ‖lam‖ ^ m) * (B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m))) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
          _ ≤ P * A0 * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M + P * B0 * Gk * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M := by
              refine add_le_add ?_ ?_
              · by_cases hk0 : k = 0
                · simp [hk0]; positivity
                · have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
                  simp only [hk0, ite_false]
                  calc ∑ m ∈ Finset.range (M + 1),
                          (P * ‖lam‖ ^ m) * (A0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * ‖lam‖ ^ (M - m))
                      ≤ ∑ _m ∈ Finset.range (M + 1), P * A0 * ((M + 1 : ℝ) ^ (k - 1)) * ‖lam‖ ^ M := by
                        refine Finset.sum_le_sum (fun m hm => ?_)
                        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                        have hpow : ‖lam‖ ^ m * ‖lam‖ ^ (M - m) = ‖lam‖ ^ M := by
                          rw [← pow_add, Nat.add_sub_of_le hmM]
                        have hMm : (((M - m : ℕ) : ℝ) + 1) ^ (k - 1) ≤ (M + 1 : ℝ) ^ (k - 1) := by
                          refine pow_le_pow_left₀ (by positivity) ?_ _
                          have : ((M - m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M m
                          linarith
                        have heq : (P * ‖lam‖ ^ m) * (A0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * ‖lam‖ ^ (M - m)) =
                            (((M - m : ℕ) : ℝ) + 1) ^ (k - 1) * (P * A0 * ‖lam‖ ^ M) := by
                          rw [← hpow]; ring
                        rw [heq]
                        have hR : P * A0 * ((M + 1 : ℝ) ^ (k - 1)) * ‖lam‖ ^ M =
                            ((M + 1 : ℝ) ^ (k - 1)) * (P * A0 * ‖lam‖ ^ M) := by ring
                        rw [hR]
                        exact mul_le_mul_of_nonneg_right hMm (by positivity)
                    _ = P * A0 * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M := by
                        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                        push_cast
                        have hkp : (M + 1 : ℝ) * (M + 1 : ℝ) ^ (k - 1) = (M + 1 : ℝ) ^ k := by
                          rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
                        calc (M + 1 : ℝ) * (P * A0 * (M + 1 : ℝ) ^ (k - 1) * ‖lam‖ ^ M)
                            = P * A0 * ((M + 1 : ℝ) * (M + 1 : ℝ) ^ (k - 1)) * ‖lam‖ ^ M := by ring
                          _ = P * A0 * (M + 1 : ℝ) ^ k * ‖lam‖ ^ M := by rw [hkp]
              · -- Reverse sum t = M - m to apply hGk_bound
                have hrev : ∑ m ∈ Finset.range (M + 1),
                      (P * ‖lam‖ ^ m) * (B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m)) ≤
                    (P * B0 * ‖lam‖ ^ M) * ∑ t ∈ Finset.range (M + 1), ((t + 1 : ℝ) ^ (k + 1)) * q ^ t := by
                  rw [Finset.mul_sum]
                  have hbij : ∑ m ∈ Finset.range (M + 1),
                        (P * ‖lam‖ ^ m) * (B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m)) =
                      ∑ t ∈ Finset.range (M + 1),
                        (P * ‖lam‖ ^ (M - t)) * (B0 * ((t + 1 : ℝ) ^ (k + 1)) * ρ ^ t) := by
                    refine Finset.sum_bij (fun m _ => M - m) ?_ ?_ ?_ ?_
                    · intro m hm; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
                    · intro m1 hm1 m2 hm2 heq
                      have := Finset.mem_range.mp hm1; have := Finset.mem_range.mp hm2; omega
                    · intro t ht; refine ⟨M - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), ?_⟩
                      have := Finset.mem_range.mp ht; omega
                    · intro m hm
                      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                      rw [Nat.sub_sub_self hmM]
                  rw [hbij]
                  refine Finset.sum_le_sum (fun t ht => ?_)
                  have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                  have hpow : ‖lam‖ ^ (M - t) * ρ ^ t = ‖lam‖ ^ M * (ρ / ‖lam‖) ^ t := by
                    rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero t hlam_pos.ne')]
                    rw [mul_assoc, mul_comm (ρ ^ t), ← mul_assoc, ← pow_add, Nat.sub_add_cancel htM]
                  have hqpow : (ρ / ‖lam‖) ^ t ≤ q ^ t := pow_le_pow_left₀ (by positivity) hq_le t
                  calc (P * ‖lam‖ ^ (M - t)) * (B0 * ((t + 1 : ℝ) ^ (k + 1)) * ρ ^ t)
                      = (P * B0 * ((t + 1 : ℝ) ^ (k + 1))) * (‖lam‖ ^ (M - t) * ρ ^ t) := by ring
                    _ = (P * B0 * ((t + 1 : ℝ) ^ (k + 1))) * (‖lam‖ ^ M * (ρ / ‖lam‖) ^ t) := by rw [hpow]
                    _ ≤ (P * B0 * ((t + 1 : ℝ) ^ (k + 1))) * (‖lam‖ ^ M * q ^ t) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqpow (by positivity)) (by positivity)
                    _ = (P * B0 * ‖lam‖ ^ M) * (((t + 1 : ℝ) ^ (k + 1)) * q ^ t) := by ring
                have h1M : (1 : ℝ) ≤ ((M + 1 : ℝ) ^ k) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
                calc ∑ m ∈ Finset.range (M + 1),
                        (P * ‖lam‖ ^ m) * (B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m))
                    ≤ (P * B0 * ‖lam‖ ^ M) * Gk := le_trans hrev (mul_le_mul_of_nonneg_left (hGk_bound M) (by positivity))
                  _ = (P * B0 * Gk) * 1 * ‖lam‖ ^ M := by ring
                  _ ≤ (P * B0 * Gk) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1M (by positivity)) (by positivity)
          _ = (P * A0 + P * B0 * Gk) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M := by ring
      -- Bound Term 2: ∑ R m * Main (M - m)
      have hT2 : ‖∑ m ∈ Finset.range (M + 1), R m * Main (M - m)‖ ≤
          (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * G0) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M := by
        calc ‖∑ m ∈ Finset.range (M + 1), R m * Main (M - m)‖
            ≤ ∑ m ∈ Finset.range (M + 1), ‖R m * Main (M - m)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range (M + 1),
                (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M) * (((m + 1 : ℝ) ^ 0) * q ^ m) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rw [norm_mul, pow_zero, one_mul]
              have hMain_norm : ‖Main (M - m)‖ ≤ ((M + 1 : ℝ) ^ k) * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ‖lam‖ ^ (M - m) := by
                dsimp only [Main]
                rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
                have hch := choose_add_le_pow k (M - m)
                have hMm : (((M - m : ℕ) : ℝ) + 1) ^ k ≤ (M + 1 : ℝ) ^ k := by
                  refine pow_le_pow_left₀ (by positivity) ?_ k
                  have : ((M - m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M m
                  linarith
                have hch2 : (Nat.choose (M - m + k) k : ℝ) ≤ ((M + 1 : ℝ) ^ k) * ((k + 1 : ℝ) ^ k) :=
                  le_trans hch (mul_le_mul_of_nonneg_right hMm (by positivity))
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hch2 (pow_le_pow_left₀ (norm_nonneg _) hp _) (by positivity) (by positivity))
                  (by positivity)
              have hRm : ‖R m‖ ≤ C_R * ρ ^ m := hR m hmM
              have hpow : ρ ^ m * ‖lam‖ ^ (M - m) = ‖lam‖ ^ M * (ρ / ‖lam‖) ^ m := by
                rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero m hlam_pos.ne')]
                rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmM, mul_comm]
              have hqpow : (ρ / ‖lam‖) ^ m ≤ q ^ m := pow_le_pow_left₀ (by positivity) hq_le m
              calc ‖R m‖ * ‖Main (M - m)‖
                  ≤ (C_R * ρ ^ m) * (((M + 1 : ℝ) ^ k) * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ‖lam‖ ^ (M - m)) :=
                    mul_le_mul hRm hMain_norm (norm_nonneg _) (by positivity)
                _ = (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ((M + 1 : ℝ) ^ k)) * (ρ ^ m * ‖lam‖ ^ (M - m)) := by ring
                _ = (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ((M + 1 : ℝ) ^ k)) * (‖lam‖ ^ M * (ρ / ‖lam‖) ^ m) := by rw [hpow]
                _ ≤ (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ((M + 1 : ℝ) ^ k)) * (‖lam‖ ^ M * q ^ m) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqpow (by positivity)) (by positivity)
                _ = (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M) * q ^ m := by ring
          _ = (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M) *
                ∑ m ∈ Finset.range (M + 1), ((m + 1 : ℝ) ^ 0) * q ^ m := (Finset.mul_sum _ _ _).symm
          _ ≤ (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M) * G0 :=
              mul_le_mul_of_nonneg_left (hG0_bound M) (by positivity)
          _ = (C_R * ((k + 1 : ℝ) ^ k) * P ^ (k + 1) * G0) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M := by ring
      -- Bound Term 3: ∑ R m * Err (M - m)
      have hT3 : ‖∑ m ∈ Finset.range (M + 1), R m * Err (M - m)‖ ≤
          (C_R * A0 * G0) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M + (C_R * B0) * ((M + 1 : ℝ) ^ (k + 2)) * ρ ^ M := by
        calc ‖∑ m ∈ Finset.range (M + 1), R m * Err (M - m)‖
            ≤ ∑ m ∈ Finset.range (M + 1), ‖R m * Err (M - m)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range (M + 1),
                (C_R * ρ ^ m) * ((if k = 0 then 0 else A0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * ‖lam‖ ^ (M - m)) +
                  B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m)) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rw [norm_mul]
              exact mul_le_mul (hR m hmM) (hErr_le (M - m) (Nat.sub_le M m)) (norm_nonneg _) (by positivity)
          _ = (∑ m ∈ Finset.range (M + 1),
                (C_R * ρ ^ m) * (if k = 0 then 0 else A0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * ‖lam‖ ^ (M - m))) +
              (∑ m ∈ Finset.range (M + 1),
                (C_R * ρ ^ m) * (B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m))) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
          _ ≤ (C_R * A0 * G0) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M + (C_R * B0) * ((M + 1 : ℝ) ^ (k + 2)) * ρ ^ M := by
              refine add_le_add ?_ ?_
              · by_cases hk0 : k = 0
                · simp [hk0]; positivity
                · simp only [hk0, ite_false]
                  have hM1 : (1 : ℝ) ≤ (M + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
                  have hpowk : (M + 1 : ℝ) ^ (k - 1) ≤ (M + 1 : ℝ) ^ k :=
                    pow_le_pow_right₀ hM1 (Nat.sub_le k 1)
                  calc ∑ m ∈ Finset.range (M + 1),
                          (C_R * ρ ^ m) * (A0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * ‖lam‖ ^ (M - m))
                      ≤ (C_R * A0 * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M) *
                          ∑ m ∈ Finset.range (M + 1), ((m + 1 : ℝ) ^ 0) * q ^ m := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_le_sum (fun m hm => ?_)
                        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                        rw [pow_zero, one_mul]
                        have hMm : (((M - m : ℕ) : ℝ) + 1) ^ (k - 1) ≤ (M + 1 : ℝ) ^ k := by
                          refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) hpowk
                          have : ((M - m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M m
                          linarith
                        have hpow : ρ ^ m * ‖lam‖ ^ (M - m) = ‖lam‖ ^ M * (ρ / ‖lam‖) ^ m := by
                          rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero m hlam_pos.ne')]
                          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmM, mul_comm]
                        have hqpow : (ρ / ‖lam‖) ^ m ≤ q ^ m := pow_le_pow_left₀ (by positivity) hq_le m
                        calc (C_R * ρ ^ m) * (A0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * ‖lam‖ ^ (M - m))
                            = (C_R * A0) * ((((M - m : ℕ) : ℝ) + 1) ^ (k - 1)) * (ρ ^ m * ‖lam‖ ^ (M - m)) := by ring
                          _ ≤ (C_R * A0) * ((M + 1 : ℝ) ^ k) * (‖lam‖ ^ M * q ^ m) := by
                              rw [hpow]
                              exact mul_le_mul (mul_le_mul_of_nonneg_left hMm (by positivity))
                                (mul_le_mul_of_nonneg_left hqpow (by positivity)) (by positivity) (by positivity)
                          _ = (C_R * A0 * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M) * q ^ m := by ring
                    _ ≤ (C_R * A0 * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M) * G0 :=
                        mul_le_mul_of_nonneg_left (hG0_bound M) (by positivity)
                    _ = (C_R * A0 * G0) * ((M + 1 : ℝ) ^ k) * ‖lam‖ ^ M := by ring
              · calc ∑ m ∈ Finset.range (M + 1),
                        (C_R * ρ ^ m) * (B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m))
                    ≤ ∑ _m ∈ Finset.range (M + 1), C_R * B0 * ((M + 1 : ℝ) ^ (k + 1)) * ρ ^ M := by
                      refine Finset.sum_le_sum (fun m hm => ?_)
                      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                      have hpow : ρ ^ m * ρ ^ (M - m) = ρ ^ M := by rw [← pow_add, Nat.add_sub_of_le hmM]
                      have hMm : (((M - m : ℕ) : ℝ) + 1) ^ (k + 1) ≤ (M + 1 : ℝ) ^ (k + 1) := by
                        refine pow_le_pow_left₀ (by positivity) ?_ _
                        have : ((M - m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M m
                        linarith
                      have heq : (C_R * ρ ^ m) * (B0 * ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * ρ ^ (M - m)) =
                          ((((M - m : ℕ) : ℝ) + 1) ^ (k + 1)) * (C_R * B0 * ρ ^ M) := by rw [← hpow]; ring
                      rw [heq]
                      have hR : C_R * B0 * ((M + 1 : ℝ) ^ (k + 1)) * ρ ^ M =
                          ((M + 1 : ℝ) ^ (k + 1)) * (C_R * B0 * ρ ^ M) := by ring
                      rw [hR]
                      exact mul_le_mul_of_nonneg_right hMm (by positivity)
                  _ = (C_R * B0) * ((M + 1 : ℝ) ^ (k + 2)) * ρ ^ M := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                      push_cast
                      rw [pow_succ]
                      ring
      have htri := norm_add_le
        ((∑ m ∈ Finset.range (M + 1), g m * Err (M - m)) + (∑ m ∈ Finset.range (M + 1), R m * Main (M - m)))
        (∑ m ∈ Finset.range (M + 1), R m * Err (M - m))
      have htri2 := norm_add_le
        (∑ m ∈ Finset.range (M + 1), g m * Err (M - m))
        (∑ m ∈ Finset.range (M + 1), R m * Main (M - m))
      dsimp only [A1, B1]
      linarith

noncomputable def mainTerm (k L : ℕ) (lam : ℝ → ℂ) (θ : ℝ) : ℂ :=
  if k = 0 then lam θ ^ L
  else ((L : ℂ) / (k : ℂ)) * (Nat.choose (L - 1) (k - 1) : ℂ) *
    (zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ) ^ k * lam θ ^ L

noncomputable def asympConst (k : ℕ) : ℝ :=
  lam0 * (2 * z0 * projPiR z0 lam0 3 5 / lam0) ^ k /
    (4 * Real.sqrt (Real.pi * sig2) * (Nat.factorial k : ℝ))

lemma asympConst_pos (k : ℕ) : 0 < asympConst k := by
  unfold asympConst
  have h1 : 0 < lam0 := lam0_pos
  have h2 : 0 < z0 := z0_pos
  have h3 : 0 < projPiR z0 lam0 3 5 := lt_trans (by norm_num) Pi0_35_pos
  have h4 : 0 < Real.pi := Real.pi_pos
  have h5 : 0 < sig2 := lt_trans (by norm_num) sig2_pos
  have h6 : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity

lemma tendsto_choose_ratio (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
        let L := 2 * n + 1
        ((L : ℝ) / (k : ℝ)) * (Nat.choose (L - 1) (k - 1) : ℝ) / ((L : ℝ) ^ k))
      atTop (𝓝 ((1 : ℝ) / (Nat.factorial k : ℝ))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hprod_tend : Tendsto (fun n : ℕ =>
      ∏ i ∈ Finset.range j, (((2 * n + 1 : ℝ) - 1 - (i : ℝ)) / (2 * n + 1 : ℝ))) atTop (𝓝 1) := by
    rw [show (𝓝 (1 : ℝ)) = 𝓝 (∏ _i ∈ Finset.range j, (1 : ℝ)) by simp]
    refine tendsto_finsetProd (Finset.range j) (fun i _ => ?_)
    have hdiv : Tendsto (fun n : ℕ => ((1 + (i : ℝ)) / (2 * n + 1 : ℝ))) atTop (𝓝 0) := by
      have hinf : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hinf
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hscaled := hprod_tend.div_const (Nat.factorial (j + 1) : ℝ)
  refine hscaled.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (j + 1)] with n hn
  dsimp only
  have hL_ge : j + 1 ≤ 2 * n + 1 := by omega
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * n) j
  have hdesc_prod : ((Nat.descFactorial (2 * n) j : ℕ) : ℝ) =
      ∏ i ∈ Finset.range j, ((2 * n + 1 : ℝ) - 1 - (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hilt : i < j := Finset.mem_range.mp hi
    have hle : i ≤ 2 * n := by omega
    rw [Nat.cast_sub hle]
    push_cast; ring
  have hchoose_eq : (Nat.choose (2 * n) j : ℝ) =
      (∏ i ∈ Finset.range j, ((2 * n + 1 : ℝ) - 1 - (i : ℝ))) / (Nat.factorial j : ℝ) := by
    have hfac_ne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [eq_div_iff hfac_ne, ← hdesc_prod]
    have hC : ((Nat.choose (2 * n) j * Nat.factorial j : ℕ) : ℝ) = ((Nat.descFactorial (2 * n) j : ℕ) : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans hdesc.symm
    push_cast at hC
    exact hC
  have hL_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfacj_ne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac_succ : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
    exact_mod_cast Nat.factorial_succ j
  have hsub2n : 2 * n + 1 - 1 = 2 * n := by omega
  have hsubk : j + 1 - 1 = j := by omega
  rw [hsub2n, hsubk, hchoose_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    hfac_succ]
  push_cast
  rw [pow_succ']
  field_simp [hL_ne, hj1_ne, hfacj_ne]

lemma continuousOn_projPi_35 {δ : ℝ} {lam : ℝ → ℂ}
    (hlam_cont : ContinuousOn lam (Set.Icc (-δ) δ))
    (hlam_ne : ∀ θ ∈ Set.Icc (-δ) δ, lam θ ≠ 0)
    (hdot_ne : ∀ θ ∈ Set.Icc (-δ) δ, dotVW (zArc θ) (lam θ) ≠ 0) :
    ContinuousOn (fun θ => projPi (zArc θ) (lam θ) 3 5) (Set.Icc (-δ) δ) := by
  intro θ hθ
  have hz_ne : zArc θ ≠ 0 := zArc_ne_zero θ
  have hl_ne : lam θ ≠ 0 := hlam_ne θ hθ
  have hd_ne : dotVW (zArc θ) (lam θ) ≠ 0 := hdot_ne θ hθ
  have hz_c := continuous_zArc.continuousWithinAt (s := Set.Icc (-δ) δ) (x := θ)
  have hl_c := hlam_cont θ hθ
  have hrc : ∀ i : Fin 6, ContinuousWithinAt (fun t => rvec (zArc t) (lam t) i) (Set.Icc (-δ) δ) θ := by
    have hv1 : ContinuousWithinAt (fun t => (lam t - 1) / zArc t) (Set.Icc (-δ) δ) θ :=
      (hl_c.sub continuousWithinAt_const).div hz_c hz_ne
    have hv2 : ContinuousWithinAt (fun t => (lam t - zArc t) * ((lam t - 1) / zArc t)) (Set.Icc (-δ) δ) θ :=
      (hl_c.sub hz_c).mul hv1
    have hv3 : ContinuousWithinAt (fun t => (lam t * ((lam t - zArc t) * ((lam t - 1) / zArc t)) - 1) / zArc t)
        (Set.Icc (-δ) δ) θ :=
      ((hl_c.mul hv2).sub continuousWithinAt_const).div hz_c hz_ne
    have hv4 : ContinuousWithinAt (fun t => (lam t * ((lam t * ((lam t - zArc t) * ((lam t - 1) / zArc t)) - 1) / zArc t) -
        (lam t - zArc t) * ((lam t - 1) / zArc t)) / zArc t) (Set.Icc (-δ) δ) θ :=
      ((hl_c.mul hv3).sub hv2).div hz_c hz_ne
    have hv5 : ContinuousWithinAt (fun t => 1 / lam t) (Set.Icc (-δ) δ) θ :=
      continuousWithinAt_const.div hl_c hl_ne
    intro i; unfold rvec
    fin_cases i
    · exact continuousWithinAt_const
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
    · exact hv5
  have hwc : ∀ i : Fin 6, ContinuousWithinAt (fun t => lvec (zArc t) (lam t) i) (Set.Icc (-δ) δ) θ := by
    have hw3 : ContinuousWithinAt (fun t => lam t ^ 2 / zArc t) (Set.Icc (-δ) δ) θ :=
      (hl_c.pow 2).div hz_c hz_ne
    have hw2 : ContinuousWithinAt (fun t => lam t ^ 3 / zArc t ^ 2) (Set.Icc (-δ) δ) θ :=
      (hl_c.pow 3).div (hz_c.pow 2) (pow_ne_zero 2 hz_ne)
    have hw1 : ContinuousWithinAt (fun t => lam t * (lam t ^ 3 / zArc t ^ 2) - lam t ^ 2 / zArc t)
        (Set.Icc (-δ) δ) θ :=
      (hl_c.mul hw2).sub hw3
    have hw0 : ContinuousWithinAt (fun t => lam t * (lam t * (lam t ^ 3 / zArc t ^ 2) - lam t ^ 2 / zArc t) / zArc t -
        (lam t * (lam t ^ 3 / zArc t ^ 2) - lam t ^ 2 / zArc t) - lam t) (Set.Icc (-δ) δ) θ :=
      (((hl_c.mul hw1).div hz_c hz_ne).sub hw1).sub hl_c
    intro i; unfold lvec
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3
    · exact hl_c
    · exact continuousWithinAt_const
  have hdot_c : ContinuousWithinAt (fun t => dotVW (zArc t) (lam t)) (Set.Icc (-δ) δ) θ := by
    have hsum_eq : (fun t => dotVW (zArc t) (lam t)) =
        (fun t => lvec (zArc t) (lam t) 0 * rvec (zArc t) (lam t) 0 +
          lvec (zArc t) (lam t) 1 * rvec (zArc t) (lam t) 1 +
          lvec (zArc t) (lam t) 2 * rvec (zArc t) (lam t) 2 +
          lvec (zArc t) (lam t) 3 * rvec (zArc t) (lam t) 3 +
          lvec (zArc t) (lam t) 4 * rvec (zArc t) (lam t) 4 +
          lvec (zArc t) (lam t) 5 * rvec (zArc t) (lam t) 5) := by
      ext t; unfold dotVW; rw [Fin.sum_univ_six]
    rw [hsum_eq]
    exact ((((((hwc 0).mul (hrc 0)).add ((hwc 1).mul (hrc 1))).add
      ((hwc 2).mul (hrc 2))).add ((hwc 3).mul (hrc 3))).add
      ((hwc 4).mul (hrc 4))).add ((hwc 5).mul (hrc 5))
  unfold projPi
  simp only [Matrix.of_apply]
  exact ((hrc 3).mul (hwc 5)).div hdot_c hd_ne

lemma continuous_S (k L : ℕ) : Continuous (fun θ : ℝ => S k L (zArc θ)) := by
  have hmatA_cont : ∀ m : ℕ, ∀ i j : Fin 6, Continuous (fun θ : ℝ => (matA (zArc θ) ^ m) i j) := by
    intro m
    induction m with
    | zero =>
      intro i j; simp only [pow_zero, Matrix.one_apply]; exact continuous_const
    | succ m ih =>
      intro i j
      have hmul : (fun θ => (matA (zArc θ) ^ (m + 1)) i j) =
          (fun θ => (matA (zArc θ) ^ m) i 0 * matA (zArc θ) 0 j +
            (matA (zArc θ) ^ m) i 1 * matA (zArc θ) 1 j +
            (matA (zArc θ) ^ m) i 2 * matA (zArc θ) 2 j +
            (matA (zArc θ) ^ m) i 3 * matA (zArc θ) 3 j +
            (matA (zArc θ) ^ m) i 4 * matA (zArc θ) 4 j +
            (matA (zArc θ) ^ m) i 5 * matA (zArc θ) 5 j) := by
        ext θ; simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_six]
      rw [hmul]
      have hA : ∀ a b : Fin 6, Continuous (fun θ => matA (zArc θ) a b) := by
        intro a b; unfold matA; simp only [Matrix.of_apply]; have := continuous_zArc
        split_ifs <;> fun_prop
      exact ((((((ih i 0).mul (hA 0 j)).add ((ih i 1).mul (hA 1 j))).add
        ((ih i 2).mul (hA 2 j))).add ((ih i 3).mul (hA 3 j))).add
        ((ih i 4).mul (hA 4 j))).add ((ih i 5).mul (hA 5 j))
  have hcomp_cont : ∀ j M : ℕ, Continuous (fun θ : ℝ => compSum j M (fun m => (matA (zArc θ) ^ m) 3 5)) := by
    intro j
    induction j with
    | zero =>
      intro M; simp only [compSum]; split_ifs <;> exact continuous_const
    | succ j ih =>
      intro M; simp only [compSum]
      exact continuous_finsetSum _ (fun m _ => (hmatA_cont m 3 5).mul (ih (M - m)))
  unfold S
  split_ifs
  · unfold S0
    have htr : (fun θ => Matrix.trace (matA (zArc θ) ^ L)) =
        (fun θ => ∑ i : Fin 6, (matA (zArc θ) ^ L) i i) := rfl
    rw [htr]
    exact continuous_finsetSum _ (fun i _ => hmatA_cont L i i)
  · have hz := continuous_zArc
    exact (continuous_const.mul (hz.pow k)).mul (hcomp_cont k (L - k))
  · exact continuous_const

lemma continuousOn_mainTerm_integrand {k : ℕ} {δ : ℝ} {lam : ℝ → ℂ}
    (hlam_cont : ContinuousOn lam (Set.Icc (-δ) δ))
    (hlam_ne_on : ∀ θ ∈ Set.Icc (-δ) δ, lam θ ≠ 0)
    (hPi_cont : ContinuousOn (fun θ => projPi (zArc θ) (lam θ) 3 5) (Set.Icc (-δ) δ))
    (n : ℕ) :
    ContinuousOn
      (fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k (2 * n + 1) lam θ)
      (Set.Icc (-δ) δ) := by
  have hexp : ContinuousOn (fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) (Set.Icc (-δ) δ) :=
    (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)).continuousOn
  refine hexp.mul ?_
  unfold mainTerm
  split_ifs
  · exact hlam_cont.pow _
  · have hz := continuous_zArc.continuousOn (s := Set.Icc (-δ) δ)
    have hquot : ContinuousOn (fun θ : ℝ => zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ) (Set.Icc (-δ) δ) :=
      (hz.mul hPi_cont).div hlam_cont hlam_ne_on
    exact ((continuousOn_const.mul (hquot.pow k)).mul (hlam_cont.pow _))

lemma local_S_err_bound (k : ℕ) {δ C_R C_B M_Pi : ℝ} {lam : ℝ → ℂ}
    (hCR_pos : 0 < C_R) (hCB_pos : 0 < C_B) (hMPi_pos : 0 < M_Pi)
    (hlam_props : ∀ θ ∈ Set.Icc (-δ) δ,
      charP (zArc θ) (lam θ) = 0 ∧ (195 / 100 : ℝ) ≤ ‖lam θ‖ ∧
      ‖lam θ / (lam0 : ℂ)‖ ≤ Real.exp (-(sig2 / 4) * θ ^ 2) ∧ dotVW (zArc θ) (lam θ) ≠ 0)
    (hR_bound : ∀ θ ∈ Set.Icc (-δ) δ, ∀ m : ℕ,
      ‖(matA (zArc θ) ^ m) 3 5 - lam θ ^ m * projPi (zArc θ) (lam θ) 3 5‖ ≤ C_R * ((185 / 100 : ℝ) ^ m))
    (hB_bound : ∀ θ ∈ Set.Icc (-δ) δ, ∀ m : ℕ, 1 ≤ m →
      ‖Matrix.trace (matB (zArc θ) (lam θ) ^ m)‖ ≤ C_B * ((185 / 100 : ℝ) ^ m))
    (hPi_bound : ∀ θ ∈ Set.Icc (-δ) δ, ‖projPi (zArc θ) (lam θ) 3 5‖ ≤ M_Pi) :
    ∃ A_k B_k : ℝ, 0 ≤ A_k ∧ 0 ≤ B_k ∧
      ∀ L : ℕ, max k 1 ≤ L → ∀ θ ∈ Set.Icc (-δ) δ,
        ‖S k L (zArc θ) - mainTerm k L lam θ‖ ≤
          A_k * (((L : ℝ) ^ k) / (L : ℝ)) * ‖lam θ‖ ^ L +
          B_k * ((L + 1 : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L) := by
  have hlam_ne_on : ∀ θ ∈ Set.Icc (-δ) δ, lam θ ≠ 0 := by
    intro θ hθ h0; have := (hlam_props θ hθ).2.1; rw [h0, norm_zero] at this; norm_num at this
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, C_B, le_rfl, hCB_pos.le, ?_⟩
    intro L hL θ hθ
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hdec := matA_pow_decomp (zArc_ne_zero θ) (hlam_ne_on θ hθ) (hlam_props θ hθ).1
      (hlam_props θ hθ).2.2.2 L hL1
    have htr : S 0 L (zArc θ) - mainTerm 0 L lam θ = Matrix.trace (matB (zArc θ) (lam θ) ^ L) := by
      simp only [S, ite_true, S0, mainTerm, hdec, Matrix.trace_add, Matrix.trace_smul,
        trace_projPi (hlam_props θ hθ).2.2.2, smul_eq_mul, mul_one, add_sub_cancel_left]
    rw [htr, zero_mul, zero_mul, zero_add, zero_add, pow_one]
    have hB := hB_bound θ hθ L hL1
    have hL_ge : (1 : ℝ) ≤ (L + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L]
    calc ‖Matrix.trace (matB (zArc θ) (lam θ) ^ L)‖
        ≤ C_B * ((185 / 100 : ℝ) ^ L) := hB
      _ = C_B * 1 * ((185 / 100 : ℝ) ^ L) := by ring
      _ ≤ C_B * (L + 1 : ℝ) * ((185 / 100 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_ge hCB_pos.le) (by positivity)
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hz0_p := z0_pos
    have hlam0_p := lam0_pos
    obtain ⟨A0, B0, hA0, hB0, hcomp⟩ := compSum_err_bound k hk1 hMPi_pos hCR_pos
      (by norm_num : (0 : ℝ) < 185 / 100) (by norm_num : (185 / 100 : ℝ) < 195 / 100)
    let A_k : ℝ := z0 ^ k * ((195 / 100 : ℝ)⁻¹ ^ k) * A0 * (2 ^ k)
    let B_k : ℝ := z0 ^ k * ((185 / 100 : ℝ)⁻¹ ^ k) * B0
    refine ⟨A_k, B_k, by positivity, by positivity, ?_⟩
    intro L hL θ hθ
    have hkL : k ≤ L := le_trans (le_max_left _ _) hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hl_ne : lam θ ≠ 0 := hlam_ne_on θ hθ
    have hlam_ge : (195 / 100 : ℝ) ≤ ‖lam θ‖ := (hlam_props θ hθ).2.1
    have hfactor : S k L (zArc θ) - mainTerm k L lam θ =
        ((L : ℂ) / (k : ℂ)) * (zArc θ) ^ k *
          (compSum k (L - k) (fun m => (matA (zArc θ) ^ m) 3 5) -
            (Nat.choose (L - 1) (k - 1) : ℂ) * (projPi (zArc θ) (lam θ) 3 5) ^ k * lam θ ^ (L - k)) := by
      simp only [S, mainTerm, hk0, hkL, ite_false, ite_true]
      have hpow : (zArc θ) ^ k * ((projPi (zArc θ) (lam θ) 3 5) ^ k * lam θ ^ (L - k)) =
          (zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ) ^ k * lam θ ^ L := by
        rw [div_pow, mul_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k hl_ne)]
        have : lam θ ^ (L - k) * lam θ ^ k = lam θ ^ L := by rw [← pow_add, Nat.sub_add_cancel hkL]
        calc (zArc θ) ^ k * ((projPi (zArc θ) (lam θ) 3 5) ^ k * lam θ ^ (L - k)) * lam θ ^ k
            = (zArc θ) ^ k * (projPi (zArc θ) (lam θ) 3 5) ^ k * (lam θ ^ (L - k) * lam θ ^ k) := by ring
          _ = (zArc θ) ^ k * (projPi (zArc θ) (lam θ) 3 5) ^ k * lam θ ^ L := by rw [this]
      rw [mul_sub]
      congr 1
      symm
      calc ((L : ℂ) / (k : ℂ)) * (zArc θ) ^ k * ((Nat.choose (L - 1) (k - 1) : ℂ) *
              (projPi (zArc θ) (lam θ) 3 5) ^ k * lam θ ^ (L - k))
          = ((L : ℂ) / (k : ℂ)) * (Nat.choose (L - 1) (k - 1) : ℂ) *
              ((zArc θ) ^ k * ((projPi (zArc θ) (lam θ) 3 5) ^ k * lam θ ^ (L - k))) := by ring
        _ = ((L : ℂ) / (k : ℂ)) * (Nat.choose (L - 1) (k - 1) : ℂ) *
              ((zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ) ^ k * lam θ ^ L) := by rw [hpow]
        _ = ((L : ℂ) / (k : ℂ)) * (Nat.choose (L - 1) (k - 1) : ℂ) *
              (zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ) ^ k * lam θ ^ L := by ring
    rw [hfactor, norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      norm_pow, norm_zArc]
    have hcerr := hcomp (L - k) (projPi (zArc θ) (lam θ) 3 5) (lam θ)
      (fun m => (matA (zArc θ) ^ m) 3 5) (hPi_bound θ hθ) hlam_ge
      (fun m _ => by simpa only [mul_comm (projPi (zArc θ) (lam θ) 3 5)] using hR_bound θ hθ m)
    have hLk1 : L - k + k - 1 = L - 1 := by omega
    rw [hLk1] at hcerr
    have hdivk : (L : ℝ) / (k : ℝ) ≤ (L : ℝ) := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      exact div_le_self (Nat.cast_nonneg L) hkR
    have hdivk1 : (L : ℝ) / (k : ℝ) ≤ (L + 1 : ℝ) := by linarith
    have hsub_le : ((L - k : ℕ) : ℝ) + 1 ≤ (L + 1 : ℝ) := by
      have : ((L - k : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L k
      linarith
    have hinv_lam : ‖lam θ‖ ^ (L - k) ≤ ((195 / 100 : ℝ)⁻¹ ^ k) * ‖lam θ‖ ^ L := by
      have h1 : ‖lam θ‖ ^ (L - k) * ‖lam θ‖ ^ k = ‖lam θ‖ ^ L := by rw [← pow_add, Nat.sub_add_cancel hkL]
      have h2 : (195 / 100 : ℝ) ^ k ≤ ‖lam θ‖ ^ k := pow_le_pow_left₀ (by norm_num) hlam_ge k
      have hinv : (‖lam θ‖ ^ k)⁻¹ ≤ ((195 / 100 : ℝ)⁻¹ ^ k) := by
        rw [inv_pow]
        exact inv_anti₀ (by positivity) h2
      have hl_pos : 0 < ‖lam θ‖ ^ k := pow_pos (by linarith) k
      calc ‖lam θ‖ ^ (L - k) = ‖lam θ‖ ^ L * (‖lam θ‖ ^ k)⁻¹ := by
            rw [← h1, mul_inv_cancel_right₀ hl_pos.ne']
        _ ≤ ‖lam θ‖ ^ L * ((195 / 100 : ℝ)⁻¹ ^ k) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = ((195 / 100 : ℝ)⁻¹ ^ k) * ‖lam θ‖ ^ L := by ring
    have hinv_rho : ((185 / 100 : ℝ) ^ (L - k)) = ((185 / 100 : ℝ)⁻¹ ^ k) * ((185 / 100 : ℝ) ^ L) := by
      rw [inv_pow, ← div_eq_inv_mul, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hkL]
    calc (L : ℝ) / (k : ℝ) * z0 ^ k *
            ‖compSum k (L - k) (fun m => (matA (zArc θ) ^ m) 3 5) -
              (Nat.choose (L - 1) (k - 1) : ℂ) * (projPi (zArc θ) (lam θ) 3 5) ^ k * lam θ ^ (L - k)‖
        ≤ (L : ℝ) / (k : ℝ) * z0 ^ k *
            ((if k = 1 then 0 else A0 * ((((L - k : ℕ) : ℝ) + 1) ^ (k - 2)) * ‖lam θ‖ ^ (L - k)) +
              B0 * ((((L - k : ℕ) : ℝ) + 1) ^ k) * ((185 / 100 : ℝ) ^ (L - k))) :=
          mul_le_mul_of_nonneg_left hcerr (by positivity)
      _ = (L : ℝ) / (k : ℝ) * z0 ^ k *
            (if k = 1 then 0 else A0 * ((((L - k : ℕ) : ℝ) + 1) ^ (k - 2)) * ‖lam θ‖ ^ (L - k)) +
          (L : ℝ) / (k : ℝ) * z0 ^ k *
            (B0 * ((((L - k : ℕ) : ℝ) + 1) ^ k) * ((185 / 100 : ℝ) ^ (L - k))) := by ring
      _ ≤ A_k * (((L : ℝ) ^ k) / (L : ℝ)) * ‖lam θ‖ ^ L +
          B_k * ((L + 1 : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L) := by
          refine add_le_add ?_ ?_
          · by_cases hk_eq1 : k = 1
            · simp [hk_eq1]; positivity
            · have hk2 : 2 ≤ k := by omega
              simp only [hk_eq1, ite_false]
              have hL2 : ((L - k : ℕ) : ℝ) + 1 ≤ 2 * (L : ℝ) := by
                have h1 : ((L - k : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L k
                have h2 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
                linarith
              have hpow2 : ((((L - k : ℕ) : ℝ) + 1) ^ (k - 2)) ≤ (2 ^ k) * ((L : ℝ) ^ (k - 2)) := by
                have hA := pow_le_pow_left₀ (by positivity) hL2 (k - 2)
                rw [mul_pow] at hA
                have h2k : (2 : ℝ) ^ (k - 2) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 2)
                exact le_trans hA (mul_le_mul_of_nonneg_right h2k (by positivity))
              have hLk_eq : (L : ℝ) * ((L : ℝ) ^ (k - 2)) = ((L : ℝ) ^ k) / (L : ℝ) := by
                rw [eq_div_iff hLpos.ne']
                have : (L : ℝ) * (L : ℝ) ^ (k - 2) * (L : ℝ) = (L : ℝ) ^ (k - 2 + 2) := by
                  rw [pow_add, sq]; ring
                rw [this, Nat.sub_add_cancel hk2]
              calc (L : ℝ) / (k : ℝ) * z0 ^ k * (A0 * ((((L - k : ℕ) : ℝ) + 1) ^ (k - 2)) * ‖lam θ‖ ^ (L - k))
                  ≤ (L : ℝ) * z0 ^ k * (A0 * ((2 ^ k) * ((L : ℝ) ^ (k - 2))) * (((195 / 100 : ℝ)⁻¹ ^ k) * ‖lam θ‖ ^ L)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hdivk (by positivity))
                      (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hA0) hinv_lam (by positivity) (by positivity))
                      (by positivity) (by positivity)
                _ = A_k * ((L : ℝ) * (L : ℝ) ^ (k - 2)) * ‖lam θ‖ ^ L := by dsimp only [A_k]; ring
                _ = A_k * (((L : ℝ) ^ k) / (L : ℝ)) * ‖lam θ‖ ^ L := by rw [hLk_eq]
          · rw [hinv_rho]
            have hpk : ((((L - k : ℕ) : ℝ) + 1) ^ k) ≤ (L + 1 : ℝ) ^ k :=
              pow_le_pow_left₀ (by positivity) hsub_le k
            calc (L : ℝ) / (k : ℝ) * z0 ^ k * (B0 * ((((L - k : ℕ) : ℝ) + 1) ^ k) *
                    (((185 / 100 : ℝ)⁻¹ ^ k) * ((185 / 100 : ℝ) ^ L)))
                ≤ (L + 1 : ℝ) * z0 ^ k * (B0 * ((L + 1 : ℝ) ^ k) *
                    (((185 / 100 : ℝ)⁻¹ ^ k) * ((185 / 100 : ℝ) ^ L))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hdivk1 (by positivity))
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk hB0) (by positivity))
                    (by positivity) (by positivity)
              _ = B_k * ((L + 1 : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L) := by
                  dsimp only [B_k]; rw [pow_succ]; ring

lemma inner_main_tendsto (k : ℕ) {δ M_Pi : ℝ} {lam : ℝ → ℂ}
    (hδ_pos : 0 < δ) (hMPi_pos : 0 < M_Pi)
    (hlam_zero : lam 0 = (lam0 : ℂ))
    (hlam_cont : ContinuousOn lam (Set.Icc (-δ) δ))
    (hlam_props : ∀ θ ∈ Set.Icc (-δ) δ,
      charP (zArc θ) (lam θ) = 0 ∧ (195 / 100 : ℝ) ≤ ‖lam θ‖ ∧
      ‖lam θ / (lam0 : ℂ)‖ ≤ Real.exp (-(sig2 / 4) * θ ^ 2) ∧ dotVW (zArc θ) (lam θ) ≠ 0)
    (hPi_bound : ∀ θ ∈ Set.Icc (-δ) δ, ‖projPi (zArc θ) (lam θ) 3 5‖ ≤ M_Pi)
    (hpt_tend : ∀ s : ℝ, Tendsto (fun L : ℕ =>
        Complex.exp (-(L : ℂ) * (((s / Real.sqrt L : ℝ) : ℂ) * Complex.I / 2)) *
          (lam (s / Real.sqrt L) / (lam0 : ℂ)) ^ L)
      atTop (𝓝 (Complex.exp ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ)))) :
    Tendsto (fun n : ℕ =>
        let L := 2 * n + 1
        ((Real.sqrt (L : ℝ) / ((L : ℝ) ^ k) : ℝ) : ℂ) * ((lam0 : ℂ) ^ L)⁻¹ *
          ∫ θ in (-δ)..δ, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k L lam θ)
      atTop (𝓝 (((Real.sqrt (2 * Real.pi / sig2) * (z0 * projPiR z0 lam0 3 5 / lam0) ^ k /
        (Nat.factorial k : ℝ) : ℝ) : ℂ))) := by
  have hlam_ne_on : ∀ θ ∈ Set.Icc (-δ) δ, lam θ ≠ 0 := by
    intro θ hθ h0; have := (hlam_props θ hθ).2.1; rw [h0, norm_zero] at this; norm_num at this
  have hPi_cont : ContinuousOn (fun θ => projPi (zArc θ) (lam θ) 3 5) (Set.Icc (-δ) δ) :=
    continuousOn_projPi_35 hlam_cont hlam_ne_on (fun θ hθ => (hlam_props θ hθ).2.2.2)
  have hmain_cont := fun n => continuousOn_mainTerm_integrand (k := k) hlam_cont hlam_ne_on hPi_cont n
  let F : ℕ → ℝ → ℂ := fun n =>
    let L := 2 * n + 1
    Set.indicator (Set.Ioc (-δ * Real.sqrt (L : ℝ)) (δ * Real.sqrt (L : ℝ)))
      (fun s => (((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ *
        Complex.exp (-(n : ℂ) * ((s / Real.sqrt (L : ℝ) : ℝ) : ℂ) * Complex.I) *
        mainTerm k L lam (s / Real.sqrt (L : ℝ)))
  let F_lim : ℝ → ℂ := fun s =>
    (((z0 * projPiR z0 lam0 3 5 / lam0) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
      Complex.exp ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ)
  have hmain_eq_int : ∀ n : ℕ,
      let L := 2 * n + 1
      ((Real.sqrt (L : ℝ) / ((L : ℝ) ^ k) : ℝ) : ℂ) * ((lam0 : ℂ) ^ L)⁻¹ *
        ∫ θ in (-δ)..δ, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k L lam θ =
      ∫ s : ℝ, F n s := by
    intro n
    dsimp only [F]
    set L : ℕ := 2 * n + 1
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
    let g : ℝ → ℂ := fun θ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k L lam θ
    have hcomp := intervalIntegral.integral_comp_mul_left g (inv_ne_zero hsq_pos.ne')
      (a := -δ * Real.sqrt (L : ℝ)) (b := δ * Real.sqrt (L : ℝ))
    simp only [inv_inv, Complex.real_smul] at hcomp
    have ha : (Real.sqrt (L : ℝ))⁻¹ * (-δ * Real.sqrt (L : ℝ)) = -δ := by
      field_simp [hsq_pos.ne']
    have hb : (Real.sqrt (L : ℝ))⁻¹ * (δ * Real.sqrt (L : ℝ)) = δ := by
      field_simp [hsq_pos.ne']
    rw [ha, hb] at hcomp
    have hsc : ((Real.sqrt (L : ℝ) : ℂ)) * ∫ θ in (-δ)..δ, g θ =
        ∫ s in (-δ * Real.sqrt (L : ℝ))..(δ * Real.sqrt (L : ℝ)), g (s / Real.sqrt (L : ℝ)) := by
      have h1 : (fun s : ℝ => g ((Real.sqrt (L : ℝ))⁻¹ * s)) =
          (fun s : ℝ => g (s / Real.sqrt (L : ℝ))) := by ext s; rw [div_eq_inv_mul]
      rw [← h1, hcomp]
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by nlinarith : -δ * Real.sqrt (L : ℝ) ≤ δ * Real.sqrt (L : ℝ))]
    have hfn_eq : (fun s : ℝ => (((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ *
          Complex.exp (-(n : ℂ) * ((s / Real.sqrt (L : ℝ) : ℝ) : ℂ) * Complex.I) *
          mainTerm k L lam (s / Real.sqrt (L : ℝ))) =
        (fun s : ℝ => (((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ * g (s / Real.sqrt (L : ℝ))) := by
      ext s; dsimp only [g]; ring
    rw [hfn_eq, intervalIntegral.integral_const_mul, ← hsc]
    push_cast
    ring
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    dsimp only [F]
    set L : ℕ := 2 * n + 1
    have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hmaps : Set.MapsTo (fun s : ℝ => s / Real.sqrt (L : ℝ))
        (Set.Icc (-δ * Real.sqrt (L : ℝ)) (δ * Real.sqrt (L : ℝ))) (Set.Icc (-δ) δ) := by
      intro s hs
      exact ⟨(le_div_iff₀ hsq_pos).mpr hs.1, (div_le_iff₀ hsq_pos).mpr hs.2⟩
    have hc : ContinuousOn (fun s : ℝ => (((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ *
        (Complex.exp (-(n : ℂ) * ((s / Real.sqrt (L : ℝ) : ℝ) : ℂ) * Complex.I) *
          mainTerm k L lam (s / Real.sqrt (L : ℝ))))
        (Set.Icc (-δ * Real.sqrt (L : ℝ)) (δ * Real.sqrt (L : ℝ))) :=
      continuousOn_const.mul ((hmain_cont n).comp (continuous_id.div_const _).continuousOn hmaps)
    have hfn : (fun s : ℝ => (((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ *
          Complex.exp (-(n : ℂ) * ((s / Real.sqrt (L : ℝ) : ℝ) : ℂ) * Complex.I) *
          mainTerm k L lam (s / Real.sqrt (L : ℝ))) =
        (fun s : ℝ => (((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ *
          (Complex.exp (-(n : ℂ) * ((s / Real.sqrt (L : ℝ) : ℝ) : ℂ) * Complex.I) *
            mainTerm k L lam (s / Real.sqrt (L : ℝ)))) := by ext s; ring
    rw [hfn]
    exact ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).aestronglyMeasurable
  let C_dom : ℝ := max 1 ((z0 * M_Pi / (195 / 100 : ℝ)) ^ k)
  have hdom_int : Integrable (fun s : ℝ => C_dom * Real.exp (-(sig2 / 4) * s ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith [sig2_pos])).const_mul C_dom
  have hF_bound : ∀ n : ℕ, ∀ᵐ s ∂volume, ‖F n s‖ ≤ C_dom * Real.exp (-(sig2 / 4) * s ^ 2) := by
    intro n
    filter_upwards with s
    set L : ℕ := 2 * n + 1
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
    have hz0_p := z0_pos
    have hlam0_p := lam0_pos
    change ‖(Set.Ioc (-δ * Real.sqrt (L : ℝ)) (δ * Real.sqrt (L : ℝ))).indicator (fun s =>
      (((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ *
        Complex.exp (-(n : ℂ) * ((s / Real.sqrt (L : ℝ) : ℝ) : ℂ) * Complex.I) *
        mainTerm k L lam (s / Real.sqrt (L : ℝ))) s‖ ≤
      C_dom * Real.exp (-(sig2 / 4) * s ^ 2)
    by_cases hs : s ∈ Set.Ioc (-δ * Real.sqrt (L : ℝ)) (δ * Real.sqrt (L : ℝ))
    · rw [Set.indicator_of_mem hs]
      set θ : ℝ := s / Real.sqrt (L : ℝ)
      have hθcc : θ ∈ Set.Icc (-δ) δ :=
        ⟨(le_div_iff₀ hsq_pos).mpr (le_of_lt hs.1), (div_le_iff₀ hsq_pos).mpr hs.2⟩
      have hexp1 : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        have : -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hgauss : ‖lam θ / (lam0 : ℂ)‖ ^ L ≤ Real.exp (-(sig2 / 4) * s ^ 2) := by
        have hq := (hlam_props θ hθcc).2.2.1
        have hqp := pow_le_pow_left₀ (norm_nonneg _) hq L
        rw [← Real.exp_nat_mul] at hqp
        have heq : (L : ℝ) * (-(sig2 / 4) * θ ^ 2) = -(sig2 / 4) * s ^ 2 := by
          dsimp only [θ]; rw [div_pow, Real.sq_sqrt hLpos.le]; field_simp [hLpos.ne']
        rwa [heq] at hqp
      by_cases hk0 : k = 0
      · subst hk0
        simp only [mainTerm, ite_true, pow_zero, Complex.ofReal_one, inv_one, one_mul]
        rw [norm_mul, norm_mul, hexp1, mul_one, norm_inv, norm_pow, norm_pow, ← inv_pow, ← mul_pow,
          mul_comm, ← div_eq_mul_inv, ← norm_div]
        exact le_trans hgauss (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
      · simp only [mainTerm, hk0, ite_false]
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hch_le : ((L : ℝ) / (k : ℝ)) * (Nat.choose (L - 1) (k - 1) : ℝ) ≤ (L : ℝ) ^ k := by
          have h1 : Nat.choose (L - 1) (k - 1) ≤ (L - 1) ^ (k - 1) := Nat.choose_le_pow _ _
          have h2 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
          have h3 : (Nat.choose (L - 1) (k - 1) : ℝ) ≤ (L : ℝ) ^ (k - 1) :=
            le_trans (by exact_mod_cast h1) (pow_le_pow_left₀ (by positivity) h2 _)
          have hdivk : (L : ℝ) / (k : ℝ) ≤ (L : ℝ) := div_le_self hLpos.le (by exact_mod_cast hk1)
          calc (L : ℝ) / (k : ℝ) * (Nat.choose (L - 1) (k - 1) : ℝ)
              ≤ (L : ℝ) * (L : ℝ) ^ (k - 1) :=
                mul_le_mul hdivk h3 (by positivity) hLpos.le
            _ = (L : ℝ) ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk1]
        have hfac_le : ‖zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ‖ ≤ z0 * M_Pi / (195 / 100 : ℝ) := by
          rw [norm_div, norm_mul, norm_zArc]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hPi_bound θ hθcc) z0_pos.le)
            (by norm_num) (hlam_props θ hθcc).2.1
        have hpref_norm : ‖(((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ *
              Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) *
              (((L : ℂ) / (k : ℂ)) * (Nat.choose (L - 1) (k - 1) : ℂ) *
                (zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ) ^ k * lam θ ^ L)‖ =
            ((((L : ℝ) / (k : ℝ)) * (Nat.choose (L - 1) (k - 1) : ℝ)) / (L : ℝ) ^ k) *
              ‖zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ‖ ^ k *
              ‖lam θ / (lam0 : ℂ)‖ ^ L := by
          simp only [norm_mul, norm_div, norm_inv, norm_pow, hexp1, Complex.norm_real,
            Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hLpos, abs_of_pos lam0_pos]
          ring
        rw [hpref_norm]
        have hrat1 : (((L : ℝ) / (k : ℝ)) * (Nat.choose (L - 1) (k - 1) : ℝ)) / (L : ℝ) ^ k ≤ 1 :=
          (div_le_one (pow_pos hLpos k)).mpr hch_le
        have hfk : ‖zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ‖ ^ k ≤ C_dom :=
          le_trans (pow_le_pow_left₀ (norm_nonneg _) hfac_le k) (le_max_right _ _)
        calc ((((L : ℝ) / (k : ℝ)) * (Nat.choose (L - 1) (k - 1) : ℝ)) / (L : ℝ) ^ k) *
                ‖zArc θ * projPi (zArc θ) (lam θ) 3 5 / lam θ‖ ^ k * ‖lam θ / (lam0 : ℂ)‖ ^ L
            ≤ 1 * C_dom * Real.exp (-(sig2 / 4) * s ^ 2) :=
              mul_le_mul (mul_le_mul hrat1 hfk (by positivity) zero_le_one) hgauss (by positivity)
                (by positivity)
          _ = C_dom * Real.exp (-(sig2 / 4) * s ^ 2) := by ring
    · rw [Set.indicator_of_notMem hs, norm_zero]
      have hC_pos : 0 < C_dom := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
  have hF_tend : ∀ᵐ s ∂volume, Tendsto (fun n => F n s) atTop (𝓝 (F_lim s)) := by
    filter_upwards with s
    have hsqrt_inf : Tendsto (fun n : ℕ => Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)))
    have hθ_zero : Tendsto (fun n : ℕ => s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_inf
    have hθ_in_Ioc : ∀ᶠ n : ℕ in atTop,
        s ∈ Set.Ioc (-δ * Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) (δ * Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) := by
      have h1 : ∀ᶠ n : ℕ in atTop, (|s| + 1) / δ ≤ Real.sqrt ((2 * n + 1 : ℕ) : ℝ) :=
        hsqrt_inf.eventually_ge_atTop _
      filter_upwards [h1] with n hn
      have hmul := (div_le_iff₀ hδ_pos).mp hn
      have hlo : -δ * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) < s := by
        have := neg_abs_le s; linarith
      have hhi : s ≤ δ * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := by
        have := le_abs_self s; linarith
      exact ⟨hlo, hhi⟩
    have hlam_tend : Tendsto (fun n : ℕ => lam (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ))) atTop (𝓝 (lam0 : ℂ)) := by
      have hca : ContinuousAt lam 0 := hlam_cont.continuousAt (Icc_mem_nhds (by linarith) hδ_pos)
      rw [← hlam_zero]
      exact hca.tendsto.comp hθ_zero
    have hPi_tend : Tendsto (fun n : ℕ => projPi (zArc (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)))
        (lam (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ))) 3 5) atTop (𝓝 (projPiR z0 lam0 3 5 : ℂ)) := by
      have hca : ContinuousAt (fun θ => projPi (zArc θ) (lam θ) 3 5) 0 :=
        hPi_cont.continuousAt (Icc_mem_nhds (by linarith) hδ_pos)
      have h0 : projPi (zArc 0) (lam 0) 3 5 = (projPiR z0 lam0 3 5 : ℂ) := by
        rw [zArc_zero, hlam_zero, projPi_ofReal]
      rw [← h0]
      exact hca.tendsto.comp hθ_zero
    have hz_tend : Tendsto (fun n : ℕ => zArc (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ))) atTop (𝓝 (z0 : ℂ)) := by
      rw [← zArc_zero]
      exact (continuous_zArc.tendsto 0).comp hθ_zero
    have hphase_tend : Tendsto (fun n : ℕ =>
        Complex.exp (-(n : ℂ) * ((s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          (lam (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) / (lam0 : ℂ)) ^ (2 * n + 1))
        atTop (𝓝 (Complex.exp ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ))) := by
      have hpt := (hpt_tend s).comp
        (Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩) :
          Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop)
      have hhalf : Tendsto (fun n : ℕ =>
          Complex.exp (((s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I / 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ =>
            ((s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I / 2) atTop (𝓝 0) := by
          have h1 := (Complex.continuous_ofReal.tendsto 0).comp hθ_zero
          simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, zero_div] using
            (h1.mul_const Complex.I).div_const 2
        have he := (Complex.continuous_exp.tendsto 0).comp h0
        simpa only [Function.comp_def, Complex.exp_zero] using he
      have hprod := hhalf.mul hpt
      rw [one_mul] at hprod
      refine hprod.congr ?_
      intro n
      dsimp only [Function.comp_apply]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hbase : Tendsto (fun n : ℕ =>
        let L := 2 * n + 1
        let θ := s / Real.sqrt (L : ℝ)
        (((L : ℝ) ^ k : ℝ) : ℂ)⁻¹ * ((lam0 : ℂ) ^ L)⁻¹ *
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k L lam θ)
        atTop (𝓝 (F_lim s)) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hFl : F_lim s = Complex.exp ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ) := by
          simp [F_lim]
        rw [hFl]
        refine hphase_tend.congr ?_
        intro n
        simp only [mainTerm, ite_true, pow_zero, Complex.ofReal_one, inv_one, one_mul, div_pow]
        ring
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hchC : Tendsto (fun n : ℕ =>
            ((((((2 * n + 1 : ℕ) : ℝ) / (k : ℝ)) * (Nat.choose (2 * n + 1 - 1) (k - 1) : ℝ) /
              (((2 * n + 1 : ℕ) : ℝ) ^ k)) : ℝ) : ℂ)) atTop (𝓝 (((1 : ℝ) / (Nat.factorial k : ℝ) : ℝ) : ℂ)) := by
          have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_choose_ratio k hk1)
          simpa only [Function.comp_def] using h
        have hlam0_ne : (lam0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lam0_pos.ne'
        have hpow_tend : Tendsto (fun n : ℕ =>
            (zArc (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) *
              projPi (zArc (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)))
                (lam (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ))) 3 5 /
              lam (s / Real.sqrt ((2 * n + 1 : ℕ) : ℝ))) ^ k)
            atTop (𝓝 (((z0 * projPiR z0 lam0 3 5 / lam0) ^ k : ℝ) : ℂ)) := by
          have h1 := ((hz_tend.mul hPi_tend).div hlam_tend hlam0_ne).pow k
          have hlim : (((z0 * projPiR z0 lam0 3 5 / lam0) ^ k : ℝ) : ℂ) =
              ((z0 : ℂ) * (projPiR z0 lam0 3 5 : ℂ) / (lam0 : ℂ)) ^ k := by push_cast; rfl
          rw [hlim]
          exact h1
        have hall := (hchC.mul hpow_tend).mul hphase_tend
        have hFl_eq : (((1 : ℝ) / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
            (((z0 * projPiR z0 lam0 3 5 / lam0) ^ k : ℝ) : ℂ) *
            Complex.exp ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ) = F_lim s := by
          dsimp only [F_lim]; push_cast; ring
        rw [hFl_eq] at hall
        refine hall.congr ?_
        intro n
        simp only [mainTerm, hk0, ite_false]
        push_cast
        rw [div_pow]
        ring
    refine hbase.congr' ?_
    filter_upwards [hθ_in_Ioc] with n hn
    simp only [F, Set.indicator_of_mem hn]
  have hdom_conv := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun s => C_dom * Real.exp (-(sig2 / 4) * s ^ 2)) hF_meas hdom_int hF_bound hF_tend
  have hgauss_int : ∫ s : ℝ, F_lim s =
      (((Real.sqrt (2 * Real.pi / sig2) * (z0 * projPiR z0 lam0 3 5 / lam0) ^ k /
        (Nat.factorial k : ℝ) : ℝ) : ℂ)) := by
    dsimp only [F_lim]
    rw [MeasureTheory.integral_const_mul]
    have hreal : ∫ s : ℝ, Complex.exp ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ) =
        ((∫ s : ℝ, Real.exp (-(sig2 / 2) * s ^ 2) : ℝ) : ℂ) := by
      have hfn : (fun s : ℝ => Complex.exp ((-(sig2 / 2) * s ^ 2 : ℝ) : ℂ)) =
          (fun s : ℝ => Complex.ofRealCLM (Real.exp (-(sig2 / 2) * s ^ 2))) := by
        ext s; simp [Complex.ofReal_exp]
      rw [hfn, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (integrable_exp_neg_mul_sq (by linarith [sig2_pos]))]
      rfl
    rw [hreal, integral_gaussian (sig2 / 2)]
    have hpi_eq : Real.pi / (sig2 / 2) = 2 * Real.pi / sig2 := by ring
    rw [hpi_eq]
    push_cast
    ring
  rw [hgauss_int] at hdom_conv
  exact hdom_conv.congr (fun n => (hmain_eq_int n).symm)

theorem asymp_T (k : ℕ) :
    Tendsto (fun n : ℕ => (T n k : ℝ) / (asympConst k * d0 ^ n * (n : ℝ) ^ ((k : ℝ) - 3 / 2)))
      atTop (𝓝 1) := by
  obtain ⟨δ, hδ_pos, hδ_le_pi2, lam, hlam_zero, hlam_cont, hlam_props,
    ⟨C_R, hCR_pos, hR_bound⟩, ⟨C_B, hCB_pos, hB_bound⟩, ⟨M_Pi, hMPi_pos, hPi_bound⟩,
    hpt_tend⟩ := exists_local_branch
  have hδ_le_pi : δ ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨η, hη_pos, hη_lt, C_out, hCout_pos, hS_out⟩ := outer_arc_S_bound hδ_pos hδ_le_pi k
  have hlam_ne_on : ∀ θ ∈ Set.Icc (-δ) δ, lam θ ≠ 0 := by
    intro θ hθ h0
    have := (hlam_props θ hθ).2.1
    rw [h0, norm_zero] at this; norm_num at this
  have hPi_cont : ContinuousOn (fun θ => projPi (zArc θ) (lam θ) 3 5) (Set.Icc (-δ) δ) :=
    continuousOn_projPi_35 hlam_cont hlam_ne_on (fun θ hθ => (hlam_props θ hθ).2.2.2)
  obtain ⟨A_k, B_k, hAk, hBk, hErr_local⟩ :=
    local_S_err_bound k hCR_pos hCB_pos hMPi_pos hlam_props hR_bound hB_bound hPi_bound
  let targetR : ℝ := Real.sqrt (2 * Real.pi / sig2) * (z0 * projPiR z0 lam0 3 5 / lam0) ^ k / (Nat.factorial k : ℝ)
  have htargetR_pos : 0 < targetR := by
    have h1 := Real.pi_pos
    have h2 : 0 < sig2 := lt_trans (by norm_num) sig2_pos
    have h3 := z0_pos
    have h4 : 0 < projPiR z0 lam0 3 5 := lt_trans (by norm_num) Pi0_35_pos
    have h5 := lam0_pos
    have h6 : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  let I_seq : ℕ → ℂ := fun n =>
    let L := 2 * n + 1
    ((Real.sqrt (L : ℝ) / ((L : ℝ) ^ k) : ℝ) : ℂ) * ((lam0 : ℂ) ^ L)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k L (zArc θ)
  have hI_tend : Tendsto I_seq atTop (𝓝 (targetR : ℂ)) := by
    let outerL : ℕ → ℂ := fun n =>
      let L := 2 * n + 1
      ((Real.sqrt (L : ℝ) / ((L : ℝ) ^ k) : ℝ) : ℂ) * ((lam0 : ℂ) ^ L)⁻¹ *
        ∫ θ in (-Real.pi)..(-δ), Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k L (zArc θ)
    let outerR : ℕ → ℂ := fun n =>
      let L := 2 * n + 1
      ((Real.sqrt (L : ℝ) / ((L : ℝ) ^ k) : ℝ) : ℂ) * ((lam0 : ℂ) ^ L)⁻¹ *
        ∫ θ in δ..Real.pi, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k L (zArc θ)
    let innerErr : ℕ → ℂ := fun n =>
      let L := 2 * n + 1
      ((Real.sqrt (L : ℝ) / ((L : ℝ) ^ k) : ℝ) : ℂ) * ((lam0 : ℂ) ^ L)⁻¹ *
        ∫ θ in (-δ)..δ, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) *
          (S k L (zArc θ) - mainTerm k L lam θ)
    let innerMain : ℕ → ℂ := fun n =>
      let L := 2 * n + 1
      ((Real.sqrt (L : ℝ) / ((L : ℝ) ^ k) : ℝ) : ℂ) * ((lam0 : ℂ) ^ L)⁻¹ *
        ∫ θ in (-δ)..δ, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k L lam θ
    have hS_int : ∀ (n : ℕ) (a b : ℝ), IntervalIntegrable
        (fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k (2 * n + 1) (zArc θ)) volume a b := by
      intro n a b
      apply Continuous.intervalIntegrable
      exact (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)).mul
        (continuous_S k (2 * n + 1))
    have hMain_int : ∀ (n : ℕ), IntervalIntegrable
        (fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k (2 * n + 1) lam θ)
        volume (-δ) δ := by
      intro n
      exact (continuousOn_mainTerm_integrand hlam_cont hlam_ne_on hPi_cont n).intervalIntegrable_of_Icc (by linarith)
    have hI_split : ∀ n : ℕ, I_seq n = outerL n + innerMain n + innerErr n + outerR n := by
      intro n
      dsimp only [I_seq, outerL, innerMain, innerErr, outerR]
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hS_int n (-Real.pi) (-δ)) (hS_int n (-δ) δ)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hS_int n (-Real.pi) δ) (hS_int n δ Real.pi)
      have hsub : ∫ θ in (-δ)..δ,
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * (S k (2 * n + 1) (zArc θ) - mainTerm k (2 * n + 1) lam θ) =
          (∫ θ in (-δ)..δ, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k (2 * n + 1) (zArc θ)) -
          (∫ θ in (-δ)..δ, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k (2 * n + 1) lam θ) := by
        have hfn : (fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) *
              (S k (2 * n + 1) (zArc θ) - mainTerm k (2 * n + 1) lam θ)) =
            (fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k (2 * n + 1) (zArc θ) -
              Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * mainTerm k (2 * n + 1) lam θ) := by
          ext θ; ring
        rw [hfn, intervalIntegral.integral_sub (hS_int n (-δ) δ) (hMain_int n)]
      rw [hsub, ← h2, ← h1]
      ring
    have hpoly_exp_zero : ∀ {r : ℝ}, 0 < r → r < 1 →
        Tendsto (fun n : ℕ => ((2 * n + 1 : ℝ) ^ 2) * r ^ (2 * n + 1)) atTop (𝓝 0) := by
      intro r hr0 hr1
      have hinv : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
      have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 2 hinv).comp
        (Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩) :
          Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop)
      refine h0.congr ?_
      intro n
      dsimp only [Function.comp_apply]
      push_cast
      rw [inv_pow, div_inv_eq_mul]
    have houter_tend : ∀ a b : ℝ, a ≤ b → (∀ θ ∈ Set.uIoc a b, δ ≤ |θ| ∧ |θ| ≤ Real.pi) →
        Tendsto (fun n : ℕ =>
          let L := 2 * n + 1
          ((Real.sqrt (L : ℝ) / ((L : ℝ) ^ k) : ℝ) : ℂ) * ((lam0 : ℂ) ^ L)⁻¹ *
            ∫ θ in a..b, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k L (zArc θ))
          atTop (𝓝 0) := by
      intro a b hab hdom
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom_tend : Tendsto (fun n : ℕ =>
          (C_out * (b - a) * (2 ^ (k + 1))) * (((2 * n + 1 : ℝ) ^ 2) * η ^ (2 * n + 1))) atTop (𝓝 0) := by
        simpa using (hpoly_exp_zero hη_pos hη_lt).const_mul (C_out * (b - a) * (2 ^ (k + 1)))
      refine squeeze_zero (fun _ => norm_nonneg _) ?_ hdom_tend
      intro n
      dsimp only
      set L : ℕ := 2 * n + 1
      have hL1 : 1 ≤ L := by omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hlam_pos := lam0_pos
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos lam0_pos]
      have hint_le : ‖∫ θ in a..b, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k L (zArc θ)‖ ≤
          (C_out * ((L + 1 : ℝ) ^ (k + 1)) * (η * lam0) ^ L) * |b - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun θ hθ => ?_)
        have hθ' := hdom θ hθ
        rw [norm_mul]
        have hexp1 : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
          have : -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, one_mul]
        exact hS_out θ hθ'.1 hθ'.2 L hL1
      have hba : |b - a| = b - a := abs_of_nonneg (by linarith)
      rw [hba] at hint_le
      have hL2 : (L + 1 : ℝ) ≤ 2 * (L : ℝ) := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        linarith
      have hLpow : (L + 1 : ℝ) ^ (k + 1) ≤ (2 ^ (k + 1)) * (L : ℝ) ^ (k + 1) := by
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hL2 (k + 1)
      have hsqrt_le : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
        have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        have : Real.sqrt (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by rw [Real.sq_sqrt hLpos.le]; nlinarith
        nlinarith [Real.sqrt_nonneg (L : ℝ)]
      have hLcast : (L : ℝ) = 2 * (n : ℝ) + 1 := by dsimp only [L]; push_cast; rfl
      calc Real.sqrt (L : ℝ) / (L : ℝ) ^ k * (lam0 ^ L)⁻¹ *
              ‖∫ θ in a..b, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k L (zArc θ)‖
          ≤ Real.sqrt (L : ℝ) / (L : ℝ) ^ k * (lam0 ^ L)⁻¹ *
              ((C_out * ((2 ^ (k + 1)) * (L : ℝ) ^ (k + 1)) * (η ^ L * lam0 ^ L)) * (b - a)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hmul_el : (η * lam0) ^ L = η ^ L * lam0 ^ L := mul_pow η lam0 L
            rw [← hmul_el]
            exact le_trans hint_le (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow hCout_pos.le)
                (by positivity : 0 ≤ (η * lam0) ^ L))
              (by linarith))
        _ = C_out * (b - a) * (2 ^ (k + 1)) * (Real.sqrt (L : ℝ) * (L : ℝ) * η ^ L) := by
            have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
            have hlamne : lam0 ^ L ≠ 0 := pow_ne_zero L lam0_pos.ne'
            field_simp [hLne, hlamne]
            ring
        _ ≤ C_out * (b - a) * (2 ^ (k + 1)) * ((2 * (n : ℝ) + 1) ^ 2 * η ^ L) := by
            rw [← hLcast, sq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le hLpos.le) (by positivity)
    have houterL_tend : Tendsto outerL atTop (𝓝 0) :=
      houter_tend (-Real.pi) (-δ) (by linarith) (fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith : -Real.pi ≤ -δ)] at hθ
        have h1 : θ < 0 := by linarith [hθ.2]
        rw [abs_of_neg h1]
        exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    have houterR_tend : Tendsto outerR atTop (𝓝 0) :=
      houter_tend δ Real.pi hδ_le_pi (fun θ hθ => by
        rw [Set.uIoc_of_le hδ_le_pi] at hθ
        have h1 : 0 ≤ θ := by linarith [hθ.1]
        rw [abs_of_nonneg h1]
        exact ⟨le_of_lt hθ.1, hθ.2⟩)
    have hinnerErr_tend : Tendsto innerErr atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let r_B : ℝ := (185 / 100 : ℝ) / lam0
      have hrB_pos : 0 < r_B := div_pos (by norm_num) lam0_pos
      have hrB_lt : r_B < 1 := (div_lt_one lam0_pos).mpr (by linarith [lam0_bounds.1])
      let g_err : ℕ → ℝ := fun n =>
        (A_k * Real.sqrt (Real.pi / (sig2 / 4))) / (2 * (n : ℝ) + 1) +
        (B_k * (2 * δ) * (2 ^ (k + 1))) * ((2 * (n : ℝ) + 1) ^ 2 * r_B ^ (2 * n + 1))
      have hg_tend : Tendsto g_err atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (A_k * Real.sqrt (Real.pi / (sig2 / 4))) / (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
          have hinf : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop hinf
        have h2 : Tendsto (fun n : ℕ => (B_k * (2 * δ) * (2 ^ (k + 1))) *
            ((2 * (n : ℝ) + 1) ^ 2 * r_B ^ (2 * n + 1))) atTop (𝓝 0) := by
          simpa using (hpoly_exp_zero hrB_pos hrB_lt).const_mul (B_k * (2 * δ) * (2 ^ (k + 1)))
        simpa [g_err] using h1.add h2
      refine squeeze_zero_norm' ?_ hg_tend
      filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      dsimp only [innerErr, g_err]
      set L : ℕ := 2 * n + 1
      have hLk : max k 1 ≤ L := by omega
      have hL1 : 1 ≤ L := by omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hlam_pos := lam0_pos
      have hsig_pos : 0 < sig2 := lt_trans (by norm_num) sig2_pos
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos lam0_pos]
      have hbound_int : ‖∫ θ in (-δ)..δ, Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) *
            (S k L (zArc θ) - mainTerm k L lam θ)‖ ≤
          ∫ θ in (-δ)..δ, (A_k * (((L : ℝ) ^ k) / (L : ℝ)) * (lam0 ^ L * Real.exp (-(sig2 / 4) * (L : ℝ) * θ ^ 2)) +
            B_k * ((L + 1 : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
        · filter_upwards with θ hθ
          have hθcc : θ ∈ Set.Icc (-δ) δ := ⟨le_of_lt hθ.1, hθ.2⟩
          rw [norm_mul]
          have hexp1 : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
            have : -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp1, one_mul]
          have h1 := hErr_local L hLk θ hθcc
          have hlam_gauss : ‖lam θ‖ ^ L ≤ lam0 ^ L * Real.exp (-(sig2 / 4) * (L : ℝ) * θ ^ 2) := by
            have hq := (hlam_props θ hθcc).2.2.1
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos lam0_pos] at hq
            have hqp := pow_le_pow_left₀ (by positivity) hq L
            rw [div_pow, div_le_iff₀ (pow_pos lam0_pos L), ← Real.exp_nat_mul] at hqp
            have heq : (L : ℝ) * (-(sig2 / 4) * θ ^ 2) = -(sig2 / 4) * (L : ℝ) * θ ^ 2 := by ring
            rw [heq] at hqp
            linarith
          exact le_trans h1
            (add_le_add (mul_le_mul_of_nonneg_left hlam_gauss
              (by positivity : 0 ≤ A_k * (((L : ℝ) ^ k) / (L : ℝ)))) le_rfl)
        · apply Continuous.intervalIntegrable; fun_prop
      have hint_eval : ∫ θ in (-δ)..δ,
            (A_k * (((L : ℝ) ^ k) / (L : ℝ)) * (lam0 ^ L * Real.exp (-(sig2 / 4) * (L : ℝ) * θ ^ 2)) +
              B_k * ((L + 1 : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L)) ≤
          A_k * (((L : ℝ) ^ k) / (L : ℝ)) * lam0 ^ L * (Real.sqrt (Real.pi / (sig2 / 4)) / Real.sqrt (L : ℝ)) +
          B_k * ((L + 1 : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L) * (2 * δ) := by
        rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
        refine add_le_add ?_ ?_
        · have hconst : (fun θ : ℝ => A_k * (((L : ℝ) ^ k) / (L : ℝ)) * (lam0 ^ L * Real.exp (-(sig2 / 4) * (L : ℝ) * θ ^ 2))) =
              (fun θ : ℝ => (A_k * (((L : ℝ) ^ k) / (L : ℝ)) * lam0 ^ L) * Real.exp (-(sig2 / 4) * (L : ℝ) * θ ^ 2)) := by
            ext θ; ring
          rw [hconst, intervalIntegral.integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
          have hle_all : ∫ θ in Set.Ioc (-δ) δ, Real.exp (-(sig2 / 4) * (L : ℝ) * θ ^ 2) ≤
              ∫ θ : ℝ, Real.exp (-(sig2 / 4 * (L : ℝ)) * θ ^ 2) := by
            have hfn : (fun θ : ℝ => Real.exp (-(sig2 / 4) * (L : ℝ) * θ ^ 2)) =
                (fun θ : ℝ => Real.exp (-(sig2 / 4 * (L : ℝ)) * θ ^ 2)) := by ext θ; ring_nf
            rw [hfn]
            exact MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
              (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
          rw [integral_gaussian (sig2 / 4 * (L : ℝ))] at hle_all
          have hsq_eq : Real.sqrt (Real.pi / (sig2 / 4 * (L : ℝ))) =
              Real.sqrt (Real.pi / (sig2 / 4)) / Real.sqrt (L : ℝ) := by
            rw [div_mul_eq_div_div, Real.sqrt_div (by positivity)]
          linarith
        · rw [intervalIntegral.integral_const, smul_eq_mul]
          have : δ - -δ = 2 * δ := by ring
          rw [this]; ring_nf; exact le_rfl
      have hL2 : (L + 1 : ℝ) ≤ 2 * (L : ℝ) := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        linarith
      have hLpow : (L + 1 : ℝ) ^ (k + 1) ≤ (2 ^ (k + 1)) * (L : ℝ) ^ (k + 1) := by
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hL2 (k + 1)
      have hsqrt_le : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
        have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        have : Real.sqrt (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by rw [Real.sq_sqrt hLpos.le]; nlinarith
        nlinarith [Real.sqrt_nonneg (L : ℝ)]
      have hLcast : (L : ℝ) = 2 * (n : ℝ) + 1 := by dsimp only [L]; push_cast; rfl
      have h1 := le_trans hbound_int hint_eval
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.sqrt (L : ℝ) / (L : ℝ) ^ k * (lam0 ^ L)⁻¹)
      have hterm1 : Real.sqrt (L : ℝ) / (L : ℝ) ^ k * (lam0 ^ L)⁻¹ *
            (A_k * (((L : ℝ) ^ k) / (L : ℝ)) * lam0 ^ L * (Real.sqrt (Real.pi / (sig2 / 4)) / Real.sqrt (L : ℝ))) =
          A_k * Real.sqrt (Real.pi / (sig2 / 4)) / (2 * (n : ℝ) + 1) := by
        have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
        have hsqne : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
        have hlamne : lam0 ^ L ≠ 0 := pow_ne_zero L lam0_pos.ne'
        rw [← hLcast]; field_simp [hLne, hsqne, hlamne]
      have hterm2 : Real.sqrt (L : ℝ) / (L : ℝ) ^ k * (lam0 ^ L)⁻¹ *
            (B_k * ((L + 1 : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L) * (2 * δ)) ≤
          B_k * (2 * δ) * (2 ^ (k + 1)) * ((2 * (n : ℝ) + 1) ^ 2 * r_B ^ L) := by
        have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
        have hlamne : lam0 ^ L ≠ 0 := pow_ne_zero L lam0_pos.ne'
        have hrB_pow : (185 / 100 : ℝ) ^ L * (lam0 ^ L)⁻¹ = r_B ^ L := by
          dsimp only [r_B]; rw [← div_eq_mul_inv, ← div_pow]
        have hLdiv : (L : ℝ) ^ (k + 1) / (L : ℝ) ^ k = (L : ℝ) := by
          rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero k hLne)]
        calc Real.sqrt (L : ℝ) / (L : ℝ) ^ k * (lam0 ^ L)⁻¹ *
                (B_k * ((L + 1 : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L) * (2 * δ))
            ≤ Real.sqrt (L : ℝ) / (L : ℝ) ^ k * (lam0 ^ L)⁻¹ *
                (B_k * ((2 ^ (k + 1)) * (L : ℝ) ^ (k + 1)) * ((185 / 100 : ℝ) ^ L) * (2 * δ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow hBk) (by positivity))
                (by positivity)) (by positivity)
          _ = B_k * (2 * δ) * (2 ^ (k + 1)) *
                (Real.sqrt (L : ℝ) * (((L : ℝ) ^ (k + 1)) / (L : ℝ) ^ k) * ((185 / 100 : ℝ) ^ L * (lam0 ^ L)⁻¹)) := by
              ring
          _ = B_k * (2 * δ) * (2 ^ (k + 1)) * (Real.sqrt (L : ℝ) * (L : ℝ) * r_B ^ L) := by
              rw [hrB_pow, hLdiv]
          _ ≤ B_k * (2 * δ) * (2 ^ (k + 1)) * ((2 * (n : ℝ) + 1) ^ 2 * r_B ^ L) := by
              rw [← hLcast, sq]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le hLpos.le) (by positivity)
      rw [mul_add] at hmul
      linarith
    have hinnerMain_tend : Tendsto innerMain atTop (𝓝 (targetR : ℂ)) :=
      inner_main_tendsto k hδ_pos hMPi_pos hlam_zero hlam_cont hlam_props hPi_bound hpt_tend
    -- Combine all 4 pieces!
    have hsum_tend := ((houterL_tend.add hinnerMain_tend).add hinnerErr_tend).add houterR_tend
    simp only [zero_add, add_zero] at hsum_tend
    exact hsum_tend.congr (fun n => (hI_split n).symm)
  -- Claim B: relate real ratio to I_seq / targetR * ((2n+1)/(2n))^(k - 3/2)
  have hratio_C : Tendsto (fun n : ℕ =>
      (((T n k : ℝ) / (asympConst k * d0 ^ n * (n : ℝ) ^ ((k : ℝ) - 3 / 2)) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have hdiv_I : Tendsto (fun n : ℕ => I_seq n / (targetR : ℂ)) atTop (𝓝 1) := by
      have h := hI_tend.div_const (targetR : ℂ)
      rwa [div_self (Complex.ofReal_ne_zero.mpr htargetR_pos.ne')] at h
    have hpow_fac : Tendsto (fun n : ℕ => (((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) ^ ((k : ℝ) - 3 / 2) : ℝ))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / (2 * (n : ℝ))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
        have ha := (tendsto_const_nhds (x := (1 : ℝ))).add h0
        rw [add_zero] at ha
        refine ha.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp [hnR]
      have h2 := h1.rpow_const (p := (k : ℝ) - 3 / 2) (Or.inl one_ne_zero)
      rwa [Real.one_rpow] at h2
    have hpow_C : Tendsto (fun n : ℕ =>
        ((((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) ^ ((k : ℝ) - 3 / 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h := (Complex.continuous_ofReal.tendsto 1).comp hpow_fac
      simpa only [Function.comp_def, Complex.ofReal_one] using h
    have hprod := hdiv_I.mul hpow_C
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    set L : ℕ := 2 * n + 1
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hF := fourier_extract_T (k := k) hn z0_pos.ne'
    have hLcast : (L : ℝ) = 2 * (n : ℝ) + 1 := by dsimp only [L]; push_cast; rfl
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlam0_ne : (lam0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lam0_pos.ne'
    have hz0_ne : (z0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z0_pos.ne'
    have hd0_ne : (d0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d0_pos.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have htarget_ne : (targetR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htargetR_pos.ne'
    have hasymp_ne : (asympConst k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (asympConst_pos k).ne'
    have hnrpow_ne : (((n : ℝ) ^ ((k : ℝ) - 3 / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne'
    -- Express (T n k : ℂ) in terms of I_seq n
    have hT_I : (T n k : ℂ) = ((lam0 : ℂ) * (d0 : ℂ) ^ n) * (2 * (Real.pi : ℂ))⁻¹ *
        ((((L : ℝ) ^ k) / ((L : ℝ) * Real.sqrt (L : ℝ)) : ℝ) : ℂ) * I_seq n := by
      have hdz : ((z0 : ℂ) ^ n)⁻¹ * (lam0 : ℂ) ^ L = (lam0 : ℂ) * (d0 : ℂ) ^ n := by
        have hz_eq : (z0 : ℂ) = (lam0 : ℂ) ^ 2 / (d0 : ℂ) := by unfold z0; push_cast; rfl
        rw [hz_eq, div_pow, inv_div]
        have hL2n : (lam0 : ℂ) ^ L = (lam0 : ℂ) ^ (2 * n) * (lam0 : ℂ) := by
          dsimp only [L]; rw [pow_succ]
        rw [hL2n, pow_mul]
        field_simp [hlam0_ne, hd0_ne]
      have hsqne : (Real.sqrt (L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hLpos).ne'
      set J : ℂ := ∫ (θ : ℝ) in -Real.pi..Real.pi,
        Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) * S k L (zArc θ)
      have hI_J : I_seq n = (((Real.sqrt (L : ℝ) / (L : ℝ) ^ k : ℝ) : ℂ)) * ((lam0 : ℂ) ^ L)⁻¹ * J := rfl
      have hF_J : (L : ℂ) * (T n k : ℂ) = ((z0 : ℂ) ^ n)⁻¹ * (2 * (Real.pi : ℂ))⁻¹ * J := by
        have hF1 : (((2 * n + 1) * T n k : ℕ) : ℂ) = (L : ℂ) * (T n k : ℂ) := by
          dsimp only [L]; push_cast; rfl
        rw [← hF1, hF]; rfl
      have hF' : (L : ℂ) * (T n k : ℂ) = ((z0 : ℂ) ^ n)⁻¹ * (2 * (Real.pi : ℂ))⁻¹ *
          ((((L : ℝ) ^ k / Real.sqrt (L : ℝ) : ℝ) : ℂ) * (lam0 : ℂ) ^ L * I_seq n) := by
        rw [hF_J, hI_J]
        simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
        field_simp [hLne, hsqne, hlam0_ne]
      have hLmul : (L : ℂ) * (T n k : ℂ) = (L : ℂ) * (((lam0 : ℂ) * (d0 : ℂ) ^ n) *
          (2 * (Real.pi : ℂ))⁻¹ * ((((L : ℝ) ^ k) / ((L : ℝ) * Real.sqrt (L : ℝ)) : ℝ) : ℂ) * I_seq n) := by
        rw [hF', ← hdz]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
        field_simp [hLne, hsqne, hlam0_ne, hz0_ne, hpi_ne]
      exact mul_left_cancel₀ hLne hLmul
    -- Real identity for the power / constant factors
    have hrpow_id : (((L : ℝ) ^ k) / ((L : ℝ) * Real.sqrt (L : ℝ))) / ((n : ℝ) ^ ((k : ℝ) - 3 / 2)) =
        (2 : ℝ) ^ k / (2 * Real.sqrt 2) * (((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) ^ ((k : ℝ) - 3 / 2)) := by
      have hLrpow : ((L : ℝ) ^ k) / ((L : ℝ) * Real.sqrt (L : ℝ)) = (L : ℝ) ^ ((k : ℝ) - 3 / 2) := by
        rw [Real.rpow_sub hLpos, Real.rpow_natCast]
        congr 1
        have h32 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
        rw [h32, Real.rpow_add hLpos, Real.rpow_one, Real.sqrt_eq_rpow]
      have h2rpow : (2 : ℝ) ^ k / (2 * Real.sqrt 2) = (2 : ℝ) ^ ((k : ℝ) - 3 / 2) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        congr 1
        have h32 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
        rw [h32, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hLrpow, h2rpow, ← Real.div_rpow hLpos.le hn_pos.le, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      congr 1
      rw [hLcast]
      field_simp [hn_pos.ne']
    have hconst_id : lam0 * (2 * Real.pi)⁻¹ * ((2 : ℝ) ^ k / (2 * Real.sqrt 2)) / asympConst k = targetR⁻¹ := by
      have hsig_pos : 0 < sig2 := lt_trans (by norm_num) sig2_pos
      have hpi_pos := Real.pi_pos
      have hz0_pos := z0_pos
      have hlam0_pos := lam0_pos
      have hPi_pos : 0 < projPiR z0 lam0 3 5 := lt_trans (by norm_num) Pi0_35_pos
      have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hsq_rel : Real.sqrt (Real.pi * sig2) * Real.sqrt (2 * Real.pi / sig2) = Real.sqrt 2 * Real.pi := by
        rw [← Real.sqrt_mul (by positivity)]
        have h1 : Real.pi * sig2 * (2 * Real.pi / sig2) = 2 * Real.pi ^ 2 := by
          field_simp [hsig_pos.ne']
        rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq hpi_pos.le]
      dsimp only [asympConst, targetR]
      have h2k : (2 * z0 * projPiR z0 lam0 3 5 / lam0) ^ k =
          (2 : ℝ) ^ k * (z0 * projPiR z0 lam0 3 5 / lam0) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [h2k]
      have hne1 : lam0 ≠ 0 := hlam0_pos.ne'
      have hne2 : Real.pi ≠ 0 := hpi_pos.ne'
      have hne3 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hne4 : (z0 * projPiR z0 lam0 3 5 / lam0) ^ k ≠ 0 := pow_ne_zero k (by positivity)
      have hne5 : (Nat.factorial k : ℝ) ≠ 0 := hfac_pos.ne'
      have hne7 : Real.sqrt (2 * Real.pi / sig2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne8 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hsq_sub : Real.sqrt (Real.pi * sig2) = Real.sqrt 2 * Real.pi / Real.sqrt (2 * Real.pi / sig2) :=
        eq_div_of_mul_eq hne7 hsq_rel
      rw [hsq_sub]
      field_simp [hne1, hne2, hne3, hne4, hne5, hne7, hne8]
      norm_num
    have hconst_C : ((lam0 : ℂ) * (2 * (Real.pi : ℂ))⁻¹ * (((2 : ℝ) ^ k / (2 * Real.sqrt 2) : ℝ) : ℂ)) /
        (asympConst k : ℂ) = (targetR : ℂ)⁻¹ := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hconst_id
      simpa using this
    have hrpow_C : ((((L : ℝ) ^ k) / ((L : ℝ) * Real.sqrt (L : ℝ)) : ℝ) : ℂ) /
        (((n : ℝ) ^ ((k : ℝ) - 3 / 2) : ℝ) : ℂ) =
        (((2 : ℝ) ^ k / (2 * Real.sqrt 2) : ℝ) : ℂ) *
          ((((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) ^ ((k : ℝ) - 3 / 2) : ℝ) : ℂ) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hrpow_id
      simpa using this
    symm
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [hT_I]
    calc ((lam0 : ℂ) * (d0 : ℂ) ^ n * (2 * (Real.pi : ℂ))⁻¹ *
            ((((L : ℝ) ^ k) / ((L : ℝ) * Real.sqrt (L : ℝ)) : ℝ) : ℂ) * I_seq n) /
          ((asympConst k : ℂ) * (d0 : ℂ) ^ n * (((n : ℝ) ^ ((k : ℝ) - 3 / 2) : ℝ) : ℂ))
        = (((lam0 : ℂ) * (2 * (Real.pi : ℂ))⁻¹) / (asympConst k : ℂ)) *
          (((((L : ℝ) ^ k) / ((L : ℝ) * Real.sqrt (L : ℝ)) : ℝ) : ℂ) /
            (((n : ℝ) ^ ((k : ℝ) - 3 / 2) : ℝ) : ℂ)) * I_seq n := by
          field_simp [hd0_ne, hasymp_ne, hnrpow_ne]
      _ = (((lam0 : ℂ) * (2 * (Real.pi : ℂ))⁻¹ * (((2 : ℝ) ^ k / (2 * Real.sqrt 2) : ℝ) : ℂ)) /
            (asympConst k : ℂ)) * I_seq n *
          ((((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) ^ ((k : ℝ) - 3 / 2) : ℝ) : ℂ) := by
          rw [hrpow_C]; ring
      _ = I_seq n / (targetR : ℂ) *
          ((((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) ^ ((k : ℝ) - 3 / 2) : ℝ) : ℂ) := by
          rw [hconst_C]; ring
  have hre := (Complex.continuous_re.tendsto 1).comp hratio_C
  simpa only [Function.comp_def, Complex.one_re, Complex.ofReal_re] using hre

theorem main_proof :
    ∃ d : ℝ, 3.88 < d ∧ d < 3.89 ∧
      d ^ 8 - 2 * d ^ 7 - 10 * d ^ 6 + 12 * d ^ 5 - 5 * d ^ 4 - 2 * d ^ 3 - 5 * d ^ 2 - 8 * d - 3 = 0 ∧
      ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧
        Tendsto (fun n : ℕ => (T n k : ℝ) / (c * d ^ n * (n : ℝ) ^ ((k : ℝ) - 3 / 2)))
          atTop (𝓝 1) :=
  ⟨d0, d0_bounds.1, d0_bounds.2, octic_d0, fun k => ⟨asympConst k, asympConst_pos k, asymp_T k⟩⟩

end A243366Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a243366.main :=
  A243366Proof.main_proof
