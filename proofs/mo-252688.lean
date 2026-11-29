import OMAStatements.S_mo_252688
import Mathlib

namespace MO252688Proof

open OMA.S_mo_252688

/-! ### Step 1: Basic Young diagram properties -/

lemma conj_antitone {n : ℕ} (p : Nat.Partition n) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    conj p j₂ ≤ conj p j₁ := by
  unfold conj
  have hle : p.parts.filter (fun x => j₂ ≤ x) ≤ p.parts.filter (fun x => j₁ ≤ x) := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases h2 : j₂ ≤ a
    · have h1 : j₁ ≤ a := le_trans h h2
      simp [h2, h1]
    · simp [h2]
  exact Multiset.card_le_card hle

lemma conj_eq_zero_of_gt {n : ℕ} (p : Nat.Partition n) {j : ℕ} (hj : n < j) :
    conj p j = 0 := by
  unfold conj
  rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rw [Multiset.mem_filter] at hx
  have hxn : x ≤ n := Nat.Partition.le_of_mem_parts hx.1
  omega

lemma conj_one {n : ℕ} (p : Nat.Partition n) : conj p 1 = p.parts.card := by
  unfold conj
  congr 1
  rw [Multiset.filter_eq_self]
  intro x hx
  exact p.parts_pos hx

lemma conj_le_card {n : ℕ} (p : Nat.Partition n) (j : ℕ) : conj p j ≤ p.parts.card := by
  unfold conj
  exact Multiset.card_le_card (Multiset.filter_le _ _)

lemma filter_Icc_eq_Icc_of_antitone {n : ℕ} (f : ℕ → ℕ)
    (hf : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → f b ≤ f a) (i : ℕ) :
    (Finset.Icc 1 n).filter (fun j => i ≤ f j) =
      Finset.Icc 1 (((Finset.Icc 1 n).filter (fun j => i ≤ f j)).card) := by
  set T := (Finset.Icc 1 n).filter (fun j => i ≤ f j)
  have hsub : T ⊆ Finset.Icc 1 T.card := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxIcc := Finset.mem_Icc.mp hx'.1
    rw [Finset.mem_Icc]
    refine ⟨hxIcc.1, ?_⟩
    have hpre : Finset.Icc 1 x ⊆ T := by
      intro y hy
      have hyIcc := Finset.mem_Icc.mp hy
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hyIcc.1, le_trans hyIcc.2 hxIcc.2⟩, le_trans hx'.2 (hf y x hyIcc.1 hyIcc.2 hxIcc.2)⟩
    have hcard := Finset.card_le_card hpre
    rw [Nat.card_Icc] at hcard
    omega
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Nat.card_Icc]
  omega

lemma row_antitone {n : ℕ} (p : Nat.Partition n) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    row p i₂ ≤ row p i₁ := by
  unfold row
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, le_trans h hj.2⟩

lemma row_le_n {n : ℕ} (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  unfold row
  calc ((Finset.Icc 1 n).filter (fun j => i ≤ conj p j)).card
      ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by rw [Nat.card_Icc]; omega

lemma le_row_iff_le_conj {n : ℕ} (p : Nat.Partition n) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    j ≤ row p i ↔ i ≤ conj p j := by
  have hset : (Finset.Icc 1 n).filter (fun k => i ≤ conj p k) = Finset.Icc 1 (row p i) :=
    filter_Icc_eq_Icc_of_antitone (conj p) (fun _ _ _ hab _ => conj_antitone p hab) i
  constructor
  · intro hjr
    have hmem : j ∈ Finset.Icc 1 (row p i) := Finset.mem_Icc.mpr ⟨hj, hjr⟩
    rw [← hset, Finset.mem_filter] at hmem
    exact hmem.2
  · intro hic
    have hjn : j ≤ n := by
      by_contra hgt
      push Not at hgt
      have h0 := conj_eq_zero_of_gt p hgt
      omega
    have hmem : j ∈ (Finset.Icc 1 n).filter (fun k => i ≤ conj p k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hjn⟩, hic⟩
    rw [hset, Finset.mem_Icc] at hmem
    exact hmem.2

lemma row_pos_iff {n : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ row p i ↔ i ≤ p.parts.card := by
  rw [le_row_iff_le_conj p hi le_rfl, conj_one]

lemma row_eq_zero_of_gt_card {n : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : p.parts.card < i) :
    row p i = 0 := by
  by_contra hne
  have h1 : 1 ≤ row p i := by omega
  have h2 : i ≤ p.parts.card := (row_pos_iff p (by omega)).mp h1
  omega

lemma hook_pos {n : ℕ} (p : Nat.Partition n) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hjr : j ≤ row p i) : 0 < hook p i j := by
  have hic : i ≤ conj p j := (le_row_iff_le_conj p hi hj).mp hjr
  unfold hook
  omega

lemma count_add_conj_succ {n : ℕ} (p : Nat.Partition n) (x : ℕ) :
    p.parts.count x + conj p (x + 1) = conj p x := by
  unfold conj
  have hsplit : p.parts.filter (fun y => x ≤ y) =
      p.parts.filter (fun y => y = x) + p.parts.filter (fun y => x + 1 ≤ y) := by
    rw [Multiset.ext]
    intro a
    rw [Multiset.count_add]
    simp only [Multiset.count_filter]
    split_ifs <;> omega
  have hcnt : (p.parts.filter (fun y => y = x)).card = p.parts.count x := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    apply Multiset.filter_congr
    intro y _
    exact eq_comm
  have hcard := congrArg Multiset.card hsplit
  rw [Multiset.card_add, hcnt] at hcard
  omega

lemma partition_eq_of_conj_eq {n : ℕ} {p q : Nat.Partition n}
    (h : ∀ j, 1 ≤ j → conj p j = conj q j) : p = q := by
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hp0 : p.parts.count 0 = 0 :=
      Multiset.count_eq_zero.mpr (fun h0 => Nat.lt_irrefl 0 (p.parts_pos h0))
    have hq0 : q.parts.count 0 = 0 :=
      Multiset.count_eq_zero.mpr (fun h0 => Nat.lt_irrefl 0 (q.parts_pos h0))
    rw [hp0, hq0]
  · have hp := count_add_conj_succ p x
    have hq := count_add_conj_succ q x
    have h1 := h x hx
    have h2 := h (x + 1) (by omega)
    omega

lemma partition_eq_of_row_eq {n : ℕ} {p q : Nat.Partition n}
    (h : ∀ i, 1 ≤ i → row p i = row q i) : p = q := by
  apply partition_eq_of_conj_eq
  intro j hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : conj p j + 1 ≤ conj q j := by omega
    have h2 : j ≤ row q (conj p j + 1) := (le_row_iff_le_conj q (by omega) hj).mpr h1
    rw [← h (conj p j + 1) (by omega)] at h2
    have h3 : conj p j + 1 ≤ conj p j := (le_row_iff_le_conj p (by omega) hj).mp h2
    omega
  · have h1 : conj q j + 1 ≤ conj p j := by omega
    have h2 : j ≤ row p (conj q j + 1) := (le_row_iff_le_conj p (by omega) hj).mpr h1
    rw [h (conj q j + 1) (by omega)] at h2
    have h3 : conj q j + 1 ≤ conj q j := (le_row_iff_le_conj q (by omega) hj).mp h2
    omega

lemma sum_conj_eq {n : ℕ} (p : Nat.Partition n) :
    ∑ j ∈ Finset.Icc 1 n, conj p j = n := by
  have h1 : ∀ j, conj p j = (p.parts.map (fun x => if j ≤ x then 1 else 0)).sum := by
    intro j
    unfold conj
    induction p.parts using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      by_cases hja : j ≤ a
      · simp [Multiset.filter_cons_of_pos, hja, ih, add_comm]
      · simp [Multiset.filter_cons_of_neg, hja, ih]
  simp_rw [h1]
  have hswap : ∀ s : Multiset ℕ,
      ∑ j ∈ Finset.Icc 1 n, (s.map (fun x => if j ≤ x then 1 else 0)).sum =
      (s.map (fun x => ∑ j ∈ Finset.Icc 1 n, if j ≤ x then 1 else 0)).sum := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
  rw [hswap]
  have hmap : p.parts.map (fun x => ∑ j ∈ Finset.Icc 1 n, if j ≤ x then 1 else 0) = p.parts := by
    conv_rhs => rw [← Multiset.map_id p.parts]
    apply Multiset.map_congr rfl
    intro x hx
    have hx1 : 1 ≤ x := p.parts_pos hx
    have hxn : x ≤ n := Nat.Partition.le_of_mem_parts hx
    simp only [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.Icc 1 n).filter (fun j => j ≤ x) = Finset.Icc 1 x := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    simp only [id_eq]
    omega
  rw [hmap, p.parts_sum]

lemma sum_row_eq {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ Finset.Icc 1 n, row p i = n := by
  have hcard_le : p.parts.card ≤ n := by
    have h0 : p.parts.card = conj p 1 := (conj_one p).symm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [h0]
      have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      calc conj p 1 ≤ ∑ j ∈ Finset.Icc 1 n, conj p j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        _ = n := sum_conj_eq p
  have hsum : ∑ i ∈ Finset.Icc 1 n, row p i = ∑ j ∈ Finset.Icc 1 n, conj p j := by
    unfold row
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_boole, Nat.cast_id]
    have hle : conj p j ≤ n := le_trans (conj_le_card p j) hcard_le
    have hfilt : (Finset.Icc 1 n).filter (fun i => i ≤ conj p j) = Finset.Icc 1 (conj p j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [hsum, sum_conj_eq]

/-! ### Step 2: Special partitions and `ratioProd` -/

def IsSpecial {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ k ∈ Finset.Icc 1 n, k ≤ row p k → conj p k = row p k + 1

instance {n : ℕ} : DecidablePred (IsSpecial (n := n)) := fun p =>
  inferInstanceAs (Decidable (∀ k ∈ Finset.Icc 1 n, k ≤ row p k → conj p k = row p k + 1))

lemma ratioProd_sq_eq_one_of_isSpecial {n : ℕ} {p : Nat.Partition n} (hp : IsSpecial p) :
    ratioProd p ^ 2 = 1 := by
  unfold ratioProd
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i hi
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro j hj
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjr : j ≤ row p i := (Finset.mem_Icc.mp hj).2
  have hhook_pos : 0 < hook p i j := hook_pos p hi1 hj1 hjr
  have hhook_ne : (hook p i j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hhook_pos)
  have hcases : csp p i j = hook p i j ∨ csp p i j = -hook p i j := by
    by_cases hji : j < i
    · left
      have hic : i ≤ conj p j := (le_row_iff_le_conj p hi1 hj1).mp hjr
      have hjc : j ≤ conj p j := by omega
      have hjj : j ≤ row p j := (le_row_iff_le_conj p hj1 hj1).mpr hjc
      have hjn : j ≤ n := le_trans hjj (row_le_n p j)
      have hsp := hp j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩) hjj
      unfold csp hook
      rw [if_pos hji]
      omega
    · right
      have hir : i ≤ row p i := by omega
      have hin : i ≤ n := le_trans hir (row_le_n p i)
      have hsp := hp i (Finset.mem_Icc.mpr ⟨hi1, hin⟩) hir
      unfold csp hook
      rw [if_neg hji]
      omega
  rcases hcases with h1 | h2
  · rw [h1, div_self hhook_ne, one_pow]
  · rw [h2, Int.cast_neg, neg_div, div_self hhook_ne, neg_one_sq]

lemma maya_complement {n : ℕ} (p : Nat.Partition n) (m : ℤ) :
    (∃ i : ℕ, 1 ≤ i ∧ (row p i : ℤ) - i = m) ∨
    (∃ j : ℕ, 1 ≤ j ∧ (j : ℤ) - 1 - conj p j = m) := by
  have hex : ∃ i : ℕ, 1 ≤ i ∧ (row p i : ℤ) - i ≤ m := by
    refine ⟨max (p.parts.card + 1) ((-m).toNat + 1), by omega, ?_⟩
    have h0 : row p (max (p.parts.card + 1) ((-m).toNat + 1)) = 0 :=
      row_eq_zero_of_gt_card p (by omega)
    rw [h0]
    omega
  classical
  let i₀ := Nat.find hex
  have hi₀ : 1 ≤ i₀ ∧ (row p i₀ : ℤ) - i₀ ≤ m := Nat.find_spec hex
  by_cases heq : (row p i₀ : ℤ) - i₀ = m
  · exact Or.inl ⟨i₀, hi₀.1, heq⟩
  · right
    have hlt : (row p i₀ : ℤ) - i₀ < m := lt_of_le_of_ne hi₀.2 heq
    have hpos : 0 < m + i₀ := by omega
    let j : ℕ := (m + i₀).toNat
    have hj_cast : (j : ℤ) = m + i₀ := Int.toNat_of_nonneg (by omega)
    have hj1 : 1 ≤ j := by omega
    have hconj_le : conj p j ≤ i₀ - 1 := by
      by_contra hgt
      push Not at hgt
      have hi₀c : i₀ ≤ conj p j := by omega
      have hjr : j ≤ row p i₀ := (le_row_iff_le_conj p hi₀.1 hj1).mpr hi₀c
      omega
    have hconj_ge : i₀ - 1 ≤ conj p j := by
      by_cases hi1 : i₀ = 1
      · omega
      · have hmin := Nat.find_min hex (m := i₀ - 1) (by omega)
        have hgt : m < (row p (i₀ - 1) : ℤ) - ((i₀ - 1 : ℕ) : ℤ) := by
          by_contra hle
          push Not at hle
          exact hmin ⟨by omega, hle⟩
        have hjr : j ≤ row p (i₀ - 1) := by omega
        exact (le_row_iff_le_conj p (by omega) hj1).mp hjr
    have hconj_eq : conj p j = i₀ - 1 := le_antisymm hconj_le hconj_ge
    refine ⟨j, hj1, ?_⟩
    omega

lemma exists_zero_csp_of_not_isSpecial {n : ℕ} {p : Nat.Partition n} (hnp : ¬ IsSpecial p) :
    ∃ i ∈ Finset.Icc 1 p.parts.card, ∃ j ∈ Finset.Icc 1 (row p i), csp p i j = 0 := by
  let K := (Finset.Icc 1 n).filter (fun k => k ≤ row p k ∧ conj p k ≠ row p k + 1)
  have hKne : K.Nonempty := by
    unfold IsSpecial at hnp
    push Not at hnp
    obtain ⟨k, hkIcc, hkr, hne⟩ := hnp
    exact ⟨k, Finset.mem_filter.mpr ⟨hkIcc, hkr, hne⟩⟩
  let k := K.max' hKne
  have hkMem : k ∈ K := Finset.max'_mem K hKne
  have hkFilt := Finset.mem_filter.mp hkMem
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkFilt.1).1
  have hkr : k ≤ row p k := hkFilt.2.1
  have hkne : conj p k ≠ row p k + 1 := hkFilt.2.2
  have hkc : k ≤ conj p k := (le_row_iff_le_conj p hk1 hk1).mp hkr
  have hk_card : k ≤ p.parts.card := (row_pos_iff p hk1).mp (by omega)
  have hk_max : ∀ t, k < t → t ≤ row p t → conj p t = row p t + 1 := by
    intro t hkt htr
    by_contra htne
    have htn : t ≤ n := le_trans htr (row_le_n p t)
    have htMem : t ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, htn⟩, htr, htne⟩
    have hle : t ≤ k := Finset.le_max' K t htMem
    omega
  by_cases hck : conj p k = k
  · refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_card⟩, k, Finset.mem_Icc.mpr ⟨hk1, hkr⟩, ?_⟩
    unfold csp
    rw [if_neg (lt_irrefl k)]
    omega
  · by_cases hlt : conj p k < row p k + 1
    · set m : ℤ := (conj p k : ℤ) - k - 1
      have hmc := maya_complement p m
      rcases hmc with ⟨i, hi1, him⟩ | ⟨j, hj1, hjm⟩
      · exfalso
        have hir : i ≤ row p i := by omega
        by_cases hik : i ≤ k
        · have hrow := row_antitone p hik
          omega
        · have hsp_i := hk_max i (by omega) hir
          have hconj_i := conj_antitone p (by omega : k ≤ i)
          omega
      · have hkj : k < j := by
          by_contra hle
          push Not at hle
          have hconj_j := conj_antitone p hle
          omega
        have hjr : j ≤ row p k := by
          by_contra hgt
          push Not at hgt
          have hnc : ¬ (k ≤ conj p j) := by
            intro hc
            have := (le_row_iff_le_conj p hk1 hj1).mpr hc
            omega
          omega
        refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_card⟩, j, Finset.mem_Icc.mpr ⟨hj1, hjr⟩, ?_⟩
        unfold csp
        rw [if_neg (by omega : ¬ j < k)]
        omega
    · set m : ℤ := (k : ℤ) - row p k - 2
      have hmc := maya_complement p m
      rcases hmc with ⟨i, hi1, him⟩ | ⟨j, hj1, hjm⟩
      · have hki : k < i := by
          by_contra hle
          push Not at hle
          have hrow := row_antitone p hle
          omega
        have hic : i ≤ conj p k := by
          by_contra hgt
          push Not at hgt
          have hnr : ¬ (k ≤ row p i) := by
            intro hr
            have := (le_row_iff_le_conj p hi1 hk1).mp hr
            omega
          omega
        have hkri : k ≤ row p i := (le_row_iff_le_conj p hi1 hk1).mpr hic
        have hi_card : i ≤ p.parts.card := (row_pos_iff p hi1).mp (by omega)
        refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi_card⟩, k, Finset.mem_Icc.mpr ⟨hk1, hkri⟩, ?_⟩
        unfold csp
        rw [if_pos hki]
        omega
      · exfalso
        have hjc : j ≤ conj p j := by omega
        have hjr : j ≤ row p j := (le_row_iff_le_conj p hj1 hj1).mpr hjc
        by_cases hjk : j ≤ k
        · have hconj_j := conj_antitone p hjk
          omega
        · have hsp_j := hk_max j (by omega) hjr
          have hrow_j := row_antitone p (by omega : k ≤ j)
          omega

lemma ratioProd_eq_zero_of_not_isSpecial {n : ℕ} {p : Nat.Partition n} (hnp : ¬ IsSpecial p) :
    ratioProd p = 0 := by
  obtain ⟨i, hi, j, hj, hcsp⟩ := exists_zero_csp_of_not_isSpecial hnp
  unfold ratioProd
  apply Finset.prod_eq_zero hi
  apply Finset.prod_eq_zero hj
  simp [hcsp]

lemma S_eq_card_isSpecial (n : ℕ) :
    S n = (((Finset.univ : Finset (Nat.Partition n)).filter IsSpecial).card : ℚ) := by
  unfold S
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : IsSpecial p
  · simp [hp, ratioProd_sq_eq_one_of_isSpecial hp]
  · simp [hp, ratioProd_eq_zero_of_not_isSpecial hp]

/-! ### Step 3: Frobenius hook area identity and bijections -/

lemma frobenius_sum_eq {n : ℕ} (p : Nat.Partition n) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ row p k), (row p k - k + 1) +
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ row p k), (conj p k - k) = n := by
  let Diag := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun x => x.2 ≤ row p x.1)
  have hDiag_card : Diag.card = n := by
    rw [← sum_row_eq p]
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_boole, Nat.cast_id]
    have hle : row p i ≤ n := row_le_n p i
    have hfilt : (Finset.Icc 1 n).filter (fun j => j ≤ row p i) = Finset.Icc 1 (row p i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  let Upper := Diag.filter (fun x => x.1 ≤ x.2)
  let Lower := Diag.filter (fun x => ¬ (x.1 ≤ x.2))
  have hsplit : Upper.card + Lower.card = Diag.card := by
    unfold Upper Lower
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _x ∈ Diag, 1
    · apply Finset.sum_congr rfl
      intro x _
      by_cases h : x.1 ≤ x.2 <;> simp [h]
    · simp
  have hUpper : Upper.card =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ row p k), (row p k - k + 1) := by
    have h1 : Upper.card =
        ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).filter (fun j => j ≤ row p i ∧ i ≤ j)).card := by
      unfold Upper Diag
      rw [Finset.filter_filter, Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.card_filter]
    rw [h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hri_le : row p i ≤ n := row_le_n p i
    by_cases hir : i ≤ row p i
    · rw [if_pos hir]
      have hfilt : (Finset.Icc 1 n).filter (fun j => j ≤ row p i ∧ i ≤ j) = Finset.Icc i (row p i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    · rw [if_neg hir]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      omega
  have hLower : Lower.card =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ row p k), (conj p k - k) := by
    have h1 : Lower.card =
        ∑ j ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).filter (fun i => j ≤ row p i ∧ ¬ (i ≤ j))).card := by
      unfold Lower Diag
      rw [Finset.filter_filter, Finset.card_filter, Finset.sum_product_right]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.card_filter]
    rw [h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcard_le : conj p j ≤ n := by
      have hsum := sum_conj_eq p
      calc conj p j ≤ ∑ t ∈ Finset.Icc 1 n, conj p t :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        _ = n := hsum
    by_cases hjr : j ≤ row p j
    · rw [if_pos hjr]
      have hjc : j ≤ conj p j := (le_row_iff_le_conj p hj1 hj1).mp hjr
      have hfilt : (Finset.Icc 1 n).filter (fun i => j ≤ row p i ∧ ¬ (i ≤ j)) =
          Finset.Icc (j + 1) (conj p j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hi1, _⟩, h1, h2⟩
          have hic := (le_row_iff_le_conj p hi1 hj1).mp h1
          omega
        · rintro ⟨h1, h2⟩
          have hi1 : 1 ≤ i := by omega
          have hir := (le_row_iff_le_conj p hi1 hj1).mpr h2
          exact ⟨⟨hi1, le_trans h2 hcard_le⟩, hir, by omega⟩
      rw [hfilt, Nat.card_Icc]
      omega
    · rw [if_neg hjr]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rintro ⟨h1, h2⟩
      have hic := (le_row_iff_le_conj p hi1 hj1).mp h1
      have hjc : j ≤ conj p j := by omega
      exact hjr ((le_row_iff_le_conj p hj1 hj1).mpr hjc)
  omega

lemma two_mul_frobenius_of_isSpecial {n : ℕ} {p : Nat.Partition n} (hp : IsSpecial p) :
    2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ row p k), (row p k - k + 1) = n := by
  have h := frobenius_sum_eq p
  have h2 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ row p k), (conj p k - k) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ row p k), (row p k - k + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hsp := hp k hk'.1 hk'.2
    omega
  omega

lemma not_isSpecial_of_odd {n : ℕ} (hn : n % 2 = 1) (p : Nat.Partition n) : ¬ IsSpecial p := by
  intro hp
  have h := two_mul_frobenius_of_isSpecial hp
  omega

lemma not_mod4eq2_of_odd {n : ℕ} (hn : n % 2 = 1) (p : Nat.Partition n) :
    ¬ (∀ x ∈ p.parts, x % 4 = 2) := by
  intro h
  have hev : ∀ s : Multiset ℕ, (∀ x ∈ s, x % 4 = 2) → Even s.sum := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _; simp
    | cons a t ih =>
      intro hs
      rw [Multiset.sum_cons]
      have ha : a % 4 = 2 := hs a (Multiset.mem_cons_self a t)
      have ha_ev : Even a := ⟨a / 2, by omega⟩
      have ht_ev : Even t.sum := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      exact ha_ev.add ht_ev
  have hsum : Even p.parts.sum := hev p.parts h
  rw [p.parts_sum] at hsum
  obtain ⟨k, hk⟩ := hsum
  omega

lemma strict_dec_bound {r : ℕ} (f : ℕ → ℕ)
    (hf : ∀ a b, 1 ≤ a → a < b → b ≤ r → f b < f a)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    f b + b ≤ f a + a := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; omega
    · have hab' : a ≤ b := by omega
      have h1 := ih hab' (by omega)
      have h2 := hf b (b + 1) (by omega) (by omega) hb
      omega

lemma sum_odd_eq_sq (r : ℕ) : ∑ i ∈ Finset.Icc 1 r, (2 * i - 1) = r * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h, Finset.sum_insert (by simp), ih]
    have : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [this]
    ring

lemma strict_dec_eq_of_image_eq {r₁ r₂ : ℕ} (f g : ℕ → ℕ)
    (hf : ∀ a b, 1 ≤ a → a < b → b ≤ r₁ → f b < f a)
    (hg : ∀ a b, 1 ≤ a → a < b → b ≤ r₂ → g b < g a)
    (him : (Finset.Icc 1 r₁).image f = (Finset.Icc 1 r₂).image g) :
    r₁ = r₂ ∧ ∀ k ∈ Finset.Icc 1 r₁, f k = g k := by
  have hfinj : Set.InjOn f (Finset.Icc 1 r₁ : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hab (ne_of_gt (hf a b ha'.1 hlt hb'.2))
    · exact absurd hab (ne_of_lt (hf b a hb'.1 hgt ha'.2))
  have hginj : Set.InjOn g (Finset.Icc 1 r₂ : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hab (ne_of_gt (hg a b ha'.1 hlt hb'.2))
    · exact absurd hab (ne_of_lt (hg b a hb'.1 hgt ha'.2))
  have hr : r₁ = r₂ := by
    have h1 := Finset.card_image_of_injOn hfinj
    have h2 := Finset.card_image_of_injOn hginj
    rw [him] at h1
    rw [Nat.card_Icc] at h1 h2
    omega
  refine ⟨hr, ?_⟩
  subst hr
  set D := (Finset.Icc 1 r₁).image f
  have hcnt_f : ∀ k ∈ Finset.Icc 1 r₁, (D.filter (fun x => f k < x)).card = k - 1 := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hfilt : D.filter (fun x => f k < x) = (Finset.Icc 1 (k - 1)).image f := by
      ext x
      simp only [D, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨t, ⟨ht1, htr⟩, rfl⟩, hlt⟩
        have htk : t < k := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact lt_irrefl _ hlt
          · exact absurd hlt (not_lt_of_gt (hf k t hk'.1 hgt htr))
        exact ⟨t, ⟨ht1, by omega⟩, rfl⟩
      · rintro ⟨t, ⟨ht1, htk⟩, rfl⟩
        exact ⟨⟨t, ⟨ht1, by omega⟩, rfl⟩, hf t k ht1 (by omega) hk'.2⟩
    rw [hfilt, Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]; omega
    · exact hfinj.mono (by intro x hx; simp only [Finset.mem_coe, Finset.mem_Icc] at hx ⊢; omega)
  have hcnt_g : ∀ k ∈ Finset.Icc 1 r₁, (D.filter (fun x => g k < x)).card = k - 1 := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hfilt : D.filter (fun x => g k < x) = (Finset.Icc 1 (k - 1)).image g := by
      ext x
      simp only [D, him, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨t, ⟨ht1, htr⟩, rfl⟩, hlt⟩
        have htk : t < k := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact lt_irrefl _ hlt
          · exact absurd hlt (not_lt_of_gt (hg k t hk'.1 hgt htr))
        exact ⟨t, ⟨ht1, by omega⟩, rfl⟩
      · rintro ⟨t, ⟨ht1, htk⟩, rfl⟩
        exact ⟨⟨t, ⟨ht1, by omega⟩, rfl⟩, hg t k ht1 (by omega) hk'.2⟩
    rw [hfilt, Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]; omega
    · exact hginj.mono (by intro x hx; simp only [Finset.mem_coe, Finset.mem_Icc] at hx ⊢; omega)
  intro k hk
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hss : D.filter (fun x => g k < x) ⊂ D.filter (fun x => f k < x) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨g k, Finset.mem_filter.mpr ⟨?_, hlt⟩, ?_⟩
        · rw [him]; exact Finset.mem_image_of_mem g hk
        · simp
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hlt hx.2⟩
    have hc := Finset.card_lt_card hss
    rw [hcnt_f k hk, hcnt_g k hk] at hc
    exact lt_irrefl _ hc
  · have hss : D.filter (fun x => f k < x) ⊂ D.filter (fun x => g k < x) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f k, Finset.mem_filter.mpr ⟨?_, hgt⟩, ?_⟩
        · exact Finset.mem_image_of_mem f hk
        · simp
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hgt hx.2⟩
    have hc := Finset.card_lt_card hss
    rw [hcnt_f k hk, hcnt_g k hk] at hc
    exact lt_irrefl _ hc

lemma diag_filter_eq_Icc {n : ℕ} (p : Nat.Partition n) :
    (Finset.Icc 1 n).filter (fun k => k ≤ row p k) =
      Finset.Icc 1 (((Finset.Icc 1 n).filter (fun k => k ≤ row p k)).card) := by
  set T := (Finset.Icc 1 n).filter (fun k => k ≤ row p k)
  have hsub : T ⊆ Finset.Icc 1 T.card := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxIcc := Finset.mem_Icc.mp hx'.1
    rw [Finset.mem_Icc]
    refine ⟨hxIcc.1, ?_⟩
    have hpre : Finset.Icc 1 x ⊆ T := by
      intro y hy
      have hyIcc := Finset.mem_Icc.mp hy
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hyIcc.1, le_trans hyIcc.2 hxIcc.2⟩, ?_⟩
      exact le_trans hyIcc.2 (le_trans hx'.2 (row_antitone p hyIcc.2))
    have hcard := Finset.card_le_card hpre
    rw [Nat.card_Icc] at hcard
    omega
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Nat.card_Icc]
  omega

/-- Forward map from special partitions of `2 * m` to distinct-part partitions of `m`. -/
def specialToDistinct {m : ℕ} (p : Nat.Partition (2 * m)) (hp : IsSpecial p) :
    Nat.Partition m :=
  let I := (Finset.Icc 1 (2 * m)).filter (fun k => k ≤ row p k)
  let D := I.image (fun k => row p k - k + 1)
  { parts := D.val
    parts_pos := by
      intro x hx
      have hx' : x ∈ D := hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx'
      omega
    parts_sum := by
      have hinj : Set.InjOn (fun k => row p k - k + 1) (I : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hrow := row_antitone p (le_of_lt hlt)
          omega
        · have hrow := row_antitone p (le_of_lt hgt)
          omega
      have hDval : D.val.sum = ∑ x ∈ D, x := by
        change D.val.sum = (D.val.map (fun x => x)).sum
        simp
      have hsumD : ∑ x ∈ D, x = ∑ k ∈ I, (row p k - k + 1) := by
        simpa [D] using Finset.sum_image (f := id) hinj
      have h2 : 2 * ∑ k ∈ I, (row p k - k + 1) = 2 * m := two_mul_frobenius_of_isSpecial hp
      rw [hDval, hsumD]
      omega }

lemma specialToDistinct_mem_distincts {m : ℕ} (p : Nat.Partition (2 * m)) (hp : IsSpecial p) :
    specialToDistinct p hp ∈ Nat.Partition.distincts m := by
  rw [Nat.Partition.distincts, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Finset.nodup _⟩

lemma specialToDistinct_inj {m : ℕ} {p q : Nat.Partition (2 * m)}
    (hp : IsSpecial p) (hq : IsSpecial q)
    (heq : specialToDistinct p hp = specialToDistinct q hq) : p = q := by
  have hparts : (specialToDistinct p hp).parts = (specialToDistinct q hq).parts :=
    congrArg Nat.Partition.parts heq
  set Ip := (Finset.Icc 1 (2 * m)).filter (fun k => k ≤ row p k)
  set Iq := (Finset.Icc 1 (2 * m)).filter (fun k => k ≤ row q k)
  have hIp : Ip = Finset.Icc 1 Ip.card := diag_filter_eq_Icc p
  have hIq : Iq = Finset.Icc 1 Iq.card := diag_filter_eq_Icc q
  have him : (Finset.Icc 1 Ip.card).image (fun k => row p k - k + 1) =
      (Finset.Icc 1 Iq.card).image (fun k => row q k - k + 1) := by
    rw [← hIp, ← hIq]
    exact Finset.val_injective hparts
  have hpf : ∀ a b, 1 ≤ a → a < b → b ≤ Ip.card → row p b - b + 1 < row p a - a + 1 := by
    intro a b ha hab hb
    have haI : a ∈ Ip := by rw [hIp]; exact Finset.mem_Icc.mpr ⟨ha, by omega⟩
    have hbI : b ∈ Ip := by rw [hIp]; exact Finset.mem_Icc.mpr ⟨by omega, hb⟩
    have har := (Finset.mem_filter.mp haI).2
    have hbr := (Finset.mem_filter.mp hbI).2
    have hrow := row_antitone p (le_of_lt hab)
    omega
  have hqf : ∀ a b, 1 ≤ a → a < b → b ≤ Iq.card → row q b - b + 1 < row q a - a + 1 := by
    intro a b ha hab hb
    have haI : a ∈ Iq := by rw [hIq]; exact Finset.mem_Icc.mpr ⟨ha, by omega⟩
    have hbI : b ∈ Iq := by rw [hIq]; exact Finset.mem_Icc.mpr ⟨by omega, hb⟩
    have har := (Finset.mem_filter.mp haI).2
    have hbr := (Finset.mem_filter.mp hbI).2
    have hrow := row_antitone q (le_of_lt hab)
    omega
  obtain ⟨hrcard, hfg⟩ := strict_dec_eq_of_image_eq _ _ hpf hqf him
  set r := Ip.card
  have hrow_le_r : ∀ k ∈ Finset.Icc 1 r, row p k = row q k := by
    intro k hk
    have hkIp : k ∈ Ip := by rw [hIp]; exact hk
    have hkIq : k ∈ Iq := by rw [hIq, ← hrcard]; exact hk
    have hkp : k ≤ row p k := (Finset.mem_filter.mp hkIp).2
    have hkq : k ≤ row q k := (Finset.mem_filter.mp hkIq).2
    have h1 := hfg k hk
    omega
  have hconj_le_r : ∀ k ∈ Finset.Icc 1 r, conj p k = conj q k := by
    intro k hk
    have hkIp : k ∈ Ip := by rw [hIp]; exact hk
    have hkIq : k ∈ Iq := by rw [hIq, ← hrcard]; exact hk
    have hkp := Finset.mem_filter.mp hkIp
    have hkq := Finset.mem_filter.mp hkIq
    rw [hp k hkp.1 hkp.2, hq k hkq.1 hkq.2, hrow_le_r k hk]
  apply partition_eq_of_row_eq
  intro i hi
  by_cases hir : i ≤ r
  · exact hrow_le_r i (Finset.mem_Icc.mpr ⟨hi, hir⟩)
  · have hr_lt_i : r < i := by omega
    have hpi_le_r : row p i ≤ r := by
      by_contra hgt
      push Not at hgt
      have h1 : r + 1 ≤ row p (r + 1) := le_trans hgt (row_antitone p (by omega))
      have h2 : r + 1 ≤ 2 * m := le_trans h1 (row_le_n p (r + 1))
      have hmem : r + 1 ∈ Ip := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, h1⟩
      rw [hIp, Finset.mem_Icc] at hmem
      omega
    have hqi_le_r : row q i ≤ r := by
      by_contra hgt
      push Not at hgt
      have h1 : r + 1 ≤ row q (r + 1) := le_trans hgt (row_antitone q (by omega))
      have h2 : r + 1 ≤ 2 * m := le_trans h1 (row_le_n q (r + 1))
      have hmem : r + 1 ∈ Iq := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, h1⟩
      rw [hIq, ← hrcard, Finset.mem_Icc] at hmem
      omega
    have hrow_p_eq : row p i = ((Finset.Icc 1 r).filter (fun j => i ≤ conj p j)).card := by
      have hfilt : (Finset.Icc 1 r).filter (fun j => i ≤ conj p j) = Finset.Icc 1 (row p i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hj1, _⟩, hij⟩
          exact ⟨hj1, (le_row_iff_le_conj p hi hj1).mpr hij⟩
        · rintro ⟨hj1, hjr⟩
          exact ⟨⟨hj1, le_trans hjr hpi_le_r⟩, (le_row_iff_le_conj p hi hj1).mp hjr⟩
      rw [hfilt, Nat.card_Icc]; omega
    have hrow_q_eq : row q i = ((Finset.Icc 1 r).filter (fun j => i ≤ conj q j)).card := by
      have hfilt : (Finset.Icc 1 r).filter (fun j => i ≤ conj q j) = Finset.Icc 1 (row q i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hj1, _⟩, hij⟩
          exact ⟨hj1, (le_row_iff_le_conj q hi hj1).mpr hij⟩
        · rintro ⟨hj1, hjr⟩
          exact ⟨⟨hj1, le_trans hjr hqi_le_r⟩, (le_row_iff_le_conj q hi hj1).mp hjr⟩
      rw [hfilt, Nat.card_Icc]; omega
    rw [hrow_p_eq, hrow_q_eq]
    congr 1
    apply Finset.filter_congr
    intro j hj
    rw [hconj_le_r j hj]

/-- Surjectivity of `specialToDistinct`: every distinct-part partition of `m` arises from a special partition of `2 * m`. -/
lemma specialToDistinct_surj {m : ℕ} (q : Nat.Partition m) (hq : q ∈ Nat.Partition.distincts m) :
    ∃ (p : Nat.Partition (2 * m)) (hp : IsSpecial p), specialToDistinct p hp = q := by
  have hnodup : q.parts.Nodup := (Finset.mem_filter.mp hq).2
  let D : Finset ℕ := ⟨q.parts, hnodup⟩
  have hD_pos : ∀ a ∈ D, 1 ≤ a := fun a ha => q.parts_pos ha
  have hD_sum : ∑ a ∈ D, a = m := by
    have : ∑ a ∈ D, a = D.val.sum := by
      change (D.val.map (fun x => x)).sum = D.val.sum
      simp
    rw [this]
    exact q.parts_sum
  let r := D.card
  have hr_le_m : r ≤ m := by
    calc r = ∑ _a ∈ D, 1 := by simp [r]
      _ ≤ ∑ a ∈ D, a := Finset.sum_le_sum (fun a ha => hD_pos a ha)
      _ = m := hD_sum
  let e := D.orderEmbOfFin rfl
  let d : ℕ → ℕ := fun k => if h : 1 ≤ k ∧ k ≤ r then e ⟨r - k, by omega⟩ else 0
  have hd_mem : ∀ k, 1 ≤ k → k ≤ r → d k ∈ D := by
    intro k hk1 hkr
    simp only [d, hk1, hkr, and_self, dite_true]
    exact D.orderEmbOfFin_mem rfl ⟨r - k, by omega⟩
  have hd_pos : ∀ k, 1 ≤ k → k ≤ r → 1 ≤ d k := fun k h1 h2 => hD_pos _ (hd_mem k h1 h2)
  have hd_le_m : ∀ k, 1 ≤ k → k ≤ r → d k ≤ m := by
    intro k h1 h2
    calc d k ≤ ∑ a ∈ D, a := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (hd_mem k h1 h2)
      _ = m := hD_sum
  have hd_sdec : ∀ a b, 1 ≤ a → a < b → b ≤ r → d b < d a := by
    intro a b ha hab hb
    simp only [d, ha, hb, show a ≤ r by omega, show 1 ≤ b by omega, and_self, dite_true]
    exact e.strictMono (by simp only [Fin.mk_lt_mk]; omega)
  have hd_add_anti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ r → d b + b ≤ d a + a :=
    fun a b ha hab hb => strict_dec_bound d hd_sdec ha hab hb
  have hd_add_ge : ∀ k, 1 ≤ k → k ≤ r → r + 1 ≤ d k + k := by
    intro k hk1 hkr
    have h1 := hd_add_anti k r hk1 hkr le_rfl
    have h2 := hd_pos r (by omega) le_rfl
    omega
  have hd_add_le : ∀ k, 1 ≤ k → k ≤ r → d k + k ≤ 2 * m := by
    intro k hk1 hkr
    have h1 := hd_le_m k hk1 hkr
    omega
  have hd_image : (Finset.Icc 1 r).image d = D := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact hd_mem k h1 h2
    · intro hx
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨idx, rfl⟩ := hmem
      refine ⟨r - idx.1, ⟨by omega, by omega⟩, ?_⟩
      simp only [d, show 1 ≤ r - idx.1 by omega, show r - idx.1 ≤ r by omega, and_self, dite_true]
      congr 1
      ext
      simp only
      omega
  have hd_inj : Set.InjOn d (Finset.Icc 1 r : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hab (ne_of_gt (hd_sdec a b ha'.1 hlt hb'.2))
    · exact absurd hab (ne_of_lt (hd_sdec b a hb'.1 hgt ha'.2))
  have hd_sum : ∑ k ∈ Finset.Icc 1 r, d k = m := by
    have h1 := Finset.sum_image (f := id) hd_inj
    simpa [hd_image, hD_sum] using h1.symm
  let R : ℕ → ℕ := fun i =>
    if i ≤ r then d i + i - 1 else ((Finset.Icc 1 r).filter (fun j => i ≤ d j + j)).card
  have hR_anti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ 2 * m → R b ≤ R a := by
    intro a b ha hab _
    by_cases hbr : b ≤ r
    · have har : a ≤ r := le_trans hab hbr
      simp only [R, har, hbr, ite_true]
      have h1 := hd_add_anti a b ha hab hbr
      omega
    · by_cases har : a ≤ r
      · simp only [R, har, hbr, ite_true, ite_false]
        have h1 : ((Finset.Icc 1 r).filter (fun j => b ≤ d j + j)).card ≤ r := by
          calc _ ≤ (Finset.Icc 1 r).card := Finset.card_filter_le _ _
            _ = r := by rw [Nat.card_Icc]; omega
        have h2 := hd_add_ge a ha har
        omega
      · simp only [R, har, hbr, ite_false]
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, le_trans hab hj.2⟩
  have hR_le : ∀ i, 1 ≤ i → i ≤ 2 * m → R i ≤ 2 * m := by
    intro i hi1 _
    by_cases hir : i ≤ r
    · simp only [R, hir, ite_true]
      have h1 := hd_add_le i hi1 hir
      omega
    · simp only [R, hir, ite_false]
      calc _ ≤ (Finset.Icc 1 r).card := Finset.card_filter_le _ _
        _ = r := by rw [Nat.card_Icc]; omega
        _ ≤ 2 * m := by omega
  have hR_sum : ((Finset.Icc 1 (2 * m)).val.map R).sum = 2 * m := by
    change ∑ i ∈ Finset.Icc 1 (2 * m), R i = 2 * m
    have hpart : Finset.Icc 1 (2 * m) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (2 * m) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (2 * m)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hpart, Finset.sum_union hdisj]
    have hS1 : ∑ i ∈ Finset.Icc 1 r, R i = ∑ i ∈ Finset.Icc 1 r, (d i + i - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [R, (Finset.mem_Icc.mp hi).2, ite_true]
    have hS2 : ∑ i ∈ Finset.Icc (r + 1) (2 * m), R i =
        ∑ j ∈ Finset.Icc 1 r, (d j + j - r) := by
      have h1 : ∑ i ∈ Finset.Icc (r + 1) (2 * m), R i =
          ∑ i ∈ Finset.Icc (r + 1) (2 * m),
            ((Finset.Icc 1 r).filter (fun j => i ≤ d j + j)).card := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := (Finset.mem_Icc.mp hi).1
        simp only [R, show ¬ (i ≤ r) by omega, ite_false]
      rw [h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hge := hd_add_ge j hj'.1 hj'.2
      have hle := hd_add_le j hj'.1 hj'.2
      simp only [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.Icc (r + 1) (2 * m)).filter (fun i => i ≤ d j + j) =
          Finset.Icc (r + 1) (d j + j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    rw [hS1, hS2]
    have hadd_r : ∑ j ∈ Finset.Icc 1 r, (d j + j - r) + r * r =
        ∑ j ∈ Finset.Icc 1 r, (d j + j) := by
      have hrr : r * r = ∑ _j ∈ Finset.Icc 1 r, r := by
        rw [Finset.sum_const, Nat.card_Icc]; simp
      rw [hrr, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hge := hd_add_ge j hj'.1 hj'.2
      omega
    have hcomb : ∑ i ∈ Finset.Icc 1 r, (d i + i - 1) + ∑ j ∈ Finset.Icc 1 r, (d j + j) =
        2 * m + r * r := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i ∈ Finset.Icc 1 r, (d i + i - 1) + (d i + i) = 2 * d i + (2 * i - 1) := by
        intro i hi
        have hi' := Finset.mem_Icc.mp hi
        have := hd_pos i hi'.1 hi'.2
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum,
          sum_odd_eq_sq]
    omega
  let p : Nat.Partition (2 * m) := Nat.Partition.ofSums (2 * m) ((Finset.Icc 1 (2 * m)).val.map R) hR_sum
  have hconj_p : ∀ j, 1 ≤ j → conj p j = ((Finset.Icc 1 (2 * m)).filter (fun i => j ≤ R i)).card := by
    intro j hj
    unfold conj p
    simp only [Nat.Partition.ofSums_parts]
    have hfilt : (((Finset.Icc 1 (2 * m)).val.map R).filter (· ≠ 0)).filter (fun x => j ≤ x) =
        ((Finset.Icc 1 (2 * m)).val.map R).filter (fun x => j ≤ x) := by
      rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro x _
      omega
    rw [hfilt, Multiset.filter_map, Multiset.card_map]
    rfl
  have hrow_p : ∀ i, 1 ≤ i → i ≤ 2 * m → row p i = R i := by
    intro i hi1 him
    have hiff : ∀ j ∈ Finset.Icc 1 (2 * m), i ≤ conj p j ↔ j ≤ R i := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [hconj_p j hj1]
      have hset := filter_Icc_eq_Icc_of_antitone R hR_anti j
      constructor
      · intro hic
        have hmem : i ∈ Finset.Icc 1 (((Finset.Icc 1 (2 * m)).filter (fun k => j ≤ R k)).card) :=
          Finset.mem_Icc.mpr ⟨hi1, hic⟩
        rw [← hset, Finset.mem_filter] at hmem
        exact hmem.2
      · intro hjR
        have hmem : i ∈ (Finset.Icc 1 (2 * m)).filter (fun k => j ≤ R k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, him⟩, hjR⟩
        rw [hset, Finset.mem_Icc] at hmem
        exact hmem.2
    unfold row
    have hfilt : (Finset.Icc 1 (2 * m)).filter (fun j => i ≤ conj p j) = Finset.Icc 1 (R i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hj, hic⟩
        exact ⟨hj.1, (hiff j (Finset.mem_Icc.mpr hj)).mp hic⟩
      · rintro ⟨hj1, hjR⟩
        have hjm : j ≤ 2 * m := le_trans hjR (hR_le i hi1 him)
        exact ⟨⟨hj1, hjm⟩, (hiff j (Finset.mem_Icc.mpr ⟨hj1, hjm⟩)).mpr hjR⟩
    rw [hfilt, Nat.card_Icc]
    omega
  have hconj_le_r : ∀ j, 1 ≤ j → j ≤ r → conj p j = d j + j := by
    intro j hj1 hjr
    rw [hconj_p j hj1]
    have hfilt : (Finset.Icc 1 (2 * m)).filter (fun i => j ≤ R i) = Finset.Icc 1 (d j + j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hi1, _⟩, hjR⟩
        refine ⟨hi1, ?_⟩
        by_cases hir : i ≤ r
        · have hge := hd_add_ge j hj1 hjr
          omega
        · simp only [R, hir, ite_false] at hjR
          have hset := filter_Icc_eq_Icc_of_antitone (fun t => d t + t) hd_add_anti i
          have hmem : j ∈ Finset.Icc 1 (((Finset.Icc 1 r).filter (fun t => i ≤ d t + t)).card) :=
            Finset.mem_Icc.mpr ⟨hj1, hjR⟩
          rw [← hset, Finset.mem_filter] at hmem
          exact hmem.2
      · rintro ⟨hi1, hid⟩
        have him : i ≤ 2 * m := le_trans hid (hd_add_le j hj1 hjr)
        refine ⟨⟨hi1, him⟩, ?_⟩
        by_cases hir : i ≤ r
        · simp only [R, hir, ite_true]
          have hge := hd_add_ge i hi1 hir
          omega
        · simp only [R, hir, ite_false]
          have hset := filter_Icc_eq_Icc_of_antitone (fun t => d t + t) hd_add_anti i
          have hmem : j ∈ (Finset.Icc 1 r).filter (fun t => i ≤ d t + t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjr⟩, hid⟩
          rw [hset, Finset.mem_Icc] at hmem
          exact hmem.2
    rw [hfilt, Nat.card_Icc]
    omega
  have hdiag : (Finset.Icc 1 (2 * m)).filter (fun k => k ≤ row p k) = Finset.Icc 1 r := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkm⟩, hkr⟩
      rw [hrow_p k hk1 hkm] at hkr
      refine ⟨hk1, ?_⟩
      by_contra hgt
      simp only [R, hgt, ite_false] at hkr
      have hle : ((Finset.Icc 1 r).filter (fun j => k ≤ d j + j)).card ≤ r := by
        calc _ ≤ (Finset.Icc 1 r).card := Finset.card_filter_le _ _
          _ = r := by rw [Nat.card_Icc]; omega
      omega
    · rintro ⟨hk1, hkr⟩
      have hkm : k ≤ 2 * m := by omega
      refine ⟨⟨hk1, hkm⟩, ?_⟩
      rw [hrow_p k hk1 hkm]
      simp only [R, hkr, ite_true]
      have := hd_pos k hk1 hkr
      omega
  have hp_spec : IsSpecial p := by
    intro k hkIcc hkr
    have hkmem : k ∈ Finset.Icc 1 r := by
      rw [← hdiag]
      exact Finset.mem_filter.mpr ⟨hkIcc, hkr⟩
    have hk' := Finset.mem_Icc.mp hkmem
    have hkm : k ≤ 2 * m := (Finset.mem_Icc.mp hkIcc).2
    rw [hconj_le_r k hk'.1 hk'.2, hrow_p k hk'.1 hkm]
    simp only [R, hk'.2, ite_true]
    have := hd_pos k hk'.1 hk'.2
    omega
  refine ⟨p, hp_spec, ?_⟩
  apply Nat.Partition.ext
  change (((Finset.Icc 1 (2 * m)).filter (fun k => k ≤ row p k)).image (fun k => row p k - k + 1)).val = q.parts
  rw [hdiag]
  have him_eq : (Finset.Icc 1 r).image (fun k => row p k - k + 1) = D := by
    rw [← hd_image]
    apply Finset.image_congr
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    dsimp only
    rw [hrow_p k hk'.1 (by omega)]
    simp only [R, hk'.2, ite_true]
    have := hd_pos k hk'.1 hk'.2
    omega
  rw [him_eq]

lemma card_isSpecial_even (m : ℕ) :
    ((Finset.univ : Finset (Nat.Partition (2 * m))).filter IsSpecial).card =
      (Nat.Partition.distincts m).card := by
  refine Finset.card_bij
    (fun p hp => specialToDistinct p (Finset.mem_filter.mp hp).2)
    (fun p hp => specialToDistinct_mem_distincts p (Finset.mem_filter.mp hp).2)
    (fun p₁ hp₁ p₂ hp₂ h => specialToDistinct_inj _ _ h)
    ?_
  intro q hq
  obtain ⟨p, hp, rfl⟩ := specialToDistinct_surj q hq
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

lemma card_mod4eq2_even (m : ℕ) :
    ((Finset.univ : Finset (Nat.Partition (2 * m))).filter (fun p => ∀ x ∈ p.parts, x % 4 = 2)).card =
      ((Finset.univ : Finset (Nat.Partition m)).filter (fun p => ∀ x ∈ p.parts, Odd x)).card := by
  symm
  refine Finset.card_bij
    (fun q hq =>
      { parts := q.parts.map (2 * ·)
        parts_pos := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          have := q.parts_pos hx
          omega
        parts_sum := by
          rw [Multiset.sum_map_mul_left]
          simp [q.parts_sum] })
    ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨k, rfl⟩ := hq.2 x hx
    omega
  · intro q₁ _ q₂ _ h
    have hparts := congrArg Nat.Partition.parts h
    simp only at hparts
    apply Nat.Partition.ext
    have hinv : ∀ s : Multiset ℕ, (s.map (2 * ·)).map (· / 2) = s := by
      intro s
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id s]
      apply Multiset.map_congr rfl
      intro x _
      simp
    have h1 := congrArg (Multiset.map (· / 2)) hparts
    rwa [hinv, hinv] at h1
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hhalf_sum : (p.parts.map (· / 2)).sum = m := by
      have h2 : 2 * (p.parts.map (· / 2)).sum = p.parts.sum := by
        rw [← Multiset.sum_map_mul_left]
        congr 1
        conv_rhs => rw [← Multiset.map_id p.parts]
        apply Multiset.map_congr rfl
        intro x hx
        have hx4 := hp.2 x hx
        simp only [id_eq]
        omega
      rw [p.parts_sum] at h2
      omega
    let q : Nat.Partition m :=
      { parts := p.parts.map (· / 2)
        parts_pos := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          have hx4 := hp.2 x hx
          omega
        parts_sum := hhalf_sum }
    refine ⟨q, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      have hx4 := hp.2 x hx
      exact ⟨x / 4, by omega⟩
    · apply Nat.Partition.ext
      simp only [q, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id p.parts]
      apply Multiset.map_congr rfl
      intro x hx
      have hx4 := hp.2 x hx
      simp only [Function.comp_apply, id_eq]
      omega

lemma odds_eq_filter_odd (n : ℕ) :
    Nat.Partition.odds n =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, Odd x) := by
  ext p
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.not_even_iff_odd]

theorem main_proved :
    (∀ n : ℕ, S n =
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, x % 4 = 2)).card) ∧
    (∀ n : ℕ,
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, Odd x)).card : ℚ) =
        S (2 * n)) := by
  have h1 : ∀ n : ℕ, S n =
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, x % 4 = 2)).card : ℚ) := by
    intro n
    rw [S_eq_card_isSpecial]
    norm_cast
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by omega
      rw [h2m, card_isSpecial_even, card_mod4eq2_even, ← odds_eq_filter_odd]
      exact (Nat.Partition.card_odds_eq_card_distincts m).symm
    · have hodd : (2 * m + 1) % 2 = 1 := by omega
      have hL : (Finset.univ : Finset (Nat.Partition (2 * m + 1))).filter IsSpecial = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _
        exact not_isSpecial_of_odd hodd p
      have hR : (Finset.univ : Finset (Nat.Partition (2 * m + 1))).filter
          (fun p => ∀ x ∈ p.parts, x % 4 = 2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _
        exact not_mod4eq2_of_odd hodd p
      rw [hL, hR]
  refine ⟨h1, ?_⟩
  intro n
  rw [h1 (2 * n), card_mod4eq2_even]

end MO252688Proof

theorem OMA.solution : type_of% @OMA.S_mo_252688.main :=
  MO252688Proof.main_proved
