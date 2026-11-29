import OMAStatements.S_mo_504006
import Mathlib

open Finset

namespace Mo504006Proof

/-- Double counting: when every row sum is at most `M`, the suffix sum of the conjugate sequence
    from `k` to `M` equals the sum of `r i - k` over all rows `i`. -/
lemma sum_Ico_conjugate {K M : ℕ} (r : Fin K → ℕ) (hr : ∀ i, r i ≤ M) (k : ℕ) :
    ∑ j ∈ Finset.Ico k M, OMA.S_mo_504006.conjugate r j = ∑ i : Fin K, (r i - k) := by
  unfold OMA.S_mo_504006.conjugate
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.card_filter]
  have hfilter : (Finset.Ico k M).filter (fun j => j < r i) = Finset.Ico k (r i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, lt_of_lt_of_le h.2 (hr i)⟩, h.2⟩
  rw [hfilter, Nat.card_Ico]

/-- Necessity direction: any `(0, 1)`-matrix with row sums `r` and column sums bounded by `c`
    satisfies `r i ≤ M` and all suffix inequalities. -/
lemma necessity {K M : ℕ} (r : Fin K → ℕ) (c : Fin M → ℕ)
    (hA : ∃ A : Fin K → Fin M → ℕ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i, ∑ j : Fin M, A i j = r i) ∧
      (∀ j, ∑ i : Fin K, A i j ≤ c j)) :
    (∀ i : Fin K, r i ≤ M) ∧
    (∀ k : ℕ, k ≤ M →
      ∑ j ∈ Finset.Ico k M, OMA.S_mo_504006.conjugate r j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j) := by
  rcases hA with ⟨A, h01, hrow, hcol⟩
  have hle1 : ∀ i j, A i j ≤ 1 := by
    intro i j
    rcases h01 i j with h | h <;> omega
  have hr : ∀ i : Fin K, r i ≤ M := by
    intro i
    calc
      r i = ∑ j : Fin M, A i j := (hrow i).symm
      _ ≤ ∑ _j : Fin M, 1 := Finset.sum_le_sum (fun j _ => hle1 i j)
      _ = M := by simp
  refine ⟨hr, ?_⟩
  intro k _hk
  rw [sum_Ico_conjugate r hr k]
  have hcard_lt : (Finset.univ.filter (fun j : Fin M => ¬ k ≤ j.val)).card ≤ k := by
    calc
      (Finset.univ.filter (fun j : Fin M => ¬ k ≤ j.val)).card
          ≤ (Finset.range k).card := by
            refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
              simp only [Finset.coe_range, Set.mem_Iio]
              exact hj
            · intro a _ b _ hab
              exact Fin.ext hab
      _ = k := Finset.card_range k
  have hrow_sub : ∀ i : Fin K,
      r i - k ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), A i j := by
    intro i
    have hsplit :
        (∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), A i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ k ≤ j.val), A i j) = r i := by
      rw [Finset.sum_filter_add_sum_filter_not, hrow i]
    have hlt_sum :
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ k ≤ j.val), A i j ≤ k := by
      calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ k ≤ j.val), A i j
            ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin M => ¬ k ≤ j.val), 1 :=
              Finset.sum_le_sum (fun j _ => hle1 i j)
        _ = (Finset.univ.filter (fun j : Fin M => ¬ k ≤ j.val)).card := by simp
        _ ≤ k := hcard_lt
    omega
  calc
    ∑ i : Fin K, (r i - k)
        ≤ ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), A i j :=
          Finset.sum_le_sum (fun i _ => hrow_sub i)
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), ∑ i : Fin K, A i j :=
          Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j :=
          Finset.sum_le_sum (fun j _ => hcol j)

/-- For an antitone sequence `r : Fin K → ℕ`, the entries strictly exceeding `m` are precisely
    the indices strictly below the count of such entries. -/
lemma antitone_lt_iff_val_lt_card {K : ℕ} {r : Fin K → ℕ} (hr : Antitone r) (m : ℕ) (i : Fin K) :
    m < r i ↔ i.val < (Finset.univ.filter (fun i' : Fin K => m < r i')).card := by
  constructor
  · intro hlt
    have hsub :
        (Finset.univ.filter (fun i' : Fin K => i'.val ≤ i.val)) ⊆
          (Finset.univ.filter (fun i' : Fin K => m < r i')) := by
      intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      exact lt_of_lt_of_le hlt (hr hi')
    have hcard_le :
        i.val + 1 ≤ (Finset.univ.filter (fun i' : Fin K => i'.val ≤ i.val)).card := by
      have hrange : (Finset.range (i.val + 1)).card ≤
          (Finset.univ.filter (fun i' : Fin K => i'.val ≤ i.val)).card := by
        refine Finset.card_le_card_of_injOn
          (fun x => if h : x < K then ⟨x, h⟩ else i) ?_ ?_
        · intro x hx
          simp only [Finset.coe_range, Set.mem_Iio] at hx
          have hxK : x < K := lt_of_lt_of_le hx i.isLt
          simp only [dif_pos hxK, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro a ha b hb hab
          simp only [Finset.coe_range, Set.mem_Iio] at ha hb
          have haK : a < K := lt_of_lt_of_le ha i.isLt
          have hbK : b < K := lt_of_lt_of_le hb i.isLt
          simp only [dif_pos haK, dif_pos hbK, Fin.mk.injEq] at hab
          exact hab
      simpa [Finset.card_range] using hrange
    exact lt_of_lt_of_le (Nat.lt_succ_self i.val) (le_trans hcard_le (Finset.card_le_card hsub))
  · intro hlt
    by_contra hle
    push Not at hle
    have hcard_le : (Finset.univ.filter (fun i' : Fin K => m < r i')).card ≤ i.val := by
      calc
        (Finset.univ.filter (fun i' : Fin K => m < r i')).card
            ≤ (Finset.range i.val).card := by
              refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
              · intro i' hi'
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
                simp only [Finset.coe_range, Set.mem_Iio]
                by_contra hge
                push Not at hge
                have hri : r i' ≤ r i := hr hge
                omega
              · intro a _ b _ hab
                exact Fin.ext hab
        _ = i.val := Finset.card_range i.val
    omega

/-- There exists a permutation sorting any `r : Fin K → ℕ` in nonincreasing order. -/
lemma exists_perm_antitone {K : ℕ} (r : Fin K → ℕ) :
    ∃ σ : Equiv.Perm (Fin K), Antitone (r ∘ σ) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort r), ?_⟩
  intro i j hij
  exact Tuple.monotone_sort r (Fin.rev_le_rev.mpr hij)

/-- Shifting a suffix sum of `c : Fin (M + 1) → ℕ` past column `0`. -/
lemma sum_filter_succ {M : ℕ} (c : Fin (M + 1) → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j.succ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => k + 1 ≤ j.val), c j := by
  have himg :
      (Finset.univ.filter (fun j : Fin M => k ≤ j.val)).image Fin.succ =
        Finset.univ.filter (fun j : Fin (M + 1) => k + 1 ≤ j.val) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j', hj', rfl⟩
      simp [Fin.val_succ]
      omega
    · intro hj
      have hj0 : j ≠ 0 := by
        intro h0
        subst h0
        simp at hj
      refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
      simp only [Fin.val_pred]
      omega
  rw [← himg, Finset.sum_image]
  intro a _ b _ hab
  exact Fin.succ_injective _ hab

/-- Peeling off index `k` from the `k`-suffix sum of `c : Fin (M + 1) → ℕ`. -/
lemma sum_filter_peel {M : ℕ} (c : Fin (M + 1) → ℕ) {k : ℕ} (hk : k ≤ M) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => k ≤ j.val), c j =
      c ⟨k, Nat.lt_succ_of_le hk⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => k + 1 ≤ j.val), c j := by
  let j0 : Fin (M + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hmem : j0 ∉ Finset.univ.filter (fun j : Fin (M + 1) => k + 1 ≤ j.val) := by
    simp [j0]
  have hins :
      insert j0 (Finset.univ.filter (fun j : Fin (M + 1) => k + 1 ≤ j.val)) =
        Finset.univ.filter (fun j : Fin (M + 1) => k ≤ j.val) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, j0]
    omega
  rw [← hins, Finset.sum_insert hmem]

/-- Counting indices in `Fin K` strictly below `t` when `t ≤ K`. -/
lemma card_filter_lt_eq {K t : ℕ} (ht : t ≤ K) :
    (Finset.univ.filter (fun i : Fin K => i.val < t)).card = t := by
  have himg :
      (Finset.range t).attach.image (fun x => (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) ht⟩ : Fin K)) =
        Finset.univ.filter (fun i : Fin K => i.val < t) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
      Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hi
      exact ⟨i.val, hi, Fin.ext rfl⟩
  rw [← himg, Finset.card_image_of_injective]
  · simp [Finset.card_range]
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

/-- Core inductive sufficiency theorem, formulated with `∑ i, (r i - k)`. -/
lemma exists_matrix_of_cond :
    ∀ (M K : ℕ) (r : Fin K → ℕ) (c : Fin M → ℕ),
      Antitone c →
      (∀ i : Fin K, r i ≤ M) →
      (∀ k : ℕ, k ≤ M →
        ∑ i : Fin K, (r i - k) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j) →
      ∃ A : Fin K → Fin M → ℕ,
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        (∀ i, ∑ j : Fin M, A i j = r i) ∧
        (∀ j, ∑ i : Fin K, A i j ≤ c j)
  | 0, K, r, _c, _hc, hr, _hcond => by
      refine ⟨fun _ j => j.elim0, ?_, ?_, ?_⟩
      · intro _ j; exact j.elim0
      · intro i
        have hi : r i = 0 := Nat.eq_zero_of_le_zero (hr i)
        simp [hi]
      · intro j; exact j.elim0
  | M + 1, K, r, c, hc, hr, hcond => by
      rcases exists_perm_antitone r with ⟨σ, hσ⟩
      let rs : Fin K → ℕ := r ∘ σ
      have hrs_anti : Antitone rs := hσ
      have hrs_le : ∀ i : Fin K, rs i ≤ M + 1 := fun i => hr (σ i)
      have hrs_cond : ∀ k : ℕ, k ≤ M + 1 →
          ∑ i : Fin K, (rs i - k) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => k ≤ j.val), c j := by
        intro k hk
        have hsum : ∑ i : Fin K, (rs i - k) = ∑ i : Fin K, (r i - k) :=
          Equiv.sum_comp σ (fun i => r i - k)
        rw [hsum]
        exact hcond k hk
      let pos_cnt : ℕ := (Finset.univ.filter (fun i : Fin K => 0 < rs i)).card
      let t : ℕ := min (c 0) pos_cnt
      have ht_le_c0 : t ≤ c 0 := Nat.min_le_left _ _
      have ht_le_pos : t ≤ pos_cnt := Nat.min_le_right _ _
      have hpos_le_K : pos_cnt ≤ K := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin K => 0 < rs i))
      have ht_le_K : t ≤ K := le_trans ht_le_pos hpos_le_K
      let col0 : Fin K → ℕ := fun i => if i.val < t then 1 else 0
      let r' : Fin K → ℕ := fun i => rs i - col0 i
      let c' : Fin M → ℕ := fun j => c j.succ
      have hcol0_pos : ∀ i : Fin K, i.val < t → 0 < rs i := by
        intro i hi
        exact (antitone_lt_iff_val_lt_card hrs_anti 0 i).mpr (lt_of_lt_of_le hi ht_le_pos)
      have hcol0_sum : ∑ i : Fin K, col0 i = t := by
        simp only [col0]
        rw [← Finset.card_filter]
        exact card_filter_lt_eq ht_le_K
      have hc'_anti : Antitone c' := by
        intro a b hab
        exact hc (Fin.succ_le_succ_iff.mpr hab)
      have hcntM_le_c0 : (Finset.univ.filter (fun i : Fin K => M < rs i)).card ≤ c 0 := by
        have hcondM := hrs_cond M (Nat.le_succ M)
        have hlhs :
            (Finset.univ.filter (fun i : Fin K => M < rs i)).card = ∑ i : Fin K, (rs i - M) := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl ?_
          intro i _
          have hi := hrs_le i
          split_ifs <;> omega
        have hrhs :
            ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => M ≤ j.val), c j = c (Fin.last M) := by
          have hsing :
              Finset.univ.filter (fun j : Fin (M + 1) => M ≤ j.val) = {Fin.last M} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.val_last]
            have hj := j.isLt
            omega
          rw [hsing, Finset.sum_singleton]
        rw [← hlhs, hrhs] at hcondM
        exact le_trans hcondM (hc (Fin.zero_le (Fin.last M)))
      have hr'_le : ∀ i : Fin K, r' i ≤ M := by
        intro i
        have hi := hrs_le i
        by_cases hlt : i.val < t
        · simp only [r', col0, if_pos hlt]
          omega
        · simp only [r', col0, if_neg hlt]
          by_contra hgt
          push Not at hgt
          have hlt_cntM : i.val < (Finset.univ.filter (fun i' : Fin K => M < rs i')).card :=
            (antitone_lt_iff_val_lt_card hrs_anti M i).mp hgt
          have hcntM_le_pos : (Finset.univ.filter (fun i' : Fin K => M < rs i')).card ≤ pos_cnt := by
            refine Finset.card_le_card ?_
            intro i' hi'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
            omega
          have hcntM_le_t : (Finset.univ.filter (fun i' : Fin K => M < rs i')).card ≤ t :=
            le_min hcntM_le_c0 hcntM_le_pos
          omega
      have hr'_cond : ∀ k : ℕ, k ≤ M →
          ∑ i : Fin K, (r' i - k) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c' j := by
        intro k hk
        rw [sum_filter_succ c k]
        let cnt_k : ℕ := (Finset.univ.filter (fun i : Fin K => k < rs i)).card
        by_cases hcase : cnt_k ≤ t
        · have hterm : ∀ i : Fin K, r' i - k = rs i - (k + 1) := by
            intro i
            by_cases hlt : i.val < t
            · simp only [r', col0, if_pos hlt]
              omega
            · simp only [r', col0, if_neg hlt]
              have hnotlt : ¬ (k < rs i) := by
                intro hgt
                have := (antitone_lt_iff_val_lt_card hrs_anti k i).mp hgt
                omega
              omega
          calc
            ∑ i : Fin K, (r' i - k) = ∑ i : Fin K, (rs i - (k + 1)) :=
              Finset.sum_congr rfl (fun i _ => hterm i)
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => k + 1 ≤ j.val), c j :=
              hrs_cond (k + 1) (Nat.succ_le_succ hk)
        · push Not at hcase
          have hcntk_le_pos : cnt_k ≤ pos_cnt := by
            refine Finset.card_le_card ?_
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            omega
          have ht_eq_c0 : t = c 0 := by omega
          have hterm : ∀ i : Fin K, (r' i - k) + col0 i = rs i - k := by
            intro i
            by_cases hlt : i.val < t
            · have hk_lt : k < rs i :=
                (antitone_lt_iff_val_lt_card hrs_anti k i).mpr (lt_trans hlt hcase)
              simp only [r', col0, if_pos hlt]
              omega
            · simp only [r', col0, if_neg hlt]
              omega
          have hsum_eq : (∑ i : Fin K, (r' i - k)) + c 0 = ∑ i : Fin K, (rs i - k) := by
            rw [← ht_eq_c0, ← hcol0_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => hterm i)
          have hck_le_c0 : c ⟨k, Nat.lt_succ_of_le hk⟩ ≤ c 0 :=
            hc (Fin.zero_le ⟨k, Nat.lt_succ_of_le hk⟩)
          have hcondk := hrs_cond k (Nat.le_succ_of_le hk)
          rw [sum_filter_peel c hk] at hcondk
          omega
      rcases exists_matrix_of_cond M K r' c' hc'_anti hr'_le hr'_cond with
        ⟨A', hA'01, hA'row, hA'col⟩
      let As : Fin K → Fin (M + 1) → ℕ := fun i => Fin.cons (col0 i) (A' i)
      refine ⟨fun i j => As (σ.symm i) j, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ ?_ j
        · simp only [As, Fin.cons_zero, col0]
          split_ifs <;> simp
        · intro j'
          simp only [As, Fin.cons_succ]
          exact hA'01 (σ.symm i) j'
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [As, Fin.cons_zero, Fin.cons_succ, hA'row (σ.symm i)]
        have hsum_rs : col0 (σ.symm i) + r' (σ.symm i) = rs (σ.symm i) := by
          by_cases hlt : (σ.symm i).val < t
          · have hpos := hcol0_pos (σ.symm i) hlt
            simp only [r', col0, if_pos hlt]
            omega
          · simp only [r', col0, if_neg hlt]
            omega
        rw [hsum_rs]
        simp [rs]
      · intro j
        rw [Equiv.sum_comp σ.symm (fun i => As i j)]
        refine Fin.cases ?_ ?_ j
        · simp only [As, Fin.cons_zero]
          rw [hcol0_sum]
          exact ht_le_c0
        · intro j'
          simp only [As, Fin.cons_succ]
          exact hA'col j'

end Mo504006Proof

theorem OMA.solution : type_of% @OMA.S_mo_504006.main := by
  intro K M r c hc
  constructor
  · exact Mo504006Proof.necessity r c
  · rintro ⟨hr, hcond⟩
    refine Mo504006Proof.exists_matrix_of_cond M K r c hc hr ?_
    intro k hk
    rw [← Mo504006Proof.sum_Ico_conjugate r hr k]
    exact hcond k hk
