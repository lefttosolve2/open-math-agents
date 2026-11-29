import OMAStatements.S_mo_504006
import Mathlib

namespace UpperBoundedGaleRyser

open OMA.S_mo_504006

lemma sum_conjugate_eq_sum_sub {K M : ℕ} (r : Fin K → ℕ) (hr : ∀ i, r i ≤ M) (k : ℕ) :
    ∑ j ∈ Finset.Ico k M, conjugate r j = ∑ i : Fin K, (r i - k) := by
  unfold conjugate
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : (Finset.Ico k M).filter (fun j => j < r i) = Finset.Ico k (r i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have := hr i
    omega
  rw [hfilt, Nat.card_Ico]

lemma suffix_filter_card {M : ℕ} (k : ℕ) (_hk : k ≤ M) :
    (Finset.univ.filter (fun j : Fin M => k ≤ j.val)).card = M - k := by
  have hbij : (Finset.univ.filter (fun j : Fin M => k ≤ j.val)).card = (Finset.Ico k M).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      exact ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

lemma prefix_filter_card {M : ℕ} (k : ℕ) (hk : k ≤ M) :
    (Finset.univ.filter (fun j : Fin M => j.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun j : Fin M => j.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro a _ b _ h; exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_range] at hx
      exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma interval_filter_card {M : ℕ} (a b : ℕ) (_hab : a ≤ b) (hb : b ≤ M) :
    (Finset.univ.filter (fun j : Fin M => a ≤ j.val ∧ j.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun j : Fin M => a ≤ j.val ∧ j.val < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ico.mpr hj
    · intro x _ y _ h; exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Necessity: if a `(0, 1)`-matrix realizes row sums `r` and column bounds `c`, then
    `r i ≤ M` and `∑ i, (r i - k) ≤ ∑_{j ≥ k} c j` for every `k ≤ M`. -/
lemma necessary {K M : ℕ} (r : Fin K → ℕ) (c : Fin M → ℕ)
    (A : Fin K → Fin M → ℕ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j : Fin M, A i j = r i)
    (hcol : ∀ j, ∑ i : Fin K, A i j ≤ c j) :
    (∀ i, r i ≤ M) ∧
    (∀ k : ℕ, k ≤ M →
      ∑ i : Fin K, (r i - k) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j) := by
  have hle1 : ∀ i j, A i j ≤ 1 := fun i j => by rcases h01 i j with h | h <;> omega
  constructor
  · intro i
    calc r i = ∑ j : Fin M, A i j := (hrow i).symm
      _ ≤ ∑ _j : Fin M, 1 := Finset.sum_le_sum fun j _ => hle1 i j
      _ = M := by simp
  · intro k hk
    set S := Finset.univ.filter (fun j : Fin M => k ≤ j.val)
    set T := Finset.univ.filter (fun j : Fin M => j.val < k)
    have hrow_sub : ∀ i : Fin K, r i - k ≤ ∑ j ∈ S, A i j := by
      intro i
      have hpart : ∑ j : Fin M, A i j = (∑ j ∈ T, A i j) + (∑ j ∈ S, A i j) := by
        have hdisj : Disjoint T S := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          omega
        have hunion : T ∪ S = Finset.univ := by
          ext j
          simp only [T, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [← Finset.sum_union hdisj, hunion]
      have hT_le : ∑ j ∈ T, A i j ≤ k := by
        calc ∑ j ∈ T, A i j ≤ ∑ _j ∈ T, 1 := Finset.sum_le_sum fun j _ => hle1 i j
          _ = T.card := by simp
          _ = k := prefix_filter_card k hk
      have hr := hrow i
      omega
    calc ∑ i : Fin K, (r i - k)
        ≤ ∑ i : Fin K, ∑ j ∈ S, A i j := Finset.sum_le_sum fun i _ => hrow_sub i
      _ = ∑ j ∈ S, ∑ i : Fin K, A i j := Finset.sum_comm
      _ ≤ ∑ j ∈ S, c j := Finset.sum_le_sum fun j _ => hcol j

/-- Sufficiency by induction on `K` (greedy row-peeling with rightmost tie-breaking). -/
lemma sufficient :
    ∀ (K M : ℕ) (r : Fin K → ℕ) (c : Fin M → ℕ), Antitone c →
      (∀ i, r i ≤ M) →
      (∀ k : ℕ, k ≤ M →
        ∑ i : Fin K, (r i - k) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j) →
      ∃ A : Fin K → Fin M → ℕ,
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        (∀ i, ∑ j : Fin M, A i j = r i) ∧
        (∀ j, ∑ i : Fin K, A i j ≤ c j) := by
  intro K
  induction K with
  | zero =>
    intro M r c _ _ _
    refine ⟨fun i _ => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => by simp⟩
  | succ K ih =>
    intro M r c hanti hr hcond
    set d := r 0
    set r' : Fin K → ℕ := fun i => r i.succ
    have hr' : ∀ i, r' i ≤ M := fun i => hr i.succ
    have hsplit_r : ∀ k : ℕ, ∑ i : Fin (K + 1), (r i - k) = (d - k) + ∑ i : Fin K, (r' i - k) :=
      fun k => Fin.sum_univ_succ (fun i => r i - k)
    by_cases hd0 : d = 0
    · -- Row 0 has demand 0: fill row 0 with zeros and recurse directly!
      have hcond' : ∀ k : ℕ, k ≤ M →
          ∑ i : Fin K, (r' i - k) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j := by
        intro k hk
        have h := hcond k hk
        rw [hsplit_r k, hd0] at h
        omega
      obtain ⟨A', h01', hrow', hcol'⟩ := ih M r' c hanti hr' hcond'
      refine ⟨Fin.cons (fun _ => 0) A', ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => h01' i' j) i
        simp
      · intro i
        refine Fin.cases ?_ (fun i' => hrow' i') i
        simp [d, hd0]
      · intro j
        rw [Fin.sum_univ_succ]
        simpa using hcol' j
    · -- Row 0 has demand 1 ≤ d ≤ M
      have hd1 : 1 ≤ d := by omega
      have hdM : d ≤ M := hr 0
      set v := c ⟨d - 1, by omega⟩
      -- Show v ≥ 1 using hcond at k = d - 1
      have hv1 : 1 ≤ v := by
        by_contra hv0
        have hv_eq : v = 0 := by omega
        have hzero_tail :
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => d - 1 ≤ j.val), c j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hle : c j ≤ c ⟨d - 1, by omega⟩ := hanti (Fin.mk_le_mk.mpr hj)
          omega
        have hc := hcond (d - 1) (by omega)
        rw [hsplit_r (d - 1), hzero_tail] at hc
        omega
      -- Locate the tied block of value v:
      -- j < p ↔ c j > v; p ≤ j < q ↔ c j = v; q ≤ j ↔ c j < v
      set p := (Finset.univ.filter (fun j : Fin M => v < c j)).card
      set q := (Finset.univ.filter (fun j : Fin M => v ≤ c j)).card
      have hlt_p_iff : ∀ j : Fin M, v < c j ↔ j.val < p := by
        intro j
        have hfilt : Finset.univ.filter (fun x : Fin M => v < c x) =
            Finset.univ.filter (fun x : Fin M => x.val < p) := by
          -- Both are downward-closed in Fin M of the same cardinality p!
          have hdown : ∀ x y : Fin M, x ≤ y → v < c y → v < c x :=
            fun x y hxy hy => lt_of_lt_of_le hy (hanti hxy)
          have hsub : ∀ x : Fin M, v < c x → x.val < p := by
            intro x hx
            have hle : (Finset.univ.filter (fun y : Fin M => y.val ≤ x.val)).card ≤ p := by
              refine Finset.card_le_card fun y hy => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              exact hdown y x (Fin.mk_le_mk.mpr hy) hx
            have hcard : (Finset.univ.filter (fun y : Fin M => y.val ≤ x.val)).card = x.val + 1 := by
              have : Finset.univ.filter (fun y : Fin M => y.val ≤ x.val) =
                  Finset.univ.filter (fun y : Fin M => y.val < x.val + 1) := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              rw [this]
              exact prefix_filter_card (x.val + 1) x.isLt
            omega
          have hpM : p ≤ M := by
            calc p ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = M := by simp
          refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hsub x hx
          · rw [prefix_filter_card p hpM]
        have hmem := Finset.ext_iff.mp hfilt j
        simpa using hmem
      have hle_q_iff : ∀ j : Fin M, v ≤ c j ↔ j.val < q := by
        intro j
        have hfilt : Finset.univ.filter (fun x : Fin M => v ≤ c x) =
            Finset.univ.filter (fun x : Fin M => x.val < q) := by
          have hdown : ∀ x y : Fin M, x ≤ y → v ≤ c y → v ≤ c x :=
            fun x y hxy hy => le_trans hy (hanti hxy)
          have hsub : ∀ x : Fin M, v ≤ c x → x.val < q := by
            intro x hx
            have hle : (Finset.univ.filter (fun y : Fin M => y.val ≤ x.val)).card ≤ q := by
              refine Finset.card_le_card fun y hy => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              exact hdown y x (Fin.mk_le_mk.mpr hy) hx
            have hcard : (Finset.univ.filter (fun y : Fin M => y.val ≤ x.val)).card = x.val + 1 := by
              have : Finset.univ.filter (fun y : Fin M => y.val ≤ x.val) =
                  Finset.univ.filter (fun y : Fin M => y.val < x.val + 1) := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              rw [this]
              exact prefix_filter_card (x.val + 1) x.isLt
            omega
          have hqM : q ≤ M := by
            calc q ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = M := by simp
          refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hsub x hx
          · rw [prefix_filter_card q hqM]
        have hmem := Finset.ext_iff.mp hfilt j
        simpa using hmem
      have hp_lt_d : p < d := by
        have hnot : ¬ (v < c ⟨d - 1, by omega⟩) := by simp [v]
        have := (hlt_p_iff ⟨d - 1, by omega⟩).not.mp hnot
        simp only at this
        omega
      have hd_le_q : d ≤ q := by
        have hle : v ≤ c ⟨d - 1, by omega⟩ := le_refl v
        have := (hle_q_iff ⟨d - 1, by omega⟩).mp hle
        simp only at this
        omega
      have hq_le_M : q ≤ M := by
        calc q ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = M := by simp
      set m := p + q - d
      have hp_le_m : p ≤ m := by omega
      have hm_lt_q : m < q := by omega
      -- Choose S = {j | j < p ∨ (m ≤ j ∧ j < q)} of size d!
      set S : Finset (Fin M) := Finset.univ.filter (fun j : Fin M => j.val < p ∨ (m ≤ j.val ∧ j.val < q))
      have hS_card : S.card = d := by
        have hsplit : S =
            Finset.univ.filter (fun j : Fin M => j.val < p) ∪
            Finset.univ.filter (fun j : Fin M => m ≤ j.val ∧ j.val < q) := by
          ext j; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin M => j.val < p))
            (Finset.univ.filter (fun j : Fin M => m ≤ j.val ∧ j.val < q)) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        rw [hsplit, Finset.card_union_of_disjoint hdisj,
          prefix_filter_card p (by omega), interval_filter_card m q (by omega) hq_le_M]
        omega
      -- Updated column capacities c'
      set c' : Fin M → ℕ := fun j => if j ∈ S then c j - 1 else c j
      have hc_pos_S : ∀ j ∈ S, 1 ≤ c j := by
        intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjq : j.val < q := by omega
        have := (hle_q_iff j).mpr hjq
        omega
      have hc'_antitone : Antitone c' := by
        intro a b hab
        have hab_val : a.val ≤ b.val := Fin.mk_le_mk.mp hab
        have hcab : c b ≤ c a := hanti hab
        have hval : ∀ j : Fin M,
            (j.val < p → v ≤ c' j ∧ c' j = c j - 1) ∧
            (p ≤ j.val → j.val < m → c' j = v) ∧
            (m ≤ j.val → j.val < q → c' j = v - 1) ∧
            (q ≤ j.val → c' j = c j ∧ c' j ≤ v - 1) := by
          intro j
          refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
          · have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩
            have hgt : v < c j := (hlt_p_iff j).mpr h1
            simp only [c', if_pos hmem]
            exact ⟨by omega, trivial⟩
          · have hnot : j ∉ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hge : v ≤ c j := (hle_q_iff j).mpr (by omega)
            have hng : ¬ v < c j := (hlt_p_iff j).not.mpr (by omega)
            simp only [c', if_neg hnot]; omega
          · have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h1, h2⟩⟩
            have hge : v ≤ c j := (hle_q_iff j).mpr h2
            have hng : ¬ v < c j := (hlt_p_iff j).not.mpr (by omega)
            simp only [c', if_pos hmem]; omega
          · have hnot : j ∉ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hlt : ¬ v ≤ c j := (hle_q_iff j).not.mpr (by omega)
            simp only [c', if_neg hnot]
            exact ⟨trivial, by omega⟩
        have ha := hval a
        have hb := hval b
        by_cases ha1 : a.val < p
        · by_cases hb1 : b.val < p
          · rw [(ha.1 ha1).2, (hb.1 hb1).2]; omega
          · by_cases hb2 : b.val < m
            · have := (ha.1 ha1).1; have := hb.2.1 (by omega) hb2; omega
            · by_cases hb3 : b.val < q
              · have := (ha.1 ha1).1; have := hb.2.2.1 (by omega) hb3; omega
              · have := (ha.1 ha1).1; have := (hb.2.2.2 (by omega)).2; omega
        · by_cases ha2 : a.val < m
          · have ha_eq := ha.2.1 (by omega) ha2
            by_cases hb2 : b.val < m
            · have := hb.2.1 (by omega) hb2; omega
            · by_cases hb3 : b.val < q
              · have := hb.2.2.1 (by omega) hb3; omega
              · have := (hb.2.2.2 (by omega)).2; omega
          · by_cases ha3 : a.val < q
            · have ha_eq := ha.2.2.1 (by omega) ha3
              by_cases hb3 : b.val < q
              · have := hb.2.2.1 (by omega) hb3; omega
              · have := (hb.2.2.2 (by omega)).2; omega
            · rw [(ha.2.2.2 (by omega)).1, (hb.2.2.2 (by omega)).1]; exact hcab
      -- Key helper: relate suffix sum of c' and suffix sum of c!
      have hc'_suffix : ∀ k : ℕ, k ≤ M →
          ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c' j) +
            (S.filter (fun j : Fin M => k ≤ j.val)).card := by
        intro k _
        have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val),
            c j = c' j + (if j ∈ S then 1 else 0) := by
          intro j _
          by_cases hjs : j ∈ S
          · have h1 := hc_pos_S j hjs
            simp only [c', if_pos hjs]; omega
          · simp only [c', if_neg hjs, add_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_boole]
        have hfilt : (Finset.univ.filter (fun j : Fin M => k ≤ j.val)).filter (fun j => j ∈ S) =
            S.filter (fun j : Fin M => k ≤ j.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
        rw [hfilt]
        simp
      -- Check Case 1 (k ≤ p) and Case 2 (q ≤ k) first!
      have hcond_le_p : ∀ k : ℕ, k ≤ p →
          ∑ i : Fin K, (r' i - k) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c' j := by
        intro k hk
        have hS_cnt : (S.filter (fun j : Fin M => k ≤ j.val)).card = d - k := by
          have hsplit : S.filter (fun j : Fin M => k ≤ j.val) =
              Finset.univ.filter (fun j : Fin M => k ≤ j.val ∧ j.val < p) ∪
              Finset.univ.filter (fun j : Fin M => m ≤ j.val ∧ j.val < q) := by
            ext j
            simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            omega
          have hdisj : Disjoint
              (Finset.univ.filter (fun j : Fin M => k ≤ j.val ∧ j.val < p))
              (Finset.univ.filter (fun j : Fin M => m ≤ j.val ∧ j.val < q)) := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
          rw [hsplit, Finset.card_union_of_disjoint hdisj,
            interval_filter_card k p hk (by omega), interval_filter_card m q (by omega) hq_le_M]
          omega
        have hc := hcond k (by omega)
        rw [hsplit_r k, hc'_suffix k (by omega), hS_cnt] at hc
        omega
      have hcond_ge_q : ∀ k : ℕ, q ≤ k → k ≤ M →
          ∑ i : Fin K, (r' i - k) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c' j := by
        intro k hqk hkM
        have hS_cnt : (S.filter (fun j : Fin M => k ≤ j.val)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          omega
        have hc := hcond k hkM
        rw [hsplit_r k, hc'_suffix k hkM, hS_cnt, add_zero] at hc
        omega
      -- Now verify hcond' for ALL k ≤ M (including Case 3: p < k < q)!
      have hcond' : ∀ k : ℕ, k ≤ M →
          ∑ i : Fin K, (r' i - k) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c' j := by
        intro k hkM
        by_cases hkp : k ≤ p
        · exact hcond_le_p k hkp
        · by_cases hkq : q ≤ k
          · exact hcond_ge_q k hkq hkM
          · -- Case 3: p < k < q! Split on s = |{i : r' i > k}| vs v!
            have hpk : p < k := by omega
            have hkq' : k < q := by omega
            set I := Finset.univ.filter (fun i : Fin K => k < r' i)
            set s := I.card
            -- On [p, q), every c' j lies in {v - 1, v}!
            have hc'_mid : ∀ j : Fin M, p ≤ j.val → j.val < q → v - 1 ≤ c' j ∧ c' j ≤ v := by
              intro j hjp hjq
              have hge : v ≤ c j := (hle_q_iff j).mpr hjq
              have hng : ¬ v < c j := (hlt_p_iff j).not.mpr (by omega)
              have hcj : c j = v := by omega
              simp only [c']
              split_ifs <;> omega
            by_cases hsv : v ≤ s
            · -- Subcase 3a: s ≥ v, descend from p!
              have hfp := hcond_le_p p (le_refl p)
              have hf_drop : (∑ i : Fin K, (r' i - k)) + s * (k - p) ≤ ∑ i : Fin K, (r' i - p) := by
                have hterm : ∀ i : Fin K,
                    (r' i - k) + (if k < r' i then k - p else 0) ≤ r' i - p := by
                  intro i; split_ifs <;> omega
                have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
                rw [Finset.sum_add_distrib] at hsum
                have hcnt : ∑ i : Fin K, (if k < r' i then k - p else 0) = s * (k - p) := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                rwa [hcnt] at hsum
              have hg_drop :
                  (∑ j ∈ Finset.univ.filter (fun j : Fin M => p ≤ j.val), c' j) ≤
                  (∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c' j) + v * (k - p) := by
                have hpart :
                    Finset.univ.filter (fun j : Fin M => p ≤ j.val) =
                    Finset.univ.filter (fun j : Fin M => p ≤ j.val ∧ j.val < k) ∪
                    Finset.univ.filter (fun j : Fin M => k ≤ j.val) := by
                  ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                have hdisj : Disjoint
                    (Finset.univ.filter (fun j : Fin M => p ≤ j.val ∧ j.val < k))
                    (Finset.univ.filter (fun j : Fin M => k ≤ j.val)) := by
                  rw [Finset.disjoint_left]
                  intro j h1 h2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  omega
                rw [hpart, Finset.sum_union hdisj]
                have hmid_sum :
                    ∑ j ∈ Finset.univ.filter (fun j : Fin M => p ≤ j.val ∧ j.val < k), c' j ≤
                      v * (k - p) := by
                  calc ∑ j ∈ Finset.univ.filter (fun j : Fin M => p ≤ j.val ∧ j.val < k), c' j
                      ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin M => p ≤ j.val ∧ j.val < k), v := by
                        refine Finset.sum_le_sum fun j hj => ?_
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                        exact (hc'_mid j hj.1 (by omega)).2
                    _ = (Finset.univ.filter (fun j : Fin M => p ≤ j.val ∧ j.val < k)).card * v := by
                        simp
                    _ = (k - p) * v := by rw [interval_filter_card p k (by omega) (by omega)]
                    _ = v * (k - p) := Nat.mul_comm _ _
                omega
              have hmul : v * (k - p) ≤ s * (k - p) := Nat.mul_le_mul_right (k - p) hsv
              omega
            · -- Subcase 3b: s ≤ v - 1, ascend from q!
              have hsv' : s ≤ v - 1 := by omega
              have hfq := hcond_ge_q q (le_refl q) hq_le_M
              have hf_rise : ∑ i : Fin K, (r' i - k) ≤ (∑ i : Fin K, (r' i - q)) + s * (q - k) := by
                have hterm : ∀ i : Fin K,
                    r' i - k ≤ (r' i - q) + (if k < r' i then q - k else 0) := by
                  intro i; split_ifs <;> omega
                have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
                rw [Finset.sum_add_distrib] at hsum
                have hcnt : ∑ i : Fin K, (if k < r' i then q - k else 0) = s * (q - k) := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                rwa [hcnt] at hsum
              have hg_rise :
                  (∑ j ∈ Finset.univ.filter (fun j : Fin M => q ≤ j.val), c' j) + (v - 1) * (q - k) ≤
                  ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c' j := by
                have hpart :
                    Finset.univ.filter (fun j : Fin M => k ≤ j.val) =
                    Finset.univ.filter (fun j : Fin M => k ≤ j.val ∧ j.val < q) ∪
                    Finset.univ.filter (fun j : Fin M => q ≤ j.val) := by
                  ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                have hdisj : Disjoint
                    (Finset.univ.filter (fun j : Fin M => k ≤ j.val ∧ j.val < q))
                    (Finset.univ.filter (fun j : Fin M => q ≤ j.val)) := by
                  rw [Finset.disjoint_left]
                  intro j h1 h2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  omega
                rw [hpart, Finset.sum_union hdisj]
                have hmid_sum :
                    (v - 1) * (q - k) ≤
                      ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val ∧ j.val < q), c' j := by
                  calc (v - 1) * (q - k)
                      = (q - k) * (v - 1) := Nat.mul_comm _ _
                    _ = (Finset.univ.filter (fun j : Fin M => k ≤ j.val ∧ j.val < q)).card * (v - 1) := by
                        rw [interval_filter_card k q (by omega) hq_le_M]
                    _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val ∧ j.val < q), (v - 1) := by
                        simp
                    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val ∧ j.val < q), c' j := by
                        refine Finset.sum_le_sum fun j hj => ?_
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                        exact (hc'_mid j (by omega) hj.2).1
                omega
              have hmul : s * (q - k) ≤ (v - 1) * (q - k) := Nat.mul_le_mul_right (q - k) hsv'
              omega
      -- Apply induction hypothesis to (r', c')!
      obtain ⟨A', h01', hrow', hcol'⟩ := ih M r' c' hc'_antitone hr' hcond'
      refine ⟨Fin.cons (fun j => if j ∈ S then 1 else 0) A', ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => h01' i' j) i
        simp only [Fin.cons_zero]
        split_ifs <;> simp
      · intro i
        refine Fin.cases ?_ (fun i' => hrow' i') i
        simp only [Fin.cons_zero, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        exact hS_card
      · intro j
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hcolj := hcol' j
        by_cases hjs : j ∈ S
        · have h1 := hc_pos_S j hjs
          simp only [c', if_pos hjs] at hcolj
          simp only [if_pos hjs]
          omega
        · simp only [c', if_neg hjs] at hcolj
          simp only [if_neg hjs, zero_add]
          exact hcolj

end UpperBoundedGaleRyser

theorem OMA.solution : type_of% @OMA.S_mo_504006.main := by
  intro K M r c hanti
  constructor
  · rintro ⟨A, h01, hrow, hcol⟩
    obtain ⟨hr, hsub⟩ := UpperBoundedGaleRyser.necessary r c A h01 hrow hcol
    refine ⟨hr, fun k hk => ?_⟩
    rw [UpperBoundedGaleRyser.sum_conjugate_eq_sum_sub r hr k]
    exact hsub k hk
  · rintro ⟨hr, hconj⟩
    refine UpperBoundedGaleRyser.sufficient K M r c hanti hr fun k hk => ?_
    rw [← UpperBoundedGaleRyser.sum_conjugate_eq_sum_sub r hr k]
    exact hconj k hk
