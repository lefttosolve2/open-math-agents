import OMAStatements.S_arxiv_2610_39284

open OMA.S_arxiv_2610_39284

private lemma mem_rootLattice_iff {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) :
    y ∈ rootLattice m ↔ ∀ p : RootIdx m, ∃ n : ℤ, y p = (n : ℚ) := by
  constructor
  · intro hy
    induction hy using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨q, rfl⟩
      intro p
      by_cases h : p = q
      · subst h; exact ⟨1, by simp [simpleRoot]⟩
      · exact ⟨0, by simp [simpleRoot, Pi.single_apply, h]⟩
    | zero => intro p; exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      intro p
      obtain ⟨na, hna⟩ := ha p
      obtain ⟨nb, hnb⟩ := hb p
      exact ⟨na + nb, by simp [hna, hnb]⟩
    | neg a _ ha =>
      intro p
      obtain ⟨na, hna⟩ := ha p
      exact ⟨-na, by simp [hna]⟩
  · intro hy
    choose n hn using hy
    have hsum : y = ∑ p : RootIdx m, n p • simpleRoot m p := by
      funext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · simp [simpleRoot, hn q]
      · intro p _ hpq; simp [simpleRoot, Pi.single_apply, Ne.symm hpq]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [hsum]
    exact AddSubgroup.sum_mem _ fun p _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self p)) (n p)

private lemma mem_dualLattice_iff {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) :
    y ∈ dualLattice m ↔ ∀ p : RootIdx m, ∃ n : ℤ, form m y (simpleRoot m p) = (n : ℚ) := by
  constructor
  · intro hy p
    exact hy (simpleRoot m p) (AddSubgroup.subset_closure (Set.mem_range_self p))
  · intro hy r hr
    induction hr using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨p, rfl⟩
      exact hy p
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨na, hna⟩ := ha
      obtain ⟨nb, hnb⟩ := hb
      exact ⟨na + nb, by rw [map_add, hna, hnb]; push_cast; ring⟩
    | neg a _ ha =>
      obtain ⟨na, hna⟩ := ha
      exact ⟨-na, by rw [map_neg, hna]; push_cast; ring⟩

private lemma form_simpleRoot {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) (p : RootIdx m) :
    form m y (simpleRoot m p) = ∑ q : RootIdx m, y q * gram m q p := by
  unfold form simpleRoot
  simp only [Matrix.toLinearMap₂'_apply', dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  simp [Matrix.mulVec_single]

private lemma form_simpleRoot_chain {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ)
    (j : Fin s) (i : Fin (2 * m j - 1)) :
    form m y (simpleRoot m ⟨j, i⟩) =
      -2 * y ⟨j, i⟩ +
        (if h : 0 < (i : ℕ) then y ⟨j, ⟨(i : ℕ) - 1, by omega⟩⟩ else 0) +
        (if h : (i : ℕ) + 1 < 2 * m j - 1 then y ⟨j, ⟨(i : ℕ) + 1, h⟩⟩ else 0) := by
  rw [form_simpleRoot]
  let p : RootIdx m := ⟨j, i⟩
  have hterm : ∀ q : RootIdx m, y q * gram m q p =
      (if q = p then -2 * y p else 0) +
      (if h : 0 < (i : ℕ) then
        if q = ⟨j, ⟨(i : ℕ) - 1, by omega⟩⟩ then y q else 0 else 0) +
      (if h : (i : ℕ) + 1 < 2 * m j - 1 then
        if q = ⟨j, ⟨(i : ℕ) + 1, h⟩⟩ then y q else 0 else 0) := by
    intro q
    rcases q with ⟨jq, iq⟩
    unfold gram
    by_cases hqp : (⟨jq, iq⟩ : RootIdx m) = p
    · rw [hqp]
      have hneL : ∀ (h : 0 < (i : ℕ)),
          (⟨j, i⟩ : RootIdx m) ≠ ⟨j, ⟨(i : ℕ) - 1, by omega⟩⟩ := fun h heq => by
        have := congrArg (fun x : RootIdx m => x.2.val) heq; dsimp at this; omega
      have hneR : ∀ (h : (i : ℕ) + 1 < 2 * m j - 1),
          (⟨j, i⟩ : RootIdx m) ≠ ⟨j, ⟨(i : ℕ) + 1, h⟩⟩ := fun h heq => by
        have := congrArg (fun x : RootIdx m => x.2.val) heq; dsimp at this; omega
      simp only [p, ↓reduceIte]
      by_cases h1 : 0 < (i : ℕ) <;> by_cases h2 : (i : ℕ) + 1 < 2 * m j - 1 <;>
        simp [h1, h2, hneL, hneR]
      all_goals ring
    · simp only [hqp, ↓reduceIte, zero_add]
      by_cases hjj : jq = j
      · subst hjj
        have hi_ne : (iq : ℕ) ≠ (i : ℕ) := fun h => hqp (by cases iq; cases i; simp_all [p])
        by_cases hleft : (iq : ℕ) + 1 = (i : ℕ)
        · have hpos : 0 < (i : ℕ) := by omega
          have heqL : (⟨jq, iq⟩ : RootIdx m) = ⟨jq, ⟨(i : ℕ) - 1, by omega⟩⟩ := by
            congr 1; apply Fin.ext; dsimp; omega
          have hneR : ∀ (h : (i : ℕ) + 1 < 2 * m jq - 1),
              (⟨jq, iq⟩ : RootIdx m) ≠ ⟨jq, ⟨(i : ℕ) + 1, h⟩⟩ := by
            intro h heq
            have := congrArg (fun x : RootIdx m => x.2.val) heq
            dsimp at this; omega
          simp only [p, true_and, hleft, true_or, ↓reduceIte, mul_one]
          rw [dif_pos hpos, if_pos heqL]
          split_ifs with hR hEqR
          · exfalso; exact hneR hR hEqR
          · ring
          · ring
        · by_cases hright : (i : ℕ) + 1 = (iq : ℕ)
          · have hlt : (i : ℕ) + 1 < 2 * m jq - 1 := by omega
            have heqR : (⟨jq, iq⟩ : RootIdx m) = ⟨jq, ⟨(i : ℕ) + 1, hlt⟩⟩ := by
              congr 1; apply Fin.ext; dsimp; omega
            have hneL : ∀ (h : 0 < (i : ℕ)),
                (⟨jq, iq⟩ : RootIdx m) ≠ ⟨jq, ⟨(i : ℕ) - 1, by omega⟩⟩ := by
              intro h heq
              have := congrArg (fun x : RootIdx m => x.2.val) heq
              dsimp at this; omega
            simp only [p, true_and, hright, or_true, ↓reduceIte, mul_one]
            rw [dif_pos iq.isLt]
            split_ifs with hL hEqL
            · exfalso; exact hneL hL hEqL
            · ring
            · ring
          · have hneL : ∀ (h : 0 < (i : ℕ)),
                (⟨jq, iq⟩ : RootIdx m) ≠ ⟨jq, ⟨(i : ℕ) - 1, by omega⟩⟩ := fun h heq => by
              have := congrArg (fun x : RootIdx m => x.2.val) heq; dsimp at this; omega
            have hneR : ∀ (h : (i : ℕ) + 1 < 2 * m jq - 1),
                (⟨jq, iq⟩ : RootIdx m) ≠ ⟨jq, ⟨(i : ℕ) + 1, h⟩⟩ := fun h heq => by
              have := congrArg (fun x : RootIdx m => x.2.val) heq; dsimp at this; omega
            simp only [p, true_and, hleft, hright, or_self, ↓reduceIte, mul_zero]
            by_cases h1 : 0 < (i : ℕ) <;> by_cases h2 : (i : ℕ) + 1 < 2 * m jq - 1 <;>
              simp [h1, h2, hneL, hneR]
      · have hneL : ∀ (h : 0 < (i : ℕ)),
            (⟨jq, iq⟩ : RootIdx m) ≠ ⟨j, ⟨(i : ℕ) - 1, by omega⟩⟩ := fun _ heq =>
          hjj (congrArg Sigma.fst heq)
        have hneR : ∀ (h : (i : ℕ) + 1 < 2 * m j - 1),
            (⟨jq, iq⟩ : RootIdx m) ≠ ⟨j, ⟨(i : ℕ) + 1, h⟩⟩ := fun _ heq =>
          hjj (congrArg Sigma.fst heq)
        simp only [p, hjj, false_and, ↓reduceIte, mul_zero]
        by_cases h1 : 0 < (i : ℕ) <;> by_cases h2 : (i : ℕ) + 1 < 2 * m j - 1 <;>
          simp [h1, h2, hneL, hneR]
  rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp [p]
    · split_ifs with h
      · simp
      · simp
  · split_ifs with h
    · simp
    · simp

private lemma halfOdd_mem_dualLattice {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) (j : Fin s) :
    halfOdd m j ∈ dualLattice m := by
  rw [mem_dualLattice_iff]
  rintro ⟨j', i⟩
  rw [form_simpleRoot_chain]
  by_cases hjj : j' = j
  · subst hjj
    by_cases heven : (i : ℕ) % 2 = 0
    · have hself : halfOdd m j' ⟨j', i⟩ = 1 / 2 := by simp [halfOdd, heven]
      have hL : (if h : 0 < (i : ℕ) then halfOdd m j' ⟨j', ⟨(i : ℕ) - 1, by omega⟩⟩ else 0) = 0 := by
        split_ifs with h
        · have hodd : ((i : ℕ) - 1) % 2 ≠ 0 := by omega
          simp [halfOdd, hodd]
        · rfl
      have hR : (if h : (i : ℕ) + 1 < 2 * m j' - 1 then halfOdd m j' ⟨j', ⟨(i : ℕ) + 1, h⟩⟩ else 0) = 0 := by
        split_ifs with h
        · have hodd : ((i : ℕ) + 1) % 2 ≠ 0 := by omega
          simp [halfOdd, hodd]
        · rfl
      rw [hself, hL, hR]
      exact ⟨-1, by norm_num⟩
    · have hself : halfOdd m j' ⟨j', i⟩ = 0 := by simp [halfOdd, heven]
      have hpos : 0 < (i : ℕ) := by omega
      have hlt : (i : ℕ) + 1 < 2 * m j' - 1 := by
        have := i.isLt
        have := hm j'
        omega
      have hL : halfOdd m j' ⟨j', ⟨(i : ℕ) - 1, by omega⟩⟩ = 1 / 2 := by
        have hev : ((i : ℕ) - 1) % 2 = 0 := by omega
        simp [halfOdd, hev]
      have hR : halfOdd m j' ⟨j', ⟨(i : ℕ) + 1, hlt⟩⟩ = 1 / 2 := by
        have hev : ((i : ℕ) + 1) % 2 = 0 := by omega
        simp [halfOdd, hev]
      rw [hself, dif_pos hpos, dif_pos hlt, hL, hR]
      exact ⟨1, by norm_num⟩
  · have h0 : ∀ i', halfOdd m j ⟨j', i'⟩ = 0 := fun i' => by simp [halfOdd, hjj]
    simp only [h0, dite_eq_ite, ite_self, mul_zero, add_zero]
    exact ⟨0, by norm_num⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39284.main := by
  intro s m hm
  let g : Fin s → Discr m := fun j =>
    QuotientAddGroup.mk ⟨halfOdd m j, halfOdd_mem_dualLattice m hm j⟩
  have hg2 : ∀ j : Fin s, 2 • g j = 0 := by
    intro j
    change QuotientAddGroup.mk (2 • (⟨halfOdd m j, halfOdd_mem_dualLattice m hm j⟩ : dualLattice m)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change (2 • halfOdd m j) ∈ rootLattice m
    rw [mem_rootLattice_iff]
    intro p
    simp only [Pi.smul_apply, nsmul_eq_mul, halfOdd]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  let f : (Fin s → ZMod 2) →+ Discr m :=
    { toFun := fun v => ∑ j : Fin s, (v j).val • g j
      map_zero' := by simp
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hu := (u j).val_lt
        have hv := (v j).val_lt
        have hcases : ∀ a b : ZMod 2, (a + b).val • g j = a.val • g j + b.val • g j := by
          intro a b
          have h0 : (0 : ZMod 2).val = 0 := by decide
          have h1 : (1 : ZMod 2).val = 1 := by decide
          have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
          fin_cases a <;> fin_cases b
          · change ((0 : ZMod 2) + 0).val • g j = (0 : ZMod 2).val • g j + (0 : ZMod 2).val • g j
            simp [h0]
          · change ((0 : ZMod 2) + 1).val • g j = (0 : ZMod 2).val • g j + (1 : ZMod 2).val • g j
            simp [h0]
          · change ((1 : ZMod 2) + 0).val • g j = (1 : ZMod 2).val • g j + (0 : ZMod 2).val • g j
            simp [h0]
          · change ((1 : ZMod 2) + 1).val • g j = (1 : ZMod 2).val • g j + (1 : ZMod 2).val • g j
            rw [h11, h1, zero_nsmul, one_nsmul, ← two_nsmul, hg2 j]
        exact hcases (u j) (v j) }
  refine ⟨f, ?_, ?_, ?_⟩
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hf_eq : f v = QuotientAddGroup.mk
        ⟨∑ j : Fin s, ((v j).val : ℕ) • halfOdd m j,
          AddSubgroup.sum_mem _ fun j _ =>
            AddSubgroup.nsmul_mem _ (halfOdd_mem_dualLattice m hm j) _⟩ := by
      change ∑ j : Fin s, (v j).val • QuotientAddGroup.mk' ((rootLattice m).addSubgroupOf (dualLattice m)) (⟨halfOdd m j, halfOdd_mem_dualLattice m hm j⟩ : dualLattice m) = QuotientAddGroup.mk' ((rootLattice m).addSubgroupOf (dualLattice m)) _
      simp_rw [← map_nsmul]
      rw [← map_sum]
      congr 1
      apply Subtype.ext
      simp
    rw [hf_eq, QuotientAddGroup.eq_zero_iff] at hv
    change (∑ j : Fin s, (v j).val • halfOdd m j) ∈ rootLattice m at hv
    rw [mem_rootLattice_iff] at hv
    funext j
    have hj_pos : 0 < 2 * m j - 1 := by have := hm j; omega
    obtain ⟨n, hn⟩ := hv ⟨j, ⟨0, hj_pos⟩⟩
    rw [Finset.sum_apply, Finset.sum_eq_single j] at hn
    · simp only [Pi.smul_apply, nsmul_eq_mul, halfOdd, true_and, Nat.zero_mod, ↓reduceIte] at hn
      have hv_lt : (v j).val < 2 := (v j).val_lt
      have h0 : (v j).val = 0 := by
        by_contra hne
        have h1 : (v j).val = 1 := by omega
        rw [h1] at hn
        have h2 : (1 : ℚ) = 2 * (n : ℚ) := by linarith
        have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
        omega
      have hcast := ZMod.natCast_zmod_val (v j)
      rw [h0, Nat.cast_zero] at hcast
      exact hcast.symm
    · intro j' _ hj'
      simp [halfOdd, Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  · -- Range = 2-torsion
    ext z
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨v, rfl⟩
      rw [← map_nsmul]
      have h2v : (2 : ℕ) • v = 0 := by
        have h2z : ∀ a : ZMod 2, (2 : ℕ) • a = 0 := by decide
        funext j; exact h2z (v j)
      rw [h2v, map_zero]
    · intro hz
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
      change QuotientAddGroup.mk (2 • (⟨y, hy⟩ : dualLattice m)) = 0 at hz
      rw [QuotientAddGroup.eq_zero_iff] at hz
      change (2 • y) ∈ rootLattice m at hz
      rw [mem_rootLattice_iff] at hz
      choose a ha using hz
      have hya : ∀ p : RootIdx m, y p = (a p : ℚ) / 2 := fun p => by
        have h := ha p
        simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h
        linarith
      have hdual := (mem_dualLattice_iff m y).mp hy
      have hstep : ∀ (j : Fin s) (k : ℕ) (hk : k < 2 * m j - 1),
          (k % 2 = 1 → (2 : ℤ) ∣ a ⟨j, ⟨k, hk⟩⟩) ∧
          (k % 2 = 0 → (2 : ℤ) ∣ (a ⟨j, ⟨k, hk⟩⟩ - a ⟨j, ⟨0, by have := hm j; omega⟩⟩)) := by
        intro j k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          constructor
          · intro hk_odd
            by_cases hk1 : k = 1
            · subst hk1
              obtain ⟨n, hn⟩ := hdual ⟨j, ⟨0, by omega⟩⟩
              rw [form_simpleRoot_chain] at hn
              have hlt : 0 + 1 < 2 * m j - 1 := by omega
              simp only [lt_self_iff_false, ↓reduceDIte, dif_pos hlt, add_zero, hya] at hn
              have hq : ((a ⟨j, ⟨1, hk⟩⟩ : ℤ) : ℚ) = 2 * ((n + a ⟨j, ⟨0, by omega⟩⟩ : ℤ) : ℚ) := by
                push_cast at hn ⊢; linarith
              have hz' : a ⟨j, ⟨1, hk⟩⟩ = 2 * (n + a ⟨j, ⟨0, by omega⟩⟩) := by exact_mod_cast hq
              exact ⟨n + a ⟨j, ⟨0, by omega⟩⟩, hz'⟩
            · have hk_ge : 3 ≤ k := by omega
              obtain ⟨n, hn⟩ := hdual ⟨j, ⟨k - 1, by omega⟩⟩
              rw [form_simpleRoot_chain] at hn
              have hpos : 0 < k - 1 := by omega
              have hlt : k - 1 + 1 < 2 * m j - 1 := by omega
              simp only [dif_pos hpos, dif_pos hlt, hya] at hn
              have hprev := (ih (k - 2) (by omega) (by omega)).1 (by omega)
              rcases hprev with ⟨q, hq⟩
              have heq1 : (⟨k - 1 - 1, by omega⟩ : Fin (2 * m j - 1)) = ⟨k - 2, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have heq2 : (⟨k - 1 + 1, hlt⟩ : Fin (2 * m j - 1)) = ⟨k, hk⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [heq1, heq2, hq] at hn
              have hrat : ((a ⟨j, ⟨k, hk⟩⟩ : ℤ) : ℚ) =
                  2 * ((n + a ⟨j, ⟨k - 1, by omega⟩⟩ - q : ℤ) : ℚ) := by
                push_cast at hn ⊢; linarith
              have hz' : a ⟨j, ⟨k, hk⟩⟩ = 2 * (n + a ⟨j, ⟨k - 1, by omega⟩⟩ - q) := by
                exact_mod_cast hrat
              exact ⟨n + a ⟨j, ⟨k - 1, by omega⟩⟩ - q, hz'⟩
          · intro hk_even
            by_cases hk0 : k = 0
            · subst hk0
              have heq : (⟨0, hk⟩ : Fin (2 * m j - 1)) = ⟨0, by have := hm j; omega⟩ := rfl
              rw [heq, sub_self]
              exact dvd_zero 2
            · have hk_ge : 2 ≤ k := by omega
              obtain ⟨n, hn⟩ := hdual ⟨j, ⟨k - 1, by omega⟩⟩
              rw [form_simpleRoot_chain] at hn
              have hpos : 0 < k - 1 := by omega
              have hlt : k - 1 + 1 < 2 * m j - 1 := by omega
              simp only [dif_pos hpos, dif_pos hlt, hya] at hn
              have hprev := (ih (k - 2) (by omega) (by omega)).2 (by omega)
              rcases hprev with ⟨q, hq⟩
              have heq1 : (⟨k - 1 - 1, by omega⟩ : Fin (2 * m j - 1)) = ⟨k - 2, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have heq2 : (⟨k - 1 + 1, hlt⟩ : Fin (2 * m j - 1)) = ⟨k, hk⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [heq1, heq2] at hn
              have hrat : ((a ⟨j, ⟨k, hk⟩⟩ - a ⟨j, ⟨0, by have := hm j; omega⟩⟩ : ℤ) : ℚ) =
                  2 * ((n + a ⟨j, ⟨k - 1, by omega⟩⟩ - a ⟨j, ⟨0, by have := hm j; omega⟩⟩ - q : ℤ) : ℚ) := by
                have hq' : (a ⟨j, ⟨k - 2, by omega⟩⟩ : ℚ) =
                    (a ⟨j, ⟨0, by have := hm j; omega⟩⟩ : ℚ) + 2 * (q : ℚ) := by
                  exact_mod_cast (show a ⟨j, ⟨k - 2, by omega⟩⟩ =
                    a ⟨j, ⟨0, by have := hm j; omega⟩⟩ + 2 * q by linarith)
                push_cast
                linarith
              have hz' : a ⟨j, ⟨k, hk⟩⟩ - a ⟨j, ⟨0, by have := hm j; omega⟩⟩ =
                  2 * (n + a ⟨j, ⟨k - 1, by omega⟩⟩ - a ⟨j, ⟨0, by have := hm j; omega⟩⟩ - q) := by
                exact_mod_cast hrat
              exact ⟨n + a ⟨j, ⟨k - 1, by omega⟩⟩ - a ⟨j, ⟨0, by have := hm j; omega⟩⟩ - q, hz'⟩
      let v : Fin s → ZMod 2 := fun j => (a ⟨j, ⟨0, by have := hm j; omega⟩⟩ : ZMod 2)
      refine ⟨v, ?_⟩
      have hf_eq : f v = QuotientAddGroup.mk
          ⟨∑ j : Fin s, ((v j).val : ℕ) • halfOdd m j,
            AddSubgroup.sum_mem _ fun j _ =>
              AddSubgroup.nsmul_mem _ (halfOdd_mem_dualLattice m hm j) _⟩ := by
        change ∑ j : Fin s, (v j).val • QuotientAddGroup.mk' ((rootLattice m).addSubgroupOf (dualLattice m)) (⟨halfOdd m j, halfOdd_mem_dualLattice m hm j⟩ : dualLattice m) = QuotientAddGroup.mk' ((rootLattice m).addSubgroupOf (dualLattice m)) _
        simp_rw [← map_nsmul]
        rw [← map_sum]
        congr 1
        apply Subtype.ext
        simp
      rw [hf_eq, QuotientAddGroup.eq]
      change -(∑ j : Fin s, (v j).val • halfOdd m j) + y ∈ rootLattice m
      rw [mem_rootLattice_iff]
      rintro ⟨j, i⟩
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, hya]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.smul_apply, nsmul_eq_mul, halfOdd, true_and]
        by_cases heven : (i : ℕ) % 2 = 0
        · rw [if_pos heven]
          obtain ⟨q, hq⟩ := (hstep j i.val i.isLt).2 heven
          have hv_mod : (2 : ℤ) ∣ (a ⟨j, ⟨0, by have := hm j; omega⟩⟩ - ((v j).val : ℤ)) := by
            have hcast : ((a ⟨j, ⟨0, by have := hm j; omega⟩⟩ - ((v j).val : ℤ) : ℤ) : ZMod 2) = 0 := by
              simp [v]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast
          rcases hv_mod with ⟨r, hr⟩
          refine ⟨q + r, ?_⟩
          have h1 : (a ⟨j, i⟩ : ℚ) - ((v j).val : ℚ) = 2 * ((q + r : ℤ) : ℚ) := by
            have hz1 : a ⟨j, i⟩ - ((v j).val : ℤ) = 2 * (q + r) := by linarith
            exact_mod_cast hz1
          linarith
        · rw [if_neg heven, mul_zero, neg_zero, zero_add]
          obtain ⟨q, hq⟩ := (hstep j i.val i.isLt).1 (by omega)
          refine ⟨q, ?_⟩
          have h1 : (a ⟨j, i⟩ : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hq
          linarith
      · intro j' _ hj'; simp [halfOdd, Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ j) h
  · -- Basis images
    intro j
    refine ⟨halfOdd_mem_dualLattice m hm j, ?_⟩
    change ∑ k : Fin s, ((Pi.single j (1 : ZMod 2) : Fin s → ZMod 2) k).val • g k = g j
    rw [Finset.sum_eq_single j]
    · simp [show (1 : ZMod 2).val = 1 by decide]
    · intro k _ hkj; simp [Pi.single_apply, hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
