import OMAStatements.S_mo_378236

namespace OMA.P_mo_378236

open Equiv Equiv.Perm Finset BigOperators
open OMA.S_mo_378236

private lemma perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := by
  simp [Equiv.Perm.inv_def]

private lemma perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := by
  simp [Equiv.Perm.inv_def]

private lemma perm_zpow_add_one {α : Type*} (g : Perm α) (k : ℤ) (x : α) :
    (g ^ (k + 1)) x = g ((g ^ k) x) := by
  rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]

private lemma perm_zpow_sub_one {α : Type*} (g : Perm α) (k : ℤ) (x : α) :
    (g ^ (k - 1)) x = g⁻¹ ((g ^ k) x) := by
  rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]

/-! ### Orbit length and bridge to `cyclesOfLength` -/

private noncomputable def orb {n : ℕ} (g : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => g.SameCycle x y)

private noncomputable def orbLen {n : ℕ} (g : Perm (Fin n)) (x : Fin n) : ℕ :=
  (orb g x).card

private lemma mem_orb_iff {n : ℕ} (g : Perm (Fin n)) (x y : Fin n) :
    y ∈ orb g x ↔ g.SameCycle x y := by
  simp [orb]

private lemma self_mem_orb {n : ℕ} (g : Perm (Fin n)) (x : Fin n) : x ∈ orb g x := by
  simp [orb, SameCycle.rfl]

private lemma orbLen_pos {n : ℕ} (g : Perm (Fin n)) (x : Fin n) : 0 < orbLen g x :=
  Finset.card_pos.mpr ⟨x, self_mem_orb g x⟩

private lemma orbLen_le {n : ℕ} (g : Perm (Fin n)) (x : Fin n) : orbLen g x ≤ n := by
  simpa [orbLen] using Finset.card_le_univ (orb g x)

private lemma orb_eq_of_sameCycle {n : ℕ} {g : Perm (Fin n)} {x y : Fin n}
    (h : g.SameCycle x y) : orb g x = orb g y := by
  ext z
  simp only [mem_orb_iff]
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

private lemma orbLen_eq_of_sameCycle {n : ℕ} {g : Perm (Fin n)} {x y : Fin n}
    (h : g.SameCycle x y) : orbLen g x = orbLen g y := by
  simp [orbLen, orb_eq_of_sameCycle h]

private lemma orbLen_eq_one_iff {n : ℕ} (g : Perm (Fin n)) (x : Fin n) :
    orbLen g x = 1 ↔ g x = x := by
  constructor
  · intro h
    have hx : x ∈ orb g x := self_mem_orb g x
    have hgx : g x ∈ orb g x := by
      rw [mem_orb_iff]
      exact ⟨1, by simp⟩
    exact Finset.card_le_one.mp (le_of_eq h) (g x) hgx x hx
  · intro h
    have horb : orb g x = {x} := by
      ext y
      simp only [mem_orb_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have hpow : ∀ m : ℤ, (g ^ m) x = x := by
          intro m
          induction m using Int.induction_on with
          | zero => simp
          | succ m ih =>
            rw [perm_zpow_add_one, ih, h]
          | pred m ih =>
            have hinv : g⁻¹ x = x := (Equiv.Perm.inv_eq_iff_eq.mpr h.symm)
            rw [perm_zpow_sub_one, ih, hinv]
        exact hpow k
      · rintro rfl
        exact SameCycle.rfl
    simp [orbLen, horb]

private lemma sameCycle_conj_iff {n : ℕ} (σ g : Perm (Fin n)) (x y : Fin n) :
    (σ * g * σ⁻¹).SameCycle (σ x) (σ y) ↔ g.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [conj_zpow] at hk
    simp only [Equiv.Perm.mul_apply, perm_inv_apply] at hk
    exact σ.injective hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [conj_zpow]
    simp only [Equiv.Perm.mul_apply, perm_inv_apply, hk]

private lemma orbLen_conj {n : ℕ} (σ g : Perm (Fin n)) (x : Fin n) :
    orbLen (σ * g * σ⁻¹) (σ x) = orbLen g x := by
  have hmap : orb (σ * g * σ⁻¹) (σ x) = (orb g x).map σ.toEmbedding := by
    ext z
    simp only [mem_orb_iff, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hz
      refine ⟨σ⁻¹ z, ?_, by simp⟩
      rw [← sameCycle_conj_iff σ g x (σ⁻¹ z)]
      simpa using hz
    · rintro ⟨y, hy, rfl⟩
      exact (sameCycle_conj_iff σ g x y).mpr hy
  simp [orbLen, hmap]

private lemma cyclesOfLength_conj {n : ℕ} (σ g : Perm (Fin n)) (d : ℕ) :
    cyclesOfLength (σ * g * σ⁻¹) d = cyclesOfLength g d := by
  unfold cyclesOfLength
  by_cases hd : d = 1
  · simp [hd, Equiv.Perm.support_conj]
  · simp [hd, Equiv.Perm.cycleType_conj]

private lemma cycleFactor_support_eq_orb {n : ℕ} {g c : Perm (Fin n)}
    (hc : c ∈ g.cycleFactorsFinset) {x : Fin n} (hx : x ∈ c.support) :
    c.support = orb g x := by
  have hmem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  rcases hmem with ⟨hcyc, hagree⟩
  have hpow : ∀ k : ℤ, (c ^ k) x = (g ^ k) x ∧ (c ^ k) x ∈ c.support := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨rfl, hx⟩
    | succ k ih =>
      have hm1 : (c ^ ((k : ℤ) + 1)) x ∈ c.support := by
        rw [perm_zpow_add_one]
        exact Equiv.Perm.apply_mem_support.mpr ih.2
      refine ⟨?_, hm1⟩
      rw [perm_zpow_add_one, perm_zpow_add_one, ← ih.1, hagree _ ih.2]
    | pred k ih =>
      have hinv_mem : c⁻¹ ((c ^ (-(k : ℤ))) x) ∈ c.support := by
        rw [Equiv.Perm.mem_support]
        intro h0
        have : c (c⁻¹ ((c ^ (-(k : ℤ))) x)) = c⁻¹ ((c ^ (-(k : ℤ))) x) := h0
        rw [perm_apply_inv] at this
        have hfix : c ((c ^ (-(k : ℤ))) x) = (c ^ (-(k : ℤ))) x := by
          calc c ((c ^ (-(k : ℤ))) x) = c (c⁻¹ ((c ^ (-(k : ℤ))) x)) := by rw [← this]
            _ = (c ^ (-(k : ℤ))) x := perm_apply_inv _ _
        exact (Equiv.Perm.mem_support.mp ih.2) hfix
      have hinv_eq : c⁻¹ ((c ^ (-(k : ℤ))) x) = g⁻¹ ((c ^ (-(k : ℤ))) x) := by
        apply g.injective
        rw [perm_apply_inv, ← hagree _ hinv_mem, perm_apply_inv]
      refine ⟨?_, ?_⟩
      · rw [perm_zpow_sub_one, perm_zpow_sub_one, ← ih.1, hinv_eq]
      · rw [perm_zpow_sub_one]
        exact hinv_mem
  ext y
  rw [mem_orb_iff]
  constructor
  · intro hy
    obtain ⟨k, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
    exact ⟨k, (hpow k).1.symm⟩
  · rintro ⟨k, rfl⟩
    rw [← (hpow k).1]
    exact (hpow k).2

private lemma card_filter_orbLen {n : ℕ} (g : Perm (Fin n)) (d : ℕ) (hd : 1 ≤ d) :
    (Finset.univ.filter (fun x => orbLen g x = d)).card = d * cyclesOfLength g d := by
  by_cases hd1 : d = 1
  · subst hd1
    have hfilt : Finset.univ.filter (fun x => orbLen g x = 1) = Finset.univ \ g.support := by
      ext x
      simp [orbLen_eq_one_iff, Equiv.Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    simp [cyclesOfLength]
  · have hd2 : 2 ≤ d := by omega
    let S := g.cycleFactorsFinset.filter (fun c => c.support.card = d)
    have hbi : Finset.univ.filter (fun x => orbLen g x = d) = S.biUnion (fun c => c.support) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro hlen
        have hxne : g x ≠ x := by
          intro heq
          have := (orbLen_eq_one_iff g x).mpr heq
          omega
        have hxsupp : x ∈ g.support := Equiv.Perm.mem_support.mpr hxne
        have hcf : g.cycleOf x ∈ g.cycleFactorsFinset :=
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxsupp
        have hxin : x ∈ (g.cycleOf x).support := by
          rw [Equiv.Perm.mem_support]
          simpa [Equiv.Perm.cycleOf_apply_self] using hxne
        refine ⟨g.cycleOf x, ⟨hcf, ?_⟩, hxin⟩
        rw [cycleFactor_support_eq_orb hcf hxin]
        exact hlen
      · rintro ⟨c, ⟨hc, hcard⟩, hxin⟩
        rw [orbLen, ← cycleFactor_support_eq_orb hc hxin, hcard]
    have hdisj : (S : Set (Perm (Fin n))).PairwiseDisjoint (fun c => c.support) := by
      intro c₁ hc₁ c₂ hc₂ hne
      have h1 := (Finset.mem_filter.mp hc₁).1
      have h2 := (Finset.mem_filter.mp hc₂).1
      exact (g.cycleFactorsFinset_pairwise_disjoint h1 h2 hne).disjoint_support
    rw [hbi, Finset.card_biUnion hdisj]
    have hsum : ∑ c ∈ S, c.support.card = S.card * d := by
      calc ∑ c ∈ S, c.support.card
          = ∑ _c ∈ S, d := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)
        _ = S.card * d := by simp
    rw [hsum, mul_comm]
    congr 1
    simp only [cyclesOfLength, hd1, ↓reduceIte, Equiv.Perm.cycleType_def]
    rw [Multiset.count_map]
    change (Finset.filter (fun c => c.support.card = d) g.cycleFactorsFinset).val.card =
      (Multiset.filter (fun a => d = (Finset.card ∘ Equiv.Perm.support) a) g.cycleFactorsFinset.val).card
    congr 1
    rw [Finset.filter_val]
    congr 1
    ext c
    exact eq_comm

private lemma profileOfSize_of_perm {n : ℕ} (g : Perm (Fin n)) :
    profileOfSize (fun i : Fin n => cyclesOfLength g (i.val + 1)) := by
  unfold profileOfSize
  have h1 : ∑ i : Fin n, (i.val + 1) * cyclesOfLength g (i.val + 1) =
      ∑ i : Fin n, (Finset.univ.filter (fun x : Fin n => orbLen g x = i.val + 1)).card := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (card_filter_orbLen g (i.val + 1) (by omega)).symm
  rw [h1]
  have hpart : Finset.univ =
      (Finset.univ : Finset (Fin n)).biUnion (fun i => Finset.univ.filter (fun x : Fin n => orbLen g x = i.val + 1)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    have hpos := orbLen_pos g x
    have hle := orbLen_le g x
    refine ⟨⟨orbLen g x - 1, by omega⟩, by dsimp; omega⟩
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => Finset.univ.filter (fun x : Fin n => orbLen g x = i.val + 1)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    apply hij
    ext
    omega
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj] at hcard
  exact hcard.symm

private lemma jointCount_zero_of_not_valid {n : ℕ} (a b : Fin n → ℕ)
    (h : ¬ (profileOfSize a ∧ profileOfSize b ∧ cycleTotal a + cycleTotal b = n + 1)) :
    jointCount a b = 0 := by
  unfold jointCount
  have hempty : IsEmpty {g : Perm (Fin n) //
      (∀ i : Fin n, cyclesOfLength g (i.val + 1) = a i) ∧
      (∀ i : Fin n, cyclesOfLength ((finRotate n)⁻¹ * g) (i.val + 1) = b i) ∧
      cycleTotal a + cycleTotal b = n + 1} := by
    refine ⟨fun ⟨g, ha, hb, htot⟩ => h ⟨?_, ?_, htot⟩⟩
    · have := profileOfSize_of_perm g
      have hfun : (fun i : Fin n => cyclesOfLength g (i.val + 1)) = a := funext ha
      rwa [hfun] at this
    · have := profileOfSize_of_perm ((finRotate n)⁻¹ * g)
      have hfun : (fun i : Fin n => cyclesOfLength ((finRotate n)⁻¹ * g) (i.val + 1)) = b := funext hb
      rwa [hfun] at this
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

/-! ### Swap symmetry (`jointCount a b = jointCount b a`) -/

private lemma revPerm_mul_finRotate_mul_revPerm (n : ℕ) :
    Fin.revPerm * finRotate n * Fin.revPerm = (finRotate n)⁻¹ := by
  cases n with
  | zero =>
    ext x
    exact Fin.elim0 x
  | succ m =>
    have hmul : (Fin.revPerm * finRotate (m + 1) * Fin.revPerm) * finRotate (m + 1) = 1 := by
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Fin.revPerm_apply]
      have hstep : ∀ y : Fin (m + 1), (finRotate (m + 1) y).val = (y.val + 1) % (m + 1) := by
        intro y
        by_cases hy : y.val < m
        · have hne : y ≠ Fin.last m := by
            intro h
            rw [h] at hy
            simp at hy
          rw [coe_finRotate_of_ne_last hne]
          exact (Nat.mod_eq_of_lt (by omega : y.val + 1 < m + 1)).symm
        · have hlast : y = Fin.last m := by
            ext
            simp
            omega
          subst hlast
          simp
      rw [Fin.val_rev, hstep, Fin.val_rev, hstep]
      have hx := x.isLt
      by_cases hx0 : x.val = 0
      · by_cases hm0 : m = 0
        · simp [hx0, hm0]
        · have h1 : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (m - 1 + 1) % (m + 1) = m := by
            rw [show m - 1 + 1 = m by omega]
            exact Nat.mod_eq_of_lt (by omega)
          simp [hx0, h1, h2]
      · by_cases hxm : x.val = m
        · simp [hxm]
        · have h1 : (x.val + 1) % (m + 1) = x.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : (m + 1 - (x.val + 1 + 1) + 1) % (m + 1) = m - x.val := by
            rw [show m + 1 - (x.val + 1 + 1) + 1 = m - x.val by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h2]
          omega
    exact eq_inv_of_mul_eq_one_left hmul

private lemma revPerm_inv (n : ℕ) : (Fin.revPerm : Perm (Fin n))⁻¹ = Fin.revPerm := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  ext x
  simp [Fin.revPerm_apply, Fin.rev_rev]

private lemma jointCount_comm {n : ℕ} (a b : Fin n → ℕ) :
    jointCount a b = jointCount b a := by
  unfold jointCount
  let r : Perm (Fin n) := Fin.revPerm
  have hr2 : r * r = 1 := by
    ext x
    simp [r, Fin.revPerm_apply, Fin.rev_rev]
  have hrinv : r⁻¹ = r := revPerm_inv n
  have hconj_rot : r * (finRotate n)⁻¹ * r = finRotate n := by
    have h := revPerm_mul_finRotate_mul_revPerm n
    calc r * (finRotate n)⁻¹ * r
        = r * (r * finRotate n * r) * r := by rw [← h]
      _ = (r * r) * finRotate n * (r * r) := by group
      _ = finRotate n := by simp [hr2]
  have hΦ : ∀ g : Perm (Fin n),
      (finRotate n)⁻¹ * (r * ((finRotate n)⁻¹ * g) * r) = r * g * r := by
    intro g
    have h1 : (finRotate n)⁻¹ * r = r * finRotate n := by
      calc (finRotate n)⁻¹ * r
          = (finRotate n)⁻¹ * r * (r * r) := by simp [hr2]
        _ = (r * finRotate n * r) * r * (r * r) := by rw [← revPerm_mul_finRotate_mul_revPerm n]
        _ = r * finRotate n * ((r * r) * (r * r)) := by group
        _ = r * finRotate n := by simp [hr2]
    calc (finRotate n)⁻¹ * (r * ((finRotate n)⁻¹ * g) * r)
        = ((finRotate n)⁻¹ * r) * (finRotate n)⁻¹ * g * r := by group
      _ = (r * finRotate n) * (finRotate n)⁻¹ * g * r := by rw [h1]
      _ = r * g * r := by group
  have hconj_r : ∀ (f : Perm (Fin n)) (d : ℕ), cyclesOfLength (r * f * r) d = cyclesOfLength f d := by
    intro f d
    calc cyclesOfLength (r * f * r) d = cyclesOfLength (r * f * r⁻¹) d := by rw [hrinv]
      _ = cyclesOfLength f d := cyclesOfLength_conj r f d
  refine Nat.card_congr
    { toFun := fun ⟨g, ha, hb, htot⟩ =>
        ⟨r * ((finRotate n)⁻¹ * g) * r,
          fun i => by rw [hconj_r, hb i],
          fun i => by rw [hΦ g, hconj_r, ha i],
          by omega⟩
      invFun := fun ⟨g, hb, ha, htot⟩ =>
        ⟨r * ((finRotate n)⁻¹ * g) * r,
          fun i => by rw [hconj_r, ha i],
          fun i => by rw [hΦ g, hconj_r, hb i],
          by omega⟩
      left_inv := fun ⟨g, _, _, _⟩ => by
        ext1
        have := hΦ g
        calc r * ((finRotate n)⁻¹ * (r * ((finRotate n)⁻¹ * g) * r)) * r
            = r * (r * g * r) * r := by rw [this]
          _ = (r * r) * g * (r * r) := by group
          _ = g := by simp [hr2]
      right_inv := fun ⟨g, _, _, _⟩ => by
        ext1
        have := hΦ g
        calc r * ((finRotate n)⁻¹ * (r * ((finRotate n)⁻¹ * g) * r)) * r
            = r * (r * g * r) * r := by rw [this]
          _ = (r * r) * g * (r * r) := by group
          _ = g := by simp [hr2] }

/-! ### Cyclic invariance and double counting -/

private lemma finRotate_pow_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (x : Fin n) :
    (((finRotate n) ^ k) x).val = (x.val + k) % n := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    cases n with
    | zero => omega
    | succ m =>
      have hstep : ∀ y : Fin (m + 1), (finRotate (m + 1) y).val = (y.val + 1) % (m + 1) := by
        intro y
        by_cases hy : y.val < m
        · have hne : y ≠ Fin.last m := by
            intro h; rw [h] at hy; simp at hy
          rw [coe_finRotate_of_ne_last hne]
          exact (Nat.mod_eq_of_lt (by omega : y.val + 1 < m + 1)).symm
        · have hlast : y = Fin.last m := by ext; simp; omega
          subst hlast; simp
      rw [hstep, ih, Nat.mod_add_mod, add_assoc]

private lemma finRotate_pow_zero {n : ℕ} (hn : 0 < n) (x : Fin n) :
    ((finRotate n) ^ x.val) ⟨0, hn⟩ = x := by
  ext
  rw [finRotate_pow_apply hn]
  simp [Nat.mod_eq_of_lt x.isLt]

private lemma finRotate_inv_conj_pow {n : ℕ} (k : ℕ) (g : Perm (Fin n)) :
    (finRotate n)⁻¹ * ((finRotate n) ^ k * g * ((finRotate n) ^ k)⁻¹) =
      (finRotate n) ^ k * ((finRotate n)⁻¹ * g) * ((finRotate n) ^ k)⁻¹ := by
  have hcomm : (finRotate n)⁻¹ * (finRotate n) ^ k = (finRotate n) ^ k * (finRotate n)⁻¹ := by
    have h1 : (finRotate n) * (finRotate n) ^ k = (finRotate n) ^ k * (finRotate n) := by
      rw [← pow_succ', ← pow_succ]
    calc (finRotate n)⁻¹ * (finRotate n) ^ k
        = (finRotate n)⁻¹ * ((finRotate n) ^ k * (finRotate n)) * (finRotate n)⁻¹ := by group
      _ = (finRotate n)⁻¹ * ((finRotate n) * (finRotate n) ^ k) * (finRotate n)⁻¹ := by rw [← h1]
      _ = (finRotate n) ^ k * (finRotate n)⁻¹ := by group
  calc (finRotate n)⁻¹ * ((finRotate n) ^ k * g * ((finRotate n) ^ k)⁻¹)
      = ((finRotate n)⁻¹ * (finRotate n) ^ k) * g * ((finRotate n) ^ k)⁻¹ := by group
    _ = ((finRotate n) ^ k * (finRotate n)⁻¹) * g * ((finRotate n) ^ k)⁻¹ := by rw [hcomm]
    _ = (finRotate n) ^ k * ((finRotate n)⁻¹ * g) * ((finRotate n) ^ k)⁻¹ := by group

private noncomputable def validFinset {n : ℕ} (a b : Fin n → ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter (fun g =>
    (∀ i : Fin n, cyclesOfLength g (i.val + 1) = a i) ∧
    (∀ i : Fin n, cyclesOfLength ((finRotate n)⁻¹ * g) (i.val + 1) = b i) ∧
    cycleTotal a + cycleTotal b = n + 1)

private lemma jointCount_eq_card_validFinset {n : ℕ} (a b : Fin n → ℕ) :
    jointCount a b = (validFinset a b).card := by
  unfold jointCount validFinset
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_validFinset_fix_zero {n : ℕ} (hn : 0 < n) (a b : Fin n → ℕ) :
    a ⟨0, hn⟩ * (validFinset a b).card =
      n * ((validFinset a b).filter (fun g => g ⟨0, hn⟩ = ⟨0, hn⟩)).card := by
  let V := validFinset a b
  let lhsSum := ∑ g ∈ V, (Finset.univ.filter (fun x : Fin n => orbLen g x = 1)).card
  have hlhs : lhsSum = a ⟨0, hn⟩ * V.card := by
    have hterm : ∀ g ∈ V, (Finset.univ.filter (fun x : Fin n => orbLen g x = 1)).card = a ⟨0, hn⟩ := by
      intro g hg
      rw [card_filter_orbLen g 1 (le_refl 1), one_mul]
      have hmem := (Finset.mem_filter.mp hg).2.1 ⟨0, hn⟩
      simpa using hmem
    calc lhsSum = ∑ _g ∈ V, a ⟨0, hn⟩ := Finset.sum_congr rfl hterm
      _ = V.card * a ⟨0, hn⟩ := by simp
      _ = a ⟨0, hn⟩ * V.card := mul_comm _ _
  have hswap : lhsSum = ∑ x : Fin n, (V.filter (fun g => orbLen g x = 1)).card := by
    simp only [lhsSum, Finset.card_filter]
    rw [Finset.sum_comm]
  have hconst : ∀ x : Fin n,
      (V.filter (fun g => orbLen g x = 1)).card =
        (V.filter (fun g => g ⟨0, hn⟩ = ⟨0, hn⟩)).card := by
    intro x
    let σ : Perm (Fin n) := (finRotate n) ^ x.val
    have hσ0 : σ ⟨0, hn⟩ = x := finRotate_pow_zero hn x
    refine Finset.card_bij (fun g _ => σ⁻¹ * g * σ) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, V, validFinset, Finset.mem_univ, true_and] at hg ⊢
      rcases hg with ⟨⟨ha, hb, htot⟩, horb⟩
      refine ⟨⟨?_, ?_, htot⟩, ?_⟩
      · intro i
        have := cyclesOfLength_conj σ⁻¹ g (i.val + 1)
        simpa [inv_inv] using this.trans (ha i)
      · intro i
        have h1 : (finRotate n)⁻¹ * (σ⁻¹ * g * σ) = σ⁻¹ * ((finRotate n)⁻¹ * g) * σ := by
          have h2 := finRotate_inv_conj_pow x.val (σ⁻¹ * g * σ)
          have h3 : σ * (σ⁻¹ * g * σ) * σ⁻¹ = g := by group
          rw [h3] at h2
          calc (finRotate n)⁻¹ * (σ⁻¹ * g * σ)
              = σ⁻¹ * (σ * ((finRotate n)⁻¹ * (σ⁻¹ * g * σ)) * σ⁻¹) * σ := by group
            _ = σ⁻¹ * ((finRotate n)⁻¹ * (σ * (σ⁻¹ * g * σ) * σ⁻¹)) * σ := by
                have hc : σ * (finRotate n)⁻¹ = (finRotate n)⁻¹ * σ := by
                  have h4 := finRotate_inv_conj_pow x.val (1 : Perm (Fin n))
                  simp only [mul_one, mul_inv_cancel] at h4
                  calc σ * (finRotate n)⁻¹ = (σ * (finRotate n)⁻¹ * σ⁻¹) * σ := by group
                    _ = (finRotate n)⁻¹ * σ := by rw [← h4]
                calc σ⁻¹ * (σ * ((finRotate n)⁻¹ * (σ⁻¹ * g * σ)) * σ⁻¹) * σ
                    = σ⁻¹ * ((σ * (finRotate n)⁻¹) * (σ⁻¹ * g * σ) * σ⁻¹) * σ := by group
                  _ = σ⁻¹ * (((finRotate n)⁻¹ * σ) * (σ⁻¹ * g * σ) * σ⁻¹) * σ := by rw [hc]
                  _ = σ⁻¹ * ((finRotate n)⁻¹ * (σ * (σ⁻¹ * g * σ) * σ⁻¹)) * σ := by group
            _ = σ⁻¹ * ((finRotate n)⁻¹ * g) * σ := by rw [h3]
        rw [h1]
        have := cyclesOfLength_conj σ⁻¹ ((finRotate n)⁻¹ * g) (i.val + 1)
        simpa [inv_inv] using this.trans (hb i)
      · have hgx : g x = x := (orbLen_eq_one_iff g x).mp horb
        simp only [Equiv.Perm.mul_apply, hσ0, hgx]
        rw [← hσ0, perm_inv_apply]
    · intro g₁ _ g₂ _ heq
      calc g₁ = σ * (σ⁻¹ * g₁ * σ) * σ⁻¹ := by group
        _ = σ * (σ⁻¹ * g₂ * σ) * σ⁻¹ := by rw [heq]
        _ = g₂ := by group
    · intro g' hg'
      refine ⟨σ * g' * σ⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, V, validFinset, Finset.mem_univ, true_and] at hg' ⊢
      rcases hg' with ⟨⟨ha, hb, htot⟩, hfix⟩
      refine ⟨⟨?_, ?_, htot⟩, ?_⟩
      · intro i
        rw [cyclesOfLength_conj, ha i]
      · intro i
        rw [finRotate_inv_conj_pow, cyclesOfLength_conj, hb i]
      · rw [orbLen_eq_one_iff]
        simp only [Equiv.Perm.mul_apply]
        have hinvx : σ⁻¹ x = ⟨0, hn⟩ := by rw [← hσ0, perm_inv_apply]
        rw [hinvx, hfix, hσ0]
  rw [← hlhs, hswap]
  calc ∑ x : Fin n, (V.filter (fun g => orbLen g x = 1)).card
      = ∑ _x : Fin n, (V.filter (fun g => g ⟨0, hn⟩ = ⟨0, hn⟩)).card :=
        Finset.sum_congr rfl (fun x _ => hconst x)
    _ = n * (V.filter (fun g => g ⟨0, hn⟩ = ⟨0, hn⟩)).card := by simp

private lemma card_validFinset_orbLen_at {n : ℕ} (hn : 0 < n) (a b : Fin n → ℕ)
    (j : Fin n) (z : Fin n) :
    (j.val + 1) * b j * (validFinset a b).card =
      n * ((validFinset a b).filter (fun g => orbLen ((finRotate n)⁻¹ * g) z = j.val + 1)).card := by
  let V := validFinset a b
  let lhsSum := ∑ g ∈ V, (Finset.univ.filter (fun x : Fin n => orbLen ((finRotate n)⁻¹ * g) x = j.val + 1)).card
  have hlhs : lhsSum = (j.val + 1) * b j * V.card := by
    have hterm : ∀ g ∈ V,
        (Finset.univ.filter (fun x : Fin n => orbLen ((finRotate n)⁻¹ * g) x = j.val + 1)).card =
          (j.val + 1) * b j := by
      intro g hg
      rw [card_filter_orbLen ((finRotate n)⁻¹ * g) (j.val + 1) (by omega)]
      have hmem := (Finset.mem_filter.mp hg).2.2.1 j
      rw [hmem]
    calc lhsSum = ∑ _g ∈ V, (j.val + 1) * b j := Finset.sum_congr rfl hterm
      _ = V.card * ((j.val + 1) * b j) := by simp
      _ = (j.val + 1) * b j * V.card := mul_comm _ _
  have hswap : lhsSum = ∑ x : Fin n, (V.filter (fun g => orbLen ((finRotate n)⁻¹ * g) x = j.val + 1)).card := by
    simp only [lhsSum, Finset.card_filter]
    rw [Finset.sum_comm]
  have hconst : ∀ x : Fin n,
      (V.filter (fun g => orbLen ((finRotate n)⁻¹ * g) x = j.val + 1)).card =
        (V.filter (fun g => orbLen ((finRotate n)⁻¹ * g) z = j.val + 1)).card := by
    intro x
    let k : ℕ := (x.val + n - z.val) % n
    let σ : Perm (Fin n) := (finRotate n) ^ k
    have hσz : σ z = x := by
      ext
      rw [finRotate_pow_apply hn]
      have hz := z.isLt
      have hx := x.isLt
      have h1 : (z.val + (x.val + n - z.val) % n) % n = (z.val + (x.val + n - z.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : z.val + (x.val + n - z.val) = x.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    refine Finset.card_bij (fun g _ => σ⁻¹ * g * σ) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, V, validFinset, Finset.mem_univ, true_and] at hg ⊢
      rcases hg with ⟨⟨ha, hb, htot⟩, horb⟩
      have hconj_h : (finRotate n)⁻¹ * (σ⁻¹ * g * σ) = σ⁻¹ * ((finRotate n)⁻¹ * g) * σ := by
        have h4 := finRotate_inv_conj_pow k (1 : Perm (Fin n))
        simp only [mul_one, mul_inv_cancel] at h4
        have hc : σ * (finRotate n)⁻¹ = (finRotate n)⁻¹ * σ := by
          calc σ * (finRotate n)⁻¹ = (σ * (finRotate n)⁻¹ * σ⁻¹) * σ := by group
            _ = (finRotate n)⁻¹ * σ := by rw [← h4]
        calc (finRotate n)⁻¹ * (σ⁻¹ * g * σ)
            = σ⁻¹ * ((σ * (finRotate n)⁻¹) * σ⁻¹ * g * σ) := by group
          _ = σ⁻¹ * (((finRotate n)⁻¹ * σ) * σ⁻¹ * g * σ) := by rw [hc]
          _ = σ⁻¹ * ((finRotate n)⁻¹ * g) * σ := by group
      refine ⟨⟨?_, ?_, htot⟩, ?_⟩
      · intro i
        have := cyclesOfLength_conj σ⁻¹ g (i.val + 1)
        simpa [inv_inv] using this.trans (ha i)
      · intro i
        rw [hconj_h]
        have := cyclesOfLength_conj σ⁻¹ ((finRotate n)⁻¹ * g) (i.val + 1)
        simpa [inv_inv] using this.trans (hb i)
      · rw [hconj_h]
        have hlen := orbLen_conj σ⁻¹ ((finRotate n)⁻¹ * g) x
        have hinvx : σ⁻¹ x = z := by rw [← hσz, perm_inv_apply]
        rw [hinvx, inv_inv] at hlen
        rw [hlen, horb]
    · intro g₁ _ g₂ _ heq
      calc g₁ = σ * (σ⁻¹ * g₁ * σ) * σ⁻¹ := by group
        _ = σ * (σ⁻¹ * g₂ * σ) * σ⁻¹ := by rw [heq]
        _ = g₂ := by group
    · intro g' hg'
      refine ⟨σ * g' * σ⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, V, validFinset, Finset.mem_univ, true_and] at hg' ⊢
      rcases hg' with ⟨⟨ha, hb, htot⟩, horb⟩
      refine ⟨⟨?_, ?_, htot⟩, ?_⟩
      · intro i
        rw [cyclesOfLength_conj, ha i]
      · intro i
        rw [finRotate_inv_conj_pow, cyclesOfLength_conj, hb i]
      · rw [finRotate_inv_conj_pow, ← hσz, orbLen_conj, horb]
  rw [← hlhs, hswap]
  calc ∑ x : Fin n, (V.filter (fun g => orbLen ((finRotate n)⁻¹ * g) x = j.val + 1)).card
      = ∑ _x : Fin n, (V.filter (fun g => orbLen ((finRotate n)⁻¹ * g) z = j.val + 1)).card :=
        Finset.sum_congr rfl (fun x _ => hconst x)
    _ = n * (V.filter (fun g => orbLen ((finRotate n)⁻¹ * g) z = j.val + 1)).card := by simp

/-! ### Fixed-point insertion `insertZero` and splice lemma -/

private def insertZero {m : ℕ} (g' : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (g' i).succ)
  invFun := Fin.cases 0 (fun i => (g'⁻¹ i).succ)
  left_inv := fun x => by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv := fun x => by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp

private lemma insertZero_zero {m : ℕ} (g' : Perm (Fin m)) : insertZero g' 0 = 0 := rfl

private lemma insertZero_succ {m : ℕ} (g' : Perm (Fin m)) (i : Fin m) :
    insertZero g' i.succ = (g' i).succ := rfl

private lemma insertZero_injective {m : ℕ} : Function.Injective (@insertZero m) := by
  intro g₁ g₂ h
  ext i
  have hi := Equiv.Perm.congr_fun h i.succ
  simp only [insertZero_succ] at hi
  exact congrArg Fin.val (Fin.succ_injective _ hi)

private lemma exists_insertZero_of_fix_zero {m : ℕ} (g : Perm (Fin (m + 1))) (h0 : g 0 = 0) :
    ∃ g' : Perm (Fin m), insertZero g' = g := by
  have hne : ∀ i : Fin m, g i.succ ≠ 0 := by
    intro i h
    have := g.injective (h.trans h0.symm)
    exact Fin.succ_ne_zero i this
  have hne_inv : ∀ i : Fin m, g⁻¹ i.succ ≠ 0 := by
    intro i h
    have h0inv : g⁻¹ 0 = 0 := Equiv.Perm.inv_eq_iff_eq.mpr h0.symm
    have := g⁻¹.injective (h.trans h0inv.symm)
    exact Fin.succ_ne_zero i this
  let g' : Perm (Fin m) :=
    { toFun := fun i => (g i.succ).pred (hne i)
      invFun := fun i => (g⁻¹ i.succ).pred (hne_inv i)
      left_inv := fun i => by
        apply Fin.succ_injective
        simp [Fin.succ_pred]
      right_inv := fun i => by
        apply Fin.succ_injective
        simp [Fin.succ_pred] }
  refine ⟨g', ?_⟩
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [insertZero_zero, h0]
  · intro i
    simp [insertZero_succ, g', Fin.succ_pred]

private lemma insertZero_zpow {m : ℕ} (g' : Perm (Fin m)) (k : ℤ) :
    (insertZero g') ^ k = insertZero (g' ^ k) := by
  induction k using Int.induction_on with
  | zero =>
    ext x
    refine Fin.cases ?_ ?_ x <;> simp [insertZero]
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, ih]
    ext x
    refine Fin.cases ?_ ?_ x <;> simp [insertZero]
  | pred k ih =>
    ext x
    rw [perm_zpow_sub_one, ih]
    have hinv0 : (insertZero g')⁻¹ 0 = 0 := Equiv.Perm.inv_eq_iff_eq.mpr (insertZero_zero g').symm
    have hinvS : ∀ j : Fin m, (insertZero g')⁻¹ j.succ = (g'⁻¹ j).succ := by
      intro j
      apply (insertZero g').injective
      rw [perm_apply_inv, insertZero_succ, perm_apply_inv]
    refine Fin.cases ?_ ?_ x
    · simp only [insertZero_zero, hinv0]
    · intro i
      rw [insertZero_succ, hinvS, insertZero_succ, ← perm_zpow_sub_one]

private lemma orbLen_insertZero_zero {m : ℕ} (g' : Perm (Fin m)) :
    orbLen (insertZero g') 0 = 1 :=
  (orbLen_eq_one_iff _ _).mpr (insertZero_zero g')

private lemma orbLen_insertZero_succ {m : ℕ} (g' : Perm (Fin m)) (i : Fin m) :
    orbLen (insertZero g') i.succ = orbLen g' i := by
  have hmap : orb (insertZero g') i.succ = (orb g' i).map (Fin.succEmb m) := by
    ext x
    simp only [mem_orb_iff, Finset.mem_map, Fin.coe_succEmb]
    constructor
    · rintro ⟨k, rfl⟩
      rw [insertZero_zpow, insertZero_succ]
      exact ⟨(g' ^ k) i, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by rw [insertZero_zpow, insertZero_succ]⟩
  simp [orbLen, hmap]

private lemma cyclesOfLength_insertZero {m : ℕ} (g' : Perm (Fin m)) (d : ℕ) (hd : 1 ≤ d) :
    cyclesOfLength (insertZero g') d =
      if d = 1 then cyclesOfLength g' 1 + 1 else cyclesOfLength g' d := by
  have hcard : (Finset.univ.filter (fun x : Fin (m + 1) => orbLen (insertZero g') x = d)).card =
      (if d = 1 then 1 else 0) +
        (Finset.univ.filter (fun i : Fin m => orbLen g' i = d)).card := by
    rw [Fin.univ_succ]
    change (Finset.filter (fun x : Fin (m + 1) => orbLen (insertZero g') x = d)
      (Finset.cons 0 (Finset.univ.map (Fin.succEmb m)) (by simp))).card = _
    rw [Finset.filter_cons]
    by_cases hd1 : d = 1
    · subst hd1
      rw [if_pos (orbLen_insertZero_zero g'), if_pos rfl, Finset.card_cons]
      have hmap : (Finset.univ.map (Fin.succEmb m)).filter (fun x => orbLen (insertZero g') x = 1) =
          (Finset.univ.filter (fun i : Fin m => orbLen g' i = 1)).map (Fin.succEmb m) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_succEmb]
        constructor
        · rintro ⟨⟨i, rfl⟩, hi⟩
          exact ⟨i, by rwa [← orbLen_insertZero_succ g' i], rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, rfl⟩, by rwa [orbLen_insertZero_succ]⟩
      rw [hmap, Finset.card_map, add_comm]
    · have hne : orbLen (insertZero g') 0 ≠ d := by
        rw [orbLen_insertZero_zero]; exact fun h => hd1 h.symm
      rw [if_neg hne, if_neg hd1, zero_add]
      have hmap : (Finset.univ.map (Fin.succEmb m)).filter (fun x => orbLen (insertZero g') x = d) =
          (Finset.univ.filter (fun i : Fin m => orbLen g' i = d)).map (Fin.succEmb m) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_succEmb]
        constructor
        · rintro ⟨⟨i, rfl⟩, hi⟩
          exact ⟨i, by rwa [← orbLen_insertZero_succ g' i], rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, rfl⟩, by rwa [orbLen_insertZero_succ]⟩
      rw [hmap, Finset.card_map]
  rw [card_filter_orbLen _ d hd, card_filter_orbLen _ d hd] at hcard
  by_cases hd1 : d = 1
  · subst hd1
    simp only [↓reduceIte, one_mul] at hcard ⊢
    omega
  · simp only [hd1, ↓reduceIte, zero_add] at hcard ⊢
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hcard

private lemma finRotate_inv_apply_zero (n : ℕ) (hn : 0 < n) :
    ((finRotate n)⁻¹ ⟨0, hn⟩).val = n - 1 := by
  cases n with
  | zero => omega
  | succ k =>
    have : (finRotate (k + 1)) (Fin.last k) = ⟨0, hn⟩ := by
      simp
    have hinv := Equiv.Perm.inv_eq_iff_eq.mpr this.symm
    rw [hinv]
    simp

private lemma finRotate_inv_apply_succ {m : ℕ} (i : Fin m) :
    (finRotate (m + 1))⁻¹ i.succ = i.castSucc := by
  apply (finRotate (m + 1)).injective
  rw [perm_apply_inv]
  have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_lt_last i |>.ne
  apply Fin.ext
  rw [coe_finRotate_of_ne_last hne]
  simp

private lemma finRotate_inv_insertZero_eq_mul_swap {m : ℕ} (hm : 0 < m) (g' : Perm (Fin m)) :
    let h' : Perm (Fin m) := (finRotate m)⁻¹ * g'
    let y : Fin m := g'⁻¹ ⟨0, hm⟩
    (finRotate (m + 1))⁻¹ * insertZero g' = insertZero h' * Equiv.swap 0 y.succ := by
  intro h' y
  ext x
  refine Fin.cases ?_ ?_ x
  · simp only [Equiv.Perm.mul_apply, insertZero_zero, Equiv.swap_apply_left, insertZero_succ]
    have h0 : ((finRotate (m + 1))⁻¹ 0).val = m := finRotate_inv_apply_zero (m + 1) (by omega)
    have hy : g' y = ⟨0, hm⟩ := perm_apply_inv g' ⟨0, hm⟩
    have hh'y : (h' y).val = m - 1 := by
      simp only [h', Equiv.Perm.mul_apply, hy]
      exact finRotate_inv_apply_zero m hm
    rw [h0]
    simp [hh'y]
    omega
  · intro i
    simp only [Equiv.Perm.mul_apply, insertZero_succ, finRotate_inv_apply_succ]
    by_cases hiy : i = y
    · subst hiy
      have hy : g' y = ⟨0, hm⟩ := perm_apply_inv g' ⟨0, hm⟩
      simp [hy, insertZero_zero]
    · have hne_succ : i.succ ≠ y.succ := fun h => hiy (Fin.succ_injective _ h)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) hne_succ, insertZero_succ]
      have hne0 : g' i ≠ ⟨0, hm⟩ := by
        intro h
        apply hiy
        apply g'.injective
        rw [h, perm_apply_inv]
      have hpos : 0 < (g' i).val := by
        by_contra h0
        apply hne0
        apply Fin.ext
        dsimp
        omega
      let k : Fin m := ⟨(g' i).val - 1, by omega⟩
      have hrot : (finRotate m) k = g' i := by
        cases m with
        | zero => omega
        | succ r =>
          have hlt : k.val < r := by
            have := (g' i).isLt
            simp [k]; omega
          have hne : k ≠ Fin.last r := by
            intro h; rw [h] at hlt; simp at hlt
          apply Fin.ext
          rw [coe_finRotate_of_ne_last hne]
          simp [k]
          omega
      have hinv : (finRotate m)⁻¹ (g' i) = k := Equiv.Perm.inv_eq_iff_eq.mpr hrot.symm
      simp [h', Equiv.Perm.mul_apply, hinv, k]
      omega

private lemma orb_insertZero_mul_swap {m : ℕ} (h' : Perm (Fin m)) (y : Fin m) :
    let h : Perm (Fin (m + 1)) := insertZero h' * Equiv.swap 0 y.succ
    (orb h 0 = insert 0 ((orb h' y).map (Fin.succEmb m))) ∧
    (∀ i : Fin m, h'.SameCycle i y → orb h i.succ = insert 0 ((orb h' y).map (Fin.succEmb m))) ∧
    (∀ i : Fin m, ¬ h'.SameCycle i y → orb h i.succ = (orb h' i).map (Fin.succEmb m)) := by
  intro h
  have hh0 : h 0 = (h' y).succ := by simp [h, insertZero_succ]
  have hhy : h y.succ = 0 := by simp [h, insertZero_zero]
  have hhi : ∀ i : Fin m, i ≠ y → h i.succ = (h' i).succ := by
    intro i hi
    simp [h, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) (fun heq => hi (Fin.succ_injective _ heq)),
      insertZero_succ]
  -- Helper: orbits of elements not in y's cycle are unchanged
  have hnot : ∀ i : Fin m, ¬ h'.SameCycle i y → orb h i.succ = (orb h' i).map (Fin.succEmb m) := by
    intro i hni
    have hpow : ∀ k : ℤ, (h ^ k) i.succ = ((h' ^ k) i).succ := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [perm_zpow_add_one, perm_zpow_add_one, ih]
        have hne : (h' ^ (k : ℤ)) i ≠ y := fun heq => hni ⟨k, heq⟩
        exact hhi _ hne
      | pred k ih =>
        rw [perm_zpow_sub_one, perm_zpow_sub_one, ih]
        have hne : (h' ^ (-(k : ℤ) - 1)) i ≠ y := fun heq => hni ⟨-(k : ℤ) - 1, heq⟩
        apply h.injective
        rw [perm_apply_inv]
        have harg : h'⁻¹ ((h' ^ (-(k : ℤ))) i) = (h' ^ (-(k : ℤ) - 1)) i := (perm_zpow_sub_one h' _ i).symm
        rw [harg, hhi _ hne, ← harg, perm_apply_inv]
    ext x
    simp only [mem_orb_iff, Finset.mem_map, Fin.coe_succEmb]
    constructor
    · rintro ⟨k, rfl⟩
      rw [hpow k]
      exact ⟨(h' ^ k) i, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, hpow k⟩
  -- Helper: every element of orb h' y has its succ in orb h 0
  have hsub : insert 0 ((orb h' y).map (Fin.succEmb m)) ⊆ orb h 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb, mem_orb_iff] at hx ⊢
    rcases hx with rfl | ⟨w, hw, rfl⟩
    · exact SameCycle.rfl
    · -- Since h' is a perm of finite type Fin m, ∃ k : ℕ with (h' ^ k) y = w
      have hsame : h'.SameCycle y w := hw
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsame
      -- Take minimal k : ℕ with (h' ^ k) y = w; wait: prove by strong induction on k that
      -- if (h' ^ k) y = w then h.SameCycle 0 w.succ!
      -- Even simpler: prove by induction on k : ℕ that h.SameCycle 0 ((h' ^ k) y).succ!
      have hall : ∀ r : ℕ, h.SameCycle 0 ((h' ^ r) y).succ := by
        intro r
        induction r with
        | zero =>
          simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
          exact (SameCycle.symm ⟨1, by simpa using hhy⟩)
        | succ r ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          by_cases heq : (h' ^ r) y = y
          · rw [heq]
            exact ⟨1, by simpa using hh0⟩
          · exact ih.trans ⟨1, by simpa using hhi _ heq⟩
      rw [← hk]
      exact hall k
  -- Helper: orb h 0 ⊆ insert 0 ((orb h' y).map (Fin.succEmb m)) because the RHS is h-invariant
  have hsup : orb h 0 ⊆ insert 0 ((orb h' y).map (Fin.succEmb m)) := by
    let S : Finset (Fin (m + 1)) := insert 0 ((orb h' y).map (Fin.succEmb m))
    have hS_fwd : ∀ x ∈ S, h x ∈ S := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb, mem_orb_iff] at hx ⊢
      rcases hx with rfl | ⟨w, hw, rfl⟩
      · right
        exact ⟨h' y, ⟨1, by simp⟩, hh0.symm⟩
      · by_cases hwy : w = y
        · left; subst hwy; exact hhy
        · right
          exact ⟨h' w, hw.trans ⟨1, by simp⟩, (hhi w hwy).symm⟩
    have hS_inv : ∀ x ∈ S, h⁻¹ x ∈ S := by
      intro x hx
      -- Since h maps finite set S injectively into S, it is surjective on S!
      have hcard : (S.image h).card = S.card :=
        Finset.card_image_of_injective S h.injective
      have himg : S.image h ⊆ S := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
        exact hS_fwd u hu
      have heq : S.image h = S := Finset.eq_of_subset_of_card_le himg (le_of_eq hcard.symm)
      rw [← heq] at hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      simpa using hu
    intro x hx
    rcases (mem_orb_iff h 0 x).mp hx with ⟨k, rfl⟩
    have hmem : ∀ r : ℤ, (h ^ r) 0 ∈ S := by
      intro r
      induction r using Int.induction_on with
      | zero => exact Finset.mem_insert_self _ _
      | succ r ih =>
        rw [perm_zpow_add_one]
        exact hS_fwd _ ih
      | pred r ih =>
        rw [perm_zpow_sub_one]
        exact hS_inv _ ih
    exact hmem k
  have horb0 : orb h 0 = insert 0 ((orb h' y).map (Fin.succEmb m)) :=
    Finset.Subset.antisymm hsup hsub
  refine ⟨horb0, ?_, hnot⟩
  intro i hi
  have hi0 : i.succ ∈ orb h 0 := by
    rw [horb0]
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, (mem_orb_iff _ _ _).mpr hi.symm, rfl⟩)
  rw [← horb0]
  exact orb_eq_of_sameCycle ((mem_orb_iff h 0 i.succ).mp hi0).symm

private lemma orbLen_splice {m : ℕ} (hm : 0 < m) (g' : Perm (Fin m)) :
    let h := (finRotate (m + 1))⁻¹ * insertZero g'
    let h' := (finRotate m)⁻¹ * g'
    let y := g'⁻¹ ⟨0, hm⟩
    let L := orbLen h' y
    orbLen h 0 = L + 1 ∧
    (∀ i : Fin m, orbLen h i.succ = if h'.SameCycle i y then L + 1 else orbLen h' i) := by
  intro h h' y L
  have heq : h = insertZero h' * Equiv.swap 0 y.succ := finRotate_inv_insertZero_eq_mul_swap hm g'
  obtain ⟨h0, hsame, hnot⟩ := orb_insertZero_mul_swap h' y
  rw [← heq] at h0 hsame hnot
  have h0not : (0 : Fin (m + 1)) ∉ (orb h' y).map (Fin.succEmb m) := by
    simp
  have hcardS : (insert (0 : Fin (m + 1)) ((orb h' y).map (Fin.succEmb m))).card = L + 1 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
    rfl
  refine ⟨by rw [orbLen, h0, hcardS], fun i => ?_⟩
  by_cases hi : h'.SameCycle i y
  · rw [if_pos hi, orbLen, hsame i hi, hcardS]
  · rw [if_neg hi, orbLen, hnot i hi, Finset.card_map, orbLen]

private lemma cyclesOfLength_splice {m : ℕ} (hm : 0 < m) (g' : Perm (Fin m)) (d : ℕ) (hd : 1 ≤ d) :
    let h := (finRotate (m + 1))⁻¹ * insertZero g'
    let h' := (finRotate m)⁻¹ * g'
    let L := orbLen h' (g'⁻¹ ⟨0, hm⟩)
    (d = L + 1 → cyclesOfLength h d = cyclesOfLength h' d + 1) ∧
    (d = L → cyclesOfLength h d + 1 = cyclesOfLength h' d) ∧
    (d ≠ L → d ≠ L + 1 → cyclesOfLength h d = cyclesOfLength h' d) := by
  intro h h' L
  set y : Fin m := g'⁻¹ ⟨0, hm⟩
  obtain ⟨h0, hsucc⟩ := orbLen_splice hm g'
  have hLpos : 1 ≤ L := orbLen_pos h' y
  have hsplit : (Finset.univ.filter (fun x : Fin (m + 1) => orbLen h x = d)).card =
      (if L + 1 = d then 1 else 0) +
        (Finset.univ.filter (fun i : Fin m => (if h'.SameCycle i y then L + 1 else orbLen h' i) = d)).card := by
    rw [Fin.univ_succ]
    change (Finset.filter (fun x : Fin (m + 1) => orbLen h x = d)
      (Finset.cons 0 (Finset.univ.map (Fin.succEmb m)) (by simp))).card = _
    rw [Finset.filter_cons, h0]
    have hmap : (Finset.univ.map (Fin.succEmb m)).filter (fun x => orbLen h x = d) =
        (Finset.univ.filter (fun i : Fin m => (if h'.SameCycle i y then L + 1 else orbLen h' i) = d)).map (Fin.succEmb m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_succEmb]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, by rwa [← hsucc i], rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, by rwa [hsucc i]⟩
    by_cases hLd : L + 1 = d
    · rw [if_pos hLd, if_pos hLd, Finset.card_cons, hmap, Finset.card_map, add_comm]
    · rw [if_neg hLd, if_neg hLd, zero_add, hmap, Finset.card_map]
  -- Partition Fin m into orb h' y and its complement
  have hmem_orb : ∀ i : Fin m, h'.SameCycle i y ↔ i ∈ orb h' y := fun i => by
    rw [mem_orb_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have horb_len : ∀ i ∈ orb h' y, orbLen h' i = L := fun i hi =>
    orbLen_eq_of_sameCycle ((mem_orb_iff h' y i).mp hi).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hdL1
    subst hdL1
    rw [card_filter_orbLen h (L + 1) (by omega)] at hsplit
    rw [if_pos rfl] at hsplit
    have hfilt : Finset.univ.filter (fun i : Fin m => (if h'.SameCycle i y then L + 1 else orbLen h' i) = L + 1) =
        orb h' y ∪ Finset.univ.filter (fun i : Fin m => orbLen h' i = L + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hi : h'.SameCycle i y
      · simp [hi, (hmem_orb i).mp hi]
      · simp [hi, mt (hmem_orb i).mpr hi]
    have hdisj : Disjoint (orb h' y) (Finset.univ.filter (fun i : Fin m => orbLen h' i = L + 1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := horb_len i hi1
      have h2 := (Finset.mem_filter.mp hi2).2
      omega
    rw [hfilt, Finset.card_union_of_disjoint hdisj, card_filter_orbLen h' (L + 1) (by omega)] at hsplit
    change (L + 1) * cyclesOfLength h (L + 1) = 1 + (L + (L + 1) * cyclesOfLength h' (L + 1)) at hsplit
    have hmul : (L + 1) * cyclesOfLength h (L + 1) = (L + 1) * (cyclesOfLength h' (L + 1) + 1) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < L + 1) hmul
  · intro hdL
    subst hdL
    rw [card_filter_orbLen h L (by omega)] at hsplit
    rw [if_neg (by omega : L + 1 ≠ L), zero_add] at hsplit
    have hfilt : Finset.univ.filter (fun i : Fin m => (if h'.SameCycle i y then L + 1 else orbLen h' i) = L) =
        Finset.univ.filter (fun i : Fin m => orbLen h' i = L) \ orb h' y := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hi : h'.SameCycle i y
      · simp [hi, (hmem_orb i).mp hi]
      · simp [hi, mt (hmem_orb i).mpr hi]
    have hsub : orb h' y ⊆ Finset.univ.filter (fun i : Fin m => orbLen h' i = L) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, horb_len i hi⟩
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_filter_orbLen h' L (by omega)] at hsplit
    change L * cyclesOfLength h L = L * cyclesOfLength h' L - L at hsplit
    have hle : L ≤ L * cyclesOfLength h' L := by
      have := Finset.card_le_card hsub
      rw [card_filter_orbLen h' L (by omega)] at this
      exact this
    have hmul : L * (cyclesOfLength h L + 1) = L * cyclesOfLength h' L := by
      rw [mul_add, mul_one, hsplit, Nat.sub_add_cancel hle]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) hmul
  · intro hneL hneL1
    rw [card_filter_orbLen h d hd] at hsplit
    rw [if_neg (fun h => hneL1 h.symm), zero_add] at hsplit
    have hfilt : Finset.univ.filter (fun i : Fin m => (if h'.SameCycle i y then L + 1 else orbLen h' i) = d) =
        Finset.univ.filter (fun i : Fin m => orbLen h' i = d) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : h'.SameCycle i y
      · have hlen := horb_len i ((hmem_orb i).mp hi)
        simp [hi, hlen, Ne.symm hneL, Ne.symm hneL1]
      · simp [hi]
    rw [hfilt, card_filter_orbLen h' d hd] at hsplit
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hsplit

private lemma cyclesOfLength_gt_eq_zero {m : ℕ} (g' : Perm (Fin m)) (d : ℕ) (hd : m < d) :
    cyclesOfLength g' d = 0 := by
  have hcard := card_filter_orbLen g' d (by omega)
  have hempty : Finset.univ.filter (fun x : Fin m => orbLen g' x = d) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := orbLen_le g' x
    omega
  rw [hempty, Finset.card_empty] at hcard
  have := (Nat.mul_eq_zero.mp hcard.symm)
  rcases this with h | h
  · omega
  · exact h

/-! ### Profile reduction helpers -/

private def redA {m : ℕ} (a : Fin (m + 1) → ℕ) : Fin m → ℕ :=
  fun i => if i.val = 0 then a 0 - 1 else a i.castSucc

private def redB {m : ℕ} (b : Fin (m + 1) → ℕ) (j : Fin m) : Fin m → ℕ :=
  fun i =>
    if i = j then b i.castSucc + 1
    else if i.castSucc = j.succ then b i.castSucc - 1
    else b i.castSucc

private lemma last_eq_zero_of_pos_lt {m : ℕ} {a : Fin (m + 1) → ℕ}
    (hprof : profileOfSize a) {k : Fin (m + 1)} (hk : k ≠ Fin.last m) (hpos : 0 < a k) :
    a (Fin.last m) = 0 := by
  by_contra hne
  have hge : 1 ≤ a (Fin.last m) := by omega
  have hsum : (k.val + 1) * a k + (m + 1) * a (Fin.last m) ≤
      ∑ i : Fin (m + 1), (i.val + 1) * a i := by
    have hsub : ({k, Fin.last m} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin (m + 1) => (i.val + 1) * a i) hsub
    rw [Finset.sum_pair hk] at hle
    simpa using hle
  rw [hprof] at hsum
  nlinarith

private lemma last_eq_one_of_pos {m : ℕ} {b : Fin (m + 1) → ℕ}
    (hprof : profileOfSize b) (hpos : 0 < b (Fin.last m)) :
    b (Fin.last m) = 1 := by
  have hle : (m + 1) * b (Fin.last m) ≤ ∑ i : Fin (m + 1), (i.val + 1) * b i := by
    have := Finset.single_le_sum (f := fun i : Fin (m + 1) => (i.val + 1) * b i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last m))
    simpa using this
  rw [hprof] at hle
  nlinarith

private lemma redA_props {m : ℕ} (hm : 0 < m) {a : Fin (m + 1) → ℕ}
    (hprof : profileOfSize a) (ha0 : 0 < a 0) :
    profileOfSize (redA a) ∧
    cycleTotal (redA a) + 1 = cycleTotal a ∧
    2 ≤ cycleTotal a ∧
    (∏ i : Fin (m + 1), (a i).factorial) = a 0 * (∏ i : Fin m, (redA a i).factorial) := by
  have h0ne : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hlast : a (Fin.last m) = 0 := last_eq_zero_of_pos_lt hprof h0ne ha0
  let i0 : Fin m := ⟨0, hm⟩
  have hi0_cast : i0.castSucc = 0 := by ext; rfl
  have hprof' : profileOfSize (redA a) := by
    unfold profileOfSize
    have h1 : (∑ i : Fin m, (i.val + 1) * redA a i) + 1 =
        ∑ i : Fin m, (i.val + 1) * a i.castSucc := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ (fun i : Fin m => (i.val + 1) * a i.castSucc) (Finset.mem_univ i0)]
      have herase : ∑ i ∈ Finset.univ.erase i0, (i.val + 1) * redA a i =
          ∑ i ∈ Finset.univ.erase i0, (i.val + 1) * a i.castSucc := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [redA, hne]
      rw [herase]
      simp [redA, i0, hi0_cast]
      omega
    have h2 : ∑ i : Fin (m + 1), (i.val + 1) * a i =
        (∑ i : Fin m, (i.val + 1) * a i.castSucc) + (m + 1) * a (Fin.last m) := by
      simpa using Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (i.val + 1) * a i)
    rw [hprof, hlast, mul_zero, add_zero] at h2
    omega
  have htot' : cycleTotal (redA a) + 1 = cycleTotal a := by
    unfold cycleTotal
    have h1 : (∑ i : Fin m, redA a i) + 1 = ∑ i : Fin m, a i.castSucc := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ (fun i : Fin m => a i.castSucc) (Finset.mem_univ i0)]
      have herase : ∑ i ∈ Finset.univ.erase i0, redA a i =
          ∑ i ∈ Finset.univ.erase i0, a i.castSucc := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [redA, hne]
      rw [herase]
      simp [redA, i0, hi0_cast]
      omega
    have h2 : ∑ i : Fin (m + 1), a i = (∑ i : Fin m, a i.castSucc) + a (Fin.last m) :=
      Fin.sum_univ_castSucc a
    rw [hlast, add_zero] at h2
    omega
  have hA2 : 2 ≤ cycleTotal a := by
    have hpos' : 1 ≤ cycleTotal (redA a) := by
      by_contra h0
      have hall0 : ∀ i : Fin m, redA a i = 0 := by
        intro i
        have hle := Finset.single_le_sum (f := redA a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        unfold cycleTotal at h0
        omega
      have hp0 : ∑ i : Fin m, (i.val + 1) * redA a i = 0 := by
        simp [hall0]
      rw [hprof'] at hp0
      omega
    omega
  have hprod : (∏ i : Fin (m + 1), (a i).factorial) =
      a 0 * (∏ i : Fin m, (redA a i).factorial) := by
    rw [Fin.prod_univ_castSucc, hlast, Nat.factorial_zero, mul_one]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ (fun i : Fin m => (redA a i).factorial) (Finset.mem_univ i0)]
    have herase : ∏ i ∈ Finset.univ.erase i0, (a i.castSucc).factorial =
        ∏ i ∈ Finset.univ.erase i0, (redA a i).factorial := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [redA, hne]
    rw [herase, ← mul_assoc]
    congr 1
    simp only [redA, i0, ↓reduceIte, hi0_cast]
    exact (Nat.mul_factorial_pred (by omega)).symm
  exact ⟨hprof', htot', hA2, hprod⟩

private lemma redB_props {m : ℕ} {b : Fin (m + 1) → ℕ}
    (hprof : profileOfSize b) (j : Fin m) (hbj : 0 < b j.succ) :
    profileOfSize (redB b j) ∧
    cycleTotal (redB b j) = cycleTotal b ∧
    redB b j j * (∏ i : Fin (m + 1), (b i).factorial) =
      b j.succ * (∏ i : Fin m, (redB b j i).factorial) := by
  have hjne : ∀ i : Fin m, i = j → i.castSucc ≠ j.succ := by
    rintro i rfl h
    have := congrArg Fin.val h
    simp at this
  have hredj : redB b j j = b j.castSucc + 1 := by simp [redB]
  by_cases hlastj : j.succ = Fin.last m
  · -- Case 1: j.succ = Fin.last m, so b (Fin.last m) = 1
    have hb1 : b (Fin.last m) = 1 := last_eq_one_of_pos hprof (hlastj ▸ hbj)
    have hno : ∀ i : Fin m, i.castSucc ≠ j.succ := by
      intro i h
      rw [hlastj] at h
      exact (Fin.castSucc_lt_last i).ne h
    have hprof' : profileOfSize (redB b j) := by
      unfold profileOfSize
      have h1 : ∑ i : Fin m, (i.val + 1) * redB b j i =
          (∑ i : Fin m, (i.val + 1) * b i.castSucc) + (j.val + 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun i : Fin m => (i.val + 1) * b i.castSucc) (Finset.mem_univ j)]
        have herase : ∑ i ∈ Finset.univ.erase j, (i.val + 1) * redB b j i =
            ∑ i ∈ Finset.univ.erase j, (i.val + 1) * b i.castSucc := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp [redB, (Finset.mem_erase.mp hi).1, hno i]
        rw [herase, hredj]
        ring
      have h2 : ∑ i : Fin (m + 1), (i.val + 1) * b i =
          (∑ i : Fin m, (i.val + 1) * b i.castSucc) + (m + 1) * b (Fin.last m) := by
        simpa using Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (i.val + 1) * b i)
      have hjval : j.val + 1 = m := by
        have := congrArg Fin.val hlastj
        simpa using this
      rw [hprof, hb1, mul_one] at h2
      omega
    have htot' : cycleTotal (redB b j) = cycleTotal b := by
      unfold cycleTotal
      have h1 : ∑ i : Fin m, redB b j i = (∑ i : Fin m, b i.castSucc) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun i : Fin m => b i.castSucc) (Finset.mem_univ j)]
        have herase : ∑ i ∈ Finset.univ.erase j, redB b j i =
            ∑ i ∈ Finset.univ.erase j, b i.castSucc := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp [redB, (Finset.mem_erase.mp hi).1, hno i]
        rw [herase, hredj]
        ring
      have h2 : ∑ i : Fin (m + 1), b i = (∑ i : Fin m, b i.castSucc) + b (Fin.last m) :=
        Fin.sum_univ_castSucc b
      rw [hb1] at h2
      omega
    have hprod : redB b j j * (∏ i : Fin (m + 1), (b i).factorial) =
        b j.succ * (∏ i : Fin m, (redB b j i).factorial) := by
      rw [Fin.prod_univ_castSucc, hlastj, hb1, Nat.factorial_one, mul_one, one_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ (fun i : Fin m => (redB b j i).factorial) (Finset.mem_univ j)]
      have herase : ∏ i ∈ Finset.univ.erase j, (b i.castSucc).factorial =
          ∏ i ∈ Finset.univ.erase j, (redB b j i).factorial := by
        refine Finset.prod_congr rfl (fun i hi => ?_)
        simp [redB, (Finset.mem_erase.mp hi).1, hno i]
      rw [herase, ← mul_assoc]
      congr 1
      rw [hredj, Nat.factorial_succ]
    exact ⟨hprof', htot', hprod⟩
  · -- Case 2: j.succ ≠ Fin.last m, so j.succ = k.castSucc for k : Fin m, and b (Fin.last m) = 0
    have hlast0 : b (Fin.last m) = 0 := last_eq_zero_of_pos_lt hprof hlastj hbj
    have hjlt : j.val + 1 < m := by
      have hle := j.isLt
      have hne : j.val + 1 ≠ m := fun h => hlastj (Fin.ext (by simpa using h))
      omega
    let k : Fin m := ⟨j.val + 1, hjlt⟩
    have hk_cast : k.castSucc = j.succ := by ext; simp [k]
    have hkj : k ≠ j := by
      intro h
      have := congrArg Fin.val h
      simp [k] at this
    have hredk : redB b j k = b j.succ - 1 := by
      simp [redB, hkj, hk_cast]
    have hother : ∀ i : Fin m, i ≠ j → i ≠ k → redB b j i = b i.castSucc := by
      intro i hij hik
      have hcast : i.castSucc ≠ j.succ := by
        intro h
        apply hik
        exact Fin.castSucc_injective _ (h.trans hk_cast.symm)
      simp [redB, hij, hcast]
    have hpair : ({j, k} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hprof' : profileOfSize (redB b j) := by
      unfold profileOfSize
      have hsum_split : ∀ f : Fin m → ℕ,
          ∑ i : Fin m, f i = f j + f k + ∑ i ∈ Finset.univ \ {j, k}, f i := by
        intro f
        rw [← Finset.sum_sdiff hpair, Finset.sum_pair hkj.symm]
        ring
      rw [hsum_split (fun i => (i.val + 1) * redB b j i)]
      have hrest : ∑ i ∈ Finset.univ \ {j, k}, (i.val + 1) * redB b j i =
          ∑ i ∈ Finset.univ \ {j, k}, (i.val + 1) * b i.castSucc := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hother i hi.2.1 hi.2.2]
      rw [hrest, hredj, hredk]
      have hfull := hsum_split (fun i => (i.val + 1) * b i.castSucc)
      have h2 : ∑ i : Fin (m + 1), (i.val + 1) * b i =
          (∑ i : Fin m, (i.val + 1) * b i.castSucc) + (m + 1) * b (Fin.last m) := by
        simpa using Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (i.val + 1) * b i)
      rw [hprof, hlast0, mul_zero, add_zero, hfull, hk_cast] at h2
      have hkval : k.val = j.val + 1 := rfl
      rw [hkval] at h2 ⊢
      have hsub_mul : (j.val + 1 + 1) * (b j.succ - 1) + (j.val + 1 + 1) = (j.val + 1 + 1) * b j.succ := by
        have := Nat.mul_sub_left_distrib (j.val + 1 + 1) (b j.succ) 1
        rw [mul_one] at this
        have hle : j.val + 1 + 1 ≤ (j.val + 1 + 1) * b j.succ := by nlinarith
        omega
      have hadd_mul : (j.val + 1) * (b j.castSucc + 1) = (j.val + 1) * b j.castSucc + (j.val + 1) := by ring
      omega
    have htot' : cycleTotal (redB b j) = cycleTotal b := by
      unfold cycleTotal
      have hsum_split : ∀ f : Fin m → ℕ,
          ∑ i : Fin m, f i = f j + f k + ∑ i ∈ Finset.univ \ {j, k}, f i := by
        intro f
        rw [← Finset.sum_sdiff hpair, Finset.sum_pair hkj.symm]
        ring
      rw [hsum_split (redB b j)]
      have hrest : ∑ i ∈ Finset.univ \ {j, k}, redB b j i =
          ∑ i ∈ Finset.univ \ {j, k}, b i.castSucc := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hother i hi.2.1 hi.2.2]
      rw [hrest, hredj, hredk]
      have hfull := hsum_split (fun i => b i.castSucc)
      have h2 : ∑ i : Fin (m + 1), b i = (∑ i : Fin m, b i.castSucc) + b (Fin.last m) :=
        Fin.sum_univ_castSucc b
      rw [hlast0, add_zero, hfull, hk_cast] at h2
      omega
    have hprod : redB b j j * (∏ i : Fin (m + 1), (b i).factorial) =
        b j.succ * (∏ i : Fin m, (redB b j i).factorial) := by
      rw [Fin.prod_univ_castSucc, hlast0, Nat.factorial_zero, mul_one]
      have hprod_split : ∀ f : Fin m → ℕ,
          ∏ i : Fin m, f i = f j * f k * ∏ i ∈ Finset.univ \ {j, k}, f i := by
        intro f
        rw [← Finset.prod_sdiff hpair, Finset.prod_pair hkj.symm]
        ring
      rw [hprod_split (fun i => (b i.castSucc).factorial),
          hprod_split (fun i => (redB b j i).factorial)]
      have hrest : ∏ i ∈ Finset.univ \ {j, k}, (b i.castSucc).factorial =
          ∏ i ∈ Finset.univ \ {j, k}, (redB b j i).factorial := by
        refine Finset.prod_congr rfl (fun i hi => ?_)
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hother i hi.2.1 hi.2.2]
      rw [hrest, hredj, hredk, hk_cast]
      have hfj : (b j.castSucc + 1) * (b j.castSucc).factorial = (b j.castSucc + 1).factorial :=
        (Nat.factorial_succ _).symm
      have hfk : b j.succ * (b j.succ - 1).factorial = (b j.succ).factorial :=
        Nat.mul_factorial_pred (by omega)
      calc (b j.castSucc + 1) * ((b j.castSucc).factorial * (b j.succ).factorial *
              ∏ i ∈ Finset.univ \ {j, k}, (redB b j i).factorial)
          = ((b j.castSucc + 1) * (b j.castSucc).factorial) * (b j.succ).factorial *
              ∏ i ∈ Finset.univ \ {j, k}, (redB b j i).factorial := by ring
        _ = (b j.castSucc + 1).factorial * (b j.succ * (b j.succ - 1).factorial) *
              ∏ i ∈ Finset.univ \ {j, k}, (redB b j i).factorial := by rw [hfj, ← hfk]
        _ = b j.succ * ((b j.castSucc + 1).factorial * (b j.succ - 1).factorial *
              ∏ i ∈ Finset.univ \ {j, k}, (redB b j i).factorial) := by ring
    exact ⟨hprof', htot', hprod⟩

/-! ### Fiber bijection between `validFinset a b` (with `g 0 = 0`) and `validFinset (redA a) (redB b j)` -/

private lemma card_fiber_bijection {m : ℕ} (hm : 0 < m)
    {a b : Fin (m + 1) → ℕ}
    (hpa : profileOfSize a) (hpb : profileOfSize b) (htot : cycleTotal a + cycleTotal b = m + 2)
    (ha0 : 0 < a 0) (j : Fin m) :
    let z : Fin m := ⟨m - 1, by omega⟩
    let S_j := ((validFinset a b).filter (fun g => g 0 = 0)).filter
      (fun g => ∃ g' : Perm (Fin m), insertZero g' = g ∧ orbLen ((finRotate m)⁻¹ * g') z = j.val + 1)
    if hbj : 0 < b j.succ then
      S_j.card = ((validFinset (redA a) (redB b j)).filter
        (fun g' => orbLen ((finRotate m)⁻¹ * g') z = j.val + 1)).card
    else
      S_j.card = 0 := by
  intro z S_j
  have hz_eq : ∀ g' : Perm (Fin m),
      orbLen ((finRotate m)⁻¹ * g') z = orbLen ((finRotate m)⁻¹ * g') (g'⁻¹ ⟨0, hm⟩) := by
    intro g'
    apply orbLen_eq_of_sameCycle
    refine ⟨-1, ?_⟩
    have hy : ((finRotate m)⁻¹ * g') (g'⁻¹ ⟨0, hm⟩) = z := by
      simp only [Equiv.Perm.mul_apply, perm_apply_inv]
      ext
      exact finRotate_inv_apply_zero m hm
    rw [zpow_neg_one]
    exact Equiv.Perm.inv_eq_iff_eq.mpr hy.symm
  have ha_props := redA_props hm hpa ha0
  have h0ne : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have ha_last : a (Fin.last m) = 0 := last_eq_zero_of_pos_lt hpa h0ne ha0
  split_ifs with hbj
  · have hb_props := redB_props hpb j hbj
    refine Finset.card_bij (fun g hg => Classical.choose (Finset.mem_filter.mp hg).2) ?_ ?_ ?_
    · intro g hg
      have hspec := Classical.choose_spec (Finset.mem_filter.mp hg).2
      set g' := Classical.choose (Finset.mem_filter.mp hg).2
      rcases hspec with ⟨hg'eq, horbz⟩
      have hmemV := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
      rcases (Finset.mem_filter.mp hmemV).2 with ⟨ha, hb, _⟩
      simp only [Finset.mem_filter, validFinset, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, by omega⟩, horbz⟩
      · intro i
        have hci := cyclesOfLength_insertZero g' (i.val + 1) (by omega)
        rw [hg'eq] at hci
        have hai := ha i.castSucc
        simp only [Fin.val_castSucc] at hai
        rw [hai] at hci
        by_cases hi0 : i.val = 0
        · have hi0' : i.castSucc = 0 := by ext; exact hi0
          simp [redA, hi0] at hci ⊢
          rw [hi0'] at hci
          omega
        · have hne1 : i.val + 1 ≠ 1 := by omega
          simp [redA, hi0] at hci ⊢
          exact hci.symm
      · intro i
        have hL : orbLen ((finRotate m)⁻¹ * g') (g'⁻¹ ⟨0, hm⟩) = j.val + 1 := by
          rw [← hz_eq g', horbz]
        obtain ⟨hs1, hs2, hs3⟩ := cyclesOfLength_splice hm g' (i.val + 1) (by omega)
        rw [hg'eq, hL] at hs1 hs2 hs3
        have hbi := hb i.castSucc
        simp only [Fin.val_castSucc] at hbi
        by_cases hij : i = j
        · subst hij
          simp only [redB, ↓reduceIte]
          have := hs2 rfl
          rw [hbi] at this
          omega
        · by_cases hcast : i.castSucc = j.succ
          · simp only [redB, hij, hcast, ↓reduceIte]
            have hval : i.val + 1 = j.val + 1 + 1 := by
              have := congrArg Fin.val hcast; simpa using this
            have := hs1 hval
            rw [hbi] at this
            rw [hcast] at this
            omega
          · simp only [redB, hij, hcast, ↓reduceIte]
            have hne1 : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
            have hne2 : i.val + 1 ≠ j.val + 1 + 1 := fun h => hcast (Fin.ext (by simpa using h))
            have := hs3 hne1 hne2
            rw [hbi] at this
            exact this.symm
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1 := (Classical.choose_spec (Finset.mem_filter.mp hg₁).2).1
      have h2 := (Classical.choose_spec (Finset.mem_filter.mp hg₂).2).1
      rw [← h1, ← h2, heq]
    · intro g' hg'
      simp only [Finset.mem_filter, validFinset, Finset.mem_univ, true_and] at hg'
      rcases hg' with ⟨⟨ha', hb', _⟩, horbz⟩
      have hL : orbLen ((finRotate m)⁻¹ * g') (g'⁻¹ ⟨0, hm⟩) = j.val + 1 := by
        rw [← hz_eq g', horbz]
      have hg_mem : insertZero g' ∈ S_j := by
        simp only [S_j, Finset.mem_filter, validFinset, Finset.mem_univ, true_and]
        refine ⟨⟨⟨?_, ?_, htot⟩, insertZero_zero g'⟩, ⟨g', rfl, horbz⟩⟩
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · simp only [Fin.val_last]
            rw [cyclesOfLength_insertZero g' (m + 1) (by omega), if_neg (by omega),
              cyclesOfLength_gt_eq_zero g' (m + 1) (by omega), ha_last]
          · intro i
            simp only [Fin.val_castSucc]
            rw [cyclesOfLength_insertZero g' (i.val + 1) (by omega)]
            have hai' := ha' i
            by_cases hi0 : i.val = 0
            · have hi0' : i.castSucc = 0 := by ext; exact hi0
              simp only [hi0, zero_add, ↓reduceIte]
              simp only [redA, hi0, ↓reduceIte] at hai'
              rw [hi0', hai']
              omega
            · have hne1 : i.val + 1 ≠ 1 := by omega
              simp only [hne1, ↓reduceIte]
              simp only [redA, hi0, ↓reduceIte] at hai'
              exact hai'
        · intro k
          obtain ⟨hs1, hs2, hs3⟩ := cyclesOfLength_splice hm g' (k.val + 1) (by omega)
          rw [hL] at hs1 hs2 hs3
          by_cases hk1 : k = j.castSucc
          · subst hk1
            have hval : j.castSucc.val + 1 = j.val + 1 := by simp
            have h2 := hs2 hval
            have hbj' := hb' j
            simp only [redB, ↓reduceIte] at hbj'
            rw [hval] at h2 ⊢
            rw [hbj'] at h2
            omega
          · by_cases hk2 : k = j.succ
            · subst hk2
              have hval : j.succ.val + 1 = j.val + 1 + 1 := by simp
              have h1 := hs1 hval
              by_cases hlastj : j.succ = Fin.last m
              · have hm1 : j.val + 1 + 1 = m + 1 := by
                  have := congrArg Fin.val hlastj; simpa using this
                have hzero := cyclesOfLength_gt_eq_zero ((finRotate m)⁻¹ * g') (m + 1) (by omega)
                rw [hval, hm1] at h1 ⊢
                rw [hzero] at h1
                rw [h1, hlastj, last_eq_one_of_pos hpb (hlastj ▸ hbj)]
              · have hjlt : j.val + 1 < m := by
                  have := j.isLt
                  have hne : j.val + 1 ≠ m := fun h => hlastj (Fin.ext (by simpa using h))
                  omega
                let idx : Fin m := ⟨j.val + 1, hjlt⟩
                have hidx_cast : idx.castSucc = j.succ := by ext; simp [idx]
                have hidx_ne : idx ≠ j := by intro h; have := congrArg Fin.val h; simp [idx] at this
                have hbidx := hb' idx
                simp only [redB, hidx_ne, hidx_cast, ↓reduceIte] at hbidx
                have hidx_val : idx.val + 1 = j.val + 1 + 1 := rfl
                rw [hidx_val] at hbidx
                rw [hval] at h1 ⊢
                rw [hbidx] at h1
                omega
            · have hne1 : k.val + 1 ≠ j.val + 1 := fun h => hk1 (Fin.ext (by simpa using h))
              have hne2 : k.val + 1 ≠ j.val + 1 + 1 := fun h => hk2 (Fin.ext (by simpa using h))
              have h3 := hs3 hne1 hne2
              refine Fin.lastCases ?_ ?_ k hk1 hk2 h3
              · intro _ hk2' h3'
                simp only [Fin.val_last] at h3' ⊢
                rw [h3', cyclesOfLength_gt_eq_zero _ (m + 1) (by omega)]
                have hlastj : j.succ ≠ Fin.last m := fun h => hk2' h.symm
                exact (last_eq_zero_of_pos_lt hpb hlastj hbj).symm
              · intro i hk1' hk2' h3'
                simp only [Fin.val_castSucc] at h3' ⊢
                have hij : i ≠ j := fun h => hk1' (by rw [h])
                have hcast : i.castSucc ≠ j.succ := hk2'
                have hbi' := hb' i
                simp only [redB, hij, hcast, ↓reduceIte] at hbi'
                rw [h3', hbi']
      refine ⟨insertZero g', hg_mem, ?_⟩
      have hspec := (Classical.choose_spec (Finset.mem_filter.mp hg_mem).2).1
      exact insertZero_injective hspec
  · -- Case b j.succ = 0: S_j is empty!
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro g hg
    rcases (Finset.mem_filter.mp hg).2 with ⟨g', hg'eq, horbz⟩
    have hmemV := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
    have hbj_eq := (Finset.mem_filter.mp hmemV).2.2.1 j.succ
    have hL : orbLen ((finRotate m)⁻¹ * g') (g'⁻¹ ⟨0, hm⟩) = j.val + 1 := by
      rw [← hz_eq g', horbz]
    obtain ⟨hs1, _, _⟩ := cyclesOfLength_splice hm g' (j.val + 2) (by omega)
    rw [hg'eq, hL] at hs1
    have h1 := hs1 rfl
    simp only [Fin.val_succ] at hbj_eq
    rw [hbj_eq] at h1
    omega

/-! ### Main induction -/

private lemma main_pos : ∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → ℕ),
    profileOfSize a → profileOfSize b → cycleTotal a + cycleTotal b = n + 1 →
      jointCount a b * (∏ i : Fin n, (a i).factorial * (b i).factorial) =
        n * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ a b hpa hpb htot
      -- Base case n = 1
      have ha0 : a 0 = 1 := by
        unfold profileOfSize at hpa
        simpa using hpa
      have hb0 : b 0 = 1 := by
        unfold profileOfSize at hpb
        simpa using hpb
      have hA : cycleTotal a = 1 := by unfold cycleTotal; simpa using ha0
      have hB : cycleTotal b = 1 := by unfold cycleTotal; simpa using hb0
      rw [jointCount_eq_card_validFinset]
      have hV : validFinset a b = {1} := by
        ext g
        have hg1 : g = 1 := by ext x; simp [Fin.eq_zero]
        subst hg1
        simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          iff_true]
        refine ⟨?_, ?_, htot⟩
        · intro i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp [cyclesOfLength, ha0]
        · intro i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          have hrot : (finRotate 1)⁻¹ * (1 : Perm (Fin 1)) = 1 := by ext x; simp [Fin.eq_zero]
          rw [hrot]
          simp [cyclesOfLength, hb0]
      rw [hV, Finset.card_singleton, hA, hB]
      simp [ha0, hb0]
    | succ r =>
      set m : ℕ := r + 1
      intro _ a b hpa hpb htot
      have hm : 0 < m := by omega
      -- Core proof assuming 0 < a 0
      have hcore : ∀ (a b : Fin (m + 1) → ℕ),
          profileOfSize a → profileOfSize b → cycleTotal a + cycleTotal b = m + 2 →
          0 < a 0 →
          jointCount a b * (∏ i : Fin (m + 1), (a i).factorial * (b i).factorial) =
            (m + 1) * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial := by
        intro a b hpa hpb htot ha0
        rw [jointCount_eq_card_validFinset]
        set P := ∏ i : Fin (m + 1), (a i).factorial * (b i).factorial
        set A := cycleTotal a
        set B := cycleTotal b
        obtain ⟨hpa', htotA, hA2, hprodA⟩ := redA_props hm hpa ha0
        have hP_split : P = (∏ i : Fin (m + 1), (a i).factorial) *
            (∏ i : Fin (m + 1), (b i).factorial) := Finset.prod_mul_distrib
        -- Multiply both sides by m * a 0 > 0
        apply Nat.eq_of_mul_eq_mul_left (show 0 < m * a 0 by positivity)
        have hfix := card_validFinset_fix_zero (by omega : 0 < m + 1) a b
        change a 0 * (validFinset a b).card =
          (m + 1) * ((validFinset a b).filter (fun g => g 0 = 0)).card at hfix
        let z : Fin m := ⟨m - 1, by omega⟩
        let F0 := (validFinset a b).filter (fun g => g 0 = 0)
        let S_j : Fin m → Finset (Perm (Fin (m + 1))) := fun j =>
          F0.filter (fun g => ∃ g' : Perm (Fin m), insertZero g' = g ∧
            orbLen ((finRotate m)⁻¹ * g') z = j.val + 1)
        -- Partition F0 by j : Fin m
        have hpart : F0 = Finset.univ.biUnion S_j := by
          ext g
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_j, Finset.mem_filter]
          constructor
          · intro hg
            have h0 : g 0 = 0 := (Finset.mem_filter.mp hg).2
            obtain ⟨g', hg'⟩ := exists_insertZero_of_fix_zero g h0
            have hpos := orbLen_pos ((finRotate m)⁻¹ * g') z
            have hle := orbLen_le ((finRotate m)⁻¹ * g') z
            refine ⟨⟨orbLen ((finRotate m)⁻¹ * g') z - 1, by omega⟩, hg, g', hg', by dsimp; omega⟩
          · rintro ⟨_, hg, _⟩
            exact hg
        have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S_j := by
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro g hg₁ hg₂
          rcases (Finset.mem_filter.mp hg₁).2 with ⟨g₁, heq₁, hlen₁⟩
          rcases (Finset.mem_filter.mp hg₂).2 with ⟨g₂, heq₂, hlen₂⟩
          have hg12 : g₁ = g₂ := insertZero_injective (heq₁.trans heq₂.symm)
          subst hg12
          apply hne
          ext
          omega
        have hF0_card : F0.card = ∑ j : Fin m, (S_j j).card := by
          rw [hpart, Finset.card_biUnion hdisj]
        -- Evaluate each term m * (S_j j).card * P
        have hterm : ∀ j : Fin m,
            m * (S_j j).card * P =
              m * a 0 * ((j.val + 1) * b j.succ) * (A - 2).factorial * (B - 1).factorial := by
          intro j
          have hfib := card_fiber_bijection hm hpa hpb htot ha0 j
          change (if hbj : 0 < b j.succ then
            (S_j j).card = ((validFinset (redA a) (redB b j)).filter
              (fun g' => orbLen ((finRotate m)⁻¹ * g') z = j.val + 1)).card
            else (S_j j).card = 0) at hfib
          by_cases hbj : 0 < b j.succ
          · rw [dif_pos hbj] at hfib
            obtain ⟨hpb', htotB, hprodB⟩ := redB_props hpb j hbj
            have horb := card_validFinset_orbLen_at hm (redA a) (redB b j) j z
            have hih := ih hm (redA a) (redB b j) hpa' hpb' (by omega)
            rw [jointCount_eq_card_validFinset] at hih
            have hA' : cycleTotal (redA a) - 1 = A - 2 := by omega
            have hB' : cycleTotal (redB b j) - 1 = B - 1 := by omega
            rw [hA', hB'] at hih
            set P' := ∏ i : Fin m, (redA a i).factorial * (redB b j i).factorial
            have hP'_split : P' = (∏ i : Fin m, (redA a i).factorial) *
                (∏ i : Fin m, (redB b j i).factorial) := Finset.prod_mul_distrib
            have hP_rel : redB b j j * P = a 0 * b j.succ * P' := by
              rw [hP_split, hP'_split, hprodA]
              calc redB b j j * (a 0 * (∏ i : Fin m, (redA a i).factorial) *
                      ∏ i : Fin (m + 1), (b i).factorial)
                  = a 0 * (∏ i : Fin m, (redA a i).factorial) *
                      (redB b j j * ∏ i : Fin (m + 1), (b i).factorial) := by ring
                _ = a 0 * (∏ i : Fin m, (redA a i).factorial) *
                      (b j.succ * ∏ i : Fin m, (redB b j i).factorial) := by rw [hprodB]
                _ = a 0 * b j.succ *
                      ((∏ i : Fin m, (redA a i).factorial) *
                        ∏ i : Fin m, (redB b j i).factorial) := by ring
            calc m * (S_j j).card * P
                = (m * ((validFinset (redA a) (redB b j)).filter
                    (fun g' => orbLen ((finRotate m)⁻¹ * g') z = j.val + 1)).card) * P := by rw [hfib]
              _ = ((j.val + 1) * redB b j j * (validFinset (redA a) (redB b j)).card) * P := by
                  rw [← horb]
              _ = (j.val + 1) * (validFinset (redA a) (redB b j)).card * (redB b j j * P) := by ring
              _ = (j.val + 1) * (validFinset (redA a) (redB b j)).card * (a 0 * b j.succ * P') := by
                  rw [hP_rel]
              _ = a 0 * ((j.val + 1) * b j.succ) *
                    ((validFinset (redA a) (redB b j)).card * P') := by ring
              _ = a 0 * ((j.val + 1) * b j.succ) *
                    (m * (A - 2).factorial * (B - 1).factorial) := by rw [hih]
              _ = m * a 0 * ((j.val + 1) * b j.succ) * (A - 2).factorial * (B - 1).factorial := by ring
          · rw [dif_neg hbj] at hfib
            have hb0 : b j.succ = 0 := by omega
            simp [hfib, hb0]
        -- Sum identity: ∑ j : Fin m, (j.val + 1) * b j.succ = A - 1
        have hsum_b : ∑ j : Fin m, (j.val + 1) * b j.succ = A - 1 := by
          have h1 : ∑ i : Fin (m + 1), (i.val + 1) * b i =
              (∑ i : Fin (m + 1), i.val * b i) + ∑ i : Fin (m + 1), b i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => by ring)
          have h2 : ∑ i : Fin (m + 1), i.val * b i = ∑ j : Fin m, (j.val + 1) * b j.succ := by
            rw [Fin.sum_univ_succ]
            simp
          have hprof_b : ∑ i : Fin (m + 1), (i.val + 1) * b i = m + 1 := hpb
          rw [hprof_b] at h1
          change m + 1 = (∑ i : Fin (m + 1), i.val * b i) + B at h1
          omega
        have hfacA : (A - 1) * (A - 2).factorial = (A - 1).factorial := by
          have hsub : A - 2 = (A - 1) - 1 := by omega
          rw [hsub]
          exact Nat.mul_factorial_pred (by omega)
        calc m * a 0 * ((validFinset a b).card * P)
            = m * (a 0 * (validFinset a b).card) * P := by ring
          _ = m * ((m + 1) * F0.card) * P := by rw [hfix]
          _ = (m + 1) * (m * (∑ j : Fin m, (S_j j).card) * P) := by rw [hF0_card]; ring
          _ = (m + 1) * ∑ j : Fin m, m * (S_j j).card * P := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = (m + 1) * ∑ j : Fin m,
                m * a 0 * ((j.val + 1) * b j.succ) * (A - 2).factorial * (B - 1).factorial := by
              congr 1
              exact Finset.sum_congr rfl (fun j _ => hterm j)
          _ = m * a 0 * ((m + 1) * ((∑ j : Fin m, (j.val + 1) * b j.succ) * (A - 2).factorial) *
                (B - 1).factorial) := by
              have hpull : ∑ j : Fin m,
                  m * a 0 * ((j.val + 1) * b j.succ) * (A - 2).factorial * (B - 1).factorial =
                  (∑ j : Fin m, (j.val + 1) * b j.succ) *
                    (m * a 0 * (A - 2).factorial * (B - 1).factorial) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun j _ => by ring)
              rw [hpull]
              ring
          _ = m * a 0 * ((m + 1) * (A - 1).factorial * (B - 1).factorial) := by
              rw [hsum_b, hfacA]
      by_cases ha0 : 0 < a 0
      · exact hcore a b hpa hpb htot ha0
      · -- If a 0 = 0, then 0 < b 0, so swap a and b using jointCount_comm
        have ha0' : a 0 = 0 := by omega
        have h2A : 2 * cycleTotal a ≤ m + 1 := by
          have hle : ∑ i : Fin (m + 1), 2 * a i ≤ ∑ i : Fin (m + 1), (i.val + 1) * a i := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            by_cases hi : i = 0
            · subst hi; simp [ha0']
            · have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
              nlinarith
          rw [← Finset.mul_sum, hpa] at hle
          exact hle
        have hb0 : 0 < b 0 := by
          by_contra hb0_neg
          have hb0' : b 0 = 0 := by omega
          have h2B : 2 * cycleTotal b ≤ m + 1 := by
            have hle : ∑ i : Fin (m + 1), 2 * b i ≤ ∑ i : Fin (m + 1), (i.val + 1) * b i := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              by_cases hi : i = 0
              · subst hi; simp [hb0']
              · have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
                nlinarith
            rw [← Finset.mul_sum, hpb] at hle
            exact hle
          omega
        have hswapped := hcore b a hpb hpa (by omega) hb0
        rw [jointCount_comm b a] at hswapped
        have hprod_comm : (∏ i : Fin (m + 1), (b i).factorial * (a i).factorial) =
            ∏ i : Fin (m + 1), (a i).factorial * (b i).factorial :=
          Finset.prod_congr rfl (fun i _ => mul_comm _ _)
        rw [hprod_comm] at hswapped
        calc jointCount a b * ∏ i : Fin (m + 1), (a i).factorial * (b i).factorial
            = (m + 1) * (cycleTotal b - 1).factorial * (cycleTotal a - 1).factorial := hswapped
          _ = (m + 1) * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial := by ring

end OMA.P_mo_378236

theorem OMA.solution : type_of% @OMA.S_mo_378236.main := by
  intro n hn a b
  exact ⟨OMA.P_mo_378236.main_pos n hn a b, OMA.P_mo_378236.jointCount_zero_of_not_valid a b⟩
