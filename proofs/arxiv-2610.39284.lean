import OMAStatements.S_arxiv_2610_39284
import Mathlib

namespace OMA.S_arxiv_2610_39284

/-- The subring of integers inside the rationals. -/
def Zs : Subring ℚ := (Int.castRingHom ℚ).range

lemma mem_Zs {x : ℚ} : x ∈ Zs ↔ ∃ n : ℤ, x = n := by
  unfold Zs
  rw [RingHom.mem_range]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using hn.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using hn.symm⟩

/-- Value of `y` at the `k`-th root (1-based) of block `j`, and `0` when out of range. -/
def E {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) (j : Fin s) (k : ℕ) : ℚ :=
  ∑ p : RootIdx m, if p.1 = j ∧ p.2.val + 1 = k then y p else 0

lemma E_zero {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) (j : Fin s) : E m y j 0 = 0 := by
  unfold E
  apply Finset.sum_eq_zero
  intro p _
  rw [if_neg]
  rintro ⟨_, h⟩
  omega

lemma E_succ {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) (j : Fin s) (i : ℕ)
    (hi : i < 2 * m j - 1) : E m y j (i + 1) = y ⟨j, ⟨i, hi⟩⟩ := by
  unfold E
  rw [Finset.sum_eq_single (⟨j, ⟨i, hi⟩⟩ : RootIdx m)]
  · simp
  · rintro ⟨j', i'⟩ _ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1
    apply hne
    have : i' = ⟨i, hi⟩ := Fin.ext (by simpa using h2)
    rw [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma E_big {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) (j : Fin s) (k : ℕ)
    (hk : 2 * m j ≤ k) : E m y j k = 0 := by
  unfold E
  apply Finset.sum_eq_zero
  rintro ⟨j', i'⟩ _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  dsimp only at h1 h2
  subst h1
  have := i'.isLt
  omega

lemma gram_eq {s : ℕ} (m : Fin s → ℕ) (p : RootIdx m) (j : Fin s) (i : Fin (2 * m j - 1)) :
    gram m p ⟨j, i⟩ = (if p.1 = j ∧ p.2.val + 1 = i.val + 1 then (-2 : ℚ) else 0)
      + (if p.1 = j ∧ p.2.val + 1 = i.val then 1 else 0)
      + (if p.1 = j ∧ p.2.val + 1 = i.val + 2 then 1 else 0) := by
  obtain ⟨j', i'⟩ := p
  unfold gram
  by_cases hj : j' = j
  · subst hj
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have hne : ¬ ((⟨j', i'⟩ : RootIdx m) = ⟨j, i⟩) := fun h => hj (congrArg Sigma.fst h)
    simp [hne, hj]

lemma form_simpleRoot {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) (j : Fin s)
    (i : Fin (2 * m j - 1)) :
    form m y (simpleRoot m ⟨j, i⟩)
      = -2 * E m y j (i.val + 1) + E m y j i.val + E m y j (i.val + 2) := by
  unfold form simpleRoot
  rw [Matrix.toLinearMap₂'_apply', Matrix.mulVec_single_one]
  unfold E
  simp only [dotProduct, Matrix.col_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [gram_eq]
  split_ifs <;> ring

lemma mem_dual_iff {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) :
    y ∈ dualLattice m ↔ ∀ q, form m y (simpleRoot m q) ∈ Zs := by
  constructor
  · intro hy q
    rw [mem_Zs]
    exact hy _ (AddSubgroup.subset_closure (Set.mem_range_self q))
  · intro h
    show ∀ r ∈ rootLattice m, ∃ n : ℤ, form m y r = n
    intro r hr
    unfold rootLattice at hr
    induction hr using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact mem_Zs.mp (h q)
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨x + z, by rw [map_add, hx, hz]; push_cast; ring⟩
    | neg a _ ha =>
      obtain ⟨x, hx⟩ := ha
      exact ⟨-x, by rw [map_neg, hx]; push_cast; ring⟩

lemma mem_root_iff {s : ℕ} (m : Fin s → ℕ) (r : RootIdx m → ℚ) :
    r ∈ rootLattice m ↔ ∀ p, r p ∈ Zs := by
  constructor
  · intro hr
    unfold rootLattice at hr
    induction hr using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      intro p
      unfold simpleRoot
      rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | zero =>
      intro p
      exact zero_mem _
    | add a b _ _ ha hb =>
      intro p
      exact add_mem (ha p) (hb p)
    | neg a _ ha =>
      intro p
      exact neg_mem (ha p)
  · intro h
    have hn : ∀ p, ∃ n : ℤ, r p = n := fun p => mem_Zs.mp (h p)
    choose n hn using hn
    have hr : r = ∑ p, n p • simpleRoot m p := by
      funext p
      rw [Finset.sum_apply]
      simp [simpleRoot, Pi.single_apply, hn]
    rw [hr]
    exact sum_mem (fun p _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self p)) _)

lemma E_halfOdd {s : ℕ} (m : Fin s → ℕ) (j₀ j : Fin s) (k : ℕ) :
    E m (halfOdd m j₀) j k = if j = j₀ ∧ k % 2 = 1 ∧ k < 2 * m j then 1 / 2 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [E_zero, if_neg]
    rintro ⟨_, h, _⟩
    omega
  · by_cases hlt : k < 2 * m j
    · have hi : k - 1 < 2 * m j - 1 := by omega
      have h1 := E_succ m (halfOdd m j₀) j (k - 1) hi
      rw [show k - 1 + 1 = k by omega] at h1
      rw [h1]
      unfold halfOdd
      dsimp only
      by_cases hc : j = j₀ ∧ k % 2 = 1
      · rw [if_pos ⟨hc.1, by omega⟩, if_pos ⟨hc.1, hc.2, hlt⟩]
      · rw [if_neg, if_neg]
        · rintro ⟨h1, h2, _⟩
          exact hc ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact hc ⟨h1, by omega⟩
    · rw [E_big m _ j k (by omega), if_neg]
      rintro ⟨_, _, h⟩
      exact hlt h

lemma halfOdd_mem {s : ℕ} (m : Fin s → ℕ) (j₀ : Fin s) : halfOdd m j₀ ∈ dualLattice m := by
  rw [mem_dual_iff]
  rintro ⟨j, i⟩
  rw [form_simpleRoot, E_halfOdd, E_halfOdd, E_halfOdd]
  have hi := i.isLt
  by_cases hj : j = j₀
  · rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · rw [if_pos ⟨hj, by omega, by omega⟩, if_neg (fun hh => by omega),
        if_neg (fun hh => by omega), mem_Zs]
      exact ⟨-1, by norm_num⟩
    · rw [if_neg (fun hh => by omega), if_pos ⟨hj, by omega, by omega⟩,
        if_pos ⟨hj, by omega, by omega⟩, mem_Zs]
      exact ⟨1, by norm_num⟩
  · rw [if_neg (fun hh => hj hh.1), if_neg (fun hh => hj hh.1), if_neg (fun hh => hj hh.1),
      mem_Zs]
    exact ⟨0, by norm_num⟩

lemma core {s : ℕ} (m : Fin s → ℕ) (y : RootIdx m → ℚ) (hy : y ∈ dualLattice m)
    (h2 : ∀ p, 2 * y p ∈ Zs) (j : Fin s) (hm : 1 ≤ m j) :
    ∃ a : ZMod 2, ∀ i : Fin (2 * m j - 1),
      y ⟨j, i⟩ - (a.val : ℚ) * (if i.val % 2 = 0 then 1 / 2 else 0) ∈ Zs := by
  rw [mem_dual_iff] at hy
  have hT : ∀ i, i < 2 * m j - 1 →
      -2 * E m y j (i + 1) + E m y j i + E m y j (i + 2) ∈ Zs := by
    intro i hi
    have := hy ⟨j, ⟨i, hi⟩⟩
    rwa [form_simpleRoot] at this
  have h2E : ∀ i, i < 2 * m j - 1 → 2 * E m y j (i + 1) ∈ Zs := by
    intro i hi
    rw [E_succ m y j i hi]
    exact h2 _
  have c1 : ∀ n, n ≤ 2 * m j → n % 2 = 0 → E m y j n ∈ Zs := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hpar
      match n, ih, hn, hpar with
      | 0, _, _, _ =>
        rw [E_zero]
        exact zero_mem _
      | 1, _, _, hpar => omega
      | (n + 2), ih, hn, hpar =>
        have ih' := ih n (by omega) (by omega) (by omega)
        have hT' := hT n (by omega)
        have h2' := h2E n (by omega)
        have e : E m y j (n + 2) = (-2 * E m y j (n + 1) + E m y j n + E m y j (n + 2))
            + 2 * E m y j (n + 1) - E m y j n := by ring
        rw [e]
        exact sub_mem (add_mem hT' h2') ih'
  obtain ⟨a, ha⟩ : ∃ a : ZMod 2, E m y j 1 - (a.val : ℚ) * (1 / 2) ∈ Zs := by
    have h := h2E 0 (by omega)
    rw [mem_Zs] at h
    obtain ⟨n, hn⟩ := h
    rw [zero_add] at hn
    rcases Int.emod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨0, ?_⟩
      rw [mem_Zs]
      refine ⟨n / 2, ?_⟩
      have h3 : n = 2 * (n / 2) := by omega
      have hq : (n : ℚ) = 2 * ((n / 2 : ℤ) : ℚ) := by exact_mod_cast h3
      rw [ZMod.val_zero]
      push_cast
      linarith
    · refine ⟨1, ?_⟩
      rw [mem_Zs]
      refine ⟨n / 2, ?_⟩
      have h3 : n = 2 * (n / 2) + 1 := by omega
      have hq : (n : ℚ) = 2 * ((n / 2 : ℤ) : ℚ) + 1 := by exact_mod_cast h3
      have hv : (1 : ZMod 2).val = 1 := by decide
      rw [hv]
      push_cast
      linarith
  have c2 : ∀ n, n < 2 * m j → n % 2 = 1 → E m y j n - (a.val : ℚ) * (1 / 2) ∈ Zs := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hpar
      match n, ih, hn, hpar with
      | 0, _, _, hpar => omega
      | 1, _, _, _ => exact ha
      | (n + 2), ih, hn, hpar =>
        have ih' := ih n (by omega) (by omega) (by omega)
        have hT' := hT n (by omega)
        have hc1 := c1 (n + 1) (by omega) (by omega)
        have ha' : (a.val : ℚ) ∈ Zs := natCast_mem _ _
        have h2' : (2 : ℚ) ∈ Zs := ofNat_mem _ 2
        have e : E m y j (n + 2) - (a.val : ℚ) * (1 / 2)
            = (-2 * E m y j (n + 1) + E m y j n + E m y j (n + 2))
              + 2 * E m y j (n + 1) - (E m y j n - (a.val : ℚ) * (1 / 2)) - (a.val : ℚ) := by
          ring
        rw [e]
        exact sub_mem (sub_mem (add_mem hT' (mul_mem h2' hc1)) ih') ha'
  refine ⟨a, fun i => ?_⟩
  have hi := i.isLt
  have hE := E_succ m y j i.val hi
  rw [Fin.eta] at hE
  rw [← hE]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · rw [if_pos h]
    exact c2 (i.val + 1) (by omega) (by omega)
  · rw [if_neg (by omega), mul_zero, sub_zero]
    exact c1 _ (by omega) (by omega)

/-- The representatives of the basis classes. -/
def uvec {s : ℕ} (m : Fin s → ℕ) (j : Fin s) : dualLattice m := ⟨halfOdd m j, halfOdd_mem m j⟩

lemma two_uvec {s : ℕ} (m : Fin s → ℕ) (j : Fin s) :
    2 • (QuotientAddGroup.mk (uvec m j) : Discr m) = 0 := by
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    mem_root_iff]
  intro p
  have e : ((2 • uvec m j : dualLattice m) : RootIdx m → ℚ) p = 2 * halfOdd m j p := by
    rw [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    rfl
  rw [e]
  unfold halfOdd
  split_ifs
  · rw [mem_Zs]
    exact ⟨1, by norm_num⟩
  · rw [mem_Zs]
    exact ⟨0, by norm_num⟩

lemma two_uvec' {s : ℕ} (m : Fin s → ℕ) (j : Fin s) :
    zmultiplesHom (Discr m) (QuotientAddGroup.mk (uvec m j)) ((2 : ℕ) : ℤ) = 0 := by
  rw [zmultiplesHom_apply, natCast_zsmul]
  exact two_uvec m j

/-- The homomorphism on one coordinate. -/
noncomputable def phi {s : ℕ} (m : Fin s → ℕ) (j : Fin s) : ZMod 2 →+ Discr m :=
  ZMod.lift 2 ⟨zmultiplesHom (Discr m) (QuotientAddGroup.mk (uvec m j)), two_uvec' m j⟩

lemma phi_apply {s : ℕ} (m : Fin s → ℕ) (j : Fin s) (a : ZMod 2) :
    phi m j a = a.val • (QuotientAddGroup.mk (uvec m j) : Discr m) := by
  have key : ∀ k : ℕ, phi m j (k : ZMod 2) = k • (QuotientAddGroup.mk (uvec m j) : Discr m) := by
    intro k
    unfold phi
    have hk : ((k : ℕ) : ZMod 2) = ((k : ℤ) : ZMod 2) := (Int.cast_natCast k).symm
    rw [hk, ZMod.lift_coe]
    dsimp only
    rw [zmultiplesHom_apply, natCast_zsmul]
  have h := key a.val
  rwa [ZMod.natCast_zmod_val] at h

/-- The homomorphism of the statement. -/
noncomputable def fhom {s : ℕ} (m : Fin s → ℕ) : (Fin s → ZMod 2) →+ Discr m :=
  ∑ j, (phi m j).comp (Pi.evalAddMonoidHom (fun _ => ZMod 2) j)

/-- A representative of the image of `c`. -/
def vvec {s : ℕ} (m : Fin s → ℕ) (c : Fin s → ZMod 2) : dualLattice m :=
  ∑ j, (c j).val • uvec m j

lemma fhom_apply {s : ℕ} (m : Fin s → ℕ) (c : Fin s → ZMod 2) :
    fhom m c = (QuotientAddGroup.mk (vvec m c) : Discr m) := by
  unfold fhom vvec
  rw [AddMonoidHom.finsetSum_apply, QuotientAddGroup.mk_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, phi_apply, QuotientAddGroup.mk_nsmul]

lemma vvec_apply {s : ℕ} (m : Fin s → ℕ) (c : Fin s → ZMod 2) (p : RootIdx m) :
    (vvec m c : RootIdx m → ℚ) p
      = ((c p.1).val : ℚ) * (if p.2.val % 2 = 0 then 1 / 2 else 0) := by
  unfold vvec
  rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  have h : ∀ j, (((c j).val • uvec m j : dualLattice m) : RootIdx m → ℚ) p
      = if p.1 = j then ((c p.1).val : ℚ) * (if p.2.val % 2 = 0 then 1 / 2 else 0) else 0 := by
    intro j
    rw [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
    show ((c j).val : ℚ) * halfOdd m j p = _
    unfold halfOdd
    by_cases hj : p.1 = j
    · subst hj
      rw [if_pos rfl]
      by_cases hp : p.2.val % 2 = 0
      · rw [if_pos ⟨rfl, hp⟩, if_pos hp]
      · rw [if_neg (fun hh => hp hh.2), if_neg hp]
    · rw [if_neg hj, if_neg (fun hh => hj hh.1), mul_zero]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

end OMA.S_arxiv_2610_39284

open OMA.S_arxiv_2610_39284 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39284.main := by
  intro s m hm
  refine ⟨fhom m, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    rw [fhom_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      mem_root_iff] at hc
    funext j
    have h0 : 0 < 2 * m j - 1 := by
      have := hm j
      omega
    have h1 := hc ⟨j, ⟨0, h0⟩⟩
    rw [vvec_apply] at h1
    dsimp only at h1
    rw [if_pos (Nat.zero_mod 2), mem_Zs] at h1
    obtain ⟨n, hn⟩ := h1
    have hlt : (c j).val < 2 := ZMod.val_lt _
    have h3 : ((c j).val : ℤ) = 2 * n := by
      have h5 : (((c j).val : ℤ) : ℚ) = ((2 * n : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h5
    have h4 : (c j).val = 0 := by omega
    exact (ZMod.val_eq_zero _).mp h4
  · ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, rfl⟩
      rw [← map_nsmul]
      have h2c : 2 • c = 0 := by
        funext j
        rw [Pi.smul_apply, Pi.zero_apply, two_nsmul]
        exact CharTwo.add_self_eq_zero _
      rw [h2c, map_zero]
    · intro hz
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, mem_root_iff] at hz
      have h2 : ∀ p, 2 * (y : RootIdx m → ℚ) p ∈ Zs := by
        intro p
        have h := hz p
        rwa [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h
      have hcore := fun j => core m y y.2 h2 j (hm j)
      choose c hc using hcore
      refine ⟨c, ?_⟩
      rw [fhom_apply, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, mem_root_iff]
      rintro ⟨j, i⟩
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply, vvec_apply]
      have h3 := hc j i
      have e : -(((c j).val : ℚ) * (if i.val % 2 = 0 then 1 / 2 else 0))
            + (y : RootIdx m → ℚ) ⟨j, i⟩
          = (y : RootIdx m → ℚ) ⟨j, i⟩
            - ((c j).val : ℚ) * (if i.val % 2 = 0 then 1 / 2 else 0) := by ring
      rw [← e] at h3
      exact h3
  · intro j
    refine ⟨halfOdd_mem m j, ?_⟩
    rw [fhom_apply]
    congr 1
    unfold vvec
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
      have hv : (1 : ZMod 2).val = 1 := by decide
      rw [hv, one_nsmul]
      rfl
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, ZMod.val_zero, zero_nsmul]
    · intro h
      exact absurd (Finset.mem_univ _) h
