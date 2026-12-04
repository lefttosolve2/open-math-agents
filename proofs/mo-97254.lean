import OMAStatements.S_mo_97254

-- Proof against a statement another account has sent (pull request 121424); not merged yet.
-- Disproof of OMA.S_mo_97254.main using the infinite dihedral group D_infty.

open OMA.S_mo_97254 Filter Topology

namespace DisproofMO97254

structure DInf where
  a : ℤ
  s : Bool
  deriving DecidableEq

instance : One DInf := ⟨⟨0, false⟩⟩

instance : Mul DInf := ⟨fun x y => ⟨if x.s then x.a - y.a else x.a + y.a, xor x.s y.s⟩⟩

instance : Inv DInf := ⟨fun x => ⟨if x.s then x.a else -x.a, x.s⟩⟩

lemma DInf.ext {x y : DInf} (ha : x.a = y.a) (hs : x.s = y.s) : x = y := by
  cases x; cases y; simp_all

lemma DInf.one_a : (1 : DInf).a = 0 := rfl
lemma DInf.one_s : (1 : DInf).s = false := rfl
lemma DInf.mul_a (x y : DInf) : (x * y).a = if x.s then x.a - y.a else x.a + y.a := rfl
lemma DInf.mul_s (x y : DInf) : (x * y).s = xor x.s y.s := rfl
lemma DInf.inv_a (x : DInf) : x⁻¹.a = if x.s then x.a else -x.a := rfl
lemma DInf.inv_s (x : DInf) : x⁻¹.s = x.s := rfl

instance : Group DInf where
  mul_assoc x y z := by
    apply DInf.ext
    · simp only [DInf.mul_a, DInf.mul_s]
      cases x.s <;> cases y.s <;> cases z.s <;> simp <;> omega
    · simp only [DInf.mul_s]
      cases x.s <;> cases y.s <;> cases z.s <;> decide
  one_mul x := by
    apply DInf.ext
    · simp [DInf.mul_a, DInf.one_a, DInf.one_s]
    · simp [DInf.mul_s, DInf.one_s]
  mul_one x := by
    apply DInf.ext
    · simp only [DInf.mul_a, DInf.one_a]
      cases x.s <;> simp
    · simp only [DInf.mul_s, DInf.one_s]
      cases x.s <;> decide
  inv_mul_cancel x := by
    apply DInf.ext
    · simp only [DInf.mul_a, DInf.inv_a, DInf.inv_s, DInf.one_a]
      cases x.s <;> simp
    · simp only [DInf.mul_s, DInf.inv_s, DInf.one_s]
      cases x.s <;> decide

def genR : DInf := ⟨1, false⟩
def genT : DInf := ⟨0, true⟩

lemma genR_npow (n : ℕ) : genR ^ n = ⟨(n : ℤ), false⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply DInf.ext
    · simp [DInf.mul_a, genR]
    · simp [DInf.mul_s, genR]

lemma genR_zpow (a : ℤ) : genR ^ a = ⟨a, false⟩ := by
  cases a with
  | ofNat n =>
    simpa [zpow_natCast] using genR_npow n
  | negSucc n =>
    rw [zpow_negSucc, genR_npow]
    apply DInf.ext
    · simp [DInf.inv_a]; omega
    · simp [DInf.inv_s]

lemma DInf_fg : Group.FG DInf := by
  rw [Group.fg_iff]
  refine ⟨{genR, genT}, ?_, Set.toFinite _⟩
  rw [eq_top_iff]
  intro g _
  have hr : genR ∈ Subgroup.closure ({genR, genT} : Set DInf) :=
    Subgroup.subset_closure (by simp)
  have ht : genT ∈ Subgroup.closure ({genR, genT} : Set DInf) :=
    Subgroup.subset_closure (by simp)
  have hpow : genR ^ g.a ∈ Subgroup.closure ({genR, genT} : Set DInf) :=
    Subgroup.zpow_mem _ hr g.a
  cases hs : g.s with
  | false =>
    have hg : g = genR ^ g.a := by rw [genR_zpow]; apply DInf.ext <;> simp [hs]
    rwa [hg]
  | true =>
    have hg : g = genR ^ g.a * genT := by
      rw [genR_zpow]
      apply DInf.ext
      · simp [DInf.mul_a, genT]
      · simp [DInf.mul_s, genT, hs]
    rw [hg]
    exact Subgroup.mul_mem _ hpow ht

noncomputable def U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop

lemma U_le_atTop : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop

noncomputable def cesaro (A : Set ℤ) (n : ℕ) : ℝ := by
  classical
  exact (((Finset.range (n + 1)).filter (fun k : ℕ => (k : ℤ) ∈ A)).card : ℝ) / ((n : ℝ) + 1)

lemma cesaro_mem_Icc (A : Set ℤ) (n : ℕ) : cesaro A n ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold cesaro
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    have hcard : ((Finset.range (n + 1)).filter (fun k : ℕ => (k : ℤ) ∈ A)).card ≤ n + 1 := by
      calc _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
        _ = n + 1 := Finset.card_range (n + 1)
    exact_mod_cast hcard

lemma cesaro_tendsto (A : Set ℤ) :
    ∃ L ∈ Set.Icc (0 : ℝ) 1, Tendsto (cesaro A) (U : Filter ℕ) (𝓝 L) := by
  have hmem : Set.Icc (0 : ℝ) 1 ∈ Filter.map (cesaro A) (U : Filter ℕ) := by
    rw [Filter.mem_map]
    exact Filter.univ_mem' (fun n => cesaro_mem_Icc A n)
  exact isCompact_Icc.ultrafilter_le_nhds (U.map (cesaro A)) (Filter.le_principal_iff.mpr hmem)

noncomputable def mZ (A : Set ℤ) : ℝ := limUnder (U : Filter ℕ) (cesaro A)

lemma mZ_tendsto (A : Set ℤ) : Tendsto (cesaro A) (U : Filter ℕ) (𝓝 (mZ A)) := by
  obtain ⟨L, _, hL⟩ := cesaro_tendsto A
  have heq : mZ A = L := hL.limUnder_eq
  rwa [heq]

lemma mZ_nonneg (A : Set ℤ) : 0 ≤ mZ A := by
  obtain ⟨L, hIcc, hL⟩ := cesaro_tendsto A
  have heq : mZ A = L := hL.limUnder_eq
  rw [heq]; exact hIcc.1

lemma mZ_empty : mZ ∅ = 0 := by
  have h0 : cesaro ∅ = fun _ => (0 : ℝ) := by
    funext n; classical unfold cesaro; simp
  have ht : Tendsto (cesaro ∅) (U : Filter ℕ) (𝓝 (0 : ℝ)) := by rw [h0]; exact tendsto_const_nhds
  exact ht.limUnder_eq

lemma mZ_univ : mZ Set.univ = 1 := by
  have h1 : cesaro Set.univ = fun _ => (1 : ℝ) := by
    funext n; classical unfold cesaro
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity)
  have ht : Tendsto (cesaro Set.univ) (U : Filter ℕ) (𝓝 (1 : ℝ)) := by rw [h1]; exact tendsto_const_nhds
  exact ht.limUnder_eq

lemma mZ_add_disjoint (A B : Set ℤ) (hAB : Disjoint A B) : mZ (A ∪ B) = mZ A + mZ B := by
  have hfun : cesaro (A ∪ B) = fun n => cesaro A n + cesaro B n := by
    funext n
    unfold cesaro
    rw [← add_div, ← Nat.cast_add]
    congr 2
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hA : (k : ℤ) ∈ A
    · have hB : (k : ℤ) ∉ B := fun hb => Set.disjoint_left.mp hAB hA hb
      simp [Set.mem_union, hA, hB]
    · by_cases hB : (k : ℤ) ∈ B <;> simp [Set.mem_union, hA, hB]
  have ht : Tendsto (cesaro (A ∪ B)) (U : Filter ℕ) (𝓝 (mZ A + mZ B)) := by
    rw [hfun]; exact (mZ_tendsto A).add (mZ_tendsto B)
  exact ht.limUnder_eq

lemma mZ_shift_one (A : Set ℤ) : mZ ((fun x : ℤ => x + 1) ⁻¹' A) = mZ A := by
  have hdiff : Tendsto (fun n : ℕ => cesaro ((fun x : ℤ => x + 1) ⁻¹' A) n - cesaro A n)
      (U : Filter ℕ) (𝓝 0) := by
    refine Tendsto.mono_left ?_ U_le_atTop
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    classical
    unfold cesaro
    set S1 := (Finset.range (n + 1)).filter (fun k : ℕ => ((k : ℤ) + 1) ∈ A)
    set S0 := (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℤ) ∈ A)
    have hbij : S1.card = ((Finset.Ico 1 (n + 2)).filter (fun k : ℕ => (k : ℤ) ∈ A)).card := by
      refine Finset.card_bij (fun k _ => k + 1) ?_ ?_ ?_
      · intro k hk
        simp only [S1, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simpa [Nat.cast_add, Nat.cast_one] using hk.2
      · intro k1 _ k2 _ h; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        refine ⟨k - 1, ?_, by omega⟩
        simp only [S1, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hcast : (((k - 1 : ℕ) : ℤ) + 1) = (k : ℤ) := by omega
        rw [hcast]; exact hk.2
    have hle1 : S1.card ≤ S0.card + 1 := by
      rw [hbij]
      have hsub : (Finset.Ico 1 (n + 2)).filter (fun k : ℕ => (k : ℤ) ∈ A) ⊆
          insert (n + 1) S0 := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        by_cases hkn : k = n + 1
        · simp [hkn]
        · refine Finset.mem_insert_of_mem ?_
          simp only [S0, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hk.2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hle2 : S0.card ≤ S1.card + 1 := by
      rw [hbij]
      have hsub : S0 ⊆ insert 0 ((Finset.Ico 1 (n + 2)).filter (fun k : ℕ => (k : ℤ) ∈ A)) := by
        intro k hk
        simp only [S0, Finset.mem_filter, Finset.mem_range] at hk
        by_cases hk0 : k = 0
        · simp [hk0]
        · refine Finset.mem_insert_of_mem ?_
          simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, hk.2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have habs : |(S1.card : ℝ) - (S0.card : ℝ)| ≤ 1 := by
      have h1 : (S1.card : ℝ) ≤ (S0.card : ℝ) + 1 := by exact_mod_cast hle1
      have h2 : (S0.card : ℝ) ≤ (S1.card : ℝ) + 1 := by exact_mod_cast hle2
      rw [abs_le]; constructor <;> linarith
    have hbound : |(S1.card : ℝ) / ((n : ℝ) + 1) - (S0.card : ℝ) / ((n : ℝ) + 1)| ≤ 1 / ((n : ℝ) + 1) := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact div_le_div_of_nonneg_right habs (by positivity)
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : 1 / ε < (N : ℝ) := hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      nlinarith
    have hshow : ((Finset.range (n + 1)).filter (fun k : ℕ => (k : ℤ) ∈ (fun x : ℤ => x + 1) ⁻¹' A)).card = S1.card := rfl
    rw [hshow]
    exact lt_of_le_of_lt hbound hlt
  have h1 := (mZ_tendsto ((fun x : ℤ => x + 1) ⁻¹' A)).sub (mZ_tendsto A)
  have heq := tendsto_nhds_unique h1 hdiff
  linarith

lemma mZ_shift_nat (c : ℕ) (A : Set ℤ) : mZ ((fun x : ℤ => (c : ℤ) + x) ⁻¹' A) = mZ A := by
  induction c generalizing A with
  | zero => simp
  | succ c ih =>
    have hcomp : ((fun x : ℤ => ((c + 1 : ℕ) : ℤ) + x) ⁻¹' A) =
        (fun x : ℤ => x + 1) ⁻¹' ((fun x : ℤ => (c : ℤ) + x) ⁻¹' A) := by
      ext x; simp [Set.mem_preimage]; push_cast; ring_nf
    rw [hcomp, mZ_shift_one, ih]

lemma mZ_shift_int (c : ℤ) (A : Set ℤ) : mZ ((fun x : ℤ => c + x) ⁻¹' A) = mZ A := by
  cases c with
  | ofNat n => exact mZ_shift_nat n A
  | negSucc n =>
    have hinv : ((fun x : ℤ => ((n + 1 : ℕ) : ℤ) + x) ⁻¹' ((fun x : ℤ => Int.negSucc n + x) ⁻¹' A)) = A := by
      ext x; simp only [Set.mem_preimage]
      have : Int.negSucc n + (((n + 1 : ℕ) : ℤ) + x) = x := by omega
      rw [this]
    rw [← mZ_shift_nat (n + 1), hinv]

lemma DInf_amenable : Amenable DInf := by
  let lam : FinitelyAdditiveProb DInf :=
    { toFun := fun A => (mZ {a : ℤ | (⟨a, false⟩ : DInf) ∈ A} + mZ {a : ℤ | (⟨-a, true⟩ : DInf) ∈ A}) / 2
      nonneg := fun A => by
        have h1 := mZ_nonneg {a : ℤ | (⟨a, false⟩ : DInf) ∈ A}
        have h2 := mZ_nonneg {a : ℤ | (⟨-a, true⟩ : DInf) ∈ A}
        linarith
      empty := by
        have h1 : {a : ℤ | (⟨a, false⟩ : DInf) ∈ (∅ : Set DInf)} = ∅ := rfl
        have h2 : {a : ℤ | (⟨-a, true⟩ : DInf) ∈ (∅ : Set DInf)} = ∅ := rfl
        rw [h1, h2, mZ_empty]; ring
      univ := by
        have h1 : {a : ℤ | (⟨a, false⟩ : DInf) ∈ (Set.univ : Set DInf)} = Set.univ := rfl
        have h2 : {a : ℤ | (⟨-a, true⟩ : DInf) ∈ (Set.univ : Set DInf)} = Set.univ := rfl
        rw [h1, h2, mZ_univ]; ring
      add_disjoint := fun A B hAB => by
        have h1 : {a : ℤ | (⟨a, false⟩ : DInf) ∈ A ∪ B} =
            {a : ℤ | (⟨a, false⟩ : DInf) ∈ A} ∪ {a : ℤ | (⟨a, false⟩ : DInf) ∈ B} := rfl
        have h2 : {a : ℤ | (⟨-a, true⟩ : DInf) ∈ A ∪ B} =
            {a : ℤ | (⟨-a, true⟩ : DInf) ∈ A} ∪ {a : ℤ | (⟨-a, true⟩ : DInf) ∈ B} := rfl
        have hd1 : Disjoint {a : ℤ | (⟨a, false⟩ : DInf) ∈ A} {a : ℤ | (⟨a, false⟩ : DInf) ∈ B} := by
          rw [Set.disjoint_left]; intro a ha hb; exact Set.disjoint_left.mp hAB ha hb
        have hd2 : Disjoint {a : ℤ | (⟨-a, true⟩ : DInf) ∈ A} {a : ℤ | (⟨-a, true⟩ : DInf) ∈ B} := by
          rw [Set.disjoint_left]; intro a ha hb; exact Set.disjoint_left.mp hAB ha hb
        rw [h1, h2, mZ_add_disjoint _ _ hd1, mZ_add_disjoint _ _ hd2]; ring }
  refine ⟨lam, fun g A => ?_⟩
  dsimp [lam]
  cases hs : g.s with
  | false =>
    have h1 : {a : ℤ | (⟨a, false⟩ : DInf) ∈ (fun x => g * x) ⁻¹' A} =
        (fun a : ℤ => g.a + a) ⁻¹' {a : ℤ | (⟨a, false⟩ : DInf) ∈ A} := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have hmul : g * ⟨a, false⟩ = ⟨g.a + a, false⟩ := by apply DInf.ext <;> simp [DInf.mul_a, DInf.mul_s, hs]
      rw [hmul]
    have h2 : {a : ℤ | (⟨-a, true⟩ : DInf) ∈ (fun x => g * x) ⁻¹' A} =
        (fun a : ℤ => (-g.a) + a) ⁻¹' {a : ℤ | (⟨-a, true⟩ : DInf) ∈ A} := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have hmul : g * ⟨-a, true⟩ = ⟨-((-g.a) + a), true⟩ := by
        apply DInf.ext
        · simp [DInf.mul_a, hs]; omega
        · simp [DInf.mul_s, hs]
      rw [hmul]
    rw [h1, h2, mZ_shift_int, mZ_shift_int]
  | true =>
    have h1 : {a : ℤ | (⟨a, false⟩ : DInf) ∈ (fun x => g * x) ⁻¹' A} =
        (fun a : ℤ => (-g.a) + a) ⁻¹' {a : ℤ | (⟨-a, true⟩ : DInf) ∈ A} := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have hmul : g * ⟨a, false⟩ = ⟨-((-g.a) + a), true⟩ := by
        apply DInf.ext
        · simp [DInf.mul_a, hs]; omega
        · simp [DInf.mul_s, hs]
      rw [hmul]
    have h2 : {a : ℤ | (⟨-a, true⟩ : DInf) ∈ (fun x => g * x) ⁻¹' A} =
        (fun a : ℤ => g.a + a) ⁻¹' {a : ℤ | (⟨a, false⟩ : DInf) ∈ A} := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have hmul : g * ⟨-a, true⟩ = ⟨g.a + a, false⟩ := by
        apply DInf.ext
        · simp [DInf.mul_a, hs]
        · simp [DInf.mul_s, hs]
      rw [hmul]
    rw [h1, h2, mZ_shift_int, mZ_shift_int, add_comm]

lemma faIntegral_indicator {X : Type*} (μ : FinitelyAdditiveProb X) (A : Set X) :
    faIntegral μ (fun x => by classical exact if x ∈ A then (1 : ℝ) else 0) = μ.toFun A := by
  classical
  unfold faIntegral
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      μ.toFun {x | t < if x ∈ A then (1 : ℝ) else 0} = μ.toFun A := by
    intro t ht
    congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    by_cases hx : x ∈ A
    · simp [hx, ht.2]
    · simp only [hx, ↓reduceIte, iff_false, not_lt]; exact ht.1.le
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      μ.toFun {x | t < if x ∈ A then (1 : ℝ) else 0} = μ.toFun A := by
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t ht1 htmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htmem
    exact hcongr t ⟨htmem.1, lt_of_le_of_ne htmem.2 ht1⟩
  rw [intervalIntegral.integral_congr_ae hae]
  simp

def goodSet : Set DInf := {g | if g.s then g.a < 0 else 0 < g.a}

noncomputable def testF (g : DInf) : ℝ := by
  classical exact if g ∈ goodSet then 1 else 0

lemma testF_bounds (g : DInf) : 0 ≤ testF g ∧ testF g ≤ 1 := by
  classical unfold testF; split_ifs <;> norm_num

noncomputable def muPair : FinitelyAdditiveProb (DInf × DInf) where
  toFun S := by
    classical
    exact if {n : ℕ | ((1 : DInf), (⟨(n : ℤ) + 1, false⟩ : DInf)) ∈ S} ∈ (U : Filter ℕ) then 1 else 0
  nonneg S := by classical split_ifs <;> norm_num
  empty := by
    classical
    have h : {n : ℕ | ((1 : DInf), (⟨(n : ℤ) + 1, false⟩ : DInf)) ∈ (∅ : Set (DInf × DInf))} = ∅ := rfl
    rw [h, if_neg (Filter.empty_notMem (f := (U : Filter ℕ)))]
  univ := by
    classical
    have h : {n : ℕ | ((1 : DInf), (⟨(n : ℤ) + 1, false⟩ : DInf)) ∈ (Set.univ : Set (DInf × DInf))} = Set.univ := rfl
    rw [h, if_pos Filter.univ_mem]
  add_disjoint A B hAB := by
    classical
    set PA : Set ℕ := {n : ℕ | ((1 : DInf), (⟨(n : ℤ) + 1, false⟩ : DInf)) ∈ A}
    set PB : Set ℕ := {n : ℕ | ((1 : DInf), (⟨(n : ℤ) + 1, false⟩ : DInf)) ∈ B}
    have hunion : {n : ℕ | ((1 : DInf), (⟨(n : ℤ) + 1, false⟩ : DInf)) ∈ A ∪ B} = PA ∪ PB := rfl
    have hdisj : Disjoint PA PB := by
      rw [Set.disjoint_left]; intro n hA hB; exact Set.disjoint_left.mp hAB hA hB
    rw [hunion]
    by_cases hA : PA ∈ (U : Filter ℕ)
    · have hB : PB ∉ (U : Filter ℕ) := by
        intro hB
        have hinter : PA ∩ PB ∈ (U : Filter ℕ) := Filter.inter_mem hA hB
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj] at hinter
        exact Filter.empty_notMem (f := (U : Filter ℕ)) hinter
      have hABmem : PA ∪ PB ∈ (U : Filter ℕ) := Filter.mem_of_superset hA Set.subset_union_left
      simp [hA, hB, hABmem]
    · by_cases hB : PB ∈ (U : Filter ℕ)
      · have hABmem : PA ∪ PB ∈ (U : Filter ℕ) := Filter.mem_of_superset hB Set.subset_union_right
        simp [hA, hB, hABmem]
      · have hABnot : PA ∪ PB ∉ (U : Filter ℕ) := by
          intro hU
          rcases (Ultrafilter.union_mem_iff.mp hU) with h1 | h2
          · exact hA h1
          · exact hB h2
        simp [hA, hB, hABnot]

lemma muPair_ge_one (s : DInf) :
    1 ≤ faIntegral muPair (fun p => testF (p.1 * s * p.2)) := by
  classical
  have hind : (fun p : DInf × DInf => testF (p.1 * s * p.2)) =
      (fun p : DInf × DInf => if p ∈ {p : DInf × DInf | p.1 * s * p.2 ∈ goodSet} then (1 : ℝ) else 0) := by
    funext p; rfl
  rw [hind, faIntegral_indicator]
  dsimp [muPair]
  have hmem : {n : ℕ | (1 : DInf) * s * (⟨(n : ℤ) + 1, false⟩ : DInf) ∈ goodSet} ∈ (U : Filter ℕ) := by
    refine U_le_atTop ?_
    rw [Filter.mem_atTop_sets]
    refine ⟨s.a.natAbs, fun n hn => ?_⟩
    simp only [Set.mem_setOf_eq, one_mul, goodSet]
    cases hs : s.s with
    | false =>
      have hmul : s * ⟨(n : ℤ) + 1, false⟩ = ⟨s.a + ((n : ℤ) + 1), false⟩ := by
        apply DInf.ext <;> simp [DInf.mul_a, DInf.mul_s, hs]
      rw [hmul]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true =>
      have hmul : s * ⟨(n : ℤ) + 1, false⟩ = ⟨s.a - ((n : ℤ) + 1), true⟩ := by
        apply DInf.ext <;> simp [DInf.mul_a, DInf.mul_s, hs]
      rw [hmul]; simp only [↓reduceIte]; omega
  rw [if_pos hmem]

lemma not_exists_nu :
    ¬ ∃ ν : FinitelyAdditiveProb DInf,
        ∀ s : DInf, 1 ≤ faIntegral ν (fun x => testF (x * s)) := by
  classical
  rintro ⟨ν, hν⟩
  have h1 := hν (1 : DInf)
  have ht := hν genT
  have hind1 : (fun x : DInf => testF (x * (1 : DInf))) =
      (fun x : DInf => if x ∈ {x : DInf | x * (1 : DInf) ∈ goodSet} then (1 : ℝ) else 0) := rfl
  have hindt : (fun x : DInf => testF (x * genT)) =
      (fun x : DInf => if x ∈ {x : DInf | x * genT ∈ goodSet} then (1 : ℝ) else 0) := rfl
  rw [hind1, faIntegral_indicator] at h1
  rw [hindt, faIntegral_indicator] at ht
  set A1 : Set DInf := {x : DInf | x * (1 : DInf) ∈ goodSet}
  set At : Set DInf := {x : DInf | x * genT ∈ goodSet}
  have hdisj : Disjoint A1 At := by
    rw [Set.disjoint_left]
    intro x hx1 hxt
    simp only [A1, At, Set.mem_setOf_eq, mul_one, goodSet] at hx1 hxt
    have hmul : x * genT = ⟨x.a, !x.s⟩ := by
      apply DInf.ext
      · simp only [DInf.mul_a, genT]; cases x.s <;> simp
      · simp only [DInf.mul_s, genT]; cases x.s <;> decide
    rw [hmul] at hxt
    cases hs : x.s <;> simp [hs] at hx1 hxt <;> omega
  have hcompl : Disjoint (A1 ∪ At) (A1 ∪ At)ᶜ := disjoint_compl_right
  have huniv := ν.add_disjoint (A1 ∪ At) (A1 ∪ At)ᶜ hcompl
  rw [Set.union_compl_self, ν.univ, ν.add_disjoint A1 At hdisj] at huniv
  have hnn := ν.nonneg (A1 ∪ At)ᶜ
  linarith

end DisproofMO97254

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97254.main) := by
  intro hmain
  have h := hmain DisproofMO97254.DInf DisproofMO97254.DInf_fg DisproofMO97254.DInf_amenable
    DisproofMO97254.testF DisproofMO97254.testF_bounds DisproofMO97254.muPair 1
    DisproofMO97254.muPair_ge_one
  exact DisproofMO97254.not_exists_nu h
