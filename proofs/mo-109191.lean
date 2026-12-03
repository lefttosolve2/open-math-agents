import OMAStatements.S_mo_109191
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Separation.GDelta
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.S_mo_109191.Proof

open Set Topology Cardinal
open scoped Classical

/-! ### Part 1: The non-realizable family `G₀` on `ℝ` -/

private def G0 : Set (Set ℝ) :=
  {s : Set ℝ | s.Finite ∨ sᶜ.Countable}

private lemma not_realizable_G0 : ¬ Realizable G0 := by
  rintro ⟨t, ht⟩
  let : TopologicalSpace ℝ := t
  have hsingle_gdelta : ∀ x : ℝ, IsGδ ({x} : Set ℝ) := fun x =>
    (ht {x}).mp (Or.inl (Set.finite_singleton x))
  have hsingle_closed : ∀ x : ℝ, IsClosed ({x} : Set ℝ) := by
    intro x
    rw [← isOpen_compl_iff]
    have hopen : ∀ y : ℝ, y ≠ x → ∃ U : Set ℝ, IsOpen U ∧ y ∈ U ∧ x ∉ U := by
      intro y hyx
      rcases hsingle_gdelta y with ⟨S, hSopen, _, hSinter⟩
      have hxnot : x ∉ ⋂₀ S := by rw [← hSinter]; exact hyx.symm
      rw [Set.mem_sInter] at hxnot
      push Not at hxnot
      rcases hxnot with ⟨U, hUS, hxU⟩
      refine ⟨U, hSopen U hUS, ?_, hxU⟩
      have hyin : y ∈ ⋂₀ S := by rw [← hSinter]; rfl
      exact hyin U hUS
    have hEq : ({x} : Set ℝ)ᶜ = ⋃ (y : {y : ℝ // y ≠ x}), (hopen y.1 y.2).choose := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion]
      constructor
      · intro hzx
        exact ⟨⟨z, hzx⟩, (hopen z hzx).choose_spec.2.1⟩
      · rintro ⟨⟨y, hyx⟩, hzU⟩ hEq
        subst hEq
        exact (hopen y hyx).choose_spec.2.2 hzU
    rw [hEq]
    exact isOpen_iUnion fun y => (hopen y.1 y.2).choose_spec.1
  have hsingle_open : ∀ x : ℝ, IsOpen ({x} : Set ℝ) := by
    intro x
    rcases hsingle_gdelta x with ⟨S, hSopen, hScount, hSinter⟩
    have hex_fin : ∃ U ∈ S, U.Finite := by
      by_contra hall
      push Not at hall
      have hcocount : ∀ U ∈ S, Uᶜ.Countable := by
        intro U hUS
        have hUg : U ∈ G0 := (ht U).mpr (hSopen U hUS).isGδ
        exact hUg.resolve_left (hall U hUS)
      have hcompl_count : (⋂₀ S)ᶜ.Countable := by
        rw [Set.compl_sInter, Set.sUnion_image]
        exact hScount.biUnion fun U hUS => hcocount U hUS
      rw [← hSinter] at hcompl_count
      have hRcount : (Set.univ : Set ℝ).Countable := by
        have hEq : (Set.univ : Set ℝ) = {x} ∪ ({x} : Set ℝ)ᶜ := by ext z; simp
        rw [hEq]
        exact (Set.countable_singleton x).union hcompl_count
      have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 := by
        rw [← Cardinal.mk_univ]
        exact Cardinal.le_aleph0_iff_set_countable.mpr hRcount
      rw [Cardinal.mk_real] at hle
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
    rcases hex_fin with ⟨U, hUS, hUfin⟩
    have hxU : x ∈ U := by
      have hxin : x ∈ ⋂₀ S := by rw [← hSinter]; rfl
      exact hxin U hUS
    have hdiff_closed : IsClosed (U \ {x}) := by
      have hfin : (U \ {x}).Finite := hUfin.sdiff
      have hEq : U \ {x} = ⋃ y ∈ (U \ {x}), ({y} : Set ℝ) := by ext z; simp
      rw [hEq]
      exact hfin.isClosed_biUnion fun y _ => hsingle_closed y
    have hEq : ({x} : Set ℝ) = U \ (U \ {x}) := by
      ext z; simp only [Set.mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro rfl; exact ⟨hxU, fun h => h.2 rfl⟩
      · rintro ⟨hzU, hnot⟩
        by_contra hzx
        exact hnot ⟨hzU, hzx⟩
    rw [hEq]
    exact (hSopen U hUS).sdiff hdiff_closed
  have hall_open : ∀ A : Set ℝ, IsOpen A := by
    intro A
    have hEq : A = ⋃ x ∈ A, ({x} : Set ℝ) := by ext z; simp
    rw [hEq]
    exact isOpen_biUnion fun x _ => hsingle_open x
  have hIci_mem : Set.Ici (0 : ℝ) ∈ G0 := (ht _).mpr (hall_open (Set.Ici (0 : ℝ))).isGδ
  rcases hIci_mem with hfin | hcount
  · have hnat : Set.range (Nat.cast : ℕ → ℝ) ⊆ Set.Ici (0 : ℝ) := by
      rintro _ ⟨n, rfl⟩; exact Set.mem_Ici.mpr (Nat.cast_nonneg n)
    exact (Set.infinite_range_of_injective Nat.cast_injective) (hfin.subset hnat)
  · have hcompl : (Set.Ici (0 : ℝ))ᶜ = Set.Iio (0 : ℝ) := Set.compl_Ici
    rw [hcompl] at hcount
    have hle : Cardinal.mk (Set.Iio (0 : ℝ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hcount
    have hbij : Nonempty (ℝ ≃ Set.Iio (0 : ℝ)) := by
      refine ⟨⟨fun x => ⟨-Real.exp x, neg_lt_zero.mpr (Real.exp_pos x)⟩,
        fun y => Real.log (-y.1), ?_, ?_⟩⟩
      · intro x; simp [Real.log_exp]
      · intro y; apply Subtype.ext
        dsimp only
        rw [Real.exp_log (neg_pos.mpr y.2), neg_neg]
    have hmk : Cardinal.mk ℝ ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_congr hbij.some]
      exact hle
    rw [Cardinal.mk_real] at hmk
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hmk

private lemma not_polishRealizable_G0 : ¬ PolishRealizable G0 :=
  fun ⟨t, _, ht⟩ => not_realizable_G0 ⟨t, ht⟩

/-! ### Part 2: Every Polish topology omits sets with `ℵ₀ < #(sᶜ) < 𝔠` and contains `G₀` -/

private lemma G0_subset_polish_gen {α : Type*} [TopologicalSpace α] [PolishSpace α]
    {s : Set α} (hs : s.Finite ∨ sᶜ.Countable) : IsGδ s := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable α
  have hsingle : ∀ x : α, IsGδ ({x} : Set α) := by
    intro x
    have hEq : ({x} : Set α) = ⋂ n : ℕ, Metric.ball x (1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Metric.mem_ball]
      constructor
      · rintro rfl n; rw [dist_self]; positivity
      · intro h
        by_contra hne
        have hpos : 0 < dist y x := dist_pos.mpr hne
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist y x)
        have h1 := h n
        have h2 : 1 / ((n : ℝ) + 1) < dist y x := by
          rw [div_lt_iff₀ (by positivity)]
          have h3 := (div_lt_iff₀ hpos).mp hn
          nlinarith
        linarith
    rw [hEq]
    exact IsGδ.iInter_of_isOpen fun n => Metric.isOpen_ball
  rcases hs with hfin | hcount
  · induction s, hfin using Set.Finite.induction_on with
    | empty => exact IsGδ.empty
    | @insert a t' _ _ iht' =>
      rw [Set.insert_eq]
      exact (hsingle a).union iht'
  · simpa only [compl_compl] using hcount.isGδ_compl

private lemma G0_subset_polish {t : TopologicalSpace ℝ} (ht : @PolishSpace ℝ t) :
    ∀ s ∈ G0, @IsGδ ℝ t s := fun _ hs => @G0_subset_polish_gen ℝ t ht _ hs

private lemma not_isGδ_of_compl_lt_continuum {t : TopologicalSpace ℝ} (ht : @PolishSpace ℝ t)
    {s : Set ℝ} (hunc : ¬ sᶜ.Countable) (hlt : Cardinal.mk (sᶜ : Set ℝ) < Cardinal.continuum) :
    ¬ @IsGδ ℝ t s := by
  let : TopologicalSpace ℝ := t
  have : PolishSpace ℝ := ht
  intro hG
  rcases hG with ⟨S, hSopen, hScount, hSinter⟩
  have hcompl : sᶜ = ⋃ U ∈ S, Uᶜ := by rw [hSinter, Set.compl_sInter, Set.sUnion_image]
  have hex : ∃ U ∈ S, ¬ Uᶜ.Countable := by
    by_contra hall
    push Not at hall
    rw [hcompl] at hunc
    exact hunc (hScount.biUnion hall)
  rcases hex with ⟨U, hUS, hUunc⟩
  have hUclosed : IsClosed Uᶜ := (hSopen U hUS).isClosed_compl
  obtain ⟨f, hfrange, _, hfinj⟩ := hUclosed.exists_nat_bool_injection_of_not_countable hUunc
  have hsub : Uᶜ ⊆ sᶜ := by
    rw [hcompl]
    exact Set.subset_biUnion_of_mem hUS
  have hle : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk (sᶜ : Set ℝ) :=
    Cardinal.mk_le_of_injective (f := fun x => ⟨f x, hsub (hfrange ⟨x, rfl⟩)⟩)
      fun x y h => hfinj (congrArg Subtype.val h)
  have hcantor : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.mk_fintype, Fintype.card_bool, Cardinal.mk_nat]
    simp only [Cardinal.lift_id, Nat.cast_ofNat]
    exact Cardinal.two_power_aleph0
  rw [hcantor] at hle
  exact not_lt_of_ge hle hlt

/-! ### Part 3: Avoiding any finite family outside `G₀` by a Polish topology on `ℝ` -/

private noncomputable def buildSeq {m : ℕ} (hm : 0 < m) (s : Fin m → Set ℝ)
    (hinf : ∀ i, (s i).Infinite) (k : ℕ) : ℝ :=
  let i : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
  let used : Set ℝ := Set.image (fun j : Fin k => buildSeq hm s hinf j.1) Set.univ
  have hfin : used.Finite := Set.Finite.image _ Set.finite_univ
  ((hinf i).sdiff hfin).nonempty.some

private lemma exists_disjoint_countable_subsets {m : ℕ} (s : Fin m → Set ℝ)
    (hinf : ∀ i, (s i).Infinite) :
    ∃ Q : Fin m → Set ℝ,
      (∀ i, Q i ⊆ s i) ∧
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
      (∀ i, Nonempty (Q i ≃ ℕ)) := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let build : ℕ → ℝ := buildSeq hm_pos s hinf
  have hbuild_mem : ∀ k, build k ∈ s ⟨k % m, Nat.mod_lt k hm_pos⟩ := by
    intro k
    dsimp only [build]
    rw [buildSeq]
    exact (((hinf ⟨k % m, Nat.mod_lt k hm_pos⟩).sdiff
      (Set.Finite.image (fun j : Fin k => buildSeq hm_pos s hinf j.1) Set.finite_univ)).nonempty.some_mem).1
  have hbuild_ne : ∀ j k, j < k → build k ≠ build j := by
    intro j k hjk heq
    have hnot : build k ∉ Set.image (fun x : Fin k => build x.1) Set.univ := by
      dsimp only [build]
      rw [buildSeq]
      exact (((hinf ⟨k % m, Nat.mod_lt k hm_pos⟩).sdiff
        (Set.Finite.image (fun x : Fin k => buildSeq hm_pos s hinf x.1) Set.finite_univ)).nonempty.some_mem).2
    exact hnot ⟨⟨j, hjk⟩, trivial, heq.symm⟩
  have hbuild_inj : Function.Injective build := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab.symm (hbuild_ne a b h)
    · exact h
    · exact absurd hab (hbuild_ne b a h)
  let Q : Fin m → Set ℝ := fun i => Set.range (fun n : ℕ => build (n * m + i.1))
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i x hx
    rcases hx with ⟨n, rfl⟩
    have hmod : (n * m + i.1) % m = i.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.2]
    have hfin : (⟨(n * m + i.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i := Fin.ext hmod
    have hm' := hbuild_mem (n * m + i.1)
    rwa [hfin] at hm'
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨n₁, rfl⟩ ⟨n₂, hEq⟩
    have hidx : n₁ * m + i.1 = n₂ * m + j.1 := hbuild_inj hEq.symm
    have h1 : (n₁ * m + i.1) % m = i.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.2]
    have h2 : (n₂ * m + j.1) % m = j.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
    exact hij (Fin.ext (by rw [← h1, hidx, h2]))
  · intro i
    have hinj : Function.Injective (fun n : ℕ => build (n * m + i.1)) := by
      intro n₁ n₂ h
      have hidx := hbuild_inj h
      have hmul : n₁ * m = n₂ * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
    exact ⟨(Equiv.ofInjective _ hinj).symm⟩

private lemma mk_diff_countable_eq_continuum {A C : Set ℝ}
    (hA : Cardinal.continuum ≤ Cardinal.mk A) (hC : C.Countable) :
    Cardinal.mk (A \ C : Set ℝ) = Cardinal.continuum := by
  have hle : Cardinal.mk (A \ C : Set ℝ) ≤ Cardinal.continuum := by
    calc Cardinal.mk (A \ C : Set ℝ) ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le _
      _ = Cardinal.continuum := Cardinal.mk_real
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hC_lt : Cardinal.mk (A ∩ C : Set ℝ) < Cardinal.continuum := by
    have hle1 : Cardinal.mk (A ∩ C : Set ℝ) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr (hC.mono Set.inter_subset_right)
    exact lt_of_le_of_lt hle1 Cardinal.aleph0_lt_continuum
  have hunion : A = (A \ C) ∪ (A ∩ C) := by
    ext x; by_cases hx : x ∈ C <;> simp
  have hsum : Cardinal.mk A ≤ Cardinal.mk (A \ C : Set ℝ) + Cardinal.mk (A ∩ C : Set ℝ) := by
    conv_lhs => rw [hunion]
    exact Cardinal.mk_union_le _ _
  have hadd_lt : Cardinal.mk (A \ C : Set ℝ) + Cardinal.mk (A ∩ C : Set ℝ) < Cardinal.continuum :=
    Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt hC_lt
  exact not_lt_of_ge hA (lt_of_le_of_lt hsum hadd_lt)

private lemma exists_disjoint_continuum_subsets {m : ℕ} (s : Fin m → Set ℝ)
    (Qall : Set ℝ) (hQcount : Qall.Countable)
    (hbig : ∀ i, Cardinal.continuum ≤ Cardinal.mk ((s i)ᶜ : Set ℝ)) :
    ∃ (R : Fin m → Set ℝ) (L : Set ℝ),
      (∀ i, R i ⊆ (s i)ᶜ \ Qall) ∧
      L ⊆ Qallᶜ ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      (∀ i, Disjoint (R i) L) ∧
      (∀ i, Cardinal.mk (R i) = Cardinal.continuum) ∧
      Cardinal.mk L = Cardinal.continuum := by
  let V : (Fin m → Bool) → Set ℝ := fun b =>
    {x : ℝ | x ∉ Qall ∧ ∀ i : Fin m, x ∈ (s i)ᶜ ↔ b i = true}
  have hV_disj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (V b₁) (V b₂) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    funext i
    have h1 := hx1.2 i
    have h2 := hx2.2 i
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
  have hV_Q : ∀ b, Disjoint (V b) Qall := by
    intro b; rw [Set.disjoint_left]; intro x hx; exact hx.1
  have hfin_union_big : ∀ (T : Finset (Fin m → Bool)) (S : Set ℝ),
      S ⊆ ⋃ b ∈ T, V b → Cardinal.continuum ≤ Cardinal.mk S →
      ∃ b ∈ T, Cardinal.mk (V b) = Cardinal.continuum := by
    intro T S hSsub hSbig
    by_contra hall
    push Not at hall
    have hlt : ∀ b ∈ T, Cardinal.mk (V b) < Cardinal.continuum := by
      intro b hb
      have hle : Cardinal.mk (V b) ≤ Cardinal.continuum := by
        calc Cardinal.mk (V b) ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le _
          _ = Cardinal.continuum := Cardinal.mk_real
      exact lt_of_le_of_ne hle (hall b hb)
    have hsum_lt : ∀ (U : Finset (Fin m → Bool)),
        (∀ b ∈ U, Cardinal.mk (V b) < Cardinal.continuum) →
        Cardinal.mk (⋃ b ∈ U, V b : Set ℝ) < Cardinal.continuum := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
        rw [Cardinal.mk_eq_zero]
        exact Cardinal.continuum_pos
      | insert b₀ U' hb₀ ih =>
        intro hU
        have hEq : (⋃ b ∈ insert b₀ U', V b) = V b₀ ∪ (⋃ b ∈ U', V b) := by
          ext x; simp
        rw [hEq]
        refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) ?_
        exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
          (hU b₀ (Finset.mem_insert_self b₀ U'))
          (ih fun b hb => hU b (Finset.mem_insert_of_mem hb))
    have hleS : Cardinal.mk S ≤ Cardinal.mk (⋃ b ∈ T, V b : Set ℝ) :=
      Cardinal.mk_le_mk_of_subset hSsub
    exact not_lt_of_ge hSbig (lt_of_le_of_lt hleS (hsum_lt T hlt))
  have hex_bi : ∀ i : Fin m, ∃ b : Fin m → Bool, b i = true ∧ Cardinal.mk (V b) = Cardinal.continuum := by
    intro i
    have hA : Cardinal.mk ((s i)ᶜ \ Qall : Set ℝ) = Cardinal.continuum :=
      mk_diff_countable_eq_continuum (hbig i) hQcount
    have hsub : (s i)ᶜ \ Qall ⊆ ⋃ b ∈ Finset.univ.filter (fun b : Fin m → Bool => b i = true), V b := by
      intro x hx
      refine Set.mem_biUnion (x := fun j => decide (x ∈ (s j)ᶜ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hx.1⟩) ?_
      refine ⟨hx.2, fun j => ?_⟩
      simp
    obtain ⟨b, hb, hmk⟩ := hfin_union_big _ _ hsub (le_of_eq hA.symm)
    exact ⟨b, (Finset.mem_filter.mp hb).2, hmk⟩
  have hex_rem : ∃ b : Fin m → Bool, Cardinal.mk (V b) = Cardinal.continuum := by
    have hA : Cardinal.mk (Set.univ \ Qall : Set ℝ) = Cardinal.continuum :=
      mk_diff_countable_eq_continuum (by simp [Cardinal.mk_real]) hQcount
    have hsub : Set.univ \ Qall ⊆ ⋃ b ∈ (Finset.univ : Finset (Fin m → Bool)), V b := by
      intro x hx
      refine Set.mem_biUnion (Finset.mem_univ (fun j => decide (x ∈ (s j)ᶜ))) ?_
      exact ⟨hx.2, fun j => by simp⟩
    obtain ⟨b, _, hmk⟩ := hfin_union_big _ _ hsub (le_of_eq hA.symm)
    exact ⟨b, hmk⟩
  -- For any b with #(V b) = continuum, split V b into (m + 1) disjoint continuum pieces
  have hsplit : ∀ b : Fin m → Bool, Cardinal.mk (V b) = Cardinal.continuum →
      Nonempty (V b ≃ Fin (m + 1) × ℝ) := by
    intro b hmk
    rw [← Cardinal.eq]
    rw [hmk, Cardinal.mk_prod, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.mk_real,
      Cardinal.lift_natCast, Cardinal.lift_id]
    have h2 : ((m + 1 : ℕ) : Cardinal.{0}) ≤ Cardinal.continuum :=
      le_of_lt (lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := m + 1)) Cardinal.aleph0_le_continuum)
    symm
    exact Cardinal.mul_eq_right Cardinal.aleph0_le_continuum h2 (by exact_mod_cast Nat.succ_ne_zero m)
  let piece : (b : Fin m → Bool) → (Cardinal.mk (V b) = Cardinal.continuum) → Fin (m + 1) → Set ℝ :=
    fun b hmk k =>
      let e := (hsplit b hmk).some
      Subtype.val '' (e.symm '' ({k} ×ˢ Set.univ))
  have hpiece_sub : ∀ b hmk k, piece b hmk k ⊆ V b := by
    intro b hmk k x hx
    rcases hx with ⟨y, _, rfl⟩
    exact y.2
  have hpiece_disj : ∀ b hmk k₁ k₂, k₁ ≠ k₂ → Disjoint (piece b hmk k₁) (piece b hmk k₂) := by
    intro b hmk k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨y₁, ⟨p₁, ⟨hp1, _⟩, hy1⟩, rfl⟩ ⟨y₂, ⟨p₂, ⟨hp2, _⟩, hy2⟩, hx2⟩
    have hy : y₁ = y₂ := Subtype.ext hx2.symm
    have hp : p₁ = p₂ := (hsplit b hmk).some.symm.injective (hy1.trans (hy.trans hy2.symm))
    subst hp
    exact hne (hp1.symm.trans hp2)
  have hpiece_mk : ∀ b hmk k, Cardinal.mk (piece b hmk k) = Cardinal.continuum := by
    intro b hmk k
    let e := (hsplit b hmk).some
    have hbij : Nonempty (ℝ ≃ piece b hmk k) := by
      let f : ℝ → piece b hmk k := fun r =>
        ⟨(e.symm (k, r)).1, ⟨e.symm (k, r), ⟨(k, r), ⟨rfl, trivial⟩, rfl⟩, rfl⟩⟩
      have hinj : Function.Injective f := by
        intro r₁ r₂ h
        have h1 : e.symm (k, r₁) = e.symm (k, r₂) :=
          Subtype.ext (congrArg (fun z : piece b hmk k => z.1) h)
        exact congrArg Prod.snd (e.symm.injective h1)
      have hsurj : Function.Surjective f := by
        rintro ⟨x, ⟨y, ⟨⟨k', r⟩, ⟨hk', _⟩, rfl⟩, rfl⟩⟩
        simp only [Set.mem_singleton_iff] at hk'
        subst hk'
        exact ⟨r, rfl⟩
      exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩⟩
    rw [← Cardinal.mk_congr hbij.some, Cardinal.mk_real]
  let bOf : Fin m → (Fin m → Bool) := fun i => (hex_bi i).choose
  let hbOf_true : ∀ i, bOf i i = true := fun i => (hex_bi i).choose_spec.1
  let hbOf_mk : ∀ i, Cardinal.mk (V (bOf i)) = Cardinal.continuum := fun i => (hex_bi i).choose_spec.2
  let bRem : Fin m → Bool := hex_rem.choose
  let hbRem_mk : Cardinal.mk (V bRem) = Cardinal.continuum := hex_rem.choose_spec
  let R : Fin m → Set ℝ := fun i => piece (bOf i) (hbOf_mk i) i.castSucc
  let L : Set ℝ := piece bRem hbRem_mk (Fin.last m)
  refine ⟨R, L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have hxV := hpiece_sub (bOf i) (hbOf_mk i) i.castSucc hx
    exact ⟨(hxV.2 i).mpr (hbOf_true i), hxV.1⟩
  · intro x hx
    exact (hpiece_sub bRem hbRem_mk (Fin.last m) hx).1
  · intro i j hij
    by_cases hbeq : bOf i = bOf j
    · dsimp only [R]
      have hcast : ∀ b' (h' : Cardinal.mk (V b') = Cardinal.continuum),
          bOf i = b' → Disjoint (piece (bOf i) (hbOf_mk i) i.castSucc) (piece b' h' j.castSucc) := by
        rintro _ h' rfl
        exact hpiece_disj (bOf i) (hbOf_mk i) i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective m h))
      exact hcast (bOf j) (hbOf_mk j) hbeq
    · exact (hV_disj (bOf i) (bOf j) hbeq).mono
        (hpiece_sub (bOf i) (hbOf_mk i) i.castSucc) (hpiece_sub (bOf j) (hbOf_mk j) j.castSucc)
  · intro i
    by_cases hbeq : bOf i = bRem
    · dsimp only [R, L]
      have hcast : ∀ b' (h' : Cardinal.mk (V b') = Cardinal.continuum),
          bOf i = b' → Disjoint (piece (bOf i) (hbOf_mk i) i.castSucc) (piece b' h' (Fin.last m)) := by
        rintro _ h' rfl
        exact hpiece_disj (bOf i) (hbOf_mk i) i.castSucc (Fin.last m) (Fin.castSucc_ne_last i)
      exact hcast bRem hbRem_mk hbeq
    · exact (hV_disj (bOf i) bRem hbeq).mono
        (hpiece_sub (bOf i) (hbOf_mk i) i.castSucc) (hpiece_sub bRem hbRem_mk (Fin.last m))
  · intro i; exact hpiece_mk (bOf i) (hbOf_mk i) i.castSucc
  · exact hpiece_mk bRem hbRem_mk (Fin.last m)

private lemma not_isGδ_rat_range : ¬ IsGδ (Set.range ((↑) : ℚ → ℝ)) := by
  intro hG
  have hdense_inter : Dense (Set.range ((↑) : ℚ → ℝ) ∩ {x : ℝ | Irrational x}) := by
    have h := dense_sInter_of_Gδ (S := {Set.range ((↑) : ℚ → ℝ), {x : ℝ | Irrational x}})
      (by
        rintro s (rfl | rfl)
        · exact hG
        · exact IsGδ.setOfPred_irrational)
      (by simp)
      (by
        rintro s (rfl | rfl)
        · exact Rat.denseRange_cast
        · exact dense_irrational)
    simpa [Set.sInter_pair] using h
  have hemp : Set.range ((↑) : ℚ → ℝ) ∩ {x : ℝ | Irrational x} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨q, rfl⟩ hirr
    exact hirr ⟨q, rfl⟩
  rw [hemp] at hdense_inter
  have hne : (∅ : Set ℝ).Nonempty := hdense_inter.nonempty
  exact Set.not_nonempty_empty hne

private lemma polish_transport {X Y : Type*} [tY : TopologicalSpace Y] [PolishSpace Y]
    (e : X ≃ Y) :
    ∃ tX : TopologicalSpace X, @PolishSpace X tX ∧
      ∀ A : Set X, @IsGδ X tX A → IsGδ (e '' A) := by
  let tX : TopologicalSpace X := TopologicalSpace.induced e tY
  let hHomeo : @Homeomorph X Y tX tY :=
    { toEquiv := e
      continuous_toFun := @continuous_induced_dom X Y e tY
      continuous_invFun := by
        let : TopologicalSpace X := tX
        rw [continuous_induced_rng]
        have hcomp : (fun y => e (e.symm y)) = id := funext fun y => e.apply_symm_apply y
        change Continuous (fun y => e (e.symm y))
        rw [hcomp]
        exact continuous_id }
  have hPolish : @PolishSpace X tX := by
    let : TopologicalSpace X := tX
    exact hHomeo.isClosedEmbedding.polishSpace
  refine ⟨tX, hPolish, fun A hAG => ?_⟩
  let : TopologicalSpace X := tX
  rw [Equiv.image_eq_preimage_symm]
  exact hAG.preimage hHomeo.continuous_invFun

private lemma not_isGδ_prod_of_slice_eq_rat {m : ℕ} (S : Set (Fin (m + 1) × ℝ))
    (k : Fin (m + 1)) (hS : IsGδ S)
    (hslice : (fun r : ℝ => (k, r)) ⁻¹' S = Set.range ((↑) : ℚ → ℝ)) : False := by
  have hι : Continuous (fun r : ℝ => (k, r)) := continuous_const.prodMk continuous_id
  have hpre : IsGδ ((fun r : ℝ => (k, r)) ⁻¹' S) := hS.preimage hι
  rw [hslice] at hpre
  exact not_isGδ_rat_range hpre

private lemma exists_polish_avoiding_finset (F : Finset (Set ℝ)) (hF : ∀ s ∈ F, s ∉ G0) :
    ∃ t : TopologicalSpace ℝ, @PolishSpace ℝ t ∧
      (∀ s ∈ G0, @IsGδ ℝ t s) ∧ (∀ s ∈ F, ¬ @IsGδ ℝ t s) := by
  let Fbig : Finset (Set ℝ) := F.filter fun s => Cardinal.continuum ≤ Cardinal.mk (sᶜ : Set ℝ)
  let m : ℕ := Fbig.card
  let enum : Fin m ≃ Fbig := (Fintype.equivFinOfCardEq (Fintype.card_coe Fbig)).symm
  let s : Fin m → Set ℝ := fun i => (enum i).1
  have hs_mem : ∀ i, s i ∈ F := fun i => (Finset.mem_filter.mp (enum i).2).1
  have hs_big : ∀ i, Cardinal.continuum ≤ Cardinal.mk ((s i)ᶜ : Set ℝ) := fun i =>
    (Finset.mem_filter.mp (enum i).2).2
  have hs_inf : ∀ i, (s i).Infinite := fun i => fun hfin => hF (s i) (hs_mem i) (Or.inl hfin)
  obtain ⟨Q, hQsub, hQdisj, hQnat⟩ := exists_disjoint_countable_subsets s hs_inf
  let Qall : Set ℝ := ⋃ i : Fin m, Q i
  have hQall_count : Qall.Countable := Set.countable_iUnion fun i => by
    have : Countable (Q i) := (hQnat i).some.countable_iff.mpr inferInstance
    exact Set.countable_coe_iff.mp inferInstance
  obtain ⟨R, L, hRsub, hLsub, hRdisj, hRLdisj, hRmk, hLmk⟩ :=
    exists_disjoint_continuum_subsets s Qall hQall_count hs_big
  -- Build a bijection e : ℝ ≃ Fin (m + 1) × ℝ
  let P : Fin (m + 1) → Set ℝ := fun k =>
    if hk : k.1 < m then Q ⟨k.1, hk⟩ ∪ R ⟨k.1, hk⟩
    else (⋃ i : Fin m, Q i ∪ R i)ᶜ
  have hP_disj : ∀ k₁ k₂ : Fin (m + 1), k₁ ≠ k₂ → Disjoint (P k₁) (P k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    dsimp only [P] at hx1 hx2
    by_cases h1 : k₁.1 < m <;> by_cases h2 : k₂.1 < m
    · simp only [h1, h2, ↓reduceDIte] at hx1 hx2
      have hij : (⟨k₁.1, h1⟩ : Fin m) ≠ ⟨k₂.1, h2⟩ :=
        fun h => hne (Fin.ext (congrArg (fun z : Fin m => z.1) h))
      rcases hx1 with hq1 | hr1 <;> rcases hx2 with hq2 | hr2
      · exact Set.disjoint_left.mp (hQdisj _ _ hij) hq1 hq2
      · exact (hRsub _ hr2).2 (Set.mem_iUnion.mpr ⟨_, hq1⟩)
      · exact (hRsub _ hr1).2 (Set.mem_iUnion.mpr ⟨_, hq2⟩)
      · exact Set.disjoint_left.mp (hRdisj _ _ hij) hr1 hr2
    · simp only [h1, h2, ↓reduceDIte] at hx1 hx2
      exact hx2 (Set.mem_iUnion.mpr ⟨⟨k₁.1, h1⟩, hx1⟩)
    · simp only [h1, h2, ↓reduceDIte] at hx1 hx2
      exact hx1 (Set.mem_iUnion.mpr ⟨⟨k₂.1, h2⟩, hx2⟩)
    · exact hne (Fin.ext (by omega))
  have hP_cover : ∀ x : ℝ, ∃ k : Fin (m + 1), x ∈ P k := by
    intro x
    by_cases hx : x ∈ ⋃ i : Fin m, Q i ∪ R i
    · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      refine ⟨i.castSucc, ?_⟩
      simp only [P, Fin.val_castSucc, i.2, ↓reduceDIte]
      exact hi
    · refine ⟨Fin.last m, ?_⟩
      simp only [P, Fin.val_last, lt_irrefl, ↓reduceDIte]
      exact hx
  -- Equiv on each piece P k ≃ ℝ
  have hQ_rat : ∀ i : Fin m, Nonempty (Q i ≃ Set.range ((↑) : ℚ → ℝ)) := by
    intro i
    have h1 : Nonempty (ℕ ≃ ℚ) := ⟨(Cardinal.eq.mp (by simp)).some⟩
    have h2 : Nonempty (ℚ ≃ Set.range ((↑) : ℚ → ℝ)) := ⟨Equiv.ofInjective _ Rat.cast_injective⟩
    exact ⟨(hQnat i).some.trans (h1.some.trans h2.some)⟩
  have hR_irr : ∀ i : Fin m, Nonempty (R i ≃ {x : ℝ | Irrational x}) := by
    intro i
    rw [← Cardinal.eq, hRmk i]
    have hEq : {x : ℝ | Irrational x} = (Set.univ : Set ℝ) \ Set.range ((↑) : ℚ → ℝ) := by
      ext x; simp [Irrational]
    rw [hEq]
    symm
    exact mk_diff_countable_eq_continuum (by simp [Cardinal.mk_real]) (Set.countable_range _)
  have hQR_disj : ∀ i : Fin m, Disjoint (Q i) (R i) := by
    intro i
    rw [Set.disjoint_left]
    intro x hq hr
    exact (hRsub i hr).2 (Set.mem_iUnion.mpr ⟨i, hq⟩)
  have hpiece_eq : ∀ i : Fin m,
      ∃ f : (Q i ∪ R i : Set ℝ) ≃ ℝ, ∀ x : (Q i ∪ R i : Set ℝ),
        f x ∈ Set.range ((↑) : ℚ → ℝ) ↔ x.1 ∈ Q i := by
    intro i
    let eQ := (hQ_rat i).some
    let eR := (hR_irr i).some
    let fFun : (Q i ∪ R i : Set ℝ) → ℝ := fun x =>
      if hx : x.1 ∈ Q i then (eQ ⟨x.1, hx⟩).1
      else (eR ⟨x.1, x.2.resolve_left hx⟩).1
    let gFun : ℝ → (Q i ∪ R i : Set ℝ) := fun y =>
      if hy : y ∈ Set.range ((↑) : ℚ → ℝ) then ⟨(eQ.symm ⟨y, hy⟩).1, Or.inl (eQ.symm ⟨y, hy⟩).2⟩
      else ⟨(eR.symm ⟨y, hy⟩).1, Or.inr (eR.symm ⟨y, hy⟩).2⟩
    have hfg : Function.LeftInverse gFun fFun := by
      intro x
      dsimp only [fFun, gFun]
      by_cases hx : x.1 ∈ Q i
      · simp only [hx, ↓reduceDIte, (eQ ⟨x.1, hx⟩).2]
        apply Subtype.ext
        simp
      · have hnotrat : (eR ⟨x.1, x.2.resolve_left hx⟩).1 ∉ Set.range ((↑) : ℚ → ℝ) :=
          (eR ⟨x.1, x.2.resolve_left hx⟩).2
        simp only [hx, ↓reduceDIte, hnotrat]
        apply Subtype.ext
        simp
    have hgf : Function.RightInverse gFun fFun := by
      intro y
      dsimp only [fFun, gFun]
      by_cases hy : y ∈ Set.range ((↑) : ℚ → ℝ)
      · simp only [hy, ↓reduceDIte, (eQ.symm ⟨y, hy⟩).2]
        simp
      · have hnotQ : (eR.symm ⟨y, hy⟩).1 ∉ Q i := fun hq =>
          Set.disjoint_left.mp (hQR_disj i) hq (eR.symm ⟨y, hy⟩).2
        simp only [hy, ↓reduceDIte, hnotQ]
        simp
    refine ⟨⟨fFun, gFun, hfg, hgf⟩, fun x => ?_⟩
    dsimp only [Equiv.coe_fn_mk, fFun]
    by_cases hx : x.1 ∈ Q i
    · simp only [hx, ↓reduceDIte, iff_true]
      exact (eQ ⟨x.1, hx⟩).2
    · simp only [hx, ↓reduceDIte, iff_false]
      exact (eR ⟨x.1, x.2.resolve_left hx⟩).2
  have hrem_eq : Nonempty (P (Fin.last m) ≃ ℝ) := by
    rw [← Cardinal.eq, Cardinal.mk_real]
    apply le_antisymm
    · calc Cardinal.mk (P (Fin.last m)) ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le _
        _ = Cardinal.continuum := Cardinal.mk_real
    · rw [← hLmk]
      refine Cardinal.mk_le_mk_of_subset fun x hxL => ?_
      simp only [P, Fin.val_last, lt_irrefl, ↓reduceDIte, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_union, not_exists, not_or]
      intro i
      refine ⟨fun hq => hLsub hxL (Set.mem_iUnion.mpr ⟨i, hq⟩),
        fun hr => Set.disjoint_left.mp (hRLdisj i) hr hxL⟩
  let ePiece : ∀ k : Fin (m + 1), P k ≃ ℝ := fun k =>
    if hk : k.1 < m then
      (Equiv.setCongr (by simp [P, hk])).trans (hpiece_eq ⟨k.1, hk⟩).choose
    else
      (Equiv.setCongr (by
        have hkm : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        subst hkm; rfl)).trans hrem_eq.some
  let toProd : ℝ → Fin (m + 1) × ℝ := fun x =>
    let k := (hP_cover x).choose
    (k, ePiece k ⟨x, (hP_cover x).choose_spec⟩)
  let fromProd : Fin (m + 1) × ℝ → ℝ := fun p => ((ePiece p.1).symm p.2).1
  have huniq_k : ∀ x k, x ∈ P k → (hP_cover x).choose = k := by
    intro x k hxk
    by_contra hne
    exact Set.disjoint_left.mp (hP_disj _ _ hne) (hP_cover x).choose_spec hxk
  have hleft : Function.LeftInverse fromProd toProd := by
    intro x
    dsimp only [toProd, fromProd]
    simp
  have hright : Function.RightInverse fromProd toProd := by
    rintro ⟨k, r⟩
    dsimp only [toProd, fromProd]
    have hmem : ((ePiece k).symm r).1 ∈ P k := ((ePiece k).symm r).2
    have hk : (hP_cover ((ePiece k).symm r).1).choose = k := huniq_k _ k hmem
    refine Prod.ext hk ?_
    have hcast : ∀ k' (heq : k' = k) (h' : ((ePiece k).symm r).1 ∈ P k'),
        ePiece k' ⟨((ePiece k).symm r).1, h'⟩ = r := by
      rintro k' rfl h'
      exact (ePiece k').apply_symm_apply r
    exact hcast _ hk _
  let e : ℝ ≃ Fin (m + 1) × ℝ := ⟨toProd, fromProd, hleft, hright⟩
  obtain ⟨t, hPolish, hmap_isGδ⟩ := polish_transport e
  refine ⟨t, hPolish, G0_subset_polish hPolish, ?_⟩
  intro A hAF hAG
  by_cases hAbig : Cardinal.continuum ≤ Cardinal.mk (Aᶜ : Set ℝ)
  · have hA_mem : A ∈ Fbig := Finset.mem_filter.mpr ⟨hAF, hAbig⟩
    let i : Fin m := enum.symm ⟨A, hA_mem⟩
    have hs_eq : s i = A := by
      dsimp only [s, i]
      exact congrArg Subtype.val (enum.apply_symm_apply ⟨A, hA_mem⟩)
    have hpre_eq : (fun r : ℝ => (i.castSucc, r)) ⁻¹' (e '' A) = Set.range ((↑) : ℚ → ℝ) := by
      ext r
      simp only [Set.mem_preimage, Set.mem_image]
      have hfrom : fromProd (i.castSucc, r) ∈ P i.castSucc := ((ePiece i.castSucc).symm r).2
      have hmem_iff : (∃ x ∈ A, e x = (i.castSucc, r)) ↔ fromProd (i.castSucc, r) ∈ A := by
        constructor
        · rintro ⟨x, hxA, hxEq⟩
          have hx : x = fromProd (i.castSucc, r) := by
            have h1 := congrArg fromProd hxEq
            simpa [e, hleft x] using h1
          rwa [← hx]
        · intro h
          refine ⟨fromProd (i.castSucc, r), h, ?_⟩
          exact e.apply_symm_apply (i.castSucc, r)
      rw [hmem_iff]
      have hxP : fromProd (i.castSucc, r) ∈ Q i ∪ R i := by
        simpa [P, i.2] using hfrom
      have hspec := (hpiece_eq i).choose_spec ⟨fromProd (i.castSucc, r), hxP⟩
      have hsub_eq : (⟨fromProd (i.castSucc, r), hxP⟩ : (Q i ∪ R i : Set ℝ)) =
          (hpiece_eq i).choose.symm r := by
        apply Subtype.ext
        simp [fromProd, ePiece, i.2]
      have hval : (hpiece_eq i).choose ⟨fromProd (i.castSucc, r), hxP⟩ = r := by
        rw [hsub_eq]
        exact (hpiece_eq i).choose.apply_symm_apply r
      rw [hval] at hspec
      rw [hspec]
      constructor
      · intro hxA
        rcases hxP with hq | hr
        · exact hq
        · exfalso
          have hxnot : fromProd (i.castSucc, r) ∉ s i := (hRsub i hr).1
          rw [hs_eq] at hxnot
          exact hxnot hxA
      · intro hq
        rw [← hs_eq]
        exact hQsub i hq
    exact not_isGδ_prod_of_slice_eq_rat (e '' A) i.castSucc (hmap_isGδ A hAG) hpre_eq
  · have hAunc : ¬ Aᶜ.Countable := fun hc => hF A hAF (Or.inr hc)
    exact not_isGδ_of_compl_lt_continuum hPolish hAunc (lt_of_not_ge hAbig) hAG

/-! ### Part 4: Assembly for `OMA.S_mo_109191.main` -/

private lemma not_characterizable_of_G0 {P : Set (Set ℝ) → Prop}
    (hnot : ¬ P G0)
    (havoid : ∀ F : Finset (Set ℝ), (∀ s ∈ F, s ∉ G0) →
      ∃ G' : Set (Set ℝ), P G' ∧ G0 ⊆ G' ∧ ∀ s ∈ F, s ∉ G') :
    ¬ Characterizable P := by
  rintro ⟨rules, hrules⟩
  have hfail : ¬ ∀ rule ∈ rules, Satisfies G0 rule := fun h => hnot ((hrules G0).mpr h)
  push Not at hfail
  rcases hfail with ⟨rule, hrule_mem, hrule_fail⟩
  unfold Satisfies at hrule_fail
  push Not at hrule_fail
  rcases hrule_fail with ⟨hprem, hconc⟩
  obtain ⟨G', hPG', hsub, hdisj⟩ := havoid rule.conclusions hconc
  have hsat := (hrules G').mp hPG' rule hrule_mem
  rcases hsat (hprem.trans hsub) with ⟨s, hsconc, hsG'⟩
  exact hdisj s hsconc hsG'

private lemma main_proof : type_of% @OMA.S_mo_109191.main := by
  constructor
  · intro hAll
    refine not_characterizable_of_G0 not_realizable_G0 (fun F hF => ?_) (hAll ℝ)
    obtain ⟨t, _, hG0, hFnot⟩ := exists_polish_avoiding_finset F hF
    exact ⟨{s : Set ℝ | @IsGδ ℝ t s}, ⟨t, fun _ => Iff.rfl⟩, hG0, hFnot⟩
  · intro hAll
    refine not_characterizable_of_G0 not_polishRealizable_G0 (fun F hF => ?_) (hAll ℝ)
    obtain ⟨t, hPolish, hG0, hFnot⟩ := exists_polish_avoiding_finset F hF
    exact ⟨{s : Set ℝ | @IsGδ ℝ t s}, ⟨t, hPolish, fun _ => Iff.rfl⟩, hG0, hFnot⟩

end OMA.S_mo_109191.Proof

theorem OMA.solution : type_of% @OMA.S_mo_109191.main :=
  OMA.S_mo_109191.Proof.main_proof
