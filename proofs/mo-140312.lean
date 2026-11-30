import OMAStatements.S_mo_140312

open Cardinal Ordinal Set

namespace MO140312

/-! ### Part 1: Cardinals and ordinals -/

abbrev I : Type := (Ordinal.omega 1).ToType

noncomputable def ordOf (a : I) : Ordinal.{0} := (Ordinal.ToType.toOrd a).1

lemma ordOf_lt (a : I) : ordOf a < Ordinal.omega 1 := (Ordinal.ToType.toOrd a).2

noncomputable def kap (a : I) (n : ℕ) : Cardinal.{0} :=
  Cardinal.aleph (ordOf a * Ordinal.omega0 + (n : Ordinal) + 1)

lemma kap_isRegular (a : I) (n : ℕ) : (kap a n).IsRegular :=
  Cardinal.isRegular_aleph_add_one _

lemma kap_strictMono (a : I) : StrictMono (kap a) := by
  intro m n hmn
  unfold kap
  rw [Cardinal.aleph_lt_aleph]
  have h1 : (m : Ordinal) < (n : Ordinal) := Nat.cast_lt.2 hmn
  have h2 : ordOf a * Ordinal.omega0 + (m : Ordinal) <
      ordOf a * Ordinal.omega0 + (n : Ordinal) :=
    add_lt_add_right h1 _
  simpa only [← Order.succ_eq_add_one] using Order.succ_lt_succ h2

lemma aleph0_lt_kap (a : I) (n : ℕ) : Cardinal.aleph0 < kap a n := by
  unfold kap
  rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]
  exact lt_of_le_of_lt zero_le (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ _)

lemma kap_idx_lt_omega1 (a : I) (n : ℕ) :
    ordOf a * Ordinal.omega0 + (n : Ordinal) + 1 < Ordinal.omega 1 := by
  rw [← Cardinal.ord_aleph 1, Cardinal.lt_ord]
  have h1 : (ordOf a).card < Cardinal.aleph 1 := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph 1]
    exact ordOf_lt a
  have hω : (Ordinal.omega0).card < Cardinal.aleph 1 := by
    rw [Ordinal.card_omega0, ← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]
    exact zero_lt_one
  have hn : ((n : Ordinal)).card < Cardinal.aleph 1 := by
    rw [Ordinal.card_nat]
    exact (Cardinal.natCast_lt_aleph0 (n := n)).trans (by
      rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]; exact zero_lt_one)
  have hone : (1 : Ordinal).card < Cardinal.aleph 1 := by simp
  have hinf : Cardinal.aleph0 ≤ Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero, Cardinal.aleph_le_aleph]; exact zero_le_one
  simp only [Ordinal.card_add, Ordinal.card_mul]
  exact Cardinal.add_lt_of_lt hinf
    (Cardinal.add_lt_of_lt hinf (Cardinal.mul_lt_of_lt hinf h1 hω) hn) hone

noncomputable def lam (a : I) : Cardinal.{0} := ⨆ n : ℕ, kap a n

lemma kap_le_target (a : I) (n : ℕ) : kap a n ≤ Cardinal.aleph (Ordinal.omega 1) :=
  Cardinal.aleph_le_aleph.2 (kap_idx_lt_omega1 a n).le

lemma bddAbove_kap (a : I) : BddAbove (Set.range (kap a)) :=
  ⟨Cardinal.aleph (Ordinal.omega 1), by rintro _ ⟨n, rfl⟩; exact kap_le_target a n⟩

lemma kap_lt_lam (a : I) (n : ℕ) : kap a n < lam a :=
  (kap_strictMono a (Nat.lt_succ_self n)).trans_le (le_ciSup (bddAbove_kap a) (n + 1))

lemma aleph0_lt_lam (a : I) : Cardinal.aleph0 < lam a :=
  (aleph0_lt_kap a 0).trans (kap_lt_lam a 0)

lemma lam_le_target (a : I) : lam a ≤ Cardinal.aleph (Ordinal.omega 1) :=
  ciSup_le (kap_le_target a)

lemma bddAbove_lam : BddAbove (Set.range lam) :=
  ⟨Cardinal.aleph (Ordinal.omega 1), by rintro _ ⟨a, rfl⟩; exact lam_le_target a⟩

lemma isSuccLimit_omega1 : Order.IsSuccLimit (Ordinal.omega 1) := by
  rw [← Cardinal.ord_aleph 1]
  exact Cardinal.isSuccLimit_ord (by rw [← Cardinal.aleph_zero, Cardinal.aleph_le_aleph]; exact zero_le_one)

lemma iSup_lam_eq_target : (⨆ a : I, lam a) = Cardinal.aleph (Ordinal.omega 1) := by
  apply le_antisymm (ciSup_le' lam_le_target)
  rw [Cardinal.isNormal_aleph.apply_of_isSuccLimit isSuccLimit_omega1]
  refine ciSup_le' fun β => ?_
  let a : I := Ordinal.ToType.mk β
  have ha : ordOf a = β.1 := by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk β)).1 = β.1
    simp
  have hβ : β.1 ≤ ordOf a * Ordinal.omega0 + (0 : ℕ) + 1 := by
    rw [ha]
    have hmul : β.1 ≤ β.1 * Ordinal.omega0 := Ordinal.le_mul_left β.1 Ordinal.omega0_pos
    exact hmul.trans (by simp)
  exact (Cardinal.aleph_le_aleph.2 hβ).trans ((kap_lt_lam a 0).le.trans (le_ciSup bddAbove_lam a))

lemma aleph0_lt_cof_target :
    Cardinal.aleph0 < (Cardinal.aleph (Ordinal.omega 1)).ord.cof := by
  rw [Cardinal.ord_aleph, Ordinal.cof_omega isSuccLimit_omega1, Cardinal.cof_omega_one]
  rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]
  exact zero_lt_one

lemma exists_lt_kap_of_isRegular {a : I} {τ : Cardinal.{0}}
    (hτ : τ.IsRegular) (hτ0 : Cardinal.aleph0 < τ) (hle : τ ≤ lam a) :
    ∃ m : ℕ, τ < kap a m := by
  by_contra! h
  have hlt : ∀ n : ℕ, kap a n < τ := fun n =>
    (kap_strictMono a (Nat.lt_succ_self n)).trans_le (h (n + 1))
  have hsup : lam a < τ := by
    apply Cardinal.iSup_lt_of_lt_cof_ord _ hlt
    rw [hτ.cof_ord, Cardinal.mk_nat]
    exact hτ0
  exact hsup.not_ge hle

/-! ### Part 2: Downward-closed topology on `WithTop α` -/

noncomputable instance instTopDownWT (a : I) (n : ℕ) :
    TopologicalSpace (WithTop (kap a n).ord.ToType) where
  IsOpen U := IsLowerSet U
  isOpen_univ := isLowerSet_univ
  isOpen_inter _ _ hU hV := hU.inter hV
  isOpen_sUnion _ hℱ := isLowerSet_sUnion hℱ

lemma downTop_isOpen_Iio {a : I} {n : ℕ} (γ : WithTop (kap a n).ord.ToType) :
    IsOpen (Set.Iio γ) :=
  fun _ _ hxy hy => hxy.trans_lt hy

lemma downTop_isOpen_eq_univ_or_Iio {a : I} {n : ℕ}
    {U : Set (WithTop (kap a n).ord.ToType)} (hU : IsOpen U) :
    U = Set.univ ∨ ∃ γ : WithTop (kap a n).ord.ToType, U = Set.Iio γ := by
  by_cases htop : (⊤ : WithTop (kap a n).ord.ToType) ∈ U
  · left
    ext x
    simp only [Set.mem_univ, iff_true]
    exact hU le_top htop
  · right
    let α := (kap a n).ord.ToType
    let S : Set α := {x : α | (x : WithTop α) ∉ U}
    by_cases hS : S.Nonempty
    · let wf : WellFounded ((· < ·) : α → α → Prop) := wellFounded_lt
      refine ⟨(wf.min S hS : WithTop α), ?_⟩
      ext x
      cases x with
      | top =>
        simp [htop]
      | coe y =>
        simp only [Set.mem_Iio, WithTop.coe_lt_coe]
        constructor
        · intro hy
          by_contra hge
          push Not at hge
          have hmin : (wf.min S hS : WithTop α) ∉ U := wf.min_mem S hS
          exact hmin (hU (WithTop.coe_le_coe.2 hge) hy)
        · intro hlt
          by_contra hy
          exact wf.not_lt_min S hy hlt
    · refine ⟨⊤, ?_⟩
      ext x
      cases x with
      | top => simp [htop]
      | coe y =>
        have hy : (y : WithTop α) ∈ U := by
          by_contra h
          exact hS ⟨y, h⟩
        simp [hy, WithTop.coe_lt_top]

/-! ### Part 3: Downward-closed Miščenko piece `M a` -/

abbrev PiSpace (a : I) : Type := ∀ n : ℕ, WithTop (kap a n).ord.ToType

abbrev M (a : I) : Type := {x : PiSpace a // ∃ m : ℕ, ∀ n ≥ m, x n ≠ ⊤}

lemma piSpace_isOpen_downward {a : I} {U : Set (PiSpace a)} (hU : IsOpen U)
    {x y : PiSpace a} (hxy : ∀ n, x n ≤ y n) (hy : y ∈ U) : x ∈ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨F, u, hu, hFU⟩ := hU y hy
  refine hFU fun n hn => (hu n hn).1 (hxy n) (hu n hn).2

lemma M_isOpen_downward {a : I} {V : Set (M a)} (hV : IsOpen V)
    {x y : M a} (hxy : ∀ n, x.1 n ≤ y.1 n) (hy : y ∈ V) : x ∈ V := by
  rw [isOpen_induced_iff] at hV
  obtain ⟨U, hU, rfl⟩ := hV
  exact piSpace_isOpen_downward hU hxy hy

abbrev BIdx (a : I) : Type := Finset (Σ n : ℕ, WithTop (kap a n).ord.ToType)

def basicOpen (a : I) (b : BIdx a) : Set (PiSpace a) :=
  {x : PiSpace a | ∀ p ∈ b, x p.1 < p.2}

lemma exists_basicOpen {a : I} {U : Set (PiSpace a)} (hU : IsOpen U)
    {y : PiSpace a} (hy : y ∈ U) :
    ∃ b : BIdx a, y ∈ basicOpen a b ∧ basicOpen a b ⊆ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨F, u, hu, hFU⟩ := hU y hy
  classical
  have hchoice : ∀ n : ℕ, n ∈ F → u n ≠ Set.univ →
      ∃ γ : WithTop (kap a n).ord.ToType, u n = Set.Iio γ := by
    intro n hn hne
    rcases downTop_isOpen_eq_univ_or_Iio (hu n hn).1 with h | h
    · exact (hne h).elim
    · exact h
  let F' := F.filter (fun n => u n ≠ Set.univ)
  let γ : ∀ n : ℕ, WithTop (kap a n).ord.ToType := fun n =>
    if h : n ∈ F ∧ u n ≠ Set.univ then (hchoice n h.1 h.2).choose else ⊤
  let b : BIdx a := F'.image (fun n => ⟨n, γ n⟩)
  refine ⟨b, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.1 hp with ⟨n, hn, rfl⟩
    have hn' : n ∈ F ∧ u n ≠ Set.univ := Finset.mem_filter.1 hn
    have hγ : u n = Set.Iio (γ n) := by
      simp only [γ, dif_pos hn']
      exact (hchoice n hn'.1 hn'.2).choose_spec
    have hy_mem : y n ∈ u n := (hu n hn'.1).2
    rw [hγ] at hy_mem
    exact hy_mem
  · intro x hx
    refine hFU fun n hn => ?_
    by_cases hne : u n = Set.univ
    · simp [hne]
    · have hn' : n ∈ F ∧ u n ≠ Set.univ := ⟨hn, hne⟩
      have hmem : (⟨n, γ n⟩ : Σ k : ℕ, WithTop (kap a k).ord.ToType) ∈ b :=
        Finset.mem_image.2 ⟨n, Finset.mem_filter.2 hn', rfl⟩
      have hγ : u n = Set.Iio (γ n) := by
        simp only [γ, dif_pos hn']
        exact (hchoice n hn'.1 hn'.2).choose_spec
      rw [hγ]
      exact hx _ hmem

lemma mk_BIdx_le (a : I) : Cardinal.mk (BIdx a) ≤ lam a := by
  let S := Σ n : ℕ, WithTop (kap a n).ord.ToType
  have hinf : Infinite S :=
    Infinite.of_injective (fun n : ℕ => (⟨n, ⊤⟩ : S)) (fun _ _ h => by injection h)
  rw [Cardinal.mk_finset_of_infinite S, Cardinal.mk_sigma]
  have hterm : ∀ n : ℕ, Cardinal.mk (WithTop (kap a n).ord.ToType) ≤ lam a := by
    intro n
    have h1 : Cardinal.mk (WithTop (kap a n).ord.ToType) =
        Cardinal.mk (kap a n).ord.ToType + 1 := by
      rw [WithTop, Cardinal.mk_option]
    rw [h1, Cardinal.mk_toType, Cardinal.card_ord]
    exact (Cardinal.add_le_of_le (aleph0_lt_kap a n).le le_rfl
      (Cardinal.one_lt_aleph0.le.trans (aleph0_lt_kap a n).le)).trans (kap_lt_lam a n).le
  calc Cardinal.sum (fun n : ℕ => Cardinal.mk (WithTop (kap a n).ord.ToType))
      ≤ Cardinal.sum (fun _ : ℕ => lam a) := Cardinal.sum_le_sum _ _ hterm
    _ = Cardinal.mk ℕ * lam a := by simp [Cardinal.sum_const]
    _ = Cardinal.aleph0 * lam a := by rw [Cardinal.mk_nat]
    _ = lam a := Cardinal.aleph0_mul_eq (aleph0_lt_lam a).le

lemma M_subcover_le_lam (a : I) (C : Set (Set (M a)))
    (hC_open : ∀ U ∈ C, IsOpen U) (hC_cov : ⋃₀ C = Set.univ) :
    ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ lam a := by
  let B : Set (BIdx a) := {b : BIdx a | ∃ U ∈ C, Subtype.val ⁻¹' (basicOpen a b) ⊆ U}
  have hB : ∀ b : B, ∃ U ∈ C, Subtype.val ⁻¹' (basicOpen a b.1) ⊆ U := fun b => b.2
  choose U_of hU_mem hU_sub using hB
  refine ⟨Set.range U_of, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact hU_mem b
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃₀ C := by rw [hC_cov]; trivial
    rcases hx with ⟨U, hUC, hxU⟩
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.1 (hC_open U hUC)
    obtain ⟨b, hxb, hbV⟩ := exists_basicOpen hV_open hxU
    have hbB : b ∈ B := ⟨Subtype.val ⁻¹' V, hUC, Set.preimage_mono hbV⟩
    exact ⟨U_of ⟨b, hbB⟩, Set.mem_range_self _, hU_sub ⟨b, hbB⟩ hxb⟩
  · exact (Cardinal.mk_range_le).trans
      ((Cardinal.mk_subtype_le _).trans (mk_BIdx_le a))

/-! ### General criterion for linearly Lindelöf -/

lemma linearly_lindelof_of_increasing {Y : Type} [TopologicalSpace Y]
    (H : ∀ (τ : Cardinal.{0}), τ.IsRegular → Cardinal.aleph0 < τ →
      ∀ (V : τ.ord.ToType → Set Y), (∀ β, IsOpen (V β)) → Monotone V →
        (⋃ β, V β) = Set.univ → ∃ β, V β = Set.univ) :
    ∀ C : Set (Set Y), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ (Cardinal.mk S).ord.cof ≤ Cardinal.aleph0 := by
  intro C hC_open hC_cov
  let K : Set Cardinal.{0} := {μ | ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S = μ}
  have hKne : K.Nonempty := ⟨Cardinal.mk C, C, Subset.rfl, hC_cov, rfl⟩
  let μ := sInf K
  have hμ_mem : μ ∈ K := csInf_mem hKne
  obtain ⟨S, hSC, hScov, hSμ⟩ := hμ_mem
  refine ⟨S, hSC, hScov, ?_⟩
  rw [hSμ]
  by_contra hlt
  push Not at hlt
  let τ : Cardinal.{0} := μ.ord.cof
  have hlim : Order.IsSuccLimit μ.ord := by
    rw [← Ordinal.one_lt_cof_iff]
    exact Cardinal.one_lt_aleph0.trans hlt
  have hτ_reg : τ.IsRegular := Cardinal.isRegular_cof hlim
  have hmk : Cardinal.mk μ.ord.ToType = Cardinal.mk S := by
    rw [Cardinal.mk_toType, Cardinal.card_ord, hSμ]
  obtain ⟨e⟩ := Cardinal.eq.1 hmk
  obtain ⟨T, hTcof, hTtype⟩ := Ordinal.exists_ord_cof_eq μ.ord.ToType
  rw [Ordinal.cof_toType] at hTtype
  have hTtype' : Ordinal.type ((· < ·) : T → T → Prop) = Ordinal.type ((· < ·) : τ.ord.ToType → τ.ord.ToType → Prop) := by
    rw [Ordinal.type_toType]
    exact hTtype
  obtain ⟨g_rel⟩ := Ordinal.type_eq.1 hTtype'.symm
  let g : τ.ord.ToType ≃o T := OrderIso.ofRelIsoLT g_rel
  let S_sub : τ.ord.ToType → Set (Set Y) :=
    fun β => (fun x : μ.ord.ToType => (e x).1) '' Set.Iio (g β).1
  let V : τ.ord.ToType → Set Y := fun β => ⋃₀ (S_sub β)
  have hV_open : ∀ β, IsOpen (V β) := by
    intro β
    refine isOpen_sUnion fun U hU => ?_
    rcases hU with ⟨x, _, rfl⟩
    exact hC_open _ (hSC (e x).2)
  have hV_mono : Monotone V := by
    intro β₁ β₂ hβ
    refine Set.sUnion_subset_sUnion (Set.image_mono ?_)
    exact Set.Iio_subset_Iio (Subtype.coe_le_coe.2 (g.monotone hβ))
  have hV_cov : (⋃ β, V β) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hy : y ∈ ⋃₀ S := by rw [hScov]; trivial
    rcases hy with ⟨U, hUS, hyU⟩
    let x : μ.ord.ToType := e.symm ⟨U, hUS⟩
    have hsucc_lt : (Ordinal.ToType.toOrd x).1 + 1 < μ.ord :=
      hlim.add_one_lt (Ordinal.ToType.toOrd x).2
    let x' : μ.ord.ToType := Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd x).1 + 1, hsucc_lt⟩
    have hxx' : x < x' := by
      rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
      change (Ordinal.ToType.toOrd x).1 < (Ordinal.ToType.mk.symm x').1
      simp only [x', OrderIso.symm_apply_apply]
      rw [← Order.succ_eq_add_one]
      exact Order.lt_succ _
    obtain ⟨t, htT, hxt⟩ := hTcof x'
    let β : τ.ord.ToType := g.symm ⟨t, htT⟩
    refine ⟨β, U, ⟨x, ?_, ?_⟩, hyU⟩
    · simp only [Set.mem_Iio, β, OrderIso.apply_symm_apply]
      exact hxx'.trans_le hxt
    · simp [x]
  obtain ⟨β, hVβ⟩ := H τ hτ_reg hlt V hV_open hV_mono hV_cov
  have hSsub_le : Cardinal.mk (S_sub β) < μ := by
    have h1 : Cardinal.mk (S_sub β) ≤ Cardinal.mk (Set.Iio (g β).1) := Cardinal.mk_image_le
    let f : Set.Iio (g β).1 → (Ordinal.ToType.toOrd (g β).1).1.ToType := fun y =>
      Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd y.1).1, Ordinal.ToType.mk.symm.lt_iff_lt.2 y.2⟩
    have hf_inj : Function.Injective f := by
      intro y₁ y₂ h
      have h' := Ordinal.ToType.mk.injective h
      have h'' : (Ordinal.ToType.toOrd y₁.1).1 = (Ordinal.ToType.toOrd y₂.1).1 :=
        congrArg (Subtype.val : Set.Iio (Ordinal.ToType.toOrd (g β).1).1 → Ordinal) h'
      exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h''))
    have h2 : Cardinal.mk (Set.Iio (g β).1) ≤ (Ordinal.ToType.toOrd (g β).1).1.card := by
      calc Cardinal.mk (Set.Iio (g β).1)
          ≤ Cardinal.mk (Ordinal.ToType.toOrd (g β).1).1.ToType := Cardinal.mk_le_of_injective hf_inj
        _ = (Ordinal.ToType.toOrd (g β).1).1.card := Cardinal.mk_toType _
    have h3 : (Ordinal.ToType.toOrd (g β).1).1.card < μ := by
      rw [← Cardinal.lt_ord]
      exact (Ordinal.ToType.toOrd (g β).1).2
    exact (h1.trans h2).trans_lt h3
  have hSsub_C : S_sub β ⊆ C := by
    rintro _ ⟨x, _, rfl⟩
    exact hSC (e x).2
  have hmin : μ ≤ Cardinal.mk (S_sub β) := csInf_le' ⟨S_sub β, hSsub_C, hVβ, rfl⟩
  exact hSsub_le.not_ge hmin

/-! ### Linearly Lindelöf for `M a` -/

lemma M_increasing_subcover (a : I) (τ : Cardinal.{0})
    (hτ : τ.IsRegular) (hτ0 : Cardinal.aleph0 < τ)
    (V : τ.ord.ToType → Set (M a)) (hV_open : ∀ β, IsOpen (V β))
    (hV_mono : Monotone V) (hV_cov : (⋃ β, V β) = Set.univ) :
    ∃ β, V β = Set.univ := by
  by_cases hlam : lam a < τ
  · have hcov : ⋃₀ (Set.range V) = Set.univ := by rw [Set.sUnion_range]; exact hV_cov
    have hopen : ∀ U ∈ Set.range V, IsOpen U := by rintro _ ⟨β, rfl⟩; exact hV_open β
    obtain ⟨S, hS_sub, hS_cov, hS_mk⟩ := M_subcover_le_lam a (Set.range V) hopen hcov
    have hidx : ∀ U : S, ∃ β : τ.ord.ToType, V β = U.1 := fun U => hS_sub U.2
    choose idx hidx_eq using hidx
    have hsup_lt : (⨆ U : S, (Ordinal.ToType.toOrd (idx U)).1) < τ.ord := by
      apply Ordinal.iSup_lt_of_lt_cof
      · rw [hτ.cof_ord]
        exact hS_mk.trans_lt hlam
      · intro U
        exact (Ordinal.ToType.toOrd (idx U)).2
    let β₀ : τ.ord.ToType := Ordinal.ToType.mk ⟨_, hsup_lt⟩
    refine ⟨β₀, Set.eq_univ_iff_forall.2 fun x => ?_⟩
    have hx : x ∈ ⋃₀ S := by rw [hS_cov]; trivial
    rcases hx with ⟨U, hUS, hxU⟩
    have hle : idx ⟨U, hUS⟩ ≤ β₀ := by
      rw [← Ordinal.ToType.mk.symm.le_iff_le]
      change (Ordinal.ToType.toOrd (idx ⟨U, hUS⟩)).1 ≤ _
      simp only [β₀, OrderIso.symm_apply_apply]
      exact le_ciSup Ordinal.bddAbove_of_small (⟨U, hUS⟩ : S)
    exact hV_mono hle (by rwa [hidx_eq ⟨U, hUS⟩])
  · push Not at hlam
    obtain ⟨m, hm⟩ := exists_lt_kap_of_isRegular hτ hτ0 hlam
    by_contra! hne
    have hp_ex : ∀ β : τ.ord.ToType, ∃ p : M a, p ∉ V β := fun β => by
      by_contra! hall
      exact hne β (Set.eq_univ_of_forall hall)
    choose p hp using hp_ex
    choose N_of hN_of using fun β => (p β).2
    have hexN : ∃ N : ℕ, m ≤ N ∧ ∀ β₀ : τ.ord.ToType, ∃ β : τ.ord.ToType, β₀ ≤ β ∧ N_of β ≤ N := by
      by_contra! hno
      have hno' : ∀ N : ℕ, ∃ β₀ : τ.ord.ToType, ∀ β : τ.ord.ToType, β₀ ≤ β → N < N_of β := by
        intro N
        obtain ⟨β₀, hβ₀⟩ := hno (max m N) (le_max_left m N)
        exact ⟨β₀, fun β hle => lt_of_le_of_lt (le_max_right m N) (hβ₀ β hle)⟩
      choose b hb using hno'
      have hsup_lt : (⨆ N : ℕ, (Ordinal.ToType.toOrd (b N)).1) < τ.ord := by
        apply Ordinal.iSup_lt_of_lt_cof
        · rw [hτ.cof_ord, Cardinal.mk_nat]; exact hτ0
        · intro N; exact (Ordinal.ToType.toOrd (b N)).2
      let βs : τ.ord.ToType := Ordinal.ToType.mk ⟨_, hsup_lt⟩
      have hle : b (N_of βs) ≤ βs := by
        rw [← Ordinal.ToType.mk.symm.le_iff_le]
        change (Ordinal.ToType.toOrd (b (N_of βs))).1 ≤ _
        simp only [βs, OrderIso.symm_apply_apply]
        exact le_ciSup Ordinal.bddAbove_of_small (N_of βs)
      exact (hb (N_of βs) βs hle).false
    obtain ⟨N, hmN, hJcof⟩ := hexN
    let J : Set τ.ord.ToType := {β | N_of β ≤ N}
    have hγ_ex : ∀ k : ℕ, N ≤ k →
        ∃ γ : (kap a k).ord.ToType, ∀ β : J, (p β.1).1 k ≤ (γ : WithTop (kap a k).ord.ToType) := by
      intro k hNk
      have hval : ∀ β : J, ∃ ξ : (kap a k).ord.ToType, (ξ : WithTop _) = (p β.1).1 k := by
        intro β
        have hne_top : (p β.1).1 k ≠ ⊤ := hN_of β.1 k (β.2.trans hNk)
        exact WithTop.ne_top_iff_exists.1 hne_top
      choose ξ hξ using hval
      have hsup_lt : (⨆ β : J, (Ordinal.ToType.toOrd (ξ β)).1) < (kap a k).ord := by
        apply Ordinal.iSup_lt_of_lt_cof
        · rw [(kap_isRegular a k).cof_ord]
          have hJ_le : Cardinal.mk J ≤ τ := by
            calc Cardinal.mk J ≤ Cardinal.mk τ.ord.ToType := Cardinal.mk_subtype_le _
              _ = τ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
          exact hJ_le.trans_lt (hm.trans_le ((kap_strictMono a).monotone (hmN.trans hNk)))
        · intro β; exact (Ordinal.ToType.toOrd (ξ β)).2
      let γ : (kap a k).ord.ToType := Ordinal.ToType.mk ⟨_, hsup_lt⟩
      refine ⟨γ, fun β => ?_⟩
      rw [← hξ β, WithTop.coe_le_coe, ← Ordinal.ToType.mk.symm.le_iff_le]
      change (Ordinal.ToType.toOrd (ξ β)).1 ≤ _
      simp only [γ, OrderIso.symm_apply_apply]
      exact le_ciSup Ordinal.bddAbove_of_small β
    choose γ hγ using hγ_ex
    let q_fn : PiSpace a := fun k => if hk : N ≤ k then (γ k hk : WithTop _) else ⊤
    let q : M a := ⟨q_fn, ⟨N, fun k hk => by simp [q_fn, hk]⟩⟩
    have hq_cov : q ∈ ⋃ β, V β := by rw [hV_cov]; trivial
    obtain ⟨β₀, hqβ₀⟩ := Set.mem_iUnion.1 hq_cov
    obtain ⟨β, hβ₀β, hβJ⟩ := hJcof β₀
    have hle_q : ∀ k : ℕ, (p β).1 k ≤ q.1 k := by
      intro k
      by_cases hk : N ≤ k
      · simp only [q, q_fn, dif_pos hk]
        exact hγ k hk ⟨β, hβJ⟩
      · simp only [q, q_fn, dif_neg hk]
        exact le_top
    have hpβ₀ : p β ∈ V β₀ := M_isOpen_downward (hV_open β₀) hle_q hqβ₀
    exact hp β (hV_mono hβ₀β hpβ₀)

lemma M_linearly_lindelof (a : I) :
    ∀ C : Set (Set (M a)), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ (Cardinal.mk S).ord.cof ≤ Cardinal.aleph0 :=
  linearly_lindelof_of_increasing (M_increasing_subcover a)

/-! ### Lower bound on Lindelöf degree of `M a` -/

def W (a : I) (m : ℕ) (γ : (kap a m).ord.ToType) : Set (M a) :=
  {x : M a | x.1 m < (γ : WithTop (kap a m).ord.ToType)}

lemma W_isOpen (a : I) (m : ℕ) (γ : (kap a m).ord.ToType) : IsOpen (W a m γ) := by
  have hcont : Continuous (fun x : M a => x.1 m) :=
    (continuous_apply m).comp continuous_subtype_val
  exact hcont.isOpen_preimage _ (downTop_isOpen_Iio _)

def C_M (a : I) : Set (Set (M a)) :=
  {U : Set (M a) | ∃ (m : ℕ) (γ : (kap a m).ord.ToType), U = W a m γ}

lemma C_M_isOpen (a : I) : ∀ U ∈ C_M a, IsOpen U := by
  rintro _ ⟨m, γ, rfl⟩
  exact W_isOpen a m γ

lemma C_M_cover (a : I) : ⋃₀ C_M a = Set.univ := by
  ext x
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  obtain ⟨m, hm⟩ := x.2
  have hne : x.1 m ≠ ⊤ := hm m le_rfl
  obtain ⟨ξ, hξ⟩ := WithTop.ne_top_iff_exists.1 hne
  have hlim : Order.IsSuccLimit (kap a m).ord :=
    Cardinal.isSuccLimit_ord (aleph0_lt_kap a m).le
  have hlt : (Ordinal.ToType.toOrd ξ).1 + 1 < (kap a m).ord :=
    hlim.add_one_lt (Ordinal.ToType.toOrd ξ).2
  let γ : (kap a m).ord.ToType := Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd ξ).1 + 1, hlt⟩
  refine ⟨W a m γ, ⟨m, γ, rfl⟩, ?_⟩
  change x.1 m < (γ : WithTop _)
  rw [← hξ, WithTop.coe_lt_coe, ← Ordinal.ToType.mk.symm.lt_iff_lt]
  change (Ordinal.ToType.toOrd ξ).1 < _
  simp only [γ, OrderIso.symm_apply_apply]
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ _

lemma C_M_subcover_ge (a : I) {S : Set (Set (M a))} (hS : S ⊆ C_M a) (hcov : ⋃₀ S = Set.univ) :
    lam a ≤ Cardinal.mk S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m₀, hm₀⟩ := (lt_ciSup_iff (bddAbove_kap a)).1 hlt
  have hchoose : ∀ U : S, ∃ (m : ℕ) (γ : (kap a m).ord.ToType), U.1 = W a m γ := fun U => hS U.2
  choose m_U γ_U hU_eq using hchoose
  have hbound : ∀ k : ℕ, m₀ ≤ k →
      ∃ xk : (kap a k).ord.ToType, ∀ U : S, ∀ hk : m_U U = k,
        (Ordinal.ToType.toOrd (γ_U U)).1 ≤ (Ordinal.ToType.toOrd xk).1 := by
    intro k hk
    let f : S → Ordinal.{0} := fun U =>
      if h : m_U U = k then (Ordinal.ToType.toOrd (γ_U U)).1 else 0
    have hsup_lt : (⨆ U : S, f U) < (kap a k).ord := by
      apply Ordinal.iSup_lt_of_lt_cof
      · rw [(kap_isRegular a k).cof_ord]
        exact hm₀.trans_le ((kap_strictMono a).monotone hk)
      · intro U
        by_cases h : m_U U = k
        · simp only [f, dif_pos h]
          subst h
          exact (Ordinal.ToType.toOrd (γ_U U)).2
        · simp only [f, dif_neg h]
          exact (kap_isRegular a k).ord_pos
    let xk : (kap a k).ord.ToType := Ordinal.ToType.mk ⟨_, hsup_lt⟩
    refine ⟨xk, fun U h => ?_⟩
    have hf : (Ordinal.ToType.toOrd (γ_U U)).1 = f U := by simp [f, h]
    rw [hf]
    change f U ≤ (Ordinal.ToType.mk.symm xk).1
    simp only [xk, OrderIso.symm_apply_apply]
    exact le_ciSup Ordinal.bddAbove_of_small U
  choose xk hxk using hbound
  let x_fn : PiSpace a := fun k => if hk : m₀ ≤ k then (xk k hk : WithTop _) else ⊤
  let x : M a := ⟨x_fn, ⟨m₀, fun k hk => by simp [x_fn, hk]⟩⟩
  have hx : x ∈ ⋃₀ S := by rw [hcov]; trivial
  rcases hx with ⟨U, hUS, hxU⟩
  let u : S := ⟨U, hUS⟩
  have hxU' : x ∈ u.1 := hxU
  rw [hU_eq u] at hxU'
  change x.1 (m_U u) < (γ_U u : WithTop _) at hxU'
  by_cases hm : m₀ ≤ m_U u
  · simp only [x, x_fn, dif_pos hm, WithTop.coe_lt_coe] at hxU'
    have hle : (Ordinal.ToType.toOrd (γ_U u)).1 ≤ (Ordinal.ToType.toOrd (xk (m_U u) hm)).1 :=
      hxk (m_U u) hm u rfl
    have hlt_ord : (Ordinal.ToType.toOrd (xk (m_U u) hm)).1 < (Ordinal.ToType.toOrd (γ_U u)).1 :=
      Ordinal.ToType.mk.symm.lt_iff_lt.2 hxU'
    exact hlt_ord.not_ge hle
  · simp only [x, x_fn, dif_neg hm] at hxU'
    exact not_top_lt hxU'

/-! ### Part 4: Glued space `X` -/

abbrev X : Type := Option (Σ a : I, M a)

def slice (a : I) (U : Set X) : Set (M a) := {x : M a | some ⟨a, x⟩ ∈ U}

instance : TopologicalSpace X where
  IsOpen U :=
    (∀ a : I, IsOpen (slice a U)) ∧
    (none ∈ U → Set.Countable {a : I | ∃ x : M a, some ⟨a, x⟩ ∉ U})
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ => by simp⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun a => (hU.1 a).inter (hV.1 a), fun hnone => ?_⟩
    refine ((hU.2 hnone.1).union (hV.2 hnone.2)).mono ?_
    rintro a ⟨x, hx⟩
    by_cases h1 : some ⟨a, x⟩ ∈ U
    · right; exact ⟨x, fun h2 => hx ⟨h1, h2⟩⟩
    · left; exact ⟨x, h1⟩
  isOpen_sUnion ℱ hℱ := by
    refine ⟨fun a => ?_, fun hnone => ?_⟩
    · have : slice a (⋃₀ ℱ) = ⋃ U ∈ ℱ, slice a U := by
        ext x; simp [slice]
      rw [this]
      exact isOpen_biUnion fun U hU => (hℱ U hU).1 a
    · rcases hnone with ⟨U, hUℱ, hnoneU⟩
      refine (hℱ U hUℱ).2 hnoneU |>.mono ?_
      rintro a ⟨x, hx⟩
      exact ⟨x, fun hxU => hx ⟨U, hUℱ, hxU⟩⟩

lemma cof_union_countable_le {α : Type} {U₀ : α} {J : Set I} (hJ : J.Countable)
    {S_a : J → Set α} (hS_cof : ∀ a : J, (Cardinal.mk (S_a a)).ord.cof ≤ Cardinal.aleph0) :
    (Cardinal.mk ({U₀} ∪ ⋃ a : J, S_a a : Set α)).ord.cof ≤ Cardinal.aleph0 := by
  set S : Set α := {U₀} ∪ ⋃ a : J, S_a a
  by_contra hlt
  push Not at hlt
  have hS_gt : Cardinal.aleph0 < Cardinal.mk S := hlt.trans_le (Ordinal.cof_ord_le _)
  have hS_inf : Cardinal.aleph0 ≤ Cardinal.mk S := hS_gt.le
  have hSa_lt : ∀ a : J, Cardinal.mk (S_a a) < Cardinal.mk S := by
    intro a
    have hle : Cardinal.mk (S_a a) ≤ Cardinal.mk S :=
      Cardinal.mk_le_mk_of_subset (Set.subset_union_of_subset_right (Set.subset_iUnion S_a a) _)
    refine lt_of_le_of_ne hle fun heq => ?_
    have := hS_cof a
    rw [heq] at this
    exact hlt.not_ge this
  have hJ_le : Cardinal.mk J ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hJ.to_subtype
  have hμ_lt : (⨆ a : J, Cardinal.mk (S_a a)) < Cardinal.mk S :=
    Cardinal.iSup_lt_of_lt_cof_ord (hJ_le.trans_lt hlt) hSa_lt
  have hbound : Cardinal.mk S ≤ 1 + Cardinal.mk J * (⨆ a : J, Cardinal.mk (S_a a)) := by
    calc Cardinal.mk S
        ≤ Cardinal.mk ({U₀} : Set α) + Cardinal.mk (⋃ a : J, S_a a : Set α) := Cardinal.mk_union_le _ _
      _ ≤ 1 + Cardinal.sum (fun a : J => Cardinal.mk (S_a a)) := by
          rw [Cardinal.mk_singleton]
          exact add_le_add le_rfl Cardinal.mk_iUnion_le_sum_mk
      _ ≤ 1 + Cardinal.mk J * (⨆ a : J, Cardinal.mk (S_a a)) :=
          add_le_add le_rfl (Cardinal.sum_le_mk_mul_iSup _)
  have hstrict : 1 + Cardinal.mk J * (⨆ a : J, Cardinal.mk (S_a a)) < Cardinal.mk S :=
    Cardinal.add_lt_of_lt hS_inf (Cardinal.one_lt_aleph0.trans hS_gt)
      (Cardinal.mul_lt_of_lt hS_inf (hJ_le.trans_lt hS_gt) hμ_lt)
  exact hstrict.not_ge hbound

lemma X_linearly_lindelof :
    ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ (Cardinal.mk S).ord.cof ≤ Cardinal.aleph0 := by
  intro C hC_open hC_cov
  have hnone : (none : X) ∈ ⋃₀ C := by rw [hC_cov]; trivial
  rcases hnone with ⟨U₀, hU₀C, hnoneU₀⟩
  let J : Set I := {a : I | ∃ x : M a, some ⟨a, x⟩ ∉ U₀}
  have hJ : J.Countable := (hC_open U₀ hU₀C).2 hnoneU₀
  have hslice_ex : ∀ a : J, ∃ S_a ⊆ C,
      (∀ x : M a, ∃ U ∈ S_a, some ⟨a, x⟩ ∈ U) ∧ (Cardinal.mk S_a).ord.cof ≤ Cardinal.aleph0 := by
    intro a
    let Ca : Set (Set (M a.1)) := slice a.1 '' C
    have hCa_open : ∀ V ∈ Ca, IsOpen V := by
      rintro _ ⟨U, hUC, rfl⟩; exact (hC_open U hUC).1 a.1
    have hCa_cov : ⋃₀ Ca = Set.univ := by
      ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      have hx : (some ⟨a.1, x⟩ : X) ∈ ⋃₀ C := by rw [hC_cov]; trivial
      rcases hx with ⟨U, hUC, hxU⟩
      exact ⟨slice a.1 U, ⟨U, hUC, rfl⟩, hxU⟩
    obtain ⟨Ta, hTa_sub, hTa_cov, hTa_cof⟩ := M_linearly_lindelof a.1 Ca hCa_open hCa_cov
    have hlift : ∀ V : Ta, ∃ U ∈ C, slice a.1 U = V.1 := fun V => hTa_sub V.2
    choose lift_U hlift_C hlift_eq using hlift
    have hlift_inj : Function.Injective lift_U := by
      intro V₁ V₂ h
      apply Subtype.ext
      rw [← hlift_eq V₁, ← hlift_eq V₂, h]
    refine ⟨Set.range lift_U, ?_, ?_, ?_⟩
    · rintro _ ⟨V, rfl⟩; exact hlift_C V
    · intro x
      have hx : x ∈ ⋃₀ Ta := by rw [hTa_cov]; trivial
      rcases hx with ⟨V, hVTa, hxV⟩
      refine ⟨lift_U ⟨V, hVTa⟩, Set.mem_range_self _, ?_⟩
      change x ∈ slice a.1 (lift_U ⟨V, hVTa⟩)
      rwa [hlift_eq ⟨V, hVTa⟩]
    · have heq : Cardinal.mk (Set.range lift_U) = Cardinal.mk Ta := by
        simpa using Cardinal.mk_range_eq_of_injective hlift_inj
      rw [heq]
      exact hTa_cof
  choose S_a hSa_sub hSa_cov hSa_cof using hslice_ex
  refine ⟨{U₀} ∪ ⋃ a : J, S_a a, ?_, ?_, cof_union_countable_le hJ hSa_cof⟩
  · refine Set.union_subset (Set.singleton_subset_iff.2 hU₀C) (Set.iUnion_subset hSa_sub)
  · ext p
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    cases p with
    | none => exact ⟨U₀, Set.mem_union_left _ (Set.mem_singleton _), hnoneU₀⟩
    | some q =>
      rcases q with ⟨a, x⟩
      by_cases ha : a ∈ J
      · obtain ⟨U, hU, hxU⟩ := hSa_cov ⟨a, ha⟩ x
        exact ⟨U, Set.mem_union_right _ (Set.mem_iUnion.2 ⟨⟨a, ha⟩, hU⟩), hxU⟩
      · have hxU₀ : some ⟨a, x⟩ ∈ U₀ := by
          by_contra h
          exact ha ⟨x, h⟩
        exact ⟨U₀, Set.mem_union_left _ (Set.mem_singleton _), hxU₀⟩

lemma X_subcover_le_target :
    ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ Cardinal.aleph (Ordinal.omega 1) := by
  intro C hC_open hC_cov
  have hnone : (none : X) ∈ ⋃₀ C := by rw [hC_cov]; trivial
  rcases hnone with ⟨U₀, hU₀C, hnoneU₀⟩
  let J : Set I := {a : I | ∃ x : M a, some ⟨a, x⟩ ∉ U₀}
  have hJ : J.Countable := (hC_open U₀ hU₀C).2 hnoneU₀
  have hslice_ex : ∀ a : J, ∃ S_a ⊆ C,
      (∀ x : M a, ∃ U ∈ S_a, some ⟨a, x⟩ ∈ U) ∧ Cardinal.mk S_a ≤ Cardinal.aleph (Ordinal.omega 1) := by
    intro a
    let Ca : Set (Set (M a.1)) := slice a.1 '' C
    have hCa_open : ∀ V ∈ Ca, IsOpen V := by
      rintro _ ⟨U, hUC, rfl⟩; exact (hC_open U hUC).1 a.1
    have hCa_cov : ⋃₀ Ca = Set.univ := by
      ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      have hx : (some ⟨a.1, x⟩ : X) ∈ ⋃₀ C := by rw [hC_cov]; trivial
      rcases hx with ⟨U, hUC, hxU⟩
      exact ⟨slice a.1 U, ⟨U, hUC, rfl⟩, hxU⟩
    obtain ⟨Ta, hTa_sub, hTa_cov, hTa_mk⟩ := M_subcover_le_lam a.1 Ca hCa_open hCa_cov
    have hlift : ∀ V : Ta, ∃ U ∈ C, slice a.1 U = V.1 := fun V => hTa_sub V.2
    choose lift_U hlift_C hlift_eq using hlift
    refine ⟨Set.range lift_U, ?_, ?_, ?_⟩
    · rintro _ ⟨V, rfl⟩; exact hlift_C V
    · intro x
      have hx : x ∈ ⋃₀ Ta := by rw [hTa_cov]; trivial
      rcases hx with ⟨V, hVTa, hxV⟩
      refine ⟨lift_U ⟨V, hVTa⟩, Set.mem_range_self _, ?_⟩
      change x ∈ slice a.1 (lift_U ⟨V, hVTa⟩)
      rwa [hlift_eq ⟨V, hVTa⟩]
    · exact Cardinal.mk_range_le.trans (hTa_mk.trans (lam_le_target a.1))
  choose S_a hSa_sub hSa_cov hSa_mk using hslice_ex
  refine ⟨{U₀} ∪ ⋃ a : J, S_a a, ?_, ?_, ?_⟩
  · exact Set.union_subset (Set.singleton_subset_iff.2 hU₀C) (Set.iUnion_subset hSa_sub)
  · ext p
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    cases p with
    | none => exact ⟨U₀, Set.mem_union_left _ (Set.mem_singleton _), hnoneU₀⟩
    | some q =>
      rcases q with ⟨a, x⟩
      by_cases ha : a ∈ J
      · obtain ⟨U, hU, hxU⟩ := hSa_cov ⟨a, ha⟩ x
        exact ⟨U, Set.mem_union_right _ (Set.mem_iUnion.2 ⟨⟨a, ha⟩, hU⟩), hxU⟩
      · have hxU₀ : some ⟨a, x⟩ ∈ U₀ := by
          by_contra h
          exact ha ⟨x, h⟩
        exact ⟨U₀, Set.mem_union_left _ (Set.mem_singleton _), hxU₀⟩
  · have hinf : Cardinal.aleph0 ≤ Cardinal.aleph (Ordinal.omega 1) := by
      rw [← Cardinal.aleph_zero, Cardinal.aleph_le_aleph]; exact zero_le
    have hJ_le : Cardinal.mk J ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hJ.to_subtype
    calc Cardinal.mk ({U₀} ∪ ⋃ a : J, S_a a : Set (Set X))
        ≤ Cardinal.mk ({U₀} : Set (Set X)) + Cardinal.mk (⋃ a : J, S_a a : Set (Set X)) :=
          Cardinal.mk_union_le _ _
      _ ≤ 1 + Cardinal.sum (fun a : J => Cardinal.mk (S_a a)) := by
          rw [Cardinal.mk_singleton]
          exact add_le_add le_rfl Cardinal.mk_iUnion_le_sum_mk
      _ ≤ 1 + Cardinal.sum (fun _ : J => Cardinal.aleph (Ordinal.omega 1)) :=
          add_le_add le_rfl (Cardinal.sum_le_sum _ _ hSa_mk)
      _ = 1 + Cardinal.mk J * Cardinal.aleph (Ordinal.omega 1) := by
          simp [Cardinal.sum_const]
      _ ≤ 1 + Cardinal.aleph0 * Cardinal.aleph (Ordinal.omega 1) :=
          add_le_add le_rfl (mul_le_mul' hJ_le le_rfl)
      _ = 1 + Cardinal.aleph (Ordinal.omega 1) := by
          rw [Cardinal.aleph0_mul_eq hinf]
      _ ≤ Cardinal.aleph (Ordinal.omega 1) :=
          Cardinal.add_le_of_le hinf (Cardinal.one_lt_aleph0.le.trans hinf) le_rfl

lemma X_lindelof_ge_target {κ : Cardinal.{0}}
    (hκ : ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ) :
    Cardinal.aleph (Ordinal.omega 1) ≤ κ := by
  rw [← iSup_lam_eq_target]
  refine ciSup_le' fun a => ?_
  let U_rest : Set X := {p : X | ∀ x : M a, p ≠ some ⟨a, x⟩}
  let embed : Set (M a) → Set X := fun V => {p : X | ∃ x ∈ V, p = some ⟨a, x⟩}
  have hU_rest_open : IsOpen U_rest := by
    refine ⟨fun b => ?_, fun _ => ?_⟩
    · by_cases hba : b = a
      · subst hba
        have : slice b U_rest = ∅ := by
          ext x
          simp only [slice, U_rest, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact h x rfl
        rw [this]; exact isOpen_empty
      · have : slice b U_rest = Set.univ := by
          ext x
          simp only [slice, U_rest, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro y h
          exact hba (by injection h with h'; exact congrArg Sigma.fst h')
        rw [this]; exact isOpen_univ
    · refine (Set.countable_singleton a).mono ?_
      rintro b ⟨x, hx⟩
      simp only [U_rest, Set.mem_ofPred_eq, not_forall, not_not] at hx
      rcases hx with ⟨y, hxy⟩
      simp only [Set.mem_singleton_iff]
      injection hxy with h'
      exact congrArg Sigma.fst h'
  have hembed_open : ∀ V : Set (M a), IsOpen V → IsOpen (embed V) := by
    intro V hV
    refine ⟨fun b => ?_, fun hnone => ?_⟩
    · by_cases hba : b = a
      · subst hba
        have : slice b (embed V) = V := by
          ext x
          simp only [slice, embed, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨y, hyV, h⟩
            have h' : (⟨b, x⟩ : Σ c : I, M c) = ⟨b, y⟩ := Option.some.inj h
            have hxy : x = y := eq_of_heq (Sigma.ext_iff.1 h').2
            rwa [hxy]
          · intro hxV; exact ⟨x, hxV, rfl⟩
        rw [this]; exact hV
      · have : slice b (embed V) = ∅ := by
          ext x
          simp only [slice, embed, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro y _ h
          exact hba (by injection h with h'; exact congrArg Sigma.fst h')
        rw [this]; exact isOpen_empty
    · rcases hnone with ⟨_, _, h⟩
      cases h
  let C : Set (Set X) := {U_rest} ∪ embed '' C_M a
  have hC_open : ∀ U ∈ C, IsOpen U := by
    rintro U (rfl | ⟨V, hV, rfl⟩)
    · exact hU_rest_open
    · exact hembed_open V (C_M_isOpen a V hV)
  have hC_cov : ⋃₀ C = Set.univ := by
    ext p
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    cases p with
    | none =>
      refine ⟨U_rest, Set.mem_union_left _ (Set.mem_singleton _), ?_⟩
      intro x h; cases h
    | some q =>
      rcases q with ⟨b, x⟩
      by_cases hba : b = a
      · subst hba
        have hx : x ∈ ⋃₀ C_M b := by rw [C_M_cover b]; trivial
        rcases hx with ⟨V, hV, hxV⟩
        exact ⟨embed V, Set.mem_union_right _ ⟨V, hV, rfl⟩, ⟨x, hxV, rfl⟩⟩
      · refine ⟨U_rest, Set.mem_union_left _ (Set.mem_singleton _), ?_⟩
        intro y h
        exact hba (by injection h with h'; exact congrArg Sigma.fst h')
  obtain ⟨S, hSC, hScov, hSκ⟩ := hκ C hC_open hC_cov
  let Sa : Set (Set (M a)) := {V ∈ C_M a | embed V ∈ S}
  have hSa_cov : ⋃₀ Sa = Set.univ := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hx : (some ⟨a, x⟩ : X) ∈ ⋃₀ S := by rw [hScov]; trivial
    rcases hx with ⟨U, hUS, hxU⟩
    rcases hSC hUS with (rfl | ⟨V, hV, rfl⟩)
    · exact (hxU x rfl).elim
    · rcases hxU with ⟨y, hyV, h⟩
      have h' : (⟨a, x⟩ : Σ c : I, M c) = ⟨a, y⟩ := Option.some.inj h
      have hxy : x = y := eq_of_heq (Sigma.ext_iff.1 h').2
      exact ⟨V, ⟨hV, hUS⟩, hxy ▸ hyV⟩
  have hembed_inj : Function.Injective embed := by
    intro V₁ V₂ h
    ext x
    have hx : (some ⟨a, x⟩ : X) ∈ embed V₁ ↔ (some ⟨a, x⟩ : X) ∈ embed V₂ := by rw [h]
    simp only [embed, Set.mem_ofPred_eq] at hx
    constructor
    · intro hx1
      obtain ⟨y, hy2, hxy⟩ := hx.1 ⟨x, hx1, rfl⟩
      have h' : (⟨a, x⟩ : Σ c : I, M c) = ⟨a, y⟩ := Option.some.inj hxy
      have hxy' : x = y := eq_of_heq (Sigma.ext_iff.1 h').2
      rwa [hxy']
    · intro hx2
      obtain ⟨y, hy1, hxy⟩ := hx.2 ⟨x, hx2, rfl⟩
      have h' : (⟨a, x⟩ : Σ c : I, M c) = ⟨a, y⟩ := Option.some.inj hxy
      have hxy' : x = y := eq_of_heq (Sigma.ext_iff.1 h').2
      rwa [hxy']
  have hSa_le : Cardinal.mk Sa ≤ Cardinal.mk S := by
    refine Cardinal.mk_le_of_injective (f := fun V : Sa => (⟨embed V.1, V.2.2⟩ : S)) ?_
    intro V₁ V₂ h
    exact Subtype.ext (hembed_inj (congrArg Subtype.val h))
  exact (C_M_subcover_ge a (fun _ h => h.1) hSa_cov).trans (hSa_le.trans hSκ)

end MO140312

theorem OMA.solution : type_of% @OMA.S_mo_140312.main := by
  refine ⟨MO140312.X, inferInstance, MO140312.X_linearly_lindelof, ?_⟩
  have hsInf :
      sInf {κ : Cardinal | ∀ C : Set (Set MO140312.X), (∀ U ∈ C, IsOpen U) →
        ⋃₀ C = Set.univ → ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ} =
      Cardinal.aleph (Ordinal.omega 1) := by
    apply le_antisymm
    · exact csInf_le' MO140312.X_subcover_le_target
    · exact le_csInf ⟨Cardinal.aleph (Ordinal.omega 1), MO140312.X_subcover_le_target⟩
        (fun _ hκ => MO140312.X_lindelof_ge_target hκ)
  rw [hsInf]
  exact MO140312.aleph0_lt_cof_target
