import OMAStatements.S_mo_482071
import Mathlib

open scoped Classical in
lemma card_nonzero_subtype (F : Type*) [Field F] [Fintype F] :
    Fintype.card {c : F // c ≠ 0} = Fintype.card F - 1 := by
  have h := Fintype.card_subtype_compl (fun x : F => x = 0)
  rw [Fintype.card_subtype_eq] at h
  exact h

open scoped Classical in
lemma card_fin_ne (n : ℕ) (j : Fin n) :
    Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
  have h := Fintype.card_subtype_compl (fun i : Fin n => i = j)
  rw [Fintype.card_subtype_eq, Fintype.card_fin] at h
  exact h

def allNonzeroEquiv (F : Type*) [Zero F] (n : ℕ) :
    {x : Fin n → F // ∀ i, x i ≠ 0} ≃ (Fin n → {c : F // c ≠ 0}) where
  toFun x i := ⟨x.1 i, x.2 i⟩
  invFun y := ⟨fun i => (y i).1, fun i => (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
lemma card_allNonzero (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype.card {x : Fin n → F // ∀ i, x i ≠ 0} = (Fintype.card F - 1) ^ n := by
  rw [Fintype.card_congr (allNonzeroEquiv F n), Fintype.card_pi_const,
    card_nonzero_subtype F]

lemma exists_single_one_not_mem_of_ne_top (F : Type*) [Field F] {n : ℕ}
    (K : Submodule F (Fin n → F)) (hK : K ≠ ⊤) :
    ∃ j : Fin n, Pi.single j (1 : F) ∉ K := by
  classical
  by_contra h
  have hall : ∀ j : Fin n, Pi.single j (1 : F) ∈ K := by
    intro j
    by_contra hjmem
    exact h ⟨j, hjmem⟩
  apply hK
  rw [Submodule.eq_top_iff']
  intro x
  have hxrepr : x = ∑ j : Fin n, x j • Pi.single j (1 : F) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hxrepr]
  exact K.sum_mem fun j hj => K.smul_mem (x j) (hall j)

open scoped Classical in
lemma hyperplane_slice_card_le (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n)
    (K : Submodule F (Fin n → F)) (hK : Module.finrank F K = n - 1) :
    Fintype.card {x : Fin n → F // (∀ i, x i ≠ 0) ∧ x ∈ K} ≤
      (Fintype.card F - 1) ^ (n - 1) := by
  classical
  have hKne : K ≠ ⊤ := by
    intro htop
    have hh := hK
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
    omega
  obtain ⟨j, hj⟩ := exists_single_one_not_mem_of_ne_top F K hKne
  let dropNZ : {x : Fin n → F // (∀ i, x i ≠ 0) ∧ x ∈ K} →
      ({i : Fin n // i ≠ j} → {c : F // c ≠ 0}) :=
    fun x i => ⟨x.1 i.1, x.2.1 i.1⟩
  have hdrop_inj : Function.Injective dropNZ := by
    intro x y hxy
    apply Subtype.ext
    funext i
    by_cases hij : i = j
    · subst i
      have hxmem : x.1 ∈ K := x.2.2
      have hymem : y.1 ∈ K := y.2.2
      have hdmem : x.1 - y.1 ∈ K := K.sub_mem hxmem hymem
      have hdout : ∀ i : Fin n, i ≠ j → (x.1 - y.1) i = 0 := by
        intro i hij
        have hcoord : x.1 i = y.1 i := by
          have hh := congr_fun hxy ⟨i, hij⟩
          exact congr_arg Subtype.val hh
        simp [hcoord]
      by_contra hdiff
      have hdiffzero : (x.1 - y.1) j ≠ 0 := by
        intro hz
        exact hdiff (sub_eq_zero.mp hz)
      have hdeq : x.1 - y.1 = (x.1 - y.1) j • Pi.single j (1 : F) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp
        · have hz := hdout i hi
          simp [Pi.single_eq_of_ne hi, hz]
      have hdmemscaled : ((x.1 - y.1) j • Pi.single j (1 : F)) ∈ K := by
        rwa [← hdeq]
      have hmem : Pi.single j (1 : F) ∈ K := by
        have hs := K.smul_mem ((x.1 - y.1) j)⁻¹ hdmemscaled
        rw [smul_smul, inv_mul_cancel₀ hdiffzero, one_smul] at hs
        exact hs
      exact hj hmem
    · have hcoord : x.1 i = y.1 i := by
        have hh := congr_fun hxy ⟨i, hij⟩
        exact congr_arg Subtype.val hh
      exact hcoord
  have htarget : Fintype.card ({i : Fin n // i ≠ j} → {c : F // c ≠ 0}) =
      (Fintype.card F - 1) ^ (n - 1) := by
    rw [Fintype.card_fun, card_nonzero_subtype F, card_fin_ne n j]
  exact (Fintype.card_le_of_injective dropNZ hdrop_inj).trans_eq htarget

lemma exists_dual_ker_of_hyperplane (F : Type*) (V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n) (hn2 : 2 ≤ n)
    (H : Submodule F V) (hH : Module.finrank F H = n - 1) :
    ∃ φ : Module.Dual F V, φ ≠ 0 ∧ H = LinearMap.ker φ ∧ H.dualAnnihilator = F ∙ φ := by
  have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := F) (V := V) H
  rw [hH, hn] at hadd
  have hann : Module.finrank F H.dualAnnihilator = 1 := by omega
  have hAnnNe : H.dualAnnihilator ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hann
    omega
  obtain ⟨φ, hφann, hφne⟩ := (Submodule.ne_bot_iff H.dualAnnihilator).mp hAnnNe
  refine ⟨φ, hφne, ?_, ?_⟩
  · have hle : H ≤ LinearMap.ker φ := by
      intro x hx
      rw [LinearMap.mem_ker]
      exact (Submodule.mem_dualAnnihilator φ).mp hφann x hx
    have hkerdim : Module.finrank F (LinearMap.ker φ) = n - 1 := by
      have hkeradd := Module.Dual.finrank_ker_add_one_of_ne_zero (K := F) (V₁ := V) hφne
      rw [hn] at hkeradd
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hH, hkerdim])
  · exact eq_span_singleton_of_mem_of_finrank_eq_one hann hφann hφne

lemma exists_coordinate_equiv_of_trivial_intersection (F : Type*) (V : Type*) [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n m : ℕ}
    (hn : Module.finrank F V = n) (hn2 : 2 ≤ n) (W : Fin m → Submodule F V)
    (hWdim : ∀ i, Module.finrank F (W i) = n - 1) (hinter : (⨅ i, W i) = ⊥) :
    ∃ (T : V ≃ₗ[F] (Fin n → F)) (a : Fin n → Fin m), Function.Injective a ∧
      ∀ r x, (T x) r = 0 ↔ x ∈ W (a r) := by
  classical
  have hchoose : ∀ i, ∃ φ : Module.Dual F V,
      φ ≠ 0 ∧ W i = LinearMap.ker φ ∧ (W i).dualAnnihilator = F ∙ φ := by
    intro i
    exact exists_dual_ker_of_hyperplane F V hn hn2 (W i) (hWdim i)
  choose φ hφne hWker hAnnspan using hchoose
  have hsupAnn : (⨆ i, (W i).dualAnnihilator) = ⊤ := by
    calc
      (⨆ i, (W i).dualAnnihilator) = (⨅ i, W i).dualAnnihilator :=
        (Subspace.dualAnnihilator_iInf_eq W).symm
      _ = ⊤ := by rw [hinter, Submodule.dualAnnihilator_bot]
  have hspansingles : (⨆ i, (F ∙ φ i : Submodule F (Module.Dual F V))) = ⊤ := by
    rw [iSup_congr fun i => (hAnnspan i).symm]
    exact hsupAnn
  have hspanφ : Submodule.span F (Set.range φ) = ⊤ := by
    rw [Submodule.span_range_eq_iSup]
    exact hspansingles
  have hdimspan : Module.finrank F (Submodule.span F (Set.range φ)) = n := by
    rw [hspanφ, finrank_top, Subspace.dual_finrank_eq, hn]
  obtain ⟨f0, hfmem0, hfspan0, hfli0⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq F (Set.range φ)
  let eidx : Fin n ≃ Fin (Module.finrank F (Submodule.span F (Set.range φ))) :=
    (finCongr hdimspan).symm
  let f : Fin n → Module.Dual F V := f0 ∘ eidx
  have hfmem : ∀ r, f r ∈ Set.range φ := fun r => hfmem0 (eidx r)
  have hfli : LinearIndependent F f := hfli0.comp eidx eidx.injective
  choose a ha using hfmem
  have hftop : Submodule.span F (Set.range f) = ⊤ := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    apply hfli.span_eq_top_of_card_eq_finrank
    rw [Fintype.card_fin, Subspace.dual_finrank_eq, hn]
  let S : V →ₗ[F] (Fin n → F) := LinearMap.pi f
  have hkerS : LinearMap.ker S = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hfzero : ∀ r, f r x = 0 := by
      intro r
      have hr := congr_fun hx r
      simpa [S] using hr
    have hall : ∀ ψ : Module.Dual F V, ψ x = 0 := by
      intro ψ
      have hmem : ψ ∈ Submodule.span F (Set.range f) := by
        rw [hftop]
        exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
      rw [← hc]
      simp [hfzero]
    exact (Module.forall_dual_apply_eq_zero_iff F x).mp hall
  have hinjS : Function.Injective S := LinearMap.ker_eq_bot.mp hkerS
  have hdimS : Module.finrank F V = Module.finrank F (Fin n → F) := by
    rw [hn, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin]
  let T : V ≃ₗ[F] (Fin n → F) := LinearMap.linearEquivOfInjective S hinjS hdimS
  refine ⟨T, a, ?_, ?_⟩
  · intro r s hrs
    apply hfli.injective
    rw [← ha r, ← ha s, hrs]
  · intro r x
    have hcoord : (T x) r = f r x := rfl
    rw [hcoord, hWker (a r), ha r]
    rfl

open scoped Classical in
lemma hyperplane_cover_lower_bound (F : Type*) (V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n m q : ℕ}
    (hn : Module.finrank F V = n) (hq : Fintype.card F = q) (hn2 : 2 ≤ n)
    (W : Fin m → Submodule F V)
    (hWdim : ∀ i, Module.finrank F (W i) = n - 1)
    (hcover : (⋃ i, (W i : Set V)) = Set.univ) (hinter : (⨅ i, W i) = ⊥) :
    n + q - 1 ≤ m := by
  classical
  obtain ⟨T, a, ainj, hcoord⟩ :=
    exists_coordinate_equiv_of_trivial_intersection F V hn hn2 W hWdim hinter
  let K : Fin m → Submodule F (Fin n → F) :=
    fun i => (W i).map (T : V →ₗ[F] (Fin n → F))
  have hKdim : ∀ i, Module.finrank F (K i) = n - 1 := by
    intro i
    dsimp [K]
    rw [LinearEquiv.finrank_map_eq]
    exact hWdim i
  let C : Type _ := {i : Fin m // i ∉ Set.range a}
  let P : C → Type _ := fun j =>
    {y : Fin n → F // (∀ r, y r ≠ 0) ∧ y ∈ K j.1}
  have hslice : ∀ j : C, Fintype.card (P j) ≤ (Fintype.card F - 1) ^ (n - 1) := by
    intro j
    exact hyperplane_slice_card_le F hn2 (K j.1) (hKdim j.1)
  let coverMap : (Σ j : C, P j) → {y : Fin n → F // ∀ r, y r ≠ 0} :=
    fun z => ⟨z.2.1, z.2.2.1⟩
  have hsurj : Function.Surjective coverMap := by
    intro y
    let x : V := T.symm y.1
    have hxcover : x ∈ ⋃ i, (W i : Set V) := by
      rw [hcover]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxcover
    have hiNot : i ∉ Set.range a := by
      intro hir
      rcases hir with ⟨r, rfl⟩
      have hi' : x ∈ W (a r) := hi
      have hz : (T x) r = 0 := (hcoord r x).mpr hi'
      have hTx : T x = y.1 := T.apply_symm_apply y.1
      have hyz : y.1 r = 0 := by
        rw [← hTx]
        exact hz
      exact y.2 r hyz
    have hyK : y.1 ∈ K i := by
      dsimp [K]
      rw [Submodule.mem_map]
      refine ⟨x, hi, ?_⟩
      exact T.apply_symm_apply y.1
    refine ⟨⟨⟨i, hiNot⟩, ⟨y.1, y.2, hyK⟩⟩, rfl⟩
  have hcardle : Fintype.card {y : Fin n → F // ∀ r, y r ≠ 0} ≤
      Fintype.card (Σ j : C, P j) :=
    Fintype.card_le_of_surjective coverMap hsurj
  have hsumbound : (∑ j : C, Fintype.card (P j)) ≤
      Fintype.card C * (Fintype.card F - 1) ^ (n - 1) := by
    calc
      (∑ j : C, Fintype.card (P j)) ≤
          ∑ _j : C, (Fintype.card F - 1) ^ (n - 1) :=
        Finset.sum_le_sum fun j _hj => hslice j
      _ = Fintype.card C * (Fintype.card F - 1) ^ (n - 1) := by
        simp [Finset.sum_const]
  have hcardSigmaBound : Fintype.card (Σ j : C, P j) ≤
      Fintype.card C * (Fintype.card F - 1) ^ (n - 1) := by
    rw [Fintype.card_sigma]
    exact hsumbound
  have hUq : Fintype.card {y : Fin n → F // ∀ r, y r ≠ 0} = (q - 1) ^ n := by
    rw [card_allNonzero F n, hq]
  rw [hq] at hcardSigmaBound
  have hmain : (q - 1) ^ n ≤ Fintype.card C * (q - 1) ^ (n - 1) := by
    rw [← hUq]
    exact hcardle.trans hcardSigmaBound
  have hq2 : 2 ≤ q := by
    rw [← hq]
    exact Fintype.one_lt_card
  have hBpos : 0 < (q - 1) ^ (n - 1) := pow_pos (by omega) _
  have hpoweq : (q - 1) ^ n = (q - 1) * (q - 1) ^ (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  have hqminus_le : q - 1 ≤ Fintype.card C := by
    rw [hpoweq] at hmain
    exact Nat.le_of_mul_le_mul_right hmain hBpos
  have hrangeCard : Fintype.card {i : Fin m // i ∈ Set.range a} = n := by
    exact (Fintype.card_congr (Equiv.ofInjective a ainj)).symm.trans (Fintype.card_fin n)
  have hCcard : Fintype.card C = m - n := by
    have h := Fintype.card_subtype_compl (fun i : Fin m => i ∈ Set.range a)
    rw [hrangeCard, Fintype.card_fin] at h
    exact h
  rw [hCcard] at hqminus_le
  have hn_le_m : n ≤ m := by
    have hc := Fintype.card_le_of_injective a ainj
    simpa using hc
  omega

lemma finrank_ker_of_ne_zero_of_finrank (F : Type*) (V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n)
    {φ : Module.Dual F V} (hφ : φ ≠ 0) :
    Module.finrank F (LinearMap.ker φ) = n - 1 := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := F) (V₁ := V) hφ
  rw [hn] at h
  omega

open scoped Classical in
lemma exists_tight_hyperplane_cover (F : Type*) (V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n q : ℕ}
    (hn : Module.finrank F V = n) (hq : Fintype.card F = q) (hn2 : 2 ≤ n) :
    ∃ W : Fin (n + q - 1) → Submodule F V,
      (∀ i, Module.finrank F (W i) = n - 1) ∧
      (⋃ i, (W i : Set V)) = Set.univ ∧
      (⨅ i, W i) = ⊥ := by
  classical
  let E : V ≃ₗ[F] (Fin n → F) := (Module.finBasisOfFinrankEq F V hn).equivFun
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let ι := Fin n ⊕ {c : F // c ≠ 0}
  let φ : ι → Module.Dual F V := fun a =>
    match a with
    | Sum.inl i => (LinearMap.proj i) ∘ₗ E.toLinearMap
    | Sum.inr c => ((LinearMap.proj z0) - c.1 • (LinearMap.proj z1)) ∘ₗ E.toLinearMap
  let W0 : ι → Submodule F V := fun a => LinearMap.ker (φ a)
  have hφne : ∀ a, φ a ≠ 0 := by
    intro a
    cases a with
    | inl i =>
        intro hz
        have happ := LinearMap.congr_fun hz (E.symm (Pi.single i (1 : F)))
        simp [φ, W0] at happ
    | inr c =>
        intro hz
        have happ := LinearMap.congr_fun hz (E.symm (Pi.single z0 (1 : F)))
        simp [φ, hz01] at happ
  have hW0dim : ∀ a, Module.finrank F (W0 a) = n - 1 := by
    intro a
    exact finrank_ker_of_ne_zero_of_finrank F V hn (hφne a)
  have hcover0 : (⋃ a, (W0 a : Set V)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    rw [Set.mem_iUnion]
    by_cases hz : ∃ i, (E x) i = 0
    · obtain ⟨i, hi⟩ := hz
      refine ⟨Sum.inl i, ?_⟩
      simp [W0, φ, hi]
    · have hall : ∀ i, (E x) i ≠ 0 := by
        intro i
        exact not_exists.mp hz i
      let c : {c : F // c ≠ 0} := ⟨(E x z0) / (E x z1), div_ne_zero (hall z0) (hall z1)⟩
      refine ⟨Sum.inr c, ?_⟩
      have hmul : c.1 * (E x z1) = E x z0 := by
        dsimp [c]
        exact div_mul_cancel₀ (E x z0) (hall z1)
      simp [W0, φ, sub_eq_zero, hmul]
  have hinter0 : (⨅ a, W0 a) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hall : ∀ i, (E x) i = 0 := by
      intro i
      have hxmem : x ∈ W0 (Sum.inl i) := (Submodule.mem_iInf _).mp hx (Sum.inl i)
      simpa [W0, φ] using hxmem
    have hE0 : E x = 0 := funext hall
    exact E.injective (by simpa using hE0)
  have hq2 : 2 ≤ q := by
    rw [← hq]
    exact Fintype.one_lt_card
  have hcardι : Fintype.card ι = n + q - 1 := by
    calc
      Fintype.card ι = n + (Fintype.card F - 1) := by
        simp [ι, card_nonzero_subtype F]
      _ = n + (q - 1) := by rw [hq]
      _ = n + q - 1 := by omega
  let e : Fin (n + q - 1) ≃ ι := (Fintype.equivFinOfCardEq hcardι).symm
  use fun i => W0 (e i)
  constructor
  · intro i
    exact hW0dim (e i)
  constructor
  · calc
      (⋃ i, ((W0 (e i)) : Set V)) = ⋃ a, (W0 a : Set V) :=
        e.surjective.iUnion_comp (fun a => (W0 a : Set V))
      _ = Set.univ := hcover0
  · calc
      (⨅ i, W0 (e i)) = ⨅ a, W0 a := e.surjective.iInf_comp W0
      _ = ⊥ := hinter0

theorem OMA.solution : type_of% @OMA.S_mo_482071.main := by
  intro F V _ _ _ _ _ n q hn hq hn2
  constructor
  · exact exists_tight_hyperplane_cover F V hn hq hn2
  · intro m hm
    rcases hm with ⟨W, hWdim, hcover, hinter⟩
    exact hyperplane_cover_lower_bound F V hn hq hn2 W hWdim hcover hinter
