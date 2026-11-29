import OMAStatements.S_oeis_a333418

namespace OMA.S_oeis_a333418

namespace Proof

open Classical

private noncomputable def E (n : ℕ) : Finset (Sym2 (V n)) :=
  (cube n).edgeFinset

private lemma mem_E_iff (n : ℕ) (e : Sym2 (V n)) :
    e ∈ E n ↔ e ∈ (cube n).edgeSet :=
  SimpleGraph.mem_edgeFinset

private def flip {n : ℕ} (v : V n) (i : Fin n) : V n :=
  Function.update v i (!v i)

private lemma cube_adj_iff {n : ℕ} (v w : V n) :
    (cube n).Adj v w ↔ ∃ i : Fin n, w = flip v i := by
  rw [cube, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨i, hi, huniq⟩ | ⟨i, hi, huniq⟩⟩
    · refine ⟨i, funext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [flip, Function.update_self]
        cases hv : v j <;> cases hw : w j <;> simp_all
      · simp only [flip, Function.update_of_ne hji]
        by_contra hne
        exact hji (huniq j (Ne.symm hne))
    · refine ⟨i, funext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [flip, Function.update_self]
        cases hv : v j <;> cases hw : w j <;> simp_all
      · simp only [flip, Function.update_of_ne hji]
        by_contra hne
        exact hji (huniq j hne)
  · rintro ⟨i, rfl⟩
    have hne : v ≠ flip v i := by
      intro h
      have hi := congrFun h i
      simp only [flip, Function.update_self] at hi
      cases hv : v i <;> rw [hv] at hi <;> simp at hi
    refine ⟨hne, Or.inl ⟨i, ?_, ?_⟩⟩
    · simp only [flip, Function.update_self]
      cases hv : v i <;> simp
    · intro j hj
      by_contra hji
      simp only [flip, Function.update_of_ne hji] at hj
      exact hj rfl

private lemma flip_injective {n : ℕ} (v : V n) : Function.Injective (flip v) := by
  intro i j hij
  by_contra hne
  have hi := congrFun hij i
  simp only [flip, Function.update_self, Function.update_of_ne hne] at hi
  cases hv : v i <;> simp_all

private lemma cube_degree (n : ℕ) (v : V n) : (cube n).degree v = n := by
  have hnb : (cube n).neighborFinset v = Finset.univ.image (flip v) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, cube_adj_iff, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_image_of_injective _ (flip_injective v), Finset.card_univ, Fintype.card_fin]

private lemma card_E {n : ℕ} (hn : 1 ≤ n) : (E n).card = n * 2 ^ (n - 1) := by
  have hhs := (cube n).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V n, (cube n).degree v = 2 ^ n * n := by
    simp only [cube_degree, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  change ∑ v : V n, (cube n).degree v = 2 * (E n).card at hhs
  rw [hsum, hpow] at hhs
  have hmul : 2 * (n * 2 ^ (n - 1)) = 2 * (E n).card := by linarith
  omega

private noncomputable def act {n : ℕ} (φ : (cube n) ≃g (cube n))
    (S : Finset (Sym2 (V n))) : Finset (Sym2 (V n)) :=
  S.image (Sym2.map (fun v => φ v))

private lemma sym2_map_iso_injective {n : ℕ} (φ : (cube n) ≃g (cube n)) :
    Function.Injective (Sym2.map (fun v => φ v)) :=
  Sym2.map.injective φ.injective

private lemma sym2_map_mem_E_iff {n : ℕ} (φ : (cube n) ≃g (cube n)) (e : Sym2 (V n)) :
    Sym2.map (fun v => φ v) e ∈ E n ↔ e ∈ E n := by
  induction e using Sym2.ind with
  | _ u w =>
    simp only [mem_E_iff, Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact φ.map_rel_iff

private lemma act_symm_act {n : ℕ} (φ : (cube n) ≃g (cube n)) (S : Finset (Sym2 (V n))) :
    act φ.symm (act φ S) = S := by
  simp only [act, Finset.image_image]
  have hcomp : Sym2.map (fun v => φ.symm v) ∘ Sym2.map (fun v => φ v) = id := by
    funext e
    simp only [Function.comp_apply, id_eq, Sym2.map_map]
    have hfun : (fun x => φ.symm (φ x)) = id := by
      funext v; simp
    rw [hfun, Sym2.map_id]
    rfl
  rw [hcomp, Finset.image_id]

private lemma act_act_symm {n : ℕ} (φ : (cube n) ≃g (cube n)) (S : Finset (Sym2 (V n))) :
    act φ (act φ.symm S) = S := by
  simpa using act_symm_act φ.symm S

private lemma act_trans {n : ℕ} (φ ψ : (cube n) ≃g (cube n)) (S : Finset (Sym2 (V n))) :
    act (φ.trans ψ) S = act ψ (act φ S) := by
  simp only [act, Finset.image_image]
  congr 1
  funext e
  simp only [Function.comp_apply, Sym2.map_map]
  rfl

private lemma act_refl {n : ℕ} (S : Finset (Sym2 (V n))) :
    act (SimpleGraph.Iso.refl (G := cube n)) S = S := by
  simp only [act]
  have hid : Sym2.map (fun v => (SimpleGraph.Iso.refl (G := cube n)) v) = id :=
    Sym2.map_id'
  rw [hid, Finset.image_id]

private lemma act_subset_E_iff {n : ℕ} (φ : (cube n) ≃g (cube n)) (S : Finset (Sym2 (V n))) :
    act φ S ⊆ E n ↔ S ⊆ E n := by
  constructor
  · intro h e he
    have := h (Finset.mem_image_of_mem _ he)
    exact (sym2_map_mem_E_iff φ e).mp this
  · intro h e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    exact (sym2_map_mem_E_iff φ e').mpr (h he')

private lemma act_card {n : ℕ} (φ : (cube n) ≃g (cube n)) (S : Finset (Sym2 (V n))) :
    (act φ S).card = S.card :=
  Finset.card_image_of_injective S (sym2_map_iso_injective φ)

private lemma act_mem_powersetCard_iff {n k : ℕ} (φ : (cube n) ≃g (cube n))
    (S : Finset (Sym2 (V n))) :
    act φ S ∈ (E n).powersetCard k ↔ S ∈ (E n).powersetCard k := by
  simp only [Finset.mem_powersetCard, act_subset_E_iff, act_card]

private lemma act_subset_iff {n : ℕ} (φ : (cube n) ≃g (cube n))
    (A B : Finset (Sym2 (V n))) :
    act φ A ⊆ act φ B ↔ A ⊆ B := by
  constructor
  · intro h e he
    have hmem : Sym2.map (fun v => φ v) e ∈ act φ B := h (Finset.mem_image_of_mem _ he)
    rcases Finset.mem_image.mp hmem with ⟨e', he', heq⟩
    have := sym2_map_iso_injective φ heq
    rwa [← this]
  · intro h
    exact Finset.image_subset_image h

private lemma act_sdiff_E {n : ℕ} (φ : (cube n) ≃g (cube n))
    (S : Finset (Sym2 (V n))) :
    act φ (E n \ S) = E n \ act φ S := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rw [Finset.mem_sdiff] at he' ⊢
    refine ⟨(sym2_map_mem_E_iff φ e').mpr he'.1, fun hmem => he'.2 ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨e'', he'', heq⟩
    rwa [← sym2_map_iso_injective φ heq]
  · intro he
    rw [Finset.mem_sdiff] at he
    refine Finset.mem_image.mpr ⟨Sym2.map (fun v => φ.symm v) e, ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨(sym2_map_mem_E_iff φ.symm e).mpr he.1, fun hmem => he.2 ?_⟩
      refine Finset.mem_image.mpr ⟨Sym2.map (fun v => φ.symm v) e, hmem, ?_⟩
      simp only [Sym2.map_map]
      have hfun : (fun v => φ v) ∘ (fun v => φ.symm v) = id := by funext v; simp
      rw [hfun, Sym2.map_id]
      rfl
    · simp only [Sym2.map_map]
      have hfun : (fun v => φ v) ∘ (fun v => φ.symm v) = id := by funext v; simp
      rw [hfun, Sym2.map_id]
      rfl

private lemma orbit_eq_iff {n : ℕ} (S₁ S₂ : Finset (Sym2 (V n))) :
    orbit n S₁ = orbit n S₂ ↔ ∃ φ : (cube n) ≃g (cube n), S₂ = act φ S₁ := by
  constructor
  · intro h
    have hmem : S₂ ∈ orbit n S₁ := by
      rw [h]
      exact ⟨SimpleGraph.Iso.refl, (act_refl S₂).symm⟩
    exact hmem
  · rintro ⟨φ, rfl⟩
    ext T
    constructor
    · rintro ⟨ψ, rfl⟩
      refine ⟨φ.symm.trans ψ, ?_⟩
      change act ψ S₁ = act (φ.symm.trans ψ) (act φ S₁)
      rw [act_trans, act_symm_act]
    · rintro ⟨ψ, rfl⟩
      refine ⟨φ.trans ψ, ?_⟩
      change act ψ (act φ S₁) = act (φ.trans ψ) S₁
      rw [act_trans]

private lemma mem_family_iff_powersetCard (n k : ℕ) (S : Finset (Sym2 (V n))) :
    S ∈ family n k ↔ S ∈ (E n).powersetCard k := by
  simp only [family, Set.mem_ofPred_eq, Finset.mem_powersetCard, Finset.subset_iff,
    Set.subset_def, Finset.mem_coe, mem_E_iff]

private noncomputable def Orbits (n k : ℕ) : Finset (Set (Finset (Sym2 (V n)))) :=
  ((E n).powersetCard k).image (orbit n)

private lemma T_eq_card_Orbits (n k : ℕ) : T n k = (Orbits n k).card := by
  have hset : ((fun S => orbit n S) '' family n k) = (Orbits n k : Set _) := by
    ext O
    simp only [Set.mem_image, Finset.mem_coe, Orbits, Finset.mem_image, mem_family_iff_powersetCard]
  rw [T, hset, Set.ncard_coe_finset]

private lemma T_symm (n k : ℕ) (hk : k ≤ (E n).card) :
    T n k = T n ((E n).card - k) := by
  rw [T_eq_card_Orbits, T_eq_card_Orbits]
  let compO : Set (Finset (Sym2 (V n))) → Set (Finset (Sym2 (V n))) :=
    fun O => (fun S => E n \ S) '' O
  have hcomp_orbit : ∀ S, compO (orbit n S) = orbit n (E n \ S) := by
    intro S
    ext T
    simp only [compO, Set.mem_image, orbit, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨U, ⟨φ, rfl⟩, rfl⟩
      exact ⟨φ, (act_sdiff_E φ S).symm⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨act φ S, ⟨φ, rfl⟩, (act_sdiff_E φ S).symm⟩
  refine Finset.card_bij (fun O _ => compO O) ?_ ?_ ?_
  · intro O hO
    rcases Finset.mem_image.mp hO with ⟨S, hS, rfl⟩
    rw [hcomp_orbit]
    refine Finset.mem_image.mpr ⟨E n \ S, ?_, rfl⟩
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.1, hS.2]⟩
  · intro O₁ hO₁ O₂ hO₂ heq
    rcases Finset.mem_image.mp hO₁ with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨S₂, hS₂, rfl⟩
    rw [hcomp_orbit, hcomp_orbit] at heq
    have h1 := (Finset.mem_powersetCard.mp hS₁).1
    have h2 := (Finset.mem_powersetCard.mp hS₂).1
    have hcomp2 : compO (orbit n (E n \ S₁)) = compO (orbit n (E n \ S₂)) := congrArg compO heq
    rw [hcomp_orbit, hcomp_orbit, Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] at hcomp2
    exact hcomp2
  · intro O hO
    rcases Finset.mem_image.mp hO with ⟨S, hS, rfl⟩
    have hsub := (Finset.mem_powersetCard.mp hS).1
    have hcard := (Finset.mem_powersetCard.mp hS).2
    refine ⟨orbit n (E n \ S), ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨E n \ S, ?_, rfl⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]
      omega
    · rw [hcomp_orbit, Finset.sdiff_sdiff_eq_self hsub]

private abbrev F (n k : ℕ) := {S : Finset (Sym2 (V n)) // S ∈ (E n).powersetCard k}

private noncomputable def actEquiv {n k : ℕ} (φ : (cube n) ≃g (cube n)) : F n k ≃ F n k where
  toFun A := ⟨act φ A.1, (act_mem_powersetCard_iff φ A.1).mpr A.2⟩
  invFun A := ⟨act φ.symm A.1, (act_mem_powersetCard_iff φ.symm A.1).mpr A.2⟩
  left_inv A := Subtype.ext (act_symm_act φ A.1)
  right_inv A := Subtype.ext (act_act_symm φ A.1)

private noncomputable def InvSpace (n k : ℕ) : Submodule ℝ (F n k → ℝ) where
  carrier := {f | ∀ (φ : (cube n) ≃g (cube n)) (A : F n k), f (actEquiv φ A) = f A}
  add_mem' hf hg φ A := by simp [hf φ A, hg φ A]
  zero_mem' φ A := rfl
  smul_mem' c f hf φ A := by simp [hf φ A]

private lemma finrank_InvSpace (n k : ℕ) :
    Module.finrank ℝ (InvSpace n k) = T n k := by
  rw [T_eq_card_Orbits]
  let rep : Orbits n k → F n k := fun O =>
    let h := Finset.mem_image.mp O.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hrep : ∀ O : Orbits n k, orbit n (rep O).1 = O.1 := fun O =>
    (Classical.choose_spec (Finset.mem_image.mp O.2)).2
  let e : (Orbits n k → ℝ) ≃ₗ[ℝ] InvSpace n k :=
    { toFun := fun c =>
        ⟨fun A => c ⟨orbit n A.1, Finset.mem_image_of_mem (orbit n) A.2⟩,
         fun φ A =>
           congrArg c (Subtype.ext ((orbit_eq_iff A.1 (act φ A.1)).mpr ⟨φ, rfl⟩).symm)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f O => f.1 (rep O)
      left_inv := fun c => funext fun O => congrArg c (Subtype.ext (hrep O))
      right_inv := fun f => by
        apply Subtype.ext
        funext A
        dsimp only
        set O : Orbits n k := ⟨orbit n A.1, Finset.mem_image_of_mem (orbit n) A.2⟩
        have horb : orbit n (rep O).1 = orbit n A.1 := hrep O
        obtain ⟨φ, hφ⟩ := (orbit_eq_iff (rep O).1 A.1).mp horb
        have hA : A = actEquiv φ (rep O) := Subtype.ext hφ
        rw [hA, f.2 φ (rep O)] }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private noncomputable def U (n k : ℕ) (f : F n k → ℝ) : F n (k + 1) → ℝ :=
  fun B => ∑ A : F n k, if A.1 ⊆ B.1 then f A else 0

private noncomputable def D (n k : ℕ) (g : F n (k + 1) → ℝ) : F n k → ℝ :=
  fun A => ∑ B : F n (k + 1), if A.1 ⊆ B.1 then g B else 0

private lemma U_adjoint (n k : ℕ) (f : F n k → ℝ) (g : F n (k + 1) → ℝ) :
    ∑ B : F n (k + 1), U n k f B * g B = ∑ A : F n k, f A * D n k g A := by
  simp only [U, D, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
  exact Finset.sum_comm

private lemma U_mem_InvSpace {n k : ℕ} {f : F n k → ℝ} (hf : f ∈ InvSpace n k) :
    U n k f ∈ InvSpace n (k + 1) := by
  intro φ B
  simp only [U]
  rw [← Equiv.sum_comp (actEquiv φ)]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hsub : (actEquiv φ A).1 ⊆ (actEquiv φ B).1 ↔ A.1 ⊆ B.1 := act_subset_iff φ A.1 B.1
  rw [if_congr hsub rfl rfl, hf φ A]

private lemma countUp_eq_self {n m : ℕ} (A : F n (m + 1)) :
    (Finset.univ.filter fun B : F n (m + 2) => A.1 ⊆ B.1 ∧ A.1 ⊆ B.1).card =
      (E n).card - (m + 1) := by
  have hA := Finset.mem_powersetCard.mp A.2
  have hcard : (E n \ A.1).card = (E n).card - (m + 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.1, hA.2]
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun x hx => ⟨insert x A.1, Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hA.1,
       by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, hA.2]⟩⟩)
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self]
    exact Finset.subset_insert x A.1
  · intro x hx y hy heq
    have hins : insert x A.1 = insert y A.1 := congrArg Subtype.val heq
    have hx_not : x ∉ A.1 := (Finset.mem_sdiff.mp hx).2
    have hx_mem : x ∈ insert y A.1 := hins ▸ Finset.mem_insert_self x A.1
    rcases Finset.mem_insert.mp hx_mem with rfl | hmem
    · rfl
    · exact absurd hmem hx_not
  · intro B hB
    have hAB : A.1 ⊆ B.1 := (Finset.mem_filter.mp hB).2.1
    have hBmem := Finset.mem_powersetCard.mp B.2
    have hdiff_card : (B.1 \ A.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB, hBmem.2, hA.2]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (B.1 \ A.1).card)
    have hxB : x ∈ B.1 := (Finset.mem_sdiff.mp hx).1
    have hxA : x ∉ A.1 := (Finset.mem_sdiff.mp hx).2
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hBmem.1 hxB, hxA⟩, Subtype.ext ?_⟩
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hxB hAB) ?_
    rw [Finset.card_insert_of_notMem hxA, hA.2, hBmem.2]

private lemma countDown_eq_self {n m : ℕ} (A : F n (m + 1)) :
    (Finset.univ.filter fun C : F n m => C.1 ⊆ A.1 ∧ C.1 ⊆ A.1).card = m + 1 := by
  have hA := Finset.mem_powersetCard.mp A.2
  trans A.1.card
  · symm
    refine Finset.card_bij
      (fun x hx => ⟨A.1.erase x, Finset.mem_powersetCard.mpr
        ⟨Finset.Subset.trans (Finset.erase_subset x A.1) hA.1,
         by rw [Finset.card_erase_of_mem hx, hA.2]; omega⟩⟩)
      ?_ ?_ ?_
    · intro x _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self]
      exact Finset.erase_subset x A.1
    · intro x hx y hy heq
      have her : A.1.erase x = A.1.erase y := congrArg Subtype.val heq
      by_contra hne
      have : x ∈ A.1.erase y := Finset.mem_erase.mpr ⟨hne, hx⟩
      rw [← her] at this
      exact (Finset.mem_erase.mp this).1 rfl
    · intro C hC
      have hCA : C.1 ⊆ A.1 := (Finset.mem_filter.mp hC).2.1
      have hCmem := Finset.mem_powersetCard.mp C.2
      have hdiff_card : (A.1 \ C.1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCA, hA.2, hCmem.2]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A.1 \ C.1).card)
      have hxA : x ∈ A.1 := (Finset.mem_sdiff.mp hx).1
      have hxC : x ∉ C.1 := (Finset.mem_sdiff.mp hx).2
      refine ⟨x, hxA, Subtype.ext ?_⟩
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        exact Finset.mem_erase.mpr ⟨fun hyx => hxC (hyx ▸ hy), hCA hy⟩
      · rw [Finset.card_erase_of_mem hxA, hA.2, hCmem.2]
        omega
  · exact hA.2

private lemma countUp_eq_countDown_of_ne {n m : ℕ} {A A' : F n (m + 1)} (hne : A' ≠ A) :
    (Finset.univ.filter fun B : F n (m + 2) => A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1).card =
      (Finset.univ.filter fun C : F n m => C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1).card := by
  have hA := Finset.mem_powersetCard.mp A.2
  have hA' := Finset.mem_powersetCard.mp A'.2
  have hne_val : A'.1 ≠ A.1 := fun h => hne (Subtype.ext h)
  have hcard_ui : (A.1 ∪ A'.1).card + (A.1 ∩ A'.1).card = 2 * m + 2 := by
    have h := Finset.card_union_add_card_inter A.1 A'.1
    omega
  by_cases hu : (A.1 ∪ A'.1).card = m + 2
  · have hi : (A.1 ∩ A'.1).card = m := by omega
    have hB_eq : (Finset.univ.filter fun B : F n (m + 2) => A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1) =
        {⟨A.1 ∪ A'.1, Finset.mem_powersetCard.mpr ⟨Finset.union_subset hA.1 hA'.1, hu⟩⟩} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2) ?_
        rw [hu, (Finset.mem_powersetCard.mp B.2).2]
      · rintro rfl
        exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
    have hC_eq : (Finset.univ.filter fun C : F n m => C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1) =
        {⟨A.1 ∩ A'.1, Finset.mem_powersetCard.mpr
          ⟨Finset.Subset.trans Finset.inter_subset_left hA.1, hi⟩⟩} := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        refine Finset.eq_of_subset_of_card_le (Finset.subset_inter h1 h2) ?_
        rw [hi, (Finset.mem_powersetCard.mp C.2).2]
      · rintro rfl
        exact ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩
    rw [hB_eq, hC_eq, Finset.card_singleton, Finset.card_singleton]
  · have hB_empty : (Finset.univ.filter fun B : F n (m + 2) => A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B _ hB
      have hsub : A.1 ∪ A'.1 ⊆ B.1 := Finset.union_subset hB.1 hB.2
      have hle : (A.1 ∪ A'.1).card ≤ m + 2 := by
        simpa [(Finset.mem_powersetCard.mp B.2).2] using Finset.card_le_card hsub
      have hge : m + 1 ≤ (A.1 ∪ A'.1).card := by
        simpa [hA.2] using Finset.card_le_card (Finset.subset_union_left (s₁ := A.1) (s₂ := A'.1))
      have heq_u : (A.1 ∪ A'.1).card = m + 1 := by omega
      have hA_eq_u : A.1 = A.1 ∪ A'.1 :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have hA'_sub_A : A'.1 ⊆ A.1 := by rw [hA_eq_u]; exact Finset.subset_union_right
      exact hne_val (Finset.eq_of_subset_of_card_le hA'_sub_A (by omega))
    have hC_empty : (Finset.univ.filter fun C : F n m => C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro C _ hC
      have hsub : C.1 ⊆ A.1 ∩ A'.1 := Finset.subset_inter hC.1 hC.2
      have hge : m ≤ (A.1 ∩ A'.1).card := by
        simpa [(Finset.mem_powersetCard.mp C.2).2] using Finset.card_le_card hsub
      have hle : (A.1 ∩ A'.1).card ≤ m + 1 := by
        simpa [hA.2] using Finset.card_le_card (Finset.inter_subset_left (s₁ := A.1) (s₂ := A'.1))
      have hi_ne : (A.1 ∩ A'.1).card ≠ m := by omega
      have heq_i : (A.1 ∩ A'.1).card = m + 1 := by omega
      have hA_eq_i : A.1 ∩ A'.1 = A.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hA_sub_A' : A.1 ⊆ A'.1 := by rw [← hA_eq_i]; exact Finset.inter_subset_right
      exact hne_val (Finset.eq_of_subset_of_card_le hA_sub_A' (by omega)).symm
    rw [hB_empty, hC_empty, Finset.card_empty, Finset.card_empty]

private lemma sl2_commutator {n m : ℕ} (hm : m + 1 ≤ (E n).card)
    (f : F n (m + 1) → ℝ) (A : F n (m + 1)) :
    D n (m + 1) (U n (m + 1) f) A - U n m (D n m f) A =
      (((E n).card : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) * f A := by
  have hDU : D n (m + 1) (U n (m + 1) f) A =
      ∑ A' : F n (m + 1),
        ((Finset.univ.filter fun B : F n (m + 2) => A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1).card : ℝ) * f A' := by
    simp only [D, U]
    trans ∑ B : F n (m + 2), ∑ A' : F n (m + 1), if A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1 then f A' else 0
    · refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hAB : A.1 ⊆ B.1
      · simp [hAB]
      · simp [hAB]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A' _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hUD : U n m (D n m f) A =
      ∑ A' : F n (m + 1),
        ((Finset.univ.filter fun C : F n m => C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1).card : ℝ) * f A' := by
    simp only [U, D]
    trans ∑ C : F n m, ∑ A' : F n (m + 1), if C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1 then f A' else 0
    · refine Finset.sum_congr rfl fun C _ => ?_
      by_cases hCA : C.1 ⊆ A.1
      · simp [hCA]
      · simp [hCA]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A' _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hDU, hUD, ← Finset.sum_sub_distrib]
  have hsingle :
      ∑ A' : F n (m + 1),
        (((Finset.univ.filter fun B : F n (m + 2) => A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1).card : ℝ) * f A' -
         ((Finset.univ.filter fun C : F n m => C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1).card : ℝ) * f A') =
      (((Finset.univ.filter fun B : F n (m + 2) => A.1 ⊆ B.1 ∧ A.1 ⊆ B.1).card : ℝ) * f A -
       ((Finset.univ.filter fun C : F n m => C.1 ⊆ A.1 ∧ C.1 ⊆ A.1).card : ℝ) * f A) := by
    refine Finset.sum_eq_single A (fun A' _ hne => ?_) (fun h => absurd (Finset.mem_univ A) h)
    rw [countUp_eq_countDown_of_ne hne, sub_self]
  rw [hsingle, countUp_eq_self A, countDown_eq_self A, ← sub_mul, Nat.cast_sub hm]
  ring

private lemma U_injective {n k : ℕ} (hk : 2 * k < (E n).card) :
    Function.Injective (U n k) := by
  intro f₁ f₂ hfeq
  suffices hzero : ∀ f : F n k → ℝ, U n k f = 0 → f = 0 by
    have hdiff : U n k (f₁ - f₂) = 0 := by
      funext B
      simp only [U, Pi.sub_apply, Pi.zero_apply]
      have hB := congrFun hfeq B
      simp only [U] at hB
      have hsplit : (∑ A : F n k, if A.1 ⊆ B.1 then f₁ A - f₂ A else 0) =
          (∑ A : F n k, if A.1 ⊆ B.1 then f₁ A else 0) -
          (∑ A : F n k, if A.1 ⊆ B.1 then f₂ A else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs <;> ring
      rw [hsplit, hB, sub_self]
    exact sub_eq_zero.mp (hzero (f₁ - f₂) hdiff)
  intro f hf
  cases k with
  | zero =>
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (E n).card)
    let B : F n 1 := ⟨{e}, Finset.mem_powersetCard.mpr
      ⟨Finset.singleton_subset_iff.mpr he, Finset.card_singleton e⟩⟩
    funext A
    have hA_empty : A.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp A.2).2
    have hB := congrFun hf B
    simp only [U, Pi.zero_apply] at hB
    have hsingle : (∑ A' : F n 0, if A'.1 ⊆ B.1 then f A' else 0) = f A := by
      rw [Finset.sum_eq_single A]
      · simp [hA_empty]
      · intro A' _ hne
        have hA'_empty : A'.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp A'.2).2
        exact absurd (Subtype.ext (hA'_empty.trans hA_empty.symm)) hne
      · intro h; exact absurd (Finset.mem_univ A) h
    rw [hsingle] at hB
    exact hB
  | succ m =>
    have hm : m + 1 ≤ (E n).card := by omega
    have hinner :
        ∑ A : F n (m + 1), f A * (D n (m + 1) (U n (m + 1) f) A - U n m (D n m f) A) =
          (((E n).card : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) * ∑ A : F n (m + 1), f A * f A := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [sl2_commutator hm f A]
      ring
    have hDU_zero : ∑ A : F n (m + 1), f A * D n (m + 1) (U n (m + 1) f) A = 0 := by
      rw [← U_adjoint, hf]
      simp
    have hUD_nonneg : 0 ≤ ∑ A : F n (m + 1), f A * U n m (D n m f) A := by
      have heq : ∑ A : F n (m + 1), f A * U n m (D n m f) A =
          ∑ C : F n m, D n m f C * D n m f C := by
        have hcomm : ∑ A : F n (m + 1), f A * U n m (D n m f) A =
            ∑ A : F n (m + 1), U n m (D n m f) A * f A :=
          Finset.sum_congr rfl fun A _ => mul_comm _ _
        rw [hcomm, U_adjoint]
      rw [heq]
      exact Finset.sum_nonneg fun C _ => mul_self_nonneg _
    have hsplit :
        ∑ A : F n (m + 1), f A * (D n (m + 1) (U n (m + 1) f) A - U n m (D n m f) A) =
          (∑ A : F n (m + 1), f A * D n (m + 1) (U n (m + 1) f) A) -
          (∑ A : F n (m + 1), f A * U n m (D n m f) A) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => mul_sub _ _ _
    have hsum_nonneg : 0 ≤ ∑ A : F n (m + 1), f A * f A :=
      Finset.sum_nonneg fun A _ => mul_self_nonneg _
    have hcoeff_pos : (0 : ℝ) < ((E n).card : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) := by
      have hcast : (2 * (m + 1) : ℝ) < ((E n).card : ℝ) := by exact_mod_cast hk
      push_cast at hcast ⊢
      linarith
    have hsum_zero : ∑ A : F n (m + 1), f A * f A = 0 := by
      rw [hsplit, hDU_zero] at hinner
      nlinarith
    funext A
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun A' _ => mul_self_nonneg (f A'))).mp
      hsum_zero A (Finset.mem_univ A)
    exact mul_self_eq_zero.mp hsq

private lemma T_le_T_succ {n k : ℕ} (hk : 2 * k < (E n).card) :
    T n k ≤ T n (k + 1) := by
  rw [← finrank_InvSpace n k, ← finrank_InvSpace n (k + 1)]
  let L : InvSpace n k →ₗ[ℝ] InvSpace n (k + 1) :=
    { toFun := fun f => ⟨U n k f.1, U_mem_InvSpace f.2⟩
      map_add' := fun f g => by
        apply Subtype.ext
        funext B
        simp only [U, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs <;> ring
      map_smul' := fun c f => by
        apply Subtype.ext
        funext B
        simp only [U, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs <;> ring }
  have hLinj : Function.Injective L := by
    intro f g hfg
    apply Subtype.ext
    exact U_injective hk (congrArg Subtype.val hfg)
  exact LinearMap.finrank_le_finrank_of_injective hLinj

private lemma T_mono_left {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ (E n).card / 2) :
    T n i ≤ T n j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (T_le_T_succ (by omega))

private lemma T_succ_le_T {n k : ℕ} (hk1 : (E n).card / 2 ≤ k) (hk2 : k + 1 ≤ (E n).card) :
    T n (k + 1) ≤ T n k := by
  rw [T_symm n (k + 1) hk2, T_symm n k (by omega)]
  have hsub : (E n).card - k = ((E n).card - (k + 1)) + 1 := by omega
  rw [hsub]
  exact T_le_T_succ (by omega)

private lemma T_anti_right {n i j : ℕ} (hi : (E n).card / 2 ≤ i) (hij : i ≤ j)
    (hj : j ≤ (E n).card) :
    T n j ≤ T n i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (T_succ_le_T (by omega) hj) (ih (by omega) (by omega))

private theorem main_proof :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, m ≤ n * 2 ^ (n - 1) ∧
      (∀ i j : ℕ, i ≤ j → j ≤ m → T n i ≤ T n j) ∧
      (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ n * 2 ^ (n - 1) → T n j ≤ T n i) := by
  intro n hn
  have hN : (E n).card = n * 2 ^ (n - 1) := card_E hn
  refine ⟨(E n).card / 2, by rw [← hN]; exact Nat.div_le_self _ 2, ?_, ?_⟩
  · intro i j hij hj
    exact T_mono_left hij hj
  · intro i j hi hij hj
    rw [← hN] at hj
    exact T_anti_right hi hij hj

end Proof

end OMA.S_oeis_a333418

theorem OMA.solution : type_of% @OMA.S_oeis_a333418.main :=
  OMA.S_oeis_a333418.Proof.main_proof
