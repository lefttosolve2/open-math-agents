import OMAStatements.S_mo_474497

open scoped Pointwise

namespace MO474497Proof

open OMA.S_mo_474497 Polynomial

/-! ### Section 1: Finite field helpers -/

lemma card_units_eq (k : Type) [Field k] [Fintype k] [DecidableEq k] :
    Fintype.card kˣ = Fintype.card k - 1 :=
  Fintype.card_units k

lemma one_lt_card_field (k : Type) [Field k] [Fintype k] : 1 < Fintype.card k :=
  Fintype.one_lt_card

lemma card_sub_one_pos (k : Type) [Field k] [Fintype k] : 0 < Fintype.card k - 1 := by
  have := one_lt_card_field k
  omega

lemma natCast_card_eq_zero (k : Type) [Field k] [Fintype k] :
    ((Fintype.card k : ℕ) : k) = 0 := by
  have h := card_nsmul_eq_zero (x := (1 : k))
  simp only [nsmul_eq_mul, mul_one] at h
  exact h

lemma natCast_card_sub_one_eq_neg_one (k : Type) [Field k] [Fintype k] :
    ((Fintype.card k - 1 : ℕ) : k) = -1 := by
  have h1 : 1 ≤ Fintype.card k := le_of_lt (one_lt_card_field k)
  have h2 : ((Fintype.card k - 1 : ℕ) : k) + ((1 : ℕ) : k) = ((Fintype.card k : ℕ) : k) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel h1]
  rw [Nat.cast_one, natCast_card_eq_zero k] at h2
  exact eq_neg_of_add_eq_zero_left h2

lemma unit_pow_card_sub_one (k : Type) [Field k] [Fintype k] (g : kˣ) :
    g ^ (Fintype.card k - 1) = 1 := by
  classical
  rw [← card_units_eq k]
  exact pow_card_eq_one (x := g)

lemma unit_val_pow_card_sub_one (k : Type) [Field k] [Fintype k] (g : kˣ) :
    (g : k) ^ (Fintype.card k - 1) = 1 := by
  rw [← Units.val_pow_eq_pow_val, unit_pow_card_sub_one k g, Units.val_one]

lemma exists_units_generator (k : Type) [Field k] [Fintype k] :
    ∃ u : kˣ, orderOf u = Fintype.card k - 1 ∧ ∀ g : kˣ, ∃ m : ℕ, u ^ m = g := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord : orderOf u = Fintype.card k - 1 := by
    rw [← card_units_eq k, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hu
  refine ⟨u, hord, fun g => ?_⟩
  obtain ⟨n, hn⟩ := hu g
  set e : ℕ := Fintype.card k - 1 with he_def
  have hpos : 0 < e := card_sub_one_pos k
  have hnonneg : 0 ≤ n % (e : ℤ) := Int.emod_nonneg n (by omega)
  refine ⟨(n % (e : ℤ)).toNat, ?_⟩
  rw [← hn]
  have hcast : ((n % (e : ℤ)).toNat : ℤ) = n % (orderOf u : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg, hord, he_def]
  change u ^ (n % (e : ℤ)).toNat = u ^ n
  rw [← zpow_natCast, hcast, zpow_mod_orderOf]

lemma sum_units_pow_eq (k : Type) [Field k] [Fintype k] [DecidableEq k] (m : ℕ) :
    (∑ g : kˣ, ((g : k) ^ m)) = if (Fintype.card k - 1) ∣ m then -1 else 0 := by
  split_ifs with hdvd
  · obtain ⟨r, rfl⟩ := hdvd
    have hterm : ∀ g : kˣ, (g : k) ^ ((Fintype.card k - 1) * r) = 1 := fun g => by
      rw [pow_mul, unit_val_pow_card_sub_one k g, one_pow]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_units_eq k, natCast_card_sub_one_eq_neg_one k]
  · obtain ⟨u, hu_ord, _⟩ := exists_units_generator k
    have hne : u ^ m ≠ 1 := by
      intro h1
      exact hdvd (hu_ord ▸ orderOf_dvd_of_pow_eq_one h1)
    have hne' : (u : k) ^ m ≠ 1 := by
      intro h1
      apply hne
      ext
      simpa using h1
    let S : k := ∑ g : kˣ, (g : k) ^ m
    have hmul : (u : k) ^ m * S = S := by
      simp only [S, Finset.mul_sum]
      have heq : ∀ g : kˣ, (u : k) ^ m * (g : k) ^ m = ((u * g : kˣ) : k) ^ m := fun g => by
        rw [Units.val_mul, mul_pow]
      simp_rw [heq]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun _ => rfl)
    have hsub : ((u : k) ^ m - 1) * S = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne')

/-! ### Section 2: Clause 1 — Universal profinite π₁(X) criterion -/

section ProfiniteCriterion

private def abExpGen (G : Type) [Group G] (e : ℕ) : Set G :=
  {x : G | ∃ g h : G, x = g * h * g⁻¹ * h⁻¹} ∪ {x : G | ∃ g : G, x = g ^ e}

private lemma abExpClosure_normal (G : Type) [Group G] (e : ℕ) :
    (Subgroup.closure (abExpGen G e)).Normal := by
  constructor
  intro n hn x
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hn
  · intro y hy
    apply Subgroup.subset_closure
    rcases hy with ⟨g, h, rfl⟩ | ⟨g, rfl⟩
    · left
      refine ⟨x * g * x⁻¹, x * h * x⁻¹, ?_⟩
      group
    · right
      refine ⟨x * g * x⁻¹, ?_⟩
      rw [conj_pow]
  · simp
  · intro a b _ _ ha hb
    have : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
    rw [this]
    exact mul_mem ha hb
  · intro a _ ha
    have : x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
    rw [this]
    exact inv_mem ha

private lemma abExpSubgroup_normal (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (e : ℕ) :
    (abExpSubgroup G e).Normal := by
  have hnorm : (Subgroup.closure (abExpGen G e)).Normal := abExpClosure_normal G e
  constructor
  intro n hn x
  have hcont : Continuous (fun y : G => x * y * x⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hclosed : IsClosed ((fun y : G => x * y * x⁻¹) ⁻¹' (abExpSubgroup G e : Set G)) :=
    (isClosed_closure (s := (Subgroup.closure (abExpGen G e) : Set G))).preimage hcont
  have hsub : (Subgroup.closure (abExpGen G e) : Set G) ⊆
      (fun y : G => x * y * x⁻¹) ⁻¹' (abExpSubgroup G e : Set G) := by
    intro y hy
    exact subset_closure (hnorm.conj_mem y hy x)
  exact closure_minimal hsub hclosed hn

private lemma abExpSubgroup_le_ker {G k : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Field k] [Fintype k] (ρ : G →* kˣ)
    (hρ : ∀ U : Set kˣ, IsOpen (ρ ⁻¹' U)) :
    abExpSubgroup G (Fintype.card k - 1) ≤ ρ.ker := by
  have hclosed : IsClosed (ρ.ker : Set G) := by
    have hcompl : (ρ.ker : Set G)ᶜ = ρ ⁻¹' ({1}ᶜ : Set kˣ) := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [← isOpen_compl_iff, hcompl]
    exact hρ _
  have hgen : abExpGen G (Fintype.card k - 1) ⊆ (ρ.ker : Set G) := by
    intro x hx
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    rcases hx with ⟨g, h, rfl⟩ | ⟨g, rfl⟩
    · simp only [map_mul, map_inv]
      rw [mul_comm (ρ g) (ρ h)]
      group
    · rw [map_pow]
      exact unit_pow_card_sub_one k (ρ g)
  have hle : Subgroup.closure (abExpGen G (Fintype.card k - 1)) ≤ ρ.ker :=
    (Subgroup.closure_le ρ.ker).mpr hgen
  exact closure_minimal hle hclosed

private lemma list_prod_single {S α : Type} [DecidableEq S] [CommMonoid α]
    (l : List S) (hl : l.Nodup) (x₀ : S) (hx₀ : x₀ ∈ l) (f : S → α)
    (hf : ∀ x, x ≠ x₀ → f x = 1) :
    (l.map f).prod = f x₀ := by
  induction l with
  | nil => simp at hx₀
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx₀ with rfl | ht
    · have htail : (t.map f).prod = 1 := by
        apply List.prod_eq_one
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact hf x (fun h => hl.1 (h ▸ hx))
      rw [htail, mul_one]
    · have hne : a ≠ x₀ := fun h => hl.1 (h ▸ ht)
      rw [hf a hne, one_mul]
      exact ih hl.2 ht

private lemma exists_openNormal_sep {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) {g : G} (hg : g ∉ N) :
    ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ N ≤ U ∧ g ∉ U := by
  have hcont : Continuous (fun y : G => g⁻¹ * y) := continuous_const.mul continuous_id
  have hclosed_coset : IsClosed ((fun y : G => g⁻¹ * y) ⁻¹' (N : Set G)) := hN.preimage hcont
  have hopen_O : IsOpen (((fun y : G => g⁻¹ * y) ⁻¹' (N : Set G))ᶜ) := hclosed_coset.isOpen_compl
  have h1 : (1 : G) ∈ (((fun y : G => g⁻¹ * y) ⁻¹' (N : Set G))ᶜ) := by
    intro hmem
    simp only [Set.mem_preimage, mul_one, SetLike.mem_coe] at hmem
    exact hg (inv_inv g ▸ inv_mem hmem)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen_O h1
  let U : Subgroup G := V.toSubgroup ⊔ N
  have hUnorm : U.Normal := Subgroup.sup_normal V.toSubgroup N
  have hVle : V.toSubgroup ≤ U := le_sup_left
  have hUopen : IsOpen (U : Set G) := by
    have hVopen : IsOpen (V.toSubgroup : Set G) := V.isOpen
    have heq : (U : Set G) =
        ⋃ u ∈ (U : Set G), (fun y : G => u⁻¹ * y) ⁻¹' (V.toSubgroup : Set G) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · intro hy
        exact ⟨y, hy, by simp⟩
      · rintro ⟨u, hu, huv⟩
        have hmem : u * (u⁻¹ * y) ∈ U := mul_mem hu (hVle huv)
        simpa using hmem
    rw [heq]
    refine isOpen_biUnion fun u _ => hVopen.preimage (continuous_const.mul continuous_id)
  have hgU : g ∉ U := by
    intro hmem
    have hmul : (U : Set G) = (V.toSubgroup : Set G) * (N : Set G) :=
      Subgroup.mul_normal V.toSubgroup N
    have hmem' : g ∈ (V.toSubgroup : Set G) * (N : Set G) := hmul ▸ hmem
    obtain ⟨v, hv, n, hn, hvn⟩ := Set.mem_mul.mp hmem'
    have hgv : g⁻¹ * v ∈ N := by
      have : g⁻¹ * v = n⁻¹ := by
        rw [← hvn]
        group
      rw [this]
      exact inv_mem hn
    exact hV hv hgv
  exact ⟨U, hUnorm, hUopen, le_sup_right, hgU⟩

private lemma finite_quotient_of_isOpen {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    Finite (G ⧸ U) := by
  have hcov : (Set.univ : Set G) ⊆
      ⋃ g : G, (fun y : G => g⁻¹ * y) ⁻¹' (U : Set G) := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, by simp⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G => (fun y : G => g⁻¹ * y) ⁻¹' (U : Set G))
    (fun g => hU.preimage (continuous_const.mul continuous_id))
    hcov
  have hsurj : Function.Surjective (fun g : s => (QuotientGroup.mk (g : G) : G ⧸ U)) := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hy := hs (Set.mem_univ y)
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe] at hy
    obtain ⟨g, hg, hgy⟩ := hy
    refine ⟨⟨g, hg⟩, ?_⟩
    exact QuotientGroup.eq.mpr hgy
  exact Finite.of_surjective _ hsurj

private lemma exists_extend_addHom_zmod {e : ℕ} (he : 0 < e)
    {A : Type} [AddCommGroup A] [Fintype A] (hexp : ∀ a : A, e • a = 0)
    (K : AddSubgroup A) (ψ : K →+ ZMod e) :
    ∃ Ψ : A →+ ZMod e, ∀ x : K, Ψ x = ψ x := by
  classical
  have : NeZero e := ⟨Nat.ne_of_gt he⟩
  suffices ∀ n : ℕ, ∀ (K : AddSubgroup A) (ψ : K →+ ZMod e),
      Fintype.card A - Fintype.card K = n → ∃ Ψ : A →+ ZMod e, ∀ x : K, Ψ x = ψ x by
    exact this (Fintype.card A - Fintype.card K) K ψ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K ψ hn
    by_cases htop : K = ⊤
    · refine ⟨{
        toFun := fun a => ψ ⟨a, htop ▸ trivial⟩
        map_zero' := ψ.map_zero
        map_add' := fun a b => ψ.map_add ⟨a, htop ▸ trivial⟩ ⟨b, htop ▸ trivial⟩
      }, fun x => rfl⟩
    · have hex : ∃ h : A, h ∉ K := by
        by_contra hall
        push Not at hall
        exact htop (eq_top_iff.mpr fun a _ => hall a)
      obtain ⟨h, hh⟩ := hex
      have hne : ∃ d : ℕ, 0 < d ∧ d • h ∈ K := ⟨e, he, by rw [hexp h]; exact K.zero_mem⟩
      let d : ℕ := Nat.find hne
      have hd_spec : 0 < d ∧ d • h ∈ K := Nat.find_spec hne
      have hd_pos : 0 < d := hd_spec.1
      have hd_mem : d • h ∈ K := hd_spec.2
      have hd_min : ∀ r : ℕ, 0 < r → r < d → r • h ∉ K := fun r hr hlt =>
        fun hrm => Nat.find_min hne hlt ⟨hr, hrm⟩
      have hd_dvd : ∀ m : ℤ, m • h ∈ K → (d : ℤ) ∣ m := by
        intro m hm
        set r : ℤ := m % (d : ℤ) with hr_def
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (by omega)
        have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos m (by omega)
        have hr_mem : r • h ∈ K := by
          have hdiv : r = m - (d : ℤ) * (m / (d : ℤ)) := by
            have := Int.mul_ediv_add_emod m (d : ℤ)
            linarith
          have hsub : r • h = m • h - (m / (d : ℤ)) • (d • h) := by
            rw [hdiv, sub_zsmul, mul_comm, mul_zsmul, natCast_zsmul, ← sub_eq_add_neg]
          rw [hsub]
          exact K.sub_mem hm (K.zsmul_mem hd_mem _)
        have hr0 : r.toNat = 0 := by
          by_contra hrne
          have hpos' : 0 < r.toNat := Nat.pos_of_ne_zero hrne
          have hlt' : r.toNat < d := by omega
          have hmem' : r.toNat • h ∈ K := by
            rw [← natCast_zsmul, Int.toNat_of_nonneg hr_nonneg]
            exact hr_mem
          exact hd_min r.toNat hpos' hlt' hmem'
        have hr_eq0 : r = 0 := by omega
        exact Int.dvd_of_emod_eq_zero hr_eq0
      have hd_dvd_e : d ∣ e := by
        have h1 : (d : ℤ) ∣ (e : ℤ) := hd_dvd e (by rw [natCast_zsmul, hexp h]; exact K.zero_mem)
        exact_mod_cast h1
      obtain ⟨q, hq⟩ := hd_dvd_e
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp
        · simp at hq; omega
        · exact hp
      let z0 : ZMod e := ψ ⟨d • h, hd_mem⟩
      have hqz0 : q • z0 = 0 := by
        have h1 : q • (⟨d • h, hd_mem⟩ : K) = 0 := by
          ext
          change q • (d • h) = 0
          rw [← mul_nsmul', mul_comm q d, ← hq, hexp h]
        calc q • z0 = ψ (q • ⟨d • h, hd_mem⟩) := (map_nsmul ψ q _).symm
          _ = ψ 0 := by rw [h1]
          _ = 0 := ψ.map_zero
      have hd_dvd_val : d ∣ z0.val := by
        have hcast : ((q * z0.val : ℕ) : ZMod e) = 0 := by
          simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hqz0
        have hedvd : e ∣ q * z0.val := (ZMod.natCast_eq_zero_iff (q * z0.val) e).mp hcast
        have hedvd' : q * d ∣ q * z0.val := by
          rw [mul_comm q d, ← hq]
          exact hedvd
        exact (Nat.mul_dvd_mul_iff_left hq_pos).mp hedvd'
      let b : ZMod e := ((z0.val / d : ℕ) : ZMod e)
      have hdb : d • b = z0 := by
        have hmul : d * (z0.val / d) = z0.val := Nat.mul_div_cancel' hd_dvd_val
        calc d • b = ((d * (z0.val / d) : ℕ) : ZMod e) := by
              simp [b, nsmul_eq_mul, Nat.cast_mul]
          _ = ((z0.val : ℕ) : ZMod e) := by rw [hmul]
          _ = z0 := ZMod.natCast_zmod_val z0
      let K' : AddSubgroup A := K ⊔ AddSubgroup.zmultiples h
      have hKle : K ≤ K' := le_sup_left
      have hzmle : AddSubgroup.zmultiples h ≤ K' := le_sup_right
      have hK'_mem : ∀ x : A, x ∈ K' ↔ ∃ k : K, ∃ m : ℤ, x = (k : A) + m • h := by
        intro x
        rw [AddSubgroup.mem_sup]
        constructor
        · rintro ⟨k, hk, y, hy, rfl⟩
          obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
          exact ⟨⟨k, hk⟩, m, rfl⟩
        · rintro ⟨k, m, rfl⟩
          exact ⟨k, k.2, m • h, AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩, rfl⟩
      have hwell : ∀ (k₁ k₂ : K) (m₁ m₂ : ℤ),
          (k₁ : A) + m₁ • h = (k₂ : A) + m₂ • h → ψ k₁ + m₁ • b = ψ k₂ + m₂ • b := by
        intro k₁ k₂ m₁ m₂ heq
        have hdiff : (m₁ - m₂) • h = (k₂ : A) - (k₁ : A) := by
          rw [sub_zsmul, ← sub_eq_add_neg]
          apply eq_sub_of_add_eq
          calc m₁ • h - m₂ • h + (k₁ : A) = ((k₁ : A) + m₁ • h) - m₂ • h := by abel
            _ = ((k₂ : A) + m₂ • h) - m₂ • h := by rw [heq]
            _ = (k₂ : A) := by abel
        have hmem : (m₁ - m₂) • h ∈ K := hdiff.symm ▸ K.sub_mem k₂.2 k₁.2
        obtain ⟨t, ht⟩ := hd_dvd (m₁ - m₂) hmem
        have hk_eq : k₂ - k₁ = t • (⟨d • h, hd_mem⟩ : K) := by
          ext
          change (k₂ : A) - (k₁ : A) = t • (d • h)
          rw [← hdiff, ht, mul_comm, mul_zsmul, natCast_zsmul]
        have hψ : ψ k₂ - ψ k₁ = (m₁ - m₂) • b := by
          calc ψ k₂ - ψ k₁ = ψ (k₂ - k₁) := (ψ.map_sub k₂ k₁).symm
            _ = ψ (t • ⟨d • h, hd_mem⟩) := by rw [hk_eq]
            _ = t • z0 := map_zsmul ψ t _
            _ = t • (d • b) := by rw [hdb]
            _ = (d * t) • b := by rw [mul_comm, mul_zsmul, natCast_zsmul]
            _ = (m₁ - m₂) • b := by rw [← ht]
        rw [sub_zsmul, ← sub_eq_add_neg] at hψ
        apply eq_of_sub_eq_zero
        calc ψ k₁ + m₁ • b - (ψ k₂ + m₂ • b)
            = -((ψ k₂ - ψ k₁) - (m₁ • b - m₂ • b)) := by abel
          _ = -((m₁ • b - m₂ • b) - (m₁ • b - m₂ • b)) := by rw [hψ]
          _ = 0 := by abel
      let ψ'_fun : K' → ZMod e := fun x =>
        let p := (hK'_mem x.1).mp x.2
        ψ p.choose + p.choose_spec.choose • b
      have hψ'_spec : ∀ (x : K') (k : K) (m : ℤ),
          (x : A) = (k : A) + m • h → ψ'_fun x = ψ k + m • b := by
        intro x k m hx
        dsimp only [ψ'_fun]
        set p := (hK'_mem x.1).mp x.2
        exact hwell p.choose k p.choose_spec.choose m (p.choose_spec.choose_spec.symm.trans hx)
      let ψ' : K' →+ ZMod e := {
        toFun := ψ'_fun
        map_zero' := by
          rw [hψ'_spec 0 0 0 (by simp)]
          simp
        map_add' := fun x y => by
          obtain ⟨k₁, m₁, hx⟩ := (hK'_mem x.1).mp x.2
          obtain ⟨k₂, m₂, hy⟩ := (hK'_mem y.1).mp y.2
          rw [hψ'_spec x k₁ m₁ hx, hψ'_spec y k₂ m₂ hy]
          rw [hψ'_spec (x + y) (k₁ + k₂) (m₁ + m₂) (by
            change (x : A) + (y : A) = ((k₁ : A) + (k₂ : A)) + (m₁ + m₂) • h
            rw [hx, hy, add_zsmul]; abel)]
          rw [ψ.map_add, add_zsmul]
          abel
      }
      have hlt : Fintype.card K < Fintype.card K' :=
        Fintype.card_lt_of_injective_of_notMem
          (fun x : K => (⟨x.1, hKle x.2⟩ : K'))
          (fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))
          (by
            intro hmem
            obtain ⟨x, hx⟩ := hmem
            have hxeq : (x : A) = h := congrArg Subtype.val hx
            exact hh (hxeq ▸ x.2))
          (b := ⟨h, hzmle (AddSubgroup.mem_zmultiples h)⟩)
      have hcard_le : Fintype.card K' ≤ Fintype.card A :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hn' : Fintype.card A - Fintype.card K' < n := by omega
      obtain ⟨Ψ, hΨ⟩ := ih (Fintype.card A - Fintype.card K') hn' K' ψ' rfl
      refine ⟨Ψ, fun k => ?_⟩
      have h1 : Ψ (k : A) = ψ' ⟨(k : A), hKle k.2⟩ := hΨ ⟨(k : A), hKle k.2⟩
      rw [h1]
      have h2 := hψ'_spec ⟨(k : A), hKle k.2⟩ k 0 (by simp)
      change ψ'_fun ⟨(k : A), hKle k.2⟩ = ψ k
      simpa using h2

theorem clause1_profinite
    (k G S : Type) [Field k] [Fintype k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Fintype S] (F : S → G) :
    ProfiniteTraceSurjective G k S F ↔ FrobIndepModAbExp G k S F := by
  classical
  set e : ℕ := Fintype.card k - 1 with he_def
  have he_pos : 0 < e := card_sub_one_pos k
  have : NeZero e := ⟨Nat.ne_of_gt he_pos⟩
  have : (abExpSubgroup G e).Normal := abExpSubgroup_normal G e
  constructor
  · intro hsurj l c hl hprod x₀ hx₀
    obtain ⟨u, hu_ord, _⟩ := exists_units_generator k
    rw [← he_def] at hu_ord
    let f : S → kˣ := fun x => if x = x₀ then u else 1
    obtain ⟨ρ, hρ_open, hρ_eval⟩ := hsurj f
    have hker : abExpSubgroup G e ≤ ρ.ker := abExpSubgroup_le_ker ρ hρ_open
    have h1 : ρ ((l.map (fun x => F x ^ (c x).val)).prod) = 1 := hker hprod
    have h2 : ρ ((l.map (fun x => F x ^ (c x).val)).prod) =
        (l.map (fun x => f x ^ (c x).val)).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp [Function.comp, map_pow, hρ_eval]
    rw [h2] at h1
    have h3 : (l.map (fun x => f x ^ (c x).val)).prod = u ^ (c x₀).val := by
      simpa [f] using list_prod_single l hl x₀ hx₀ (fun x => f x ^ (c x).val)
        (fun x hx => by simp [f, hx])
    rw [h3] at h1
    have hdvd : e ∣ (c x₀).val := hu_ord ▸ orderOf_dvd_of_pow_eq_one h1
    have hlt : (c x₀).val < e := ZMod.val_lt (c x₀)
    have hval0 : (c x₀).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    rw [← ZMod.natCast_zmod_val (c x₀), hval0, Nat.cast_zero]
  · intro hindep f
    let l_univ : List S := Finset.univ.toList
    have hl_nodup : l_univ.Nodup := Finset.nodup_toList _
    have hl_mem : ∀ x : S, x ∈ l_univ := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
    let prodOf : (S → ZMod e) → G := fun c => (l_univ.map (fun x => F x ^ (c x).val)).prod
    have hsep : ∀ c : {c : S → ZMod e // c ≠ 0},
        ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧
          abExpSubgroup G e ≤ U ∧ prodOf c.1 ∉ U := by
      intro c
      have hnot : prodOf c.1 ∉ abExpSubgroup G e := by
        intro hmem
        apply c.2
        funext x
        exact hindep l_univ c.1 hl_nodup hmem x (hl_mem x)
      exact exists_openNormal_sep (abExpSubgroup G e) isClosed_closure hnot
    choose U_of hU_norm hU_open hU_le hU_not using hsep
    let U_fin : Subgroup G := ⨅ c : {c : S → ZMod e // c ≠ 0}, U_of c
    have hU_fin_norm : U_fin.Normal := by
      constructor
      intro n hn g
      rw [Subgroup.mem_iInf] at hn ⊢
      intro c
      have hnc := hU_norm c
      exact hnc.conj_mem n (hn c) g
    have hU_fin_open : IsOpen (U_fin : Set G) := by
      have heq : (U_fin : Set G) = ⋂ c : {c : S → ZMod e // c ≠ 0}, (U_of c : Set G) := by
        ext g; simp [U_fin]
      rw [heq]
      exact isOpen_iInter_of_finite hU_open
    have hN_le_U : abExpSubgroup G e ≤ U_fin := le_iInf hU_le
    have hprod_not_U : ∀ c : S → ZMod e, c ≠ 0 → prodOf c ∉ U_fin := by
      intro c hc hmem
      rw [Subgroup.mem_iInf] at hmem
      exact hU_not ⟨c, hc⟩ (hmem ⟨c, hc⟩)
    let π : G →* G ⧸ U_fin := QuotientGroup.mk' U_fin
    have hcomm : ∀ a b : G ⧸ U_fin, a * b = b * a := by
      intro a b
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U_fin a
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective U_fin b
      have hmem : g * h * g⁻¹ * h⁻¹ ∈ U_fin :=
        hN_le_U (subset_closure (Subgroup.subset_closure (Or.inl ⟨g, h, rfl⟩)))
      have h1 : π (g * h * g⁻¹ * h⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      simp only [map_mul, map_inv] at h1
      calc π g * π h = (π g * π h * (π g)⁻¹ * (π h)⁻¹) * (π h * π g) := by group
        _ = 1 * (π h * π g) := by rw [h1]
        _ = π h * π g := one_mul _
    have hexp : ∀ a : G ⧸ U_fin, a ^ e = 1 := by
      intro a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U_fin a
      have hmem : g ^ e ∈ U_fin :=
        hN_le_U (subset_closure (Subgroup.subset_closure (Or.inr ⟨g, rfl⟩)))
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hmem
    let hCG : CommGroup (G ⧸ U_fin) := {
      (inferInstance : Group (G ⧸ U_fin)) with
      mul_comm := hcomm
    }
    have hfin : Finite (G ⧸ U_fin) := finite_quotient_of_isOpen U_fin hU_fin_open
    let _ : Fintype (G ⧸ U_fin) := Fintype.ofFinite (G ⧸ U_fin)
    let _ : Fintype (Additive (G ⧸ U_fin)) := Fintype.ofFinite _
    let Φ_fun : (S → ZMod e) → Additive (G ⧸ U_fin) := fun c =>
      Additive.ofMul (∏ x : S, π (F x) ^ (c x).val)
    have hpow_zmod : ∀ (a : G ⧸ U_fin) (m n : ZMod e),
        a ^ (m + n).val = a ^ m.val * a ^ n.val := by
      intro a m n
      rw [ZMod.val_add, ← pow_add]
      have hmod : (m.val + n.val) = e * ((m.val + n.val) / e) + (m.val + n.val) % e :=
        (Nat.div_add_mod _ _).symm
      conv_rhs => rw [hmod, pow_add, pow_mul, hexp a, one_pow, one_mul]
    let Φ : (S → ZMod e) →+ Additive (G ⧸ U_fin) := {
      toFun := Φ_fun
      map_zero' := by
        change Additive.ofMul (∏ x : S, π (F x) ^ (0 : ZMod e).val) = Additive.ofMul 1
        simp
      map_add' := fun c₁ c₂ => by
        change Additive.ofMul (∏ x : S, π (F x) ^ (c₁ x + c₂ x).val) =
          Additive.ofMul ((∏ x : S, π (F x) ^ (c₁ x).val) * (∏ x : S, π (F x) ^ (c₂ x).val))
        congr 1
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => hpow_zmod _ _ _
    }
    have hΦ_eq_π : ∀ c : S → ZMod e, Additive.toMul (Φ c) = π (prodOf c) := by
      intro c
      change (∏ x : S, π (F x) ^ (c x).val) = π ((l_univ.map (fun x => F x ^ (c x).val)).prod)
      rw [map_list_prod, List.map_map]
      have hfin_eq : (∏ x : S, π (F x) ^ (c x).val) =
          (l_univ.map (fun x => π (F x) ^ (c x).val)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hfin_eq]
      congr 1
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      by_contra hne
      have h1 : π (prodOf c) = 1 := by
        rw [← hΦ_eq_π c, hc]; rfl
      exact hprod_not_U c hne ((QuotientGroup.eq_one_iff _).mp h1)
    obtain ⟨u, hu_ord, hu_gen⟩ := exists_units_generator k
    rw [← he_def] at hu_ord
    have hlog : ∀ x : S, ∃ m : ZMod e, u ^ m.val = f x := by
      intro x
      obtain ⟨n, hn⟩ := hu_gen (f x)
      refine ⟨(n : ZMod e), ?_⟩
      rw [ZMod.val_natCast, ← hu_ord, pow_mod_orderOf, hn]
    choose m_of hm_of using hlog
    let eval_f : (S → ZMod e) →+ ZMod e := {
      toFun := fun c => ∑ x : S, c x * m_of x
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    }
    let K : AddSubgroup (Additive (G ⧸ U_fin)) := Φ.range
    let ψ₀ : K →+ ZMod e := {
      toFun := fun y => eval_f y.2.choose
      map_zero' := by
        have h0 : (0 : K).2.choose = 0 := hΦ_inj ((0 : K).2.choose_spec.trans Φ.map_zero.symm)
        rw [h0, eval_f.map_zero]
      map_add' := fun y₁ y₂ => by
        have hsum : (y₁ + y₂).2.choose = y₁.2.choose + y₂.2.choose :=
          hΦ_inj (by
            rw [(y₁ + y₂).2.choose_spec, Φ.map_add, y₁.2.choose_spec, y₂.2.choose_spec]
            rfl)
        rw [hsum, eval_f.map_add]
    }
    have hψ₀_Φ : ∀ c : S → ZMod e, ψ₀ ⟨Φ c, ⟨c, rfl⟩⟩ = eval_f c := fun c => by
      change eval_f (⟨c, rfl⟩ : Φ c ∈ K).choose = eval_f c
      congr 1
      exact hΦ_inj (⟨c, rfl⟩ : Φ c ∈ K).choose_spec
    have hexp_add : ∀ a : Additive (G ⧸ U_fin), e • a = 0 := fun a => by
      change Additive.ofMul (Additive.toMul a ^ e) = Additive.ofMul 1
      rw [hexp]
    obtain ⟨Ψ, hΨ⟩ := exists_extend_addHom_zmod he_pos hexp_add K ψ₀
    let toU : ZMod e → kˣ := fun m => u ^ m.val
    have htoU_add : ∀ a b : ZMod e, toU (a + b) = toU a * toU b := by
      intro a b
      dsimp only [toU]
      rw [ZMod.val_add, ← pow_add]
      have hmod := pow_mod_orderOf u (a.val + b.val)
      rwa [hu_ord] at hmod
    let ρ : G →* kˣ := {
      toFun := fun g => toU (Ψ (Additive.ofMul (π g)))
      map_one' := by
        have : Additive.ofMul (π 1) = (0 : Additive (G ⧸ U_fin)) := by
          rw [map_one]; rfl
        rw [this, Ψ.map_zero]
        simp [toU]
      map_mul' := fun g₁ g₂ => by
        have : Additive.ofMul (π (g₁ * g₂)) =
            Additive.ofMul (π g₁) + Additive.ofMul (π g₂) := by
          rw [map_mul]; rfl
        rw [this, Ψ.map_add, htoU_add]
    }
    refine ⟨ρ, ?_, ?_⟩
    · intro W
      have hle_ker : U_fin ≤ ρ.ker := by
        intro g hg
        rw [MonoidHom.mem_ker]
        have h1 : π g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
        change toU (Ψ (Additive.ofMul (π g))) = 1
        rw [h1]
        change toU (Ψ 0) = 1
        rw [Ψ.map_zero]
        simp [toU]
      have heq : ρ ⁻¹' W = ⋃ g ∈ (ρ ⁻¹' W), (fun y : G => g⁻¹ * y) ⁻¹' (U_fin : Set G) := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
        constructor
        · intro hy
          exact ⟨y, hy, by simp⟩
        · rintro ⟨g, hg, hgy⟩
          have hρy : ρ y = ρ g := by
            have : ρ (g⁻¹ * y) = 1 := hle_ker hgy
            rw [map_mul, map_inv] at this
            exact (inv_mul_eq_one.mp this).symm
          exact hρy ▸ hg
      rw [heq]
      exact isOpen_biUnion fun g _ => hU_fin_open.preimage (continuous_const.mul continuous_id)
    · intro x
      let δ : S → ZMod e := Pi.single x (1 : ZMod e)
      have hΦδ : Φ δ = Additive.ofMul (π (F x)) := by
        change Additive.ofMul (∏ y : S, π (F y) ^ (δ y).val) = Additive.ofMul (π (F x))
        congr 1
        rw [Finset.prod_eq_single x]
        · simp only [δ, Pi.single_eq_same]
          by_cases he1 : e = 1
          · have h1 : π (F x) = 1 := by simpa [he1] using hexp (π (F x))
            simp [h1]
          · have : Fact (1 < e) := ⟨by omega⟩
            rw [ZMod.val_one, pow_one]
        · intro y _ hy
          simp [δ, Pi.single_eq_of_ne hy]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      change toU (Ψ (Additive.ofMul (π (F x)))) = f x
      rw [← hΦδ, hΨ ⟨Φ δ, ⟨δ, rfl⟩⟩, hψ₀_Φ δ]
      have heval : eval_f δ = m_of x := by
        change (∑ y : S, δ y * m_of y) = m_of x
        rw [Finset.sum_eq_single x]
        · simp [δ]
        · intro y _ hy; simp [δ, Pi.single_eq_of_ne hy]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [heval]
      exact hm_of x

end ProfiniteCriterion

/-! ### Section 3: Eigenspace projections & Clause 2 (Unique Frobenius monodromy) -/

section EigenspacesAndClause2

/-- Scalar action of `k` on an `A`-algebra `B` over a `k`-algebra `A`. -/
def kToB (k A B : Type) [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra A B] : k →+* B :=
  (algebraMap A B).comp (algebraMap k A)

lemma action_kToB {k A B : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra A B] (action : kˣ →* (B ≃ₐ[A] B)) (g : kˣ) (c : k) :
    action g (kToB k A B c) = kToB k A B c :=
  (action g).commutes (algebraMap k A c)

/-- The `m`-th `kˣ`-eigenspace projection on `B`. -/
def eigenProj (k A B : Type) [Field k] [Fintype k] [DecidableEq k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra A B] (action : kˣ →* (B ≃ₐ[A] B)) (m : ℕ) : B →ₗ[A] B where
  toFun b := - ∑ g : kˣ, kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * action g b
  map_add' b₁ b₂ := by
    simp only [map_add, mul_add, Finset.sum_add_distrib, neg_add]
  map_smul' a b := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, (action _).commutes,
      Finset.mul_sum, mul_neg]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    ring

lemma action_eigenProj {k A B : Type} [Field k] [Fintype k] [DecidableEq k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra A B]
    (action : kˣ →* (B ≃ₐ[A] B)) (m : ℕ) (h : kˣ) (b : B) :
    action h (eigenProj k A B action m b) =
      kToB k A B ((h : k) ^ m) * eigenProj k A B action m b := by
  simp only [eigenProj, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_sum, map_mul,
    action_kToB, mul_neg, Finset.mul_sum]
  congr 1
  have hlhs : (∑ g : kˣ, kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * action h (action g b)) =
      ∑ g : kˣ, kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * action (h * g) b := by
    refine Finset.sum_congr rfl fun g _ => by rw [map_mul]; rfl
  rw [hlhs]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  change kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * action (h * g) b =
    kToB k A B ((h : k) ^ m) * (kToB k A B ((((h * g)⁻¹ : kˣ) : k) ^ m) * action (h * g) b)
  rw [← mul_assoc, ← map_mul, ← mul_pow]
  congr 2
  rw [← Units.val_mul, mul_inv_rev, mul_comm g⁻¹ h⁻¹, mul_inv_cancel_left]

lemma sum_eigenProj {k A B : Type} [Field k] [Fintype k] [DecidableEq k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra A B]
    (action : kˣ →* (B ≃ₐ[A] B)) (b : B) :
    (∑ m ∈ Finset.range (Fintype.card k - 1), eigenProj k A B action m b) = b := by
  simp only [eigenProj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have hinner : ∀ g : kˣ,
      (∑ m ∈ Finset.range (Fintype.card k - 1),
        kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * action g b) =
      if g = 1 then -b else 0 := by
    intro g
    rw [← Finset.sum_mul, ← map_sum]
    by_cases hg : g = 1
    · subst hg
      simp only [inv_one, Units.val_one, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, natCast_card_sub_one_eq_neg_one k, map_neg, map_one,
        AlgEquiv.one_apply, neg_one_mul, ite_true]
    · have hinv : ((g⁻¹ : kˣ) : k) ≠ 1 := by
        intro h1
        apply hg
        have : g⁻¹ = 1 := Units.ext h1
        exact inv_eq_one.mp this
      have hgeom : (∑ m ∈ Finset.range (Fintype.card k - 1), ((g⁻¹ : kˣ) : k) ^ m) = 0 := by
        have hmul : (∑ m ∈ Finset.range (Fintype.card k - 1), ((g⁻¹ : kˣ) : k) ^ m) *
            (((g⁻¹ : kˣ) : k) - 1) =
            ((g⁻¹ : kˣ) : k) ^ (Fintype.card k - 1) - 1 :=
          geom_sum_mul _ _
        rw [unit_val_pow_card_sub_one k g⁻¹, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hinv)
      rw [hgeom, map_zero, zero_mul, if_neg hg]
  simp_rw [hinner]
  simp

lemma eigenProj_eq_self_of_eigen {k A B : Type} [Field k] [Fintype k] [DecidableEq k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra A B]
    (action : kˣ →* (B ≃ₐ[A] B)) {m : ℕ} {b : B}
    (hb : ∀ g : kˣ, action g b = kToB k A B ((g : k) ^ m) * b) :
    eigenProj k A B action m b = b := by
  simp only [eigenProj, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ g : kˣ, kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * action g b = b := fun g => by
    rw [hb g, ← mul_assoc, ← map_mul, ← mul_pow]
    simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, card_units_eq k]
  have hcast : (Fintype.card k - 1) • b = kToB k A B ((Fintype.card k - 1 : ℕ) : k) * b := by
    rw [map_natCast, nsmul_eq_mul]
  rw [hcast, natCast_card_sub_one_eq_neg_one k, map_neg, map_one, neg_one_mul, neg_neg]

lemma exists_eigen_partition {k A B : Type} [Field k] [Fintype k] [DecidableEq k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra A B] (action : kˣ →* (B ≃ₐ[A] B))
    (hsurj : Function.Surjective (galoisMap k A B action)) (m : ℕ) :
    ∃ (n : ℕ) (x y : Fin n → B),
      (∀ i, ∀ g : kˣ, action g (x i) = kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * x i) ∧
      (∀ i, ∀ g : kˣ, action g (y i) = kToB k A B ((g : k) ^ m) * y i) ∧
      (∑ i : Fin n, x i * y i) = 1 := by
  let δ : kˣ → B := fun g => if g = 1 then 1 else 0
  obtain ⟨z, hz⟩ := hsurj δ
  have hsum : ∃ (l : List (B × B)),
      ∀ g : kˣ, (l.map (fun p => p.1 * action g p.2)).sum = δ g := by
    have hz_eq : ∀ g : kˣ, galoisMap k A B action z g = δ g := fun g => congrFun hz g
    suffices ∀ z : TensorProduct A B B, ∃ l : List (B × B),
        ∀ g : kˣ, (l.map (fun p => p.1 * action g p.2)).sum = galoisMap k A B action z g by
      obtain ⟨l, hl⟩ := this z
      exact ⟨l, fun g => (hl g).trans (hz_eq g)⟩
    intro z'
    refine TensorProduct.induction_on z' ?_ ?_ ?_
    · exact ⟨[], fun g => by simp⟩
    · intro a b
      refine ⟨[(a, b)], fun g => ?_⟩
      simp [galoisMap]
    · rintro z₁ z₂ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
      refine ⟨l₁ ++ l₂, fun g => ?_⟩
      rw [List.map_append, List.sum_append, hl₁ g, hl₂ g, map_add, Pi.add_apply]
  obtain ⟨l, hl⟩ := hsum
  have h1' : (∑ i : Fin l.length,
      (- (l.get i).1) * eigenProj k A B action m (l.get i).2) = 1 := by
    have hδ : (∑ g : kˣ, kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * δ g) = (1 : B) := by
      rw [Finset.sum_eq_single (1 : kˣ)]
      · simp [δ]
      · intro g _ hg; simp [δ, hg]
      · intro h; exact absurd (Finset.mem_univ 1) h
    have hl' : ∀ g : kˣ, (∑ i : Fin l.length, (l.get i).1 * action g (l.get i).2) = δ g := by
      intro g
      rw [← hl g]
      conv_rhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
      rfl
    have h2 : (1 : B) =
        ∑ i : Fin l.length,
          (l.get i).1 * (∑ g : kˣ, kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * action g (l.get i).2) := by
      rw [← hδ]
      simp_rw [← hl', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun g _ => by ring
    simp only [eigenProj, LinearMap.coe_mk, AddHom.coe_mk, neg_mul, mul_neg, neg_neg]
    exact h2.symm
  let m' : ℕ := (Fintype.card k - 1) - (m % (Fintype.card k - 1))
  have hm'_eq : ∀ g : kˣ, ((g : k) ^ m') = ((g⁻¹ : kˣ) : k) ^ m := by
    intro g
    have hpos : 0 < Fintype.card k - 1 := card_sub_one_pos k
    have hlt : m % (Fintype.card k - 1) < Fintype.card k - 1 := Nat.mod_lt m hpos
    have hmul : ((g : k) ^ m') * ((g : k) ^ (m % (Fintype.card k - 1))) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), unit_val_pow_card_sub_one k g]
    have hmod : (g : k) ^ m = (g : k) ^ (m % (Fintype.card k - 1)) := by
      have hdiv := (Nat.div_add_mod m (Fintype.card k - 1)).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, unit_val_pow_card_sub_one k g, one_pow, one_mul]
    have hinv : ((g⁻¹ : kˣ) : k) ^ m * (g : k) ^ m = 1 := by
      rw [← mul_pow]; simp
    rw [hmod] at hinv
    have hne : (g : k) ^ (m % (Fintype.card k - 1)) ≠ 0 := pow_ne_zero _ g.ne_zero
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  have hproj0 : eigenProj k A B action 0 (1 : B) = 1 :=
    eigenProj_eq_self_of_eigen action (fun g => by simp)
  have hproj_term : ∀ i : Fin l.length,
      eigenProj k A B action 0 ((- (l.get i).1) * eigenProj k A B action m (l.get i).2) =
        eigenProj k A B action m' (- (l.get i).1) * eigenProj k A B action m (l.get i).2 := by
    intro i
    simp only [eigenProj, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, map_one, one_mul, map_mul]
    rw [neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have hact : action g (eigenProj k A B action m (l.get i).2) =
        kToB k A B ((g : k) ^ m) * eigenProj k A B action m (l.get i).2 :=
      action_eigenProj action m g _
    have hact' :
        action g (-∑ x : kˣ, kToB k A B (((x⁻¹ : kˣ) : k) ^ m) * action x (l.get i).2) =
          kToB k A B ((g : k) ^ m) *
            (-∑ x : kˣ, kToB k A B (((x⁻¹ : kˣ) : k) ^ m) * action x (l.get i).2) := hact
    rw [hact']
    have hinv : ((g⁻¹ : kˣ) : k) ^ m' = (g : k) ^ m := by
      have := hm'_eq g⁻¹
      simpa using this
    rw [hinv]
    ring
  have hsum_final :
      (∑ i : Fin l.length,
        eigenProj k A B action m' (- (l.get i).1) * eigenProj k A B action m (l.get i).2) = 1 := by
    calc (∑ i : Fin l.length,
          eigenProj k A B action m' (- (l.get i).1) * eigenProj k A B action m (l.get i).2)
        = ∑ i : Fin l.length,
            eigenProj k A B action 0 ((- (l.get i).1) * eigenProj k A B action m (l.get i).2) := by
          refine Finset.sum_congr rfl fun i _ => (hproj_term i).symm
      _ = eigenProj k A B action 0
            (∑ i : Fin l.length, (- (l.get i).1) * eigenProj k A B action m (l.get i).2) :=
          (map_sum (eigenProj k A B action 0) _ _).symm
      _ = eigenProj k A B action 0 1 := by rw [h1']
      _ = 1 := hproj0
  refine ⟨l.length,
    fun i => eigenProj k A B action m' (- (l.get i).1),
    fun i => eigenProj k A B action m (l.get i).2,
    fun i g => ?_, fun i g => action_eigenProj action m g _, hsum_final⟩
  rw [action_eigenProj action m' g, hm'_eq g]

lemma ideal_map_eq_smul_top {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A) :
    (Ideal.map (algebraMap A B) I : Set B) =
      ((I • (⊤ : Submodule A B) : Submodule A B) : Set B) := by
  ext b
  change b ∈ Ideal.map (algebraMap A B) I ↔ b ∈ I • (⊤ : Submodule A B)
  rw [Ideal.map]
  constructor
  · intro hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨a, ha, rfl⟩
      have h1 : algebraMap A B a = a • (1 : B) := by rw [Algebra.smul_def, mul_one]
      rw [h1]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [smul_eq_mul]
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha y _
        have : r * (a • y) = a • (r * y) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [this]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      · intro x₁ x₂ hx₁ hx₂
        rw [mul_add]
        exact Submodule.add_mem _ hx₁ hx₂
  · intro hb
    refine Submodule.smul_induction_on hb ?_ ?_
    · intro a ha y _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right y _ (Ideal.mem_map_of_mem _ ha)
    · intro x₁ x₂ hx₁ hx₂
      exact Ideal.add_mem _ hx₁ hx₂

lemma fiber_nontrivial {k A B : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra A B] (hff : Module.FaithfullyFlat A B) (x : A →ₐ[k] k) :
    Nontrivial (B ⧸ fiberIdeal k A B x) := by
  have hker_ne : RingHom.ker x.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ RingHom.ker x.toRingHom := htop ▸ trivial
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_one] at h1
    exact one_ne_zero h1
  have hsmul : RingHom.ker x.toRingHom • (⊤ : Submodule A B) ≠ ⊤ :=
    ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A B).mp hff).2 _ hker_ne
  have hne : fiberIdeal k A B x ≠ ⊤ := by
    intro htop
    apply hsmul
    rw [Submodule.eq_top_iff']
    intro b
    have hb : b ∈ (fiberIdeal k A B x : Set B) := by rw [htop]; trivial
    rw [fiberIdeal, ideal_map_eq_smul_top] at hb
    exact hb
  exact Ideal.Quotient.nontrivial_iff.mpr hne

lemma add_pow_card_field {k C : Type} [Field k] [Fintype k] [CommRing C] [Algebra k C]
    [Nontrivial C] (x y : C) :
    (x + y) ^ Fintype.card k = x ^ Fintype.card k + y ^ Fintype.card k := by
  let p : ℕ := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨d, _, hd⟩ := FiniteField.card k p
  have hcharC : CharP C p :=
    charP_of_injective_algebraMap (algebraMap k C).injective p
  rw [hd]
  exact add_pow_char_pow x y p d

lemma sum_pow_card_field {k C ι : Type} [Field k] [Fintype k] [CommRing C] [Algebra k C]
    [Nontrivial C] (s : Finset ι) (f : ι → C) :
    (∑ i ∈ s, f i) ^ Fintype.card k = ∑ i ∈ s, (f i) ^ Fintype.card k := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have hpos : 0 < Fintype.card k := Nat.zero_lt_of_lt (one_lt_card_field k)
    simp [zero_pow (Nat.ne_of_gt hpos)]
  · intro a t ha ih
    rw [Finset.sum_insert ha, add_pow_card_field, ih, Finset.sum_insert ha]

theorem clause2_unique_frob
    (k A B : Type) [Field k] [Fintype k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra A B] (action : kˣ →* (B ≃ₐ[A] B))
    (hcov : IsGaloisCover k A B action) (x : A →ₐ[k] k) :
    ∃! v : kˣ, IsGeomFrobAt k A B action x v := by
  classical
  rcases hcov with ⟨_hfin, hff, _het, hbij⟩
  let I : Ideal B := fiberIdeal k A B x
  let C : Type := B ⧸ I
  let mk : B →+* C := Ideal.Quotient.mk I
  have : Nontrivial C := fiber_nontrivial hff x
  let _ : Algebra k C := (mk.comp (kToB k A B)).toAlgebra
  have hmk_k : ∀ c : k, mk (kToB k A B c) = algebraMap k C c := fun _ => rfl
  have hmk_a : ∀ a : A, mk (algebraMap A B a) = algebraMap k C (x a) := by
    intro a
    rw [← hmk_k (x a)]
    apply Ideal.Quotient.eq.mpr
    have hmem : a - algebraMap k A (x a) ∈ RingHom.ker x.toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hmap := Ideal.mem_map_of_mem (algebraMap A B) hmem
    change algebraMap A B a - kToB k A B (x a) ∈ I
    dsimp only [I, fiberIdeal, kToB, RingHom.comp_apply]
    simpa [map_sub] using hmap
  have hmk_smul : ∀ (a : A) (b : B), mk (a • b) = (x a) • mk b := by
    intro a b
    rw [Algebra.smul_def, map_mul, hmk_a a, Algebra.smul_def]
  have hsmul_AC : ∀ (a : A) (c : C), a • c = (x a) • c := by
    intro a c
    refine Quotient.inductionOn c fun b => ?_
    change mk (a • b) = (x a) • mk b
    exact hmk_smul a b
  have hI_inv : ∀ (g : kˣ) (b : B), b ∈ I → action g b ∈ I := by
    intro g b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨a, ha, rfl⟩
      rw [(action g).commutes a]
      exact Ideal.mem_map_of_mem _ ha
    · simp
    · intro u v _ _ hu hv; rw [map_add]; exact I.add_mem hu hv
    · intro r u _ hu; rw [smul_eq_mul, map_mul]; exact I.mul_mem_left _ hu
  let actC : kˣ → (C →+* C) := fun g =>
    Ideal.Quotient.lift I (mk.comp (action g).toRingHom)
      (fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (hI_inv g b hb))
  have hactC_mk : ∀ (g : kˣ) (b : B), actC g (mk b) = mk (action g b) := fun _ _ => rfl
  have hactC_k : ∀ (g : kˣ) (c : k), actC g (algebraMap k C c) = algebraMap k C c := by
    intro g c
    rw [← hmk_k, hactC_mk, action_kToB, hmk_k]
  have hex_lam : ∃ lam : C →ₗ[k] k, lam 1 = 1 := by
    let β := Module.Basis.ofVectorSpace k C
    have hex : ∃ i, β.repr (1 : C) i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : β.repr (1 : C) = 0 := Finsupp.ext hall
      exact one_ne_zero (β.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := hex
    refine ⟨(β.repr (1 : C) i)⁻¹ • β.coord i, ?_⟩
    simp [inv_mul_cancel₀ hi]
  obtain ⟨lam, hlam1⟩ := hex_lam
  have hinv_in_k : ∀ b₀ : B, (∀ g : kˣ, action g b₀ = b₀) →
      ∃ α : k, mk b₀ = algebraMap k C α := by
    intro b₀ hb₀
    have hgal : galoisMap k A B action (b₀ ⊗ₜ[A] (1 : B)) =
        galoisMap k A B action ((1 : B) ⊗ₜ[A] b₀) := by
      funext g
      simp [galoisMap, hb₀ g]
    have hten : b₀ ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] b₀ := hbij.1 hgal
    let bil : B →ₗ[A] B →ₗ[A] C := {
      toFun := fun b₁ => {
        toFun := fun b₂ => lam (mk b₂) • mk b₁
        map_add' := fun u v => by rw [map_add, map_add, add_smul]
        map_smul' := fun a u => by
          rw [RingHom.id_apply, hmk_smul, map_smul, smul_eq_mul, mul_smul, hsmul_AC]
      }
      map_add' := fun u v => by
        ext b₂; simp [map_add, smul_add]
      map_smul' := fun a u => by
        ext b₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hmk_smul,
          hsmul_AC, RingHom.id_apply]
        exact smul_comm (lam (mk b₂)) (x a) (mk u)
    }
    let Φ := TensorProduct.lift bil
    have hΦ := congrArg Φ hten
    simp only [Φ, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk,
      map_one, hlam1, one_smul] at hΦ
    rw [Algebra.smul_def, mul_one] at hΦ
    exact ⟨lam (mk b₀), hΦ⟩
  obtain ⟨n, xs, ys, hxs, hys, hsum_xy⟩ := exists_eigen_partition action hbij.2 1
  have hprod_in_k : ∀ i : Fin n, ∃ α : k, mk (xs i * ys i) = algebraMap k C α := by
    intro i
    apply hinv_in_k (xs i * ys i)
    intro g
    rw [map_mul, hxs i g, hys i g]
    have hcancel : kToB k A B (((g⁻¹ : kˣ) : k) ^ 1) * kToB k A B ((g : k) ^ 1) = 1 := by
      rw [pow_one, pow_one, ← map_mul]
      simp
    calc (kToB k A B (((g⁻¹ : kˣ) : k) ^ 1) * xs i) * (kToB k A B ((g : k) ^ 1) * ys i)
        = (kToB k A B (((g⁻¹ : kˣ) : k) ^ 1) * kToB k A B ((g : k) ^ 1)) * (xs i * ys i) := by ring
      _ = 1 * (xs i * ys i) := by rw [hcancel]
      _ = xs i * ys i := one_mul _
  choose αs hαs using hprod_in_k
  have hex_i0 : ∃ i₀ : Fin n, αs i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (1 : C) = 0 := by
      have := congrArg mk hsum_xy
      rw [map_sum, map_one] at this
      rw [← this]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hαs i, hall i, map_zero]
    exact one_ne_zero h0
  obtain ⟨i₀, hi₀⟩ := hex_i0
  let t : C := mk (ys i₀)
  let t' : C := algebraMap k C (αs i₀)⁻¹ * mk (xs i₀)
  have ht_inv : t' * t = 1 := by
    dsimp only [t', t]
    rw [mul_assoc, ← map_mul, hαs i₀, ← map_mul, inv_mul_cancel₀ hi₀, map_one]
  have ht_eigen : ∀ g : kˣ, actC g t = algebraMap k C (g : k) * t := by
    intro g
    dsimp only [t]
    rw [hactC_mk, hys i₀ g, map_mul, pow_one, hmk_k]
  have hte_in_k : ∃ α : k, t ^ (Fintype.card k - 1) = algebraMap k C α := by
    have hpow_mk : t ^ (Fintype.card k - 1) = mk (ys i₀ ^ (Fintype.card k - 1)) := by
      rw [map_pow]
    rw [hpow_mk]
    apply hinv_in_k
    intro g
    rw [map_pow, hys i₀ g, mul_pow, pow_one, ← map_pow, unit_val_pow_card_sub_one k g,
      map_one, one_mul]
  obtain ⟨α, hα⟩ := hte_in_k
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hα
    have h1 : (1 : C) = 0 := by
      calc (1 : C) = (t' * t) ^ (Fintype.card k - 1) := by rw [ht_inv, one_pow]
        _ = t' ^ (Fintype.card k - 1) * t ^ (Fintype.card k - 1) := mul_pow _ _ _
        _ = t' ^ (Fintype.card k - 1) * 0 := by rw [hα]
        _ = 0 := mul_zero _
    exact one_ne_zero h1
  let c : kˣ := Units.mk0 α hα_ne
  have hproj_to_t : ∀ (m : ℕ) (b : B), ∃ β : k,
      mk (eigenProj k A B action m b) = algebraMap k C β * t ^ m := by
    intro m b
    let b_m := eigenProj k A B action m b
    have hinv_prod : ∀ g : kˣ, action g (xs i₀ ^ m * b_m) = xs i₀ ^ m * b_m := by
      intro g
      rw [map_mul, map_pow, hxs i₀ g, pow_one, mul_pow, ← map_pow, action_eigenProj]
      have hcancel : kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * kToB k A B ((g : k) ^ m) = 1 := by
        rw [← map_mul, ← mul_pow]; simp
      calc (kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * xs i₀ ^ m) *
            (kToB k A B ((g : k) ^ m) * b_m)
          = (kToB k A B (((g⁻¹ : kˣ) : k) ^ m) * kToB k A B ((g : k) ^ m)) *
              (xs i₀ ^ m * b_m) := by ring
        _ = 1 * (xs i₀ ^ m * b_m) := by rw [hcancel]
        _ = xs i₀ ^ m * b_m := one_mul _
    obtain ⟨γ, hγ⟩ := hinv_in_k (xs i₀ ^ m * b_m) hinv_prod
    refine ⟨(αs i₀)⁻¹ ^ m * γ, ?_⟩
    have h1 : t' ^ m * mk b_m = algebraMap k C ((αs i₀)⁻¹ ^ m * γ) := by
      dsimp only [t']
      rw [mul_pow, ← map_pow, mul_assoc, ← map_pow, ← map_mul, hγ, ← map_mul]
    calc mk b_m = (t ^ m * t' ^ m) * mk b_m := by
          rw [← mul_pow, mul_comm t t', ht_inv, one_pow, one_mul]
      _ = t ^ m * (t' ^ m * mk b_m) := by rw [mul_assoc]
      _ = t ^ m * algebraMap k C ((αs i₀)⁻¹ ^ m * γ) := by rw [h1]
      _ = algebraMap k C ((αs i₀)⁻¹ ^ m * γ) * t ^ m := by rw [mul_comm]
  have ht_frob : t ^ Fintype.card k = actC c t := by
    have hq : Fintype.card k = (Fintype.card k - 1) + 1 :=
      (Nat.sub_add_cancel (le_of_lt (one_lt_card_field k))).symm
    conv_lhs => rw [hq, pow_succ, hα]
    rw [ht_eigen c]
    rfl
  refine ⟨c⁻¹, ?_, ?_⟩
  · intro b
    rw [inv_inv]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_pow, ← hactC_mk]
    apply sub_eq_zero.mpr
    have hdecomp := congrArg mk (sum_eigenProj action b)
    rw [map_sum] at hdecomp
    rw [← hdecomp, sum_pow_card_field, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨β, hβ⟩ := hproj_to_t m b
    rw [hβ, mul_pow, ← map_pow, FiniteField.pow_card β, ← pow_mul, mul_comm m (Fintype.card k),
      pow_mul, ht_frob, map_mul, hactC_k, map_pow]
  · intro v hv
    have hv_t : actC v⁻¹ t = actC c t := by
      have hmem := hv (ys i₀)
      have h0 : mk (ys i₀ ^ Fintype.card k - action v⁻¹ (ys i₀)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_sub, map_pow, ← hactC_mk] at h0
      have heq : t ^ Fintype.card k = actC v⁻¹ t := sub_eq_zero.mp h0
      exact heq.symm.trans ht_frob
    rw [ht_eigen v⁻¹, ht_eigen c] at hv_t
    have hmul : t' * (algebraMap k C (v⁻¹ : kˣ) * t) = t' * (algebraMap k C (c : k) * t) :=
      congrArg (fun z => t' * z) hv_t
    have hl : t' * (algebraMap k C (v⁻¹ : kˣ) * t) = algebraMap k C (v⁻¹ : kˣ) := by
      calc t' * (algebraMap k C (v⁻¹ : kˣ) * t)
          = algebraMap k C (v⁻¹ : kˣ) * (t' * t) := by ring
        _ = algebraMap k C (v⁻¹ : kˣ) := by rw [ht_inv, mul_one]
    have hr : t' * (algebraMap k C (c : k) * t) = algebraMap k C (c : k) := by
      calc t' * (algebraMap k C (c : k) * t)
          = algebraMap k C (c : k) * (t' * t) := by ring
        _ = algebraMap k C (c : k) := by rw [ht_inv, mul_one]
    rw [hl, hr] at hmul
    have hval : ((v⁻¹ : kˣ) : k) = (c : k) := (algebraMap k C).injective hmul
    have hv_inv : v⁻¹ = c := Units.ext hval
    rw [← inv_inv v, hv_inv]

end EigenspacesAndClause2

/-! ### Section 4: Kummer covers, PID structure theorem, and Clause 3 -/

section KummerAndClause3

/-- Helper: `(1 + δ) ^ m = 1 + m * δ` whenever `δ ^ 2 = 0` in a commutative ring. -/
private lemma one_add_pow_of_sq_eq_zero {R : Type} [CommRing R] {δ : R} (hδ : δ ^ 2 = 0) :
    ∀ m : ℕ, (1 + δ) ^ m = 1 + (m : R) * δ
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, one_add_pow_of_sq_eq_zero hδ m]
    have h2 : δ * δ = 0 := by simpa [sq] using hδ
    calc (1 + (m : R) * δ) * (1 + δ)
        = 1 + ((m : R) + 1) * δ + (m : R) * (δ * δ) := by ring
      _ = 1 + ((m + 1 : ℕ) : R) * δ := by rw [h2, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]

/-- Helper: `(y + δ) ^ (m + 1) = y ^ (m + 1) + (m + 1) * y ^ m * δ` whenever `δ ^ 2 = 0`. -/
private lemma add_pow_succ_of_sq_eq_zero {R : Type} [CommRing R] {δ : R} (hδ : δ ^ 2 = 0) (y : R) :
    ∀ m : ℕ, (y + δ) ^ (m + 1) = y ^ (m + 1) + ((m + 1 : ℕ) : R) * y ^ m * δ
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, add_pow_succ_of_sq_eq_zero hδ y m]
    have h2 : δ * δ = 0 := by simpa [sq] using hδ
    calc (y ^ (m + 1) + ((m + 1 : ℕ) : R) * y ^ m * δ) * (y + δ)
        = y ^ (m + 2) + (((m + 1 : ℕ) : R) + 1) * y ^ (m + 1) * δ +
            ((m + 1 : ℕ) : R) * y ^ m * (δ * δ) := by ring
      _ = y ^ (m + 2) + ((m + 2 : ℕ) : R) * y ^ (m + 1) * δ := by
          rw [h2, mul_zero, add_zero]
          push_cast
          ring

/-- Two `A`-algebra homs out of `AdjoinRoot p` coincide if they agree on `AdjoinRoot.root p`. -/
private lemma adjoinRoot_algHom_ext {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {p : Polynomial A} {f₁ f₂ : AdjoinRoot p →ₐ[A] R}
    (h : f₁ (AdjoinRoot.root p) = f₂ (AdjoinRoot.root p)) : f₁ = f₂ := by
  ext
  exact h

private lemma galoisMap_tmul {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra A B]
    (action : kˣ →* (B ≃ₐ[A] B)) (b₁ b₂ : B) (g : kˣ) :
    galoisMap k A B action (b₁ ⊗ₜ[A] b₂) g = b₁ * action g b₂ := by
  simp [galoisMap]

/-- For every unit `u : Aˣ`, the Kummer algebra `AdjoinRoot (X^(|k|-1) - C u)` is a genuine
finite étale `kˣ`-Galois cover of `A` with geometric Frobenius monodromy `(x u)⁻¹` at every
`k`-point `x : A →ₐ[k] k`. -/
lemma exists_kummer_cover {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
    [Nontrivial A] (u : Aˣ) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (action : kˣ →* (B ≃ₐ[A] B)),
      IsGaloisCover k A B action ∧
      ∀ x : A →ₐ[k] k, IsGeomFrobAt k A B action x (unitEvalMap k A u⁻¹ x) := by
  classical
  set e : ℕ := Fintype.card k - 1 with he_def
  have he_pos : 0 < e := card_sub_one_pos k
  have he_ne : e ≠ 0 := Nat.ne_of_gt he_pos
  let p : Polynomial A := Polynomial.X ^ e - Polynomial.C (u : A)
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C (u : A) he_ne
  have hp_deg : p.natDegree = e := Polynomial.natDegree_X_pow_sub_C
  let B : Type := AdjoinRoot p
  let T : B := AdjoinRoot.root p
  have hTe : T ^ e = algebraMap A B (u : A) := by
    have hev : Polynomial.eval₂ (algebraMap A B) T p = 0 := AdjoinRoot.eval₂_root p
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
    exact sub_eq_zero.mp hev
  let Tinv : B := algebraMap A B (u⁻¹ : Aˣ) * T ^ (e - 1)
  have hTinv : Tinv * T = 1 := by
    dsimp only [Tinv]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he_pos, hTe, ← map_mul]
    simp
  -- Power basis of B over A of rank e > 0
  let pb : PowerBasis A B := AdjoinRoot.powerBasis' hp_monic
  have hpb_dim : pb.dim = e := by
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis'_dim, hp_deg]
  have hpb_gen : pb.gen = T := AdjoinRoot.powerBasis'_gen hp_monic
  -- 1. Module.Finite A B
  have hfin : Module.Finite A B := Module.Finite.of_basis pb.basis
  -- 2. Module.FaithfullyFlat A B
  have hff : Module.FaithfullyFlat A B := by
    have _ : Module.Free A B := Module.Free.of_basis pb.basis
    have hflat : Module.Flat A B := inferInstance
    rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
    refine ⟨hflat, fun I hI htop => hI ?_⟩
    let i0 : Fin pb.dim := ⟨0, by rw [hpb_dim]; exact he_pos⟩
    have hb0 : pb.basis i0 = 1 := by
      rw [PowerBasis.basis_eq_pow, hpb_gen]
      simp [i0]
    have hcoord_mem : ∀ z : B, z ∈ I • (⊤ : Submodule A B) → pb.basis.coord i0 z ∈ I := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro a ha y _
        rw [map_smul, smul_eq_mul]
        exact I.mul_mem_right _ ha
      · intro z₁ z₂ hz₁ hz₂
        rw [map_add]
        exact I.add_mem hz₁ hz₂
    have h1_mem : (1 : B) ∈ I • (⊤ : Submodule A B) := by rw [htop]; trivial
    have h1_in_I : (1 : A) ∈ I := by
      have := hcoord_mem 1 h1_mem
      rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at this
      exact this
    exact (Ideal.eq_top_iff_one I).mpr h1_in_I
  -- 3. Algebra.Etale A B via FinitePresentation + FormallyEtale (Hensel lifting mod J^2 = ⊥)
  have hfp : Algebra.FinitePresentation A B := by
    have _ : Algebra.FinitePresentation A (Polynomial A) :=
      Algebra.FinitePresentation.polynomial A A
    exact Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton p)
  have hfet : Algebra.FormallyEtale A B := by
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro R _ _ J hJ2
    have hcast_e : ((e : ℕ) : R) = -1 := by
      have hk : ((e : ℕ) : k) = -1 := natCast_card_sub_one_eq_neg_one k
      calc ((e : ℕ) : R) = algebraMap A R (algebraMap k A ((e : ℕ) : k)) := by
            rw [map_natCast, map_natCast]
        _ = algebraMap A R (algebraMap k A (-1)) := by rw [hk]
        _ = -1 := by rw [map_neg, map_one, map_neg, map_one]
    have hsq_zero : ∀ δ : R, δ ∈ J → δ ^ 2 = 0 := by
      intro δ hδ
      have hmem : δ ^ 2 ∈ J ^ 2 := by
        rw [sq, sq]
        exact Ideal.mul_mem_mul hδ hδ
      rw [hJ2] at hmem
      exact Ideal.mem_bot.mp hmem
    let uR : Rˣ := Units.map (algebraMap A R).toMonoidHom u
    constructor
    · -- Injectivity
      intro f₁ f₂ hcomp
      apply adjoinRoot_algHom_ext
      set x₁ : R := f₁ T
      set x₂ : R := f₂ T
      have hx₁ : x₁ ^ e = (uR : R) := by
        have := congrArg f₁ hTe
        rw [map_pow, AlgHom.commutes] at this
        exact this
      have hx₂ : x₂ ^ e = (uR : R) := by
        have := congrArg f₂ hTe
        rw [map_pow, AlgHom.commutes] at this
        exact this
      have hmod : Ideal.Quotient.mk J x₁ = Ideal.Quotient.mk J x₂ :=
        AlgHom.congr_fun hcomp T
      have hδ_mem : x₁ - x₂ ∈ J := Ideal.Quotient.eq.mp hmod
      have hδ_sq : (x₁ - x₂) ^ 2 = 0 := hsq_zero _ hδ_mem
      have hexp : x₁ ^ e = x₂ ^ e + ((e : ℕ) : R) * x₂ ^ (e - 1) * (x₁ - x₂) := by
        have hsum : x₁ = x₂ + (x₁ - x₂) := by ring
        have he_succ : e = (e - 1) + 1 := (Nat.sub_add_cancel he_pos).symm
        conv_lhs => rw [hsum, he_succ]
        rw [add_pow_succ_of_sq_eq_zero hδ_sq x₂ (e - 1), ← he_succ]
      rw [hx₁, hx₂, hcast_e] at hexp
      have hzero : x₂ ^ (e - 1) * (x₁ - x₂) = 0 := by
        have : - (x₂ ^ (e - 1) * (x₁ - x₂)) = 0 := by
          have h1 := sub_eq_zero.mpr hexp.symm
          simpa [sub_eq_add_neg] using h1
        exact neg_eq_zero.mp this
      have hu_mul : (uR : R) * (x₁ - x₂) = 0 := by
        rw [← hx₂]
        have he_succ : e = (e - 1) + 1 := (Nat.sub_add_cancel he_pos).symm
        calc x₂ ^ e * (x₁ - x₂) = x₂ * (x₂ ^ (e - 1) * (x₁ - x₂)) := by
              conv_lhs => rw [he_succ, pow_succ]
              ring
          _ = x₂ * 0 := by rw [hzero]
          _ = 0 := mul_zero _
      have hsub0 : x₁ - x₂ = 0 := by
        calc x₁ - x₂ = ((uR⁻¹ : Rˣ) : R) * ((uR : R) * (x₁ - x₂)) := by
              rw [← mul_assoc]; simp
          _ = ((uR⁻¹ : Rˣ) : R) * 0 := by rw [hu_mul]
          _ = 0 := mul_zero _
      exact sub_eq_zero.mp hsub0
    · -- Surjectivity
      intro g
      obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (g T)
      let ε : R := x₀ ^ e - (uR : R)
      have hε_mem : ε ∈ J := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        dsimp only [ε]
        rw [map_sub, map_pow, hx₀, ← map_pow, hTe]
        have hc : g (algebraMap A B (u : A)) = algebraMap A (R ⧸ J) (u : A) := g.commutes (u : A)
        rw [hc]
        exact sub_self _
      have hε_sq : ε ^ 2 = 0 := hsq_zero ε hε_mem
      let η : R := ((uR⁻¹ : Rˣ) : R) * ε
      have hη_sq : η ^ 2 = 0 := by
        dsimp only [η]
        rw [mul_pow, hε_sq, mul_zero]
      let x : R := x₀ * (1 + η)
      have hx_pow : x ^ e = (uR : R) := by
        dsimp only [x]
        rw [mul_pow, one_add_pow_of_sq_eq_zero hη_sq e, hcast_e]
        have hx0e : x₀ ^ e = (uR : R) + ε := by dsimp only [ε]; ring
        have huη : (uR : R) * η = ε := by dsimp only [η]; rw [← mul_assoc]; simp
        have hεη : ε * η = 0 := by
          dsimp only [η]
          calc ε * (((uR⁻¹ : Rˣ) : R) * ε) = ((uR⁻¹ : Rˣ) : R) * ε ^ 2 := by ring
            _ = 0 := by rw [hε_sq, mul_zero]
        calc x₀ ^ e * (1 + (-1 : R) * η)
            = ((uR : R) + ε) * (1 - η) := by rw [hx0e]; ring
          _ = (uR : R) - (uR : R) * η + ε - ε * η := by ring
          _ = (uR : R) := by rw [huη, hεη]; ring
      have heval : Polynomial.eval₂ (algebraMap A R) x p = 0 := by
        simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        exact sub_eq_zero.mpr hx_pow
      let f : B →ₐ[A] R := AdjoinRoot.liftAlgHom p (Algebra.ofId A R) x heval
      refine ⟨f, ?_⟩
      apply adjoinRoot_algHom_ext
      change Ideal.Quotient.mk J (f T) = g T
      have hfT : f T = x := by
        change (AdjoinRoot.lift (Algebra.ofId A R).toRingHom x heval) (AdjoinRoot.root p) = x
        exact AdjoinRoot.lift_root (f := p) heval
      rw [hfT, ← hx₀]
      apply Ideal.Quotient.eq.mpr
      have hdiff : x - x₀ = (x₀ * ((uR⁻¹ : Rˣ) : R)) * ε := by dsimp only [x, η]; ring
      rw [hdiff]
      exact J.mul_mem_left _ hε_mem
  have het : Algebra.Etale A B := Algebra.Etale.mk hfet hfp
  -- 4. Galois action of kˣ on B
  have hact_eval : ∀ g : kˣ,
      Polynomial.eval₂ (Algebra.ofId A B).toRingHom (kToB k A B (g : k) * T) p = 0 := by
    intro g
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [mul_pow, ← map_pow, unit_val_pow_card_sub_one k g, map_one, one_mul, hTe]
    change algebraMap A B (u : A) - algebraMap A B (u : A) = 0
    exact sub_self _
  let actHom : kˣ → (B →ₐ[A] B) := fun g =>
    AdjoinRoot.liftAlgHom p (Algebra.ofId A B) (kToB k A B (g : k) * T) (hact_eval g)
  have hactHom_T : ∀ g : kˣ, actHom g T = kToB k A B (g : k) * T := fun g => by
    change (AdjoinRoot.lift (Algebra.ofId A B).toRingHom (kToB k A B (g : k) * T) (hact_eval g))
      (AdjoinRoot.root p) = kToB k A B (g : k) * T
    exact AdjoinRoot.lift_root (f := p) (hact_eval g)
  have hactHom_one : actHom 1 = AlgHom.id A B := by
    apply adjoinRoot_algHom_ext
    change actHom 1 T = T
    rw [hactHom_T 1]
    simp
  have hactHom_mul : ∀ g₁ g₂ : kˣ, actHom (g₁ * g₂) = (actHom g₁).comp (actHom g₂) := by
    intro g₁ g₂
    apply adjoinRoot_algHom_ext
    change actHom (g₁ * g₂) T = actHom g₁ (actHom g₂ T)
    rw [hactHom_T, hactHom_T, map_mul]
    have hc : actHom g₁ (kToB k A B (g₂ : k)) = kToB k A B (g₂ : k) :=
      (actHom g₁).commutes (algebraMap k A (g₂ : k))
    rw [hc, hactHom_T]
    simp only [Units.val_mul, map_mul]
    ring
  let action : kˣ →* (B ≃ₐ[A] B) := {
    toFun := fun g => AlgEquiv.ofAlgHom (actHom g) (actHom g⁻¹)
      (by rw [← hactHom_mul, mul_inv_cancel, hactHom_one])
      (by rw [← hactHom_mul, inv_mul_cancel, hactHom_one])
    map_one' := by
      ext z
      change actHom 1 z = z
      rw [hactHom_one]
      rfl
    map_mul' := fun g₁ g₂ => by
      ext z
      change actHom (g₁ * g₂) z = actHom g₁ (actHom g₂ z)
      rw [hactHom_mul]
      rfl
  }
  have haction_T : ∀ g : kˣ, action g T = kToB k A B (g : k) * T := hactHom_T
  have haction_Tpow : ∀ (g : kˣ) (m : ℕ),
      action g (T ^ m) = kToB k A B ((g : k) ^ m) * T ^ m := by
    intro g m
    rw [map_pow, haction_T, mul_pow, map_pow]
  -- 5. Bijectivity of galoisMap via explicit inverse
  have hbij : Function.Bijective (galoisMap k A B action) := by
    let invFun : (kˣ → B) → TensorProduct A B B := fun h =>
      - ∑ m : Fin e, ∑ g : kˣ,
          (kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) * h g * Tinv ^ (m : ℕ)) ⊗ₜ[A] (T ^ (m : ℕ))
    have hright : Function.RightInverse invFun (galoisMap k A B action) := by
      intro h
      funext g₀
      dsimp only [invFun]
      rw [map_neg, map_sum, Pi.neg_apply, Finset.sum_apply]
      simp_rw [map_sum, Finset.sum_apply, galoisMap_tmul, haction_Tpow]
      rw [Finset.sum_comm]
      have hinner : ∀ g : kˣ,
          (∑ m : Fin e,
            kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) * h g * Tinv ^ (m : ℕ) *
              (kToB k A B ((g₀ : k) ^ (m : ℕ)) * T ^ (m : ℕ))) =
          if g = g₀ then - h g₀ else 0 := by
        intro g
        have hterm : ∀ m : Fin e,
            kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) * h g * Tinv ^ (m : ℕ) *
              (kToB k A B ((g₀ : k) ^ (m : ℕ)) * T ^ (m : ℕ)) =
            kToB k A B ((((g⁻¹ * g₀ : kˣ) : k) ^ (m : ℕ))) * h g := by
          intro m
          have hTcancel : Tinv ^ (m : ℕ) * T ^ (m : ℕ) = 1 := by
            rw [← mul_pow, hTinv, one_pow]
          have hgmul : kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) *
              kToB k A B ((g₀ : k) ^ (m : ℕ)) =
              kToB k A B ((((g⁻¹ * g₀ : kˣ) : k) ^ (m : ℕ))) := by
            rw [← map_mul, ← mul_pow, Units.val_mul]
          calc kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) * h g * Tinv ^ (m : ℕ) *
                (kToB k A B ((g₀ : k) ^ (m : ℕ)) * T ^ (m : ℕ))
              = (kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) * kToB k A B ((g₀ : k) ^ (m : ℕ))) *
                  h g * (Tinv ^ (m : ℕ) * T ^ (m : ℕ)) := by ring
            _ = kToB k A B ((((g⁻¹ * g₀ : kˣ) : k) ^ (m : ℕ))) * h g := by
                  rw [hgmul, hTcancel, mul_one]
        simp_rw [hterm]
        rw [← Finset.sum_mul, ← map_sum]
        by_cases hgg : g = g₀
        · subst hgg
          simp only [inv_mul_cancel, Units.val_one, one_pow, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, he_def, natCast_card_sub_one_eq_neg_one k,
            map_neg, map_one, neg_one_mul, ite_true]
        · have hne1 : ((g⁻¹ * g₀ : kˣ) : k) ≠ 1 := by
            intro h1
            apply hgg
            have : g⁻¹ * g₀ = 1 := Units.ext h1
            exact (inv_mul_eq_one.mp this)
          have hgeom : (∑ m : Fin e, (((g⁻¹ * g₀ : kˣ) : k) ^ (m : ℕ))) = 0 := by
            rw [Fin.sum_univ_eq_sum_range]
            have hmul : (∑ m ∈ Finset.range e, ((g⁻¹ * g₀ : kˣ) : k) ^ m) *
                (((g⁻¹ * g₀ : kˣ) : k) - 1) = ((g⁻¹ * g₀ : kˣ) : k) ^ e - 1 :=
              geom_sum_mul _ _
            rw [he_def, unit_val_pow_card_sub_one k (g⁻¹ * g₀), sub_self] at hmul
            exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)
          rw [hgeom, map_zero, zero_mul, if_neg hgg]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq' Finset.univ g₀, if_pos (Finset.mem_univ g₀), neg_neg]
    have hleft : Function.LeftInverse invFun (galoisMap k A B action) := by
      have hinv_add : ∀ h₁ h₂ : kˣ → B, invFun (h₁ + h₂) = invFun h₁ + invFun h₂ := by
        intro h₁ h₂
        dsimp only [invFun]
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [Pi.add_apply, mul_add, add_mul, TensorProduct.add_tmul]
      have hinv_zero : invFun 0 = 0 := by
        dsimp only [invFun]
        simp only [Pi.zero_apply, mul_zero, zero_mul, TensorProduct.zero_tmul,
          Finset.sum_const_zero, neg_zero]
      have htmul_pow : ∀ (b₁ : B) (j : Fin e),
          invFun (galoisMap k A B action (b₁ ⊗ₜ[A] (T ^ (j : ℕ)))) = b₁ ⊗ₜ[A] (T ^ (j : ℕ)) := by
        intro b₁ j
        dsimp only [invFun]
        have hgal_val : ∀ g : kˣ,
            galoisMap k A B action (b₁ ⊗ₜ[A] (T ^ (j : ℕ))) g =
              b₁ * (kToB k A B ((g : k) ^ (j : ℕ)) * T ^ (j : ℕ)) := fun g => by
          rw [galoisMap_tmul, haction_Tpow]
        simp_rw [hgal_val]
        have houter : ∀ m : Fin e,
            (∑ g : kˣ,
              (kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) *
                (b₁ * (kToB k A B ((g : k) ^ (j : ℕ)) * T ^ (j : ℕ))) * Tinv ^ (m : ℕ)) ⊗ₜ[A]
                (T ^ (m : ℕ))) =
            if m = j then -(b₁ ⊗ₜ[A] (T ^ (j : ℕ))) else 0 := by
          intro m
          rw [← TensorProduct.sum_tmul]
          have hcoeff :
              (∑ g : kˣ,
                kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) *
                  (b₁ * (kToB k A B ((g : k) ^ (j : ℕ)) * T ^ (j : ℕ))) * Tinv ^ (m : ℕ)) =
              kToB k A B (∑ g : kˣ, ((g : k) ^ (e - (m : ℕ) + (j : ℕ)))) *
                (b₁ * T ^ (j : ℕ) * Tinv ^ (m : ℕ)) := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ => ?_
            have hgpow : ((g⁻¹ : kˣ) : k) ^ (m : ℕ) * (g : k) ^ (j : ℕ) =
                (g : k) ^ (e - (m : ℕ) + (j : ℕ)) := by
              have hinv_m : ((g⁻¹ : kˣ) : k) ^ (m : ℕ) = (g : k) ^ (e - (m : ℕ)) := by
                have h1 : (g : k) ^ (e - (m : ℕ)) * (g : k) ^ (m : ℕ) = 1 := by
                  rw [← pow_add, Nat.sub_add_cancel (le_of_lt m.2), he_def,
                    unit_val_pow_card_sub_one k g]
                have h2 : ((g⁻¹ : kˣ) : k) ^ (m : ℕ) * (g : k) ^ (m : ℕ) = 1 := by
                  rw [← mul_pow]; simp
                exact (mul_right_cancel₀ (pow_ne_zero _ g.ne_zero) (h2.trans h1.symm))
              rw [hinv_m, ← pow_add]
            calc kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) *
                  (b₁ * (kToB k A B ((g : k) ^ (j : ℕ)) * T ^ (j : ℕ))) * Tinv ^ (m : ℕ)
                = (kToB k A B (((g⁻¹ : kˣ) : k) ^ (m : ℕ)) * kToB k A B ((g : k) ^ (j : ℕ))) *
                    (b₁ * T ^ (j : ℕ) * Tinv ^ (m : ℕ)) := by ring
              _ = kToB k A B ((g : k) ^ (e - (m : ℕ) + (j : ℕ))) *
                    (b₁ * T ^ (j : ℕ) * Tinv ^ (m : ℕ)) := by rw [← map_mul, hgpow]
          rw [hcoeff, sum_units_pow_eq k (e - (m : ℕ) + (j : ℕ))]
          rw [← he_def]
          have hdvd_iff : e ∣ (e - (m : ℕ) + (j : ℕ)) ↔ m = j := by
            constructor
            · intro ⟨r, hr⟩
              have hm_lt : (m : ℕ) < e := m.2
              have hj_lt : (j : ℕ) < e := j.2
              have hr_val : r = 1 := by
                have hpos' : 0 < e - (m : ℕ) + (j : ℕ) := by omega
                have hlt2 : e - (m : ℕ) + (j : ℕ) < 2 * e := by omega
                nlinarith
              subst hr_val
              exact Fin.ext (by omega)
            · rintro rfl
              exact ⟨1, by have := m.2; omega⟩
          by_cases hmj : m = j
          · subst hmj
            rw [if_pos (hdvd_iff.mpr rfl), if_pos rfl]
            have hTcancel : T ^ (m : ℕ) * Tinv ^ (m : ℕ) = 1 := by
              rw [← mul_pow, mul_comm T Tinv, hTinv, one_pow]
            rw [map_neg, map_one, neg_one_mul, mul_assoc, hTcancel, mul_one,
              TensorProduct.neg_tmul]
          · rw [if_neg (fun h => hmj (hdvd_iff.mp h)), if_neg hmj]
            simp
        simp_rw [houter]
        simp
      intro z
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · rw [map_zero, hinv_zero]
      · intro b₁ b₂
        have hb₂ : b₂ = ∑ j : Fin pb.dim, (pb.basis.repr b₂ j) • T ^ (j : ℕ) := by
          have h := (pb.basis.sum_repr b₂).symm
          refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
          rw [PowerBasis.basis_eq_pow, hpb_gen]
        have htmul_decomp : b₁ ⊗ₜ[A] b₂ =
            ∑ j : Fin pb.dim, ((pb.basis.repr b₂ j) • b₁) ⊗ₜ[A] (T ^ (j : ℕ)) := by
          conv_lhs => rw [hb₂, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [TensorProduct.smul_tmul]
        rw [htmul_decomp, map_sum]
        have hinv_sum : ∀ (s : Finset (Fin pb.dim)) (F : Fin pb.dim → (kˣ → B)),
            invFun (∑ j ∈ s, F j) = ∑ j ∈ s, invFun (F j) := by
          intro s F
          refine Finset.induction_on s hinv_zero ?_
          intro a t ha ih
          rw [Finset.sum_insert ha, hinv_add, ih, Finset.sum_insert ha]
        rw [hinv_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        let j' : Fin e := ⟨j.1, hpb_dim ▸ j.2⟩
        exact htmul_pow ((pb.basis.repr b₂ j) • b₁) j'
      · intro z₁ z₂ hz₁ hz₂
        rw [map_add, hinv_add, hz₁, hz₂]
    exact ⟨hleft.injective, hright.surjective⟩
  -- 6. Compute geometric Frobenius monodromy at every x : A →ₐ[k] k
  refine ⟨B, inferInstance, inferInstance, action, ⟨hfin, hff, het, hbij⟩, ?_⟩
  intro x b
  have hinv_u : (unitEvalMap k A u⁻¹ x)⁻¹ = unitEvalMap k A u x := by
    simp [unitEvalMap, map_inv]
  rw [hinv_u]
  let I : Ideal B := fiberIdeal k A B x
  let C : Type := B ⧸ I
  let mk : B →+* C := Ideal.Quotient.mk I
  have : Nontrivial C := fiber_nontrivial hff x
  let _ : Algebra k C := (mk.comp (kToB k A B)).toAlgebra
  have hmk_k : ∀ c : k, mk (kToB k A B c) = algebraMap k C c := fun _ => rfl
  have hmk_a : ∀ a : A, mk (algebraMap A B a) = algebraMap k C (x a) := by
    intro a
    rw [← hmk_k (x a)]
    apply Ideal.Quotient.eq.mpr
    have hmem : a - algebraMap k A (x a) ∈ RingHom.ker x.toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hmap := Ideal.mem_map_of_mem (algebraMap A B) hmem
    change algebraMap A B a - kToB k A B (x a) ∈ I
    dsimp only [I, fiberIdeal, kToB, RingHom.comp_apply]
    simpa [map_sub] using hmap
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_pow]
  apply sub_eq_zero.mpr
  have hT_frob : (mk T) ^ Fintype.card k = mk (action (unitEvalMap k A u x) T) := by
    have hq : Fintype.card k = e + 1 := (Nat.sub_add_cancel (le_of_lt (one_lt_card_field k))).symm
    rw [hq, pow_succ, ← map_pow, hTe, hmk_a, haction_T, map_mul, hmk_k]
    rfl
  have hb_decomp : b = ∑ j : Fin pb.dim, algebraMap A B (pb.basis.repr b j) * T ^ (j : ℕ) := by
    have h := (pb.basis.sum_repr b).symm
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [PowerBasis.basis_eq_pow, hpb_gen, Algebra.smul_def]
  conv_lhs => rw [hb_decomp]
  conv_rhs => rw [hb_decomp]
  rw [map_sum, sum_pow_card_field, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, hmk_a, mul_pow, ← map_pow, FiniteField.pow_card,
    ← pow_mul, mul_comm (j : ℕ) (Fintype.card k), pow_mul, hT_frob,
    map_mul, (action _).commutes, map_pow, map_mul, hmk_a, map_pow]

/-- Any `A`-algebra `B` that is finite, faithfully flat, and has bijective `galoisMap` over a PID
`k`-algebra `A` has `B_0 = range (algebraMap A B)` and `B_1` free of rank 1 generated by a unit
`t ∈ Bˣ` with `t^(|k|-1) = algebraMap A B u` for some `u ∈ Aˣ`, hence its geometric Frobenius
trace at every `x` is `(x u)⁻¹`. -/
lemma pid_cover_is_kummer_trace {k A B : Type} [Field k] [Fintype k]
    [CommRing A] [Algebra k A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing B] [Algebra A B] (action : kˣ →* (B ≃ₐ[A] B))
    (hcov : IsGaloisCover k A B action) :
    ∃ u : Aˣ, ∀ x : A →ₐ[k] k, IsGeomFrobAt k A B action x (unitEvalMap k A u x) := by
  classical
  rcases hcov with ⟨hfin, hff, _het, hbij⟩
  have hflat : Module.Flat A B := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A B).mp hff).1
  have htf_B : Module.IsTorsionFree A B := inferInstance
  have hfree_B : Module.Free A B := Module.free_of_finite_type_torsion_free'
  -- Construct an A-linear functional μ : B →ₗ[A] A with μ 1 = 1 using faithfulness + freeness!
  have hex_mu : ∃ μ : B →ₗ[A] A, μ 1 = 1 := by
    let γ := Module.Free.chooseBasis A B
    let I : Ideal A := Ideal.span (Set.range (γ.repr (1 : B)))
    have hI_top : I = ⊤ := by
      by_contra hne
      obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hne
      have h1_in : (1 : B) ∈ m • (⊤ : Submodule A B) := by
        have hsum : (1 : B) = ∑ i, (γ.repr (1 : B) i) • γ i :=
          (γ.sum_repr (1 : B)).symm
        rw [hsum]
        refine Submodule.sum_mem _ fun i _ => ?_
        have hci : γ.repr (1 : B) i ∈ m := hIm (Ideal.subset_span ⟨i, rfl⟩)
        exact Submodule.smul_mem_smul hci Submodule.mem_top
      have htop : m • (⊤ : Submodule A B) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro b
        have hmem_map : (1 : B) ∈ Ideal.map (algebraMap A B) m := by
          change (1 : B) ∈ (Ideal.map (algebraMap A B) m : Set B)
          rw [ideal_map_eq_smul_top]
          exact h1_in
        have hb_map : b ∈ Ideal.map (algebraMap A B) m := by
          simpa only [mul_one] using Ideal.mul_mem_left _ b hmem_map
        change b ∈ ((m • (⊤ : Submodule A B) : Submodule A B) : Set B)
        rw [← ideal_map_eq_smul_top]
        exact hb_map
      exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A B).mp hff).2 m hm_max.ne_top htop
    have h1_in_I : (1 : A) ∈ I := hI_top ▸ trivial
    rw [Ideal.mem_span_range_iff_exists_fun] at h1_in_I
    obtain ⟨c, hc⟩ := h1_in_I
    let μ : B →ₗ[A] A := ∑ i, (c i) • (γ.coord i)
    refine ⟨μ, ?_⟩
    simp only [μ, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul]
    exact hc
  obtain ⟨μ, hμ1⟩ := hex_mu
  have halg_inj : Function.Injective (algebraMap A B) := by
    intro a₁ a₂ ha
    have h1 := congrArg μ ha
    have hmap : ∀ a : A, μ (algebraMap A B a) = a := fun a => by
      have : algebraMap A B a = a • (1 : B) := by rw [Algebra.smul_def, mul_one]
      rw [this, map_smul, hμ1, smul_eq_mul, mul_one]
    rwa [hmap, hmap] at h1
  -- Step 1: B_0 = range (algebraMap A B)
  have hB0 : ∀ b₀ : B, (∀ g : kˣ, action g b₀ = b₀) →
      ∃ a : A, b₀ = algebraMap A B a := by
    intro b₀ hb₀
    have hgal : galoisMap k A B action (b₀ ⊗ₜ[A] (1 : B)) =
        galoisMap k A B action ((1 : B) ⊗ₜ[A] b₀) := by
      funext g; simp [galoisMap, hb₀ g]
    have hten : b₀ ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] b₀ := hbij.1 hgal
    let bil : B →ₗ[A] B →ₗ[A] B := {
      toFun := fun b₁ => {
        toFun := fun b₂ => μ b₂ • b₁
        map_add' := fun u v => by rw [map_add, add_smul]
        map_smul' := fun a u => by rw [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul]
      }
      map_add' := fun u v => by ext b₂; simp [smul_add]
      map_smul' := fun a u => by
        ext b₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        exact smul_comm (μ b₂) a u
    }
    have hΦ := congrArg (TensorProduct.lift bil) hten
    simp only [TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, hμ1, one_smul] at hΦ
    rw [Algebra.smul_def, mul_one] at hΦ
    exact ⟨μ b₀, hΦ⟩
  -- Step 2: B_1 = range (eigenProj 1) is free of rank 1 over A, generated by a unit t ∈ Bˣ!
  let L : Submodule A B := LinearMap.range (eigenProj k A B action 1)
  have hL_mem : ∀ y : B, y ∈ L ↔ ∀ g : kˣ, action g y = kToB k A B (g : k) * y := by
    intro y
    constructor
    · rintro ⟨b, rfl⟩ g
      simpa using action_eigenProj action 1 g b
    · intro hy
      refine ⟨y, eigenProj_eq_self_of_eigen action (fun g => by simpa using hy g)⟩
  have hL_fin : Module.Finite A L := Module.Finite.range (eigenProj k A B action 1)
  have hL_tf : Module.IsTorsionFree A L := inferInstance
  have hL_free : Module.Free A L := Module.free_of_finite_type_torsion_free'
  let β := Module.Free.chooseBasis A L
  obtain ⟨n, xs, ys, hxs, hys, hsum_xy⟩ := exists_eigen_partition action hbij.2 1
  have hB_nontriv : (1 : B) ≠ 0 := by
    intro h0
    have h1 := congrArg μ h0
    rw [hμ1, map_zero] at h1
    exact one_ne_zero h1
  -- Show any two elements of L are A-linearly dependent (so β has ≤ 1 basis element)
  have hL_dep : ∀ t₁ t₂ : L, (t₁ : B) ≠ 0 → ∃ a d : A, a ≠ 0 ∧ a • t₂ = d • t₁ := by
    intro t₁ t₂ ht₁
    have hprod_B0 : ∀ (i : Fin n) (t : L), ∃ a : A, xs i * (t : B) = algebraMap A B a := by
      intro i t
      apply hB0
      intro g
      rw [map_mul, hxs i g, (hL_mem t.1).mp t.2 g, pow_one]
      have hcancel : kToB k A B ((g⁻¹ : kˣ) : k) * kToB k A B (g : k) = 1 := by
        rw [← map_mul]; simp
      calc (kToB k A B ((g⁻¹ : kˣ) : k) * xs i) * (kToB k A B (g : k) * (t : B))
          = (kToB k A B ((g⁻¹ : kˣ) : k) * kToB k A B (g : k)) * (xs i * (t : B)) := by ring
        _ = xs i * (t : B) := by rw [hcancel, one_mul]
    choose a1 ha1 using fun i => hprod_B0 i t₁
    choose a2 ha2 using fun i => hprod_B0 i t₂
    have hex_i : ∃ i : Fin n, a1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (t₁ : B) = 0 := by
        calc (t₁ : B) = (∑ i : Fin n, xs i * ys i) * (t₁ : B) := by rw [hsum_xy, one_mul]
          _ = ∑ i : Fin n, ys i * (xs i * (t₁ : B)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin n, ys i * 0 := by
                refine Finset.sum_congr rfl fun i _ => by rw [ha1 i, hall i, map_zero]
          _ = 0 := by simp
      exact ht₁ h0
    obtain ⟨i, hi⟩ := hex_i
    refine ⟨a1 i, a2 i, hi, ?_⟩
    apply Subtype.ext
    change a1 i • (t₂ : B) = a2 i • (t₁ : B)
    rw [Algebra.smul_def, Algebra.smul_def, ← ha1 i, ← ha2 i]
    ring
  -- Show β's index type has a unique element i₀
  have hidx_ne : Nonempty (Module.Free.ChooseBasisIndex A L) := by
    by_contra hemp
    have : IsEmpty (Module.Free.ChooseBasisIndex A L) := not_nonempty_iff.mp hemp
    have hL0 : ∀ y : L, (y : B) = 0 := by
      intro y
      have hy : y = 0 := by
        rw [← β.sum_repr y]
        simp
      rw [hy]; rfl
    have h10 : (1 : B) = 0 := by
      rw [← hsum_xy]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hyi : ys i ∈ L := (hL_mem (ys i)).mpr (fun g => by simpa using hys i g)
      have h0 : ys i = 0 := hL0 ⟨ys i, hyi⟩
      rw [h0, mul_zero]
    exact hB_nontriv h10
  obtain ⟨i₀⟩ := hidx_ne
  have hidx_uniq : ∀ i : Module.Free.ChooseBasisIndex A L, i = i₀ := by
    intro i
    by_contra hne
    have ht₀ : ((β i₀ : L) : B) ≠ 0 := by
      intro h0
      exact β.ne_zero i₀ (Subtype.ext h0)
    obtain ⟨a, d, ha, hrel⟩ := hL_dep (β i₀) (β i) ht₀
    have hrepr := congrArg (fun z => β.repr z i) hrel
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hrepr
    rw [Finsupp.single_eq_of_ne hne, mul_zero] at hrepr
    exact ha hrepr
  let t : B := (β i₀ : L).1
  have ht_eigen : ∀ g : kˣ, action g t = kToB k A B (g : k) * t := (hL_mem t).mp (β i₀).2
  have hL_span : ∀ y : B, y ∈ L → ∃ a : A, y = algebraMap A B a * t := by
    intro y hy
    refine ⟨β.repr ⟨y, hy⟩ i₀, ?_⟩
    have hsum : (⟨y, hy⟩ : L) = (β.repr ⟨y, hy⟩ i₀) • β i₀ := by
      have h := (β.sum_repr ⟨y, hy⟩).symm
      conv_lhs => rw [h]
      rw [Finset.sum_eq_single i₀]
      · intro i _ hi; exact absurd (hidx_uniq i) hi
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hval := congrArg Subtype.val hsum
    simpa [t, Algebra.smul_def] using hval
  -- Hence t is a unit in B!
  have hys_span : ∀ i : Fin n, ∃ a : A, ys i = algebraMap A B a * t := fun i =>
    hL_span (ys i) ((hL_mem (ys i)).mpr (fun g => by simpa using hys i g))
  choose cy hcy using hys_span
  let t' : B := ∑ i : Fin n, algebraMap A B (cy i) * xs i
  have ht_inv : t' * t = 1 := by
    dsimp only [t']
    rw [Finset.sum_mul, ← hsum_xy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcy i]; ring
  -- Now t^(|k|-1) ∈ B_0 = A and (t')^(|k|-1) ∈ B_0 = A, giving a unit u ∈ Aˣ!
  have hte_in_A : ∃ a : A, t ^ (Fintype.card k - 1) = algebraMap A B a := by
    apply hB0
    intro g
    rw [map_pow, ht_eigen g, mul_pow, ← map_pow, unit_val_pow_card_sub_one k g, map_one, one_mul]
  have ht'e_in_A : ∃ a' : A, t' ^ (Fintype.card k - 1) = algebraMap A B a' := by
    apply hB0
    intro g
    have ht'_eigen : action g t' = kToB k A B ((g⁻¹ : kˣ) : k) * t' := by
      dsimp only [t']
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, (action g).commutes, hxs i g, pow_one]
      ring
    rw [map_pow, ht'_eigen, mul_pow, ← map_pow, unit_val_pow_card_sub_one k g⁻¹, map_one, one_mul]
  obtain ⟨a, ha⟩ := hte_in_A
  obtain ⟨a', ha'⟩ := ht'e_in_A
  have haa' : a' * a = 1 := by
    apply halg_inj
    rw [map_mul, map_one, ← ha', ← ha, ← mul_pow, ht_inv, one_pow]
  let u : Aˣ := ⟨a, a', by rw [mul_comm, haa'], haa'⟩
  -- Finally verify that the unique geometric Frobenius monodromy at every x is (x u)⁻¹ = x(u⁻¹)!
  refine ⟨u⁻¹, fun x => ?_⟩
  obtain ⟨v, hv, huniq⟩ := clause2_unique_frob k A B action ⟨hfin, hff, _het, hbij⟩ x
  have hv_eq : v = unitEvalMap k A u⁻¹ x := by
    let I : Ideal B := fiberIdeal k A B x
    let C : Type := B ⧸ I
    let mk : B →+* C := Ideal.Quotient.mk I
    have : Nontrivial C := fiber_nontrivial hff x
    let _ : Algebra k C := (mk.comp (kToB k A B)).toAlgebra
    have hmk_k : ∀ c : k, mk (kToB k A B c) = algebraMap k C c := fun _ => rfl
    have hmk_a : ∀ r : A, mk (algebraMap A B r) = algebraMap k C (x r) := by
      intro r
      rw [← hmk_k (x r)]
      apply Ideal.Quotient.eq.mpr
      have hmem : r - algebraMap k A (x r) ∈ RingHom.ker x.toRingHom := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub,
          AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have hmap := Ideal.mem_map_of_mem (algebraMap A B) hmem
      change algebraMap A B r - kToB k A B (x r) ∈ I
      dsimp only [I, fiberIdeal, kToB, RingHom.comp_apply]
      simpa [map_sub] using hmap
    have hvt : mk (t ^ Fintype.card k - action v⁻¹ t) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hv t)
    rw [map_sub, map_pow, ht_eigen v⁻¹, map_mul, hmk_k] at hvt
    have hq : Fintype.card k = (Fintype.card k - 1) + 1 :=
      (Nat.sub_add_cancel (le_of_lt (one_lt_card_field k))).symm
    have htk : (mk t) ^ Fintype.card k = algebraMap k C (x a) * mk t := by
      rw [hq, pow_succ, ← map_pow, ha, hmk_a]
    have heq : algebraMap k C (x a) * mk t = algebraMap k C ((v⁻¹ : kˣ) : k) * mk t := by
      rw [← htk]
      exact sub_eq_zero.mp hvt
    have hmul : mk t' * (algebraMap k C (x a) * mk t) =
        mk t' * (algebraMap k C ((v⁻¹ : kˣ) : k) * mk t) :=
      congrArg (fun z => mk t' * z) heq
    have hmk_inv : mk t' * mk t = 1 := by rw [← map_mul, ht_inv, map_one]
    have hl : mk t' * (algebraMap k C (x a) * mk t) = algebraMap k C (x a) := by
      calc mk t' * (algebraMap k C (x a) * mk t)
          = algebraMap k C (x a) * (mk t' * mk t) := by ring
        _ = algebraMap k C (x a) := by rw [hmk_inv, mul_one]
    have hr : mk t' * (algebraMap k C ((v⁻¹ : kˣ) : k) * mk t) =
        algebraMap k C ((v⁻¹ : kˣ) : k) := by
      calc mk t' * (algebraMap k C ((v⁻¹ : kˣ) : k) * mk t)
          = algebraMap k C ((v⁻¹ : kˣ) : k) * (mk t' * mk t) := by ring
        _ = algebraMap k C ((v⁻¹ : kˣ) : k) := by rw [hmk_inv, mul_one]
    rw [hl, hr] at hmul
    have hval : x a = ((v⁻¹ : kˣ) : k) := (algebraMap k C).injective hmul
    have hv_inv : v⁻¹ = unitEvalMap k A u x := by
      apply Units.ext
      exact hval.symm
    calc v = (v⁻¹)⁻¹ := (inv_inv v).symm
      _ = (unitEvalMap k A u x)⁻¹ := by rw [hv_inv]
      _ = unitEvalMap k A u⁻¹ x := by simp [unitEvalMap, map_inv]
  exact hv_eq ▸ hv

/-- General PID Kummer criterion: for any PID `k`-algebra `A`, `CoverTraceSurjective k A`
holds iff `unitEvalMap k A` is surjective. -/
lemma coverTraceSurjective_iff_unitEval_of_pid {k A : Type} [Field k] [Fintype k]
    [CommRing A] [Algebra k A] [IsDomain A] [IsPrincipalIdealRing A] :
    CoverTraceSurjective k A ↔ Function.Surjective (unitEvalMap k A) := by
  constructor
  · intro hsurj f
    obtain ⟨B, _, _, action, hcov, hf⟩ := hsurj f
    obtain ⟨u, hu⟩ := pid_cover_is_kummer_trace action hcov
    refine ⟨u, ?_⟩
    funext x
    obtain ⟨v, _, huniq⟩ := clause2_unique_frob k A B action hcov x
    exact (huniq _ (hu x)).trans (huniq _ (hf x)).symm
  · intro hsurj f
    obtain ⟨u, hu⟩ := hsurj f
    obtain ⟨B, _, _, action, hcov, htr⟩ := exists_kummer_cover (k := k) (A := A) u⁻¹
    refine ⟨B, inferInstance, inferInstance, action, hcov, fun x => ?_⟩
    have hx : unitEvalMap k A (u⁻¹)⁻¹ x = f x := by
      rw [inv_inv, hu]
    exact hx ▸ htr x

lemma isDomain_localization_away {k : Type} [Field k] (f : Polynomial k) (hf : f ≠ 0) :
    IsDomain (Localization.Away f) := by
  have hle : Submonoid.powers f ≤ nonZeroDivisors (Polynomial k) := by
    intro g hg
    obtain ⟨n, rfl⟩ := hg
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hf)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away f) hle

lemma isPrincipalIdealRing_localization_away {k : Type} [Field k] (f : Polynomial k) :
    IsPrincipalIdealRing (Localization.Away f) := by
  constructor
  intro J
  let I : Ideal (Polynomial k) := Ideal.under (Polynomial k) J
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  refine ⟨⟨algebraMap (Polynomial k) (Localization.Away f) g, ?_⟩⟩
  have hmap : Ideal.map (algebraMap (Polynomial k) (Localization.Away f)) I = J :=
    IsLocalization.map_under (Submonoid.powers f) (Localization.Away f) J
  rw [← hmap, hg, Ideal.map_span, Set.image_singleton]

theorem clause3_open_affine_curve (k : Type) [Field k] [Fintype k] (f : Polynomial k)
    (hf : f ≠ 0) :
    CoverTraceSurjective k (Localization.Away f) ↔
      Function.Surjective (unitEvalMap k (Localization.Away f)) := by
  have _ : IsDomain (Localization.Away f) := isDomain_localization_away f hf
  have _ : IsPrincipalIdealRing (Localization.Away f) := isPrincipalIdealRing_localization_away f
  exact coverTraceSurjective_iff_unitEval_of_pid

end KummerAndClause3

/-! ### Section 5: Clauses 4 & 5 — Connected commutative algebraic groups & positive curve -/

section Clauses4And5

/-- Lift `Polynomial.aeval a : k[X] →ₐ[k] k` to `Localization.Away f →ₐ[k] k`
when `eval a f ≠ 0`. -/
private noncomputable def awayEvalAlgHom {k : Type} [Field k] (f : Polynomial k) (a : k)
    (ha : Polynomial.eval a f ≠ 0) : Localization.Away f →ₐ[k] k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := Polynomial.aeval a)
    (by
      rintro ⟨y, ⟨n, rfl⟩⟩
      change IsUnit (Polynomial.aeval a (f ^ n))
      rw [map_pow]
      exact (IsUnit.mk0 _ ha).pow n)

private lemma awayEvalAlgHom_algebraMap {k : Type} [Field k] (f : Polynomial k) (a : k)
    (ha : Polynomial.eval a f ≠ 0) (p : Polynomial k) :
    awayEvalAlgHom f a ha (algebraMap (Polynomial k) (Localization.Away f) p) =
      Polynomial.eval a p := by
  dsimp only [awayEvalAlgHom]
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  simp

private lemma away_algHom_eq_awayEval {k : Type} [Field k] (f : Polynomial k)
    (x : Localization.Away f →ₐ[k] k) :
    ∃ (ha :
        Polynomial.eval (x (algebraMap (Polynomial k) (Localization.Away f) Polynomial.X)) f ≠ 0),
      x = awayEvalAlgHom f
        (x (algebraMap (Polynomial k) (Localization.Away f) Polynomial.X)) ha := by
  set a : k := x (algebraMap (Polynomial k) (Localization.Away f) Polynomial.X) with ha_def
  have hcomp : x.comp (IsScalarTower.toAlgHom k (Polynomial k) (Localization.Away f)) =
      Polynomial.aeval a := by
    apply Polynomial.algHom_ext
    simp [ha_def]
  have hval : ∀ p : Polynomial k,
      x (algebraMap (Polynomial k) (Localization.Away f) p) = Polynomial.eval a p := by
    intro p
    have := AlgHom.congr_fun hcomp p
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
  have ha_ne : Polynomial.eval a f ≠ 0 := by
    rw [← hval f]
    have hu : IsUnit (algebraMap (Polynomial k) (Localization.Away f) f) :=
      IsLocalization.Away.algebraMap_isUnit f
    exact (hu.map x.toRingHom).ne_zero
  refine ⟨ha_ne, ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hval p, awayEvalAlgHom_algebraMap]

/-- Clause 4a: `𝔾_a = Spec k[X]` has surjective trace map iff `|k| = 2`. -/
theorem clause4a_Ga (k : Type) [Field k] [Fintype k] :
    CoverTraceSurjective k (Polynomial k) ↔ Fintype.card k = 2 := by
  classical
  rw [coverTraceSurjective_iff_unitEval_of_pid]
  constructor
  · intro hsurj
    by_contra hne2
    have hge3 : 3 ≤ Fintype.card k := by
      have := one_lt_card_field k; omega
    have hcard_u : 2 ≤ Fintype.card kˣ := by
      rw [card_units_eq k]; omega
    obtain ⟨c, hc⟩ : ∃ c : kˣ, c ≠ 1 := by
      have : Nontrivial kˣ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne 1
    let f : (Polynomial k →ₐ[k] k) → kˣ := fun x => if x Polynomial.X = 0 then c else 1
    obtain ⟨u, hu⟩ := hsurj f
    obtain ⟨r, hr_unit, hr_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have h0 : unitEvalMap k (Polynomial k) u (Polynomial.aeval (0 : k)) =
        unitEvalMap k (Polynomial k) u (Polynomial.aeval (1 : k)) := by
      apply Units.ext
      change Polynomial.aeval (0 : k) (u : Polynomial k) =
        Polynomial.aeval (1 : k) (u : Polynomial k)
      rw [← hr_eq]
      simp
    have hf01 : f (Polynomial.aeval (0 : k)) = f (Polynomial.aeval (1 : k)) := by
      rw [← hu]; exact h0
    simp [f] at hf01
    exact hc hf01
  · intro h2 f
    have hcard1 : Fintype.card kˣ = 1 := by rw [card_units_eq k, h2]
    have : Subsingleton kˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨1, ?_⟩
    funext x
    exact Subsingleton.elim _ _

/-- Every divisor of `X ^ N` in `k[X]` has the form `C c * X ^ r` for `c : kˣ` and `r : ℕ`. -/
private lemma dvd_X_pow_eq_C_mul_X_pow {k : Type} [Field k] :
    ∀ (N : ℕ) (p q : Polynomial k), p * q = Polynomial.X ^ N →
      ∃ (c : kˣ) (r : ℕ), p = Polynomial.C (c : k) * Polynomial.X ^ r
  | 0, p, q, hpq => by
    have hp_unit : IsUnit p := isUnit_iff_exists_inv.mpr ⟨q, by simpa using hpq⟩
    obtain ⟨r, hr, hreq⟩ := Polynomial.isUnit_iff.mp hp_unit
    exact ⟨hr.unit, 0, by simpa using hreq.symm⟩
  | N + 1, p, q, hpq => by
    by_cases hp0 : Polynomial.eval 0 p = 0
    · have hp_dvd : Polynomial.X ∣ p :=
        Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hp0)
      obtain ⟨p', rfl⟩ := hp_dvd
      have hmul : Polynomial.X * (p' * q) = Polynomial.X * Polynomial.X ^ N := by
        calc Polynomial.X * (p' * q) = (Polynomial.X * p') * q := by ring
          _ = Polynomial.X ^ (N + 1) := hpq
          _ = Polynomial.X * Polynomial.X ^ N := by rw [pow_succ']
      have hp'q : p' * q = Polynomial.X ^ N := mul_left_cancel₀ Polynomial.X_ne_zero hmul
      obtain ⟨c, r, hr⟩ := dvd_X_pow_eq_C_mul_X_pow N p' q hp'q
      refine ⟨c, r + 1, ?_⟩
      rw [hr, pow_succ']
      ring
    · have hq0 : Polynomial.eval 0 q = 0 := by
        have h0 := congrArg (Polynomial.eval 0) hpq
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (Nat.succ_ne_zero N)] at h0
        exact (mul_eq_zero.mp h0).resolve_left hp0
      have hq_dvd : Polynomial.X ∣ q :=
        Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hq0)
      obtain ⟨q', rfl⟩ := hq_dvd
      have hmul : Polynomial.X * (p * q') = Polynomial.X * Polynomial.X ^ N := by
        calc Polynomial.X * (p * q') = p * (Polynomial.X * q') := by ring
          _ = Polynomial.X ^ (N + 1) := hpq
          _ = Polynomial.X * Polynomial.X ^ N := by rw [pow_succ']
      have hpq' : p * q' = Polynomial.X ^ N := mul_left_cancel₀ Polynomial.X_ne_zero hmul
      exact dvd_X_pow_eq_C_mul_X_pow N p q' hpq'

/-- Every unit of `Localization.Away (X : k[X])` evaluates at `a : kˣ` as `c * a ^ m`. -/
private lemma gm_unit_eval_form {k : Type} [Field k]
    (u : (Localization.Away (Polynomial.X : Polynomial k))ˣ) :
    ∃ (c : kˣ) (m : ℤ), ∀ a : kˣ,
      unitEvalMap k (Localization.Away (Polynomial.X : Polynomial k)) u
        (awayEvalAlgHom Polynomial.X (a : k) (by simp)) = c * a ^ m := by
  let A := Localization.Away (Polynomial.X : Polynomial k)
  let alg : Polynomial k →+* A := algebraMap (Polynomial k) A
  have halg_inj : Function.Injective alg :=
    IsLocalization.injective (M := Submonoid.powers (Polynomial.X : Polynomial k)) A (by
      rintro g ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero))
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hu_eq⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial k)) (u : A)
  obtain ⟨⟨q, ⟨_, l, rfl⟩⟩, hv_eq⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial k)) ((u⁻¹ : Aˣ) : A)
  have hpq_alg : alg (p * q) = alg (Polynomial.X ^ (n + l)) := by
    rw [map_mul, map_pow, pow_add]
    calc alg p * alg q
        = ((u : A) * alg (Polynomial.X ^ n)) * (((u⁻¹ : Aˣ) : A) * alg (Polynomial.X ^ l)) := by
            rw [hu_eq, hv_eq]
      _ = ((u : A) * ((u⁻¹ : Aˣ) : A)) * (alg Polynomial.X ^ n * alg Polynomial.X ^ l) := by
            rw [map_pow, map_pow]; ring
      _ = alg Polynomial.X ^ n * alg Polynomial.X ^ l := by simp
  have hpq : p * q = Polynomial.X ^ (n + l) := halg_inj hpq_alg
  obtain ⟨c, r, hr⟩ := dvd_X_pow_eq_C_mul_X_pow (n + l) p q hpq
  refine ⟨c, (r : ℤ) - (n : ℤ), fun a => ?_⟩
  let xa := awayEvalAlgHom Polynomial.X (a : k) (by simp)
  have h1 : xa (u : A) * (a : k) ^ n = (c : k) * (a : k) ^ r := by
    have h0 := congrArg xa hu_eq
    dsimp only [xa] at h0
    rw [map_mul, awayEvalAlgHom_algebraMap, awayEvalAlgHom_algebraMap, hr] at h0
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using h0
  apply Units.ext
  change xa (u : A) = ((c * a ^ ((r : ℤ) - (n : ℤ)) : kˣ) : k)
  have han_ne : (a : k) ^ n ≠ 0 := pow_ne_zero n a.ne_zero
  apply mul_right_cancel₀ han_ne
  rw [h1]
  have hcast : ((c * a ^ ((r : ℤ) - (n : ℤ)) : kˣ) : k) * (a : k) ^ n = (c : k) * (a : k) ^ r := by
    have hpow : (a ^ ((r : ℤ) - (n : ℤ)) : kˣ) * a ^ n = a ^ r := by
      rw [← zpow_natCast a n, ← zpow_add, sub_add_cancel, zpow_natCast]
    calc ((c * a ^ ((r : ℤ) - (n : ℤ)) : kˣ) : k) * (a : k) ^ n
        = ((c * (a ^ ((r : ℤ) - (n : ℤ)) * a ^ n) : kˣ) : k) := by
            simp [Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc]
      _ = ((c * a ^ r : kˣ) : k) := by rw [hpow]
      _ = (c : k) * (a : k) ^ r := by simp [Units.val_mul, Units.val_pow_eq_pow_val]
  exact hcast.symm

/-- Clause 4b: `𝔾_m = Spec k[X]_X` has surjective trace map iff `|k| ≤ 3`. -/
theorem clause4b_Gm (k : Type) [Field k] [Fintype k] :
    CoverTraceSurjective k (Localization.Away (Polynomial.X : Polynomial k)) ↔
      Fintype.card k ≤ 3 := by
  classical
  rw [clause3_open_affine_curve k Polynomial.X Polynomial.X_ne_zero]
  let A := Localization.Away (Polynomial.X : Polynomial k)
  let pt : kˣ → (A →ₐ[k] k) := fun a =>
    awayEvalAlgHom Polynomial.X (a : k) (by simp)
  have hpt_X : ∀ a : kˣ, pt a (algebraMap (Polynomial k) A Polynomial.X) = (a : k) := fun a => by
    dsimp only [pt]
    rw [awayEvalAlgHom_algebraMap, Polynomial.eval_X]
  constructor
  · intro hsurj
    by_contra hgt
    have hge4 : 4 ≤ Fintype.card k := by omega
    obtain ⟨g, hg_ord, _⟩ := exists_units_generator k
    have hg_ne1 : g ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hg_ord
      omega
    have hg2_ne1 : g ^ 2 ≠ 1 := by
      intro h1
      have hdvd : Fintype.card k - 1 ∣ 2 := hg_ord ▸ orderOf_dvd_of_pow_eq_one h1
      have hle : Fintype.card k - 1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hg2_neg : g ^ 2 ≠ g := by
      intro h1
      apply hg_ne1
      have : g * g = g * 1 := by simpa [sq] using h1
      exact mul_left_cancel this
    let f : (A →ₐ[k] k) → kˣ := fun x =>
      if x (algebraMap (Polynomial k) A Polynomial.X) = ((g ^ 2 : kˣ) : k) then g else 1
    obtain ⟨u, hu⟩ := hsurj f
    obtain ⟨c, m, hcm⟩ := gm_unit_eval_form u
    have h1 : f (pt 1) = c * (1 : kˣ) ^ m := by
      rw [← hu]; exact hcm 1
    have hg1 : f (pt g) = c * g ^ m := by
      rw [← hu]; exact hcm g
    have hg2 : f (pt (g ^ 2)) = c * (g ^ 2) ^ m := by
      rw [← hu]; exact hcm (g ^ 2)
    have hf1 : f (pt 1) = 1 := by
      dsimp only [f]
      rw [hpt_X 1, if_neg]
      intro heq
      exact hg2_ne1 (Units.ext heq.symm)
    have hfg : f (pt g) = 1 := by
      dsimp only [f]
      rw [hpt_X g, if_neg]
      intro heq
      exact hg2_neg (Units.ext heq.symm)
    have hfg2 : f (pt (g ^ 2)) = g := by
      dsimp only [f]
      rw [hpt_X (g ^ 2), if_pos rfl]
    rw [hf1, one_zpow, mul_one] at h1
    rw [hfg, ← h1, one_mul] at hg1
    rw [hfg2, ← h1, one_mul] at hg2
    have hpow2 : (g ^ 2) ^ m = (g ^ m) ^ 2 := by
      rw [← zpow_natCast g 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [hpow2, ← hg1, one_pow] at hg2
    exact hg_ne1 hg2
  · intro hle3 f
    have hge2 : 2 ≤ Fintype.card k := one_lt_card_field k
    have hcard_u : Fintype.card kˣ ≤ 2 := by rw [card_units_eq k]; omega
    by_cases h2 : Fintype.card k = 2
    · have h1 : Fintype.card kˣ = 1 := by rw [card_units_eq k, h2]
      have : Subsingleton kˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨1, ?_⟩
      funext x
      exact Subsingleton.elim _ _
    · have h3 : Fintype.card k = 3 := by omega
      have hcard2 : Fintype.card kˣ = 2 := by rw [card_units_eq k, h3]
      obtain ⟨g, hg_ord, hg_gen⟩ := exists_units_generator k
      have hg_ord2 : orderOf g = 2 := by omega
      have hg_ne1 : g ≠ 1 := by
        intro h1; rw [h1, orderOf_one] at hg_ord2; omega
      have hall_u : ∀ a : kˣ, a = 1 ∨ a = g := by
        intro a
        obtain ⟨m, hm⟩ := hg_gen a
        have hmod : g ^ m = g ^ (m % 2) := by
          rw [← hg_ord2, pow_mod_orderOf]
        rw [← hm, hmod]
        have hlt : m % 2 < 2 := Nat.mod_lt m (by omega)
        interval_cases (m % 2)
        · left; simp
        · right; simp
      let c : kˣ := f (pt 1)
      let r : ℕ := if f (pt g) = c then 0 else 1
      have hX_unit : IsUnit (algebraMap (Polynomial k) A Polynomial.X) :=
        IsLocalization.Away.algebraMap_isUnit Polynomial.X
      let uX : Aˣ := hX_unit.unit
      let uC : Aˣ := Units.map (algebraMap k A).toMonoidHom c
      let u : Aˣ := uC * uX ^ r
      refine ⟨u, ?_⟩
      funext x
      obtain ⟨ha_ne, hx_eq⟩ := away_algHom_eq_awayEval Polynomial.X x
      set a : kˣ := Units.mk0 (x (algebraMap (Polynomial k) A Polynomial.X))
        (by simpa using ha_ne)
      have hx_pt : x = pt a := hx_eq
      rw [hx_pt]
      have heval_u : unitEvalMap k A u (pt a) = c * a ^ r := by
        apply Units.ext
        change pt a (u : A) = ((c * a ^ r : kˣ) : k)
        dsimp only [u, uC, uX]
        have hc_comm : pt a (algebraMap k A (c : k)) = (c : k) := (pt a).commutes (c : k)
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, map_mul, map_pow,
          IsUnit.unit_spec, hpt_X]
        change pt a (algebraMap k A (c : k)) * (a : k) ^ r = (c : k) * (a : k) ^ r
        rw [hc_comm]
      rw [heval_u]
      rcases hall_u a with ha1 | hag
      · rw [ha1]; simp [c]
      · rw [hag]
        dsimp only [r]
        split_ifs with hfg
        · simp [hfg]
        · have hfg_ne : c⁻¹ * f (pt g) ≠ 1 := by
            intro h1
            exact hfg (inv_mul_eq_one.mp h1).symm
          have hfg_eq : c⁻¹ * f (pt g) = g := (hall_u (c⁻¹ * f (pt g))).resolve_left hfg_ne
          conv_lhs => rw [pow_one, ← hfg_eq, mul_inv_cancel_left]

/-- Clause 4c: Exact criterion for affine characters `m ↦ c * χ m` on a finite abelian group `M`
to cover all functions `M → kˣ`. -/
theorem clause4c_affine_chars (k : Type) [Field k] [Fintype k]
    (M : Type) [CommGroup M] [Fintype M] :
    (∀ g : M → kˣ, ∃ (c : kˣ) (χ : M →* kˣ), ∀ m : M, g m = c * χ m) ↔
      Fintype.card k = 2 ∨ Fintype.card M ≤ 1 ∨ (Fintype.card M = 2 ∧ Fintype.card k = 3) := by
  classical
  constructor
  · intro hsurj
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hk2, hM2, hnot23⟩
    have hk_ge3 : 3 ≤ Fintype.card k := by have := one_lt_card_field k; omega
    have hM_ge2 : 2 ≤ Fintype.card M := by omega
    have : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, ha1⟩ := exists_ne (1 : M)
    by_cases hM3 : 3 ≤ Fintype.card M
    · obtain ⟨u, hu1⟩ : ∃ u : kˣ, u ≠ 1 := by
        have : 1 < Fintype.card kˣ := by rw [card_units_eq k]; omega
        have : Nontrivial kˣ := Fintype.one_lt_card_iff_nontrivial.mp this
        exact exists_ne 1
      by_cases ha2 : a * a = 1
      · have hex_b : ∃ b : M, b ≠ 1 ∧ b ≠ a := by
          have hcard : ({1, a} : Finset M).card ≤ 2 := Finset.card_le_two
          have hlt : ({1, a} : Finset M).card < (Finset.univ : Finset M).card := by
            rw [Finset.card_univ]; omega
          obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          exact ⟨b, hb.1, hb.2⟩
        obtain ⟨b, hb1, hba⟩ := hex_b
        have hab1 : a * b ≠ 1 := by
          intro h1
          apply hba
          calc b = 1 * b := (one_mul b).symm
            _ = (a * a) * b := by rw [ha2]
            _ = a * (a * b) := mul_assoc a a b
            _ = a * 1 := by rw [h1]
            _ = a := mul_one a
        have haba : a * b ≠ a := by
          intro h1; exact hb1 (mul_left_cancel (h1.trans (mul_one a).symm))
        have habb : a * b ≠ b := by
          intro h1; exact ha1 (mul_right_cancel (h1.trans (one_mul b).symm))
        let g : M → kˣ := fun m => if m = a * b then u else 1
        obtain ⟨c, χ, hχ⟩ := hsurj g
        have h1 : c = 1 := by
          have := hχ 1
          simp [g, hab1.symm] at this
          exact this.symm
        have ha : χ a = 1 := by
          have := hχ a
          simp [g, haba.symm, h1] at this
          exact this.symm
        have hb : χ b = 1 := by
          have := hχ b
          simp [g, habb.symm, h1] at this
          exact this.symm
        have hab := hχ (a * b)
        simp [g, h1, map_mul, ha, hb] at hab
        exact hu1 hab
      · have ha2_a : a * a ≠ a := by
          intro h1; exact ha1 (mul_left_cancel (h1.trans (mul_one a).symm))
        let g : M → kˣ := fun m => if m = a * a then u else 1
        obtain ⟨c, χ, hχ⟩ := hsurj g
        have h1 : c = 1 := by
          have := hχ 1
          simp [g, Ne.symm ha2] at this
          exact this.symm
        have ha : χ a = 1 := by
          have := hχ a
          simp [g, ha2_a.symm, h1] at this
          exact this.symm
        have haa := hχ (a * a)
        simp [g, h1, map_mul, ha] at haa
        exact hu1 haa
    · have hM_eq2 : Fintype.card M = 2 := by omega
      have hk_ge4 : 4 ≤ Fintype.card k := by
        have hk3 : Fintype.card k ≠ 3 := hnot23 hM_eq2
        omega
      have ha2 : a * a = 1 := by
        have hpow : a ^ 2 = 1 := by rw [← hM_eq2]; exact pow_card_eq_one (x := a)
        simpa [sq] using hpow
      obtain ⟨u, hu_ord, _⟩ := exists_units_generator k
      have hu2 : u * u ≠ 1 := by
        intro h1
        have hsq : u ^ 2 = 1 := by simpa [sq] using h1
        have hdvd : Fintype.card k - 1 ∣ 2 := hu_ord ▸ orderOf_dvd_of_pow_eq_one hsq
        have hle : Fintype.card k - 1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd
        omega
      let g : M → kˣ := fun m => if m = a then u else 1
      obtain ⟨c, χ, hχ⟩ := hsurj g
      have h1 : c = 1 := by
        have := hχ 1
        simp [g, ha1.symm] at this
        exact this.symm
      have ha : χ a = u := by
        have := hχ a
        simp [g, h1] at this
        exact this.symm
      have hcontra : u * u = 1 := by
        calc u * u = χ a * χ a := by rw [ha]
          _ = χ (a * a) := (map_mul χ a a).symm
          _ = χ 1 := by rw [ha2]
          _ = 1 := map_one χ
      exact hu2 hcontra
  · rintro (hk2 | hM1 | ⟨hM2, hk3⟩) g
    · have h1 : Fintype.card kˣ = 1 := by rw [card_units_eq k, hk2]
      have : Subsingleton kˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨1, 1, fun _ => Subsingleton.elim _ _⟩
    · have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hM1
      refine ⟨g 1, 1, fun m => ?_⟩
      rw [Subsingleton.elim m 1, MonoidHom.one_apply, mul_one]
    · have : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, ha1⟩ := exists_ne (1 : M)
      have hall : ∀ m : M, m = 1 ∨ m = a := by
        intro m
        have hcard : ({1, a} : Finset M).card = 2 := Finset.card_pair ha1.symm
        have huniv : ({1, a} : Finset M) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hcard, hM2])
        have hm : m ∈ ({1, a} : Finset M) := huniv ▸ Finset.mem_univ m
        simpa using hm
      have ha2 : a * a = 1 := by
        have hpow : a ^ 2 = 1 := by rw [← hM2]; exact pow_card_eq_one (x := a)
        simpa [sq] using hpow
      let c : kˣ := g 1
      let d : kˣ := c⁻¹ * g a
      have hd2 : d * d = 1 := by
        have hpow : d ^ 2 = 1 := by
          have : Fintype.card kˣ = 2 := by rw [card_units_eq k, hk3]
          rw [← this]; exact pow_card_eq_one (x := d)
        simpa [sq] using hpow
      let χ : M →* kˣ := {
        toFun := fun m => if m = 1 then 1 else d
        map_one' := by simp
        map_mul' := fun m₁ m₂ => by
          rcases hall m₁ with rfl | rfl <;> rcases hall m₂ with rfl | rfl
          · simp
          · simp [ha1]
          · simp [ha1]
          · simp [ha1, ha2, hd2]
      }
      refine ⟨c, χ, fun m => ?_⟩
      rcases hall m with rfl | rfl
      · simp [c, χ]
      · simp [c, d, χ, ha1]

/-- Clause 5: Positive geometric construction — for every finite field `k`, there exists a
nonzero `H : k[X]` nonvanishing on all of `k` such that
`CoverTraceSurjective k (Localization.Away H)`. -/
theorem clause5_positive_curve (k : Type) [Field k] [Fintype k] :
    ∃ f : Polynomial k,
      f ≠ 0 ∧
      (∀ a : k, Polynomial.eval a f ≠ 0) ∧
      CoverTraceSurjective k (Localization.Away f) := by
  classical
  obtain ⟨u, _, hu_gen⟩ := exists_units_generator k
  let e : ℕ := Fintype.card k - 1
  have he_pos : 0 < e := card_sub_one_pos k
  let h : k → Polynomial k := fun a =>
    1 + Polynomial.C ((u : k) - 1) * (1 - (Polynomial.X - Polynomial.C a) ^ e)
  have hh_eval : ∀ a b : k, Polynomial.eval b (h a) = if b = a then (u : k) else 1 := by
    intro a b
    dsimp only [h]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hba : b = a
    · subst hba
      rw [sub_self, zero_pow (Nat.ne_of_gt he_pos), sub_zero, mul_one, add_sub_cancel, if_pos rfl]
    · have hne : b - a ≠ 0 := sub_ne_zero.mpr hba
      let w : kˣ := Units.mk0 (b - a) hne
      have hw : (b - a) ^ e = 1 := unit_val_pow_card_sub_one k w
      rw [hw, sub_self, mul_zero, add_zero, if_neg hba]
  let H : Polynomial k := ∏ a : k, h a
  have hH_eval : ∀ b : k, Polynomial.eval b H = (u : k) := by
    intro b
    dsimp only [H]
    rw [Polynomial.eval_prod]
    simp_rw [hh_eval]
    rw [Finset.prod_eq_single b]
    · simp
    · intro a _ hab; rw [if_neg (Ne.symm hab)]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hH_ne_eval : ∀ b : k, Polynomial.eval b H ≠ 0 := fun b => by
    rw [hH_eval b]; exact u.ne_zero
  have hH_ne : H ≠ 0 := by
    intro h0
    have := hH_ne_eval 0
    rw [h0, Polynomial.eval_zero] at this
    exact this rfl
  refine ⟨H, hH_ne, hH_ne_eval, ?_⟩
  rw [clause3_open_affine_curve k H hH_ne]
  let A := Localization.Away H
  -- Every h a divides H, hence algebraMap (h a) is a unit in A!
  have hha_unit : ∀ a : k, IsUnit (algebraMap (Polynomial k) A (h a)) := by
    intro a
    have hdvd : h a ∣ H := Finset.dvd_prod_of_mem h (Finset.mem_univ a)
    obtain ⟨q, hq⟩ := hdvd
    have hH_u : IsUnit (algebraMap (Polynomial k) A H) := IsLocalization.Away.algebraMap_isUnit H
    have hH_u' : IsUnit (algebraMap (Polynomial k) A (h a * q)) := hq ▸ hH_u
    rw [map_mul] at hH_u'
    exact isUnit_of_mul_isUnit_left hH_u'
  let w : k → Aˣ := fun a => (hha_unit a).unit
  let pt : k → (A →ₐ[k] k) := fun b => awayEvalAlgHom H b (hH_ne_eval b)
  have hpt_w : ∀ a b : k, unitEvalMap k A (w a) (pt b) = if b = a then u else 1 := by
    intro a b
    apply Units.ext
    change pt b (w a : A) = ((if b = a then u else 1 : kˣ) : k)
    dsimp only [w, pt]
    rw [IsUnit.unit_spec, awayEvalAlgHom_algebraMap, hh_eval a b]
    split_ifs <;> simp
  intro f
  have hlog : ∀ a : k, ∃ m : ℕ, u ^ m = f (pt a) := fun a => hu_gen (f (pt a))
  choose m_of hm_of using hlog
  let U : Aˣ := ∏ a : k, w a ^ m_of a
  refine ⟨U, ?_⟩
  funext x
  obtain ⟨hb_ne, hx_eq⟩ := away_algHom_eq_awayEval H x
  set b : k := x (algebraMap (Polynomial k) A Polynomial.X)
  have hx_pt : x = pt b := hx_eq
  rw [hx_pt]
  have hprod_eval :
      unitEvalMap k A U (pt b) = ∏ a : k, (unitEvalMap k A (w a) (pt b)) ^ m_of a := by
    simp only [unitEvalMap, U, map_prod, map_pow]
  rw [hprod_eval]
  simp_rw [hpt_w]
  rw [Finset.prod_eq_single b]
  · simp [hm_of b]
  · intro a _ hab; simp [Ne.symm hab]
  · intro hb; exact absurd (Finset.mem_univ b) hb

end Clauses4And5

end MO474497Proof

theorem OMA.solution : type_of% @OMA.S_mo_474497.main :=
  ⟨MO474497Proof.clause1_profinite,
   MO474497Proof.clause2_unique_frob,
   MO474497Proof.clause3_open_affine_curve,
   fun k _ _ => ⟨MO474497Proof.clause4a_Ga k,
     MO474497Proof.clause4b_Gm k,
     MO474497Proof.clause4c_affine_chars k⟩,
   MO474497Proof.clause5_positive_curve⟩
