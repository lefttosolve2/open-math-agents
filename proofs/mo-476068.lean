import OMAStatements.S_mo_476068

open OMA.S_mo_476068

private lemma length_ker_add_length_range {k A B : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) :
    Module.length k A = Module.length k (LinearMap.ker f) + Module.length k (LinearMap.range f) := by
  have hsurj : Function.Surjective f.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hex : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := by
    intro x
    constructor
    · intro hx
      have hfx : f x = 0 := by
        have h0 : (f.rangeRestrict x : B) = 0 := congrArg Subtype.val hx
        simpa using h0
      exact ⟨⟨x, hfx⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      apply Subtype.ext
      simpa using hy
  exact Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (Submodule.subtype_injective _) hsurj hex

private lemma finrank_five_term_exact {k H0Pull H1Pull H0Next H1Next H0Coker : Type*} [Field k]
    [AddCommGroup H0Pull] [Module k H0Pull] [Module.Finite k H0Pull]
    [AddCommGroup H1Pull] [Module k H1Pull] [Module.Finite k H1Pull]
    [AddCommGroup H0Next] [Module k H0Next] [Module.Finite k H0Next]
    [AddCommGroup H1Next] [Module k H1Next] [Module.Finite k H1Next]
    [AddCommGroup H0Coker] [Module k H0Coker] [Module.Finite k H0Coker]
    (H0α : H0Pull →ₗ[k] H0Next)
    (H0q : H0Next →ₗ[k] H0Coker)
    (δ : H0Coker →ₗ[k] H1Pull)
    (H1α : H1Pull →ₗ[k] H1Next)
    (hH0α_inj : Function.Injective H0α)
    (hex1 : Function.Exact H0α H0q)
    (hex2 : Function.Exact H0q δ)
    (hex3 : Function.Exact δ H1α)
    (hH1α_surj : Function.Surjective H1α) :
    Module.finrank k H0Next + Module.finrank k H1Pull =
      Module.finrank k H0Pull + Module.finrank k H0Coker + Module.finrank k H1Next := by
  have h1 := length_ker_add_length_range H0α
  have h2 := length_ker_add_length_range H0q
  have h3 := length_ker_add_length_range δ
  have h4 := length_ker_add_length_range H1α
  have hker0 : Module.length k (LinearMap.ker H0α) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hH0α_inj]
    exact Module.length_bot
  have hrange_top : Module.length k (LinearMap.range H1α) = Module.length k H1Next := by
    rw [LinearMap.range_eq_top.mpr hH1α_surj]
    exact LinearEquiv.length_eq (Submodule.topEquiv (R := k) (M := H1Next))
  have hr1 : LinearMap.range H0α = LinearMap.ker H0q := (LinearMap.exact_iff.mp hex1).symm
  have hr2 : LinearMap.range H0q = LinearMap.ker δ := (LinearMap.exact_iff.mp hex2).symm
  have hr3 : LinearMap.range δ = LinearMap.ker H1α := (LinearMap.exact_iff.mp hex3).symm
  rw [hker0, zero_add, hr1] at h1
  rw [hr2] at h2
  rw [hr3] at h3
  rw [hrange_top] at h4
  have hlen :
      Module.length k H0Next + Module.length k H1Pull =
        Module.length k H0Pull + Module.length k H0Coker + Module.length k H1Next := by
    rw [h2, h4, h1, h3]
    ac_rfl
  rw [Module.length_eq_finrank, Module.length_eq_finrank, Module.length_eq_finrank,
    Module.length_eq_finrank, Module.length_eq_finrank] at hlen
  exact_mod_cast hlen

private lemma length_le_restrictScalars_quot {k R M : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (N : Submodule R M) :
    Module.length R (M ⧸ N) ≤ Module.length k (M ⧸ N) := by
  have h := Submodule.length_le_length_restrictScalars (R := R) (M := M ⧸ N) k
    (⊤ : Submodule R (M ⧸ N))
  have hL : Module.length R (⊤ : Submodule R (M ⧸ N)) = Module.length R (M ⧸ N) :=
    LinearEquiv.length_eq (Submodule.topEquiv (R := R) (M := M ⧸ N))
  have hR : Module.length k ((⊤ : Submodule R (M ⧸ N)).restrictScalars k) =
      Module.length k (M ⧸ N) :=
    LinearEquiv.length_eq (Submodule.topEquiv (R := k) (M := M ⧸ N))
  rw [hL, hR] at h
  exact h

private lemma enat_one_le_of_pos {a : ℕ∞} (h : 0 < a) : 1 ≤ a := by
  cases a with
  | top => exact le_top
  | coe n =>
    have hn : 0 < n := by exact_mod_cast h
    have h1 : 1 ≤ n := Nat.succ_le_of_lt hn
    exact_mod_cast h1

private lemma sum_enat_eq_one_unique {X : Type*} [DecidableEq X]
    (S : Finset X) (f : X → ℕ∞) {q : X} (hq : q ∈ S)
    (hle : ∑ x ∈ S, f x ≤ 1) (hge : 1 ≤ f q) :
    (∑ x ∈ S, f x = 1) ∧ f q = 1 ∧ ∀ x ∈ S, x ≠ q → f x = 0 := by
  have hsplit : f q + ∑ x ∈ S.erase q, f x = ∑ x ∈ S, f x :=
    Finset.add_sum_erase S f hq
  have hsum_ge : 1 ≤ ∑ x ∈ S, f x := by
    rw [← hsplit]
    exact le_trans hge le_self_add
  have hsum_eq : ∑ x ∈ S, f x = 1 := le_antisymm hle hsum_ge
  have hfq_le : f q ≤ 1 := by
    rw [← hsum_eq, ← hsplit]
    exact le_self_add
  have hfq_eq : f q = 1 := le_antisymm hfq_le hge
  have herase_zero : ∑ x ∈ S.erase q, f x = 0 := by
    have h1 : (1 : ℕ∞) + ∑ x ∈ S.erase q, f x = 1 := by
      simpa [hfq_eq, hsum_eq] using hsplit
    generalize ∑ x ∈ S.erase q, f x = s at h1 ⊢
    cases s with
    | top => simp at h1
    | coe n =>
      have hn : 1 + n = 1 := by exact_mod_cast h1
      have hn0 : n = 0 := by omega
      simp [hn0]
  refine ⟨hsum_eq, hfq_eq, ?_⟩
  intro x hx hne
  exact (Finset.sum_eq_zero_iff.mp herase_zero) x (Finset.mem_erase.mpr ⟨hne, hx⟩)

private lemma quot_nontrivial_of_ne_top {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {N : Submodule R M} (hN : N ≠ ⊤) :
    Nontrivial (M ⧸ N) := by
  rw [nontrivial_iff_exists_ne (0 : M ⧸ N)]
  have hex : ∃ m : M, m ∉ N := by
    by_contra hall
    push Not at hall
    apply hN
    exact eq_top_iff.mpr (fun m _ => hall m)
  obtain ⟨m, hm⟩ := hex
  refine ⟨Submodule.Quotient.mk m, ?_⟩
  intro h0
  exact hm ((Submodule.Quotient.mk_eq_zero N).mp h0)

private lemma eq_top_of_quot_subsingleton {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {N : Submodule R M} (hsub : Subsingleton (M ⧸ N)) :
    N = ⊤ := by
  rw [eq_top_iff]
  intro m _
  have h0 : (Submodule.Quotient.mk m : M ⧸ N) = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero N).mp h0

theorem OMA.solution : type_of% @OMA.S_mo_476068.main := by
  intro k _ X _ P O _ _ FNext _ _ _ _ Fn PullFn _ _ α S
    hflag_supp hflag_len hflag_P hcoker_supp hnot_surj
    H0Pull H1Pull H0Next H1Next H0Coker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    H0α H0q δ H1α hH0α_inj hex1 hex2 hex3 hH1α_surj ecoker hχ
  -- Step 1: Compute dim_k H^0(X, coker α) = 1 from the 5-term exact sequence and χ identity.
  have hfin_eq := finrank_five_term_exact H0α H0q δ H1α hH0α_inj hex1 hex2 hex3 hH1α_surj
  have hfin_coker : Module.finrank k H0Coker = 1 := by
    unfold eulerChar at hχ
    omega
  -- Step 2: Upper bound totalStalkLength (coker α) ≤ 1 via ecoker and restrictScalars.
  have hlen_k_coker :
      ∑ x ∈ S, Module.length k (FNext x ⧸ LinearMap.range (α x)) = 1 := by
    have h1 : Module.length k H0Coker =
        ∑ x : S, Module.length k (FNext x.1 ⧸ LinearMap.range (α x.1)) := by
      rw [LinearEquiv.length_eq ecoker, Module.length_pi_of_fintype]
    rw [Module.length_eq_finrank, hfin_coker, Nat.cast_one] at h1
    rw [Finset.sum_coe_sort S (fun x => Module.length k (FNext x ⧸ LinearMap.range (α x)))] at h1
    exact h1.symm
  have hlen_coker_le :
      totalStalkLength O (fun x => FNext x ⧸ LinearMap.range (α x)) S ≤ 1 := by
    unfold totalStalkLength
    calc
      ∑ x ∈ S, Module.length (O x) (FNext x ⧸ LinearMap.range (α x))
          ≤ ∑ x ∈ S, Module.length k (FNext x ⧸ LinearMap.range (α x)) := by
            apply Finset.sum_le_sum
            intro x _
            exact length_le_restrictScalars_quot (LinearMap.range (α x))
      _ = 1 := hlen_k_coker
  -- Step 3: Any point Q ≠ P where α_Q is not surjective forces total length = 1 and surjectivity elsewhere.
  have hunique_Q : ∀ Q : X, Q ≠ P → ¬ Function.Surjective (α Q) →
      totalStalkLength O (fun x => FNext x ⧸ LinearMap.range (α x)) S = 1 ∧
      Module.length (O Q) (FNext Q ⧸ LinearMap.range (α Q)) = 1 ∧
      ∀ x : X, x ≠ Q → Function.Surjective (α x) := by
    intro Q _ hQns
    have hQmem : Q ∈ S := by
      by_contra hnot
      exact hQns (hcoker_supp Q hnot)
    have hrange_ne : LinearMap.range (α Q) ≠ ⊤ := by
      intro htop
      exact hQns (LinearMap.range_eq_top.mp htop)
    have hnt : Nontrivial (FNext Q ⧸ LinearMap.range (α Q)) :=
      quot_nontrivial_of_ne_top hrange_ne
    have hpos : 0 < Module.length (O Q) (FNext Q ⧸ LinearMap.range (α Q)) :=
      Module.length_pos_iff.mpr hnt
    have hge1 : 1 ≤ Module.length (O Q) (FNext Q ⧸ LinearMap.range (α Q)) :=
      enat_one_le_of_pos hpos
    obtain ⟨htot, hQlen, hzero⟩ := sum_enat_eq_one_unique S
      (fun x => Module.length (O x) (FNext x ⧸ LinearMap.range (α x))) hQmem hlen_coker_le hge1
    refine ⟨htot, hQlen, ?_⟩
    intro x hxne
    by_cases hxS : x ∈ S
    · have hz := hzero x hxS hxne
      have hsub : Subsingleton (FNext x ⧸ LinearMap.range (α x)) :=
        Module.length_eq_zero_iff.mp hz
      exact LinearMap.range_eq_top.mp (eq_top_of_quot_subsingleton hsub)
    · exact hcoker_supp x hxS
  obtain ⟨Q0, hQ0ne, hQ0ns⟩ := hnot_surj
  obtain ⟨hcoker_tot, _, hsurj_ne_Q0⟩ := hunique_Q Q0 hQ0ne hQ0ns
  have hsurj_P : Function.Surjective (α P) := hsurj_ne_Q0 P hQ0ne.symm
  -- Step 4: Analyze the maximal flag step F_n ⊂ F_{n+1} of total length 1 modified at P.
  have hPmem : P ∈ S := by
    by_contra hnot
    exact hflag_P (hflag_supp P hnot)
  have hP_ge1 : 1 ≤ Module.length (O P) (FNext P ⧸ Fn P) :=
    enat_one_le_of_pos (Module.length_pos_iff.mpr (quot_nontrivial_of_ne_top hflag_P))
  obtain ⟨_, hflag_len_P, hflag_zero_ne_P⟩ := sum_enat_eq_one_unique S
    (fun x => Module.length (O x) (FNext x ⧸ Fn x)) hPmem (le_of_eq hflag_len) hP_ge1
  have hsimple_P : IsSimpleModule (O P) (FNext P ⧸ Fn P) :=
    Module.length_eq_one_iff.mp hflag_len_P
  have hflag_eq_top_ne_P : ∀ x : X, x ≠ P → Fn x = ⊤ := by
    intro x hxne
    by_cases hxS : x ∈ S
    · have hz := hflag_zero_ne_P x hxS hxne
      exact eq_top_of_quot_subsingleton (Module.length_eq_zero_iff.mp hz)
    · exact hflag_supp x hxS
  -- Step 5: Flag dichotomy and Goss's equality F_{n+1} = F_n + α(σ̃* F_n).
  have hdichotomy : ∀ G : ∀ x : X, Submodule (O x) (FNext x),
      (∀ x : X, Fn x ≤ G x) → (∀ x : X, G x = Fn x) ∨ (∀ x : X, G x = ⊤) := by
    intro G hle
    rcases hsimple_P.eq_bot_or_eq_top (Submodule.map (Fn P).mkQ (G P)) with hbot | htop
    · left
      intro x
      by_cases hxP : x = P
      · subst hxP
        apply le_antisymm _ (hle x)
        intro g hg
        have hmem : (Fn x).mkQ g ∈ (⊥ : Submodule (O x) (FNext x ⧸ Fn x)) := by
          rw [← hbot]
          exact Submodule.mem_map_of_mem hg
        have h0 : (Fn x).mkQ g = 0 := by simpa using hmem
        exact (Submodule.Quotient.mk_eq_zero (Fn x)).mp h0
      · have htopx := hflag_eq_top_ne_P x hxP
        rw [htopx]
        exact le_antisymm le_top (htopx ▸ hle x)
    · right
      intro x
      by_cases hxP : x = P
      · subst hxP
        rw [eq_top_iff]
        intro y _
        have hmem : (Fn x).mkQ y ∈ Submodule.map (Fn x).mkQ (G x) := by
          rw [htop]
          trivial
        obtain ⟨g, hg, hgy⟩ := Submodule.mem_map.mp hmem
        have hdiff : y - g ∈ Fn x := by
          have h0 : (Fn x).mkQ (y - g) = 0 := by
            rw [map_sub, hgy, sub_self]
          exact (Submodule.Quotient.mk_eq_zero (Fn x)).mp h0
        have hsum : (y - g) + g ∈ G x := Submodule.add_mem (G x) (hle x hdiff) hg
        simpa [sub_add_cancel] using hsum
      · have htopx := hflag_eq_top_ne_P x hxP
        exact le_antisymm le_top (htopx ▸ hle x)
  have hgoss_eq : ∀ x : X, Fn x ⊔ LinearMap.range (α x) = ⊤ := by
    rcases hdichotomy (fun x => Fn x ⊔ LinearMap.range (α x)) (fun x => le_sup_left) with hFn | htop
    · exfalso
      have hP_eq := hFn P
      have hrange_P : LinearMap.range (α P) = ⊤ := LinearMap.range_eq_top.mpr hsurj_P
      rw [hrange_P, sup_top_eq] at hP_eq
      exact hflag_P hP_eq.symm
    · exact htop
  -- Step 6: α cannot be the zero homomorphism, and H^0(α) preserves nonzero sections.
  have hαP_ne_zero : α P ≠ 0 := by
    intro h0
    have hrange_bot : LinearMap.range (α P) = ⊥ := by
      rw [h0]
      exact LinearMap.range_zero
    have hrange_top : LinearMap.range (α P) = ⊤ := LinearMap.range_eq_top.mpr hsurj_P
    have htop_bot : (⊤ : Submodule (O P) (FNext P)) = ⊥ := hrange_top.symm.trans hrange_bot
    apply hflag_P
    exact le_antisymm le_top (by rw [htop_bot]; exact bot_le)
  have hα_not_all_zero : ¬ (∀ x : X, α x = 0) := fun hall => hαP_ne_zero (hall P)
  have hH0α_ne_zero : ∀ s : H0Pull, s ≠ 0 → H0α s ≠ 0 := by
    intro s hs h0
    apply hs
    apply hH0α_inj
    rw [h0, map_zero]
  -- Step 7: Goss's inductive sections s_m := α(σ̃* s_{m-1}) remain nonzero for all m.
  have hgoss_sec : ∀ (σPull : H0Next → H0Pull) (s0 : H0Next),
      Function.Injective σPull → σPull 0 = 0 → s0 ≠ 0 →
      ∀ m : ℕ, gossSection H0α σPull s0 m ≠ 0 := by
    intro σPull s0 hσ_inj hσ0 hs0 m
    induction m with
    | zero => exact hs0
    | succ m ih =>
      simp only [gossSection]
      apply hH0α_ne_zero
      intro h0
      apply ih
      exact hσ_inj (h0.trans hσ0.symm)
  exact ⟨⟨hcoker_tot, hfin_coker⟩,
    ⟨hsurj_P, fun Q hQne hQns => ⟨(hunique_Q Q hQne hQns).2.1, (hunique_Q Q hQne hQns).2.2⟩⟩,
    ⟨hdichotomy, hgoss_eq⟩,
    ⟨hαP_ne_zero, hα_not_all_zero, hH0α_ne_zero⟩,
    hgoss_sec⟩
