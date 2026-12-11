import OMAStatements.S_mo_207739

open OMA.S_mo_207739

namespace OMA.P_mo_207739

/-! ### Section 1: Basic Algebra of `AddAbGrp`, `GModule`, and `GModHom` -/

private theorem ab_neg_add {M : Type} (ab : AddAbGrp M) (a : M) :
    ab.add (ab.neg a) a = ab.zero := by
  rw [ab.add_comm, ab.add_neg]

private theorem ab_add_left_cancel {M : Type} (ab : AddAbGrp M) {a b c : M}
    (h : ab.add a b = ab.add a c) : b = c := by
  have h1 := congrArg (ab.add (ab.neg a)) h
  rw [← ab.add_assoc, ← ab.add_assoc, ab_neg_add, ab.zero_add, ab.zero_add] at h1
  exact h1

private theorem ab_neg_zero {M : Type} (ab : AddAbGrp M) :
    ab.neg ab.zero = ab.zero := by
  apply ab_add_left_cancel ab (a := ab.zero)
  rw [ab.add_neg, ab.zero_add]

private theorem ab_neg_add_dist {M : Type} (ab : AddAbGrp M) (a b : M) :
    ab.neg (ab.add a b) = ab.add (ab.neg a) (ab.neg b) := by
  apply ab_add_left_cancel ab (a := ab.add a b)
  rw [ab.add_neg]
  symm
  calc ab.add (ab.add a b) (ab.add (ab.neg a) (ab.neg b))
      = ab.add a (ab.add b (ab.add (ab.neg a) (ab.neg b))) := ab.add_assoc _ _ _
    _ = ab.add a (ab.add (ab.add b (ab.neg a)) (ab.neg b)) := by rw [← ab.add_assoc b]
    _ = ab.add a (ab.add (ab.add (ab.neg a) b) (ab.neg b)) := by rw [ab.add_comm b]
    _ = ab.add a (ab.add (ab.neg a) (ab.add b (ab.neg b))) := by rw [ab.add_assoc]
    _ = ab.add a (ab.add (ab.neg a) ab.zero) := by rw [ab.add_neg]
    _ = ab.add a (ab.neg a) := by rw [ab.add_zero]
    _ = ab.zero := ab.add_neg a

private theorem abSub_self {M : Type} (ab : AddAbGrp M) (a : M) :
    abSub ab a a = ab.zero :=
  ab.add_neg a

private theorem abSub_eq_zero_iff {M : Type} (ab : AddAbGrp M) (a b : M) :
    abSub ab a b = ab.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => ab.add x b) h
    dsimp only [abSub] at h1
    rw [ab.add_assoc, ab_neg_add, ab.add_zero, ab.zero_add] at h1
    exact h1
  · intro h; subst h; exact abSub_self ab a

private theorem abSub_add_cancel {M : Type} (ab : AddAbGrp M) (a b : M) :
    ab.add (abSub ab a b) b = a := by
  unfold abSub
  rw [ab.add_assoc, ab_neg_add, ab.add_zero]

private theorem abSub_sub_cancel {M : Type} (ab : AddAbGrp M) (a b c : M) :
    ab.add (abSub ab a b) (abSub ab b c) = abSub ab a c := by
  unfold abSub
  calc ab.add (ab.add a (ab.neg b)) (ab.add b (ab.neg c))
      = ab.add a (ab.add (ab.neg b) (ab.add b (ab.neg c))) := ab.add_assoc _ _ _
    _ = ab.add a (ab.add (ab.add (ab.neg b) b) (ab.neg c)) := by rw [← ab.add_assoc (ab.neg b)]
    _ = ab.add a (ab.add ab.zero (ab.neg c)) := by rw [ab_neg_add]
    _ = ab.add a (ab.neg c) := by rw [ab.zero_add]

private theorem nsmul_zero {M : Type} (ab : AddAbGrp M) (k : Nat) :
    nsmul ab k ab.zero = ab.zero := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [nsmul, ih, ab.zero_add]

private theorem nsmul_add {M : Type} (ab : AddAbGrp M) (k : Nat) (a b : M) :
    nsmul ab k (ab.add a b) = ab.add (nsmul ab k a) (nsmul ab k b) := by
  induction k with
  | zero => exact (ab.zero_add ab.zero).symm
  | succ n ih =>
    simp only [nsmul, ih]
    calc ab.add (ab.add a b) (ab.add (nsmul ab n a) (nsmul ab n b))
        = ab.add a (ab.add b (ab.add (nsmul ab n a) (nsmul ab n b))) := ab.add_assoc _ _ _
      _ = ab.add a (ab.add (ab.add b (nsmul ab n a)) (nsmul ab n b)) := by rw [← ab.add_assoc b]
      _ = ab.add a (ab.add (ab.add (nsmul ab n a) b) (nsmul ab n b)) := by rw [ab.add_comm b]
      _ = ab.add a (ab.add (nsmul ab n a) (ab.add b (nsmul ab n b))) := by rw [ab.add_assoc]
      _ = ab.add (ab.add a (nsmul ab n a)) (ab.add b (nsmul ab n b)) := (ab.add_assoc _ _ _).symm

private theorem nsmul_neg {M : Type} (ab : AddAbGrp M) (k : Nat) (a : M) :
    nsmul ab k (ab.neg a) = ab.neg (nsmul ab k a) := by
  apply ab_add_left_cancel ab (a := nsmul ab k a)
  rw [← nsmul_add, ab.add_neg, nsmul_zero, ab.add_neg]

private theorem nsmul_sub {M : Type} (ab : AddAbGrp M) (k : Nat) (a b : M) :
    nsmul ab k (abSub ab a b) = abSub ab (nsmul ab k a) (nsmul ab k b) := by
  unfold abSub
  rw [nsmul_add, nsmul_neg]

private theorem gmod_act_neg {G M : Type} {grp : Grp G} (mod : GModule grp M) (g : G) (a : M) :
    mod.act g (mod.ab.neg a) = mod.ab.neg (mod.act g a) := by
  apply ab_add_left_cancel mod.ab (a := mod.act g a)
  rw [← mod.act_add, mod.ab.add_neg, mod.act_zero, mod.ab.add_neg]

private theorem gmod_act_sub {G M : Type} {grp : Grp G} (mod : GModule grp M) (g : G) (a b : M) :
    mod.act g (abSub mod.ab a b) = abSub mod.ab (mod.act g a) (mod.act g b) := by
  unfold abSub
  rw [mod.act_add, gmod_act_neg]

private theorem gmod_act_nsmul {G M : Type} {grp : Grp G} (mod : GModule grp M)
    (g : G) (k : Nat) (a : M) :
    mod.act g (nsmul mod.ab k a) = nsmul mod.ab k (mod.act g a) := by
  induction k with
  | zero => exact mod.act_zero g
  | succ n ih => simp only [nsmul, mod.act_add, ih]

private theorem gmodHom_neg {G M N : Type} {grp : Grp G}
    {modM : GModule grp M} {modN : GModule grp N}
    (f : GModHom modM modN) (a : M) :
    f.toFun (modM.ab.neg a) = modN.ab.neg (f.toFun a) := by
  apply ab_add_left_cancel modN.ab (a := f.toFun a)
  rw [← f.map_add, modM.ab.add_neg, f.map_zero, modN.ab.add_neg]

private theorem gmodHom_sub {G M N : Type} {grp : Grp G}
    {modM : GModule grp M} {modN : GModule grp N}
    (f : GModHom modM modN) (a b : M) :
    f.toFun (abSub modM.ab a b) = abSub modN.ab (f.toFun a) (f.toFun b) := by
  unfold abSub
  rw [f.map_add, gmodHom_neg]

private theorem gmodHom_nsmul {G M N : Type} {grp : Grp G}
    {modM : GModule grp M} {modN : GModule grp N}
    (f : GModHom modM modN) (k : Nat) (a : M) :
    f.toFun (nsmul modM.ab k a) = nsmul modN.ab k (f.toFun a) := by
  induction k with
  | zero => exact f.map_zero
  | succ n ih => simp only [nsmul, f.map_add, ih]

/-! ### Section 2: Part 1 (General Exact Two-Layer Obstruction Theory) -/

private theorem part1_main :
    ∀ (G : Type) (grp : Grp G) (N CH H : Type) (ses : CycleSES grp N CH H),
      (∀ Γ : CH, IsQuasiInvariant ses Γ →
        ∃ c : G → N, IsCocycle ses.modN c ∧ IsConnectingCocycle ses Γ c ∧
          (∃ k : Nat, 1 ≤ k ∧ ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero) ∧
          (IsCoboundary ses.modN c ↔
            ∃ Γ' : CH, IsGInv ses.modCH Γ' ∧ ses.cl.toFun Γ' = ses.cl.toFun Γ) ∧
          (IsCoboundary ses.modN c →
            ∃ (Γ' : CH) (Δ : N), IsGInv ses.modCH Γ' ∧ InDivisibleKernel ses Δ ∧
              Γ = ses.modCH.ab.add Γ' (ses.ι.toFun Δ) ∧
              (IsGInv ses.modCH Γ ↔ IsGInv ses.modN Δ))) ∧
      (∀ Δ : N, InDivisibleKernel ses Δ →
        IsQuasiInvariant ses (ses.ι.toFun Δ) ∧
        (∀ c, IsConnectingCocycle ses (ses.ι.toFun Δ) c → IsCoboundary ses.modN c) ∧
        (IsGInv ses.modCH (ses.ι.toFun Δ) ↔ IsGInv ses.modN Δ)) ∧
      ((∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ) ↔
        (∀ Δ : N, InDivisibleKernel ses Δ → IsGInv ses.modN Δ) ∧
        (∀ Γ c, IsQuasiInvariant ses Γ → IsConnectingCocycle ses Γ c →
          IsCoboundary ses.modN c)) := by
  intro G grp N CH H ses
  have hcl_iota : ∀ a : N, ses.cl.toFun (ses.ι.toFun a) = ses.modH.ab.zero := by
    intro a
    exact (ses.exact_ker (ses.ι.toFun a)).mpr ⟨a, rfl⟩
  have hpart1a : ∀ Γ : CH, IsQuasiInvariant ses Γ →
      ∃ c : G → N, IsCocycle ses.modN c ∧ IsConnectingCocycle ses Γ c ∧
        (∃ k : Nat, 1 ≤ k ∧ ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero) ∧
        (IsCoboundary ses.modN c ↔
          ∃ Γ' : CH, IsGInv ses.modCH Γ' ∧ ses.cl.toFun Γ' = ses.cl.toFun Γ) ∧
        (IsCoboundary ses.modN c →
          ∃ (Γ' : CH) (Δ : N), IsGInv ses.modCH Γ' ∧ InDivisibleKernel ses Δ ∧
            Γ = ses.modCH.ab.add Γ' (ses.ι.toFun Δ) ∧
            (IsGInv ses.modCH Γ ↔ IsGInv ses.modN Δ)) := by
    intro Γ ⟨hcl_inv, k, hk1, hk_inv⟩
    have hex : ∀ g : G, ∃ a : N, ses.ι.toFun a = abSub ses.modCH.ab (ses.modCH.act g Γ) Γ := by
      intro g
      rw [← ses.exact_ker]
      rw [gmodHom_sub, ses.cl.map_act, hcl_inv g, abSub_self]
    let c : G → N := fun g => Classical.choose (hex g)
    have hc_conn : IsConnectingCocycle ses Γ c := fun g => Classical.choose_spec (hex g)
    have hc_coc : IsCocycle ses.modN c := by
      intro g h
      apply ses.ι_inj
      rw [hc_conn (grp.mul g h), ses.ι.map_add, ses.ι.map_act, hc_conn g, hc_conn h,
        gmod_act_sub, ← ses.modCH.act_mul, ses.modCH.ab.add_comm, abSub_sub_cancel]
    have hc_tors : ∀ g : G, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero := by
      intro g
      apply ses.ι_inj
      rw [gmodHom_nsmul, hc_conn g, nsmul_sub, ← gmod_act_nsmul, hk_inv g, abSub_self,
        ses.ι.map_zero]
    have hcob_iff : IsCoboundary ses.modN c ↔
        ∃ Γ' : CH, IsGInv ses.modCH Γ' ∧ ses.cl.toFun Γ' = ses.cl.toFun Γ := by
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨abSub ses.modCH.ab Γ (ses.ι.toFun a), ?_, ?_⟩
        · intro g
          rw [← abSub_eq_zero_iff ses.modCH.ab]
          have hsub : abSub ses.modCH.ab
              (ses.modCH.act g (abSub ses.modCH.ab Γ (ses.ι.toFun a)))
              (abSub ses.modCH.ab Γ (ses.ι.toFun a)) =
              abSub ses.modCH.ab
                (abSub ses.modCH.ab (ses.modCH.act g Γ) Γ)
                (abSub ses.modCH.ab (ses.modCH.act g (ses.ι.toFun a)) (ses.ι.toFun a)) := by
            rw [gmod_act_sub]
            unfold abSub
            rw [ab_neg_add_dist, ab_neg_add_dist]
            have hneg_neg : ∀ x : CH, ses.modCH.ab.neg (ses.modCH.ab.neg x) = x := fun x => by
              apply ab_add_left_cancel ses.modCH.ab (a := ses.modCH.ab.neg x)
              rw [ses.modCH.ab.add_neg, ab_neg_add]
            rw [hneg_neg]
            let x1 := ses.modCH.act g Γ
            let x2 := ses.modCH.ab.neg (ses.modCH.act g (ses.ι.toFun a))
            let x3 := ses.modCH.ab.neg Γ
            let x4 := ses.ι.toFun a
            calc ses.modCH.ab.add (ses.modCH.ab.add x1 x2) (ses.modCH.ab.add x3 x4)
                = ses.modCH.ab.add x1 (ses.modCH.ab.add x2 (ses.modCH.ab.add x3 x4)) :=
                    ses.modCH.ab.add_assoc _ _ _
              _ = ses.modCH.ab.add x1 (ses.modCH.ab.add (ses.modCH.ab.add x2 x3) x4) := by
                    rw [← ses.modCH.ab.add_assoc x2]
              _ = ses.modCH.ab.add x1 (ses.modCH.ab.add (ses.modCH.ab.add x3 x2) x4) := by
                    rw [ses.modCH.ab.add_comm x2 x3]
              _ = ses.modCH.ab.add x1 (ses.modCH.ab.add x3 (ses.modCH.ab.add x2 x4)) := by
                    rw [ses.modCH.ab.add_assoc x3]
              _ = ses.modCH.ab.add (ses.modCH.ab.add x1 x3) (ses.modCH.ab.add x2 x4) :=
                    (ses.modCH.ab.add_assoc _ _ _).symm
          rw [hsub, ← hc_conn g, ha g, gmodHom_sub, ses.ι.map_act, abSub_self]
        · rw [gmodHom_sub, hcl_iota a, abSub, ab_neg_zero, ses.modH.ab.add_zero]
      · rintro ⟨Γ', hΓ'_inv, hcl_eq⟩
        have hker : ses.cl.toFun (abSub ses.modCH.ab Γ Γ') = ses.modH.ab.zero := by
          rw [gmodHom_sub, hcl_eq, abSub_self]
        rcases (ses.exact_ker _).mp hker with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        intro g
        apply ses.ι_inj
        rw [hc_conn g, gmodHom_sub, ses.ι.map_act, ha, gmod_act_sub, hΓ'_inv g]
        unfold abSub
        rw [ab_neg_add_dist]
        have hneg_neg : ses.modCH.ab.neg (ses.modCH.ab.neg Γ') = Γ' := by
          apply ab_add_left_cancel ses.modCH.ab (a := ses.modCH.ab.neg Γ')
          rw [ses.modCH.ab.add_neg, ab_neg_add]
        rw [hneg_neg]
        calc ses.modCH.ab.add (ses.modCH.act g Γ) (ses.modCH.ab.neg Γ)
            = ses.modCH.ab.add (ses.modCH.ab.add (ses.modCH.act g Γ) (ses.modCH.ab.neg Γ))
                ses.modCH.ab.zero := (ses.modCH.ab.add_zero _).symm
          _ = ses.modCH.ab.add (ses.modCH.ab.add (ses.modCH.act g Γ) (ses.modCH.ab.neg Γ))
                (ses.modCH.ab.add (ses.modCH.ab.neg Γ') Γ') := by rw [ab_neg_add]
          _ = ses.modCH.ab.add (ses.modCH.act g Γ)
                (ses.modCH.ab.add (ses.modCH.ab.neg Γ)
                  (ses.modCH.ab.add (ses.modCH.ab.neg Γ') Γ')) := ses.modCH.ab.add_assoc _ _ _
          _ = ses.modCH.ab.add (ses.modCH.act g Γ)
                (ses.modCH.ab.add (ses.modCH.ab.add (ses.modCH.ab.neg Γ) (ses.modCH.ab.neg Γ')) Γ') := by
                  rw [← ses.modCH.ab.add_assoc (ses.modCH.ab.neg Γ)]
          _ = ses.modCH.ab.add (ses.modCH.act g Γ)
                (ses.modCH.ab.add (ses.modCH.ab.add (ses.modCH.ab.neg Γ') (ses.modCH.ab.neg Γ)) Γ') := by
                  rw [ses.modCH.ab.add_comm (ses.modCH.ab.neg Γ)]
          _ = ses.modCH.ab.add (ses.modCH.act g Γ)
                (ses.modCH.ab.add (ses.modCH.ab.neg Γ') (ses.modCH.ab.add (ses.modCH.ab.neg Γ) Γ')) := by
                  rw [ses.modCH.ab.add_assoc (ses.modCH.ab.neg Γ')]
          _ = ses.modCH.ab.add (ses.modCH.ab.add (ses.modCH.act g Γ) (ses.modCH.ab.neg Γ'))
                (ses.modCH.ab.add (ses.modCH.ab.neg Γ) Γ') := (ses.modCH.ab.add_assoc _ _ _).symm
    have hdecomp : IsCoboundary ses.modN c →
        ∃ (Γ' : CH) (Δ : N), IsGInv ses.modCH Γ' ∧ InDivisibleKernel ses Δ ∧
          Γ = ses.modCH.ab.add Γ' (ses.ι.toFun Δ) ∧
          (IsGInv ses.modCH Γ ↔ IsGInv ses.modN Δ) := by
      intro hcob
      rcases hcob_iff.mp hcob with ⟨Γ', hΓ'_inv, hcl_eq⟩
      have hker : ses.cl.toFun (abSub ses.modCH.ab Γ Γ') = ses.modH.ab.zero := by
        rw [gmodHom_sub, hcl_eq, abSub_self]
      rcases (ses.exact_ker _).mp hker with ⟨Δ, hΔ⟩
      have hsum : Γ = ses.modCH.ab.add Γ' (ses.ι.toFun Δ) := by
        rw [hΔ, ses.modCH.ab.add_comm, abSub_add_cancel]
      have hΔ_div : InDivisibleKernel ses Δ := by
        refine ⟨k, hk1, ?_⟩
        intro g
        apply ses.ι_inj
        rw [ses.ι.map_act, gmodHom_nsmul, hΔ, gmod_act_nsmul, gmod_act_sub,
          hΓ'_inv g, nsmul_sub, ← gmod_act_nsmul, hk_inv g, ← nsmul_sub]
      have hiff : IsGInv ses.modCH Γ ↔ IsGInv ses.modN Δ := by
        constructor
        · intro hΓ g
          apply ses.ι_inj
          rw [ses.ι.map_act]
          apply ab_add_left_cancel ses.modCH.ab (a := Γ')
          have h1 := hΓ g
          rw [hsum, ses.modCH.act_add, hΓ'_inv g] at h1
          exact h1
        · intro hΔ_inv g
          rw [hsum, ses.modCH.act_add, hΓ'_inv g, ← ses.ι.map_act, hΔ_inv g]
      exact ⟨Γ', Δ, hΓ'_inv, hΔ_div, hsum, hiff⟩
    exact ⟨c, hc_coc, hc_conn, ⟨k, hk1, hc_tors⟩, hcob_iff, hdecomp⟩
  have hpart1b : ∀ Δ : N, InDivisibleKernel ses Δ →
      IsQuasiInvariant ses (ses.ι.toFun Δ) ∧
      (∀ c, IsConnectingCocycle ses (ses.ι.toFun Δ) c → IsCoboundary ses.modN c) ∧
      (IsGInv ses.modCH (ses.ι.toFun Δ) ↔ IsGInv ses.modN Δ) := by
    intro Δ ⟨m, hm1, hm_inv⟩
    refine ⟨⟨?_, m, hm1, ?_⟩, ?_, ?_⟩
    · intro g; rw [hcl_iota Δ, ses.modH.act_zero]
    · intro g; rw [← gmodHom_nsmul, ← ses.ι.map_act, hm_inv g]
    · intro c hc
      refine ⟨Δ, ?_⟩
      intro g
      apply ses.ι_inj
      rw [hc g, gmodHom_sub, ses.ι.map_act]
    · constructor
      · intro h g; apply ses.ι_inj; rw [ses.ι.map_act]; exact h g
      · intro h g; rw [← ses.ι.map_act, h g]
  refine ⟨hpart1a, hpart1b, ?_⟩
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro Δ hΔ
      have hb := hpart1b Δ hΔ
      exact hb.2.2.mp (hall (ses.ι.toFun Δ) hb.1)
    · intro Γ c hΓ hc
      have hΓ_inv := hall Γ hΓ
      refine ⟨ses.modN.ab.zero, ?_⟩
      intro g
      apply ses.ι_inj
      rw [hc g, hΓ_inv g, abSub_self, ses.modN.act_zero, abSub_self, ses.ι.map_zero]
  · rintro ⟨hD, hH1⟩ Γ hΓ
    rcases hpart1a Γ hΓ with ⟨c, _, hc_conn, _, _, hdecomp⟩
    rcases hdecomp (hH1 Γ c hΓ hc_conn) with ⟨_, Δ, _, hΔ_div, _, hiff⟩
    exact hiff.mpr (hD Δ hΔ_div)

/-! ### Section 3: Part 2 (Torsion-Free Rigidity and Vanishing Criteria) -/

private theorem part2_main :
    ∀ (G : Type) (grp : Grp G) (N CH H : Type) (ses : CycleSES grp N CH H),
      (IsTorsionFree ses.modCH.ab →
        ∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ) ∧
      (IsTorsionFree ses.modN.ab →
        (∀ Δ : N, InDivisibleKernel ses Δ → IsGInv ses.modN Δ) ∧
        ((∀ c : G → N, IsCocycle ses.modN c →
            (∃ k : Nat, 1 ≤ k ∧ ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero) →
            IsCoboundary ses.modN c) →
          ∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ)) := by
  intro G grp N CH H ses
  refine ⟨?_, ?_⟩
  · intro htf Γ ⟨_, k, hk1, hk_inv⟩ g
    rw [← abSub_eq_zero_iff ses.modCH.ab]
    apply htf k _ hk1
    rw [nsmul_sub, ← gmod_act_nsmul, hk_inv g, abSub_self]
  · intro htfN
    have hD : ∀ Δ : N, InDivisibleKernel ses Δ → IsGInv ses.modN Δ := by
      intro Δ ⟨m, hm1, hm_inv⟩ g
      rw [← abSub_eq_zero_iff ses.modN.ab]
      apply htfN m _ hm1
      rw [nsmul_sub, ← gmod_act_nsmul, hm_inv g, abSub_self]
    refine ⟨hD, ?_⟩
    intro hH1 Γ hΓ
    have hp1 := part1_main G grp N CH H ses
    rcases hp1.1 Γ hΓ with ⟨c, hc_coc, _, hc_tors, _, hdecomp⟩
    rcases hdecomp (hH1 c hc_coc hc_tors) with ⟨_, Δ, _, hΔ_div, _, hiff⟩
    exact hiff.mpr (hD Δ hΔ_div)

/-! ### Section 4: Part 3 (Concrete Elliptic Curve `E : y² = x³ - x` over `𝔽_3 / 𝔽_9`) -/

private def allEPoint : List EPoint :=
  EPoint.inf :: allF9.flatMap (fun x =>
    allF9.filterMap (fun y =>
      if h : onElliptic x y = true then some (EPoint.aff x y h) else none))

private theorem mem_allF9_p (x : F9) : x ∈ allF9 := by
  rcases x with ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
  match r, i, hr, hi with
  | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _
  | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ => simp [allF9]

private theorem mem_allEPoint (P : EPoint) : P ∈ allEPoint := by
  cases P with
  | inf => simp [allEPoint]
  | aff x y h =>
    simp only [allEPoint, List.mem_cons, List.mem_flatMap, List.mem_filterMap]
    right
    refine ⟨x, mem_allF9_p x, y, mem_allF9_p y, ?_⟩
    rw [dif_pos h]

private theorem eAdd_assoc (P Q R : EPoint) :
    eAdd (eAdd P Q) R = eAdd P (eAdd Q R) := by
  have hall : allEPoint.all (fun a => allEPoint.all (fun b => allEPoint.all (fun c =>
      decide (eAdd (eAdd a b) c = eAdd a (eAdd b c))))) = true := by decide
  have h1 := (List.all_eq_true.mp hall) P (mem_allEPoint P)
  have h2 := (List.all_eq_true.mp h1) Q (mem_allEPoint Q)
  have h3 := (List.all_eq_true.mp h2) R (mem_allEPoint R)
  exact of_decide_eq_true h3

private theorem eAdd_comm (P Q : EPoint) : eAdd P Q = eAdd Q P := by
  have hall : allEPoint.all (fun a => allEPoint.all (fun b =>
      decide (eAdd a b = eAdd b a))) = true := by decide
  have h1 := (List.all_eq_true.mp hall) P (mem_allEPoint P)
  have h2 := (List.all_eq_true.mp h1) Q (mem_allEPoint Q)
  exact of_decide_eq_true h2

private theorem eAdd_zero (P : EPoint) : eAdd P EPoint.inf = P := by
  cases P <;> rfl

private theorem eZero_add (P : EPoint) : eAdd EPoint.inf P = P := rfl

private theorem eAdd_neg (P : EPoint) : eAdd P (eNeg P) = EPoint.inf := by
  have hall : allEPoint.all (fun a => decide (eAdd a (eNeg a) = EPoint.inf)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) P (mem_allEPoint P))

private theorem eFrob_invol (P : EPoint) : eFrob (eFrob P) = P := by
  have hall : allEPoint.all (fun a => decide (eFrob (eFrob a) = a)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) P (mem_allEPoint P))

private theorem eFrob_add (P Q : EPoint) : eFrob (eAdd P Q) = eAdd (eFrob P) (eFrob Q) := by
  have hall : allEPoint.all (fun a => allEPoint.all (fun b =>
      decide (eFrob (eAdd a b) = eAdd (eFrob a) (eFrob b)))) = true := by decide
  have h1 := (List.all_eq_true.mp hall) P (mem_allEPoint P)
  have h2 := (List.all_eq_true.mp h1) Q (mem_allEPoint Q)
  exact of_decide_eq_true h2

private def eAbGrp : AddAbGrp EPoint where
  zero := EPoint.inf
  add := eAdd
  neg := eNeg
  add_assoc := eAdd_assoc
  zero_add := eZero_add
  add_zero := eAdd_zero
  add_neg := eAdd_neg
  add_comm := eAdd_comm

private def eGMod : GModule z2Grp EPoint where
  ab := eAbGrp
  act := fun b P => if b then eFrob P else P
  act_one := fun _ => rfl
  act_mul := fun g h P => by
    cases g <;> cases h <;> simp [z2Grp, eFrob_invol]
  act_zero := fun g => by cases g <;> rfl
  act_add := fun g P Q => by cases g <;> simp [eAbGrp, eFrob_add]

private def intAbGrp : AddAbGrp Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm

private def intTrivMod : GModule z2Grp Int where
  ab := intAbGrp
  act := fun _ n => n
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_zero := fun _ => rfl
  act_add := fun _ _ _ => rfl

private def picAbGrp : AddAbGrp (EPoint × Int) where
  zero := (EPoint.inf, 0)
  add := fun p q => (eAdd p.1 q.1, p.2 + q.2)
  neg := fun p => (eNeg p.1, -p.2)
  add_assoc := fun a b c => Prod.ext (eAdd_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (eZero_add a.1) (Int.zero_add a.2)
  add_zero := fun a => Prod.ext (eAdd_zero a.1) (Int.add_zero a.2)
  add_neg := fun a => Prod.ext (eAdd_neg a.1) (Int.add_right_neg a.2)
  add_comm := fun a b => Prod.ext (eAdd_comm a.1 b.1) (Int.add_comm a.2 b.2)

private def picGMod : GModule z2Grp (EPoint × Int) where
  ab := picAbGrp
  act := fun b p => (eGMod.act b p.1, p.2)
  act_one := fun _ => rfl
  act_mul := fun g h p => Prod.ext (eGMod.act_mul g h p.1) rfl
  act_zero := fun g => Prod.ext (eGMod.act_zero g) rfl
  act_add := fun g p q => Prod.ext (eGMod.act_add g p.1 q.1) rfl

private def ellipticSES : CycleSES z2Grp EPoint (EPoint × Int) Int where
  modN := eGMod
  modCH := picGMod
  modH := intTrivMod
  ι :=
    { toFun := fun P => (P, 0)
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  cl :=
    { toFun := Prod.snd
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  ι_inj := fun _ _ h => congrArg Prod.fst h
  cl_surj := fun d => ⟨(EPoint.inf, d), rfl⟩
  exact_ker := fun ⟨P, d⟩ => by
    constructor
    · intro hd; exact ⟨P, Prod.ext rfl hd.symm⟩
    · rintro ⟨a, ha⟩; exact (congrArg Prod.snd ha).symm

private theorem part3_main :
    ∃ ses : CycleSES z2Grp EPoint (EPoint × Int) Int,
      ses.modN.ab.zero = EPoint.inf ∧
      ses.modN.ab.add = eAdd ∧
      ses.modN.ab.neg = eNeg ∧
      ses.modN.act true = eFrob ∧
      ses.ι.toFun = (fun P => (P, 0)) ∧
      ses.cl.toFun = Prod.snd ∧
      (∀ d : Int, IsGInv ses.modH d →
        ∃ Γ' : EPoint × Int, IsGInv ses.modCH Γ' ∧ ses.cl.toFun Γ' = d) ∧
      IsQuasiInvariant ses (ptP, 0) ∧
      IsGInv ses.modCH (nsmul ses.modCH.ab 2 (ptP, 0)) ∧
      nsmul ses.modCH.ab 4 (ptP, 0) = ses.modCH.ab.zero ∧
      ¬ IsGInv ses.modCH (ptP, 0) := by
  have h2P : eFrob (eAdd ptP ptP) = eAdd ptP ptP := by decide
  have h4P : eAdd ptP (eAdd ptP (eAdd ptP (eAdd ptP EPoint.inf))) = EPoint.inf := by decide
  have hne : eFrob ptP ≠ ptP := by decide
  have h2_inv : IsGInv ellipticSES.modCH (nsmul ellipticSES.modCH.ab 2 (ptP, 0)) := by
    intro g
    cases g with
    | false => rfl
    | true =>
      apply Prod.ext
      · change eFrob (eAdd ptP (eAdd ptP EPoint.inf)) = eAdd ptP (eAdd ptP EPoint.inf)
        rw [eAdd_zero]; exact h2P
      · rfl
  refine ⟨ellipticSES, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, h2_inv, ?_, ?_⟩
  · intro d _
    refine ⟨(EPoint.inf, d), ?_, rfl⟩
    intro g; cases g <;> rfl
  · refine ⟨fun _ => rfl, 2, by omega, h2_inv⟩
  · exact Prod.ext h4P rfl
  · intro hinv
    have h1 := congrArg Prod.fst (hinv true)
    exact hne h1

/-! ### Section 5: Part 4 (Concrete Pure-First-Obstruction Counterexample) -/

private def boolAbGrp : AddAbGrp Bool where
  zero := false
  add := xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

private def boolTrivMod : GModule z2Grp Bool where
  ab := boolAbGrp
  act := fun _ b => b
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_zero := fun _ => rfl
  act_add := fun _ _ _ => rfl

private def twistedAbGrp : AddAbGrp (Int × Bool) where
  zero := (0, false)
  add := fun p q => (p.1 + q.1, xor p.2 q.2)
  neg := fun p => (-p.1, p.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (boolAbGrp.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (Int.zero_add a.1) (boolAbGrp.zero_add a.2)
  add_zero := fun a => Prod.ext (Int.add_zero a.1) (boolAbGrp.add_zero a.2)
  add_neg := fun a => Prod.ext (Int.add_right_neg a.1) (boolAbGrp.add_neg a.2)
  add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (boolAbGrp.add_comm a.2 b.2)

private theorem odd_add_xor (m n : Int) :
    decide ((m + n) % 2 = 1) = xor (decide (m % 2 = 1)) (decide (n % 2 = 1)) := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm0 | hm1 <;> rcases hn with hn0 | hn1
  · have h : (m + n) % 2 = 0 := by omega
    simp [hm0, hn0, h]
  · have h : (m + n) % 2 = 1 := by omega
    simp [hm0, hn1, h]
  · have h : (m + n) % 2 = 1 := by omega
    simp [hm1, hn0, h]
  · have h : (m + n) % 2 = 0 := by omega
    simp [hm1, hn1, h]

private def twistedGMod : GModule z2Grp (Int × Bool) where
  ab := twistedAbGrp
  act := twistedAct
  act_one := fun _ => rfl
  act_mul := fun g h ⟨n, b⟩ => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · dsimp only [z2Grp, twistedAct]
      cases b <;> cases decide (n % 2 = 1) <;> rfl
  act_zero := fun g => by cases g <;> rfl
  act_add := fun g ⟨m, a⟩ ⟨n, b⟩ => by
    cases g with
    | false => rfl
    | true =>
      change (m + n, a ^^ b ^^ decide ((m + n) % 2 = 1)) =
        (m + n, a ^^ decide (m % 2 = 1) ^^ (b ^^ decide (n % 2 = 1)))
      congr 1
      rw [odd_add_xor m n]
      cases a <;> cases b <;> cases decide (m % 2 = 1) <;> cases decide (n % 2 = 1) <;> rfl

private def twistedSES : CycleSES z2Grp Bool (Int × Bool) Int where
  modN := boolTrivMod
  modCH := twistedGMod
  modH := intTrivMod
  ι :=
    { toFun := fun b => (0, b)
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_act := fun g b => by cases g <;> simp [boolTrivMod, twistedGMod, twistedAct] }
  cl :=
    { toFun := Prod.fst
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_act := fun g ⟨n, b⟩ => by cases g <;> rfl }
  ι_inj := fun _ _ h => congrArg Prod.snd h
  cl_surj := fun n => ⟨(n, false), rfl⟩
  exact_ker := fun ⟨n, b⟩ => by
    constructor
    · intro hn; exact ⟨b, Prod.ext hn.symm rfl⟩
    · rintro ⟨a, ha⟩; exact (congrArg Prod.fst ha).symm

private theorem part4_main :
    ∃ ses : CycleSES z2Grp Bool (Int × Bool) Int,
      ses.modCH.act = twistedAct ∧
      ses.ι.toFun = (fun b => (0, b)) ∧
      ses.cl.toFun = Prod.fst ∧
      (∀ Δ : Bool, InDivisibleKernel ses Δ → IsGInv ses.modN Δ) ∧
      IsQuasiInvariant ses (1, false) ∧
      IsGInv ses.modCH (nsmul ses.modCH.ab 2 (1, false)) ∧
      ¬ IsGInv ses.modCH (1, false) ∧
      ∃ c : Bool → Bool, IsCocycle ses.modN c ∧
        IsConnectingCocycle ses (1, false) c ∧ ¬ IsCoboundary ses.modN c := by
  have h2_inv : IsGInv twistedSES.modCH (nsmul twistedSES.modCH.ab 2 (1, false)) := by
    intro g; cases g <;> rfl
  refine ⟨twistedSES, rfl, rfl, rfl, ?_, ?_, h2_inv, ?_, ?_⟩
  · intro Δ _ g; rfl
  · refine ⟨fun _ => rfl, 2, by omega, h2_inv⟩
  · intro hinv
    have h1 := congrArg Prod.snd (hinv true)
    exact Bool.noConfusion h1
  · refine ⟨id, ?_, ?_, ?_⟩
    · intro g h; cases g <;> cases h <;> rfl
    · intro g; cases g <;> rfl
    · rintro ⟨a, ha⟩
      have h1 := ha true
      cases a <;> exact Bool.noConfusion h1

end OMA.P_mo_207739

theorem OMA.solution : type_of% @OMA.S_mo_207739.main :=
  ⟨OMA.P_mo_207739.part1_main,
   OMA.P_mo_207739.part2_main,
   OMA.P_mo_207739.part3_main,
   OMA.P_mo_207739.part4_main⟩
