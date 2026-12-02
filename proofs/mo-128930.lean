import OMAStatements.S_mo_128930
import Mathlib

namespace Mo128930Aux

open OMA.S_mo_128930
open scoped commutatorElement

lemma finite_of_finite_subgroups {Q : Type*} [Group Q] (hQ : Finite (Subgroup Q)) : Finite Q := by
  have hord : ∀ q : Q, IsOfFinOrder q := by
    intro q
    by_contra hinf
    have hinj_z : Function.Injective (fun z : ℤ => q ^ z) := by
      intro z1 z2 h
      by_contra hne
      have h1 : q ^ (z1 - z2) = 1 := by
        dsimp only at h
        rw [zpow_sub, h, mul_inv_cancel]
      have hne0 : (z1 - z2).natAbs ≠ 0 := by
        intro hz
        exact hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
      have hpow : q ^ (z1 - z2).natAbs = 1 := by
        rcases Int.natAbs_eq (z1 - z2) with heq | heq
        · have : q ^ ((z1 - z2).natAbs : ℤ) = 1 := by rw [← heq]; exact h1
          simpa [zpow_natCast] using this
        · have : q ^ (-((z1 - z2).natAbs : ℤ)) = 1 := by rw [← heq]; exact h1
          rw [zpow_neg, inv_eq_one, zpow_natCast] at this
          exact this
      exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨(z1 - z2).natAbs, Nat.pos_of_ne_zero hne0, hpow⟩)
    let f : ℕ → Subgroup Q := fun n => Subgroup.zpowers (q ^ (n + 1))
    have hf : Function.Injective f := by
      intro a b hab
      have h1 : q ^ (a + 1) ∈ f b := hab ▸ Subgroup.mem_zpowers _
      have h2 : q ^ (b + 1) ∈ f a := hab.symm ▸ Subgroup.mem_zpowers _
      obtain ⟨k1, hk1⟩ := h1
      obtain ⟨k2, hk2⟩ := h2
      have he1 : q ^ (((b + 1 : ℕ) : ℤ) * k1) = q ^ ((a + 1 : ℕ) : ℤ) := by
        simpa [← zpow_natCast, ← zpow_mul] using hk1
      have he2 : q ^ (((a + 1 : ℕ) : ℤ) * k2) = q ^ ((b + 1 : ℕ) : ℤ) := by
        simpa [← zpow_natCast, ← zpow_mul] using hk2
      have hd1 : ((b + 1 : ℕ) : ℤ) ∣ ((a + 1 : ℕ) : ℤ) := ⟨k1, (hinj_z he1).symm⟩
      have hd2 : ((a + 1 : ℕ) : ℤ) ∣ ((b + 1 : ℕ) : ℤ) := ⟨k2, (hinj_z he2).symm⟩
      have hn1 : b + 1 ∣ a + 1 := Int.ofNat_dvd.mp hd1
      have hn2 : a + 1 ∣ b + 1 := Int.ofNat_dvd.mp hd2
      have heq := Nat.dvd_antisymm hn1 hn2
      omega
    exact (Infinite.of_injective f hf).not_finite hQ
  have hfin_zp : ∀ q : Q, (Subgroup.zpowers q : Set Q).Finite := by
    intro q
    have hpos : 0 < orderOf q := (hord q).orderOf_pos
    have hsub : (Subgroup.zpowers q : Set Q) ⊆ Set.range (fun i : Fin (orderOf q) => q ^ i.val) := by
      rintro _ ⟨k, rfl⟩
      let r : ℕ := (k % (orderOf q : ℤ)).toNat
      have hmod_nonneg : 0 ≤ k % (orderOf q : ℤ) := Int.emod_nonneg k (by omega)
      have hmod_lt : k % (orderOf q : ℤ) < (orderOf q : ℤ) := Int.emod_lt_of_pos k (by omega)
      refine ⟨⟨r, by omega⟩, ?_⟩
      change q ^ r = q ^ k
      rw [← zpow_natCast, show (r : ℤ) = k % (orderOf q : ℤ) by omega]
      exact (zpow_eq_zpow_emod k (by rw [zpow_natCast]; exact pow_orderOf_eq_one q)).symm
    exact (Set.finite_range _).subset hsub
  have huniv : (Set.univ : Set Q) = ⋃ H ∈ { H : Subgroup Q | (H : Set Q).Finite }, (H : Set Q) := by
    ext q
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨Subgroup.zpowers q, hfin_zp q, Subgroup.mem_zpowers q⟩
  have hfin_set : (Set.univ : Set Q).Finite := by
    rw [huniv]
    exact (Set.toFinite _).biUnion fun H hH => hH
  exact Set.finite_univ_iff.mp hfin_set

def conjSub {G : Type*} [Group G] (g : G) (K : Subgroup G) : Subgroup G :=
  K.map (MulAut.conj g).toMonoidHom

lemma mem_conjSub {G : Type*} [Group G] (g x : G) (K : Subgroup G) :
    x ∈ conjSub g K ↔ g⁻¹ * x * g ∈ K := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hk
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

lemma conjSub_one {G : Type*} [Group G] (K : Subgroup G) : conjSub 1 K = K := by
  ext x; simp [mem_conjSub]

lemma conjSub_mul {G : Type*} [Group G] (g1 g2 : G) (K : Subgroup G) :
    conjSub (g1 * g2) K = conjSub g1 (conjSub g2 K) := by
  ext x; simp [mem_conjSub, mul_assoc]

lemma conjSub_supplement {G : Type*} [Group G] {M K : Subgroup G}
    (hK : IsSupplement M K) {m : G} (hm : m ∈ M) : IsSupplement M (conjSub m K) := by
  refine ⟨?_, ?_⟩
  · intro htop
    apply hK.1
    rw [eq_top_iff]
    intro g _
    have hmem : m * g * m⁻¹ ∈ conjSub m K := by rw [htop]; trivial
    rw [mem_conjSub] at hmem
    simpa [mul_assoc] using hmem
  · intro g
    obtain ⟨m1, hm1, k1, hk1, heq⟩ := hK.2 (g * m)
    refine ⟨m1 * m⁻¹, M.mul_mem hm1 (M.inv_mem hm), m * k1 * m⁻¹, ?_, ?_⟩
    · rw [mem_conjSub]
      simpa [mul_assoc] using hk1
    · calc g = (g * m) * m⁻¹ := by group
        _ = (m1 * k1) * m⁻¹ := by rw [heq]
        _ = (m1 * m⁻¹) * (m * k1 * m⁻¹) := by group

def normalizerInM {G : Type*} [Group G] (M K : Subgroup G) : Subgroup M where
  carrier := { m : M | conjSub m.1 K = K }
  one_mem' := conjSub_one K
  mul_mem' {a b} ha hb := by
    change conjSub (a.1 * b.1) K = K
    rw [conjSub_mul, hb, ha]
  inv_mem' {a} ha := by
    change conjSub a.1⁻¹ K = K
    calc conjSub a.1⁻¹ K = conjSub a.1⁻¹ (conjSub a.1 K) := by rw [ha]
      _ = conjSub (a.1⁻¹ * a.1) K := (conjSub_mul _ _ _).symm
      _ = conjSub 1 K := by simp
      _ = K := conjSub_one K

def mulSubgroup {G : Type*} [Group G] (B K : Subgroup G)
    (hnorm : ∀ b ∈ B, conjSub b K = K) : Subgroup G where
  carrier := { g : G | ∃ b ∈ B, ∃ k ∈ K, g = b * k }
  one_mem' := ⟨1, B.one_mem, 1, K.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨b1, hb1, k1, hk1, rfl⟩ ⟨b2, hb2, k2, hk2, rfl⟩
    have hconj : b2⁻¹ * k1 * b2 ∈ K := by
      have := hnorm b2 hb2
      rw [← mem_conjSub, this]
      exact hk1
    refine ⟨b1 * b2, B.mul_mem hb1 hb2, (b2⁻¹ * k1 * b2) * k2, K.mul_mem hconj hk2, ?_⟩
    group
  inv_mem' := by
    rintro _ ⟨b, hb, k, hk, rfl⟩
    have hconj : b * k⁻¹ * b⁻¹ ∈ K := by
      have := hnorm b hb
      have h1 : b * k⁻¹ * b⁻¹ ∈ conjSub b K := by
        rw [mem_conjSub]
        simpa [mul_assoc] using K.inv_mem hk
      rw [this] at h1
      exact h1
    refine ⟨b⁻¹, B.inv_mem hb, b * k⁻¹ * b⁻¹, hconj, ?_⟩
    group

lemma finite_M {G : Type*} [Group G]
    (hsupp : ∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, IsSupplement H K)
    {M : Subgroup G} (hfin : { K : Subgroup G | IsSupplement M K }.Finite) :
    Finite M := by
  let S : Set (Subgroup G) := { K : Subgroup G | IsSupplement M K }
  have : Finite S := hfin.to_subtype
  have hquot_fin : ∀ K : S, Finite (M ⧸ K.1.subgroupOf M) := by
    intro K
    let NM := normalizerInM M K.1
    have hNM_fin : Finite (M ⧸ NM) := by
      let φ : (M ⧸ NM) → S :=
        Quotient.lift (fun m : M => ⟨conjSub m.1 K.1, conjSub_supplement K.2 m.2⟩) (by
          intro a b hab
          have hmem : a⁻¹ * b ∈ NM := QuotientGroup.leftRel_apply.mp hab
          apply Subtype.ext
          change conjSub a.1 K.1 = conjSub b.1 K.1
          have h1 : conjSub (a.1⁻¹ * b.1) K.1 = K.1 := hmem
          calc conjSub a.1 K.1 = conjSub a.1 (conjSub (a.1⁻¹ * b.1) K.1) := by rw [h1]
            _ = conjSub (a.1 * (a.1⁻¹ * b.1)) K.1 := (conjSub_mul _ _ _).symm
            _ = conjSub b.1 K.1 := by simp [mul_assoc])
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Quotient.exists_rep x
        obtain ⟨b, rfl⟩ := Quotient.exists_rep y
        rw [QuotientGroup.eq]
        change conjSub (a.1⁻¹ * b.1) K.1 = K.1
        have heq : conjSub a.1 K.1 = conjSub b.1 K.1 := congrArg Subtype.val hxy
        calc conjSub (a.1⁻¹ * b.1) K.1 = conjSub a.1⁻¹ (conjSub b.1 K.1) := conjSub_mul _ _ _
          _ = conjSub a.1⁻¹ (conjSub a.1 K.1) := by rw [heq]
          _ = conjSub (a.1⁻¹ * a.1) K.1 := (conjSub_mul _ _ _).symm
          _ = K.1 := by simp [conjSub_one]
      exact Finite.of_injective φ hφ_inj
    let MK : Subgroup NM := (K.1.subgroupOf M).subgroupOf NM
    have hMK_norm : MK.Normal := by
      constructor
      intro x hx g
      change (g.1.1 * x.1.1 * g.1.1⁻¹) ∈ K.1
      have hgx : g.1.1 * x.1.1 * g.1.1⁻¹ ∈ conjSub g.1.1 K.1 := by
        rw [mem_conjSub]
        have hxK : x.1.1 ∈ K.1 := hx
        simpa [mul_assoc] using hxK
      have hg : conjSub g.1.1 K.1 = K.1 := g.2
      rwa [hg] at hgx
    have hQ_sub_fin : Finite (Subgroup (NM ⧸ MK)) := by
      let ψ : { Q : Subgroup (NM ⧸ MK) // Q ≠ ⊤ } → S := fun Q =>
        let Bnm : Subgroup NM := Q.1.comap (QuotientGroup.mk' MK)
        let B : Subgroup G := (Bnm.map NM.subtype).map M.subtype
        have hBnorm : ∀ b ∈ B, conjSub b K.1 = K.1 := by
          rintro _ ⟨m, ⟨n, _, rfl⟩, rfl⟩
          exact n.2
        let BK : Subgroup G := mulSubgroup B K.1 hBnorm
        have hBK_inter : BK ⊓ M = B := by
          ext x
          constructor
          · rintro ⟨⟨b, hb, k, hk, rfl⟩, hxm⟩
            have hbM : b ∈ M := by
              rcases hb with ⟨m, _, rfl⟩
              exact m.2
            have hkM : k ∈ M := by
              have : b⁻¹ * (b * k) ∈ M := M.mul_mem (M.inv_mem hbM) hxm
              simpa [mul_assoc] using this
            have hkNM : (⟨k, hkM⟩ : M) ∈ NM := by
              change conjSub k K.1 = K.1
              ext y; rw [mem_conjSub]
              constructor
              · intro hy
                have : k * (k⁻¹ * y * k) * k⁻¹ ∈ K.1 := K.1.mul_mem (K.1.mul_mem hk hy) (K.1.inv_mem hk)
                simpa [mul_assoc] using this
              · intro hy
                exact K.1.mul_mem (K.1.mul_mem (K.1.inv_mem hk) hy) hk
            have hkMK : (⟨⟨k, hkM⟩, hkNM⟩ : NM) ∈ MK := hk
            have hkB : k ∈ B := by
              refine ⟨⟨k, hkM⟩, ⟨⟨⟨k, hkM⟩, hkNM⟩, ?_, rfl⟩, rfl⟩
              show QuotientGroup.mk' MK ⟨⟨k, hkM⟩, hkNM⟩ ∈ Q.1
              have hq1 : QuotientGroup.mk' MK ⟨⟨k, hkM⟩, hkNM⟩ = 1 :=
                (QuotientGroup.eq_one_iff _).mpr hkMK
              rw [hq1]
              exact Q.1.one_mem
            exact B.mul_mem hb hkB
          · intro hx
            refine ⟨⟨x, hx, 1, K.1.one_mem, by simp⟩, ?_⟩
            rcases hx with ⟨m, _, rfl⟩
            exact m.2
        have hBK_supp : IsSupplement M BK := by
          refine ⟨?_, ?_⟩
          · intro htop
            apply Q.2
            rw [eq_top_iff]
            intro q _
            obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective MK q
            have hnM : n.1.1 ∈ BK ⊓ M := ⟨by rw [htop]; trivial, n.1.2⟩
            rw [hBK_inter] at hnM
            rcases hnM with ⟨m, ⟨n', hn', rfl⟩, heq⟩
            have hn_eq : n' = n := by
              apply Subtype.ext
              apply Subtype.ext
              exact heq
            rw [← hn_eq]
            exact hn'
          · intro g
            obtain ⟨m, hm, k, hk, rfl⟩ := K.2.2 g
            exact ⟨m, hm, k, ⟨1, B.one_mem, k, hk, by simp⟩, rfl⟩
        ⟨BK, hBK_supp⟩
      have hψ_inj : Function.Injective ψ := by
        intro Q1 Q2 hQ
        have hBK : (ψ Q1).1 = (ψ Q2).1 := congrArg Subtype.val hQ
        have hB_eq : ∀ Q : { Q : Subgroup (NM ⧸ MK) // Q ≠ ⊤ },
            (ψ Q).1 ⊓ M = ((Q.1.comap (QuotientGroup.mk' MK)).map NM.subtype).map M.subtype := by
          intro Q
          dsimp only [ψ]
          ext x
          constructor
          · rintro ⟨⟨b, hb, k, hk, rfl⟩, hxm⟩
            have hbM : b ∈ M := by rcases hb with ⟨m, _, rfl⟩; exact m.2
            have hkM : k ∈ M := by
              have : b⁻¹ * (b * k) ∈ M := M.mul_mem (M.inv_mem hbM) hxm
              simpa [mul_assoc] using this
            have hkNM : (⟨k, hkM⟩ : M) ∈ NM := by
              change conjSub k K.1 = K.1
              ext y; rw [mem_conjSub]
              constructor
              · intro hy
                have : k * (k⁻¹ * y * k) * k⁻¹ ∈ K.1 := K.1.mul_mem (K.1.mul_mem hk hy) (K.1.inv_mem hk)
                simpa [mul_assoc] using this
              · intro hy
                exact K.1.mul_mem (K.1.mul_mem (K.1.inv_mem hk) hy) hk
            have hkB : k ∈ ((Q.1.comap (QuotientGroup.mk' MK)).map NM.subtype).map M.subtype := by
              refine ⟨⟨k, hkM⟩, ⟨⟨⟨k, hkM⟩, hkNM⟩, ?_, rfl⟩, rfl⟩
              show QuotientGroup.mk' MK ⟨⟨k, hkM⟩, hkNM⟩ ∈ Q.1
              have hq1 : QuotientGroup.mk' MK ⟨⟨k, hkM⟩, hkNM⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hk
              rw [hq1]
              exact Q.1.one_mem
            exact Subgroup.mul_mem _ hb hkB
          · intro hx
            refine ⟨⟨x, hx, 1, K.1.one_mem, by simp⟩, ?_⟩
            rcases hx with ⟨m, _, rfl⟩
            exact m.2
        have hmap_eq : ((Q1.1.comap (QuotientGroup.mk' MK)).map NM.subtype).map M.subtype =
            ((Q2.1.comap (QuotientGroup.mk' MK)).map NM.subtype).map M.subtype := by
          rw [← hB_eq Q1, ← hB_eq Q2, hBK]
        apply Subtype.ext
        ext q
        obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective MK q
        have hiff : n.1.1 ∈ ((Q1.1.comap (QuotientGroup.mk' MK)).map NM.subtype).map M.subtype ↔
            n.1.1 ∈ ((Q2.1.comap (QuotientGroup.mk' MK)).map NM.subtype).map M.subtype := by
          rw [hmap_eq]
        have hmem_iff : ∀ Q : Subgroup (NM ⧸ MK),
            n.1.1 ∈ ((Q.comap (QuotientGroup.mk' MK)).map NM.subtype).map M.subtype ↔
            QuotientGroup.mk' MK n ∈ Q := by
          intro Q
          constructor
          · rintro ⟨m, ⟨n', hn', rfl⟩, heq⟩
            have : n' = n := Subtype.ext (Subtype.ext heq)
            rwa [← this]
          · intro hn
            exact ⟨n.1, ⟨n, hn, rfl⟩, rfl⟩
        rw [hmem_iff Q1.1, hmem_iff Q2.1] at hiff
        exact hiff
      have hfin_ne_top : Finite { Q : Subgroup (NM ⧸ MK) // Q ≠ ⊤ } :=
        Finite.of_injective ψ hψ_inj
      let f : Option { Q : Subgroup (NM ⧸ MK) // Q ≠ ⊤ } → Subgroup (NM ⧸ MK) :=
        fun o => match o with | none => ⊤ | some Q => Q.1
      have hf : Function.Surjective f := by
        intro Q
        by_cases h : Q = ⊤
        · exact ⟨none, h.symm⟩
        · exact ⟨some ⟨Q, h⟩, rfl⟩
      exact Finite.of_surjective f hf
    have hNM_MK_fin : Finite (NM ⧸ MK) := finite_of_finite_subgroups hQ_sub_fin
    have : Finite (M ⧸ NM) := hNM_fin
    let g : (M ⧸ NM) × (NM ⧸ MK) → (M ⧸ K.1.subgroupOf M) :=
      fun p => QuotientGroup.mk (p.1.out * (p.2.out : NM).1)
    have hg : Function.Surjective g := by
      intro q
      obtain ⟨m, rfl⟩ := Quotient.exists_rep q
      let a : M ⧸ NM := QuotientGroup.mk m
      have ha : a.out⁻¹ * m ∈ NM := by
        have hrel : (QuotientGroup.leftRel NM) a.out m := by
          exact Quotient.exact (Quotient.out_eq a)
        exact QuotientGroup.leftRel_apply.mp hrel
      let n : NM := ⟨a.out⁻¹ * m, ha⟩
      let b : NM ⧸ MK := QuotientGroup.mk n
      have hb : b.out⁻¹ * n ∈ MK := by
        have hrel : (QuotientGroup.leftRel MK) b.out n := by
          exact Quotient.exact (Quotient.out_eq b)
        exact QuotientGroup.leftRel_apply.mp hrel
      refine ⟨(a, b), ?_⟩
      change QuotientGroup.mk (a.out * b.out.1) = QuotientGroup.mk m
      rw [QuotientGroup.eq]
      have hmem : (a.out * b.out.1)⁻¹ * m = (b.out⁻¹ * n).1 := by
        apply Subtype.ext
        simp [n, mul_assoc]
      rw [hmem]
      exact hb
    exact Finite.of_surjective g hg
  have hinter : M ⊓ (⨅ K ∈ S, K) = ⊥ := by
    by_contra hne
    obtain ⟨K, hK⟩ := hsupp (M ⊓ (⨅ K ∈ S, K)) hne
    have hKM : IsSupplement M K := by
      refine ⟨hK.1, fun g => ?_⟩
      obtain ⟨h, hh, k, hk, rfl⟩ := hK.2 g
      exact ⟨h, hh.1, k, hk, rfl⟩
    have hle : M ⊓ (⨅ K ∈ S, K) ≤ K := by
      intro x hx
      have hx2 : x ∈ ⨅ K ∈ S, K := hx.2
      rw [Subgroup.mem_iInf] at hx2
      have hx3 := hx2 K
      rw [Subgroup.mem_iInf] at hx3
      exact hx3 hKM
    apply hK.1
    rw [eq_top_iff]
    intro g _
    obtain ⟨h, hh, k, hk, rfl⟩ := hK.2 g
    exact K.mul_mem (hle hh) hk
  let emb : M → (∀ K : S, M ⧸ K.1.subgroupOf M) := fun m K => QuotientGroup.mk m
  have hemb : Function.Injective emb := by
    intro m1 m2 h
    have hmem : m1.1⁻¹ * m2.1 ∈ M ⊓ (⨅ K ∈ S, K) := by
      refine ⟨M.mul_mem (M.inv_mem m1.2) m2.2, ?_⟩
      show m1.1⁻¹ * m2.1 ∈ ⨅ K ∈ S, K
      rw [Subgroup.mem_iInf]
      intro K
      rw [Subgroup.mem_iInf]
      intro hKS
      have hq := congrFun h ⟨K, hKS⟩
      have hrel := QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
      exact hrel
    rw [hinter, Subgroup.mem_bot] at hmem
    apply Subtype.ext
    exact inv_mul_eq_one.mp hmem
  have : ∀ K : S, Finite (M ⧸ K.1.subgroupOf M) := hquot_fin
  exact Finite.of_injective emb hemb

lemma finite_fg_commGroup_of_divisible {B : Type*} [Group B]
    (hcomm : ∀ a b : B, a * b = b * a)
    (hfg : (⊤ : Subgroup B).FG) (r : ℕ) (hr : 2 ≤ r)
    (hdiv : ∀ b : B, ∃ c : B, c ^ r = b) : Finite B := by
  classical
  let _ : CommGroup B := { ‹Group B› with mul_comm := hcomm }
  let A := Additive B
  have hfgA : (⊤ : Submodule ℤ A).FG := by
    obtain ⟨s, hs⟩ := hfg
    refine ⟨s.image Additive.ofMul, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hmem : ∀ y : B, y ∈ Subgroup.closure (s : Set B) →
        Additive.ofMul y ∈ Submodule.span ℤ ((s.image Additive.ofMul : Finset A) : Set A) := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem z hz =>
        apply Submodule.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
      | one => exact Submodule.zero_mem _
      | mul z w _ _ ihz ihw => exact Submodule.add_mem _ ihz ihw
      | inv z _ ihz => exact Submodule.neg_mem _ ihz
    exact hmem (Additive.toMul x) (by rw [hs]; trivial)
  let I : Ideal ℤ := Ideal.span {(r : ℤ)}
  have hle : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨c, hc⟩ := hdiv (Additive.toMul x)
    have hsmul : (r : ℤ) • Additive.ofMul c = x := by
      change Additive.ofMul (c ^ (r : ℤ)) = x
      rw [zpow_natCast, hc]
      rfl
    rw [← hsmul]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  obtain ⟨k, hkI, hk0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I (⊤ : Submodule ℤ A) hfgA hle
  have hk_dvd : (r : ℤ) ∣ k - 1 := Ideal.mem_span_singleton.mp hkI
  have hk_ne_zero : k ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at hk_dvd
    have hd1 : (r : ℤ) ∣ 1 := by simpa using dvd_neg.mp hk_dvd
    have : r ∣ 1 := Int.ofNat_dvd.mp hd1
    have := Nat.le_of_dvd (by decide) this
    omega
  let m : ℕ := k.natAbs
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk_ne_zero)
  have hexp : ∀ b : B, b ^ m = 1 := by
    intro b
    have h0 : k • Additive.ofMul b = 0 := hk0 (Additive.ofMul b) Submodule.mem_top
    have hz : b ^ k = 1 := h0
    rcases Int.natAbs_eq k with heq | heq
    · have : b ^ (m : ℤ) = 1 := by rw [← heq]; exact hz
      simpa [zpow_natCast] using this
    · have : b ^ (-(m : ℤ)) = 1 := by rw [← heq]; exact hz
      rw [zpow_neg, inv_eq_one, zpow_natCast] at this
      exact this
  obtain ⟨s, hs⟩ := hfg
  let φ : (s → Fin m) → B := fun f => ∏ x : s, x.1 ^ (f x).val
  have hφ : Function.Surjective φ := by
    have hmem_range : ∀ b : B, b ∈ Subgroup.closure (s : Set B) → b ∈ Set.range φ := by
      intro b hb
      induction hb using Subgroup.closure_induction with
      | mem y hy =>
        refine ⟨fun x => if x.1 = y then (⟨1 % m, Nat.mod_lt 1 hm_pos⟩ : Fin m) else (⟨0, hm_pos⟩ : Fin m), ?_⟩
        dsimp only [φ]
        rw [Finset.prod_eq_single ⟨y, hy⟩]
        · dsimp only; rw [if_pos rfl]
          by_cases hm1 : m = 1
          · have h1 := hexp y
            rw [hm1, pow_one] at h1
            simp [h1]
          · have hlt : 1 < m := by omega
            simp [Nat.mod_eq_of_lt hlt]
        · intro x _ hxne
          have : x.1 ≠ y := fun h => hxne (Subtype.ext h)
          simp [this]
        · intro h
          exact absurd (Finset.mem_univ (⟨y, hy⟩ : s)) h
      | one =>
        refine ⟨fun _ => (⟨0, hm_pos⟩ : Fin m), ?_⟩
        simp [φ]
      | mul y z _ _ ihy ihz =>
        obtain ⟨fy, rfl⟩ := ihy
        obtain ⟨fz, rfl⟩ := ihz
        refine ⟨fun x => (⟨((fy x).val + (fz x).val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m), ?_⟩
        dsimp only [φ]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro x _
        rw [← pow_add]
        have hdiv := (Nat.div_add_mod ((fy x).val + (fz x).val) m).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hexp x.1, one_pow, one_mul]
      | inv y _ ihy =>
        obtain ⟨fy, rfl⟩ := ihy
        refine ⟨fun x => (⟨(m - (fy x).val % m) % m, Nat.mod_lt _ hm_pos⟩ : Fin m), ?_⟩
        dsimp only [φ]
        rw [← Finset.prod_inv_distrib]
        apply Finset.prod_congr rfl
        intro x _
        have hmod : (fy x).val % m = (fy x).val := Nat.mod_eq_of_lt (fy x).2
        rw [hmod]
        have hsum : (fy x).val + (m - (fy x).val) % m = m * (((fy x).val + (m - (fy x).val) % m) / m) := by
          have h1 : (fy x).val + (m - (fy x).val) = m := Nat.add_sub_of_le (le_of_lt (fy x).2)
          by_cases h0 : (fy x).val = 0
          · simp [h0]
          · have hlt : m - (fy x).val < m := by omega
            rw [Nat.mod_eq_of_lt hlt, h1, Nat.div_self hm_pos, mul_one]
        apply eq_inv_of_mul_eq_one_left
        rw [mul_comm, ← pow_add, hsum, pow_mul, hexp x.1, one_pow]
    intro b
    exact hmem_range b (by rw [hs]; trivial)
  exact Finite.of_surjective φ hφ

lemma finite_of_solvable_of_finite_maximal :
    ∀ n : ℕ, ∀ (G : Type) [Group G], derivedSeries G n = ⊥ →
      ∀ M : Subgroup G, IsCoatom M → Finite M → Finite G := by
  intro n
  induction n with
  | zero =>
    intro G _ h0 _ _ _
    have htop : (⊤ : Subgroup G) = ⊥ := h0
    have : Subsingleton G := ⟨fun a b => by
      have ha : a ∈ (⊥ : Subgroup G) := by rw [← htop]; trivial
      have hb : b ∈ (⊥ : Subgroup G) := by rw [← htop]; trivial
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]⟩
    infer_instance
  | succ n ih =>
    intro G _ hn M hM hMfin
    let A : Subgroup G := derivedSeries G n
    have hAnorm : A.Normal := derivedSeries_normal G n
    have hAcomm : ∀ a b : A, a * b = b * a := by
      intro a b
      have hcomm : ⁅a.1, b.1⁆ ∈ derivedSeries G (n + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator a.2 b.2
      rw [hn, Subgroup.mem_bot] at hcomm
      apply Subtype.ext
      rw [commutatorElement_def] at hcomm
      have h1 := congrArg (· * (b.1 * a.1)) hcomm
      simpa [mul_assoc] using h1
    by_cases hAM : A ≤ M
    · have hAfin : Finite A := by
        let f : A → M := fun a => ⟨a.1, hAM a.2⟩
        exact Finite.of_injective f fun a1 a2 h => Subtype.ext (congrArg (Subtype.val : M → G) h)
      let Q := G ⧸ A
      let MQ : Subgroup Q := M.map (QuotientGroup.mk' A)
      have hMQ_coatom : IsCoatom MQ := by
        refine ⟨?_, ?_⟩
        · intro htop
          apply hM.1
          rw [eq_top_iff]
          intro g _
          have hmem : QuotientGroup.mk' A g ∈ MQ := by rw [htop]; trivial
          obtain ⟨m, hm, heq⟩ := hmem
          have hdiff : m⁻¹ * g ∈ A := (QuotientGroup.eq).mp heq
          have : m * (m⁻¹ * g) ∈ M := M.mul_mem hm (hAM hdiff)
          simpa [mul_assoc] using this
        · intro K hK
          let K' : Subgroup G := K.comap (QuotientGroup.mk' A)
          have hMK' : M < K' := by
            refine lt_of_le_of_ne ?_ ?_
            · intro m hm
              exact hK.le ⟨m, hm, rfl⟩
            · intro heq
              apply hK.ne
              ext q
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
              constructor
              · intro hq
                exact hK.le hq
              · intro hq
                have hg : g ∈ K' := hq
                rw [← heq] at hg
                exact ⟨g, hg, rfl⟩
          have hK'top : K' = ⊤ := hM.2 K' hMK'
          rw [eq_top_iff]
          intro q _
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
          have : g ∈ K' := by rw [hK'top]; trivial
          exact this
      have hMQ_fin : Finite MQ := by
        let f : M → MQ := fun m => ⟨QuotientGroup.mk' A m.1, ⟨m.1, m.2, rfl⟩⟩
        refine Finite.of_surjective f ?_
        rintro ⟨q, m, hm, rfl⟩
        exact ⟨⟨m, hm⟩, rfl⟩
      have hQ_ds : derivedSeries Q n = ⊥ := by
        have hle_map : ∀ k : ℕ, derivedSeries Q k ≤ (derivedSeries G k).map (QuotientGroup.mk' A) := by
          intro k
          induction k with
          | zero =>
            intro q _
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
            exact ⟨g, trivial, rfl⟩
          | succ k ihk =>
            rw [derivedSeries_succ, derivedSeries_succ]
            refine le_trans (Subgroup.commutator_mono ihk ihk) ?_
            rw [Subgroup.commutator_le]
            rintro _ ⟨g1, hg1, rfl⟩ _ ⟨g2, hg2, rfl⟩
            refine ⟨⁅g1, g2⁆, Subgroup.commutator_mem_commutator hg1 hg2, ?_⟩
            simp [commutatorElement_def]
        rw [eq_bot_iff]
        intro q hq
        obtain ⟨a, ha, rfl⟩ := hle_map n hq
        rw [Subgroup.mem_bot]
        exact (QuotientGroup.eq_one_iff a).mpr ha
      have hQfin : Finite Q := ih Q hQ_ds MQ hMQ_coatom hMQ_fin
      let f : Q × A → G := fun p => p.1.out * p.2.1
      have hf : Function.Surjective f := by
        intro g
        let q : Q := QuotientGroup.mk g
        have hmem : q.out⁻¹ * g ∈ A := QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q))
        refine ⟨(q, ⟨q.out⁻¹ * g, hmem⟩), ?_⟩
        simp [f]
      exact Finite.of_surjective f hf
    · have : CommGroup A := { (inferInstance : Group A) with mul_comm := hAcomm }
      obtain ⟨x, hxA, hxM⟩ : ∃ x ∈ A, x ∉ M := by
        by_contra h
        push Not at h
        exact hAM h
      let genSet : Set G := Set.range (fun m : M => m.1 * x * m.1⁻¹)
      let B : Subgroup G := Subgroup.closure genSet
      have hBA : B ≤ A := by
        rw [Subgroup.closure_le]
        rintro _ ⟨m, rfl⟩
        exact hAnorm.conj_mem x hxA m.1
      have hBfg : B.FG := by
        have hfin_gen : genSet.Finite := Set.finite_range _
        exact ⟨hfin_gen.toFinset, by simp [B]⟩
      have hBnorm : ∀ m ∈ M, conjSub m B = B := by
        intro m hm
        have hle_conj : ∀ m' ∈ M, conjSub m' B ≤ B := by
          intro m' hm'
          rintro _ ⟨b, hb, rfl⟩
          change m' * b * m'⁻¹ ∈ B
          induction hb using Subgroup.closure_induction with
          | mem y hy =>
            rcases hy with ⟨m1, rfl⟩
            apply Subgroup.subset_closure
            refine ⟨⟨m' * m1.1, M.mul_mem hm' m1.2⟩, ?_⟩
            simp [mul_assoc]
          | one => simp [B.one_mem]
          | mul a b _ _ iha ihb =>
            have : m' * (a * b) * m'⁻¹ = (m' * a * m'⁻¹) * (m' * b * m'⁻¹) := by group
            rw [this]
            exact B.mul_mem iha ihb
          | inv a _ iha =>
            have : m' * a⁻¹ * m'⁻¹ = (m' * a * m'⁻¹)⁻¹ := by group
            rw [this]
            exact B.inv_mem iha
        apply le_antisymm (hle_conj m hm)
        intro b hb
        have h1 : m⁻¹ * b * m ∈ B := by
          have := hle_conj m⁻¹ (M.inv_mem hm) ⟨b, hb, rfl⟩
          simpa [MulAut.conj_apply, mul_assoc] using this
        rw [mem_conjSub]
        exact h1
      have hMB : ∀ g : G, ∃ m ∈ M, ∃ b ∈ B, g = m * b := by
        let MB := mulSubgroup M B (fun m hm => hBnorm m hm)
        have hlt : M < MB := by
          refine lt_of_le_of_ne ?_ ?_
          · intro m hm; exact ⟨m, hm, 1, B.one_mem, by simp⟩
          · intro heq
            have hxB : x ∈ B := Subgroup.subset_closure ⟨1, by simp⟩
            have hxMB : x ∈ MB := ⟨1, M.one_mem, x, hxB, by simp⟩
            rw [← heq] at hxMB
            exact hxM hxMB
        have htop : MB = ⊤ := hM.2 MB hlt
        intro g
        have : g ∈ MB := by rw [htop]; trivial
        exact this
      have hBcomm : ∀ a b : B, a * b = b * a := fun a b => by
        apply Subtype.ext
        exact congrArg (Subtype.val : A → G) (hAcomm ⟨a.1, hBA a.2⟩ ⟨b.1, hBA b.2⟩)
      obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (Nat.card M + 2)
      obtain ⟨q, hq_gt, hq_prime⟩ := Nat.exists_infinite_primes (p + 1)
      let powSub : ℕ → Subgroup G := fun k =>
        { carrier := { g : G | ∃ b ∈ B, g = b ^ k }
          one_mem' := ⟨1, B.one_mem, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨b1, hb1, rfl⟩ ⟨b2, hb2, rfl⟩
            refine ⟨b1 * b2, B.mul_mem hb1 hb2, ?_⟩
            have hcomm : b1 * b2 = b2 * b1 :=
              congrArg Subtype.val (hAcomm ⟨b1, hBA hb1⟩ ⟨b2, hBA hb2⟩)
            exact (Commute.mul_pow hcomm k).symm
          inv_mem' := by
            rintro _ ⟨b, hb, rfl⟩
            exact ⟨b⁻¹, B.inv_mem hb, by simp [inv_pow]⟩ }
      have hpow_norm : ∀ k : ℕ, ∀ m ∈ M, conjSub m (powSub k) = powSub k := by
        intro k m hm
        ext g
        rw [mem_conjSub]
        constructor
        · rintro ⟨b, hb, heq⟩
          have hmb : m * b * m⁻¹ ∈ B := by
            have h1 : m * b * m⁻¹ ∈ conjSub m B := by
              rw [mem_conjSub]; simpa [mul_assoc] using hb
            rwa [hBnorm m hm] at h1
          refine ⟨m * b * m⁻¹, hmb, ?_⟩
          rw [conj_pow]
          have : g = m * (m⁻¹ * g * m) * m⁻¹ := by group
          rw [this, heq]
        · rintro ⟨b, hb, rfl⟩
          have hmb : m⁻¹ * b * m ∈ B := by
            have h1 : m⁻¹ * b * m ∈ conjSub m⁻¹ B := by
              rw [mem_conjSub]; simpa [mul_assoc] using hb
            rwa [hBnorm m⁻¹ (M.inv_mem hm)] at h1
          refine ⟨m⁻¹ * b * m, hmb, ?_⟩
          have : m⁻¹ * b ^ k * m = (m⁻¹ * b * m) ^ k := by
            simpa [mul_assoc] using (conj_pow (a := m⁻¹) (b := b) (i := k)).symm
          exact this
      have hnot_both : ¬ (powSub p ≤ M ∧ powSub q ≤ M) := by
        rintro ⟨hpM, hqM⟩
        have hcop : Nat.Coprime p q := (hp_prime.coprime_iff_not_dvd).mpr (by
          intro hdvd
          have := (hq_prime.dvd_iff_eq hp_prime.ne_one).mp hdvd
          omega)
        obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (p : ℤ) * u + (q : ℤ) * v = 1 :=
          ⟨Nat.gcdA p q, Nat.gcdB p q, by
            have h := Nat.gcd_eq_gcd_ab p q
            rw [hcop.gcd_eq_one] at h
            simpa using h.symm⟩
        have hxB : x ∈ B := Subgroup.subset_closure ⟨1, by simp⟩
        have hxp : x ^ p ∈ M := hpM ⟨x, hxB, rfl⟩
        have hxq : x ^ q ∈ M := hqM ⟨x, hxB, rfl⟩
        have hxM' : x ∈ M := by
          have : (x ^ p) ^ u * (x ^ q) ^ v = x := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, huv, zpow_one]
          rw [← this]
          exact M.mul_mem (M.zpow_mem hxp u) (M.zpow_mem hxq v)
        exact hxM hxM'
      have hex_r : ∃ r : ℕ, Nat.Prime r ∧ Nat.card M < r ∧ ¬ powSub r ≤ M := by
        by_cases hp : powSub p ≤ M
        · exact ⟨q, hq_prime, by omega, fun hq => hnot_both ⟨hp, hq⟩⟩
        · exact ⟨p, hp_prime, by omega, hp⟩
      obtain ⟨r, hr_prime, hr_gt, hr_not_le⟩ := hex_r
      have hMr : ∀ g : G, ∃ m ∈ M, ∃ c ∈ powSub r, g = m * c := by
        let Mr := mulSubgroup M (powSub r) (hpow_norm r)
        have hlt : M < Mr := by
          refine lt_of_le_of_ne ?_ ?_
          · intro m hm; exact ⟨m, hm, 1, (powSub r).one_mem, by simp⟩
          · intro heq
            apply hr_not_le
            intro c hc
            have : c ∈ Mr := ⟨1, M.one_mem, c, hc, by simp⟩
            rwa [← heq] at this
        have htop : Mr = ⊤ := hM.2 Mr hlt
        intro g
        have : g ∈ Mr := by rw [htop]; trivial
        exact this
      let Br : Subgroup B := (powSub r).subgroupOf B
      have hBr_norm : Br.Normal := by
        constructor
        intro a ha g
        have heq : g * a * g⁻¹ = a := by
          rw [hBcomm g a, mul_assoc, mul_inv_cancel, mul_one]
        rwa [heq]
      have hQ_card_le : Nat.card (B ⧸ Br) ≤ Nat.card M := by
        let f : (B ⊓ M : Subgroup G) → (B ⧸ Br) := fun x => QuotientGroup.mk ⟨x.1, x.2.1⟩
        have hf : Function.Surjective f := by
          intro q
          obtain ⟨b, rfl⟩ := Quotient.exists_rep q
          obtain ⟨m, hm, c, hc, heq⟩ := hMr b.1
          have hcB : c ∈ B := by rcases hc with ⟨b0, hb0, rfl⟩; exact B.pow_mem hb0 r
          have hmB : m ∈ B := by
            have : b.1 * c⁻¹ ∈ B := B.mul_mem b.2 (B.inv_mem hcB)
            rw [heq] at this
            simpa [mul_assoc] using this
          refine ⟨⟨m, hmB, hm⟩, ?_⟩
          change QuotientGroup.mk ⟨m, hmB⟩ = QuotientGroup.mk b
          rw [QuotientGroup.eq]
          change m⁻¹ * b.1 ∈ powSub r
          rw [heq]
          simpa [mul_assoc] using hc
        have hBM_inj : Function.Injective (fun x : (B ⊓ M : Subgroup G) => (⟨x.1, x.2.2⟩ : M)) := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ h
          simp only [Subtype.mk.injEq] at h
          exact Subtype.ext h
        have hBM_fin : Finite (B ⊓ M : Subgroup G) := Finite.of_injective _ hBM_inj
        have h1 : Nat.card (B ⧸ Br) ≤ Nat.card (B ⊓ M : Subgroup G) :=
          Nat.card_le_card_of_surjective f hf
        have h2 : Nat.card (B ⊓ M : Subgroup G) ≤ Nat.card M :=
          Nat.card_le_card_of_injective _ hBM_inj
        exact h1.trans h2
      have hdiv : ∀ b : B, ∃ c : B, c ^ r = b := by
        intro b
        have hQfin : Finite (B ⧸ Br) := by
          let f : (B ⊓ M : Subgroup G) → (B ⧸ Br) := fun x => QuotientGroup.mk ⟨x.1, x.2.1⟩
          have hBM_fin : Finite (B ⊓ M : Subgroup G) :=
            Finite.of_injective (fun x : (B ⊓ M : Subgroup G) => (⟨x.1, x.2.2⟩ : M)) (by
              rintro ⟨a, ha⟩ ⟨b, hb⟩ h
              simp only [Subtype.mk.injEq] at h
              exact Subtype.ext h)
          refine Finite.of_surjective f ?_
          intro q
          obtain ⟨b0, rfl⟩ := Quotient.exists_rep q
          obtain ⟨m, hm, c, hc, heq⟩ := hMr b0.1
          have hcB : c ∈ B := by rcases hc with ⟨b1, hb1, rfl⟩; exact B.pow_mem hb1 r
          have hmB : m ∈ B := by
            have : b0.1 * c⁻¹ ∈ B := B.mul_mem b0.2 (B.inv_mem hcB)
            rw [heq] at this
            simpa [mul_assoc] using this
          refine ⟨⟨m, hmB, hm⟩, ?_⟩
          change QuotientGroup.mk ⟨m, hmB⟩ = QuotientGroup.mk b0
          rw [QuotientGroup.eq]
          change m⁻¹ * b0.1 ∈ powSub r
          rw [heq]
          simpa [mul_assoc] using hc
        have hq1 : (QuotientGroup.mk b : B ⧸ Br) = 1 := by
          by_contra hne1
          have hpow : (QuotientGroup.mk b : B ⧸ Br) ^ r = 1 := by
            rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
            exact ⟨b.1, b.2, rfl⟩
          have hord_dvd : orderOf (QuotientGroup.mk b : B ⧸ Br) ∣ r :=
            orderOf_dvd_of_pow_eq_one hpow
          have hord_ne1 : orderOf (QuotientGroup.mk b : B ⧸ Br) ≠ 1 := by
            intro h1
            exact hne1 (orderOf_eq_one_iff.mp h1)
          have hord_eq : orderOf (QuotientGroup.mk b : B ⧸ Br) = r :=
            ((hr_prime.dvd_iff_eq hord_ne1).mp hord_dvd).symm
          have hdvd_card : r ∣ Nat.card (B ⧸ Br) := by
            rw [← hord_eq]
            exact orderOf_dvd_natCard _
          have hpos_card : 0 < Nat.card (B ⧸ Br) := Nat.card_pos
          have hle_card : r ≤ Nat.card (B ⧸ Br) := Nat.le_of_dvd hpos_card hdvd_card
          omega
        have hbBr : b ∈ Br := (QuotientGroup.eq_one_iff b).mp hq1
        rcases hbBr with ⟨c, hcB, hcb⟩
        exact ⟨⟨c, hcB⟩, Subtype.ext hcb.symm⟩
      have hBtop_fg : (⊤ : Subgroup B).FG := by
        obtain ⟨s, hs⟩ := hBfg
        let sB : Finset B := s.attach.map ⟨fun x => ⟨x.1, by
          have : x.1 ∈ Subgroup.closure (s : Set G) := Subgroup.subset_closure x.2
          rwa [hs] at this⟩, fun a b h => by
            simp only [Subtype.mk.injEq] at h
            exact Subtype.ext h⟩
        refine ⟨sB, ?_⟩
        rw [eq_top_iff]
        intro b _
        have hb : b.1 ∈ Subgroup.closure (s : Set G) := by rw [hs]; exact b.2
        have hlift : ∀ g : G, g ∈ Subgroup.closure (s : Set G) →
            ∀ hg : g ∈ B, (⟨g, hg⟩ : B) ∈ Subgroup.closure (sB : Set B) := by
          intro g hg
          induction hg using Subgroup.closure_induction with
          | mem y hy =>
            intro hyB
            apply Subgroup.subset_closure
            exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
          | one => intro _; exact Subgroup.one_mem _
          | mul a b ha hb iha ihb =>
            intro hab
            have haB : a ∈ B := by rw [← hs]; exact ha
            have hbB : b ∈ B := by rw [← hs]; exact hb
            exact Subgroup.mul_mem _ (iha haB) (ihb hbB)
          | inv a ha iha =>
            intro ha'
            have haB : a ∈ B := by rw [← hs]; exact ha
            exact Subgroup.inv_mem _ (iha haB)
        exact hlift b.1 hb b.2
      have hBfin : Finite B := finite_fg_commGroup_of_divisible hBcomm hBtop_fg r hr_prime.two_le hdiv
      let f : M × B → G := fun p => p.1.1 * p.2.1
      have hf : Function.Surjective f := by
        intro g
        obtain ⟨m, hm, b, hb, rfl⟩ := hMB g
        exact ⟨(⟨m, hm⟩, ⟨b, hb⟩), rfl⟩
      exact Finite.of_surjective f hf

end Mo128930Aux

open Mo128930Aux in
theorem OMA.solution : type_of% @OMA.S_mo_128930.main := by
  intro G _ hsolv hsupp M hM hfin
  have hMfin : Finite M := finite_M hsupp hfin
  obtain ⟨n, hn⟩ := hsolv.solvable
  exact finite_of_solvable_of_finite_maximal n G hn M hM hMfin
