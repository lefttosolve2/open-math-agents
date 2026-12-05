import OMAStatements.S_mo_177678
import Mathlib

/-!
# Proof of OMA.S_mo_177678.main

We prove both directions of `OMA.S_mo_177678.main`:

* Forward (`→`): `j.ker ≤ (FreeAbelianGroup.lift b).ker` gives a well-defined
  homomorphism `j.range →+ Additive ℂˣ`. Since `Additive ℂˣ` is divisible and
  `FreeAbelianGroup (G × G) ⧸ relations G` is finitely generated (as `G` is
  finite), we extend this homomorphism one generator at a time to the whole
  quotient, producing a cocycle `a` extending `b` (with trivial coboundary `c = 0`).
* Backward (`←`): given `a` and `c : K → Additive ℂˣ` such that `a|_K - b = δ c`,
  extending `c` by `0` outside `K` defines a global coboundary `δ c̃` on `G`,
  so `a' := a - δ c̃` is a cocycle on `G` restricting exactly to `b` on `K`.
  Any element in `j.ker` maps into `relations G ≤ (lift a').ker`, hence into
  `(lift b).ker`.
-/

namespace OMA.P_mo_177678

open Classical

private lemma exists_zsmul_eq_additive_units (n : ℕ) (hn : 0 < n) (w : Additive ℂˣ) :
    ∃ z : Additive ℂˣ, (n : ℤ) • z = w := by
  let c : ℂ := (Additive.toMul w : ℂˣ)
  have hc0 : c ≠ 0 := Units.ne_zero _
  let z0 : ℂ := Complex.exp (Complex.log c / (n : ℂ))
  have hz0 : z0 ≠ 0 := Complex.exp_ne_zero _
  let u : ℂˣ := Units.mk0 z0 hz0
  have hun : u ^ n = Additive.toMul w := by
    apply Units.ext
    push_cast [u]
    change z0 ^ n = c
    dsimp [z0]
    rw [← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [mul_div_cancel₀ _ hnC, Complex.exp_log hc0]
  refine ⟨Additive.ofMul u, ?_⟩
  rw [natCast_zsmul]
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_ofMul, hun]

private lemma extend_one_step {Q : Type*} [AddCommGroup Q] (H : AddSubgroup Q)
    (φ : H →+ Additive ℂˣ) (x : Q) :
    ∃ φ' : ↥(H ⊔ AddSubgroup.closure ({x} : Set Q)) →+ Additive ℂˣ,
      ∀ h : H, φ' ⟨h.1, (le_sup_left : H ≤ H ⊔ AddSubgroup.closure ({x} : Set Q)) h.2⟩ = φ h := by
  have hy_exists : ∃ y : Additive ℂˣ, ∀ (k : ℤ) (hk : k • x ∈ H), φ ⟨k • x, hk⟩ = k • y := by
    by_cases hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x ∈ H
    · let n₀ := Nat.find hex
      have hn₀_spec := Nat.find_spec hex
      have hn₀_pos : 0 < n₀ := hn₀_spec.1
      have hn₀_mem : (n₀ : ℤ) • x ∈ H := hn₀_spec.2
      obtain ⟨y, hy⟩ := exists_zsmul_eq_additive_units n₀ hn₀_pos (φ ⟨(n₀ : ℤ) • x, hn₀_mem⟩)
      refine ⟨y, fun k hk => ?_⟩
      have hn₀Z_pos : (0 : ℤ) < (n₀ : ℤ) := Int.natCast_pos.mpr hn₀_pos
      let r : ℤ := k % (n₀ : ℤ)
      let q : ℤ := k / (n₀ : ℤ)
      have hdiv : (n₀ : ℤ) * q + r = k := Int.mul_ediv_add_emod k (n₀ : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg k hn₀Z_pos.ne'
      have hrlt : r < (n₀ : ℤ) := Int.emod_lt_of_pos k hn₀Z_pos
      have hr_mem : r • x ∈ H := by
        have h1 : r = k - q * (n₀ : ℤ) := by linarith
        rw [h1, sub_smul, mul_smul]
        exact H.sub_mem hk (H.zsmul_mem hn₀_mem q)
      have hr_zero : r = 0 := by
        by_contra hrne
        have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hrne
        have hrx : (r.natAbs : ℤ) • x ∈ H := by
          have : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr0
          rwa [this]
        have hfind := Nat.find_min hex (m := r.natAbs) (by omega)
        exact hfind ⟨hr_pos, hrx⟩
      have hkq : k = q * (n₀ : ℤ) := by linarith
      have hk_mem : (q * (n₀ : ℤ)) • x ∈ H := hkq ▸ hk
      have harg : (⟨k • x, hk⟩ : H) = q • (⟨(n₀ : ℤ) • x, hn₀_mem⟩ : H) := by
        apply Subtype.ext
        change k • x = q • ((n₀ : ℤ) • x)
        rw [← mul_smul, hkq]
      rw [harg, map_zsmul, ← hy, ← mul_smul, hkq]
    · refine ⟨0, fun k hk => ?_⟩
      have hk0 : k = 0 := by
        by_contra hkne
        have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hkne
        have hmem : (k.natAbs : ℤ) • x ∈ H := by
          rcases Int.natAbs_eq k with h | h
          · rw [← h]; exact hk
          · have h1 : (k.natAbs : ℤ) = -k := by omega
            rw [h1, neg_smul]
            exact H.neg_mem hk
        exact hex ⟨k.natAbs, hpos, hmem⟩
      subst hk0
      have h0 : (⟨(0 : ℤ) • x, hk⟩ : H) = 0 := Subtype.ext (zero_smul _ _)
      rw [h0, map_zero, zero_smul]
  obtain ⟨y, hy⟩ := hy_exists
  have hmem_iff : ∀ z : Q, z ∈ H ⊔ AddSubgroup.closure ({x} : Set Q) ↔
      ∃ h : H, ∃ k : ℤ, z = h.1 + k • x := by
    intro z
    rw [AddSubgroup.mem_sup]
    constructor
    · rintro ⟨h, hh, t, ht, rfl⟩
      rw [AddSubgroup.mem_closure_singleton] at ht
      obtain ⟨k, rfl⟩ := ht
      exact ⟨⟨h, hh⟩, k, rfl⟩
    · rintro ⟨⟨h, hh⟩, k, rfl⟩
      exact ⟨h, hh, k • x, AddSubgroup.mem_closure_singleton.mpr ⟨k, rfl⟩, rfl⟩
  have hwd : ∀ (h₁ h₂ : H) (k₁ k₂ : ℤ), h₁.1 + k₁ • x = h₂.1 + k₂ • x →
      φ h₁ + k₁ • y = φ h₂ + k₂ • y := by
    intro h₁ h₂ k₁ k₂ heq
    have hdiff_x : (k₁ - k₂) • x = h₂.1 - h₁.1 := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add]
      calc k₁ • x + h₁.1 = h₁.1 + k₁ • x := add_comm _ _
        _ = h₂.1 + k₂ • x := heq
    have hk_mem : (k₁ - k₂) • x ∈ H := by
      rw [hdiff_x]
      exact H.sub_mem h₂.2 h₁.2
    have hsub : φ ⟨(k₁ - k₂) • x, hk_mem⟩ = (k₁ - k₂) • y := hy (k₁ - k₂) hk_mem
    have hsub' : (⟨(k₁ - k₂) • x, hk_mem⟩ : H) = h₂ - h₁ := Subtype.ext hdiff_x
    rw [hsub', map_sub, sub_smul] at hsub
    rw [← sub_eq_zero]
    have h0 : φ h₂ - φ h₁ - (k₁ • y - k₂ • y) = 0 := sub_eq_zero.mpr hsub
    calc φ h₁ + k₁ • y - (φ h₂ + k₂ • y) = -(φ h₂ - φ h₁ - (k₁ • y - k₂ • y)) := by abel
      _ = 0 := by rw [h0, neg_zero]
  let H' := H ⊔ AddSubgroup.closure ({x} : Set Q)
  let toFun : H' → Additive ℂˣ := fun z =>
    let p := Classical.choose ((hmem_iff z.1).mp z.2)
    let k := Classical.choose (Classical.choose_spec ((hmem_iff z.1).mp z.2))
    φ p + k • y
  have htoFun_eq : ∀ (z : H') (h : H) (k : ℤ), z.1 = h.1 + k • x → toFun z = φ h + k • y := by
    intro z h k hzk
    have hspec := Classical.choose_spec (Classical.choose_spec ((hmem_iff z.1).mp z.2))
    exact hwd _ h _ k (hspec.symm.trans hzk)
  refine ⟨{
    toFun := toFun
    map_zero' := htoFun_eq 0 0 0 (by simp) |>.trans (by simp)
    map_add' := fun z₁ z₂ => by
      let h₁ := Classical.choose ((hmem_iff z₁.1).mp z₁.2)
      let k₁ := Classical.choose (Classical.choose_spec ((hmem_iff z₁.1).mp z₁.2))
      have hz₁ : z₁.1 = h₁.1 + k₁ • x :=
        Classical.choose_spec (Classical.choose_spec ((hmem_iff z₁.1).mp z₁.2))
      let h₂ := Classical.choose ((hmem_iff z₂.1).mp z₂.2)
      let k₂ := Classical.choose (Classical.choose_spec ((hmem_iff z₂.1).mp z₂.2))
      have hz₂ : z₂.1 = h₂.1 + k₂ • x :=
        Classical.choose_spec (Classical.choose_spec ((hmem_iff z₂.1).mp z₂.2))
      have hsum : (z₁ + z₂).1 = (h₁ + h₂).1 + (k₁ + k₂) • x := by
        change z₁.1 + z₂.1 = (h₁.1 + h₂.1) + (k₁ + k₂) • x
        rw [hz₁, hz₂, add_smul]
        abel
      rw [htoFun_eq (z₁ + z₂) (h₁ + h₂) (k₁ + k₂) hsum,
        htoFun_eq z₁ h₁ k₁ hz₁, htoFun_eq z₂ h₂ k₂ hz₂, map_add, add_zsmul]
      abel }, fun h => by
    change toFun ⟨h.1, (le_sup_left : H ≤ H') h.2⟩ = φ h
    rw [htoFun_eq ⟨h.1, (le_sup_left : H ≤ H') h.2⟩ h 0 (by simp), zero_smul, add_zero]⟩

private lemma extend_finset_steps {Q : Type*} [AddCommGroup Q] :
    ∀ (m : ℕ) (S : Finset Q) (H : AddSubgroup Q) (φ : H →+ Additive ℂˣ),
      S.card = m → H ⊔ AddSubgroup.closure (S : Set Q) = ⊤ →
      ∃ ψ : Q →+ Additive ℂˣ, ∀ h : H, ψ h.1 = φ h := by
  intro m
  induction m with
  | zero =>
      intro S H φ hcard htop
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      rw [Finset.coe_empty, AddSubgroup.closure_empty, sup_bot_eq] at htop
      refine ⟨{
        toFun := fun q => φ ⟨q, htop ▸ AddSubgroup.mem_top q⟩
        map_zero' := by
          have h0 : (⟨0, htop ▸ AddSubgroup.mem_top 0⟩ : H) = 0 := Subtype.ext rfl
          rw [h0, map_zero]
        map_add' := fun a b => by
          have ha : (⟨a + b, htop ▸ AddSubgroup.mem_top (a + b)⟩ : H) =
              ⟨a, htop ▸ AddSubgroup.mem_top a⟩ + ⟨b, htop ▸ AddSubgroup.mem_top b⟩ :=
            Subtype.ext rfl
          rw [ha, map_add] }, fun h => rfl⟩
  | succ m ih =>
      intro S H φ hcard htop
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      let S' := S.erase x
      have hS'card : S'.card = m := by
        rw [Finset.card_erase_of_mem hx, hcard]
        omega
      let H' := H ⊔ AddSubgroup.closure ({x} : Set Q)
      have htop' : H' ⊔ AddSubgroup.closure (S' : Set Q) = ⊤ := by
        have hS_eq : (S : Set Q) = ({x} : Set Q) ∪ (S' : Set Q) := by
          ext q
          simp only [S', Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_erase]
          constructor
          · intro hq
            by_cases hqx : q = x
            · exact Or.inl hqx
            · exact Or.inr ⟨hqx, hq⟩
          · rintro (rfl | ⟨_, hq⟩)
            · exact hx
            · exact hq
        have hcl : AddSubgroup.closure (S : Set Q) =
            AddSubgroup.closure ({x} : Set Q) ⊔ AddSubgroup.closure (S' : Set Q) := by
          rw [hS_eq, AddSubgroup.closure_union]
        rw [← htop, hcl]
        exact sup_assoc H (AddSubgroup.closure ({x} : Set Q)) (AddSubgroup.closure (S' : Set Q))
      obtain ⟨φ', hφ'⟩ := extend_one_step H φ x
      obtain ⟨ψ, hψ⟩ := ih S' H' φ' hS'card htop'
      refine ⟨ψ, fun h => ?_⟩
      rw [hψ ⟨h.1, (le_sup_left : H ≤ H') h.2⟩, hφ' h]

end OMA.P_mo_177678

open OMA.S_mo_177678 in
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  intro G _ _ K b hb j
  constructor
  · intro hker
    let ι : K × K → G × G := fun p => ((p.1 : G), (p.2 : G))
    let Q := FreeAbelianGroup (G × G) ⧸ relations G
    let mkQ : FreeAbelianGroup (G × G) →+ Q := QuotientAddGroup.mk' (relations G)
    let jHom : FreeAbelianGroup (K × K) →+ Q := mkQ.comp (FreeAbelianGroup.map ι)
    have hker' : jHom.ker ≤ (FreeAbelianGroup.lift b).ker := hker
    have hwd : ∀ t₁ t₂ : FreeAbelianGroup (K × K), jHom t₁ = jHom t₂ →
        FreeAbelianGroup.lift b t₁ = FreeAbelianGroup.lift b t₂ := by
      intro t₁ t₂ hj
      have hmem : t₁ - t₂ ∈ jHom.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hj, sub_self]
      have hmem' := hker' hmem
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at hmem'
      exact hmem'
    let φ : jHom.range →+ Additive ℂˣ := {
      toFun := fun q =>
        FreeAbelianGroup.lift b (Classical.choose (AddMonoidHom.mem_range.mp q.2))
      map_zero' := by
        have h0 : Classical.choose (AddMonoidHom.mem_range.mp (0 : jHom.range).2) ∈ jHom.ker := by
          rw [AddMonoidHom.mem_ker]
          exact Classical.choose_spec (AddMonoidHom.mem_range.mp (0 : jHom.range).2)
        have h0' := hker' h0
        rwa [AddMonoidHom.mem_ker] at h0'
      map_add' := fun q₁ q₂ => by
        let t₁ := Classical.choose (AddMonoidHom.mem_range.mp q₁.2)
        let t₂ := Classical.choose (AddMonoidHom.mem_range.mp q₂.2)
        let t₁₂ := Classical.choose (AddMonoidHom.mem_range.mp (q₁ + q₂).2)
        have ht₁ : jHom t₁ = q₁.1 := Classical.choose_spec (AddMonoidHom.mem_range.mp q₁.2)
        have ht₂ : jHom t₂ = q₂.1 := Classical.choose_spec (AddMonoidHom.mem_range.mp q₂.2)
        have ht₁₂ : jHom t₁₂ = (q₁ + q₂).1 :=
          Classical.choose_spec (AddMonoidHom.mem_range.mp (q₁ + q₂).2)
        have heq : jHom t₁₂ = jHom (t₁ + t₂) := by
          rw [ht₁₂, map_add, ht₁, ht₂]
          rfl
        rw [hwd t₁₂ (t₁ + t₂) heq, map_add] }
    have hφ_apply : ∀ t : FreeAbelianGroup (K × K),
        φ ⟨jHom t, AddMonoidHom.mem_range.mpr ⟨t, rfl⟩⟩ = FreeAbelianGroup.lift b t := by
      intro t
      have hmem : jHom t ∈ jHom.range := AddMonoidHom.mem_range.mpr ⟨t, rfl⟩
      have hspec := Classical.choose_spec (AddMonoidHom.mem_range.mp hmem)
      exact hwd _ t hspec
    let : Fintype G := Fintype.ofFinite G
    let S : Finset Q := Finset.univ.image (fun p : G × G => mkQ (FreeAbelianGroup.of p))
    have hSgen : jHom.range ⊔ AddSubgroup.closure (S : Set Q) = ⊤ := by
      rw [eq_top_iff]
      intro q _
      refine (le_sup_right : AddSubgroup.closure (S : Set Q) ≤ jHom.range ⊔ AddSubgroup.closure (S : Set Q)) ?_
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (relations G) q
      change mkQ r ∈ AddSubgroup.closure (S : Set Q)
      refine FreeAbelianGroup.induction_on r ?_ ?_ ?_ ?_
      · rw [map_zero]
        exact AddSubgroup.zero_mem _
      · intro p
        exact AddSubgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ p))
      · intro p hp
        rw [map_neg]
        exact AddSubgroup.neg_mem _ hp
      · intro r₁ r₂ hr₁ hr₂
        rw [map_add]
        exact AddSubgroup.add_mem _ hr₁ hr₂
    obtain ⟨ψ, hψ⟩ := OMA.P_mo_177678.extend_finset_steps S.card S jHom.range φ rfl hSgen
    let a : G × G → Additive ℂˣ := fun p => ψ (mkQ (FreeAbelianGroup.of p))
    refine ⟨a, ?_, fun _ => 0, fun x y => ?_⟩
    · intro x y z
      have hrel : FreeAbelianGroup.of (x, y) + FreeAbelianGroup.of (x * y, z) -
          (FreeAbelianGroup.of (x, y * z) + FreeAbelianGroup.of (y, z)) ∈ relations G :=
        AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
      have hmk0 : mkQ (FreeAbelianGroup.of (x, y) + FreeAbelianGroup.of (x * y, z) -
          (FreeAbelianGroup.of (x, y * z) + FreeAbelianGroup.of (y, z))) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr hrel
      have hψ0 := congrArg ψ hmk0
      simp only [map_zero, map_sub, map_add] at hψ0
      change a (x, y) + a (x * y, z) - (a (x, y * z) + a (y, z)) = 0 at hψ0
      exact sub_eq_zero.mp hψ0
    · have ha_eq : a ((x : G), (y : G)) = b (x, y) := by
        have hqx : mkQ (FreeAbelianGroup.of ((x : G), (y : G))) =
            jHom (FreeAbelianGroup.of (x, y)) := rfl
        change ψ (mkQ (FreeAbelianGroup.of ((x : G), (y : G)))) = b (x, y)
        rw [hqx, hψ ⟨jHom (FreeAbelianGroup.of (x, y)),
          AddMonoidHom.mem_range.mpr ⟨FreeAbelianGroup.of (x, y), rfl⟩⟩, hφ_apply]
        simp
      rw [ha_eq, sub_self, add_zero, sub_self]
  · rintro ⟨a, ha, c, hdiff⟩
    let ι : K × K → G × G := fun p => ((p.1 : G), (p.2 : G))
    let cExt : G → Additive ℂˣ := fun g => if hg : g ∈ K then c ⟨g, hg⟩ else 0
    let a' : G × G → Additive ℂˣ := fun p => a p - (cExt p.1 + cExt p.2 - cExt (p.1 * p.2))
    have ha' : Cocycle a' := by
      intro x y z
      have h0 : a (x, y) + a (x * y, z) - (a (x, y * z) + a (y, z)) = 0 :=
        sub_eq_zero.mpr (ha x y z)
      rw [← sub_eq_zero]
      dsimp [a']
      calc (a (x, y) - (cExt x + cExt y - cExt (x * y)) +
            (a (x * y, z) - (cExt (x * y) + cExt z - cExt (x * y * z)))) -
            (a (x, y * z) - (cExt x + cExt (y * z) - cExt (x * (y * z))) +
            (a (y, z) - (cExt y + cExt z - cExt (y * z))))
          = (a (x, y) + a (x * y, z) - (a (x, y * z) + a (y, z))) +
            (cExt (x * y * z) - cExt (x * (y * z))) := by abel
        _ = 0 := by rw [h0, zero_add, mul_assoc, sub_self]
    have hrel_ker : relations G ≤ (FreeAbelianGroup.lift a').ker := by
      rw [relations, AddSubgroup.closure_le]
      rintro r ⟨x, y, z, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, map_add]
      simp
      rw [ha' x y z, sub_self]
    have ha'_eq : ∀ x y : K, a' ((x : G), (y : G)) = b (x, y) := by
      intro x y
      dsimp [a']
      have hc1 : cExt (x : G) = c x := dif_pos x.2
      have hc2 : cExt (y : G) = c y := dif_pos y.2
      have hc12 : cExt ((x : G) * (y : G)) = c (x * y) := by
        have hmul : (x : G) * (y : G) ∈ K := K.mul_mem x.2 y.2
        dsimp [cExt]
        rw [dif_pos hmul]
        rfl
      rw [hc1, hc2, hc12, ← sub_eq_zero]
      have h0 : a ((x : G), (y : G)) - b (x, y) - (c x + c y - c (x * y)) = 0 :=
        sub_eq_zero.mpr (hdiff x y)
      calc a ((x : G), (y : G)) - (c x + c y - c (x * y)) - b (x, y)
          = a ((x : G), (y : G)) - b (x, y) - (c x + c y - c (x * y)) := by abel
        _ = 0 := h0
    have hcomp : FreeAbelianGroup.lift b =
        (FreeAbelianGroup.lift a').comp (FreeAbelianGroup.map ι) := by
      apply AddMonoidHom.ext
      intro t
      refine FreeAbelianGroup.induction_on t ?_ ?_ ?_ ?_
      · rw [map_zero, map_zero]
      · intro p
        simp [ι, ha'_eq p.1 p.2]
      · intro p hp
        rw [map_neg, map_neg, hp]
      · intro t₁ t₂ h₁ h₂
        rw [map_add, map_add, h₁, h₂]
    intro t ht
    rw [AddMonoidHom.mem_ker] at ht ⊢
    change (QuotientAddGroup.mk' (relations G)) (FreeAbelianGroup.map ι t) = 0 at ht
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at ht
    have hker_t := hrel_ker ht
    rw [AddMonoidHom.mem_ker] at hker_t
    rw [hcomp, AddMonoidHom.comp_apply, hker_t]
