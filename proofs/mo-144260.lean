import OMAStatements.S_mo_144260
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/- Crux. For H = ℚ × ℚ × ℚ with bracket
   ⁅(a,b,c),(d,e,f)⁆ = (0,0,a*e-b*d) and Z = LieAlgebra.center ℚ H,
   for every f : oneCochain ℚ H (H ⧸ Z) with d₁₂ ℚ H (H ⧸ Z) f = 0,
   there exists g : oneCochain ℚ H H such that d₁₂ ℚ H H g = 0 and
   cochainMap1 (LieSubmodule.Quotient.mk' Z) g = f. -/

namespace OMA.Mo144260

open LieModule.Cohomology OMA.S_mo_144260

noncomputable section

section General

variable {R L M N : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

private theorem d01v (m : M) (x : L) : d01 R L M m x = ⁅x, m⁆ := rfl

private theorem post1v (p : M →ₗ⁅R,L⁆ N) (a : oneCochain R L M) (x : L) :
    cochainMap1 p a x = p (a x) := rfl

private theorem post2v (p : M →ₗ⁅R,L⁆ N) (a : twoCochain R L M) (x y : L) :
    cochainMap2 p a x y = p (a x y) := rfl

private theorem tw_ext {a b : twoCochain R L M} (h : ∀ x y, a x y = b x y) : a = b :=
  Subtype.ext (LinearMap.ext fun x => LinearMap.ext (h x))

private theorem d01_sq (m : M) : d₁₂ R L M (d01 R L M m) = 0 := by
  apply tw_ext
  intro x y
  simp only [d₁₂_apply_apply, d01v, lie_lie]
  exact sub_self _

private theorem d12_sq (a : oneCochain R L M) : d₂₃ R L M (d₁₂ R L M a) = 0 :=
  LinearMap.congr_fun (d₂₃_comp_d₁₂ R L M) a

private theorem d01_nat (p : M →ₗ⁅R,L⁆ N) :
    cochainMap1 p ∘ₗ d01 R L M = d01 R L N ∘ₗ p.toLinearMap := by
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro x
  exact p.map_lie x m

private theorem d12_nat (p : M →ₗ⁅R,L⁆ N) :
    cochainMap2 p ∘ₗ d₁₂ R L M = d₁₂ R L N ∘ₗ cochainMap1 p := by
  apply LinearMap.ext
  intro f
  apply tw_ext
  intro x y
  simp only [LinearMap.comp_apply, post2v, post1v, d₁₂_apply_apply, map_sub, p.map_lie]

private theorem d23_nat (p : M →ₗ⁅R,L⁆ N) (a : twoCochain R L M) (x y z : L) :
    p (d₂₃ R L M a x y z) = d₂₃ R L N (cochainMap2 p a) x y z := by
  simp only [d₂₃_apply, post2v, map_add, map_sub, p.map_lie]

private theorem center_iff (m : L) : m ∈ LieAlgebra.center R L ↔ ∀ x : L, ⁅x, m⁆ = 0 :=
  LieModule.mem_maxTrivSubmodule R L L m

private theorem central_d01 : d01 R L (LieAlgebra.center R L) = 0 := by
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro x
  change ⁅x, m⁆ = 0
  exact LieModule.IsTrivial.trivial _ _

private theorem central_d12 (f : oneCochain R L (LieAlgebra.center R L)) (x y : L) :
    d₁₂ R L (LieAlgebra.center R L) f x y = -f ⁅x, y⁆ :=
  d₁₂_apply_apply_ofTrivial R L _ f x y

end General

section CochainMaps

variable {R L M N : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

private def postTwo (p : M →ₗ[R] N) : twoCochain R L M →ₗ[R] twoCochain R L N :=
  ((LinearMap.llcomp R L (L →ₗ[R] M) (L →ₗ[R] N) (LinearMap.llcomp R L M N p)).comp
    (twoCochain R L M).subtype).codRestrict _ fun a x => (congrArg p (a.2 x)).trans p.map_zero

private theorem postTwov (p : M →ₗ[R] N) (a : twoCochain R L M) (x y : L) :
    postTwo p a x y = p (a x y) := rfl

private theorem alt_inj : Function.Injective (twoCochainToAlt R L M) := by
  intro a b h
  apply tw_ext
  intro x y
  exact congrArg (fun c : L [⋀^Fin 2]→ₗ[R] M => c ![x, y]) h

private theorem z2_iff (a : twoCochain R L M) :
    twoCochainToAlt R L M a ∈ Z2 R L M ↔ d₂₃ R L M a = 0 := by
  constructor
  · rintro ⟨b, hb, hba⟩
    exact (alt_inj hba) ▸ hb
  · exact fun h => ⟨a, h, rfl⟩

private theorem z1_post (p : M →ₗ⁅R,L⁆ N) {a : oneCochain R L M} (ha : a ∈ Z1 R L M) :
    cochainMap1 p a ∈ Z1 R L N := by
  change d₁₂ R L M a = 0 at ha
  change d₁₂ R L N (cochainMap1 p a) = 0
  rw [← LinearMap.comp_apply, ← d12_nat, LinearMap.comp_apply, ha, map_zero]

private theorem z2_post (p : M →ₗ⁅R,L⁆ N) {a : twoCochain R L M}
    (ha : d₂₃ R L M a = 0) : d₂₃ R L N (cochainMap2 p a) = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
  rw [← d23_nat, ha]
  exact p.map_zero

private theorem z2_reflect (p : M →ₗ⁅R,L⁆ N) (hp : Function.Injective p)
    {a : twoCochain R L M} (ha : d₂₃ R L N (cochainMap2 p a) = 0) : d₂₃ R L M a = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => hp ?_
  rw [d23_nat, ha]
  exact p.map_zero.symm

private abbrev boundaries1 (R L M : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :=
  (B1 R L M).comap (Z1 R L M).subtype

private abbrev boundaries2 (R L M : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :=
  (B2 R L M).comap (Z2 R L M).subtype

private theorem class1_zero (a : Z1 R L M) :
    (Submodule.Quotient.mk a : H1 R L M) = 0 ↔ ∃ m : M, d01 R L M m = a.1 :=
  Submodule.Quotient.mk_eq_zero (boundaries1 R L M)

private theorem class2_zero (a : twoCochain R L M)
    (ha : twoCochainToAlt R L M a ∈ Z2 R L M) :
    (Submodule.Quotient.mk ⟨twoCochainToAlt R L M a, ha⟩ : H2 R L M) = 0 ↔
    ∃ f : oneCochain R L M, d₁₂ R L M f = a := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, h⟩
    exact ⟨f, alt_inj h⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, ⟨f, rfl⟩, rfl⟩

private def induced0 (p : M →ₗ⁅R,L⁆ N) : Z0 R L M →ₗ[R] Z0 R L N :=
  p.toLinearMap.restrict fun m hm => by
    change d01 R L M m = 0 at hm
    change d01 R L N (p.toLinearMap m) = 0
    rw [← LinearMap.comp_apply, ← d01_nat, LinearMap.comp_apply, hm, map_zero]

private def induced1 (p : M →ₗ⁅R,L⁆ N) : H1 R L M →ₗ[R] H1 R L N :=
  (boundaries1 R L M).mapQ (boundaries1 R L N)
    ((cochainMap1 p).restrict fun _ h => z1_post p h) (by
      rintro a ⟨m, hm⟩
      exact ⟨p m, (LinearMap.congr_fun (d01_nat p) m).symm.trans (congrArg (cochainMap1 p) hm)⟩)

private theorem induced1_mk (p : M →ₗ⁅R,L⁆ N) (a : Z1 R L M)
    (ha : cochainMap1 p a.1 ∈ Z1 R L N) :
    induced1 p (Submodule.Quotient.mk a) = Submodule.Quotient.mk ⟨cochainMap1 p a.1, ha⟩ := rfl

private theorem post_alt (p : M →ₗ⁅R,L⁆ N) (a : twoCochain R L M) :
    p.toLinearMap.compAlternatingMap (twoCochainToAlt R L M a) =
      twoCochainToAlt R L N (cochainMap2 p a) :=
  AlternatingMap.ext fun _ => rfl

private def induced2 (p : M →ₗ⁅R,L⁆ N) : H2 R L M →ₗ[R] H2 R L N :=
  (boundaries2 R L M).mapQ (boundaries2 R L N)
    ((LinearMap.compAlternatingMapₗ R p.toLinearMap).restrict (by
      rintro _ ⟨a, ha, rfl⟩
      change p.toLinearMap.compAlternatingMap _ ∈ _
      rw [post_alt]
      exact (z2_iff _).2 (z2_post p ha))) (by
    rintro a ⟨_, ⟨f, rfl⟩, hf⟩
    refine ⟨d₁₂ R L N (cochainMap1 p f), ⟨cochainMap1 p f, rfl⟩, ?_⟩
    change twoCochainToAlt R L N (d₁₂ R L N (cochainMap1 p f)) =
      p.toLinearMap.compAlternatingMap a.1
    have hn := (LinearMap.congr_fun (d12_nat p) f).symm
    change d₁₂ R L N (cochainMap1 p f) = cochainMap2 p (d₁₂ R L M f) at hn
    rw [hn, ← post_alt, hf]
    rfl)

private theorem induced2_mk (p : M →ₗ⁅R,L⁆ N) (a : twoCochain R L M)
    (ha : twoCochainToAlt R L M a ∈ Z2 R L M)
    (hb : twoCochainToAlt R L N (cochainMap2 p a) ∈ Z2 R L N) :
    induced2 p (Submodule.Quotient.mk ⟨twoCochainToAlt R L M a, ha⟩) =
      Submodule.Quotient.mk ⟨twoCochainToAlt R L N (cochainMap2 p a), hb⟩ := rfl

end CochainMaps

section ShortExact

variable {K A B C : Type} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

private structure Short (i : A →ₗ[K] B) (p : B →ₗ[K] C) : Prop where
  inj : Function.Injective i
  surj : Function.Surjective p
  ex : ∀ b, p b = 0 ↔ ∃ a, i a = b

variable {i : A →ₗ[K] B} {p : B →ₗ[K] C}

private theorem Short.range_ker (h : Short i p) : LinearMap.range i = LinearMap.ker p :=
  Submodule.ext fun b => (h.ex b).symm

private theorem Short.zero (h : Short i p) (a : A) : p (i a) = 0 :=
  (h.ex _).2 ⟨a, rfl⟩

private theorem Short.ret (h : Short i p) :
    ∃ r : B →ₗ[K] A, ∀ b, p b = 0 → i (r b) = b := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.inj)
  refine ⟨r, fun b hb => ?_⟩
  obtain ⟨a, rfl⟩ := (h.ex b).1 hb
  exact congrArg i (LinearMap.congr_fun hr a)

private theorem Short.sec (h : Short i p) : ∃ s : C →ₗ[K] B, ∀ c, p (s c) = c := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.surj)
  exact ⟨s, LinearMap.congr_fun hs⟩

end ShortExact

section CochainExact

variable {K L A B C : Type} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]
  [AddCommGroup B] [Module K B] [LieRingModule L B] [LieModule K L B]
  [AddCommGroup C] [Module K C] [LieRingModule L C] [LieModule K L C]

private theorem short_quotient (Z : LieSubmodule K L B) :
    Short (LieSubmodule.incl Z).toLinearMap (LieSubmodule.Quotient.mk' Z).toLinearMap := by
  refine ⟨Subtype.val_injective, LieSubmodule.Quotient.surjective_mk' Z, fun b => ?_⟩
  change LieSubmodule.Quotient.mk' Z b = 0 ↔ ∃ a : Z, a.val = b
  rw [LieSubmodule.Quotient.mk_eq_zero]
  exact ⟨fun h => ⟨⟨b, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩

variable {i : A →ₗ⁅K,L⁆ B} {p : B →ₗ⁅K,L⁆ C}

private theorem short_one (h : Short i.toLinearMap p.toLinearMap) :
    Short (cochainMap1 i) (cochainMap1 p) := by
  obtain ⟨s, hs⟩ := h.sec
  obtain ⟨r, hr⟩ := h.ret
  refine ⟨?_, ?_, fun b => ⟨?_, ?_⟩⟩
  · intro a b hab
    exact LinearMap.ext fun x => h.inj (LinearMap.congr_fun hab x)
  · intro c
    exact ⟨s.comp c, LinearMap.ext fun x => hs (c x)⟩
  · intro hb
    exact ⟨r.comp b, LinearMap.ext fun x => hr (b x) (LinearMap.congr_fun hb x)⟩
  · rintro ⟨a, rfl⟩
    exact LinearMap.ext fun x => h.zero (a x)

private theorem short_two (h : Short i.toLinearMap p.toLinearMap) :
    Short (K := K) (A := ↥(twoCochain K L A)) (B := ↥(twoCochain K L B))
      (C := ↥(twoCochain K L C)) (cochainMap2 i) (cochainMap2 p) := by
  obtain ⟨s, hs⟩ := h.sec
  obtain ⟨r, hr⟩ := h.ret
  refine ⟨?_, ?_, fun b => ⟨?_, ?_⟩⟩
  · intro a b hab
    exact tw_ext fun x y => h.inj (congrArg (fun c : twoCochain K L B => c x y) hab)
  · intro c
    exact ⟨postTwo s c, tw_ext fun x y => hs (c x y)⟩
  · intro hb
    exact ⟨postTwo r b, tw_ext fun x y => hr (b x y)
      (congrArg (fun c : twoCochain K L C => c x y) hb)⟩
  · rintro ⟨a, rfl⟩
    exact tw_ext fun x y => h.zero (a x y)

end CochainExact

section ConnectingLift

variable {K A₀ B₀ C₀ A₁ B₁ C₁ : Type} [Field K]
  [AddCommGroup A₀] [Module K A₀] [AddCommGroup B₀] [Module K B₀]
  [AddCommGroup C₀] [Module K C₀] [AddCommGroup A₁] [Module K A₁]
  [AddCommGroup B₁] [Module K B₁] [AddCommGroup C₁] [Module K C₁]

private theorem connecting_lift
    {i₀ : A₀ →ₗ[K] B₀} {p₀ : B₀ →ₗ[K] C₀}
    {i₁ : A₁ →ₗ[K] B₁} {p₁ : B₁ →ₗ[K] C₁}
    (h₀ : Short i₀ p₀) (h₁ : Short i₁ p₁)
    {dA : A₀ →ₗ[K] A₁} {dB : B₀ →ₗ[K] B₁} {dC : C₀ →ₗ[K] C₁}
    (ni : i₁ ∘ₗ dA = dB ∘ₗ i₀) (np : p₁ ∘ₗ dB = dC ∘ₗ p₀) :
    ∃ t : dC.ker →ₗ[K] A₁,
      (∀ f : dC.ker, ∃ g, p₀ g = f.1 ∧ i₁ (t f) = dB g) ∧
      (∀ (f : dC.ker) (g : B₀) (c : A₁), p₀ g = f.1 → i₁ c = dB g →
        t f - c ∈ LinearMap.range dA) := by
  obtain ⟨s, hs⟩ := h₀.sec
  obtain ⟨r, hr⟩ := h₁.ret
  let t := r ∘ₗ dB ∘ₗ s ∘ₗ dC.ker.subtype
  have ht (f : dC.ker) : i₁ (t f) = dB (s f.1) := by
    apply hr
    change p₁ (dB (s f.1)) = 0
    have hn : p₁ (dB (s f.1)) = dC (p₀ (s f.1)) := LinearMap.congr_fun np _
    rw [hn, hs]
    exact f.2
  refine ⟨t, fun f => ⟨s f.1, hs _, ht f⟩, ?_⟩
  intro f g c hg hc
  obtain ⟨a, ha⟩ := (h₀.ex (s f.1 - g)).1 (by rw [map_sub, hs, hg, sub_self])
  refine ⟨a, h₁.inj ?_⟩
  have hn : i₁ (dA a) = dB (i₀ a) := LinearMap.congr_fun ni a
  rw [hn, ha, map_sub, map_sub, ht, hc]

end ConnectingLift

section CenterSequence

variable (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]

private abbrev CZ := LieAlgebra.center K L
private abbrev CQ := L ⧸ CZ K L
private abbrev ci : CZ K L →ₗ⁅K,L⁆ L := LieSubmodule.incl (CZ K L)
private abbrev cp : L →ₗ⁅K,L⁆ CQ K L := LieSubmodule.Quotient.mk' (CZ K L)

private theorem row0 : Short (ci K L).toLinearMap (cp K L).toLinearMap :=
  short_quotient (CZ K L)

private theorem row1 : Short (cochainMap1 (ci K L)) (cochainMap1 (cp K L)) :=
  short_one (row0 K L)

private theorem row2 :
    Short (K := K) (A := ↥(twoCochain K L (CZ K L))) (B := ↥(twoCochain K L L))
      (C := ↥(twoCochain K L (CQ K L))) (cochainMap2 (ci K L)) (cochainMap2 (cp K L)) :=
  short_two (row0 K L)

private theorem d01_eq_zero_iff (x : L) : d01 K L L x = 0 ↔ x ∈ CZ K L := by
  rw [center_iff]
  exact ⟨fun h y => LinearMap.congr_fun h y, fun h => LinearMap.ext fun y => h y⟩

private structure Connections where
  δ0 : Z0 K L (CQ K L) →ₗ[K] H1 K L (CZ K L)
  δ1 : H1 K L (CQ K L) →ₗ[K] H2 K L (CZ K L)
  lift0 : ∀ (q : Z0 K L (CQ K L)),
    ∃ (x : L) (c : Z1 K L (CZ K L)), cp K L x = q.1 ∧
      cochainMap1 (ci K L) c.1 = d01 K L L x
  lift1 : ∀ (f : Z1 K L (CQ K L)),
    ∃ (g : oneCochain K L L) (c : twoCochain K L (CZ K L)),
      cochainMap1 (cp K L) g = f.1 ∧ cochainMap2 (ci K L) c = d₁₂ K L L g ∧
      d₂₃ K L (CZ K L) c = 0
  rep0 : ∀ (q : Z0 K L (CQ K L)) (x : L) (c : Z1 K L (CZ K L)),
    cp K L x = q.1 → cochainMap1 (ci K L) c.1 = d01 K L L x →
      δ0 q = Submodule.Quotient.mk c
  rep1 : ∀ (f : Z1 K L (CQ K L)) (g : oneCochain K L L)
    (c : twoCochain K L (CZ K L)) (hc : twoCochainToAlt K L (CZ K L) c ∈ Z2 K L (CZ K L)),
    cochainMap1 (cp K L) g = f.1 → cochainMap2 (ci K L) c = d₁₂ K L L g →
      δ1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨twoCochainToAlt K L (CZ K L) c, hc⟩

private theorem connections : Nonempty (Connections K L) := by
  obtain ⟨t₀, ht₀, ht₀diff⟩ := connecting_lift (row0 K L) (row1 K L)
    (d01_nat (ci K L)) (d01_nat (cp K L))
  obtain ⟨t₁, ht₁, ht₁diff⟩ := connecting_lift (row1 K L) (row2 K L)
    (d12_nat (ci K L)) (d12_nat (cp K L))
  have closed₀ (q : Z0 K L (CQ K L)) : t₀ q ∈ Z1 K L (CZ K L) := by
    obtain ⟨x, _, hx⟩ := ht₀ q
    change d₁₂ K L (CZ K L) (t₀ q) = 0
    apply (row2 K L).inj
    calc
      cochainMap2 (ci K L) (d₁₂ K L (CZ K L) (t₀ q)) =
          d₁₂ K L L (cochainMap1 (ci K L) (t₀ q)) := LinearMap.congr_fun (d12_nat (ci K L)) _
      _ = cochainMap2 (ci K L) 0 := by rw [hx, d01_sq, map_zero]
  have closed₁ (f : Z1 K L (CQ K L)) : d₂₃ K L (CZ K L) (t₁ f) = 0 := by
    obtain ⟨g, _, hg⟩ := ht₁ f
    apply z2_reflect (ci K L) (row0 K L).inj
    rw [hg, d12_sq]
  let δ0 : Z0 K L (CQ K L) →ₗ[K] H1 K L (CZ K L) :=
    (boundaries1 K L (CZ K L)).mkQ ∘ₗ t₀.codRestrict _ closed₀
  let v₁ : Z1 K L (CQ K L) →ₗ[K] H2 K L (CZ K L) :=
    (boundaries2 K L (CZ K L)).mkQ ∘ₗ
      ((twoCochainToAlt K L (CZ K L)).comp t₁).codRestrict _ fun f => (z2_iff _).2 (closed₁ f)
  have v₁_rep (f : Z1 K L (CQ K L)) (g : oneCochain K L L)
      (c : twoCochain K L (CZ K L)) (hc : twoCochainToAlt K L (CZ K L) c ∈ Z2 K L (CZ K L))
      (hg : cochainMap1 (cp K L) g = f.1) (hcg : cochainMap2 (ci K L) c = d₁₂ K L L g) :
      v₁ f = Submodule.Quotient.mk ⟨twoCochainToAlt K L (CZ K L) c, hc⟩ := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    apply (Submodule.Quotient.eq _).2
    obtain ⟨a, ha⟩ := ht₁diff f g c hg hcg
    refine ⟨d₁₂ K L (CZ K L) a, ⟨a, rfl⟩, ?_⟩
    change twoCochainToAlt K L (CZ K L) (d₁₂ K L (CZ K L) a) =
      twoCochainToAlt K L (CZ K L) (t₁ f) - twoCochainToAlt K L (CZ K L) c
    rw [ha, map_sub]
  have v₁_boundary : boundaries1 K L (CQ K L) ≤ v₁.ker := by
    rintro f ⟨q, hq⟩
    obtain ⟨x, hx⟩ := (row0 K L).surj q
    change cp K L x = q at hx
    have h : cochainMap1 (cp K L) (d01 K L L x) = f.1 := by
      calc
        _ = d01 K L (CQ K L) (cp K L x) := LinearMap.congr_fun (d01_nat (cp K L)) x
        _ = _ := by rw [hx]; exact hq
    change v₁ f = 0
    rw [v₁_rep f (d01 K L L x) 0 ((z2_iff _).2 (map_zero _)) h (by rw [d01_sq, map_zero])]
    apply (class2_zero _ _).2
    exact ⟨0, map_zero _⟩
  let δ1 := (boundaries1 K L (CQ K L)).liftQ v₁ v₁_boundary
  refine ⟨⟨δ0, δ1, ?_, ?_, ?_, ?_⟩⟩
  · intro q
    obtain ⟨x, hx, hcx⟩ := ht₀ q
    exact ⟨x, ⟨t₀ q, closed₀ q⟩, hx, hcx⟩
  · intro f
    obtain ⟨g, hg, hcg⟩ := ht₁ f
    exact ⟨g, t₁ f, hg, hcg, closed₁ f⟩
  · intro q x c hx hc
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    exact (Submodule.Quotient.eq _).2 (ht₀diff q x c.1 hx hc)
  · intro f g c hc hg hcg
    exact v₁_rep f g c hc hg hcg

private theorem center_ι0_bij : Function.Bijective (induced0 (ci K L)) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact Subtype.ext ((row0 K L).inj (congrArg (fun x : Z0 K L L => x.1) hab))
  · intro x
    have hx := (d01_eq_zero_iff K L x.1).1 x.2
    refine ⟨⟨⟨x.1, hx⟩, ?_⟩, ?_⟩
    · change d01 K L (CZ K L) _ = 0
      rw [central_d01]
      rfl
    · exact Subtype.ext rfl

private theorem center_π0_zero : induced0 (cp K L) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change cp K L x.1 = 0
  exact (LieSubmodule.Quotient.mk_eq_zero _).2 ((d01_eq_zero_iff K L x.1).1 x.2)

variable {K L}
variable (D : Connections K L)

private theorem connecting0_injective : Function.Injective D.δ0 := by
  apply LinearMap.ker_eq_bot.1
  refine le_antisymm (fun q hq => ?_) bot_le
  change D.δ0 q = 0 at hq
  obtain ⟨x, c, hx, hc⟩ := D.lift0 q
  rw [D.rep0 q x c hx hc, class1_zero] at hq
  obtain ⟨a, ha⟩ := hq
  rw [central_d01, LinearMap.zero_apply] at ha
  rw [← ha, map_zero] at hc
  have hz := (d01_eq_zero_iff K L x).1 hc.symm
  apply (Submodule.mem_bot K).2
  apply Subtype.ext
  exact hx.symm.trans ((LieSubmodule.Quotient.mk_eq_zero _).2 hz)

private theorem exact_δ0_ι1 : LinearMap.range D.δ0 = LinearMap.ker (induced1 (ci K L)) := by
  ext u
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, c, hx, hc⟩ := D.lift0 q
    change induced1 (ci K L) (D.δ0 q) = 0
    rw [D.rep0 q x c hx hc, induced1_mk _ _ (z1_post _ c.2), class1_zero]
    exact ⟨x, hc.symm⟩
  · intro hu
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 K L (CZ K L)) u
    change induced1 (ci K L) (Submodule.Quotient.mk f) = 0 at hu
    rw [induced1_mk _ _ (z1_post _ f.2), class1_zero] at hu
    obtain ⟨x, hx⟩ := hu
    have hn : cochainMap1 (cp K L) (d01 K L L x) = d01 K L (CQ K L) (cp K L x) :=
      LinearMap.congr_fun (d01_nat (cp K L)) x
    let q : Z0 K L (CQ K L) := ⟨cp K L x, by
      change d01 K L (CQ K L) (cp K L x) = 0
      rw [← hn, hx]
      exact (row1 K L).zero f.1⟩
    exact ⟨q, D.rep0 q x f rfl hx.symm⟩

set_option maxHeartbeats 800000 in
private theorem exact_ι1_π1 :
    LinearMap.range (induced1 (ci K L)) = LinearMap.ker (induced1 (cp K L)) := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 K L (CZ K L)) v
    change induced1 (cp K L) (induced1 (ci K L) (Submodule.Quotient.mk a)) = 0
    have hi := z1_post (ci K L) a.2
    have hp := z1_post (cp K L) hi
    rw [induced1_mk (ci K L) a hi,
      induced1_mk (cp K L) ⟨cochainMap1 (ci K L) a.1, hi⟩ hp, class1_zero]
    exact ⟨0, (map_zero _).trans ((row1 K L).zero a.1).symm⟩
  · intro hu
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 K L L) u
    change induced1 (cp K L) (Submodule.Quotient.mk f) = 0 at hu
    rw [induced1_mk _ _ (z1_post _ f.2), class1_zero] at hu
    obtain ⟨q, hq⟩ := hu
    obtain ⟨x, hx⟩ := (row0 K L).surj q
    change cp K L x = q at hx
    have hn : cochainMap1 (cp K L) (d01 K L L x) = d01 K L (CQ K L) (cp K L x) :=
      LinearMap.congr_fun (d01_nat (cp K L)) x
    obtain ⟨a, ha⟩ := ((row1 K L).ex (f.1 - d01 K L L x)).1 (by
      rw [map_sub, hn, hx, hq, sub_self])
    have hdf : d₁₂ K L L f.1 = 0 := f.2
    have hda : a ∈ Z1 K L (CZ K L) := by
      change d₁₂ K L (CZ K L) a = 0
      apply (row2 K L).inj
      calc
        cochainMap2 (ci K L) (d₁₂ K L (CZ K L) a) =
          d₁₂ K L L (cochainMap1 (ci K L) a) := LinearMap.congr_fun (d12_nat (ci K L)) a
        _ = cochainMap2 (ci K L) 0 := by rw [ha, map_sub, hdf, d01_sq, sub_self, map_zero]
    let aa : Z1 K L (CZ K L) := ⟨a, hda⟩
    refine ⟨Submodule.Quotient.mk aa, ?_⟩
    rw [induced1_mk _ _ (z1_post _ hda)]
    apply (Submodule.Quotient.eq _).2
    refine ⟨-x, ?_⟩
    change d01 K L L (-x) = cochainMap1 (ci K L) a - f.1
    rw [ha, map_neg]
    abel

private theorem exact_π1_δ1 : LinearMap.range (induced1 (cp K L)) = LinearMap.ker D.δ1 := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 K L L) v
    change D.δ1 (induced1 (cp K L) (Submodule.Quotient.mk a)) = 0
    rw [induced1_mk _ _ (z1_post _ a.2)]
    rw [D.rep1 _ a.1 0 ((z2_iff _).2 (map_zero _)) rfl ((map_zero _).trans a.2.symm),
      class2_zero]
    exact ⟨0, map_zero _⟩
  · intro hu
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 K L (CQ K L)) u
    change D.δ1 (Submodule.Quotient.mk f) = 0 at hu
    obtain ⟨g, c, hg, hc, hz⟩ := D.lift1 f
    rw [D.rep1 f g c ((z2_iff _).2 hz) hg hc, class2_zero] at hu
    obtain ⟨a, ha⟩ := hu
    have hn : cochainMap2 (ci K L) (d₁₂ K L (CZ K L) a) =
        d₁₂ K L L (cochainMap1 (ci K L) a) := LinearMap.congr_fun (d12_nat (ci K L)) a
    let b : Z1 K L L := ⟨g - cochainMap1 (ci K L) a, by
      change d₁₂ K L L _ = 0
      rw [map_sub, ← hn, ha, hc, sub_self]⟩
    refine ⟨Submodule.Quotient.mk b, ?_⟩
    rw [induced1_mk _ _ (z1_post _ b.2)]
    congr 1
    apply Subtype.ext
    change cochainMap1 (cp K L) (g - cochainMap1 (ci K L) a) = f.1
    rw [map_sub, hg, (row1 K L).zero, sub_zero]

private theorem exact_δ1_ι2 : LinearMap.range D.δ1 = LinearMap.ker (induced2 (ci K L)) := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 K L (CQ K L)) v
    obtain ⟨g, c, hg, hc, hz⟩ := D.lift1 f
    change induced2 (ci K L) (D.δ1 (Submodule.Quotient.mk f)) = 0
    rw [D.rep1 f g c ((z2_iff _).2 hz) hg hc]
    rw [induced2_mk _ _ _ ((z2_iff _).2 (z2_post _ hz)), class2_zero]
    exact ⟨g, hc.symm⟩
  · intro hu
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries2 K L (CZ K L)) u
    change induced2 (ci K L) (Submodule.Quotient.mk b) = 0 at hu
    obtain ⟨a, ha, hba⟩ := b.2
    have hab : (⟨twoCochainToAlt K L (CZ K L) a, (z2_iff _).2 ha⟩ : Z2 K L (CZ K L)) = b :=
      Subtype.ext hba
    rw [← hab] at hu ⊢
    rw [induced2_mk _ _ _ ((z2_iff _).2 (z2_post _ ha)), class2_zero] at hu
    obtain ⟨g, hg⟩ := hu
    let f : Z1 K L (CQ K L) := ⟨cochainMap1 (cp K L) g, by
      change d₁₂ K L (CQ K L) (cochainMap1 (cp K L) g) = 0
      have hn : cochainMap2 (cp K L) (d₁₂ K L L g) =
          d₁₂ K L (CQ K L) (cochainMap1 (cp K L) g) := LinearMap.congr_fun (d12_nat (cp K L)) g
      rw [← hn, hg]
      exact (row2 K L).zero a⟩
    exact ⟨Submodule.Quotient.mk f, D.rep1 f g a ((z2_iff _).2 ha) rfl hg.symm⟩

private theorem bijective_iff_zero :
    Function.Bijective (induced1 (cp K L)) ↔ induced1 (ci K L) = 0 ∧ D.δ1 = 0 := by
  change (Function.Injective _ ∧ Function.Surjective _) ↔ _
  rw [← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top, ← exact_ι1_π1,
    exact_π1_δ1 D, LinearMap.range_eq_bot, LinearMap.ker_eq_top]

private theorem bijective_iff_end :
    Function.Bijective (induced1 (cp K L)) ↔
      Function.Surjective D.δ0 ∧ Function.Injective (induced2 (ci K L)) := by
  rw [bijective_iff_zero D, ← LinearMap.range_eq_top, ← LinearMap.ker_eq_bot,
    exact_δ0_ι1 D, ← exact_δ1_ι2 D, LinearMap.ker_eq_top, LinearMap.range_eq_bot]

end CenterSequence

private theorem centerless (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (h : CZ K L = ⊥) :
    Subsingleton (Z0 K L (CZ K L)) ∧ Subsingleton (H1 K L (CZ K L)) ∧
      Subsingleton (H2 K L (CZ K L)) := by
  haveI : Subsingleton (CZ K L) := ⟨fun a b => by
    apply Subtype.ext
    have ha := (congrArg (fun S : LieIdeal K L => a.val ∈ S) h).mp a.2
    have hb := (congrArg (fun S : LieIdeal K L => b.val ∈ S) h).mp b.2
    exact ((LieSubmodule.mem_bot _).1 ha).trans ((LieSubmodule.mem_bot _).1 hb).symm⟩
  haveI : Subsingleton (L [⋀^Fin 2]→ₗ[K] CZ K L) :=
    ⟨fun a b => AlternatingMap.ext fun v => Subsingleton.elim (a v) (b v)⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem perfect (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (h : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤) : Subsingleton (H1 K L (CZ K L)) := by
  suffices hz : ∀ u : H1 K L (CZ K L), u = 0 from
    ⟨fun a b => (hz a).trans (hz b).symm⟩
  intro u
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 K L (CZ K L)) u
  have hb (x y : L) : f.1 ⁅x, y⁆ = 0 := by
    have hf : d₁₂ K L (CZ K L) f.1 = 0 := f.2
    have hh := congrArg (fun a : twoCochain K L (CZ K L) => a x y) hf
    rw [central_d12] at hh
    exact neg_eq_zero.mp hh
  let N : LieIdeal K L :=
    { (LinearMap.ker f.1) with
      lie_mem := fun {x y} _ => hb x y }
  have hle : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≤ N :=
    (LieSubmodule.lie_le_iff _ _ _).2 fun x _ y _ => hb x y
  rw [h] at hle
  have hz : f.1 = 0 := LinearMap.ext fun x => hle (LieSubmodule.mem_top x)
  exact (class1_zero f).2 ⟨0, (map_zero _).trans hz.symm⟩

namespace Heisenberg

private abbrev H := ℚ × ℚ × ℚ

private def br (u v : H) : H := (0, 0, u.1 * v.2.1 - u.2.1 * v.1)
private instance : Bracket H H := ⟨br⟩

private instance : LieRing H where
  add_lie u v w := by
    change br (u + v) w = br u w + br v w
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [br]
    · simp [br]
    change (u.1 + v.1) * w.2.1 - (u.2.1 + v.2.1) * w.1 =
      (u.1 * w.2.1 - u.2.1 * w.1) + (v.1 * w.2.1 - v.2.1 * w.1)
    ring
  lie_add u v w := by
    change br u (v + w) = br u v + br u w
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [br]
    · simp [br]
    change u.1 * (v.2.1 + w.2.1) - u.2.1 * (v.1 + w.1) =
      (u.1 * v.2.1 - u.2.1 * v.1) + (u.1 * w.2.1 - u.2.1 * w.1)
    ring
  lie_self u := by
    change br u u = 0
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · rfl
    change u.1 * u.2.1 - u.2.1 * u.1 = 0
    ring
  leibniz_lie u v w := by
    change br u (br v w) = br (br u v) w + br v (br u w)
    simp [br, Prod.mk_add_mk]

private instance : LieAlgebra ℚ H where
  lie_smul t u v := by
    change br u (t • v) = t • br u v
    apply Prod.ext _ (Prod.ext _ _)
    · change (0 : ℚ) = t * 0
      ring
    · change (0 : ℚ) = t * 0
      ring
    · change u.1 * (t * v.2.1) - u.2.1 * (t * v.1) =
        t * (u.1 * v.2.1 - u.2.1 * v.1)
      ring

private abbrev Z := LieAlgebra.center ℚ H
private abbrev Q := H ⧸ Z
private abbrev pi : H →ₗ⁅ℚ,H⁆ Q := LieSubmodule.Quotient.mk' Z

private def eX : H := (1, 0, 0)
private def eY : H := (0, 1, 0)
private def eZ : H := (0, 0, 1)

private theorem br_v (u v : H) : ⁅u, v⁆ = (u.1 * v.2.1 - u.2.1 * v.1) • eZ := by
  change br u v = _
  apply Prod.ext _ (Prod.ext _ _)
  · change (0 : ℚ) = _ * 0
    exact (mul_zero _).symm
  · change (0 : ℚ) = _ * 0
    exact (mul_zero _).symm
  · simp [br, eZ, smul_eq_mul]

private theorem br_xy : ⁅eX, eY⁆ = eZ := by
  rw [br_v]
  norm_num [eX, eY]

private theorem z_mem (u : H) : u ∈ Z ↔ u.1 = 0 ∧ u.2.1 = 0 := by
  rw [center_iff]
  constructor
  · intro h
    have hx := congrArg (fun w : H => w.2.2) (h eX)
    have hy := congrArg (fun w : H => w.2.2) (h eY)
    change 1 * u.2.1 - 0 * u.1 = 0 at hx
    change 0 * u.2.1 - 1 * u.1 = 0 at hy
    exact ⟨by simpa using hy, by simpa using hx⟩
  · rintro ⟨hx, hy⟩ v
    simp [br_v, hx, hy]

private theorem pi_lie_zero (u : H) (q : Q) : ⁅u, q⁆ = 0 := by
  obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Z q
  rw [← pi.map_lie, LieSubmodule.Quotient.mk_eq_zero]
  exact (z_mem _).2 ⟨rfl, rfl⟩

private def derivation (u v : H) : H →ₗ[ℚ] H where
  toFun w := (w.1 * u.1 + w.2.1 * v.1, w.1 * u.2.1 + w.2.1 * v.2.1,
    w.2.2 * (u.1 + v.2.1))
  map_add' x y := by
    apply Prod.ext _ (Prod.ext _ _)
    all_goals simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' t x := by
    apply Prod.ext _ (Prod.ext _ _)
    all_goals change _ = (t : ℚ) * _; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private theorem derivation_closed (u v : H) : d₁₂ ℚ H H (derivation u v) = 0 := by
  apply tw_ext
  intro x y
  rw [d₁₂_apply_apply]
  change br x (derivation u v y) - br y (derivation u v x) -
    derivation u v (br x y) = 0
  apply Prod.ext _ (Prod.ext _ _)
  all_goals simp only [br, derivation, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]; ring

private theorem decomp (w : H) : w = w.1 • eX + w.2.1 • eY + w.2.2 • eZ := by
  apply Prod.ext _ (Prod.ext _ _)
  · change _ = w.1 * 1 + w.2.1 * 0 + w.2.2 * 0
    ring
  · change _ = w.1 * 0 + w.2.1 * 1 + w.2.2 * 0
    ring
  · change _ = w.1 * 0 + w.2.1 * 0 + w.2.2 * 1
    ring

private theorem lift_cocycle (f : oneCochain ℚ H Q)
    (hf : d₁₂ ℚ H Q f = 0) :
    ∃ g : oneCochain ℚ H H, d₁₂ ℚ H H g = 0 ∧ cochainMap1 pi g = f := by
  obtain ⟨u, hu⟩ := LieSubmodule.Quotient.surjective_mk' Z (f eX)
  obtain ⟨v, hv⟩ := LieSubmodule.Quotient.surjective_mk' Z (f eY)
  have hz : f eZ = 0 := by
    have hh := congrArg (fun a : twoCochain ℚ H Q => a eX eY) hf
    rw [d₁₂_apply_apply, pi_lie_zero, pi_lie_zero, br_xy, sub_self, zero_sub] at hh
    exact neg_eq_zero.mp hh
  refine ⟨derivation u v, derivation_closed u v, LinearMap.ext fun w => ?_⟩
  have hx : pi (derivation u v eX) = f eX := by
    rw [← hu, ← sub_eq_zero, ← map_sub, LieSubmodule.Quotient.mk_eq_zero, z_mem]
    change 1 * u.1 + 0 * v.1 - u.1 = 0 ∧ 1 * u.2.1 + 0 * v.2.1 - u.2.1 = 0
    constructor <;> ring
  have hy : pi (derivation u v eY) = f eY := by
    rw [← hv, ← sub_eq_zero, ← map_sub, LieSubmodule.Quotient.mk_eq_zero, z_mem]
    change 0 * u.1 + 1 * v.1 - v.1 = 0 ∧ 0 * u.2.1 + 1 * v.2.1 - v.2.1 = 0
    constructor <;> ring
  have hZ : pi (derivation u v eZ) = 0 := by
    rw [LieSubmodule.Quotient.mk_eq_zero, z_mem]
    change 0 * u.1 + 0 * v.1 = 0 ∧ 0 * u.2.1 + 0 * v.2.1 = 0
    constructor <;> ring
  conv_lhs => rw [decomp w]
  conv_rhs => rw [decomp w]
  simp only [post1v, map_add, map_smul, hx, hy, hz, hZ]

private theorem linear_ext {M : Type} [AddCommGroup M] [Module ℚ M]
    {f g : H →ₗ[ℚ] M} (hx : f eX = g eX) (hy : f eY = g eY) (hz : f eZ = g eZ) : f = g := by
  apply LinearMap.ext
  intro w
  conv_lhs => rw [decomp w]
  conv_rhs => rw [decomp w]
  simp only [map_add, map_smul, hx, hy, hz]

private theorem central_coboundary (f : Z1 ℚ H Z) :
    ∃ u : H, d01 ℚ H H u = cochainMap1 (ci ℚ H) f.1 := by
  have hz : f.1 eZ = 0 := by
    have hf : d₁₂ ℚ H Z f.1 = 0 := f.2
    have hh := congrArg (fun a : twoCochain ℚ H Z => a eX eY) hf
    rw [central_d12, br_xy] at hh
    exact neg_eq_zero.mp hh
  let t : ℚ := (f.1 eX).1.2.2
  let s : ℚ := (f.1 eY).1.2.2
  let u : H := (-s, t, 0)
  refine ⟨u, linear_ext ?_ ?_ ?_⟩
  · obtain ⟨h₁, h₂⟩ := (z_mem _).1 (f.1 eX).2
    refine Prod.ext h₁.symm (Prod.ext h₂.symm ?_)
    change 1 * t - 0 * (-s) = t
    ring
  · obtain ⟨h₁, h₂⟩ := (z_mem _).1 (f.1 eY).2
    refine Prod.ext h₁.symm (Prod.ext h₂.symm ?_)
    change 0 * t - 1 * (-s) = s
    ring
  · rw [post1v, hz, map_zero, d01v]
    change br eZ u = 0
    simp [br, eZ, u]

private theorem induced1_zero : induced1 (ci ℚ H) = 0 := by
  apply LinearMap.ext
  intro u
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 ℚ H Z) u
  change induced1 (ci ℚ H) (Submodule.Quotient.mk f) = 0
  rw [induced1_mk _ _ (z1_post _ f.2), class1_zero]
  exact central_coboundary f

private theorem induced1_surj : Function.Surjective (induced1 (cp ℚ H)) := by
  intro u
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries1 ℚ H Q) u
  obtain ⟨g, hg, hgf⟩ := lift_cocycle f.1 f.2
  let b : Z1 ℚ H H := ⟨g, hg⟩
  refine ⟨Submodule.Quotient.mk b, ?_⟩
  rw [induced1_mk _ _ (z1_post _ b.2)]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hgf)

private theorem triv_δ1 (D : Connections ℚ H) : D.δ1 = 0 := by
  apply LinearMap.ker_eq_top.1
  rw [← exact_π1_δ1 D]
  exact LinearMap.range_eq_top.2 induced1_surj

private theorem bij_δ0 (D : Connections ℚ H) : Function.Bijective D.δ0 := by
  refine ⟨connecting0_injective D, LinearMap.range_eq_top.1 ?_⟩
  rw [exact_δ0_ι1 D, induced1_zero, LinearMap.ker_zero]

private theorem bij_π1 (D : Connections ℚ H) : Function.Bijective (induced1 (cp ℚ H)) :=
  (bijective_iff_zero D).2 ⟨induced1_zero, triv_δ1 D⟩

private theorem center_nonzero : Z ≠ ⊥ := by
  intro hz
  have h : eZ ∈ (⊥ : LieIdeal ℚ H) := hz ▸ (z_mem eZ).2 ⟨rfl, rfl⟩
  have he := congrArg (fun x : H => x.2.2) ((LieSubmodule.mem_bot _).1 h)
  change (1 : ℚ) = 0 at he
  exact one_ne_zero he

private theorem h1_nontrivial (D : Connections ℚ H) : Nontrivial (H1 ℚ H Z) := by
  let q : Z0 ℚ H Q := ⟨pi eX, LinearMap.ext fun x => pi_lie_zero x (pi eX)⟩
  have hq : q ≠ 0 := by
    intro h
    have hz : pi eX = 0 := congrArg (fun x : Z0 ℚ H Q => x.1) h
    exact one_ne_zero ((z_mem eX).1 ((LieSubmodule.Quotient.mk_eq_zero _).1 hz)).1
  exact nontrivial_of_ne (D.δ0 q) (D.δ0 0) (fun h => hq (connecting0_injective D h))

private def axis : ℚ →ₗ[ℚ] Z where
  toFun t := ⟨(0, 0, t), (z_mem _).2 ⟨rfl, rfl⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change ((0, 0, x + y) : H) = (0, 0, x) + (0, 0, y)
    simp [Prod.mk_add_mk]
  map_smul' t x := by
    apply Subtype.ext
    change ((0, 0, t * x) : H) = t • (0, 0, x)
    simp [Prod.smul_mk, smul_eq_mul]

private def detXZ (x y : H) : ℚ := x.1 * y.2.2 - x.2.2 * y.1

private def example2 : twoCochain ℚ H Z := by
  refine ⟨LinearMap.mk₂ ℚ (fun x y => axis (detXZ x y)) ?_ ?_ ?_ ?_, ?_⟩
  · intro x u y
    rw [← map_add]
    congr 1
    simp only [detXZ, Prod.fst_add, Prod.snd_add]
    ring
  · intro t x y
    rw [← map_smul]
    congr 1
    simp only [detXZ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro x y v
    rw [← map_add]
    congr 1
    simp only [detXZ, Prod.fst_add, Prod.snd_add]
    ring
  · intro t x y
    rw [← map_smul]
    congr 1
    simp only [detXZ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro x
    change axis (detXZ x x) = 0
    have hh : detXZ x x = 0 := by unfold detXZ; ring
    rw [hh, map_zero]

private theorem example2v (x y : H) : example2 x y = axis (detXZ x y) := rfl

private theorem example2_closed : d₂₃ ℚ H Z example2 = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
  rw [d₂₃_apply]
  simp only [LieModule.IsTrivial.trivial, sub_self, add_zero, zero_sub, example2v]
  rw [← map_neg, ← map_add, ← map_sub]
  have hh : -detXZ (br x y) z + detXZ (br x z) y - detXZ (br y z) x = 0 := by
    simp only [detXZ, br, zero_mul, zero_sub]
    ring
  exact (congrArg axis hh).trans axis.map_zero

private theorem h2_nontrivial : Nontrivial (H2 ℚ H Z) := by
  refine nontrivial_of_ne (Submodule.Quotient.mk
    ⟨twoCochainToAlt ℚ H Z example2, (z2_iff _).2 example2_closed⟩) 0 ?_
  intro h
  obtain ⟨f, hf⟩ := (class2_zero _ _).1 h
  have hh := congrArg (fun a : twoCochain ℚ H Z => a eX eZ) hf
  rw [central_d12, example2v] at hh
  have hz : ⁅eX, eZ⁆ = 0 := by
    change br eX eZ = 0
    simp [br, eX, eZ]
  rw [hz, map_zero, neg_zero] at hh
  have he := congrArg (fun x : Z => x.1.2.2) hh
  change (0 : ℚ) = 1 * 1 - 0 * 0 at he
  norm_num at he

end Heisenberg

end

end OMA.Mo144260

open OMA.Mo144260 OMA.S_mo_144260 LieModule.Cohomology

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_144260.main := by
  refine ⟨?_, ?_, ?_, centerless, perfect, ?_⟩
  · intro R L _ _ _
    exact ⟨inferInstance, LinearMap.ker_eq_top.2 central_d01,
      LinearMap.range_eq_bot.2 central_d01, central_d12⟩
  · intro K L _ _ _
    exact ⟨(row0 K L).inj, (row0 K L).surj, (row0 K L).range_ker,
      (row1 K L).inj, (row1 K L).surj, (row1 K L).range_ker,
      (row2 K L).inj, (row2 K L).surj, (row2 K L).range_ker,
      d01_nat (ci K L), d01_nat (cp K L), d12_nat (ci K L), d12_nat (cp K L),
      d23_nat (ci K L), d23_nat (cp K L)⟩
  · intro K L _ _ _
    obtain ⟨D⟩ := connections K L
    refine ⟨induced0 (ci K L), induced0 (cp K L), D.δ0,
      induced1 (ci K L), induced1 (cp K L), D.δ1, induced2 (ci K L), ?_⟩
    exact ⟨fun _ => rfl, fun _ => rfl, D.rep0,
      induced1_mk (ci K L), induced1_mk (cp K L), D.rep1, induced2_mk (ci K L),
      center_ι0_bij K L, center_π0_zero K L, connecting0_injective D,
      exact_δ0_ι1 D, exact_ι1_π1, exact_π1_δ1 D, exact_δ1_ι2 D,
      bijective_iff_end D, bijective_iff_zero D⟩
  · let H := Heisenberg.H
    refine ⟨H, inferInstanceAs (LieRing Heisenberg.H),
      inferInstanceAs (LieAlgebra ℚ Heisenberg.H), ?_⟩
    obtain ⟨D⟩ := connections ℚ Heisenberg.H
    exact ⟨Heisenberg.center_nonzero, Heisenberg.h1_nontrivial D, Heisenberg.h2_nontrivial,
      D.δ0, induced1 (ci ℚ Heisenberg.H), induced1 (cp ℚ Heisenberg.H), D.δ1,
      induced1_mk (ci ℚ Heisenberg.H), induced1_mk (cp ℚ Heisenberg.H),
      Heisenberg.bij_δ0 D, Heisenberg.induced1_zero, Heisenberg.triv_δ1 D, Heisenberg.bij_π1 D⟩
