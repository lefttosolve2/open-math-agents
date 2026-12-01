import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2
import Mathlib

/-!
# Finite ordinary-quotient bounds for Cohen–Lenstra R2.H2

I construct the bounds using a finite kernel sieve and the abelian extension
count. Credit to Cohen and Lenstra, Melanie Matchett Wood, and Will Sawin for
the underlying methods and to the Mathlib contributors for the base library.
Syxtek (@Atlascassiel). The arithmetic hypothesis R2.H1 remains open.
-/

/-
# Integer generators and relations for a product of cyclic groups

Coordinatewise reduction of integer vectors modulo n_i has kernel the
integer vectors with ith coordinate divisible by n_i. A homomorphism
from the free integer generators lifts through any surjection. If every
n_i is divisible by p, maps into a group killed by p vanish on the relations.
-/

namespace Syxtek.CohenLenstra.IntegerPresentation

open scoped BigOperators

variable {ι : Type*}

def residues (n : ι → ℕ) : (ι → ℤ) →+ ((i : ι) → ZMod (n i)) where
  toFun x i := (x i : ZMod (n i))
  map_zero' := by ext i; exact Int.cast_zero
  map_add' x y := by ext i; exact Int.cast_add _ _

def relations (n : ι → ℕ) : (ι → ℤ) →+ (ι → ℤ) where
  toFun x i := (n i : ℤ) * x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

theorem residues_surjective (n : ι → ℕ) : Function.Surjective (residues n) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  exact ⟨x,funext hx⟩

theorem relations_injective (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) :
    Function.Injective (relations n) := by
  intro x y h
  funext i
  have hi : (n i : ℤ) * x i = n i * y i := congrFun h i
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (hn i)) hi

theorem range_relations (n : ι → ℕ) : (relations n).range = (residues n).ker := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    apply funext
    intro i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨z i,rfl⟩
  · intro hx
    have hc (i : ι) : (n i : ℤ) ∣ x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (show residues n x = 0 from hx) i)
    choose z hz using hc
    exact ⟨z, funext fun i => (hz i).symm⟩

theorem kill_relations {E : Type*} [AddCommGroup E] (p : ℕ)
    (killed : ∀ e : E, (p : ℤ) • e = 0) (n : ι → ℕ) (hn : ∀ i, p ∣ n i)
    (d : (ι → ℤ) →+ E) : d.comp (relations n) = 0 := by
  choose m hm using hn
  ext x
  let y : ι → ℤ := fun i => (m i : ℤ)*x i
  have hy : relations n x = (p : ℤ) • y := by
    funext i
    change (n i : ℤ) * x i = (p : ℤ) * ((m i : ℤ) * x i)
    rw [hm, Nat.cast_mul,mul_assoc]
  change d (relations n x) = 0
  rw [hy,map_zsmul,killed]

/-- Choose lifts for each coordinate generator and extend by integer
linearity. No splitting of the map q on its whole target is required. -/
theorem lift_free_generators [Fintype ι] {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (q : H →+ G) (hq : Function.Surjective q) (f : (ι → ℤ) →+ G) :
    ∃ F : (ι → ℤ) →+ H, ∀ x, q (F x) = f x := by
  classical
  let basis (i : ι) : ι → ℤ := Pi.single i 1
  choose a ha using fun i => hq (f (basis i))
  let F : (ι → ℤ) →+ H :=
    { toFun := fun x => ∑ i, x i • a i
      map_zero' := by simp
      map_add' := fun x y => by simp [add_zsmul,Finset.sum_add_distrib] }
  have expand (x : ι → ℤ) : (∑ i, x i • basis i) = x := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [basis,Pi.smul_apply]
    · intro i _ hij
      simp [basis,Pi.smul_apply,hij.symm]
    · simp
  refine ⟨F, fun x => ?_⟩
  change q (∑ i, x i • a i) = f x
  calc
    _ = ∑ i, x i • f (basis i) := by simp [map_sum,map_zsmul,ha]
    _ = f (∑ i, x i • basis i) := by simp only [map_sum,map_zsmul]
    _ = f x := congrArg f (expand x)

end Syxtek.CohenLenstra.IntegerPresentation

/-
# A free presentation adapted to elementary kernels

Every finite abelian p-group has a free integer presentation in which all
relations are multiples of p. This is what makes the relation data of an
extension by a group of exponent p independent of the generator lifts.
-/

namespace Syxtek.CohenLenstra.IntegerPresentation

theorem finite_p_group_presentation (p : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] [Finite G] (hg : IsPGroup p G) :
    ∃ (ι : Type) (_ : Fintype ι) (f : (ι → ℤ) →+ Additive G) (s : (ι → ℤ) →+ (ι → ℤ)),
      Function.Surjective f ∧ Function.Injective s ∧ s.range = f.ker ∧
      ∀ (E : Type) [AddCommGroup E], (∀ a : E, (p : ℤ) • a = 0) →
        ∀ d : (ι → ℤ) →+ E, d.comp s = 0 := by
  classical
  obtain ⟨ι,_,n,hn,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hd (i : ι) : p ∣ n i := by
    let C (i : ι) := Multiplicative (ZMod (n i))
    let q := Pi.evalMonoidHom C i
    have hq : Function.Surjective q := by
      intro a
      exact ⟨Pi.mulSingle i a, Pi.mulSingle_eq_same i a⟩
    have hgi := hg.of_surjective (q.comp e.toMonoidHom) (hq.comp e.surjective)
    have : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    have hc : Nat.card (C i) = n i := by
      change Nat.card (ZMod (n i)) = n i
      rw [Nat.card_eq_fintype_card,ZMod.card]
    obtain ⟨k,hk⟩ := hgi.exists_card_eq
    have hni := hc.symm.trans hk
    cases k with
    | zero => have := hn i; rw [hni,pow_zero] at this; omega
    | succ t => rw [hni,pow_succ]; exact dvd_mul_left _ _
  let ea : Additive G ≃+ ((i : ι) → ZMod (n i)) :=
    (e.trans (MulEquiv.piMultiplicative (fun i => ZMod (n i))).symm).toAdditive
  let f := ea.symm.toAddMonoidHom.comp (residues n)
  refine ⟨ι,inferInstance,f,relations n,ea.symm.surjective.comp (residues_surjective n),
    relations_injective n (fun i => (Nat.zero_lt_of_lt (hn i)).ne'),?_,?_⟩
  · rw [range_relations]
    ext x
    change residues n x = 0 ↔ ea.symm (residues n x) = 0
    exact ea.symm.map_eq_zero_iff.symm
  · intro E _ hE d
    exact kill_relations p hE n hd d

end Syxtek.CohenLenstra.IntegerPresentation

/-
# An abelian extension constructed from its relations

Let s present the relations of an abelian group G on a group L of
generators. For a map c from the relation group to E, quotient L × E by
the pairs (s z, -c z). If s is injective, E embeds and is exactly the
kernel of the map to G. The chosen lifts of the generators recover c.
-/

namespace Syxtek.CohenLenstra.ExtensionPresentation

variable {L G E : Type*} [AddCommGroup L] [AddCommGroup G] [AddCommGroup E]

abbrev Middle (s : L →+ L) (c : L →+ E) := (L × E) ⧸ (s.prod (-c)).range

def includeKernel (s : L →+ L) (c : L →+ E) : E →+ Middle s c :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.inr L E)

def liftGenerators (s : L →+ L) (c : L →+ E) : L →+ Middle s c :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.inl L E)

theorem lift_relation (s : L →+ L) (c : L →+ E) (z : L) :
    liftGenerators s c (s z) = includeKernel s c (c z) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨z, ?_⟩
  change (s z,-c z) = ((s z,0) : L × E) - (0,c z)
  simp

theorem includeKernel_injective (s : L →+ L) (hs : Function.Injective s) (c : L →+ E) :
    Function.Injective (includeKernel s c) := by
  have trivial (a : E) (ha : includeKernel s c a = 0) : a = 0 := by
    obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff (N := (s.prod (-c)).range) (0,a)).mp ha
    have hz0 : z = 0 := hs ((congrArg Prod.fst hz).trans (map_zero s).symm)
    have he : -c z = a := congrArg Prod.snd hz
    simpa only [hz0,map_zero,neg_zero] using he.symm
  intro a b hab
  apply sub_eq_zero.mp
  apply trivial
  rw [map_sub,hab,sub_self]

def projection (f : L →+ G) (s : L →+ L) (hf : s.range ≤ f.ker) (c : L →+ E) :
    Middle s c →+ G :=
  QuotientAddGroup.lift _ (f.comp (AddMonoidHom.fst L E)) (by
    rintro _ ⟨z,rfl⟩
    exact hf ⟨z,rfl⟩)

theorem projection_surjective (f : L →+ G) (hf : Function.Surjective f) (s : L →+ L)
    (hs : s.range ≤ f.ker) (c : L →+ E) : Function.Surjective (projection f s hs c) := by
  intro g
  obtain ⟨l,hl⟩ := hf g
  exact ⟨liftGenerators s c l,hl⟩

theorem ker_projection (f : L →+ G) (s : L →+ L) (h : s.range = f.ker) (c : L →+ E) :
    (projection f s h.le c).ker = (includeKernel s c).range := by
  ext x
  obtain ⟨⟨l,a⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (s.prod (-c)).range x
  constructor
  · intro hx
    have hl : l ∈ f.ker := hx
    obtain ⟨t,ht⟩ := h.ge hl
    subst l
    refine ⟨a+c t, ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨-t, ?_⟩
    change (s (-t),-(c (-t))) = ((0,a+c t) : L × E) - (s t,a)
    ext <;> simp [add_sub_cancel_left]
  · rintro ⟨a,ha⟩
    rw [← ha]
    change f 0 = 0
    exact map_zero f

end Syxtek.CohenLenstra.ExtensionPresentation

/-
# Classifying extensions from lifted generators

Fix a presentation of G with generator group L and relation map s. If
the generators lift to an abelian extension of G by E, the values of
the lifted relations give a model for that extension. When all maps
from L to E kill s, these values are independent of the chosen lift.
-/

namespace Syxtek.CohenLenstra.ExtensionPresentation

variable {L G E H : Type*} [AddCommGroup L] [AddCommGroup G] [AddCommGroup E] [AddCommGroup H]

def sequence (f : L →+ G) (hf : Function.Surjective f) (s : L →+ L)
    (hs : Function.Injective s) (h : s.range = f.ker) (c : L →+ E) :
    AddGroupExtension E (Middle s c) G where
  inl := includeKernel s c
  rightHom := projection f s h.le c
  inl_injective := includeKernel_injective s hs c
  range_inl_eq_ker_rightHom := (ker_projection f s h c).symm
  rightHom_surjective := projection_surjective f hf s h.le c

private lemma factor_into_kernel (T : AddGroupExtension E H G) (b : L →+ H)
    (hb : ∀ x, T.rightHom (b x) = 0) : ∃ d : L →+ E, ∀ x, b x = T.inl (d x) := by
  let e := AddEquiv.ofBijective T.inl.rangeRestrict
    ⟨fun _ _ he => T.inl_injective (congrArg Subtype.val he), T.inl.rangeRestrict_surjective⟩
  let br := b.codRestrict T.inl.range (fun x => T.range_inl_eq_ker_rightHom.ge (hb x))
  refine ⟨e.symm.toAddMonoidHom.comp br, fun x => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (br x))).symm

/-- A lift always gives a relation map, because each lifted relation
projects to zero in G. -/
theorem exists_relation_map (T : AddGroupExtension E H G) (f : L →+ G) (s : L →+ L)
    (h : s.range ≤ f.ker) (F : L →+ H) (covers : ∀ x, T.rightHom (F x) = f x) :
    ∃ c : L →+ E, ∀ z, F (s z) = T.inl (c z) := by
  apply factor_into_kernel T (F.comp s)
  intro x
  rw [AddMonoidHom.comp_apply,covers]
  exact h ⟨x,rfl⟩

/-- A lift whose relations have values c identifies the given extension
with the quotient constructed from c. The isomorphism fixes both ends. -/
noncomputable def equivOfLift (f : L →+ G) (hf : Function.Surjective f) (s : L →+ L)
    (hs : Function.Injective s) (h : s.range = f.ker) (c : L →+ E)
    (T : AddGroupExtension E H G) (F : L →+ H)
    (covers : ∀ x, T.rightHom (F x) = f x) (rel : ∀ z, F (s z) = T.inl (c z)) :
    (sequence f hf s hs h c).Equiv T := by
  let b := F.coprod T.inl
  have hb : (s.prod (-c)).range ≤ b.ker := by
    rintro _ ⟨z,rfl⟩
    change F (s z) + T.inl (-(c z)) = 0
    rw [rel,map_neg,add_neg_cancel]
  let g := QuotientAddGroup.lift _ b hb
  apply AddGroupExtension.Equiv.ofAddMonoidHom g
  · ext a
    change F 0 + T.inl a = T.inl a
    rw [map_zero,zero_add]
  · apply AddMonoidHom.ext
    intro a
    obtain ⟨⟨l,e⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (s.prod (-c)).range a
    change T.rightHom (F l + T.inl e) = f l
    rw [map_add,covers,T.rightHom_inl,add_zero]

theorem relation_map_unique (T : AddGroupExtension E H G) (f : L →+ G) (s : L →+ L)
    (kill : ∀ d : L →+ E, d.comp s = 0) (F₁ F₂ : L →+ H)
    (cover₁ : ∀ x, T.rightHom (F₁ x) = f x) (cover₂ : ∀ x, T.rightHom (F₂ x) = f x)
    (c₁ c₂ : L →+ E) (rel₁ : ∀ z, F₁ (s z) = T.inl (c₁ z))
    (rel₂ : ∀ z, F₂ (s z) = T.inl (c₂ z)) : c₁ = c₂ := by
  obtain ⟨d,hd⟩ := factor_into_kernel T (F₁-F₂) (fun x => by
    change T.rightHom (F₁ x - F₂ x) = 0
    rw [map_sub,cover₁,cover₂,sub_self])
  ext z
  apply T.inl_injective
  apply sub_eq_zero.mp
  rw [← rel₁,← rel₂]
  change (F₁-F₂) (s z) = 0
  rw [hd, show d (s z) = 0 from DFunLike.congr_fun (kill d) z, map_zero]

/-- Distinct relation maps give inequivalent extensions with fixed endpoints. -/
theorem relation_eq_of_equiv (f : L →+ G) (hf : Function.Surjective f) (s : L →+ L)
    (hs : Function.Injective s) (h : s.range = f.ker)
    (kill : ∀ d : L →+ E, d.comp s = 0) (c₁ c₂ : L →+ E)
    (e : (sequence f hf s hs h c₁).Equiv (sequence f hf s hs h c₂)) : c₁ = c₂ := by
  apply relation_map_unique (sequence f hf s hs h c₂) f s kill
    (e.toAddEquiv.toAddMonoidHom.comp (liftGenerators s c₁)) (liftGenerators s c₂)
  · intro x
    exact e.rightHom_map (liftGenerators s c₁ x)
  · intro x
    rfl
  · intro z
    change e (liftGenerators s c₁ (s z)) = includeKernel s c₂ (c₁ z)
    rw [lift_relation]
    exact e.map_inl (c₁ z)
  · exact lift_relation s c₂

end Syxtek.CohenLenstra.ExtensionPresentation

/-
# Counts of cyclic quotients from torsion

Finite abelian duality identifies characters of order dividing n with
n-torsion. For a target of prime order every nontrivial map is surjective.
-/

namespace Syxtek.CohenLenstra

open scoped Classical

private noncomputable def charactersInRoots (n : ℕ) (A : Type*) [CommGroup A] :
    (A →* rootsOfUnity n ℂ) ≃ {f : A →* ℂˣ // ∀ x, (f x)^n = 1} where
  toFun f := ⟨(rootsOfUnity n ℂ).subtype.comp f, fun x => (f x).property⟩
  invFun f := f.val.codRestrict (rootsOfUnity n ℂ) f.property
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

theorem card_characters_in_roots (n : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* rootsOfUnity n ℂ) = Nat.card (powMonoidHom n : A →* A).ker := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
  let tr : {f : A →* ℂˣ // ∀ x, (f x)^n = 1} ≃
      (powMonoidHom n : A →* A).ker :=
    Equiv.subtypeEquiv e.toEquiv (fun x => by
      change (∀ a, (x a)^n = 1) ↔ (e x)^n = 1
      rw [← map_pow, e.map_eq_one_iff]
      exact ⟨fun h => MonoidHom.ext (fun a => by simpa using h a),
        fun h a => by simpa using congrArg (fun f : A →* ℂˣ => f a) h⟩)
  exact Nat.card_congr ((charactersInRoots n A).trans tr)

/-- This includes the numbers of surjections to a cyclic group of order
three that enter the degree-zero field moment. -/
theorem card_surjections_prime (p : ℕ) [Fact p.Prime] (A G : Type*)
    [CommGroup A] [Finite A] [CommGroup G] [Finite G] (hG : Nat.card G = p) :
    Nat.card {f : A →* G // Function.Surjective f} =
      Nat.card (powMonoidHom p : A →* A).ker - 1 := by
  classical
  have hp := (Fact.out : p.Prime)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact (Nat.card G).Prime := ⟨hG ▸ hp⟩
  let : Nontrivial G := (Finite.one_lt_card_iff_nontrivial (α := G)).mp (hG ▸ hp.one_lt)
  let : Finite (A →* G) :=
    Finite.of_injective (fun f : A →* G => (f : A → G)) DFunLike.coe_injective
  let : Fintype (A →* G) := Fintype.ofFinite _
  have hs (f : A →* G) : Function.Surjective f ↔ f ≠ 1 := by
    constructor
    · intro h h1
      exact top_ne_bot ((MonoidHom.range_eq_top.mpr h).symm.trans (MonoidHom.range_eq_bot_iff.mpr h1))
    · intro h
      rcases f.range.eq_bot_or_eq_top_of_prime_card with hb | ht
      · exact (h (MonoidHom.range_eq_bot_iff.mp hb)).elim
      · exact MonoidHom.range_eq_top.mp ht
  have hcard : Nat.card {f : A →* G // Function.Surjective f} = Nat.card (A →* G) - 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hs)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let e := mulEquivOfPrimeCardEq hG (Complex.card_rootsOfUnity p)
  rw [hcard, Nat.card_congr e.monoidHomCongrRightEquiv, card_characters_in_roots]

end Syxtek.CohenLenstra

/-
# Extending an ordinary quotient by a cyclic factor of prime order

A lift of a surjection f to a product B × C is surjective precisely when
its second coordinate is nontrivial on ker f, if C has prime order.
The excluded coordinates are exactly the characters factoring through B.
-/

namespace Syxtek.CohenLenstra

open scoped Classical BigOperators

private abbrev Onto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

local instance elementaryFiniteHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- Pullback along a surjection identifies maps on its target with maps
on its source that kill the kernel. -/
noncomputable def homEquivKillingKernel {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (hf : Function.Surjective f) :
    (B →* C) ≃ {g : A →* C // f.ker ≤ g.ker} where
  toFun h := ⟨h.comp f, fun x hx => by
    change h (f x) = 1
    rw [show f x = 1 from hx, map_one]⟩
  invFun g := (QuotientGroup.lift f.ker g.val g.property).comp
    (QuotientGroup.liftEquiv f.ker hf rfl).symm.toMonoidHom
  left_inv h := by
    ext b
    obtain ⟨x, rfl⟩ := hf b
    let e := QuotientGroup.liftEquiv f.ker hf rfl
    have hn : f.ker ≤ (h.comp f).ker := fun y hy => by
      change h (f y) = 1
      rw [show f y = 1 from hy, map_one]
    change QuotientGroup.lift f.ker (h.comp f) hn (e.symm (f x)) = h (f x)
    rw [show e.symm (f x) = (x : A ⧸ f.ker) from e.symm_apply_apply (x : A ⧸ f.ker)]
    rfl
  right_inv g := by
    apply Subtype.ext
    ext x
    let e := QuotientGroup.liftEquiv f.ker hf rfl
    change QuotientGroup.lift f.ker g.val g.property (e.symm (f x)) = g.val x
    rw [show e.symm (f x) = (x : A ⧸ f.ker) from e.symm_apply_apply (x : A ⧸ f.ker)]
    rfl

theorem prod_surjective_iff {A B C : Type*} [Group A] [Group B] [Group C] [Finite C]
    (hp : (Nat.card C).Prime) (f : A →* B) (g : A →* C) :
    Function.Surjective (f.prod g) ↔ Function.Surjective f ∧ ¬ f.ker ≤ g.ker := by
  let : Fact (Nat.card C).Prime := ⟨hp⟩
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨a, ha⟩ := h (b, 1)
      exact ⟨a, congrArg Prod.fst ha⟩
    · intro hk
      obtain ⟨c, hc⟩ := exists_ne (1 : C)
      obtain ⟨a, ha⟩ := h (1, c)
      exact hc ((congrArg Prod.snd ha).symm.trans (hk (congrArg Prod.fst ha)))
  · rintro ⟨hf, hk⟩ ⟨b,c⟩
    let r := g.comp f.ker.subtype
    have hr : Function.Surjective r := by
      rcases r.range.eq_bot_or_eq_top_of_prime_card with h | h
      · exfalso
        apply hk
        intro x hx
        exact congrArg (fun v : f.ker →* C => v ⟨x,hx⟩) (MonoidHom.range_eq_bot_iff.mp h)
      · exact MonoidHom.range_eq_top.mp h
    obtain ⟨x,hx⟩ := hf b
    obtain ⟨z,hz⟩ := hr ((g x)⁻¹*c)
    change g z = (g x)⁻¹*c at hz
    refine ⟨x*z, Prod.ext ?_ ?_⟩
    · change f (x*z) = b
      rw [map_mul, show f z = 1 from z.property, mul_one, hx]
    · change g (x*z) = c
      rw [map_mul, hz, mul_inv_cancel_left]

/-- All source groups in this finite counting identity may be nonabelian. -/
theorem card_surjections_prod_prime (A B C : Type*) [Group A] [Group B] [Group C]
    [Finite A] [Finite B] [Finite C] (hp : (Nat.card C).Prime) :
    Nat.card (Onto A (B × C)) =
      Nat.card (Onto A B) * (Nat.card (A →* C) - Nat.card (B →* C)) := by
  classical
  let E := Onto A B
  let Good (f : E) := {g : A →* C // ¬ f.val.ker ≤ g.ker}
  let eqv : Onto A (B × C) ≃ Σ f : E, Good f :=
    { toFun := fun h => by
        let f := (MonoidHom.fst B C).comp h.val
        let g := (MonoidHom.snd B C).comp h.val
        have hsurj : Function.Surjective (f.prod g) := by
          simpa [f, g] using h.property
        have a := (prod_surjective_iff hp f g).mp hsurj
        exact ⟨⟨f, a.1⟩, ⟨g, a.2⟩⟩
      invFun := fun ⟨f,g⟩ => ⟨f.val.prod g.val,
        (prod_surjective_iff hp f.val g.val).mpr ⟨f.property,g.property⟩⟩
      left_inv := fun h => Subtype.ext (MonoidHom.prod_unique h.val)
      right_inv := fun ⟨f,g⟩ => by
        obtain ⟨f,hf⟩ := f
        obtain ⟨g,hg⟩ := g
        rfl }
  let := Fintype.ofFinite E
  let := Fintype.ofFinite (A →* C)
  have fiber (f : E) : Nat.card (Good f) = Nat.card (A →* C) - Nat.card (B →* C) := by
    have bad := Nat.card_congr (homEquivKillingKernel (C := C) f.val f.property)
    change Nat.card {g : A →* C // ¬ f.val.ker ≤ g.ker} = _
    rw [bad]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [Nat.card_congr eqv, Nat.card_sigma]
  simp_rw [fiber]
  change _ = Nat.card E * _
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

lemma card_surjections_prod_prime_real (A B C : Type*) [Group A] [Group B] [Group C]
    [Finite A] [Finite B] [Finite C] (hp : (Nat.card C).Prime) :
    (Nat.card (Onto A (B × C)) : ℝ) = (Nat.card (Onto A B) : ℝ) *
      ((Nat.card (A →* C) : ℝ) - Nat.card (B →* C)) := by
  rw [card_surjections_prod_prime A B C hp, Nat.cast_mul]
  by_cases h : Nonempty (Onto A B)
  · obtain ⟨f⟩ := h
    let e := homEquivKillingKernel (C := C) f.val f.property
    have hle : Nat.card (B →* C) ≤ Nat.card (A →* C) :=
      Nat.card_le_card_of_injective (fun v => (e v).val) (Subtype.val_injective.comp e.injective)
    rw [Nat.cast_sub hle]
  · let : IsEmpty (Onto A B) := ⟨fun f => h ⟨f⟩⟩
    simp

theorem card_homs_prime_target (p : ℕ) [Fact p.Prime] (B C : Type*) [CommGroup B] [Finite B]
    [CommGroup C] [Finite C] (hC : Nat.card C = p) :
    Nat.card (B →* C) = Nat.card (powMonoidHom p : B →* B).ker := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e := mulEquivOfPrimeCardEq hC (Complex.card_rootsOfUnity p)
  rw [Nat.card_congr e.monoidHomCongrRightEquiv, card_characters_in_roots]

/-- This identifies each factor used in the kernel sieve with an ordinary
surjection count on that kernel. It also covers k above the p-rank. -/
theorem card_surjections_elementary (p : ℕ) [Fact p.Prime] (A C : Type*) [CommGroup A] [Finite A]
    [CommGroup C] [Finite C] (hC : Nat.card C = p) (k : ℕ) :
    (Nat.card (Onto A (Fin k → C)) : ℝ) =
      ∏ j ∈ Finset.range k, ((Nat.card (powMonoidHom p : A →* A).ker : ℝ) - (p : ℝ)^j) := by
  classical
  have coordinates (k : ℕ) : Nat.card ((Fin k → C) →* C) = p^k := by
    have topker : (powMonoidHom p : (Fin k → C) →* (Fin k → C)).ker = ⊤ := by
      apply top_unique
      intro x _
      change x^p = 1
      funext j
      change (x j)^p = 1
      rw [← hC]
      exact pow_card_eq_one'
    rw [card_homs_prime_target p (Fin k → C) C hC, topker, Subgroup.card_top, Nat.card_fun,
      hC, Nat.card_fin]
  induction k with
  | zero =>
    let : Subsingleton (Onto A (Fin 0 → C)) :=
      ⟨fun f g => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)⟩
    let : Unique (Onto A (Fin 0 → C)) :=
      uniqueOfSubsingleton ⟨1, fun x => ⟨1, Subsingleton.elim _ _⟩⟩
    simp
  | succ k ih =>
    let e : (Fin (k+1) → C) ≃* (Fin k → C) × C :=
      { toEquiv := (Fin.consEquiv (fun _ : Fin (k+1) => C)).symm.trans (Equiv.prodComm _ _)
        map_mul' := fun _ _ => rfl }
    have hcard : Nat.card (Onto A (Fin (k+1) → C)) = Nat.card (Onto A ((Fin k → C) × C)) := by
      apply Nat.card_congr (Equiv.subtypeEquiv e.monoidHomCongrRightEquiv (fun f => ?_))
      constructor
      · intro hf
        exact e.surjective.comp hf
      · intro hf b
        obtain ⟨x,hx⟩ := hf (e b)
        exact ⟨x,e.injective hx⟩
    rw [hcard, card_surjections_prod_prime_real A (Fin k → C) C (hC ▸ (Fact.out : p.Prime)),
      ih, card_homs_prime_target p A C hC, coordinates k, Nat.cast_pow, Finset.prod_range_succ]

end Syxtek.CohenLenstra

/-
# A finite list of abelian extensions with elementary kernel

For finite abelian p-groups G and E with E killed by p, there is a
list of |Hom(G,E)| extensions. Every abelian extension with these
endpoints occurs exactly once up to an isomorphism fixing both ends.
The middle groups are finite abelian p-groups.
-/

namespace Syxtek.CohenLenstra

namespace ClassifiedExtensions

variable {G E H : Type*} [CommGroup G] [CommGroup E]

private def asAdd [CommGroup H] (T : GroupExtension E H G) :
    AddGroupExtension (Additive E) (Additive H) (Additive G) where
  inl := T.inl.toAdditive
  rightHom := T.rightHom.toAdditive
  inl_injective := T.inl_injective
  range_inl_eq_ker_rightHom := by ext x; exact SetLike.ext_iff.mp T.range_inl_eq_ker_rightHom x
  rightHom_surjective := T.rightHom_surjective

private def asMul [AddCommGroup H] (S : AddGroupExtension (Additive E) H (Additive G)) :
    GroupExtension E (Multiplicative H) G where
  inl := S.inl.toMultiplicative
  rightHom := S.rightHom.toMultiplicative
  inl_injective := S.inl_injective
  range_inl_eq_ker_rightHom := by ext x; exact SetLike.ext_iff.mp S.range_inl_eq_ker_rightHom x
  rightHom_surjective := S.rightHom_surjective

private def toMulEquiv {J : Type*} [AddCommGroup H] [CommGroup J]
    {S : AddGroupExtension (Additive E) H (Additive G)} {T : GroupExtension E J G}
    (e : S.Equiv (asAdd T)) : (asMul S).Equiv T where
  __ := e.toAddEquiv.toMultiplicative
  inl_comm := e.inl_comm
  rightHom_comm := e.rightHom_comm

private def toAddEquiv {J : Type*} [AddCommGroup H] [CommGroup J]
    {S : AddGroupExtension (Additive E) H (Additive G)} {T : GroupExtension E J G}
    (e : (asMul S).Equiv T) : S.Equiv (asAdd T) where
  __ := e.toMulEquiv.toAdditive
  inl_comm := e.inl_comm
  rightHom_comm := e.rightHom_comm

private noncomputable def relationHomEquiv {L : Type*} [AddCommGroup L]
    (f : L →+ Additive G) (hf : Function.Surjective f) (s : L →+ L) (h : s.range = f.ker)
    (kill : ∀ d : L →+ Additive E, d.comp s = 0) : (G →* E) ≃ (L →+ Additive E) := by
  let F : Multiplicative L →* G := f.toMultiplicative
  let e := homEquivKillingKernel (C := E) F hf
  apply e.trans
  exact
    { toFun := fun d => d.val.toAdditive
      invFun := fun d => ⟨d.toMultiplicative,fun x hx => by
        obtain ⟨z,hz⟩ := h.ge (show x.toAdd ∈ f.ker from hx)
        change d x.toAdd = 0
        rw [← hz]
        exact DFunLike.congr_fun (kill d) z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_middle [CommGroup H] (T : GroupExtension E H G) :
    Nat.card H = Nat.card E * Nat.card G := by
  let e := MulEquiv.ofBijective T.inl.rangeRestrict
    ⟨fun _ _ he => T.inl_injective (congrArg Subtype.val he),T.inl.rangeRestrict_surjective⟩
  have hc : Nat.card T.rightHom.ker = Nat.card E := by
    rw [← T.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr e.toEquiv).symm
  rw [← T.rightHom.ker.card_mul_index,hc,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr T.rightHom_surjective,Subgroup.card_top]

local instance [Finite G] [Finite E] : Finite (G →* E) :=
  Finite.of_injective (fun f : G →* E => (f : G → E)) DFunLike.coe_injective

theorem finite_family (p : ℕ) [Fact p.Prime] (G E : Type) [CommGroup G] [Finite G]
    [CommGroup E] [Finite E] (hg : IsPGroup p G) (hexp : ∀ x : E, x^p = 1) :
    ∃ (I : Type) (_ : Fintype I) (B : I → CommGrpCat.{0}) (S : ∀ i, GroupExtension E (B i) G),
      Nat.card I = Nat.card (G →* E) ∧ (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧
      ∀ (J : Type) [CommGroup J] (T : GroupExtension E J G),
        ∃! i : I, Nonempty ((S i).Equiv T) := by
  classical
  obtain ⟨ι,_,f,s,hf,hs,h,kills⟩ := IntegerPresentation.finite_p_group_presentation p G hg
  have he : ∀ x : Additive E, (p : ℤ) • x = 0 := by
    intro x
    rw [natCast_zsmul]
    exact hexp x.toMul
  let kill := kills (Additive E) he
  let I := (ι → ℤ) →+ Additive E
  let eqIndex := relationHomEquiv f hf s h kill
  let : Finite I := Finite.of_equiv (G →* E) eqIndex
  let : Fintype I := Fintype.ofFinite I
  let B (c : I) := CommGrpCat.of (Multiplicative (ExtensionPresentation.Middle s c))
  let seq (c : I) := ExtensionPresentation.sequence f hf s hs h c
  let S (c : I) : GroupExtension E (B c) G := asMul (seq c)
  refine ⟨I,inferInstance,B,S,(Nat.card_congr eqIndex).symm,?_,?_⟩
  · intro c
    have hc := card_middle (S c)
    have : Finite (B c) := Nat.finite_of_card_ne_zero (hc ▸ mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
    refine ⟨this,IsPGroup.iff_card.mpr ?_⟩
    have hE : IsPGroup p E := fun x => ⟨1,by simpa only [pow_one] using hexp x⟩
    obtain ⟨a,ha⟩ := hE.exists_card_eq
    obtain ⟨b,hb⟩ := hg.exists_card_eq
    exact ⟨a+b,by rw [hc,ha,hb,pow_add]⟩
  · intro J _ T
    let T' := asAdd T
    obtain ⟨F,hF⟩ := IntegerPresentation.lift_free_generators T'.rightHom T'.rightHom_surjective f
    obtain ⟨c,hc⟩ := ExtensionPresentation.exists_relation_map T' f s h.le F hF
    let e := ExtensionPresentation.equivOfLift f hf s hs h c T' F hF hc
    refine ⟨c,⟨toMulEquiv e⟩,?_⟩
    rintro c' ⟨e'⟩
    exact ExtensionPresentation.relation_eq_of_equiv f hf s hs h kill c' c
      ((toAddEquiv e').trans e.symm)

end ClassifiedExtensions
end Syxtek.CohenLenstra

/-
# Automorphisms of an abelian extension that fix its endpoints

For a surjection q from H to G, translating a lift of g by a homomorphism
from G into ker q gives every automorphism of H inducing the identity on
the kernel and the quotient. This is the denominator in the conversion
from marked kernel counts to ordinary quotient counts.
-/

namespace Syxtek.CohenLenstra

variable {H G : Type*} [CommGroup H] [CommGroup G]

private abbrev FixedEnds (q : H →* G) :=
  {e : H ≃* H // (∀ x, q (e x) = q x) ∧ (∀ x : q.ker, e x = (x : H))}

private def shear (q : H →* G) (h : G →* q.ker) : H ≃* H where
  toFun x := x * (h (q x) : H)
  invFun x := x * (h (q x) : H)⁻¹
  left_inv x := by
    simp only [map_mul, show q (h (q x) : H) = 1 from (h (q x)).property, mul_one]
    group
  right_inv x := by
    simp only [map_mul, map_inv, show q (h (q x) : H) = 1 from (h (q x)).property,
      inv_one, mul_one]
    group
  map_mul' x y := by simp [mul_mul_mul_comm]

private def difference (q : H →* G) (e : FixedEnds q) : H →* q.ker where
  toFun x := ⟨x⁻¹*e.val x, by
    change q (x⁻¹*e.val x) = 1
    rw [map_mul, map_inv, e.property.1, inv_mul_cancel]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change (x*y)⁻¹ * e.val (x*y) = (x⁻¹ * e.val x) * (y⁻¹ * e.val y)
    rw [mul_inv_rev, map_mul]
    ac_rfl

private lemma kills_kernel (q : H →* G) (e : FixedEnds q) : q.ker ≤ (difference q e).ker := by
  intro x hx
  change difference q e x = 1
  apply Subtype.ext
  change x⁻¹*e.val x = 1
  rw [e.property.2 ⟨x,hx⟩, inv_mul_cancel]

/-- The equivalence fixes the identification of both ends of the extension. -/
noncomputable def homEquivExtensionAut (q : H →* G) (hq : Function.Surjective q) :
    (G →* q.ker) ≃ FixedEnds q := by
  let descent := homEquivKillingKernel (C := q.ker) q hq
  let make (h : G →* q.ker) : FixedEnds q :=
    ⟨shear q h, fun x => by
      change q (x*(h (q x) : H)) = q x
      rw [map_mul, show q (h (q x) : H) = 1 from (h (q x)).property, mul_one],
     fun x => by
      change (x : H)*(h (q x) : H) = x
      rw [show q (x : H) = 1 from x.property, map_one, Subgroup.coe_one, mul_one]⟩
  let diff (e : FixedEnds q) := (⟨difference q e, kills_kernel q e⟩ :
    {g : H →* q.ker // q.ker ≤ g.ker})
  refine ⟨make, fun e => descent.symm (diff e), ?_, ?_⟩
  · intro h
    apply descent.injective
    rw [descent.apply_symm_apply]
    apply Subtype.ext
    ext x
    change x⁻¹*(x*(h (q x) : H)) = h (q x)
    group
  · intro e
    let h := descent.symm (diff e)
    have hh : descent h = diff e := descent.apply_symm_apply (diff e)
    apply Subtype.ext
    ext x
    have hx := congrArg (fun g : {g : H →* q.ker // q.ker ≤ g.ker} => ((g.val x : q.ker) : H)) hh
    change (h (q x) : H) = x⁻¹*e.val x at hx
    change x*(h (q x) : H) = e.val x
    rw [hx]
    group

theorem card_extension_aut (q : H →* G) (hq : Function.Surjective q) :
    Nat.card {e : H ≃* H // (∀ x, q (e x) = q x) ∧ (∀ x : q.ker, e x = (x : H))} =
      Nat.card (G →* q.ker) := (Nat.card_congr (homEquivExtensionAut q hq)).symm

end Syxtek.CohenLenstra

/-
# Counting quotient maps with a fixed restriction to the kernel

Fix one surjection to the middle group of an extension. All other
surjections giving the same map to the quotient and the same map on the
kernel differ from it by a unique automorphism fixing both endpoints.
-/

namespace Syxtek.CohenLenstra

private abbrev EndpointAut {H G : Type*} [Group H] [Group G] (q : H →* G) :=
  {e : H ≃* H // (∀ x, q (e x) = q x) ∧ (∀ x : q.ker, e x = (x : H))}

private abbrev CompatibleLifts {A H G : Type*} [Group A] [Group H] [Group G]
    (q : H →* G) (v : A →* H) :=
  {w : A →* H // Function.Surjective w ∧ (∀ a, q (w a) = q (v a)) ∧
    (∀ a : (q.comp v).ker, w a = v a)}

/-- This part holds for arbitrary groups. The chosen lift specifies a
point in the set of compatible surjections. -/
noncomputable def extensionAutEquivLifts {A H G : Type*} [Group A] [Group H] [Group G]
    (q : H →* G) (v : A →* H) (hv : Function.Surjective v) :
    EndpointAut q ≃ CompatibleLifts q v := by
  let make (e : EndpointAut q) : CompatibleLifts q v :=
    ⟨e.val.toMonoidHom.comp v, e.val.surjective.comp hv,
      fun a => e.property.1 (v a), fun a => e.property.2 ⟨v a,a.property⟩⟩
  apply Equiv.ofBijective make
  constructor
  · intro e₁ e₂ he
    apply Subtype.ext
    ext h
    obtain ⟨a,rfl⟩ := hv h
    exact congrArg (fun w : CompatibleLifts q v => w.val a) he
  · intro w
    have hk : v.ker = w.val.ker := by
      ext a
      change v a = 1 ↔ w.val a = 1
      constructor
      · intro ha
        exact (w.property.2.2 ⟨a, by change q (v a) = 1; rw [ha, map_one]⟩).trans ha
      · intro ha
        have hqa : q (v a) = 1 := by rw [← w.property.2.1 a, ha, map_one]
        exact (w.property.2.2 ⟨a,hqa⟩).symm.trans ha
    let u := QuotientGroup.liftEquiv v.ker hv rfl
    let z := QuotientGroup.liftEquiv v.ker w.property.1 hk
    let e := u.symm.trans z
    have he (a : A) : e (v a) = w.val a := by
      change z (u.symm (v a)) = w.val a
      rw [show u.symm (v a) = (a : A ⧸ v.ker) from u.symm_apply_apply (a : A ⧸ v.ker)]
      rfl
    have hq (h : H) : q (e h) = q h := by
      obtain ⟨a,rfl⟩ := hv h
      rw [he, w.property.2.1]
    have hfix (h : q.ker) : e h = (h : H) := by
      obtain ⟨a,ha⟩ := hv h
      have hm : a ∈ (q.comp v).ker := by change q (v a) = 1; rw [ha]; exact h.property
      rw [← ha, he]
      exact w.property.2.2 ⟨a,hm⟩
    refine ⟨⟨e,hq,hfix⟩, Subtype.ext (MonoidHom.ext fun a => ?_)⟩
    exact he a

/-- In an abelian extension, every nonempty fiber has this exact size. -/
theorem card_compatible_lifts {A H G : Type*} [Group A] [CommGroup H] [CommGroup G]
    (q : H →* G) (hq : Function.Surjective q) (v : A →* H) (hv : Function.Surjective v) :
    Nat.card {w : A →* H // Function.Surjective w ∧ (∀ a, q (w a) = q (v a)) ∧
      (∀ a : (q.comp v).ker, w a = v a)} = Nat.card (G →* q.ker) :=
  (Nat.card_congr (extensionAutEquivLifts q v hv)).symm.trans (card_extension_aut q hq)

end Syxtek.CohenLenstra

/-
# The pair of quotient maps attached to an ordinary surjection

A surjection to the middle of an extension determines a surjection to
the quotient and a surjection from its kernel to the specified left
endpoint. For a fixed extension all nonempty fibers have equal size.
-/

namespace Syxtek.CohenLenstra.ExtensionMarks

abbrev Onto (A G : Type*) [Group A] [Group G] := {f : A →* G // Function.Surjective f}
abbrev Mark (A G E : Type*) [Group A] [Group G] [Group E] := Σ f : Onto A G, Onto f.val.ker E

variable {A G E H : Type*} [Group A] [Group G] [Group E] [Group H]

private def restriction (q : H →* G) (v : A →* H) : (q.comp v).ker →* q.ker :=
  (v.comp (q.comp v).ker.subtype).codRestrict q.ker (fun a => a.property)

private theorem restriction_onto (q : H →* G) (v : Onto A H) :
    Function.Surjective (restriction q v.val) := by
  intro k
  obtain ⟨a,ha⟩ := v.property k
  have hk : a ∈ (q.comp v.val).ker := by change q (v.val a) = 1; rw [ha]; exact k.property
  exact ⟨⟨a,hk⟩,Subtype.ext ha⟩

def ofSurjection (q : H →* G) (hq : Function.Surjective q) (e : q.ker ≃* E)
    (v : Onto A H) : Mark A G E :=
  ⟨⟨q.comp v.val,hq.comp v.property⟩,
   ⟨e.toMonoidHom.comp (restriction q v.val),e.surjective.comp (restriction_onto q v)⟩⟩

theorem eq_iff (m n : Mark A G E) : m = n ↔
    (∀ x, m.1.val x = n.1.val x) ∧
    ∀ x (hm : x ∈ m.1.val.ker) (hn : x ∈ n.1.val.ker),
      m.2.val ⟨x,hm⟩ = n.2.val ⟨x,hn⟩ := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  · rcases m with ⟨⟨f,hf⟩,⟨b,hb⟩⟩
    rcases n with ⟨⟨g,hg⟩,⟨c,hc⟩⟩
    rintro ⟨hh,he⟩
    have hfg : f = g := MonoidHom.ext hh
    subst g
    have hbc : b = c := MonoidHom.ext fun x => he x x.property x.property
    subst c
    rfl

theorem ofSurjection_eq_iff (q : H →* G) (hq : Function.Surjective q)
    (e : q.ker ≃* E) (v w : Onto A H) :
    ofSurjection q hq e v = ofSurjection q hq e w ↔
      (∀ a, q (v.val a) = q (w.val a)) ∧ ∀ a : (q.comp w.val).ker, v.val a = w.val a := by
  rw [eq_iff]
  constructor
  · rintro ⟨h,he⟩
    refine ⟨h, fun a => ?_⟩
    have hv : a.val ∈ (q.comp v.val).ker := (h a).trans a.property
    have hh := he a hv a.property
    exact congrArg Subtype.val (e.injective hh)
  · rintro ⟨h,he⟩
    refine ⟨h, fun x hx hy => ?_⟩
    exact congrArg e (Subtype.ext (he ⟨x,hy⟩))

theorem card_fiber {A G E H : Type*} [Group A] [CommGroup G] [CommGroup E] [CommGroup H]
    (q : H →* G) (hq : Function.Surjective q) (e : q.ker ≃* E) (v : Onto A H) :
    Nat.card {w : Onto A H // ofSurjection q hq e w = ofSurjection q hq e v} =
      Nat.card (G →* E) := by
  let eqv : {w : Onto A H // ofSurjection q hq e w = ofSurjection q hq e v} ≃
      {w : A →* H // Function.Surjective w ∧ (∀ a, q (w a) = q (v.val a)) ∧
        (∀ a : (q.comp v.val).ker, w a = v.val a)} :=
    { toFun := fun ⟨w,hw⟩ => ⟨w.val,w.property,(ofSurjection_eq_iff q hq e w v).mp hw⟩
      invFun := fun ⟨w,hw⟩ =>
        ⟨⟨w,hw.1⟩,(ofSurjection_eq_iff q hq e ⟨w,hw.1⟩ v).mpr hw.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv, card_compatible_lifts q hq v.val v.property]
  exact Nat.card_congr e.monoidHomCongrRightEquiv

end Syxtek.CohenLenstra.ExtensionMarks

/-
# Double counting ordinary quotient maps and their marked pairs

Suppose an indexed list of extensions represents every marked pair in
exactly one entry. Each pair then occurs with multiplicity |Hom(G,E)|
in the total count of ordinary quotient maps. Different entries may
have isomorphic middle groups.
-/

namespace Syxtek.CohenLenstra.ExtensionMarks

open scoped BigOperators

local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

noncomputable local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Fintype (Onto A B) := Fintype.ofFinite _

theorem ordinary_extension_sum {ι A G E : Type*} [Fintype ι]
    [CommGroup A] [Finite A] [CommGroup G] [Finite G] [CommGroup E] [Finite E]
    (H : ι → Type*) [∀ i, CommGroup (H i)] [∀ i, Finite (H i)]
    (q : ∀ i, H i →* G) (hq : ∀ i, Function.Surjective (q i)) (e : ∀ i, (q i).ker ≃* E)
    (cover : ∀ m : Mark A G E, ∃! i, ∃ v : Onto A (H i), ofSurjection (q i) (hq i) (e i) v = m) :
    (∑ i, Nat.card (Onto A (H i))) =
      (∑ f : Onto A G, Nat.card (Onto f.val.ker E)) * Nat.card (G →* E) := by
  classical
  let mark (i : ι) := ofSurjection (A := A) (q i) (hq i) (e i)
  let fiber (i : ι) (m : Mark A G E) := {v : Onto A (H i) // mark i v = m}
  have rows (i : ι) : Nat.card (Onto A (H i)) = ∑ m : Mark A G E, Nat.card (fiber i m) := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (mark i)).symm
  have columns (m : Mark A G E) : (∑ i, Nat.card (fiber i m)) = Nat.card (G →* E) := by
    obtain ⟨i,⟨v,hv⟩,hi⟩ := cover m
    rw [Finset.sum_eq_single i]
    · rw [← hv]
      exact card_fiber (q i) (hq i) (e i) v
    · intro j _ hji
      let : IsEmpty (fiber j m) := ⟨fun w => hji (hi j ⟨w.val,w.property⟩)⟩
      exact Nat.card_of_isEmpty
    · simp
  simp_rw [rows]
  rw [Finset.sum_comm]
  simp_rw [columns]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    show Nat.card (Mark A G E) = ∑ f : Onto A G, Nat.card (Onto f.val.ker E) from Nat.card_sigma]
  simp

end Syxtek.CohenLenstra.ExtensionMarks

/-
# Realizing a marked pair as a quotient

Given maps A onto G and ker(f) onto E, divide A by the kernel of the
second map. The resulting group maps onto G with kernel identified with
E, and the identification recovers the specified map on ker(f).
-/

namespace Syxtek.CohenLenstra

variable {A G E : Type*} [CommGroup A] [CommGroup G] [CommGroup E]

/-- The identification of the kernel records the original marking, so
this result applies to counting maps with specified endpoints. -/
theorem exists_quotient_realizing_pair (f : A →* G) (hf : Function.Surjective f)
    (b : f.ker →* E) (hb : Function.Surjective b) :
    ∃ (N : Subgroup A) (q : A ⧸ N →* G) (e : q.ker ≃* E)
      (hq : ∀ a : A, q (a : A ⧸ N) = f a), Function.Surjective q ∧
      ∀ a : f.ker, e ⟨((a : A) : A ⧸ N), (hq a).trans a.property⟩ = b a := by
  let N := b.ker.map f.ker.subtype
  have hN : N ≤ f.ker := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  let q := QuotientGroup.lift N f hN
  have hq (a : A) : q (a : A ⧸ N) = f a := rfl
  let l : f.ker →* q.ker := ((QuotientGroup.mk' N).comp f.ker.subtype).codRestrict _
    (fun a => (hq a).trans a.property)
  have hl : Function.Surjective l := by
    intro h
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective N (h : A ⧸ N)
    have hfa : f a = 1 := by
      change q (QuotientGroup.mk' N a) = 1
      rw [ha]
      exact h.property
    exact ⟨⟨a,hfa⟩, Subtype.ext ha⟩
  have hk : b.ker = l.ker := by
    ext a
    change b a = 1 ↔ l a = 1
    constructor
    · intro ha
      apply Subtype.ext
      change ((a : A) : A ⧸ N) = 1
      exact (QuotientGroup.eq_one_iff (N := N) (a : A)).mpr ⟨a,ha,rfl⟩
    · intro ha
      have hmem : (a : A) ∈ N :=
        (QuotientGroup.eq_one_iff (N := N) (a : A)).mp (congrArg Subtype.val ha)
      obtain ⟨y,hy,he⟩ := hmem
      have hya : y = a := Subtype.ext he
      change b y = 1 at hy
      exact hya ▸ hy
  let u := QuotientGroup.liftEquiv b.ker hl hk
  let z := QuotientGroup.liftEquiv b.ker hb rfl
  let e := u.symm.trans z
  refine ⟨N,q,e,hq,QuotientGroup.lift_surjective_of_surjective N f hf hN,?_⟩
  intro a
  change z (u.symm (l a)) = b a
  rw [show u.symm (l a) = (a : f.ker ⧸ b.ker) from u.symm_apply_apply (a : f.ker ⧸ b.ker)]
  rfl

/-- Any quotient map realizing the same pair has exactly the subgroup
above as its kernel. In particular its middle group is determined up to
isomorphism by the first isomorphism theorem. -/
theorem ker_of_quotient_realizing_pair {H : Type*} [CommGroup H]
    (f : A →* G) (b : f.ker →* E) (q : H →* G) (e : q.ker ≃* E)
    (v : A →* H) (hv : ∀ a, q (v a) = f a)
    (mark : ∀ a : f.ker, e ⟨v a, (hv a).trans a.property⟩ = b a) :
    v.ker = b.ker.map f.ker.subtype := by
  ext a
  constructor
  · intro ha
    have hva : v a = 1 := ha
    have hfa : f a = 1 := by rw [← hv, hva, map_one]
    let x : f.ker := ⟨a,hfa⟩
    refine ⟨x, ?_, rfl⟩
    change b x = 1
    rw [← mark]
    apply e.map_eq_one_iff.mpr
    exact Subtype.ext hva
  · rintro ⟨x,hx,rfl⟩
    have he := (mark x).trans hx
    exact congrArg Subtype.val (e.map_eq_one_iff.mp he)

end Syxtek.CohenLenstra

/-
# Which extension represents a marked pair

Every marked pair is realized by a quotient of its original source.
Two such realizations give equivalent extensions exactly when their
kernel and quotient identifications agree under the induced map.
-/

namespace Syxtek.CohenLenstra.ExtensionMarks

variable {A G E H J : Type*} [CommGroup A] [CommGroup G] [CommGroup E] [CommGroup H] [CommGroup J]

private def kernelMap (T : GroupExtension E H G) : E →* T.rightHom.ker :=
  T.inl.codRestrict _ (fun x => T.rightHom_inl x)

noncomputable def leftEndpoint (T : GroupExtension E H G) : T.rightHom.ker ≃* E :=
  (MulEquiv.ofBijective (kernelMap T) ⟨fun _ _ h => T.inl_injective (congrArg Subtype.val h), by
    intro x
    obtain ⟨e,he⟩ := T.range_inl_eq_ker_rightHom.ge x.property
    exact ⟨e,Subtype.ext he⟩⟩).symm

theorem inl_leftEndpoint (T : GroupExtension E H G) (x : T.rightHom.ker) :
    T.inl (leftEndpoint T x) = (x : H) :=
  congrArg Subtype.val ((leftEndpoint T).symm_apply_apply x)

noncomputable abbrev mark (T : GroupExtension E H G) (v : Onto A H) : Mark A G E :=
  ofSurjection T.rightHom T.rightHom_surjective (leftEndpoint T) v

theorem ker_from_mark (T : GroupExtension E H G) (v : Onto A H) :
    v.val.ker = (mark T v).2.val.ker.map (mark T v).1.val.ker.subtype :=
  ker_of_quotient_realizing_pair (mark T v).1.val (mark T v).2.val T.rightHom
    (leftEndpoint T) v.val (fun _ => rfl) (fun _ => rfl)

theorem same_mark_of_equiv (T : GroupExtension E H G) (U : GroupExtension E J G)
    (e : T.Equiv U) (v : Onto A H) :
    mark U ⟨e.toMulEquiv.toMonoidHom.comp v.val,e.toMulEquiv.surjective.comp v.property⟩ =
      mark T v := by
  apply (eq_iff _ _).mpr
  refine ⟨fun a => e.rightHom_map (v.val a),?_⟩
  intro a hu ht
  apply U.inl_injective
  change U.inl (leftEndpoint U ⟨e (v.val a),hu⟩) = U.inl (leftEndpoint T ⟨v.val a,ht⟩)
  rw [inl_leftEndpoint,← e.map_inl,inl_leftEndpoint]

theorem equiv_of_same_mark (T : GroupExtension E H G) (U : GroupExtension E J G)
    (v : Onto A H) (w : Onto A J) (hm : mark T v = mark U w) : Nonempty (T.Equiv U) := by
  have hk : v.val.ker = w.val.ker := by rw [ker_from_mark T v,ker_from_mark U w,hm]
  let t := QuotientGroup.liftEquiv v.val.ker v.property rfl
  let u := QuotientGroup.liftEquiv v.val.ker w.property hk
  let g := t.symm.trans u
  have hg (a : A) : g (v.val a) = w.val a := by
    change u (t.symm (v.val a)) = w.val a
    rw [show t.symm (v.val a) = (a : A ⧸ v.val.ker) from t.symm_apply_apply (a : A ⧸ v.val.ker)]
    rfl
  obtain ⟨hh,he⟩ := (eq_iff _ _).mp hm
  refine ⟨GroupExtension.Equiv.ofMonoidHom g.toMonoidHom ?_ ?_⟩
  · apply MonoidHom.ext
    intro x
    obtain ⟨a,ha⟩ := v.property (T.inl x)
    have ht : T.rightHom (v.val a) = 1 := by rw [ha,T.rightHom_inl]
    have hu : U.rightHom (w.val a) = 1 := (hh a).symm.trans ht
    have hleft : leftEndpoint T ⟨v.val a,ht⟩ = x :=
      T.inl_injective ((inl_leftEndpoint T _).trans ha)
    have hright : leftEndpoint U ⟨w.val a,hu⟩ = x := (he a ht hu).symm.trans hleft
    change g (T.inl x) = U.inl x
    rw [← ha,hg,← hright,inl_leftEndpoint]
  · apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := v.property x
    change U.rightHom (g (v.val a)) = T.rightHom (v.val a)
    rw [hg]
    exact (hh a).symm

def ofKernelEquiv (q : H →* G) (hq : Function.Surjective q) (e : q.ker ≃* E) :
    GroupExtension E H G where
  inl := q.ker.subtype.comp e.symm.toMonoidHom
  rightHom := q
  inl_injective := Subtype.val_injective.comp e.symm.injective
  range_inl_eq_ker_rightHom := by
    ext h
    constructor
    · rintro ⟨x,rfl⟩
      exact (e.symm x).property
    · intro hh
      exact ⟨e ⟨h,hh⟩,congrArg Subtype.val (e.symm_apply_apply ⟨h,hh⟩)⟩
  rightHom_surjective := hq

theorem leftEndpoint_ofKernelEquiv (q : H →* G) (hq : Function.Surjective q)
    (e : q.ker ≃* E) (a : q.ker) : leftEndpoint (ofKernelEquiv q hq e) a = e a := by
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact Subtype.ext (inl_leftEndpoint (ofKernelEquiv q hq e) a)

theorem exists_realizing_extension (m : Mark A G E) :
    ∃ (N : Subgroup A) (T : GroupExtension E (A ⧸ N) G),
      mark T ⟨QuotientGroup.mk' N,QuotientGroup.mk'_surjective N⟩ = m := by
  obtain ⟨N,q,e,hq,hs,he⟩ := exists_quotient_realizing_pair m.1.val m.1.property m.2.val m.2.property
  refine ⟨N,ofKernelEquiv q hs e,(eq_iff _ _).mpr ⟨hq,?_⟩⟩
  intro a hx hy
  change leftEndpoint (ofKernelEquiv q hs e) ⟨(a : A ⧸ N),hx⟩ = m.2.val ⟨a,hy⟩
  exact (leftEndpoint_ofKernelEquiv q hs e ⟨(a : A ⧸ N),(hq a).trans hy⟩).trans (he ⟨a,hy⟩)

end Syxtek.CohenLenstra.ExtensionMarks

/-
# Counting the two possible shapes at Sylow order p²

Taking the kernel of the p-th power map in the entire finite abelian group
recovers the same count as taking it inside its Sylow subgroup. At valuation
two this count distinguishes the cyclic and noncyclic cases. Consequently a
single conditional torsion moment determines both frequencies at that order.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

lemma torsion_card_sylow {A : Type*} [CommGroup A] (p : ℕ) (P : Sylow p A) :
    Nat.card (powMonoidHom p : A →* A).ker = Nat.card (powMonoidHom p : P →* P).ker := by
  let K := (powMonoidHom p : A →* A).ker
  have hK : IsPGroup p K := by
    intro x
    refine ⟨1, Subtype.ext ?_⟩
    simpa only [pow_one, Subgroup.coe_pow, Subgroup.coe_one] using
      show (x : A) ^ p = 1 from x.property
  have leP : K ≤ (P : Subgroup A) := hK.le_sylow_of_normal P
  have hk : K.subgroupOf (P : Subgroup A) = (powMonoidHom p : P →* P).ker := by
    ext x
    change (x : A) ^ p = 1 ↔ x ^ p = 1
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  calc
    Nat.card K = Nat.card (K.subgroupOf (P : Subgroup A)) :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe leP).toEquiv).symm
    _ = _ := congrArg (fun S : Subgroup P => Nat.card S) hk

lemma torsion_at_valuation_two {A : Type*} [CommGroup A] [Finite A] (p : ℕ) [Fact p.Prime]
    (P : Sylow p A) (hv : (Nat.card A).factorization p = 2) :
    Nat.card (powMonoidHom p : A →* A).ker = if IsCyclic P then p else p ^ 2 := by
  rw [torsion_card_sylow p P]
  have hcard : Nat.card P = p ^ 2 := P.card_eq_multiplicity.trans (congrArg (p ^ ·) hv)
  split_ifs with h
  · let : IsCyclic P := h
    rw [IsCyclic.card_powMonoidHom_ker, hcard, Nat.gcd_eq_right (dvd_pow_self p (by decide : 2 ≠ 0))]
  · have he := (not_isCyclic_iff_exponent_eq_prime (Fact.out : p.Prime) hcard).mp h
    have hker : (powMonoidHom p : P →* P).ker = ⊤ := by
      apply top_unique
      intro x _
      change x ^ p = 1
      exact (congrArg (fun n : ℕ => x ^ n) he.symm).trans (Monoid.pow_exponent_eq_one x)
    rw [hker, Subgroup.card_top, hcard]

lemma sum_torsion_at_valuation_two {ι : Type*} (D : Finset ι) (p : ℕ) [Fact p.Prime]
    (A : ι → Type*) [∀ i, CommGroup (A i)] [∀ i, Finite (A i)]
    (P : ∀ i, Sylow p (A i)) (hv : ∀ i ∈ D, (Nat.card (A i)).factorization p = 2) :
    ∑ i ∈ D, Nat.card (powMonoidHom p : A i →* A i).ker =
      (D.filter (fun i => IsCyclic (P i))).card * p +
      (D.filter (fun i => ¬ IsCyclic (P i))).card * p ^ 2 := by
  calc
    _ = ∑ i ∈ D, (if IsCyclic (P i) then p else p ^ 2) :=
      Finset.sum_congr rfl fun i hi => torsion_at_valuation_two p (P i) (hv i hi)
    _ = _ := by simp [Finset.sum_ite]

/-- Cauchy's theorem supplies at least p elements in the kernel in a divisible group. -/
lemma prime_le_torsion_of_dvd {A : Type*} [CommGroup A] [Finite A] (p : ℕ) [Fact p.Prime]
    (h : p ∣ Nat.card A) : p ≤ Nat.card (powMonoidHom p : A →* A).ker := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p h
  have hker : g ∈ (powMonoidHom p : A →* A).ker := by
    change g ^ p = 1
    exact hg ▸ pow_orderOf_eq_one g
  let z : (powMonoidHom p : A →* A).ker := ⟨g, hker⟩
  have hz : orderOf z = p := (Subgroup.orderOf_coe z).symm.trans hg
  have hd := orderOf_dvd_natCard z
  rw [hz] at hd
  exact Nat.le_of_dvd Nat.card_pos hd

lemma torsion_one_of_not_dvd {A : Type*} [CommGroup A] [Finite A] (p : ℕ) [Fact p.Prime]
    (h : ¬ p ∣ Nat.card A) : Nat.card (powMonoidHom p : A →* A).ker = 1 := by
  have hk : (powMonoidHom p : A →* A).ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (show x ^ p = 1 from hx)
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with h1 | hp
    · exact orderOf_eq_one_iff.mp h1
    · exact (h (hp ▸ orderOf_dvd_natCard x)).elim
  rw [hk, Subgroup.card_bot]

/-- Exact first-moment remainder. The summand on the right vanishes at 3-ranks zero and one. -/
lemma three_moment_remainder {ι : Type*} (D : Finset ι) (A : ι → Type*)
    [∀ i, CommGroup (A i)] [∀ i, Finite (A i)] :
    (∑ i ∈ D, Nat.card (powMonoidHom 3 : A i →* A i).ker) +
      2 * (D.filter (fun i => ¬ 3 ∣ Nat.card (A i))).card =
    3 * D.card + ∑ i ∈ D, (Nat.card (powMonoidHom 3 : A i →* A i).ker - 3) := by
  let t (i : ι) := Nat.card (powMonoidHom 3 : A i →* A i).ker
  have pointwise (i : ι) : t i + (if ¬ 3 ∣ Nat.card (A i) then 2 else 0) = 3 + (t i - 3) := by
    by_cases hd : 3 ∣ Nat.card (A i)
    · have ht : 3 ≤ t i := prime_le_torsion_of_dvd 3 hd
      simp only [if_neg (not_not_intro hd)]
      omega
    · have ht : t i = 1 := torsion_one_of_not_dvd 3 hd
      simp [hd, ht]
  have h := Finset.sum_congr (s₁ := D) rfl (fun i _ => pointwise i)
  simpa [Finset.sum_add_distrib, Finset.sum_ite, Nat.mul_comm, t] using h

end Syxtek.CohenLenstra

/-
# Bounds for the number of isomorphisms from a finite abelian p-group

For each surjection, apply a polynomial to the number of elements of its
kernel killed by p. Odd degrees give lower bounds and even degrees upper
bounds for the number of isomorphisms. The inequalities are pointwise and
therefore apply to any finite discriminant sample.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

noncomputable def kernelWeight (p m : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * ∏ i ∈ Finset.range m,
    ((t - (p : ℝ) ^ (i + 1)) / ((p : ℝ) ^ (i + 1) - 1))

private lemma real_one_lt_prime (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma kernelWeight_one (p m : ℕ) [Fact p.Prime] : kernelWeight p m 1 = 1 := by
  have factor (i : ℕ) : (1 - (p : ℝ) ^ (i + 1)) / ((p : ℝ) ^ (i + 1) - 1) = -1 := by
    have hp := one_lt_pow₀ (real_one_lt_prime p) (Nat.succ_ne_zero i)
    apply (div_eq_iff (sub_ne_zero.mpr hp.ne')).2
    rw [neg_one_mul, neg_sub]
  simp [kernelWeight, factor, ← mul_pow]

private lemma unsigned_nonneg (p m r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    0 ≤ ∏ i ∈ Finset.range m,
      (((p : ℝ) ^ r - (p : ℝ) ^ (i + 1)) / ((p : ℝ) ^ (i + 1) - 1)) := by
  by_cases h : r ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hk : k ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [Finset.prod_eq_zero hk (by simp)]
  · apply Finset.prod_nonneg
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hpow := pow_le_pow_right₀ (real_one_lt_prime p).le (show i + 1 ≤ r by omega)
    have hp := one_lt_pow₀ (real_one_lt_prime p) (Nat.succ_ne_zero i)
    exact div_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hp.le)

lemma kernelWeight_bounds (p m r : ℕ) [Fact p.Prime] :
    kernelWeight p (2*m+1) ((p : ℝ)^r) ≤ (if r = 0 then 1 else 0) ∧
      (if r = 0 then 1 else 0) ≤ kernelWeight p (2*m) ((p : ℝ)^r) := by
  by_cases hr : r = 0
  · simp [hr, kernelWeight_one]
  · have hlo := unsigned_nonneg p (2*m+1) r (Nat.pos_of_ne_zero hr)
    have hhi := unsigned_nonneg p (2*m) r (Nat.pos_of_ne_zero hr)
    simpa [kernelWeight, hr, pow_succ, pow_mul] using And.intro hlo hhi

/-- The group of elements of ker(f) killed by p has order one precisely
when f is injective. Its order is always a power of p. -/
lemma kernel_torsion_rank {A G : Type*} [CommGroup A] [Group G] [Finite A]
    (p : ℕ) [Fact p.Prime] (hA : IsPGroup p A) (f : A →* G) :
    ∃ r : ℕ, Nat.card (powMonoidHom p : f.ker →* f.ker).ker = p^r ∧
      (r = 0 ↔ Function.Injective f) := by
  let K := (powMonoidHom p : f.ker →* f.ker).ker
  have hf := hA.to_subgroup f.ker
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hf.to_subgroup K)
  refine ⟨r, hr, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hK : Nat.card K = 1 := by simpa [h] using hr
    rcases hf.card_eq_or_dvd with hcard | hd
    · have : Subsingleton f.ker := (Nat.card_eq_one_iff_unique.mp hcard).1
      apply f.ker_eq_bot_iff.mp
      apply le_antisymm _ bot_le
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : f.ker) 1)
    · have hlo := prime_le_torsion_of_dvd p hd
      change p ≤ Nat.card K at hlo
      have hp := (Fact.out : p.Prime).one_lt
      omega
  · have hcard : Nat.card f.ker = 1 := by rw [f.ker_eq_bot h, Subgroup.card_bot]
    have hK := torsion_one_of_not_dvd p (A := f.ker) (by
      rw [hcard]
      exact (Fact.out : p.Prime).not_dvd_one)
    change Nat.card K = 1 at hK
    by_contra hn
    have hpow := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn
    omega

lemma kernelWeight_injective_bounds {A G : Type*} [CommGroup A] [Group G] [Finite A]
    (p m : ℕ) [Fact p.Prime] (hA : IsPGroup p A) (f : A →* G) :
    let t : ℝ := Nat.card (powMonoidHom p : f.ker →* f.ker).ker
    kernelWeight p (2*m+1) t ≤ (if Function.Injective f then 1 else 0) ∧
      (if Function.Injective f then 1 else 0) ≤ kernelWeight p (2*m) t := by
  obtain ⟨r, hr, hir⟩ := kernel_torsion_rank p hA f
  simpa only [hr, Nat.cast_pow, ← hir] using kernelWeight_bounds p m r

private noncomputable def bijectiveSurjections (A G : Type*) [Group A] [Group G] :
    {f : {f : A →* G // Function.Surjective f} // Function.Injective f.val} ≃ (A ≃* G) where
  toFun f := MulEquiv.ofBijective f.val.val ⟨f.property, f.val.property⟩
  invFun e := ⟨⟨e.toMonoidHom, e.surjective⟩, e.injective⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := MulEquiv.ext (fun _ => rfl)

local instance {A G : Type*} [Group A] [Group G] [Finite A] [Finite G] :
    Finite (A →* G) :=
  Finite.of_injective (fun f : A →* G => (f : A → G)) DFunLike.coe_injective

/-- The center is zero if the groups differ up to isomorphism. When they
are isomorphic, it is the number of automorphisms of the target. -/
lemma surjection_sieve {A G : Type*} [CommGroup A] [Group G] [Finite A] [Finite G]
    (p m : ℕ) [Fact p.Prime] (hA : IsPGroup p A) :
    letI := Fintype.ofFinite {f : A →* G // Function.Surjective f}
    let t (f : {f : A →* G // Function.Surjective f}) : ℝ :=
      Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker
    (∑ f, kernelWeight p (2*m+1) (t f)) ≤ (Nat.card (A ≃* G) : ℝ) ∧
      (Nat.card (A ≃* G) : ℝ) ≤ ∑ f, kernelWeight p (2*m) (t f) := by
  classical
  dsimp only
  let E := {f : A →* G // Function.Surjective f}
  let _ := Fintype.ofFinite E
  let indicator (f : E) : ℝ := if Function.Injective f.val then 1 else 0
  have hsum : ∑ f : E, indicator f = (Nat.card (A ≃* G) : ℝ) := by
    have hc := Nat.card_congr (bijectiveSurjections A G)
    rw [← hc, Nat.card_eq_fintype_card]
    simp [indicator, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext (fun x => by simp))
  rw [← hsum]
  exact ⟨Finset.sum_le_sum (fun f _ => (kernelWeight_injective_bounds p m hA f.val).1),
    Finset.sum_le_sum (fun f _ => (kernelWeight_injective_bounds p m hA f.val).2)⟩

end Syxtek.CohenLenstra

/-
# Which arithmetic averages enter the finite sieve?

Expanding the kernel weight in products (t-1)(t-p)... separates its
coefficients from the group-dependent counts.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

noncomputable def momentFactor (p k : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range k, (t - (p : ℝ)^i)

noncomputable def momentDenominator (p k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ((p : ℝ)^(i+1) - 1)

lemma momentDenominator_pos (p k : ℕ) [Fact p.Prime] : 0 < momentDenominator p k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact Finset.prod_pos fun i _ => sub_pos.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero i))

lemma kernelWeight_increment (p k : ℕ) [Fact p.Prime] (t : ℝ) :
    kernelWeight p (k+1) t = kernelWeight p k t +
      ((-1 : ℝ)^(k+1) / momentDenominator p (k+1)) * momentFactor p (k+1) t := by
  let a := ∏ i ∈ Finset.range k, (t - (p : ℝ)^(i+1))
  let b := (p : ℝ)^(k+1)
  have hd := (momentDenominator_pos p k).ne'
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb : b - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero k)).ne'
  have hden : momentDenominator p (k+1) = momentDenominator p k * (b-1) :=
    Finset.prod_range_succ _ k
  have hfactor : momentFactor p (k+1) t = a * (t-1) := by
    rw [momentFactor, Finset.prod_range_succ']
    simp [a]
  have h0 : kernelWeight p k t = (-1 : ℝ)^k * (a / momentDenominator p k) := by
    simp only [kernelWeight, Finset.prod_div_distrib, momentDenominator, a]
  have h1 : kernelWeight p (k+1) t = -kernelWeight p k t * ((t-b)/(b-1)) := by
    rw [kernelWeight, kernelWeight, Finset.prod_range_succ, pow_succ (-1 : ℝ)]
    dsimp [b]
    ring
  rw [h1, h0, hden, hfactor, pow_succ (-1 : ℝ)]
  field_simp [hd, hb]
  ring

lemma kernelWeight_expansion (p m : ℕ) [Fact p.Prime] (t : ℝ) :
    kernelWeight p m t = ∑ k ∈ Finset.range (m+1),
      ((-1 : ℝ)^k / momentDenominator p k) * momentFactor p k t := by
  induction m with
  | zero => simp [kernelWeight, momentDenominator, momentFactor]
  | succ m ih =>
    rw [Finset.sum_range_succ, kernelWeight_increment, ih]

/-- Applies to all surjections in a finite sample by taking S as their index set.
Regrouping puts a single group-dependent quantity in each degree. -/
lemma sum_kernelWeight_expansion {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (p m : ℕ) [Fact p.Prime] :
    ∑ i ∈ S, kernelWeight p m (t i) = ∑ k ∈ Finset.range (m+1),
      ((-1 : ℝ)^k / momentDenominator p k) * ∑ i ∈ S, momentFactor p k (t i) := by
  simp_rw [kernelWeight_expansion]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

open Filter

/-- At any fixed degree, finitely many arithmetic moments suffice. The
normalization N counts fields even when the index set S counts maps. -/
lemma tendsto_kernelWeight_average {ι : ℕ → Type*} (S : ∀ X, Finset (ι X))
    (t : ∀ X, ι X → ℝ) (N : ℕ → ℝ) (p m : ℕ) [Fact p.Prime]
    (hm : ∀ k ≤ m, Tendsto (fun X => (∑ i ∈ S X, momentFactor p k (t X i)) / N X)
      atTop (nhds 1)) :
    Tendsto (fun X => (∑ i ∈ S X, kernelWeight p m (t X i)) / N X) atTop
      (nhds (∑ k ∈ Finset.range (m+1), (-1 : ℝ)^k / momentDenominator p k)) := by
  let c (k : ℕ) := (-1 : ℝ)^k / momentDenominator p k
  have H := tendsto_finsetSum (Finset.range (m+1)) (fun k hk =>
    (hm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).const_mul (c k))
  simpa [sum_kernelWeight_expansion, div_eq_mul_inv, Finset.sum_mul, mul_assoc, c] using H

/-- The double limit needs arithmetic moments one degree at a time.
The last hypothesis is an explicit scalar series, independent of the fields. -/
theorem limit_of_marked_moments {ι : ℕ → Type*} (S : ∀ X, Finset (ι X))
    (t : ∀ X, ι X → ℝ) (N f : ℕ → ℝ) (p : ℕ) [Fact p.Prime] (w : ℝ)
    (bounds : ∀ m X, (∑ i ∈ S X, kernelWeight p (2*m+1) (t X i)) / N X ≤ f X ∧
      f X ≤ (∑ i ∈ S X, kernelWeight p (2*m) (t X i)) / N X)
    (moments : ∀ k, Tendsto (fun X => (∑ i ∈ S X, momentFactor p k (t X i)) / N X)
      atTop (nhds 1))
    (series : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1),
      (-1 : ℝ)^k / momentDenominator p k) atTop (nhds w)) :
    Tendsto f atTop (nhds w) := by
  have h m := tendsto_kernelWeight_average S t N p m (fun k _ => moments k)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_order.1 series).1 a ha)
    have hlo := (tendsto_order.1 (h (2*m+1))).1 a (hm (2*m+1) (by omega))
    exact hlo.mono (fun X hX => hX.trans_le (bounds m X).1)
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_order.1 series).2 b hb)
    have hhi := (tendsto_order.1 (h (2*m))).2 b (hm (2*m) (by omega))
    exact hhi.mono (fun X hX => (bounds m X).2.trans_lt hX)

end Syxtek.CohenLenstra

/-
# Marked kernel polynomials are averages of ordinary quotient counts

For each target G and degree k a single finite list of p-groups works
for every finite abelian source. Each entry carries the same weight.
This combines the classification of extensions with the double count
and the formula for surjections to an elementary abelian group.
-/

namespace Syxtek.CohenLenstra

open ExtensionMarks
open scoped BigOperators

local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

noncomputable local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Fintype (Onto A B) := Fintype.ofFinite _

theorem ordinary_kernel_average (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (B : I → CommGrpCat.{0}),
      0 < Fintype.card I ∧ (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧
      ∀ (A : Type) [CommGroup A] [Finite A],
        (∑ f : Onto A G, momentFactor p k
          (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker)) =
          (∑ i, (Nat.card (Onto A (B i)) : ℝ)) / Fintype.card I := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let C := rootsOfUnity p ℂ
  let E := Fin k → C
  have hc : Nat.card C = p := Complex.card_rootsOfUnity _
  have he (x : E) : x^p = 1 := by
    funext j
    change (x j)^p = 1
    rw [← hc]
    exact pow_card_eq_one'
  obtain ⟨I,inst,B,S,hcard,hB,hclass⟩ := ClassifiedExtensions.finite_family p G E hg he
  have hpos : 0 < Fintype.card I := by rw [← Nat.card_eq_fintype_card,hcard]; exact Nat.card_pos
  refine ⟨I,inst,B,hpos,hB,?_⟩
  intro A _ _
  have (i : I) : Finite (B i) := (hB i).1
  have cover (m : Mark A G E) : ∃! i, ∃ v : Onto A (B i), ExtensionMarks.mark (S i) v = m := by
    obtain ⟨N,T,href⟩ := exists_realizing_extension m
    let v₀ : Onto A (A ⧸ N) := ⟨QuotientGroup.mk' N,QuotientGroup.mk'_surjective N⟩
    obtain ⟨i,⟨e⟩,unique⟩ := hclass (A ⧸ N) T
    refine ⟨i,⟨_,(same_mark_of_equiv T (S i) e.symm v₀).trans href⟩,?_⟩
    rintro j ⟨w,hw⟩
    exact unique j (equiv_of_same_mark (S j) T w v₀ (hw.trans href.symm))
  have count := ordinary_extension_sum (A := A) (G := G) (E := E) (fun i => ↥(B i)) (fun i => (S i).rightHom)
    (fun i => (S i).rightHom_surjective) (fun i => leftEndpoint (S i)) cover
  have hterm (f : Onto A G) : momentFactor p k (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker) =
      (Nat.card (Onto f.val.ker E) : ℝ) := (card_surjections_elementary p f.val.ker C hc k).symm
  simp_rw [hterm]
  apply (eq_div_iff (by exact_mod_cast hpos.ne')).mpr
  rw [← Nat.card_eq_fintype_card,hcard]
  exact_mod_cast count.symm

end Syxtek.CohenLenstra

/-
# Restricting quotients of an abelian group to its Sylow subgroup

Every map to a finite p-group kills a complement of the p-Sylow
subgroup. Restriction is a bijection on homomorphisms and preserves
surjectivity. Thus ordinary quotient counts can use the full class group.
-/

namespace Syxtek.CohenLenstra

theorem card_surjections_sylow (p : ℕ) [Fact p.Prime] {A B : Type*}
    [CommGroup A] [Finite A] [Group B] [Finite B] (P : Sylow p A) (hB : IsPGroup p B) :
    Nat.card {f : A →* B // Function.Surjective f} =
      Nat.card {g : P →* B // Function.Surjective g} := by
  classical
  obtain ⟨K,hK⟩ := Subgroup.exists_right_complement'_of_coprime P.card_coprime_index
  let u := hK.QuotientMulEquiv
  let r : A →* P := u.toMonoidHom.comp (QuotientGroup.mk' K)
  have hr (x : P) : r x = x := by
    change u ((x : A) : A ⧸ K) = x
    apply u.symm.injective
    rw [u.symm_apply_apply]
    rfl
  obtain ⟨j,hj⟩ := hB.exists_card_eq
  have cop : (Nat.card K).Coprime (Nat.card B) := by
    rw [← hK.symm.index_eq_card,hj]
    exact (Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index
  have kills (f : A →* B) (y : K) : f y = 1 := by
    have hpow : (f (y : A))^(Nat.card K) = 1 := by
      change ((f.comp K.subtype) y)^(Nat.card K) = 1
      rw [← map_pow,pow_card_eq_one',map_one]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
      (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_natCard _))
  let restrict (f : A →* B) := f.comp P.toSubgroup.subtype
  have inj : Function.Injective restrict := by
    intro f g h
    ext a
    obtain ⟨⟨x,y⟩,rfl⟩ := hK.2 a
    change f ((x : A)*(y : A)) = g ((x : A)*(y : A))
    rw [map_mul,map_mul,kills f,kills g]
    exact congrArg (fun v : P →* B => v x * 1) h
  have onto : Function.Surjective restrict := by
    intro g
    refine ⟨g.comp r,MonoidHom.ext fun x => ?_⟩
    exact congrArg g (hr x)
  let e := Equiv.ofBijective restrict ⟨inj,onto⟩
  apply Nat.card_congr (Equiv.subtypeEquiv e (fun f => ?_))
  constructor
  · intro hf b
    obtain ⟨a,ha⟩ := hf b
    obtain ⟨⟨x,y⟩,rfl⟩ := hK.2 a
    change f ((x : A)*(y : A)) = b at ha
    rw [map_mul,kills f,mul_one] at ha
    exact ⟨x,ha⟩
  · intro hf b
    obtain ⟨x,hx⟩ := hf b
    exact ⟨(x : A),hx⟩

end Syxtek.CohenLenstra

/-
# Finite linear combinations of ordinary quotient counts

The mass of a combination is the sum of its coefficients. Addition and
scalar multiplication preserve these representations. Two combinations
can share one finite list by putting zero on the unused entries.
-/

namespace Syxtek.CohenLenstra.FiniteLinearStatistics

open scoped BigOperators

abbrev Statistic := ∀ (A : Type) [CommGroup A] [Finite A], ℝ

noncomputable def quotientCount (A : Type) [CommGroup A] (B : CommGrpCat.{0}) : ℝ :=
  Nat.card {f : A →* B // Function.Surjective f}

def Represented (p : ℕ) (S : Statistic) (mass : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (B : I → CommGrpCat.{0}) (a : I → ℝ),
    (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧ (∑ i, a i) = mass ∧
    ∀ (A : Type) [CommGroup A] [Finite A], (∑ i, a i * quotientCount A (B i)) = S A

theorem zero (p : ℕ) : Represented p (fun _ _ _ => 0) 0 := by
  refine ⟨Fin 0,inferInstance,Fin.elim0,Fin.elim0,(fun i => i.elim0),by simp,?_⟩
  intros
  simp

theorem scale {p : ℕ} {S : Statistic} {a : ℝ} (h : Represented p S a) (c : ℝ) :
    Represented p (fun A _ _ => c*S A) (c*a) := by
  obtain ⟨I,inst,B,v,hB,hm,hS⟩ := h
  refine ⟨I,inst,B,fun i => c*v i,hB,?_,?_⟩
  · rw [← Finset.mul_sum,hm]
  · intro A _ _
    simp only [mul_assoc,← Finset.mul_sum,hS]

theorem add {p : ℕ} {S T : Statistic} {a b : ℝ} (hs : Represented p S a) (ht : Represented p T b) :
    Represented p (fun A _ _ => S A+T A) (a+b) := by
  obtain ⟨I,_,B,v,hB,hm,hS⟩ := hs
  obtain ⟨J,_,C,w,hC,hn,hT⟩ := ht
  refine ⟨I ⊕ J,inferInstance,Sum.elim B C,Sum.elim v w,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hB i
    | inr j => exact hC j
  · simp [Fintype.sum_sum_type,hm,hn]
  · intro A _ _
    simp [Fintype.sum_sum_type,hS,hT]

theorem rangeSum {p : ℕ} {S : ℕ → Statistic} {a : ℕ → ℝ}
    (h : ∀ k, Represented p (S k) (a k)) (n : ℕ) :
    Represented p (fun A _ _ => ∑ k ∈ Finset.range n, S k A) (∑ k ∈ Finset.range n, a k) := by
  induction n with
  | zero => simpa using zero p
  | succ n ih => simpa only [Finset.sum_range_succ] using add ih (h n)

theorem commonList {p : ℕ} {S T : Statistic} {a b : ℝ} (hs : Represented p S a) (ht : Represented p T b) :
    ∃ (n : ℕ) (B : Fin n → CommGrpCat.{0}) (l u : Fin n → ℝ),
      (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧ (∑ i, l i) = a ∧ (∑ i, u i) = b ∧
      ∀ (A : Type) [CommGroup A] [Finite A], (∑ i, l i * quotientCount A (B i)) = S A ∧
        (∑ i, u i * quotientCount A (B i)) = T A := by
  classical
  obtain ⟨I,_,B,v,hB,hm,hS⟩ := hs
  obtain ⟨J,_,C,w,hC,hn,hT⟩ := ht
  let e := Fintype.equivFin (I ⊕ J)
  let D : I ⊕ J → CommGrpCat.{0} := Sum.elim B C
  let l : I ⊕ J → ℝ := Sum.elim v (fun _ => 0)
  let u : I ⊕ J → ℝ := Sum.elim (fun _ => 0) w
  have hD (i : I ⊕ J) : Finite (D i) ∧ IsPGroup p (D i) := by cases i <;> first | apply hB | apply hC
  have transport (g : I ⊕ J → ℝ) : (∑ i, g (e.symm i)) = ∑ x, g x := e.symm.sum_comp g
  refine ⟨_,D ∘ e.symm,l ∘ e.symm,u ∘ e.symm,fun i => hD (e.symm i),?_,?_,?_⟩
  · simp only [Function.comp_apply,transport,l,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const_zero,add_zero,hm]
  · simp only [Function.comp_apply,transport,u,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const_zero,zero_add,hn]
  · intro A _ _
    have tl := transport (fun i => l i * quotientCount A (D i))
    have tu := transport (fun i => u i * quotientCount A (D i))
    simp only [Function.comp_apply]
    rw [tl,tu]
    simp [l,u,D,Fintype.sum_sum_type,hS,hT]

end Syxtek.CohenLenstra.FiniteLinearStatistics

/- # The scalar limit in the surjection-moment criterion

For odd p the alternating coefficient series is absolutely convergent.
Its generating function F satisfies F(z)=(1-z/p)F(z/p).
Iteration identifies its value at one with the Cohen–Lenstra product.
-/

namespace Syxtek.CohenLenstra

open Filter
open scoped BigOperators

private noncomputable def coeff (p k : ℕ) : ℝ := (-1 : ℝ)^k / momentDenominator p k

private lemma coeff_zero (p : ℕ) : coeff p 0 = 1 := by simp [coeff, momentDenominator]

private lemma coeff_recur (p k : ℕ) [Fact p.Prime] :
    coeff p (k+1) * (p : ℝ)^(k+1) = coeff p (k+1) - coeff p k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hk : (p : ℝ)^(k+1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero k)).ne'
  have hd := (momentDenominator_pos p k).ne'
  have hstep : momentDenominator p (k+1) =
      momentDenominator p k * ((p : ℝ)^(k+1)-1) := Finset.prod_range_succ _ k
  simp only [coeff, hstep, pow_succ (-1 : ℝ)]
  field_simp [hd, hk]
  ring

private lemma coeff_bound (p k : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ‖coeff p k‖ ≤ (1/2 : ℝ)^k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hden : (2 : ℝ)^k ≤ momentDenominator p k := by
    calc
      (2 : ℝ)^k = ∏ _i ∈ Finset.range k, (2 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun i _ => by norm_num)
        intro i _
        have h := pow_le_pow_right₀ hp.le (show 1 ≤ i+1 by omega)
        rw [pow_one] at h
        linarith
  calc
    ‖coeff p k‖ = 1 / momentDenominator p k := by
      simp [coeff, Real.norm_eq_abs, abs_of_pos (momentDenominator_pos p k)]
    _ ≤ 1 / (2 : ℝ)^k := one_div_le_one_div_of_le (by positivity) hden
    _ = _ := by rw [div_pow, one_pow]

/-- Euler's product identity in the normalization needed for every odd prime. -/
theorem alternating_mass_limit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1),
      (-1 : ℝ)^k / momentDenominator p k) atTop
      (nhds (∏' j : ℕ, (1 - ((p : ℝ)⁻¹)^(j+1)))) := by
  let q := (p : ℝ)⁻¹
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hp
  let row (n k : ℕ) := coeff p k * (q^n)^k
  let F (n : ℕ) := ∑' k, row n k
  have geom : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have bound (n k : ℕ) : ‖row n k‖ ≤ (1/2 : ℝ)^k := by
    have hpow := pow_le_one₀ (pow_nonneg hq0 n) (pow_le_one₀ hq0 hq1.le) (n := k)
    calc
      ‖row n k‖ = ‖coeff p k‖ * (q^n)^k := by
        simp [row, norm_mul, Real.norm_eq_abs, abs_of_nonneg hq0]
      _ ≤ ‖coeff p k‖ := mul_le_of_le_one_right (norm_nonneg _) hpow
      _ ≤ _ := coeff_bound p k hp3
  have summ (n : ℕ) : Summable (row n) := geom.of_norm_bounded (bound n)
  have Fto : Tendsto F atTop (nhds 1) := by
    have pt (k : ℕ) : Tendsto (fun n => row n k) atTop (nhds (if k=0 then 1 else 0)) := by
      cases k with
      | zero => simp [row, coeff_zero]
      | succ k =>
        have z := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).pow (k+1)).const_mul (coeff p (k+1))
        simpa [row] using z
    have h := tendsto_tsum_of_dominated_convergence geom pt (Eventually.of_forall bound)
    simpa [F] using h
  have recF (n : ℕ) : F n = (1 - q^(n+1)) * F (n+1) := by
    let x := q^(n+1)
    have hx : q^n = (p : ℝ)*x := by
      dsimp [x, q]
      rw [pow_succ]
      have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
      field_simp [hp0]
    have pair (k : ℕ) : row n (k+1) + x * row (n+1) k = row (n+1) (k+1) := by
      change coeff p (k+1) * (q^n)^(k+1) + x * (coeff p k * x^k) =
        coeff p (k+1) * x^(k+1)
      rw [hx, mul_pow]
      calc
        _ = (coeff p (k+1) * (p:ℝ)^(k+1) + coeff p k) * x^(k+1) := by ring
        _ = _ := by rw [coeff_recur]; ring
    have shift (n : ℕ) := (summable_nat_add_iff 1).2 (summ n)
    have sumPair : (∑' k, row n (k+1)) + x * F (n+1) = ∑' k, row (n+1) (k+1) := by
      rw [show x * F (n+1) = ∑' k, x * row (n+1) k by rw [tsum_mul_left]]
      rw [← (shift n).tsum_add ((summ (n+1)).mul_left x)]
      exact tsum_congr pair
    have hn : F n = 1 + ∑' k, row n (k+1) := by
      simpa [F, row, coeff_zero] using (summ n).tsum_eq_zero_add
    have hn' : F (n+1) = 1 + ∑' k, row (n+1) (k+1) := by
      simpa [F, row, coeff_zero] using (summ (n+1)).tsum_eq_zero_add
    change F n = (1-x) * F (n+1)
    linarith
  have iter (n : ℕ) : (∏ j ∈ Finset.range n, (1 - q^(j+1))) * F n = F 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc, ← recF, ih]
  have mq : Multipliable (fun j : ℕ => 1 - q^(j+1)) := by
    have hs := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0 hq1)
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  have hv := mq.hasProd.tendsto_prod_nat.mul Fto
  have hprod : (∏' j : ℕ, (1-q^(j+1))) = F 0 := by
    have hlim : Tendsto (fun _ : ℕ => F 0) atTop (nhds (∏' j : ℕ, (1-q^(j+1)))) := by
      simpa only [iter, mul_one] using hv
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  change Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1), coeff p k) atTop
    (nhds (∏' j : ℕ, (1-q^(j+1))))
  rw [hprod]
  have h := (summ 0).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa [F, row, Function.comp_def] using h

end Syxtek.CohenLenstra

/-
# Uniform finite bounds on a Sylow isomorphism type

Express each kernel polynomial as an average of ordinary quotient counts.
The odd and even truncations bound the indicator for every finite abelian
source. Their coefficient masses tend to the Cohen–Lenstra weight.
-/

namespace Syxtek.CohenLenstra

open FiniteLinearStatistics ExtensionMarks CohenLenstraHeuristics Filter
open scoped BigOperators Classical

local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

noncomputable local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Fintype (Onto A B) := Fintype.ofFinite _

private noncomputable def markedStat (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (k : ℕ) : Statistic := fun A _ _ =>
  let P : Sylow p A := default
  ∑ f : Onto P G, momentFactor p k (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker)

private theorem marked_represented (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (k : ℕ) : Represented p (markedStat p G k) 1 := by
  obtain ⟨I,inst,B,hpos,hB,ha⟩ := ordinary_kernel_average p G hg k
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨I,inst,B,fun _ => (Fintype.card I : ℝ)⁻¹,hB,?_,?_⟩
  · simp [nsmul_eq_mul,hn]
  · intro A _ _
    let P : Sylow p A := default
    have counts (i : I) : quotientCount A (B i) = (Nat.card (Onto P (B i)) : ℝ) := by
      have : Finite (B i) := (hB i).1
      change (Nat.card (Onto A (B i)) : ℝ) = _
      exact_mod_cast card_surjections_sylow p P (hB i).2
    change _ = ∑ f : Onto P G, momentFactor p k (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker)
    simp_rw [counts]
    rw [← Finset.mul_sum,ha P,div_eq_mul_inv,mul_comm]

private noncomputable def sieveCoeff (p k : ℕ) : ℝ := (-1 : ℝ)^k / momentDenominator p k

private noncomputable def cutMass (p : ℕ) (G : Type) [CommGroup G] (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), sieveCoeff p k) / Nat.card (G ≃* G)

private noncomputable def cutStat (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (n : ℕ) : Statistic := fun A _ _ =>
  (∑ k ∈ Finset.range (n+1), sieveCoeff p k * markedStat p G k A) / Nat.card (G ≃* G)

private theorem cut_represented (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (n : ℕ) : Represented p (cutStat p G n) (cutMass p G n) := by
  let S (k : ℕ) : Statistic := fun A _ _ => sieveCoeff p k * markedStat p G k A
  have h (k : ℕ) : Represented p (S k) (sieveCoeff p k) := by
    simpa only [S,mul_one] using FiniteLinearStatistics.scale (marked_represented p G hg k) (sieveCoeff p k)
  have H := FiniteLinearStatistics.scale (rangeSum h (n+1)) (Nat.card (G ≃* G) : ℝ)⁻¹
  delta cutStat cutMass
  simpa only [S,div_eq_mul_inv,mul_comm] using H

private theorem cut_bounds (p m : ℕ) [Fact p.Prime] (G A : Type) [CommGroup G] [Finite G]
    [CommGroup A] [Finite A] :
    let event : ℝ := if ∃ Q : Sylow p A, Nonempty (Q ≃* G) then 1 else 0
    cutStat p G (2*m+1) A ≤ event ∧ event ≤ cutStat p G (2*m) A := by
  classical
  let P : Sylow p A := default
  let t (f : Onto P G) : ℝ := Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker
  let a : ℝ := Nat.card (G ≃* G)
  have hpos : 0 < a := by
    dsimp [a]
    exact_mod_cast (Nat.card_pos (α := G ≃* G))
  let event : ℝ := if ∃ Q : Sylow p A, Nonempty (Q ≃* G) then 1 else 0
  have hi : (Nat.card (P ≃* G) : ℝ) = event * a := by
    by_cases he : ∃ Q : Sylow p A, Nonempty (Q ≃* G)
    · obtain ⟨Q,⟨e⟩⟩ := he
      let u := (P.equiv Q).trans e
      let v : (P ≃* G) ≃ (G ≃* G) :=
        { toFun := fun z => u.symm.trans z
          invFun := fun z => u.trans z
          left_inv := fun z => MulEquiv.ext (fun x => by simp)
          right_inv := fun z => MulEquiv.ext (fun x => by simp) }
      have hh : ∃ Q : Sylow p A, Nonempty (Q ≃* G) := ⟨Q,⟨e⟩⟩
      simp only [event,if_pos hh,one_mul,a,Nat.card_congr v]
    · have : IsEmpty (P ≃* G) := ⟨fun e => he ⟨P,⟨e⟩⟩⟩
      simp [event,he]
  have hcut (n : ℕ) : cutStat p G n A = (∑ f : Onto P G, kernelWeight p n (t f)) / a := by
    rw [sum_kernelWeight_expansion]
    rfl
  have h := surjection_sieve (A := P) (G := G) p m P.isPGroup'
  change (∑ f : Onto P G, kernelWeight p (2*m+1) (t f)) ≤ (Nat.card (P ≃* G) : ℝ) ∧
    (Nat.card (P ≃* G) : ℝ) ≤ ∑ f : Onto P G, kernelWeight p (2*m) (t f) at h
  rw [hi] at h
  change cutStat p G (2*m+1) A ≤ event ∧ event ≤ cutStat p G (2*m) A
  rw [hcut,hcut]
  exact ⟨(div_le_iff₀ hpos).mpr h.1,(le_div_iff₀ hpos).mpr h.2⟩

/-- The finite-group hypothesis in the second official reduction. -/
theorem finite_ordinary_bounds :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H2 := by
  classical
  intro p _ hp G _ _ hg ε hε
  let w := cohenLenstraWeight p 0 G
  have lim : Tendsto (cutMass p G) atTop (nhds w) := by
    have h := (alternating_mass_limit p hp).div_const (Nat.card (G ≃* G) : ℝ)
    delta cutMass
    simpa only [sieveCoeff,w,cohenLenstraWeight,Nat.add_zero,pow_zero,one_mul,
      zpow_neg,zpow_natCast,inv_pow] using h
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.1 ((tendsto_order.1 lim).1 (w-ε) (by linarith))
  obtain ⟨m₂,hm₂⟩ := eventually_atTop.1 ((tendsto_order.1 lim).2 (w+ε) (by linarith))
  let m := max m₁ m₂
  obtain ⟨n,B,l,u,hB,hl,hu,he⟩ := commonList
    (cut_represented p G hg (2*m+1)) (cut_represented p G hg (2*m))
  refine ⟨n,B,l,u,hB,?_,?_,?_⟩
  · rw [hl]
    exact hm₁ _ (by dsimp [m]; omega)
  · rw [hu]
    exact hm₂ _ (by dsimp [m]; omega)
  · intro A _ _
    have hb := cut_bounds p m G A
    have hh := he A
    simpa only [← hh.1,← hh.2,quotientCount] using hb

end Syxtek.CohenLenstra

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H2 := Syxtek.CohenLenstra.finite_ordinary_bounds
