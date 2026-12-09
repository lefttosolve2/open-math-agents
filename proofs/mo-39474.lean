import OMAStatements.S_mo_39474
import Mathlib

namespace MO39474Proof

universe u v w

instance homFinite {A : Type v} {B : Type w} [NonAssocSemiring A] [NonAssocSemiring B]
    [Finite A] [Finite B] : Finite (A →+* B) :=
  Finite.of_injective (fun f : A →+* B => (f : A → B)) DFunLike.coe_injective

/-- Connected: nontrivial, with only the idempotents 0 and 1. -/
def Conn (L : Type v) [CommRing L] : Prop :=
  Nontrivial L ∧ ∀ x : L, IsIdempotentElem x → x = 0 ∨ x = 1

lemma prodHom_bij {A : Type u} {B : Type u} {L : Type v} [CommRing A] [CommRing B] [CommRing L]
    (hL : Conn L) :
    Function.Bijective (Sum.elim (fun g : A →+* L => g.comp (RingHom.fst A B))
      (fun h : B →+* L => h.comp (RingHom.snd A B))) := by
  have := hL.1
  constructor
  · rintro (g | h) (g' | h') hgh
    · congr 1
      ext a
      simpa using RingHom.congr_fun hgh (a, 0)
    · have := RingHom.congr_fun hgh (1, 0)
      simp at this
    · have := RingHom.congr_fun hgh (1, 0)
      simp at this
    · congr 1
      ext b
      simpa using RingHom.congr_fun hgh (0, b)
  · intro f
    have hid : IsIdempotentElem (f (1, 0)) := by
      rw [IsIdempotentElem, ← map_mul]
      simp
    rcases hL.2 _ hid with h0 | h1
    · have h01 : f (0, 1) = 1 := by
        have : ((0 : A), (1 : B)) = 1 - (1, 0) := by ext <;> simp
        rw [this, map_sub, h0, map_one, sub_zero]
      refine ⟨Sum.inr
        { toFun := fun b => f (0, b)
          map_one' := h01
          map_mul' := fun x y => by rw [← map_mul]; simp
          map_zero' := map_zero f
          map_add' := fun x y => by rw [← map_add]; simp }, ?_⟩
      ext ⟨a, b⟩
      have : ((a, b) : A × B) * (0, 1) = (0, b) := by ext <;> simp
      simp only [Sum.elim_inr, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Function.comp_apply, RingHom.coe_snd]
      rw [← this, map_mul, h01, mul_one]
    · refine ⟨Sum.inl
        { toFun := fun a => f (a, 0)
          map_one' := h1
          map_mul' := fun x y => by rw [← map_mul]; simp
          map_zero' := map_zero f
          map_add' := fun x y => by rw [← map_add]; simp }, ?_⟩
      ext ⟨a, b⟩
      have : ((a, b) : A × B) * (1, 0) = (a, 0) := by ext <;> simp
      simp only [Sum.elim_inl, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Function.comp_apply, RingHom.coe_fst]
      rw [← this, map_mul, h1, mul_one]

lemma card_hom_prod {A : Type u} {B : Type u} {L : Type v} [CommRing A] [CommRing B] [CommRing L]
    [Finite A] [Finite B] [Finite L] (hL : Conn L) :
    Nat.card (A × B →+* L) = Nat.card (A →+* L) + Nat.card (B →+* L) := by
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective _ (prodHom_bij (A := A) (B := B) hL))).symm

lemma card_hom_congr {A : Type u} {B : Type u} {L : Type v} [CommRing A] [CommRing B]
    [CommRing L] (e : A ≃+* B) : Nat.card (A →+* L) = Nat.card (B →+* L) :=
  Nat.card_congr
    { toFun := fun f => f.comp e.symm.toRingHom
      invFun := fun g => g.comp e.toRingHom
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp }

lemma card_hom_conn {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Finite R] [Finite S] [Finite T] (e : (R × T) ≃+* (S × T))
    {L : Type v} [CommRing L] [Finite L] (hL : Conn L) :
    Nat.card (R →+* L) = Nat.card (S →+* L) := by
  have h := card_hom_congr (L := L) e
  rw [card_hom_prod hL, card_hom_prod hL] at h
  omega

lemma conn_quot {X : Type u} [CommRing X] (I : Ideal X) [I.IsMaximal] (m : ℕ) (hm : 0 < m) :
    Conn (X ⧸ I ^ m) := by
  have hle : I ^ m ≤ I := Ideal.pow_le_self hm.ne'
  have hne : I ^ m ≠ ⊤ := fun h => (Ideal.IsMaximal.ne_top inferInstance) (top_le_iff.mp (h ▸ hle))
  have : Nontrivial (X ⧸ I ^ m) := Ideal.Quotient.nontrivial_iff.mpr hne
  refine ⟨inferInstance, ?_⟩
  have key : ∀ y : X ⧸ I ^ m, IsIdempotentElem y → ∀ x : X, Ideal.Quotient.mk _ x = y →
      x ∈ I → y = 0 := by
    intro y hy x hx hxI
    have h1 : y ^ m = y := hy.pow_eq hm.ne'
    rw [← h1, ← hx, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hxI m
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmem : x * (1 - x) ∈ I := by
    apply hle
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, mul_sub, mul_one, hy.eq,
      sub_self]
  rcases (Ideal.IsMaximal.isPrime inferInstance).mem_or_mem hmem with h | h
  · exact Or.inl (key _ hy x rfl h)
  · right
    have := key (1 - Ideal.Quotient.mk _ x) hy.one_sub (1 - x) (by simp) h
    exact (sub_eq_zero.mp this).symm

/-- Homomorphisms into a product. -/
def homPiEquiv {A : Type u} {ι : Type v} (L : ι → Type w) [CommRing A] [∀ i, CommRing (L i)] :
    (A →+* ∀ i, L i) ≃ ∀ i, (A →+* L i) where
  toFun f i := (Pi.evalRingHom L i).comp f
  invFun g := RingHom.pi g
  left_inv f := by ext; rfl
  right_inv g := by funext i; ext; rfl

/-- Homomorphisms into isomorphic targets. -/
def homCodEquiv {A : Type u} {X : Type v} {Y : Type w} [CommRing A] [CommRing X] [CommRing Y]
    (φ : X ≃+* Y) : (A →+* X) ≃ (A →+* Y) where
  toFun f := φ.toRingHom.comp f
  invFun g := φ.symm.toRingHom.comp g
  left_inv f := by ext; simp
  right_inv g := by ext; simp

lemma card_hom_all {R S : Type u} [CommRing R] [CommRing S]
    (H : ∀ (L : Type u) [CommRing L] [Finite L], Conn L →
      Nat.card (R →+* L) = Nat.card (S →+* L))
    (X : Type u) [CommRing X] [Finite X] : Nat.card (R →+* X) = Nat.card (S →+* X) := by
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_nilradical (R := X)
  have hk' : nilradical X ^ (k + 1) = ⊥ := by
    rw [pow_succ, hk, zero_mul, Ideal.zero_eq_bot]
  let φ : X ≃+* ∀ I : MaximalSpectrum X, X ⧸ I.asIdeal ^ (k + 1) :=
    (RingEquiv.quotientBot X).symm.trans ((Ideal.quotEquivOfEq hk'.symm).trans
      (IsArtinianRing.quotNilradicalPowEquivPi X (k + 1)).toRingEquiv)
  have : Fintype (MaximalSpectrum X) := Fintype.ofFinite _
  have hfin : ∀ I : MaximalSpectrum X, Finite (X ⧸ I.asIdeal ^ (k + 1)) :=
    fun I => Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have e1 : ∀ (A : Type u) [CommRing A], Nat.card (A →+* X) =
      ∏ I : MaximalSpectrum X, Nat.card (A →+* X ⧸ I.asIdeal ^ (k + 1)) := by
    intro A _
    rw [← Nat.card_pi]
    exact Nat.card_congr ((homCodEquiv φ).trans (homPiEquiv _))
  rw [e1 R, e1 S]
  refine Finset.prod_congr rfl fun I _ => ?_
  have := I.isMaximal
  exact H _ (conn_quot _ _ (Nat.succ_pos k))

instance subringFinite {X : Type u} [Ring X] [Finite X] : Finite (Subring X) :=
  Finite.of_injective (fun Y : Subring X => (Y : Set X)) SetLike.coe_injective

/-- Homomorphisms with a given range are the surjections onto that range. -/
def fiberEquiv {A X : Type u} [CommRing A] [CommRing X] (Y : Subring X) :
    {f : A →+* X // f.range = Y} ≃ {g : A →+* Y // g.range = ⊤} where
  toFun f := ⟨f.1.codRestrict Y (fun x => by have := f.1.mem_range_self x; rwa [f.2] at this), by
    rw [RingHom.range_eq_top]
    rintro ⟨y, hy⟩
    rw [← f.2] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩⟩
  invFun g := ⟨Y.subtype.comp g.1, by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (g.1 x).2
    · intro hy
      obtain ⟨x, hx⟩ := (RingHom.range_eq_top.mp g.2) ⟨y, hy⟩
      exact ⟨x, by simp [hx]⟩⟩
  left_inv f := by ext; rfl
  right_inv g := by ext; rfl

lemma card_hom_sum {A X : Type u} [CommRing A] [CommRing X] [Finite A] [Finite X]
    [Fintype (Subring X)] :
    Nat.card (A →+* X) = ∑ Y : Subring X, Nat.card {g : A →+* Y // g.range = ⊤} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : A →+* X => f.range)), Nat.card_sigma]
  exact Finset.sum_congr rfl fun Y _ => Nat.card_congr (fiberEquiv Y)

lemma surj_eq {R S : Type u} [CommRing R] [CommRing S] [Finite R] [Finite S]
    (H : ∀ (X : Type u) [CommRing X] [Finite X], Nat.card (R →+* X) = Nat.card (S →+* X)) :
    ∀ (N : ℕ) (X : Type u) [CommRing X] [Finite X], Nat.card X = N →
      Nat.card {f : R →+* X // f.range = ⊤} = Nat.card {f : S →+* X // f.range = ⊤} := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro X _ _ hN
  classical
  have : Fintype (Subring X) := Fintype.ofFinite _
  have h := H X
  rw [card_hom_sum, card_hom_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊤),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊤)] at h
  have hrest : ∑ Y ∈ (Finset.univ : Finset (Subring X)).erase ⊤,
        Nat.card {g : R →+* ↥Y // g.range = ⊤} =
      ∑ Y ∈ (Finset.univ : Finset (Subring X)).erase ⊤,
        Nat.card {g : S →+* ↥Y // g.range = ⊤} := by
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hYne : Y ≠ ⊤ := Finset.ne_of_mem_erase hY
    have hlt : Nat.card Y < N := by
      rw [← hN]
      obtain ⟨x, hx⟩ : ∃ x, x ∉ Y := by
        by_contra hc
        exact hYne (eq_top_iff.mpr fun x _ => by by_contra h; exact hc ⟨x, h⟩)
      exact Finite.card_subtype_lt hx
    exact ih _ hlt Y rfl
  rw [hrest] at h
  have h2 := Nat.add_right_cancel h
  rw [← Nat.card_congr (fiberEquiv ⊤), ← Nat.card_congr (fiberEquiv ⊤)] at h2
  exact h2

theorem ring_cancel {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Finite R] [Finite S] [Finite T] (e : (R × T) ≃+* (S × T)) : Nonempty (R ≃+* S) := by
  have H := card_hom_all (R := R) (S := S) (fun L _ _ hL => card_hom_conn e hL)
  have hs := surj_eq H
  have pos : ∀ (A : Type u) [CommRing A] [Finite A],
      0 < Nat.card {f : A →+* A // f.range = ⊤} := fun A _ _ =>
    Nat.card_pos_iff.mpr ⟨⟨⟨RingHom.id A, RingHom.range_eq_top.mpr Function.surjective_id⟩⟩,
      inferInstance⟩
  obtain ⟨⟨g, hg⟩, -⟩ := Nat.card_pos_iff.mp ((hs _ R rfl) ▸ pos R)
  obtain ⟨⟨g', hg'⟩, -⟩ := Nat.card_pos_iff.mp ((hs _ S rfl).symm ▸ pos S)
  have hle1 := Nat.card_le_card_of_surjective g (RingHom.range_eq_top.mp hg)
  have hle2 := Nat.card_le_card_of_surjective g' (RingHom.range_eq_top.mp hg')
  have hb : Function.Bijective g :=
    (RingHom.range_eq_top.mp hg).bijective_of_nat_card_le (by omega)
  exact ⟨(RingEquiv.ofBijective g hb).symm⟩

end MO39474Proof

theorem OMA.solution : type_of% @OMA.S_mo_39474.main := by
  intro p n hp hn R S T _ _ _ _ _ _ _ _ _ e
  obtain ⟨φ⟩ := MO39474Proof.ring_cancel e.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := φ) fun x => ?_⟩
  have h : (φ : R →+* S).comp (algebraMap (ZMod (p ^ n)) R) = algebraMap (ZMod (p ^ n)) S :=
    Subsingleton.elim _ _
  exact RingHom.congr_fun h x
