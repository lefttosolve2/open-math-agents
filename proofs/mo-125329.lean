import OMAStatements.S_mo_125329
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic

open OMA.S_mo_125329 Polynomial

namespace OMA.P_mo_125329

lemma after_bijective {p : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hg : Function.Bijective g) :
    IsFIsomorphism p (g.comp f) ↔ IsFIsomorphism p f := by
  constructor
  · intro h
    refine ⟨fun x hx => h.1 x (by simp [hx]), fun y => ?_⟩
    obtain ⟨n, x, hx⟩ := h.2 (g y)
    exact ⟨n, x, hg.1 (by simpa only [RingHom.comp_apply, map_pow] using hx)⟩
  · intro h
    refine ⟨fun x hx => h.1 x (hg.1 (hx.trans (map_zero g).symm)), fun z => ?_⟩
    obtain ⟨y, rfl⟩ := hg.2 z
    obtain ⟨n, x, hx⟩ := h.2 y
    exact ⟨n, x, by simp [hx, map_pow]⟩

lemma eval_mk (p n : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) :
    evalZeroQuot p n hp (Ideal.Quotient.mk _ f) = f.coeff 0 := by
  unfold evalZeroQuot
  rw [Ideal.Quotient.lift_mk]
  change f.eval₂ (RingHom.id _) 0 = _
  rw [eval₂_at_zero, RingHom.id_apply]

end OMA.P_mo_125329

open OMA.P_mo_125329

theorem OMA.solution : type_of% @OMA.S_mo_125329.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp R S _ _ _ _ f hf
    have hb := (PrimeSpectrum.isHomeomorph_comap f
      (fun y => let ⟨n, x, hx⟩ := hf.2 y; ⟨p ^ n, pow_pos hp.pos _, x, hx⟩)
      (fun x hx => mem_nilradical.mpr (by
        obtain ⟨n, hn⟩ := hf.1 x hx
        exact ⟨p ^ n, hn⟩))).bijective
    constructor
    · intro P hP
      obtain ⟨Q, hQ⟩ := hb.2 ⟨P, hP⟩
      refine ⟨Q.asIdeal, ⟨Q.isPrime, congrArg PrimeSpectrum.asIdeal hQ⟩, ?_⟩
      intro J hJ
      exact congrArg PrimeSpectrum.asIdeal
        (hb.1 (show PrimeSpectrum.comap f ⟨J, hJ.1⟩ = _ from
          (PrimeSpectrum.ext_iff.mpr hJ.2).trans hQ.symm))
    · intro Q J hQ hJ
      refine ⟨fun h y hy => ?_, Ideal.comap_mono⟩
      obtain ⟨n, x, hx⟩ := hf.2 y
      apply hJ.mem_of_pow_mem (p ^ n)
      rw [← hx]
      exact h (show f x ∈ Q from hx ▸ Q.pow_mem_of_mem hy _ (pow_pos hp.pos _))
  · intro p R S T _ _ _ f g hf hg
    constructor
    · intro x hx
      obtain ⟨m, hm⟩ := hg.1 (f x) hx
      obtain ⟨n, hn⟩ := hf.1 (x ^ (p ^ m)) (by rw [map_pow, hm])
      exact ⟨m + n, by rwa [pow_add, pow_mul]⟩
    · intro z
      obtain ⟨m, y, hy⟩ := hg.2 z
      obtain ⟨n, x, hx⟩ := hf.2 y
      exact ⟨m + n, x, by rw [RingHom.comp_apply, hx, map_pow, hy, pow_add, pow_mul]⟩
  · intro p hp n R S _ _ f hf
    constructor
    · intro x hx
      choose k hk using fun i => (hf i).1 (x i) (congrFun hx i)
      let m := Finset.univ.sup k
      refine ⟨m, funext fun i => ?_⟩
      have hi : k i ≤ m := Finset.le_sup (f := k) (Finset.mem_univ i)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      change (x i) ^ (p ^ m) = 0
      rw [hj, pow_add, pow_mul, hk i, zero_pow (pow_ne_zero _ hp.ne_zero)]
    · intro y
      choose k x hx using fun i => (hf i).2 (y i)
      let m := Finset.univ.sup k
      refine ⟨m, fun i => x i ^ (p ^ (m - k i)), funext fun i => ?_⟩
      have hi : k i ≤ m := Finset.le_sup (f := k) (Finset.mem_univ i)
      change f i (x i ^ (p ^ (m - k i))) = y i ^ (p ^ m)
      rw [map_pow, hx i, ← pow_mul, ← pow_add, Nat.add_sub_of_le hi]
  · intro p G _ Q
    letI := Q.commRingH
    letI := Q.commRingObj
    constructor
    · intro htop h
      let T : {E : Subgroup G // IsElemAbelian p E} := ⟨⊤, htop⟩
      refine ⟨fun x y e => h.1 (congrArg (fun z : QuillenLimit Q => z.val T) e), ?_⟩
      intro z
      obtain ⟨x, hx⟩ := h.2 (z.val T)
      refine ⟨x, Subtype.ext (funext fun E => ?_)⟩
      change Q.res E x = z.val E
      rw [← Q.res_incl (E₁ := E) (E₂ := T) le_top x, hx]
      exact z.property.1 E T le_top
    · intro ht hbot
      let B : {E : Subgroup G // IsElemAbelian p E} := ⟨⊥, hbot⟩
      have he (E : {E : Subgroup G // IsElemAbelian p E}) : E = B :=
        Subtype.ext (le_antisymm (fun g hg => Subgroup.mem_bot.mpr (ht g (E.property.2 g hg))) bot_le)
      let e := (Pi.evalRingHom Q.obj B).comp (QuillenLimit Q).subtype
      have hb : Function.Bijective e := by
        refine ⟨fun x y h => Subtype.ext (funext fun E => ?_), fun y => ?_⟩
        · cases he E
          exact h
        · let f (E : {E : Subgroup G // IsElemAbelian p E}) : Q.obj E := (he E).symm ▸ y
          refine ⟨⟨f, ?_⟩, ?_⟩
          · change (∀ E₁ E₂ (h : E₁.val ≤ E₂.val), Q.incl h (f E₂) = f E₁) ∧
                (∀ g E E' (h : ∀ x, x ∈ E'.val ↔ g * x * g⁻¹ ∈ E.val), Q.conj g E E' h (f E) = f E')
            constructor
            · intro E₁ E₂ hi
              obtain rfl := he E₁
              obtain rfl := he E₂
              exact Q.incl_id B (f B)
            · intro g E E' hc
              obtain rfl := he E
              obtain rfl := he E'
              exact Q.conj_eq_id g B hc (fun x hx => by
                have hx' : x = 1 := Subgroup.mem_bot.mp hx
                simp [hx']) (f B)
          · change f B = y
            simp [f]
      exact (after_bijective (p := p) (quillenRes Q) e hb).symm
  · intro p hp
    let Xp : Polynomial (ZMod p) := X
    refine ⟨fun n => ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨g, rfl⟩ := X_dvd_iff.mpr (show f.coeff 0 = 0 by rwa [eval_mk] at hx)
      refine ⟨n + 1, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd, mul_pow]
      exact dvd_mul_right _ _
    · intro y
      refine ⟨0, Ideal.Quotient.mk _ (C y), ?_⟩
      simp [eval_mk]
    · intro h
      let x (n : ℕ) : truncPolyQuot p n := Ideal.Quotient.mk _ Xp
      obtain ⟨k, hk⟩ := h.1 x (funext fun n => by
        change evalZeroQuot p n hp (Ideal.Quotient.mk _ Xp) = 0
        simp [eval_mk, Xp])
      have hz : (Ideal.Quotient.mk _ Xp : truncPolyQuot p k) ^ (p ^ k) = 0 := congrFun hk k
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd, X_pow_dvd_iff] at hz
      haveI : Fact p.Prime := ⟨hp⟩
      simpa [Xp] using hz (p ^ k) (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self k))
  · intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨fun n => ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      have h := expand_injective (R := ZMod p) (pow_pos hp.pos (n + 1))
      exact ⟨0, by simpa using h (show expand (ZMod p) (p ^ (n + 1)) x =
        expand (ZMod p) (p ^ (n + 1)) 0 from hx.trans (map_zero _).symm)⟩
    · intro y
      refine ⟨n + 1, y, ?_⟩
      have hmap : iterateFrobenius (ZMod p) p (n + 1) = RingHom.id _ := by
        ext a
        exact ZMod.pow_card_pow a
      change expand (ZMod p) (p ^ (n + 1)) y = _
      simpa only [hmap, Polynomial.map_id] using map_iterateFrobenius_expand p y (n + 1)
    · intro h
      obtain ⟨k, f, hf⟩ := h.2 (fun _ => X)
      have he : expand (ZMod p) (p ^ (k + 1)) (f k) = (X : Polynomial (ZMod p)) ^ (p ^ k) :=
        congrFun hf k
      have hd : ¬ p ^ (k + 1) ∣ p ^ k :=
        fun d => (not_le_of_gt (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self k)))
          (Nat.le_of_dvd (pow_pos hp.pos k) d)
      have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff (p ^ k)) he
      simpa [coeff_expand (pow_pos hp.pos (k + 1)), hd] using hc
