import OMAStatements.S_mo_331989
import Mathlib

open AlgebraicGeometry CategoryTheory Opposite

namespace MO331989

/-! ### Section 1: Part 2 (Topological embedding + stalkwise surjective `f.c` implies `Mono f`) -/

section Part2

lemma stalkMap_eq_stalkFunctor_comp_stalkPushforward {X U : Scheme.{0}} (f : U ⟶ X) (u : U) :
    f.stalkMap u =
      (TopCat.Presheaf.stalkFunctor CommRingCat (f.toLRSHom.base u)).map f.toLRSHom.c ≫
        TopCat.Presheaf.stalkPushforward CommRingCat f.toLRSHom.base U.presheaf u := by
  apply TopCat.Presheaf.stalk_hom_ext X.presheaf
  intro V hV
  apply CommRingCat.hom_ext
  ext s
  have h1 : (f.stalkMap u) (X.presheaf.germ V (f.toLRSHom.base u) hV s) =
      U.presheaf.germ ((TopologicalSpace.Opens.map f.toLRSHom.base).obj V) u hV
        (f.toLRSHom.c.app (op V) s) :=
    congr_arg (fun m => m s) (PresheafedSpace.stalkMap_germ f.toLRSHom.toHom V u hV)
  have h2 : ((TopCat.Presheaf.stalkFunctor CommRingCat (f.toLRSHom.base u)).map f.toLRSHom.c)
        (X.presheaf.germ V (f.toLRSHom.base u) hV s) =
      ((TopCat.Presheaf.pushforward CommRingCat f.toLRSHom.base).obj U.presheaf).germ
        V (f.toLRSHom.base u) hV (f.toLRSHom.c.app (op V) s) :=
    congr_arg (fun m => m s)
      (TopCat.Presheaf.stalkFunctor_map_germ V (f.toLRSHom.base u) hV f.toLRSHom.c)
  have h3 : (TopCat.Presheaf.stalkPushforward CommRingCat f.toLRSHom.base U.presheaf u)
        (((TopCat.Presheaf.pushforward CommRingCat f.toLRSHom.base).obj U.presheaf).germ
          V (f.toLRSHom.base u) hV (f.toLRSHom.c.app (op V) s)) =
      U.presheaf.germ ((TopologicalSpace.Opens.map f.toLRSHom.base).obj V) u hV
        (f.toLRSHom.c.app (op V) s) :=
    congr_arg (fun m => m (f.toLRSHom.c.app (op V) s))
      (TopCat.Presheaf.stalkPushforward_germ CommRingCat f.toLRSHom.base U.presheaf V u hV)
  change (f.stalkMap u) (X.presheaf.germ V (f.toLRSHom.base u) hV s) =
    (TopCat.Presheaf.stalkPushforward CommRingCat f.toLRSHom.base U.presheaf u)
      (((TopCat.Presheaf.stalkFunctor CommRingCat (f.toLRSHom.base u)).map f.toLRSHom.c)
        (X.presheaf.germ V (f.toLRSHom.base u) hV s))
  exact h1.trans (h3.symm.trans (congr_arg _ h2.symm))

lemma surjective_stalkPushforward_of_isEmbedding {X U : Scheme.{0}} (f : U ⟶ X)
    (hEmb : Topology.IsEmbedding f) (u : U) :
    Function.Surjective
      (TopCat.Presheaf.stalkPushforward CommRingCat f.toLRSHom.base U.presheaf u) := by
  intro t
  obtain ⟨W, huW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq U.presheaf t
  obtain ⟨S, hSopen, hSW⟩ := hEmb.isInducing.isOpen_iff.mp W.isOpen
  let V : TopologicalSpace.Opens X := ⟨S, hSopen⟩
  have hmap : (TopologicalSpace.Opens.map f.toLRSHom.base).obj V = W := by
    ext x
    exact Set.ext_iff.mp hSW x
  have hfuV : f.toLRSHom.base u ∈ V := by
    change u ∈ f ⁻¹' S
    rw [hSW]
    exact huW
  let s' : ((TopCat.Presheaf.pushforward CommRingCat f.toLRSHom.base).obj U.presheaf).obj (op V) :=
    U.presheaf.map (eqToHom hmap).op s
  refine ⟨((TopCat.Presheaf.pushforward CommRingCat f.toLRSHom.base).obj U.presheaf).germ
    V (f.toLRSHom.base u) hfuV s', ?_⟩
  have hgerm := TopCat.Presheaf.stalkPushforward_germ CommRingCat f.toLRSHom.base U.presheaf
    V u hfuV
  have happ := congr_arg (fun m => m s') hgerm
  dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at happ
  rw [happ]
  have hres : U.presheaf.map (eqToHom hmap).op ≫
      U.presheaf.germ ((TopologicalSpace.Opens.map f.toLRSHom.base).obj V) u hfuV =
      U.presheaf.germ W u huW := by
    subst hmap
    simp
  exact congr_arg (fun m => m s) hres

lemma lrs_hom_eq_of_base_eq_of_stalkMap_eq {T U : LocallyRingedSpace.{0}}
    (g₁ g₂ : T ⟶ U) (hb : g₁.base = g₂.base)
    (hs : ∀ t : T.toTopCat, ∀ V : TopologicalSpace.Opens U.toTopCat,
      (ht : g₁.base t ∈ V) → ∀ s : U.presheaf.obj (op V),
      (g₁.toHom.stalkMap t) (U.presheaf.germ V (g₁.base t) ht s) =
      (g₂.toHom.stalkMap t) (U.presheaf.germ V (g₂.base t) (by rw [← hb]; exact ht) s)) :
    g₁ = g₂ := by
  rcases g₁ with ⟨⟨b₁, c₁⟩, h₁⟩
  rcases g₂ with ⟨⟨b₂, c₂⟩, h₂⟩
  dsimp only at hb hs
  subst hb
  congr 1
  congr 1
  apply NatTrans.ext
  funext opV
  cases opV with
  | op V =>
    apply CommRingCat.hom_ext
    ext s
    apply TopCat.Presheaf.section_ext T.sheaf ((TopologicalSpace.Opens.map b₁).obj V)
    intro t ht
    have hsm1 := congr_arg (fun m => m s)
      (PresheafedSpace.stalkMap_germ (PresheafedSpace.Hom.mk b₁ c₁) V t ht)
    have hsm2 := congr_arg (fun m => m s)
      (PresheafedSpace.stalkMap_germ (PresheafedSpace.Hom.mk b₁ c₂) V t ht)
    dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hsm1 hsm2
    exact hsm1.symm.trans ((hs t V ht s).trans hsm2)

lemma mono_of_isEmbedding_of_stalk_surjective (X U : Scheme.{0}) (f : U ⟶ X)
    (hEmb : Topology.IsEmbedding f)
    (hSurj : ∀ x : X, Function.Surjective
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.toLRSHom.c)) :
    Mono f := by
  have hStalkSurj : ∀ u : U, Function.Surjective (f.stalkMap u) := by
    intro u
    rw [stalkMap_eq_stalkFunctor_comp_stalkPushforward]
    exact (surjective_stalkPushforward_of_isEmbedding f hEmb u).comp (hSurj (f.toLRSHom.base u))
  constructor
  intro T g₁ g₂ hcomp
  have hbase_fun : ∀ t : T, g₁ t = g₂ t := by
    intro t
    apply hEmb.injective
    exact congr_arg (fun (m : T ⟶ X) => m t) hcomp
  have hbase : g₁.toLRSHom.base = g₂.toLRSHom.base := by
    ext t
    exact hbase_fun t
  apply Scheme.Hom.ext'
  apply lrs_hom_eq_of_base_eq_of_stalkMap_eq g₁.toLRSHom g₂.toLRSHom hbase
  intro t V ht s
  have hgu : g₁ t = g₂ t := hbase_fun t
  obtain ⟨z, hz⟩ := hStalkSurj (g₁ t) (U.presheaf.germ V (g₁ t) ht s)
  have hcomp_apply : ∀ (k₁ k₂ : T ⟶ X) (hk : k₁ = k₂) (w : X.presheaf.stalk (k₁ t)),
      (k₁.stalkMap t) w =
        (k₂.stalkMap t) (X.presheaf.stalkSpecializes (specializes_of_eq (by rw [hk])) w) := by
    rintro k _ rfl w
    simp
  have h1 : ((g₁ ≫ f).stalkMap t) z = (g₁.stalkMap t) ((f.stalkMap (g₁ t)) z) :=
    congr_arg (fun m => m z) (Scheme.Hom.stalkMap_comp g₁ f t)
  have hspec : f (g₂ t) ⤳ f (g₁ t) :=
    specializes_of_eq (congr_arg (fun m : T ⟶ X => m t) hcomp.symm)
  have h2 : ((g₂ ≫ f).stalkMap t) (X.presheaf.stalkSpecializes hspec z) =
      (g₂.stalkMap t) ((f.stalkMap (g₂ t)) (X.presheaf.stalkSpecializes hspec z)) :=
    congr_arg (fun m => m (X.presheaf.stalkSpecializes hspec z)) (Scheme.Hom.stalkMap_comp g₂ f t)
  have h3 : ((g₁ ≫ f).stalkMap t) z =
      ((g₂ ≫ f).stalkMap t) (X.presheaf.stalkSpecializes hspec z) :=
    hcomp_apply (g₁ ≫ f) (g₂ ≫ f) hcomp z
  change (g₁.stalkMap t) (U.presheaf.germ V (g₁ t) ht s) =
    (g₂.stalkMap t) (U.presheaf.germ V (g₂ t) (by rw [← hgu]; exact ht) s)
  have htrans : ∀ (u₁ u₂ : U) (hu : u₁ = u₂) (ht1 : u₁ ∈ V) (ht2 : u₂ ∈ V)
      (w : X.presheaf.stalk (f u₁)) (hs : f u₂ ⤳ f u₁),
      (f.stalkMap u₁) w = U.presheaf.germ V u₁ ht1 s →
      (f.stalkMap u₂) (X.presheaf.stalkSpecializes hs w) = U.presheaf.germ V u₂ ht2 s := by
    rintro u _ rfl ht1 _ w _ hw
    simpa using hw
  rw [← hz, ← h1, h3, h2]
  exact congr_arg (g₂.stalkMap t)
    (htrans (g₁ t) (g₂ t) hgu ht (by rw [← hgu]; exact ht) z hspec hz)

end Part2

/-! ### Section 2: `L = ℚ(√2)`, Liouville series, transcendence, `φ`, `R0`, `ψ₁`, `ψ₂` -/

section AlgebraPart

abbrev L : Type := QuadraticAlgebra ℚ 2 0

lemma sq_sub_two_mul_sq_ne_zero (a b : ℚ) (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
  intro heq
  have h2 : a ^ 2 = 2 * b ^ 2 := sub_eq_zero.mp heq
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := eq_zero_of_pow_eq_zero (n := 2) (by simpa using h2)
    exact h.elim (fun h0 => h0 ha) (fun h0 => h0 rfl)
  · have hq : (a / b) ^ 2 = 2 := by
      rw [div_pow, h2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]
    have hirr : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
      rintro ⟨q, hq2⟩
      have hnum : (q.num.natAbs) ^ 2 = 2 * q.den ^ 2 := by
        have hq' : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
          have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
          have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 2 := by
            simpa [Rat.num_div_den] using hq2
          rw [div_pow] at h1
          exact (div_eq_iff (pow_ne_zero 2 hd)).mp h1
        have hqZ : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
          exact_mod_cast hq'
        have hqN : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [sq_abs, hqZ]
        exact_mod_cast hqN
      have h2a : 2 ∣ q.num.natAbs :=
        Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 2, hnum⟩
      obtain ⟨k, hk⟩ := h2a
      have h2b : 2 ∣ q.den := by
        have hden2 : q.den ^ 2 = 2 * k ^ 2 := by
          rw [hk] at hnum
          nlinarith
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden2⟩
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have h21 : 2 ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd ⟨k, hk⟩ h2b
      omega
    exact hirr ⟨a / b, hq⟩

noncomputable instance : Field L :=
  IsField.toField
    { exists_pair_ne := ⟨0, 1, fun h => by
        have := congr_arg QuadraticAlgebra.re h
        simp [QuadraticAlgebra.re_one] at this⟩
      mul_comm := mul_comm
      mul_inv_cancel := by
        intro z hz
        have hor : z.re ≠ 0 ∨ z.im ≠ 0 := by
          by_contra h
          push Not at h
          apply hz
          ext <;> simp [h.1, h.2]
        have hne : z.re ^ 2 - 2 * z.im ^ 2 ≠ 0 := sq_sub_two_mul_sq_ne_zero z.re z.im hor
        refine ⟨⟨z.re / (z.re ^ 2 - 2 * z.im ^ 2), -z.im / (z.re ^ 2 - 2 * z.im ^ 2)⟩, ?_⟩
        ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
          field_simp [hne]
          ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
          field_simp [hne]
          ring }

def conjL : L →+* L where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    ext
    · simp [QuadraticAlgebra.re_mul]
    · simp [QuadraticAlgebra.im_mul]; ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp; ring

noncomputable def ratToL : ℚ →+* L := algebraMap ℚ L

def sqrtTwo : L := ⟨0, 1⟩

lemma conjL_ratToL (q : ℚ) : conjL (ratToL q) = ratToL q := by
  ext <;> simp [conjL, ratToL]

lemma conjL_sqrtTwo : conjL sqrtTwo = -sqrtTwo := by
  ext <;> simp [conjL, sqrtTwo]

lemma sqrtTwo_ne_neg : sqrtTwo ≠ -sqrtTwo := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [sqrtTwo] at this
  norm_num at this

/-! Liouville-gap power series `α = ∑_{k≥1} X^{k!}` in `PowerSeries L`. -/

noncomputable def liouvilleSeries : PowerSeries L :=
  open Classical in
  PowerSeries.mk fun n => if ∃ k : ℕ, 1 ≤ k ∧ n = Nat.factorial k then (1 : L) else 0

noncomputable def liouvillePartial (N : ℕ) : Polynomial L :=
  ∑ k ∈ Finset.Icc 1 N, (Polynomial.X : Polynomial L) ^ (Nat.factorial k)

noncomputable def polyToPS : Polynomial L →+* PowerSeries L :=
  Polynomial.eval₂RingHom (PowerSeries.C (R := L)) PowerSeries.X

lemma coeff_polyToPS (p : Polynomial L) (m : ℕ) :
    PowerSeries.coeff m (polyToPS p) = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    change PowerSeries.coeff m (Polynomial.eval₂ PowerSeries.C PowerSeries.X
      (Polynomial.monomial n a)) = _
    rw [Polynomial.eval₂_monomial]
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Polynomial.coeff_monomial, eq_comm]

lemma factorial_strictMono_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    Nat.factorial a < Nat.factorial b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst h
      rw [Nat.factorial_succ]
      have hpos : 0 < Nat.factorial a := Nat.factorial_pos a
      have h2 : 2 ≤ a + 1 := by omega
      nlinarith
    · have hab' : a < b := by omega
      have h1 := ih hab'
      rw [Nat.factorial_succ]
      have hpos : 0 < Nat.factorial b := Nat.factorial_pos b
      nlinarith

lemma factorial_inj_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : Nat.factorial a = Nat.factorial b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (factorial_strictMono_pos ha hlt).ne
  · rfl
  · exact absurd h.symm (factorial_strictMono_pos hb hgt).ne

lemma coeff_liouvillePartial (N m : ℕ) :
    (liouvillePartial N).coeff m =
      open Classical in
      if ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ m = Nat.factorial k then (1 : L) else 0 := by
  classical
  rw [liouvillePartial, Polynomial.finsetSum_coeff]
  by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ m = Nat.factorial k
  · obtain ⟨k, hk1, hkN, rfl⟩ := hex
    rw [if_pos ⟨k, hk1, hkN, rfl⟩]
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro j hj hjk
      rw [Polynomial.coeff_X_pow, if_neg]
      intro heq
      exact hjk (factorial_inj_pos hk1 (Finset.mem_Icc.mp hj).1 heq).symm
    · intro hkmem
      exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkN⟩) hkmem
  · rw [if_neg hex]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Polynomial.coeff_X_pow, if_neg]
    intro heq
    exact hex ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, heq⟩

lemma coeff_liouville_sub_partial (N m : ℕ) (hm : m < Nat.factorial (N + 1)) :
    PowerSeries.coeff m (liouvilleSeries - polyToPS (liouvillePartial N)) = 0 := by
  classical
  rw [map_sub, liouvilleSeries, PowerSeries.coeff_mk, coeff_polyToPS, coeff_liouvillePartial]
  have hiff : (∃ k : ℕ, 1 ≤ k ∧ m = Nat.factorial k) ↔
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ m = Nat.factorial k) := by
    constructor
    · rintro ⟨k, hk1, rfl⟩
      refine ⟨k, hk1, ?_, rfl⟩
      by_contra hgt
      push Not at hgt
      have hle : Nat.factorial (N + 1) ≤ Nat.factorial k := Nat.factorial_le hgt
      omega
    · rintro ⟨k, hk1, _, rfl⟩
      exact ⟨k, hk1, rfl⟩
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ m = Nat.factorial k
  · rw [if_pos h, if_pos (hiff.mp h), sub_self]
  · rw [if_neg h, if_neg (mt hiff.mpr h), sub_self]

lemma coeff_X_pow_mul_ps (M m : ℕ) (g : PowerSeries L) :
    PowerSeries.coeff m (PowerSeries.X ^ M * g) =
      if m < M then 0 else PowerSeries.coeff (m - M) g := by
  rw [PowerSeries.coeff_mul]
  by_cases hm : m < M
  · rw [if_pos hm]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
  · rw [if_neg hm]
    push Not at hm
    rw [Finset.sum_eq_single (M, m - M)]
    · simp [PowerSeries.coeff_X_pow]
    · intro p hp hne
      have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [PowerSeries.coeff_X_pow, if_neg]
      · simp
      · intro hp1
        apply hne
        exact Prod.ext hp1 (by dsimp; omega)
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hm)) hmem

lemma X_pow_dvd_of_coeff_zero {M : ℕ} {f : PowerSeries L}
    (hf : ∀ m < M, PowerSeries.coeff m f = 0) :
    PowerSeries.X ^ M ∣ f := by
  refine ⟨PowerSeries.mk fun k => PowerSeries.coeff (k + M) f, ?_⟩
  apply PowerSeries.ext
  intro m
  rw [coeff_X_pow_mul_ps]
  by_cases hm : m < M
  · rw [if_pos hm, hf m hm]
  · rw [if_neg hm, PowerSeries.coeff_mk, Nat.sub_add_cancel (Nat.le_of_not_lt hm)]

lemma sub_dvd_eval₂_sub {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (P : Polynomial R) (u v : S) :
    u - v ∣ P.eval₂ g u - P.eval₂ g v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    have : (p.eval₂ g u + q.eval₂ g u) - (p.eval₂ g v + q.eval₂ g v) =
        (p.eval₂ g u - p.eval₂ g v) + (q.eval₂ g u - q.eval₂ g v) := by ring
    rw [this]
    exact dvd_add hp hq
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial]
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow u v n) (g a)

lemma natDegree_liouvillePartial_le (N : ℕ) :
    (liouvillePartial N).natDegree ≤ Nat.factorial N := by
  rw [liouvillePartial]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro k hk
  dsimp only [Function.comp_apply]
  rw [Polynomial.natDegree_X_pow]
  exact Nat.factorial_le (Finset.mem_Icc.mp hk).2

lemma liouvillePartial_injective {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : liouvillePartial a = liouvillePartial b) : a = b := by
  classical
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hcoeff := congr_arg (fun p => p.coeff (Nat.factorial b)) h
    rw [coeff_liouvillePartial, coeff_liouvillePartial] at hcoeff
    have hR : ∃ k : ℕ, 1 ≤ k ∧ k ≤ b ∧ Nat.factorial b = Nat.factorial k :=
      ⟨b, hb, le_rfl, rfl⟩
    have hL : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ a ∧ Nat.factorial b = Nat.factorial k := by
      rintro ⟨k, hk1, hka, heq⟩
      have := factorial_inj_pos hb hk1 heq
      omega
    rw [if_neg hL, if_pos hR] at hcoeff
    exact absurd hcoeff zero_ne_one
  · rfl
  · have hcoeff := congr_arg (fun p => p.coeff (Nat.factorial a)) h
    rw [coeff_liouvillePartial, coeff_liouvillePartial] at hcoeff
    have hL : ∃ k : ℕ, 1 ≤ k ∧ k ≤ a ∧ Nat.factorial a = Nat.factorial k :=
      ⟨a, ha, le_rfl, rfl⟩
    have hR : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ b ∧ Nat.factorial a = Nat.factorial k := by
      rintro ⟨k, hk1, hkb, heq⟩
      have := factorial_inj_pos ha hk1 heq
      omega
    rw [if_pos hL, if_neg hR] at hcoeff
    exact absurd hcoeff one_ne_zero

lemma eval₂_hom_eval {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (P : Polynomial R) (x : R) :
    P.eval₂ g (g x) = g (P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow]

lemma eval₂_liouville_ne_zero (P : Polynomial (Polynomial L)) (hP : P ≠ 0) :
    P.eval₂ polyToPS liouvilleSeries ≠ 0 := by
  intro heval
  let d : ℕ := P.natDegree
  let D : ℕ := ∑ j ∈ P.support, (P.coeff j).natDegree
  have hroot : ∀ N : ℕ, D + d + 1 ≤ N → P.eval (liouvillePartial N) = 0 := by
    intro N hN
    have hdvd1 : PowerSeries.X ^ Nat.factorial (N + 1) ∣
        liouvilleSeries - polyToPS (liouvillePartial N) :=
      X_pow_dvd_of_coeff_zero (coeff_liouville_sub_partial N)
    have hdvd2 : PowerSeries.X ^ Nat.factorial (N + 1) ∣
        P.eval₂ polyToPS liouvilleSeries -
          P.eval₂ polyToPS (polyToPS (liouvillePartial N)) :=
      hdvd1.trans (sub_dvd_eval₂_sub polyToPS P liouvilleSeries (polyToPS (liouvillePartial N)))
    rw [heval, zero_sub, eval₂_hom_eval, dvd_neg] at hdvd2
    obtain ⟨q, hq⟩ := hdvd2
    have hcoeff0 : ∀ m < Nat.factorial (N + 1), (P.eval (liouvillePartial N)).coeff m = 0 := by
      intro m hm
      rw [← coeff_polyToPS, hq, coeff_X_pow_mul_ps, if_pos hm]
    have hdeg_le : (P.eval (liouvillePartial N)).natDegree ≤ D + d * Nat.factorial N := by
      rw [Polynomial.eval_eq_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, ?_⟩
      intro j hj
      dsimp only [Function.comp_apply]
      have hjD : (P.coeff j).natDegree ≤ D :=
        Finset.single_le_sum (f := fun k => (P.coeff k).natDegree) (fun _ _ => Nat.zero_le _) hj
      have hjd : j ≤ d := Polynomial.le_natDegree_of_mem_supp j hj
      have h1 : (P.coeff j * liouvillePartial N ^ j).natDegree ≤
          (P.coeff j).natDegree + (liouvillePartial N ^ j).natDegree :=
        Polynomial.natDegree_mul_le
      have h2 : (liouvillePartial N ^ j).natDegree ≤ j * (liouvillePartial N).natDegree :=
        Polynomial.natDegree_pow_le
      have h3 : (liouvillePartial N).natDegree ≤ Nat.factorial N :=
        natDegree_liouvillePartial_le N
      have h4 : j * (liouvillePartial N).natDegree ≤ d * Nat.factorial N :=
        Nat.mul_le_mul hjd h3
      omega
    have hlt : D + d * Nat.factorial N < Nat.factorial (N + 1) := by
      rw [Nat.factorial_succ]
      have hpos : 1 ≤ Nat.factorial N := Nat.factorial_pos N
      nlinarith
    apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_zero]
    by_cases hm : m ≤ (P.eval (liouvillePartial N)).natDegree
    · exact hcoeff0 m (lt_of_le_of_lt (hm.trans hdeg_le) hlt)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hm)
  let F := FractionRing (Polynomial L)
  let emb : Polynomial L →+* F := algebraMap (Polynomial L) F
  have hemb : Function.Injective emb := IsFractionRing.injective (Polynomial L) F
  let PF : Polynomial F := P.map emb
  have hPF : PF ≠ 0 := by
    intro h0
    apply hP
    apply Polynomial.ext
    intro j
    apply hemb
    have := congr_arg (fun p => p.coeff j) h0
    simpa [PF] using this
  let S : Finset ℕ := Finset.Icc (D + d + 1) (D + d + 1 + PF.natDegree)
  have hsub : S.image (fun N => emb (liouvillePartial N)) ⊆ PF.roots.toFinset := by
    intro x hx
    obtain ⟨N, hNS, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPF, Polynomial.IsRoot.def,
      Polynomial.eval_map, eval₂_hom_eval, hroot N (Finset.mem_Icc.mp hNS).1, map_zero]
  have hcard1 : (S.image (fun N => emb (liouvillePartial N))).card = S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact liouvillePartial_injective (by have := (Finset.mem_Icc.mp ha).1; omega)
      (by have := (Finset.mem_Icc.mp hb).1; omega) (hemb hab)
  have hcard2 : (S.image (fun N => emb (liouvillePartial N))).card ≤ PF.roots.toFinset.card :=
    Finset.card_le_card hsub
  have hcard3 : PF.roots.toFinset.card ≤ PF.roots.card := Multiset.toFinset_card_le _
  have hcard4 : PF.roots.card ≤ PF.natDegree := Polynomial.card_roots' PF
  have hScard : S.card = PF.natDegree + 1 := by
    dsimp only [S]
    rw [Nat.card_Icc]
    omega
  omega

/-! Bivariate polynomial ring `A = ℚ[x, y]` and embedding `φ : A ↪ L[[y]]`. -/

abbrev A : Type := MvPolynomial (Fin 2) ℚ
abbrev K : Type := FractionRing A

noncomputable def xA : A := MvPolynomial.X 0
noncomputable def yA : A := MvPolynomial.X 1

noncomputable def phi : A →+* PowerSeries L :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp ratToL)
    (fun i => if i = 0 then PowerSeries.X * (PowerSeries.C sqrtTwo + liouvilleSeries)
      else PowerSeries.X)

noncomputable def toBivar : A →+* Polynomial (Polynomial L) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp ratToL))
    (fun i => if i = 0 then Polynomial.X else Polynomial.C Polynomial.X)

noncomputable def shiftPoly : Polynomial (Polynomial L) :=
  Polynomial.C Polynomial.X * (Polynomial.X + Polynomial.C (Polynomial.C sqrtTwo))

lemma eval₂_comp_shiftPoly (q : A) :
    ((toBivar q).comp shiftPoly).eval₂ polyToPS liouvilleSeries = phi q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp [toBivar, phi, polyToPS, shiftPoly]
  | add p q hp hq =>
    simp [map_add, Polynomial.add_comp, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp only [map_mul, Polynomial.mul_comp, Polynomial.eval₂_mul, hp]
      congr 1
      simp [toBivar, phi, polyToPS, shiftPoly, add_comm]
    · simp only [map_mul, Polynomial.mul_comp, Polynomial.eval₂_mul, hp]
      congr 1
      simp [toBivar, phi, polyToPS, shiftPoly]

lemma coeff_toBivar (q : A) (m n : ℕ) :
    ((toBivar q).coeff m).coeff n = ratToL (q.coeff (Finsupp.single 0 m + Finsupp.single 1 n)) := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial s a =>
    have hmon : toBivar (MvPolynomial.monomial s a) =
        Polynomial.C (Polynomial.C (ratToL a) * Polynomial.X ^ (s 1)) * Polynomial.X ^ (s 0) := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [Fin.prod_univ_two, toBivar, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        map_mul, map_pow, RingHom.comp_apply]
      simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      ring
    rw [hmon, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases hm : m = s 0
    · rw [if_pos hm, Polynomial.coeff_C_mul_X_pow]
      by_cases hn : n = s 1
      · rw [if_pos hn, if_pos]
        ext i
        fin_cases i
        · simp [hm]
        · simp [hn]
      · rw [if_neg hn, if_neg, map_zero]
        intro h
        apply hn
        have := congr_fun (congr_arg DFunLike.coe h) 1
        simpa using this.symm
    · rw [if_neg hm, Polynomial.coeff_zero, if_neg, map_zero]
      intro h
      apply hm
      have := congr_fun (congr_arg DFunLike.coe h) 0
      simpa using this.symm

lemma toBivar_injective : Function.Injective toBivar := by
  have hrat : Function.Injective ratToL := RingHom.injective ratToL
  intro p q h
  ext s
  apply hrat
  have hcoeff := congr_arg (fun P => (P.coeff (s 0)).coeff (s 1)) h
  rw [coeff_toBivar, coeff_toBivar] at hcoeff
  have hs : Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (s 1) = s := by
    ext i
    fin_cases i <;> simp
  rwa [hs] at hcoeff

lemma comp_shiftPoly_ne_zero (Q : Polynomial (Polynomial L)) (hQ : Q ≠ 0) :
    Q.comp shiftPoly ≠ 0 := by
  have h1 : shiftPoly = Polynomial.C Polynomial.X * Polynomial.X +
      Polynomial.C (Polynomial.X * Polynomial.C sqrtTwo) := by
    simp only [shiftPoly, mul_add, map_mul]
  have hdeg : shiftPoly.natDegree = 1 := by
    rw [h1]
    have hne : (Polynomial.X : Polynomial L) ≠ 0 := Polynomial.X_ne_zero
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X]
      exact zero_lt_one
  have hlc : shiftPoly.leadingCoeff = Polynomial.X := by
    rw [Polynomial.leadingCoeff, hdeg, h1]
    simp
  intro h0
  have hlead := Polynomial.leadingCoeff_comp (show shiftPoly.natDegree ≠ 0 by omega) (p := Q)
  rw [h0, Polynomial.leadingCoeff_zero, hlc] at hlead
  have hprod : Q.leadingCoeff * (Polynomial.X : Polynomial L) ^ Q.natDegree ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ) (pow_ne_zero _ Polynomial.X_ne_zero)
  exact hprod hlead.symm

lemma phi_injective : Function.Injective phi := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hq0
  have hB : toBivar q ≠ 0 := fun h => hq0 (toBivar_injective (h.trans (map_zero toBivar).symm))
  have hP : (toBivar q).comp shiftPoly ≠ 0 := comp_shiftPoly_ne_zero _ hB
  exact eval₂_liouville_ne_zero _ hP ((eval₂_comp_shiftPoly q).trans hq)

/-! DVR `R0 ≤ K` and the two homomorphisms `psi1, psi2 : R0 →+* L`. -/

noncomputable def Phi : K →+* FractionRing (PowerSeries L) :=
  IsFractionRing.lift (g := (algebraMap (PowerSeries L) (FractionRing (PowerSeries L))).comp phi)
    ((IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))).comp phi_injective)

lemma Phi_algebraMap (a : A) :
    Phi (algebraMap A K a) = algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (phi a) :=
  IsFractionRing.lift_algebraMap _ a

noncomputable def R0 : Subring K :=
  (algebraMap (PowerSeries L) (FractionRing (PowerSeries L))).range.comap Phi

lemma algebraMap_mem_R0 (a : A) : algebraMap A K a ∈ R0 := by
  change Phi (algebraMap A K a) ∈ (algebraMap (PowerSeries L) _).range
  rw [Phi_algebraMap]
  exact ⟨phi a, rfl⟩

noncomputable def toPS (z : R0) : PowerSeries L :=
  Classical.choose z.2

lemma algebraMap_toPS (z : R0) :
    algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (toPS z) = Phi z.1 :=
  Classical.choose_spec z.2

lemma toPS_eq_iff (z : R0) (c : PowerSeries L) :
    toPS z = c ↔ algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) c = Phi z.1 := by
  constructor
  · rintro rfl; exact algebraMap_toPS z
  · intro hc
    exact IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))
      ((algebraMap_toPS z).trans hc.symm)

noncomputable def toPSHom : R0 →+* PowerSeries L where
  toFun := toPS
  map_one' := (toPS_eq_iff 1 1).mpr (by simp)
  map_mul' x y := (toPS_eq_iff (x * y) (toPS x * toPS y)).mpr (by
    simp [map_mul, algebraMap_toPS])
  map_zero' := (toPS_eq_iff 0 0).mpr (by simp)
  map_add' x y := (toPS_eq_iff (x + y) (toPS x + toPS y)).mpr (by
    simp [map_add, algebraMap_toPS])

lemma toPSHom_injective : Function.Injective toPSHom := by
  intro x y h
  apply Subtype.ext
  apply RingHom.injective Phi
  rw [← algebraMap_toPS x, ← algebraMap_toPS y]
  exact congr_arg _ h

lemma toPSHom_algebraMap (a : A) :
    toPSHom ⟨algebraMap A K a, algebraMap_mem_R0 a⟩ = phi a :=
  (toPS_eq_iff _ _).mpr (Phi_algebraMap a).symm

lemma isUnit_R0_iff (z : R0) :
    IsUnit z ↔ PowerSeries.constantCoeff (toPSHom z) ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : IsUnit (toPSHom u.val) :=
      ⟨⟨toPSHom u.val, toPSHom u.inv, by rw [← map_mul, u.val_inv, map_one],
        by rw [← map_mul, u.inv_val, map_one]⟩, rfl⟩
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
  · intro hne
    have hunit : IsUnit (toPSHom z) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne)
    obtain ⟨u, hu⟩ := hunit
    have hmem : (z.1)⁻¹ ∈ R0 := by
      change Phi (z.1)⁻¹ ∈ (algebraMap (PowerSeries L) _).range
      refine ⟨u.inv, ?_⟩
      have hPhi : Phi z.1 = algebraMap (PowerSeries L) _ u.val := by
        rw [← algebraMap_toPS z]
        exact congr_arg _ hu.symm
      rw [map_inv₀, hPhi]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, u.inv_val, map_one]
    have hz0 : z.1 ≠ 0 := by
      intro hz0
      have : toPSHom z = 0 := by
        rw [show z = 0 from Subtype.ext hz0, map_zero]
      exact hne (by rw [this, map_zero])
    refine ⟨⟨z, ⟨(z.1)⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ hz0),
      Subtype.ext (inv_mul_cancel₀ hz0)⟩, rfl⟩

lemma powerSeries_eq_X_pow_mul_unit (f : PowerSeries L) (hf : f ≠ 0) :
    ∃ (m : ℕ) (u : (PowerSeries L)ˣ), f = PowerSeries.X ^ m * (u : PowerSeries L) := by
  have hex : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (PowerSeries.ext hall)
  classical
  let m := Nat.find hex
  have hm : PowerSeries.coeff m f ≠ 0 := Nat.find_spec hex
  have hlt : ∀ k < m, PowerSeries.coeff k f = 0 := fun k hk =>
    not_not.mp (Nat.find_min hex hk)
  let g : PowerSeries L := PowerSeries.mk fun k => PowerSeries.coeff (k + m) f
  have hg_const : PowerSeries.constantCoeff g ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, zero_add]
    exact hm
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hg_const)
  refine ⟨m, u, ?_⟩
  rw [hu]
  apply PowerSeries.ext
  intro n
  rw [coeff_X_pow_mul_ps]
  by_cases hn : n < m
  · rw [if_pos hn, hlt n hn]
  · rw [if_neg hn, PowerSeries.coeff_mk, Nat.sub_add_cancel (Nat.le_of_not_lt hn)]

noncomputable def pi0 : R0 := ⟨algebraMap A K yA, algebraMap_mem_R0 yA⟩

lemma toPSHom_pi0 : toPSHom pi0 = PowerSeries.X := by
  rw [pi0, toPSHom_algebraMap]
  simp [phi, yA]

lemma pi0_ne_zero : pi0 ≠ 0 := by
  intro h
  have := congr_arg toPSHom h
  rw [toPSHom_pi0, map_zero] at this
  have hc := congr_arg (PowerSeries.coeff 1) this
  simp [PowerSeries.coeff_X] at hc

lemma pi0_not_isUnit : ¬ IsUnit pi0 := by
  rw [isUnit_R0_iff, toPSHom_pi0, PowerSeries.constantCoeff_X]
  exact not_not.mpr rfl

lemma R0_uniformizer (z : K) (hz : z ≠ 0) :
    ∃ (n : ℤ) (u : R0ˣ), z = (pi0.1 : K) ^ n * (u.val.1 : K) := by
  obtain ⟨a, b, hb, hzab⟩ := IsFractionRing.div_surjective (A := A) z
  subst hzab
  have ha0 : a ≠ 0 := by
    intro h; subst h; exact hz (by simp)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hfa : phi a ≠ 0 := fun h => ha0 (phi_injective (h.trans (map_zero phi).symm))
  have hfb : phi b ≠ 0 := fun h => hb0 (phi_injective (h.trans (map_zero phi).symm))
  obtain ⟨ma, ua, hua⟩ := powerSeries_eq_X_pow_mul_unit (phi a) hfa
  obtain ⟨mb, ub, hub⟩ := powerSeries_eq_X_pow_mul_unit (phi b) hfb
  let n : ℤ := (ma : ℤ) - (mb : ℤ)
  have hpi0_ne : (pi0.1 : K) ≠ 0 := fun h => pi0_ne_zero (Subtype.ext h)
  let w : K := (algebraMap A K a / algebraMap A K b) / (pi0.1 : K) ^ n
  have hPhi_pi0 : Phi pi0.1 = algebraMap (PowerSeries L) _ PowerSeries.X := by
    rw [← algebraMap_toPS pi0]
    exact congr_arg _ toPSHom_pi0
  have hPhi_w : Phi w = algebraMap (PowerSeries L) _ (ua.val * ub.inv) := by
    have hXne : (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) PowerSeries.X) ≠ 0 := by
      intro h
      have h0 := IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))
        (h.trans (map_zero _).symm)
      have := congr_arg (PowerSeries.coeff 1) h0
      simp [PowerSeries.coeff_X] at this
    dsimp only [w]
    rw [map_div₀, map_div₀, map_zpow₀, Phi_algebraMap, Phi_algebraMap, hPhi_pi0, hua, hub]
    simp only [map_mul, map_pow, n]
    rw [zpow_sub₀ hXne, zpow_natCast, zpow_natCast]
    have hub_ne : algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) ub.val ≠ 0 := by
      intro h
      have h0 := IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))
        (h.trans (map_zero _).symm)
      have := congr_arg (· * ub.inv) h0
      simp at this
    have hub_inv : algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) ub.inv =
        (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) ub.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, ub.inv_val, map_one]
    rw [hub_inv]
    field_simp [hXne, hub_ne]
  have hw_mem : w ∈ R0 := ⟨ua.val * ub.inv, hPhi_w.symm⟩
  have hw_toPS : toPSHom ⟨w, hw_mem⟩ = ua.val * ub.inv :=
    (toPS_eq_iff _ _).mpr hPhi_w.symm
  have hw_unit : IsUnit (⟨w, hw_mem⟩ : R0) := by
    rw [isUnit_R0_iff, hw_toPS, map_mul]
    exact mul_ne_zero (PowerSeries.isUnit_iff_constantCoeff.mp ua.isUnit).ne_zero
      (PowerSeries.isUnit_iff_constantCoeff.mp ub⁻¹.isUnit).ne_zero
  obtain ⟨u, hu⟩ := hw_unit
  refine ⟨n, u, ?_⟩
  have hw_eq : u.val.1 = w := congr_arg Subtype.val hu
  rw [hw_eq]
  dsimp only [w]
  rw [mul_div_cancel₀ _ (zpow_ne_zero n hpi0_ne)]

lemma xA_div_yA_mem_R0 : algebraMap A K xA / algebraMap A K yA ∈ R0 := by
  change Phi (algebraMap A K xA / algebraMap A K yA) ∈ (algebraMap (PowerSeries L) _).range
  refine ⟨PowerSeries.C sqrtTwo + liouvilleSeries, ?_⟩
  rw [map_div₀, Phi_algebraMap, Phi_algebraMap]
  have hx : phi xA = PowerSeries.X * (PowerSeries.C sqrtTwo + liouvilleSeries) := by
    simp [phi, xA]
  have hy : phi yA = PowerSeries.X := by
    simp [phi, yA]
  rw [hx, hy, map_mul]
  have hXne : (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) PowerSeries.X) ≠ 0 := by
    intro h
    have h0 := IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))
      (h.trans (map_zero _).symm)
    have := congr_arg (PowerSeries.coeff 1) h0
    simp [PowerSeries.coeff_X] at this
  rw [mul_div_cancel_left₀ _ hXne]

noncomputable def xDivY : R0 := ⟨algebraMap A K xA / algebraMap A K yA, xA_div_yA_mem_R0⟩

lemma toPSHom_xDivY : toPSHom xDivY = PowerSeries.C sqrtTwo + liouvilleSeries := by
  apply (toPS_eq_iff _ _).mpr
  change _ = Phi (algebraMap A K xA / algebraMap A K yA)
  rw [map_div₀, Phi_algebraMap, Phi_algebraMap]
  have hx : phi xA = PowerSeries.X * (PowerSeries.C sqrtTwo + liouvilleSeries) := by
    simp [phi, xA]
  have hy : phi yA = PowerSeries.X := by
    simp [phi, yA]
  rw [hx, hy, map_mul]
  have hXne : (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) PowerSeries.X) ≠ 0 := by
    intro h
    have h0 := IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))
      (h.trans (map_zero _).symm)
    have := congr_arg (PowerSeries.coeff 1) h0
    simp [PowerSeries.coeff_X] at this
  rw [mul_div_cancel_left₀ _ hXne]

noncomputable def psi1 : R0 →+* L := PowerSeries.constantCoeff.comp toPSHom
noncomputable def psi2 : R0 →+* L := conjL.comp psi1

lemma constantCoeff_phi (a : A) :
    PowerSeries.constantCoeff (phi a) = ratToL (MvPolynomial.eval 0 a) := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    simp [phi, PowerSeries.constantCoeff_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [phi, map_mul, PowerSeries.constantCoeff_X]

lemma psi1_eq_psi2_on_A (a : A) :
    psi1 ⟨algebraMap A K a, algebraMap_mem_R0 a⟩ =
      psi2 ⟨algebraMap A K a, algebraMap_mem_R0 a⟩ := by
  simp only [psi2, RingHom.comp_apply, psi1, toPSHom_algebraMap, constantCoeff_phi, conjL_ratToL]

lemma psi1_xDivY : psi1 xDivY = sqrtTwo := by
  simp only [psi1, RingHom.comp_apply, toPSHom_xDivY, map_add, PowerSeries.constantCoeff_C]
  have h0 : PowerSeries.constantCoeff liouvilleSeries = 0 := by
    classical
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, liouvilleSeries, PowerSeries.coeff_mk, if_neg]
    rintro ⟨k, _, hk⟩
    exact (Nat.factorial_pos k).ne hk
  rw [h0, add_zero]

lemma psi2_xDivY : psi2 xDivY = -sqrtTwo := by
  simp [psi2, psi1_xDivY, conjL_sqrtTwo]

lemma isLocalHom_psi1 : IsLocalHom psi1 := by
  constructor
  intro r hr
  rw [isUnit_R0_iff]
  exact hr.ne_zero

lemma isLocalHom_psi2 : IsLocalHom psi2 := by
  constructor
  intro r hr
  rw [isUnit_R0_iff]
  intro h0
  have : psi2 r = 0 := by simp [psi2, psi1, h0]
  exact hr.ne_zero this

end AlgebraPart

/-! ### Section 3: Uniformizer DVRs, height-1 localizations `Rp`, and UFD Hartogs -/

section UniformizerAndHartogs

structure HasUniformizer (R : Subring K) (π : R) : Prop where
  pi_ne_zero : π ≠ 0
  pi_not_isUnit : ¬ IsUnit π
  decomp : ∀ z : K, z ≠ 0 → ∃ (n : ℤ) (u : Rˣ), z = (π.1 : K) ^ n * (u.val.1 : K)

lemma HasUniformizer.eq_pi_pow_mul_unit {R : Subring K} {π : R} (hU : HasUniformizer R π)
    (x : R) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : Rˣ), x = π ^ n * u.val := by
  have hxK : (x.1 : K) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨n, u, hnu⟩ := hU.decomp x.1 hxK
  have hpiK : (π.1 : K) ≠ 0 := fun h => hU.pi_ne_zero (Subtype.ext h)
  by_cases hn : 0 ≤ n
  · refine ⟨n.toNat, u, ?_⟩
    apply Subtype.ext
    rw [hnu]
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← hcast, zpow_natCast]
    rfl
  · exfalso
    push Not at hn
    let k : ℕ := (-n).toNat
    have hk_pos : 1 ≤ k := by omega
    have hk_eq : (k : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hmul : π ^ k * x = u.val := by
      apply Subtype.ext
      change (π.1 : K) ^ k * x.1 = u.val.1
      rw [hnu, ← mul_assoc, ← zpow_natCast, hk_eq, ← zpow_add₀ hpiK, neg_add_cancel, zpow_zero,
        one_mul]
    have hdvd : π ∣ u.val := ⟨π ^ (k - 1) * x, by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk_pos, hmul]⟩
    exact hU.pi_not_isUnit (isUnit_of_dvd_unit hdvd u.isUnit)

lemma HasUniformizer.not_isUnit_iff_pi_dvd {R : Subring K} {π : R} (hU : HasUniformizer R π)
    (x : R) : ¬ IsUnit x ↔ π ∣ x := by
  constructor
  · intro hnu
    by_cases hx : x = 0
    · subst hx; exact dvd_zero π
    · obtain ⟨n, u, rfl⟩ := hU.eq_pi_pow_mul_unit x hx
      cases n with
      | zero =>
        exfalso
        apply hnu
        simp [u.isUnit]
      | succ m =>
        exact ⟨π ^ m * u.val, by rw [pow_succ', mul_assoc]⟩
  · intro hdvd hu
    exact hU.pi_not_isUnit (isUnit_of_dvd_unit hdvd hu)

lemma HasUniformizer.isLocalRing {R : Subring K} {π : R} (hU : HasUniformizer R π) :
    IsLocalRing R := by
  have : Nontrivial R := ⟨⟨π, 0, hU.pi_ne_zero⟩⟩
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  rw [mem_nonunits_iff, hU.not_isUnit_iff_pi_dvd] at ha hb ⊢
  exact dvd_add ha hb

lemma HasUniformizer.prime_eq_bot_or_span {R : Subring K} {π : R} (hU : HasUniformizer R π)
    (P : PrimeSpectrum R) : P.asIdeal = ⊥ ∨ P.asIdeal = Ideal.span {π} := by
  by_cases hbot : P.asIdeal = ⊥
  · exact Or.inl hbot
  · right
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_span_singleton, ← hU.not_isUnit_iff_pi_dvd]
      intro hu
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hx hu)
    · rw [Ideal.span_singleton_le_iff_mem]
      have hne : ∃ x ∈ P.asIdeal, x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        ext x
        simp only [Ideal.mem_bot]
        exact ⟨hall x, fun h => h ▸ P.asIdeal.zero_mem⟩
      obtain ⟨x, hxP, hx0⟩ := hne
      obtain ⟨n, u, rfl⟩ := hU.eq_pi_pow_mul_unit x hx0
      have hpow : π ^ n ∈ P.asIdeal := by
        have h1 : (π ^ n * u.val) * u.inv ∈ P.asIdeal := P.asIdeal.mul_mem_right u.inv hxP
        simpa [mul_assoc, u.val_inv] using h1
      cases n with
      | zero =>
        exfalso
        exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hpow isUnit_one)
      | succ m =>
        exact P.isPrime.mem_of_pow_mem (m + 1) hpow

lemma HasUniformizer.isFractionRing {R : Subring K} {π : R} (hU : HasUniformizer R π) :
    IsFractionRing R K := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro y
    have hy0 : (y : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    exact isUnit_iff_ne_zero.mpr (fun h => hy0 (Subtype.ext h))
  · intro z
    by_cases hz : z = 0
    · subst hz
      exact ⟨(0, 1), by simp⟩
    · obtain ⟨n, u, hnu⟩ := hU.decomp z hz
      have hpiK : (π.1 : K) ≠ 0 := fun h => hU.pi_ne_zero (Subtype.ext h)
      by_cases hn : 0 ≤ n
      · refine ⟨(π ^ n.toNat * u.val, 1), ?_⟩
        change z * (1 : K) = (π.1 : K) ^ n.toNat * u.val.1
        rw [mul_one, hnu]
        have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
        rw [← hcast, zpow_natCast, Int.toNat_natCast]
      · push Not at hn
        let k : ℕ := (-n).toNat
        have hk_eq : (k : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        have hpk : π ^ k ∈ nonZeroDivisors R :=
          mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hU.pi_ne_zero)
        refine ⟨(u.val, ⟨π ^ k, hpk⟩), ?_⟩
        change z * (π.1 : K) ^ k = u.val.1
        rw [hnu, mul_comm ((π.1 : K) ^ n), mul_assoc, ← zpow_natCast, hk_eq, ← zpow_add₀ hpiK,
          add_neg_cancel, zpow_zero, mul_one]
  · intro x y hxy
    exact ⟨1, by simp [Subtype.ext hxy]⟩

lemma hasUniformizer_R0 : HasUniformizer R0 pi0 :=
  ⟨pi0_ne_zero, pi0_not_isUnit, R0_uniformizer⟩

/-! Generic embedding `domainLocToK` from `Localization.AtPrime P` into `K`. -/

noncomputable def domainLocToK {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (P : Ideal R) [P.IsPrime] :
    Localization.AtPrime P →+* K :=
  IsLocalization.lift (M := P.primeCompl) (g := algebraMap R K) fun y =>
    isUnit_iff_ne_zero.mpr (by
      intro h0
      have hy0 : (y : R) = 0 := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
      exact y.2 (hy0 ▸ P.zero_mem))

lemma domainLocToK_algebraMap {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (P : Ideal R) [P.IsPrime] (a : R) :
    domainLocToK P (algebraMap R (Localization.AtPrime P) a) = algebraMap R K a :=
  IsLocalization.lift_eq _ a

lemma domainLocToK_mk' {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (P : Ideal R) [P.IsPrime] (a : R) (b : P.primeCompl) :
    domainLocToK P (IsLocalization.mk' (Localization.AtPrime P) a b) =
      algebraMap R K a / algebraMap R K b.1 := by
  have hb0 : algebraMap R K b.1 ≠ 0 := by
    intro h0
    have : (b : R) = 0 := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
    exact b.2 (this ▸ P.zero_mem)
  rw [eq_div_iff hb0, ← domainLocToK_algebraMap P b.1, ← map_mul,
    IsLocalization.mk'_spec, domainLocToK_algebraMap]

lemma domainLocToK_localizedModule_mk {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (P : Ideal R) [P.IsPrime] (a : R) (b : P.primeCompl) :
    domainLocToK P (LocalizedModule.mk a b : Localization.AtPrime P) =
      algebraMap R K a / algebraMap R K b.1 := by
  have hb0 : algebraMap R K b.1 ≠ 0 := by
    intro h0
    have : (b : R) = 0 := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
    exact b.2 (this ▸ P.zero_mem)
  rw [eq_div_iff hb0, ← domainLocToK_algebraMap P b.1, ← map_mul]
  have hmul : (LocalizedModule.mk a b : Localization.AtPrime P) *
      algebraMap R (Localization.AtPrime P) b.1 =
      algebraMap R (Localization.AtPrime P) a := by
    have hsmul : b.1 • (LocalizedModule.mk a b : Localization.AtPrime P) =
        LocalizedModule.mk a 1 := by
      rw [LocalizedModule.smul'_mk]
      have h1 : (LocalizedModule.mk (b.1 • a) b : Localization.AtPrime P) =
          LocalizedModule.mk (b.1 • a) (b * 1) := by
        rw [mul_one]
      rw [h1]
      exact LocalizedModule.mk_cancel_common_left b 1 a
    rw [mul_comm, ← Algebra.smul_def, hsmul]
    rfl
  rw [hmul, domainLocToK_algebraMap]

lemma domainLocToK_injective {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (P : Ideal R) [P.IsPrime] :
    Function.Injective (domainLocToK P) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
  rw [domainLocToK_mk'] at hx
  have hb0 : algebraMap R K b.1 ≠ 0 := by
    intro h0
    have : (b : R) = 0 := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
    exact b.2 (this ▸ P.zero_mem)
  have haK : algebraMap R K a = 0 := (div_eq_zero_iff.mp hx).resolve_right hb0
  have ha0 : a = 0 := IsFractionRing.injective R K (haK.trans (map_zero _).symm)
  subst ha0
  exact IsLocalization.mk'_zero _

/-! Height-1 localization subrings `Rp P ≤ K` and UFD Hartogs. -/

noncomputable def Rp (P : Ideal A) [P.IsPrime] : Subring K :=
  (domainLocToK P).range

lemma algebraMap_mem_Rp (P : Ideal A) [P.IsPrime] (a : A) :
    algebraMap A K a ∈ Rp P :=
  ⟨algebraMap A (Localization.AtPrime P) a, domainLocToK_algebraMap P a⟩

lemma mem_Rp_iff (P : Ideal A) [P.IsPrime] (z : K) :
    z ∈ Rp P ↔ ∃ a b : A, b ∉ P ∧ z = algebraMap A K a / algebraMap A K b := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    exact ⟨a, b.1, b.2, domainLocToK_mk' P a b⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨IsLocalization.mk' (Localization.AtPrime P) a ⟨b, hb⟩,
      domainLocToK_mk' P a ⟨b, hb⟩⟩

lemma prime_dvd_multiset_prod {r : A} (hr : Prime r) {F : Multiset A}
    (h : r ∣ F.prod) : ∃ q ∈ F, r ∣ q := by
  induction F using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero] at h
    exact absurd (isUnit_of_dvd_one h) hr.not_isUnit
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    rcases hr.dvd_or_dvd h with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨q, hqs, hq⟩ := ih hs
      exact ⟨q, Multiset.mem_cons_of_mem hqs, hq⟩

lemma associated_erase_of_prime_dvd {r c c1 : A} (hr : Prime r) {F : Multiset A}
    (hF : ∀ q ∈ F, Prime q) (hprod : Associated F.prod c) (hc : c = r * c1) :
    ∃ q ∈ F, Associated (F.erase q).prod c1 := by
  have hdvd : r ∣ F.prod := by
    rw [hprod.dvd_iff_dvd_right, hc]
    exact dvd_mul_right r c1
  obtain ⟨q, hqF, hrq⟩ := prime_dvd_multiset_prod hr hdvd
  have hqprime : Prime q := hF q hqF
  have hassoc : Associated r q := by
    obtain ⟨u, hu⟩ := hrq
    have hu_unit : IsUnit u := (hqprime.irreducible.isUnit_or_isUnit hu).resolve_left hr.not_isUnit
    exact ⟨hu_unit.unit, hu.symm⟩
  refine ⟨q, hqF, ?_⟩
  have hprod_eq : q * (F.erase q).prod = F.prod := Multiset.prod_erase hqF
  rw [← hprod_eq, hc] at hprod
  have h1 : Associated (r * (F.erase q).prod) (q * (F.erase q).prod) :=
    hassoc.mul_right (F.erase q).prod
  have h2 : Associated (r * (F.erase q).prod) (r * c1) := h1.trans hprod
  obtain ⟨u, hu⟩ := h2
  refine ⟨u, ?_⟩
  apply mul_left_cancel₀ hr.ne_zero
  calc r * ((F.erase q).prod * u) = (r * (F.erase q).prod) * u := by ring
    _ = r * c1 := hu

lemma ufd_extract_prime {r : A} (hr : Prime r) :
    ∀ (k : ℕ) (c : A) (F : Multiset A), F.card = k → (∀ q ∈ F, Prime q) →
      Associated F.prod c → ∃ (n : ℕ) (c' : A), ¬ r ∣ c' ∧ c = r ^ n * c' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c F hcard hF hprod
    by_cases hdvd : r ∣ c
    · obtain ⟨c1, hc1⟩ := hdvd
      obtain ⟨q, hqF, hprod1⟩ := associated_erase_of_prime_dvd hr hF hprod hc1
      have hcard1 : (F.erase q).card < k := by
        rw [← hcard]
        exact Multiset.card_erase_lt_of_mem hqF
      have hF1 : ∀ p ∈ F.erase q, Prime p := fun p hp => hF p (Multiset.mem_of_mem_erase hp)
      obtain ⟨n, c', hndvd, hc1eq⟩ := ih (F.erase q).card hcard1 c1 (F.erase q) rfl hF1 hprod1
      refine ⟨n + 1, c', hndvd, ?_⟩
      rw [hc1, hc1eq, pow_succ', mul_assoc]
    · exact ⟨0, c, hdvd, by simp⟩

lemma hasUniformizer_Rp (r : A) (hr : Prime r) :
    letI : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
    HasUniformizer (Rp (Ideal.span {r}))
      ⟨algebraMap A K r, algebraMap_mem_Rp (Ideal.span {r}) r⟩ := by
  let _ : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
  let P := Ideal.span ({r} : Set A)
  let π : Rp P := ⟨algebraMap A K r, algebraMap_mem_Rp P r⟩
  have hpi_ne : π ≠ 0 := by
    intro h0
    have hK : algebraMap A K r = 0 := congr_arg Subtype.val h0
    exact hr.ne_zero (IsFractionRing.injective A K (hK.trans (map_zero _).symm))
  have hpi_not_unit : ¬ IsUnit π := by
    rintro ⟨u, hu⟩
    have hinv_mem : (algebraMap A K r)⁻¹ ∈ Rp P := by
      have : u.inv.1 = (algebraMap A K r)⁻¹ := by
        have h1 : π.1 * u.inv.1 = 1 := by
          rw [← show u.val.1 = π.1 from congr_arg Subtype.val hu]
          exact congr_arg Subtype.val u.val_inv
        exact eq_inv_of_mul_eq_one_right h1
      rw [← this]
      exact u.inv.2
    obtain ⟨a, b, hb, hdiv⟩ := (mem_Rp_iff P _).mp hinv_mem
    have hrK : algebraMap A K r ≠ 0 := fun h => hpi_ne (Subtype.ext h)
    have hbK : algebraMap A K b ≠ 0 := by
      intro h0
      have : b = 0 := IsFractionRing.injective A K (h0.trans (map_zero _).symm)
      exact hb (this ▸ P.zero_mem)
    have heqK : algebraMap A K b = algebraMap A K (r * a) := by
      rw [map_mul]
      have h1 : (algebraMap A K r)⁻¹ * (algebraMap A K r * algebraMap A K b) =
          algebraMap A K a / algebraMap A K b * (algebraMap A K r * algebraMap A K b) := by
        rw [hdiv]
      rw [← mul_assoc, inv_mul_cancel₀ hrK, one_mul, mul_comm (algebraMap A K r), ← mul_assoc,
        div_mul_cancel₀ _ hbK, mul_comm] at h1
      exact h1
    have heqA : b = r * a := IsFractionRing.injective A K heqK
    exact hb (Ideal.mem_span_singleton.mpr ⟨a, heqA⟩)
  refine ⟨hpi_ne, hpi_not_unit, ?_⟩
  intro z hz
  obtain ⟨a, b, hb, hzab⟩ := IsFractionRing.div_surjective (A := A) z
  subst hzab
  have ha0 : a ≠ 0 := by
    intro h; subst h; exact hz (by simp)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨Fa, hFa, hproda⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha0
  obtain ⟨Fb, hFb, hprodb⟩ := UniqueFactorizationMonoid.exists_prime_factors b hb0
  obtain ⟨ma, a', hna, haeq⟩ := ufd_extract_prime hr Fa.card a Fa rfl hFa hproda
  obtain ⟨mb, b', hnb, hbeq⟩ := ufd_extract_prime hr Fb.card b Fb rfl hFb hprodb
  have ha'_notP : a' ∉ P := fun h => hna (Ideal.mem_span_singleton.mp h)
  have hb'_notP : b' ∉ P := fun h => hnb (Ideal.mem_span_singleton.mp h)
  have hw1 : algebraMap A K a' / algebraMap A K b' ∈ Rp P :=
    (mem_Rp_iff P _).mpr ⟨a', b', hb'_notP, rfl⟩
  have hw2 : algebraMap A K b' / algebraMap A K a' ∈ Rp P :=
    (mem_Rp_iff P _).mpr ⟨b', a', ha'_notP, rfl⟩
  have ha'K : algebraMap A K a' ≠ 0 := by
    intro h0
    have : a' = 0 := IsFractionRing.injective A K (h0.trans (map_zero _).symm)
    exact ha'_notP (this ▸ P.zero_mem)
  have hb'K : algebraMap A K b' ≠ 0 := by
    intro h0
    have : b' = 0 := IsFractionRing.injective A K (h0.trans (map_zero _).symm)
    exact hb'_notP (this ▸ P.zero_mem)
  let u : (Rp P)ˣ :=
    ⟨⟨_, hw1⟩, ⟨_, hw2⟩,
      Subtype.ext (by
        change (algebraMap A K a' / algebraMap A K b') *
            (algebraMap A K b' / algebraMap A K a') = 1
        rw [div_mul_div_comm, mul_comm (algebraMap A K b'), div_self (mul_ne_zero ha'K hb'K)]),
      Subtype.ext (by
        change (algebraMap A K b' / algebraMap A K a') *
            (algebraMap A K a' / algebraMap A K b') = 1
        rw [div_mul_div_comm, mul_comm (algebraMap A K a'), div_self (mul_ne_zero hb'K ha'K)])⟩
  refine ⟨(ma : ℤ) - (mb : ℤ), u, ?_⟩
  have hrK : algebraMap A K r ≠ 0 := fun h => hpi_ne (Subtype.ext h)
  change algebraMap A K a / algebraMap A K b =
    (algebraMap A K r) ^ ((ma : ℤ) - (mb : ℤ)) * (algebraMap A K a' / algebraMap A K b')
  rw [haeq, hbeq, map_mul, map_mul, map_pow, map_pow, zpow_sub₀ hrK, zpow_natCast, zpow_natCast,
    div_mul_div_comm]

lemma ufd_hartogs_aux (g : A) (hg : g ≠ 0) :
    ∀ (k : ℕ) (a b : A) (F : Multiset A), F.card = k → (∀ q ∈ F, Prime q) →
      Associated F.prod b → b ≠ 0 →
      (∀ r : A, Prime r → ¬ r ∣ g →
        ∃ c d : A, ¬ r ∣ d ∧
          algebraMap A K a / algebraMap A K b = algebraMap A K c / algebraMap A K d) →
      ∃ (a' : A) (n : ℕ),
        algebraMap A K a / algebraMap A K b = algebraMap A K a' / algebraMap A K (g ^ n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b F hcard hF hprod hb0 hz
    by_cases hFe : F = 0
    · subst hFe
      rw [Multiset.prod_zero] at hprod
      have hbu : IsUnit b := by
        obtain ⟨u, hu⟩ := hprod
        rw [one_mul] at hu
        exact hu ▸ u.isUnit
      obtain ⟨u, rfl⟩ := hbu
      refine ⟨a * u.inv, 0, ?_⟩
      simp only [pow_zero, map_one, div_one, map_mul]
      have huK : algebraMap A K u.val ≠ 0 :=
        fun h => hb0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
      rw [div_eq_iff huK, mul_assoc, ← map_mul, u.inv_val, map_one, mul_one]
    · obtain ⟨r, hrF⟩ := Multiset.exists_mem_of_ne_zero hFe
      have hr : Prime r := hF r hrF
      have hrb : r ∣ b := by
        rw [← hprod.dvd_iff_dvd_right]
        exact Multiset.dvd_prod hrF
      obtain ⟨b', hb'eq⟩ := hrb
      have hb'0 : b' ≠ 0 := by
        intro h; subst h; exact hb0 (by simpa using hb'eq)
      obtain ⟨q, hqF, hprod'⟩ := associated_erase_of_prime_dvd hr hF hprod hb'eq
      have hcard' : (F.erase q).card < k := by
        rw [← hcard]
        exact Multiset.card_erase_lt_of_mem hqF
      have hF' : ∀ p ∈ F.erase q, Prime p := fun p hp => hF p (Multiset.mem_of_mem_erase hp)
      have hrK : algebraMap A K r ≠ 0 :=
        fun h => hr.ne_zero (IsFractionRing.injective A K (h.trans (map_zero _).symm))
      have hb'K : algebraMap A K b' ≠ 0 :=
        fun h => hb'0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
      by_cases hrg : r ∣ g
      · obtain ⟨g', hg'⟩ := hrg
        have hstep : algebraMap A K (a * g') / algebraMap A K b' =
            (algebraMap A K a / algebraMap A K b) * algebraMap A K g := by
          rw [hb'eq, hg', map_mul, map_mul, map_mul]
          field_simp [hrK, hb'K]
        have hz' : ∀ p : A, Prime p → ¬ p ∣ g →
            ∃ c d : A, ¬ p ∣ d ∧
              algebraMap A K (a * g') / algebraMap A K b' =
                algebraMap A K c / algebraMap A K d := by
          intro p hp hpg
          obtain ⟨c, d, hpd, hcd⟩ := hz p hp hpg
          refine ⟨c * g, d, hpd, ?_⟩
          rw [hstep, hcd, map_mul, div_mul_eq_mul_div]
        obtain ⟨a1, n, ha1⟩ := ih (F.erase q).card hcard' (a * g') b' (F.erase q) rfl hF' hprod'
          hb'0 hz'
        refine ⟨a1, n + 1, ?_⟩
        have hgK : algebraMap A K g ≠ 0 :=
          fun h => hg (IsFractionRing.injective A K (h.trans (map_zero _).symm))
        rw [pow_succ, map_mul, ← div_div, ← ha1, hstep, mul_div_cancel_right₀ _ hgK]
      · obtain ⟨c, d, hrd, hcd⟩ := hz r hr hrg
        have hd0 : d ≠ 0 := fun h => hrd (h ▸ dvd_zero r)
        have hdK : algebraMap A K d ≠ 0 :=
          fun h => hd0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
        have hbK : algebraMap A K b ≠ 0 :=
          fun h => hb0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
        have hcrossK : algebraMap A K (a * d) = algebraMap A K (b * c) := by
          rw [map_mul, map_mul]
          have h1 := (div_eq_div_iff hbK hdK).mp hcd
          rw [mul_comm (algebraMap A K c)] at h1
          exact h1
        have hcross : a * d = b * c := IsFractionRing.injective A K hcrossK
        have hrad : r ∣ a * d := by
          rw [hcross, hb'eq, mul_assoc]
          exact dvd_mul_right r (b' * c)
        have hra : r ∣ a := (hr.dvd_or_dvd hrad).resolve_right hrd
        obtain ⟨a1, ha1eq⟩ := hra
        have hcancel : algebraMap A K a1 / algebraMap A K b' =
            algebraMap A K a / algebraMap A K b := by
          rw [ha1eq, hb'eq, map_mul, map_mul]
          field_simp [hrK, hb'K]
        have hz' : ∀ p : A, Prime p → ¬ p ∣ g →
            ∃ c1 d1 : A, ¬ p ∣ d1 ∧
              algebraMap A K a1 / algebraMap A K b' =
                algebraMap A K c1 / algebraMap A K d1 := by
          intro p hp hpg
          rw [hcancel]
          exact hz p hp hpg
        obtain ⟨a', n, ha'⟩ := ih (F.erase q).card hcard' a1 b' (F.erase q) rfl hF' hprod'
          hb'0 hz'
        exact ⟨a', n, hcancel.symm.trans ha'⟩

lemma ufd_hartogs (g : A) (hg : g ≠ 0) (z : K)
    (hz : ∀ (r : A) (hr : Prime r), ¬ r ∣ g →
      letI : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
      z ∈ Rp (Ideal.span {r})) :
    ∃ (a : A) (n : ℕ), z = algebraMap A K a / algebraMap A K (g ^ n) := by
  obtain ⟨a, b, hb, hzab⟩ := IsFractionRing.div_surjective (A := A) z
  subst hzab
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨F, hF, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors b hb0
  apply ufd_hartogs_aux g hg F.card a b F rfl hF hprod hb0
  intro r hr hrg
  let _ : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
  obtain ⟨c, d, hd, hcd⟩ := (mem_Rp_iff (Ideal.span {r}) _).mp (hz r hr hrg)
  exact ⟨c, d, fun h => hd (Ideal.mem_span_singleton.mpr h), hcd⟩

end UniformizerAndHartogs

/-! ### Section 4: `evalBot`, `UScheme`, `f : U ⟶ Spec A`, `g₁, g₂ : Spec L ⟶ U` -/

section SchemeConstruction

/-! Generic `evalBot` on `Spec.structureSheaf R` for any domain `R` with `IsFractionRing R K`. -/

def botPrime (R : Type) [CommRing R] [IsDomain R] : PrimeSpectrum R :=
  ⟨⊥, Ideal.isPrime_bot⟩

lemma botPrime_mem_of_nonempty {R : Type} [CommRing R] [IsDomain R]
    {V : TopologicalSpace.Opens (PrimeSpectrum.Top R)} {x : PrimeSpectrum R} (hx : x ∈ V) :
    botPrime R ∈ V := by
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp V.isOpen x hx
  dsimp only at hxg hgV
  apply hgV
  change botPrime R ∈ PrimeSpectrum.basicOpen g
  rw [PrimeSpectrum.mem_basicOpen]
  intro hg0
  rw [botPrime, Ideal.mem_bot] at hg0
  subst hg0
  exact (PrimeSpectrum.mem_basicOpen (0 : R) x).mp hxg x.asIdeal.zero_mem

noncomputable def evalBot {R : Type} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    (V : TopologicalSpace.Opens (PrimeSpectrum.Top R)) (hV : botPrime R ∈ V) :
    (Spec.structureSheaf R).obj.obj (op V) →+* K where
  toFun s := domainLocToK (⊥ : Ideal R) (s.val ⟨botPrime R, hV⟩)
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

lemma domainLocToK_val_eq_evalBot {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (V : TopologicalSpace.Opens (PrimeSpectrum.Top R)) (hV : botPrime R ∈ V)
    (s : (Spec.structureSheaf R).obj.obj (op V)) (x : V) :
    letI : x.1.asIdeal.IsPrime := x.1.isPrime
    domainLocToK x.1.asIdeal (s.val x) = evalBot V hV s := by
  let _ : x.1.asIdeal.IsPrime := x.1.isPrime
  obtain ⟨W, hxW, hWV, a, b, hsW⟩ := s.2 x
  have hbotW : botPrime R ∈ W := botPrime_mem_of_nonempty hxW
  obtain ⟨hb1, h1⟩ := hsW ⟨x.1, hxW⟩
  obtain ⟨hb2, h2⟩ := hsW ⟨botPrime R, hbotW⟩
  dsimp only at h1 h2
  have h1' : domainLocToK x.1.asIdeal (s.val x) = algebraMap R K a / algebraMap R K b := by
    have h1s : s.val x = LocalizedModule.mk a ⟨b, hb1⟩ := h1
    rw [h1s]
    exact domainLocToK_localizedModule_mk x.1.asIdeal a ⟨b, hb1⟩
  have h2' : evalBot V hV s = algebraMap R K a / algebraMap R K b := by
    change domainLocToK (⊥ : Ideal R) (s.val ⟨botPrime R, hV⟩) = _
    have h2s : s.val ⟨botPrime R, hV⟩ = LocalizedModule.mk a ⟨b, hb2⟩ := h2
    rw [h2s]
    exact domainLocToK_localizedModule_mk (⊥ : Ideal R) a ⟨b, hb2⟩
  rw [h1', h2']

lemma evalBot_injective {R : Type} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    (V : TopologicalSpace.Opens (PrimeSpectrum.Top R)) (hV : botPrime R ∈ V) :
    Function.Injective (evalBot V hV) := by
  intro s t hst
  apply Subtype.ext
  funext x
  let _ : x.1.asIdeal.IsPrime := x.1.isPrime
  apply domainLocToK_injective x.1.asIdeal
  rw [domainLocToK_val_eq_evalBot V hV s x, domainLocToK_val_eq_evalBot V hV t x, hst]

lemma evalBot_const {R : Type} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    (a b : R) (V : TopologicalSpace.Opens (PrimeSpectrum.Top R)) (hV : botPrime R ∈ V)
    (hb : V ≤ PrimeSpectrum.basicOpen b) :
    evalBot V hV (StructureSheaf.const a b V hb) = algebraMap R K a / algebraMap R K b := by
  change domainLocToK (⊥ : Ideal R) ((StructureSheaf.const a b V hb).val ⟨botPrime R, hV⟩) = _
  have hca : (StructureSheaf.const a b V hb).val ⟨botPrime R, hV⟩ =
      LocalizedModule.mk a ⟨b, hb hV⟩ :=
    StructureSheaf.const_apply a b V hb ⟨botPrime R, hV⟩
  rw [hca]
  exact domainLocToK_localizedModule_mk (⊥ : Ideal R) a ⟨b, hb hV⟩

/-! Origin ideal `originIdeal = ker (eval 0)` and height-1 primes of `A = ℚ[x, y]`. -/

noncomputable def originIdeal : Ideal A :=
  RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ))

instance : originIdeal.IsPrime := RingHom.ker_isPrime _

noncomputable def originPrime : PrimeSpectrum A :=
  ⟨originIdeal, inferInstance⟩

lemma mem_originIdeal_iff (a : A) : a ∈ originIdeal ↔ MvPolynomial.eval 0 a = 0 := Iff.rfl

lemma eval_zero_ne_zero_mem_R0 {a b : A} (hb : b ∉ originIdeal) :
    algebraMap A K a / algebraMap A K b ∈ R0 := by
  have hconst : PowerSeries.constantCoeff (phi b) ≠ 0 := by
    rw [constantCoeff_phi]
    intro h0
    exact hb (RingHom.injective ratToL (h0.trans (map_zero ratToL).symm))
  have hbu : IsUnit (⟨algebraMap A K b, algebraMap_mem_R0 b⟩ : R0) := by
    rw [isUnit_R0_iff, toPSHom_algebraMap]
    exact hconst
  obtain ⟨u, hu⟩ := hbu
  have hbuK : algebraMap A K b ≠ 0 := by
    intro h0
    have : b = 0 := IsFractionRing.injective A K (h0.trans (map_zero _).symm)
    exact hb (this ▸ originIdeal.zero_mem)
  have h1 : u.inv.1 * algebraMap A K b = 1 := by
    have huv : u.val.1 = algebraMap A K b := congr_arg Subtype.val hu
    have hmul : u.inv.1 * u.val.1 = 1 := congr_arg Subtype.val u.inv_val
    rwa [huv] at hmul
  have hdiv : algebraMap A K a / algebraMap A K b = algebraMap A K a * u.inv.1 := by
    rw [div_eq_iff hbuK, mul_assoc, h1, mul_one]
  rw [hdiv]
  exact R0.mul_mem (algebraMap_mem_R0 a) u.inv.2

lemma prime_dvd_yA_associated {r : A} (hr : Prime r) (hdvd : r ∣ yA) :
    Associated r yA := by
  let evY : A →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)
  have hcm : ∀ (p : A) (m : ℕ), (evY p).coeff m = p.coeff (Finsupp.single 0 m) := by
    intro p m
    induction p using MvPolynomial.induction_on' with
    | add f g hf hg => simp [map_add, hf, hg]
    | monomial s a =>
      have hmon : evY (MvPolynomial.monomial s a) =
          if s 1 = 0 then Polynomial.C a * Polynomial.X ^ (s 0) else 0 := by
        rw [MvPolynomial.monomial_eq, map_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp only [Fin.prod_univ_two, evY, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          map_mul, map_pow, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
        by_cases hs1 : s 1 = 0
        · simp [hs1]
        · simp [hs1, zero_pow hs1]
      rw [hmon, MvPolynomial.coeff_monomial]
      by_cases hs1 : s 1 = 0
      · rw [if_pos hs1, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m = s 0
        · rw [if_pos hm, if_pos]
          ext i; fin_cases i <;> simp [hm, hs1]
        · rw [if_neg hm, if_neg]
          intro h
          apply hm
          have := congr_fun (congr_arg DFunLike.coe h) 0
          simpa using this.symm
      · rw [if_neg hs1, Polynomial.coeff_zero, if_neg]
        intro h
        apply hs1
        have := congr_fun (congr_arg DFunLike.coe h) 1
        simpa using this
  have hker : ∀ p : A, evY p = 0 ↔ yA ∣ p := by
    intro p
    constructor
    · intro hp
      have hcoeff0 : ∀ m : ℕ, p.coeff (Finsupp.single 0 m) = 0 := by
        intro m
        rw [← hcm p m, hp, Polynomial.coeff_zero]
      rw [p.as_sum]
      apply Finset.dvd_sum
      intro s hs
      have hs1 : 1 ≤ s 1 := by
        by_contra h0
        have hs10 : s 1 = 0 := by omega
        have hseq : s = Finsupp.single 0 (s 0) := by
          ext i; fin_cases i <;> simp [hs10]
        exact MvPolynomial.mem_support_iff.mp hs (hseq ▸ hcoeff0 (s 0))
      refine ⟨MvPolynomial.monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1 - 1))
        (p.coeff s), ?_⟩
      rw [yA, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      congr 2
      apply Finsupp.ext
      intro i
      fin_cases i
      · simp
      · simp; omega
    · rintro ⟨q, rfl⟩
      simp [evY, yA]
  have hy_prime : Prime yA := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have := congr_arg (MvPolynomial.eval (fun _ => (1 : ℚ))) h0
      simp [yA] at this
    · intro hu
      have h1 : IsUnit (evY yA) := hu.map evY
      have h0 : evY yA = 0 := by simp [evY, yA]
      rw [h0] at h1
      exact not_isUnit_zero h1
    · intro a b hab
      have h0 : evY (a * b) = 0 := (hker (a * b)).mpr hab
      rw [map_mul, mul_eq_zero] at h0
      exact h0.imp (hker a).mp (hker b).mp
  obtain ⟨u, hu⟩ := hdvd
  have hu_unit : IsUnit u := (hy_prime.irreducible.isUnit_or_isUnit hu).resolve_left hr.not_isUnit
  exact ⟨hu_unit.unit, hu.symm⟩

lemma originIdeal_ne_span_prime {r : A} (hr : Prime r) :
    originIdeal ≠ Ideal.span {r} := by
  intro heq
  have hr_y : r ∣ yA := Ideal.mem_span_singleton.mp (heq ▸ (by simp [originIdeal, yA]))
  have hr_x : r ∣ xA := Ideal.mem_span_singleton.mp (heq ▸ (by simp [originIdeal, xA]))
  have hassoc : Associated r yA := prime_dvd_yA_associated hr hr_y
  have hy_x : yA ∣ xA := hassoc.dvd_iff_dvd_left.mp hr_x
  obtain ⟨q, hq⟩ := hy_x
  have h1 := congr_arg (MvPolynomial.eval ![1, 0]) hq
  simp [xA, yA] at h1

/-! Index set `Idx`, topology on `UCarrier = Option Idx`, and presheaf `UPresheaf`. -/

abbrev Ht1Prime : Type :=
  { P : PrimeSpectrum A // ∃ r : A, Prime r ∧ P.asIdeal = Ideal.span {r} }

abbrev Idx : Type := Ht1Prime ⊕ Unit

noncomputable def subringAt : Idx → Subring K
  | Sum.inl P => Rp P.1.asIdeal
  | Sum.inr () => R0

lemma hasUniformizer_subringAt (i : Idx) : ∃ π, HasUniformizer (subringAt i) π := by
  cases i with
  | inl P =>
    obtain ⟨r, hr, hP⟩ := P.2
    let _ : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
    have hU := hasUniformizer_Rp r hr
    have hsub : subringAt (Sum.inl P) = Rp (Ideal.span {r}) := by
      dsimp only [subringAt]
      congr 1
    rw [hsub]
    exact ⟨_, hU⟩
  | inr u =>
    cases u
    exact ⟨pi0, hasUniformizer_R0⟩

lemma algebraMap_mem_subringAt (i : Idx) (a : A) : algebraMap A K a ∈ subringAt i := by
  cases i with
  | inl P => exact algebraMap_mem_Rp P.1.asIdeal a
  | inr u => cases u; exact algebraMap_mem_R0 a

abbrev UCarrier : Type := Option Idx

instance instTopologicalSpaceUCarrier : TopologicalSpace UCarrier where
  IsOpen W := W = ∅ ∨ (none : UCarrier) ∈ W
  isOpen_univ := Or.inr (Set.mem_univ none)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr ⟨hs, ht⟩
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, (none : UCarrier) ∈ s
    · obtain ⟨s, hsS, hnone⟩ := h
      exact Or.inr (Set.mem_sUnion.mpr ⟨s, hsS, hnone⟩)
    · left
      push Not at h
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hsS hxs
      rcases hS s hsS with rfl | hnone
      · exact hxs
      · exact h s hsS hnone

def UTop : TopCat.{0} := TopCat.of UCarrier

lemma none_mem_of_mem_open {W : TopologicalSpace.Opens UTop} {u : UCarrier} (hu : u ∈ W) :
    (none : UCarrier) ∈ W := by
  rcases W.isOpen with hE | hnone
  · exfalso
    have : u ∈ (∅ : Set UCarrier) := hE ▸ hu
    exact this
  · exact hnone

def openBot : TopologicalSpace.Opens UTop :=
  ⟨{none}, Or.inr rfl⟩

def openAt (i : Idx) : TopologicalSpace.Opens UTop :=
  ⟨{none, some i}, Or.inr (Or.inl rfl)⟩

lemma openBot_le {W : TopologicalSpace.Opens UTop} (h : (none : UCarrier) ∈ W) :
    openBot ≤ W := by
  intro x hx
  have hx' : x = none := hx
  exact hx' ▸ h

lemma openAt_le {i : Idx} {W : TopologicalSpace.Opens UTop} (h : some i ∈ W) :
    openAt i ≤ W := by
  intro x hx
  rcases hx with rfl | rfl
  · exact none_mem_of_mem_open h
  · exact h

def RingSection (W : TopologicalSpace.Opens UTop) :
    Subring (PLift ((none : UCarrier) ∈ W) → K) where
  carrier := { s | ∀ (h : (none : UCarrier) ∈ W) (i : Idx), some i ∈ W → s ⟨h⟩ ∈ subringAt i }
  mul_mem' hs ht h i hi := (subringAt i).mul_mem (hs h i hi) (ht h i hi)
  one_mem' _ i _ := (subringAt i).one_mem
  add_mem' hs ht h i hi := (subringAt i).add_mem (hs h i hi) (ht h i hi)
  zero_mem' _ i _ := (subringAt i).zero_mem
  neg_mem' hs h i hi := (subringAt i).neg_mem (hs h i hi)

def ringSectionRes {V W : TopologicalSpace.Opens UTop} (hVW : V ≤ W) :
    RingSection W →+* RingSection V where
  toFun s := ⟨fun hv => s.val ⟨hVW hv.down⟩, fun hv i hi => s.2 (hVW hv) i (hVW hi)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def UPresheaf : TopCat.Presheaf CommRingCat.{0} UTop where
  obj W := CommRingCat.of (RingSection (unop W))
  map h := CommRingCat.ofHom (ringSectionRes (leOfHom h.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

lemma UPresheaf_isSheaf : UPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V sf hcomp
  have hex : ∀ h : (none : UCarrier) ∈ iSup V, ∃ j : ι, (none : UCarrier) ∈ V j :=
    fun h => TopologicalSpace.Opens.mem_iSup.mp h
  have hagree : ∀ (j₁ j₂ : ι) (h1 : (none : UCarrier) ∈ V j₁) (h2 : (none : UCarrier) ∈ V j₂),
      (sf j₁).val ⟨h1⟩ = (sf j₂).val ⟨h2⟩ := by
    intro j₁ j₂ h1 h2
    exact congr_arg (fun s : RingSection (V j₁ ⊓ V j₂) => s.val ⟨⟨h1, h2⟩⟩) (hcomp j₁ j₂)
  let s : RingSection (iSup V) :=
    ⟨fun h => (sf (Classical.choose (hex h.down))).val ⟨Classical.choose_spec (hex h.down)⟩,
      by
        intro h i hi
        obtain ⟨j₁, hj₁⟩ := TopologicalSpace.Opens.mem_iSup.mp hi
        have hnone1 : (none : UCarrier) ∈ V j₁ := none_mem_of_mem_open hj₁
        dsimp only
        rw [hagree (Classical.choose (hex h)) j₁ (Classical.choose_spec (hex h)) hnone1]
        exact (sf j₁).2 hnone1 i hj₁⟩
  refine ⟨s, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    funext ⟨hj⟩
    exact hagree (Classical.choose (hex (leOfHom (TopologicalSpace.Opens.leSupr V j) hj))) j
      (Classical.choose_spec (hex (leOfHom (TopologicalSpace.Opens.leSupr V j) hj))) hj
  · intro t ht
    apply Subtype.ext
    funext ⟨h⟩
    let j := Classical.choose (hex h)
    have hj : (none : UCarrier) ∈ V j := Classical.choose_spec (hex h)
    exact congr_arg (fun r : RingSection (V j) => r.val ⟨hj⟩) (ht j)

/-! Stalks at minimum opens give `IsLocalRing` and `ULRS : LocallyRingedSpace`. -/

noncomputable def minOpenCocone {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X)
    (x : X) (W₀ : TopologicalSpace.Opens X)
    (hmin : ∀ W : TopologicalSpace.Opens X, x ∈ W → W₀ ≤ W) :
    Limits.Cocone ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ F) where
  pt := F.obj (op W₀)
  ι :=
    { app := fun V => F.map (homOfLE (hmin V.unop.1 V.unop.2)).op
      naturality := fun U V f => by
        dsimp only [Functor.comp_obj, Functor.op_obj, Functor.const_obj_obj,
          Functor.comp_map, Functor.op_map, Functor.const_obj_map]
        rw [Category.comp_id]
        exact (F.map_comp ((TopologicalSpace.OpenNhds.inclusion x).map f.unop).op
          (homOfLE (hmin V.unop.1 V.unop.2)).op).symm }

noncomputable def germIsoOfMinOpen {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X)
    (x : X) (W₀ : TopologicalSpace.Opens X) (hx0 : x ∈ W₀)
    (hmin : ∀ W : TopologicalSpace.Opens X, x ∈ W → W₀ ≤ W) :
    F.obj (op W₀) ≅ F.stalk x := by
  let c := minOpenCocone F x W₀ hmin
  let inv : F.stalk x ⟶ F.obj (op W₀) :=
    Limits.colimit.desc ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ F) c
  refine
    { hom := F.germ W₀ x hx0
      inv := inv
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · exact (Limits.colimit.ι_desc c
      (op (⟨W₀, hx0⟩ : TopologicalSpace.OpenNhds x))).trans (F.map_id (op W₀))
  · apply TopCat.Presheaf.stalk_hom_ext F
    intro W hxW
    rw [Category.comp_id, ← Category.assoc]
    have hdesc : F.germ W x hxW ≫ inv = F.map (homOfLE (hmin W hxW)).op :=
      Limits.colimit.ι_desc c (op (⟨W, hxW⟩ : TopologicalSpace.OpenNhds x))
    rw [hdesc]
    exact F.germ_res (homOfLE (hmin W hxW)) x hx0

lemma germ_comp_germIsoOfMinOpen_inv {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X)
    (x : X) (W₀ : TopologicalSpace.Opens X) (hx0 : x ∈ W₀)
    (hmin : ∀ W : TopologicalSpace.Opens X, x ∈ W → W₀ ≤ W)
    (W : TopologicalSpace.Opens X) (hxW : x ∈ W) :
    F.germ W x hxW ≫ (germIsoOfMinOpen F x W₀ hx0 hmin).inv =
      F.map (homOfLE (hmin W hxW)).op :=
  Limits.colimit.ι_desc (minOpenCocone F x W₀ hmin) (op (⟨W, hxW⟩ : TopologicalSpace.OpenNhds x))

noncomputable def ringSectionBotEquiv : RingSection openBot ≃+* K where
  toFun s := s.val ⟨rfl⟩
  invFun z := ⟨fun _ => z, fun _ i hi => by cases hi⟩
  left_inv s := by apply Subtype.ext; funext ⟨h⟩; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def ringSectionAtEquiv (i : Idx) : RingSection (openAt i) ≃+* subringAt i where
  toFun s := ⟨s.val ⟨Or.inl rfl⟩, s.2 (Or.inl rfl) i (Or.inr rfl)⟩
  invFun z := ⟨fun _ => z.1, fun _ j hj => by
    rcases hj with h1 | h2
    · cases h1
    · cases Option.some.inj h2
      exact z.2⟩
  left_inv s := by apply Subtype.ext; funext ⟨h⟩; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def UStalkIsoBot : CommRingCat.of K ≅ UPresheaf.stalk (none : UCarrier) :=
  ringSectionBotEquiv.symm.toCommRingCatIso ≪≫
    germIsoOfMinOpen UPresheaf none openBot rfl (fun _ h => openBot_le h)

noncomputable def UStalkIsoAt (i : Idx) :
    CommRingCat.of (subringAt i) ≅ UPresheaf.stalk (some i) :=
  (ringSectionAtEquiv i).symm.toCommRingCatIso ≪≫
    germIsoOfMinOpen UPresheaf (some i) (openAt i) (Or.inr rfl) (fun _ h => openAt_le h)

lemma UStalkIsoBot_inv_germ (W : TopologicalSpace.Opens UTop) (hW : (none : UCarrier) ∈ W)
    (s : RingSection W) :
    UStalkIsoBot.inv (UPresheaf.germ W none hW s) = s.val ⟨hW⟩ := by
  change ringSectionBotEquiv
    ((germIsoOfMinOpen UPresheaf none openBot rfl (fun _ h => openBot_le h)).inv
      (UPresheaf.germ W none hW s)) = s.val ⟨hW⟩
  have hstep : (germIsoOfMinOpen UPresheaf none openBot rfl (fun _ h => openBot_le h)).inv
      (UPresheaf.germ W none hW s) = UPresheaf.map (homOfLE (openBot_le hW)).op s :=
    congr_arg (fun m => m s)
      (germ_comp_germIsoOfMinOpen_inv UPresheaf none openBot rfl (fun _ h => openBot_le h) W hW)
  rw [hstep]
  rfl

lemma UStalkIsoAt_inv_germ (i : Idx) (W : TopologicalSpace.Opens UTop) (hW : some i ∈ W)
    (s : RingSection W) :
    ((UStalkIsoAt i).inv (UPresheaf.germ W (some i) hW s)).1 =
      s.val ⟨none_mem_of_mem_open hW⟩ := by
  change (ringSectionAtEquiv i
    ((germIsoOfMinOpen UPresheaf (some i) (openAt i) (Or.inr rfl) (fun _ h => openAt_le h)).inv
      (UPresheaf.germ W (some i) hW s))).1 = s.val ⟨none_mem_of_mem_open hW⟩
  have hstep : (germIsoOfMinOpen UPresheaf (some i) (openAt i) (Or.inr rfl)
      (fun _ h => openAt_le h)).inv (UPresheaf.germ W (some i) hW s) =
      UPresheaf.map (homOfLE (openAt_le hW)).op s :=
    congr_arg (fun m => m s)
      (germ_comp_germIsoOfMinOpen_inv UPresheaf (some i) (openAt i) (Or.inr rfl)
        (fun _ h => openAt_le h) W hW)
  rw [hstep]
  rfl

lemma isLocalRing_of_iso {R S : CommRingCat.{0}} [IsLocalRing R] (e : R ≅ S) :
    IsLocalRing S := by
  have : Nontrivial S := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne R
    refine ⟨⟨e.hom x, e.hom y, fun h => hxy ?_⟩⟩
    have h1 := congr_arg e.inv h
    have hx : e.inv (e.hom x) = x := congr_arg (fun m => m x) e.hom_inv_id
    have hy : e.inv (e.hom y) = y := congr_arg (fun m => m y) e.hom_inv_id
    rwa [hx, hy] at h1
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  rw [mem_nonunits_iff] at ha hb ⊢
  intro hab
  have ha' : e.inv a ∈ nonunits R := by
    rw [mem_nonunits_iff]
    intro hu
    apply ha
    have : e.hom (e.inv a) = a := congr_arg (fun m => m a) e.inv_hom_id
    rw [← this]
    exact hu.map (CommRingCat.Hom.hom e.hom)
  have hb' : e.inv b ∈ nonunits R := by
    rw [mem_nonunits_iff]
    intro hu
    apply hb
    have : e.hom (e.inv b) = b := congr_arg (fun m => m b) e.inv_hom_id
    rw [← this]
    exact hu.map (CommRingCat.Hom.hom e.hom)
  have hab' : IsUnit (e.inv a + e.inv b) := by
    rw [← map_add]
    exact hab.map (CommRingCat.Hom.hom e.inv)
  exact (mem_nonunits_iff.mp (IsLocalRing.nonunits_add ha' hb')) hab'

noncomputable def ULRS : LocallyRingedSpace.{0} where
  toSheafedSpace :=
    { carrier := UTop
      presheaf := UPresheaf
      IsSheaf := UPresheaf_isSheaf }
  isLocalRing x := by
    cases x with
    | none =>
      exact isLocalRing_of_iso UStalkIsoBot
    | some i =>
      obtain ⟨π, hU⟩ := hasUniformizer_subringAt i
      let _ : IsLocalRing (subringAt i) := hU.isLocalRing
      exact isLocalRing_of_iso (UStalkIsoAt i)

/-! Local affineness of `ULRS` yielding `UScheme : Scheme.{0}`. -/

lemma isLocalHom_of_isIso {R S : CommRingCat.{0}} (e : R ⟶ S) [IsIso e] :
    IsLocalHom (CommRingCat.Hom.hom e) := by
  constructor
  intro r hr
  obtain ⟨u, hu⟩ := hr
  refine ⟨⟨r, (inv e) u.inv, ?_, ?_⟩, rfl⟩
  · have h1 : e (r * (inv e) u.inv) = 1 := by
      rw [map_mul]
      have hinv := congr_arg (fun m => m u.inv) (IsIso.inv_hom_id e)
      dsimp only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp,
        RingHom.id_apply, Function.comp_apply] at hinv
      rw [hinv, ← hu, u.val_inv]
    have h2 := congr_arg (inv e) h1
    have h3 := congr_arg (fun m => m (r * (inv e) u.inv)) (IsIso.hom_inv_id e)
    dsimp only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp,
      RingHom.id_apply, Function.comp_apply] at h3
    rw [h3, map_one] at h2
    exact h2
  · have h1 : e ((inv e) u.inv * r) = 1 := by
      rw [map_mul]
      have hinv := congr_arg (fun m => m u.inv) (IsIso.inv_hom_id e)
      dsimp only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp,
        RingHom.id_apply, Function.comp_apply] at hinv
      rw [hinv, ← hu, u.inv_val]
    have h2 := congr_arg (inv e) h1
    have h3 := congr_arg (fun m => m ((inv e) u.inv * r)) (IsIso.hom_inv_id e)
    dsimp only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp,
      RingHom.id_apply, Function.comp_apply] at h3
    rw [h3, map_one] at h2
    exact h2

lemma presheafedSpace_stalkMap_id (X : PresheafedSpace CommRingCat.{0}) (x : X) :
    (𝟙 X : X ⟶ X).stalkMap x = 𝟙 (X.presheaf.stalk x) := by
  apply TopCat.Presheaf.stalk_hom_ext X.presheaf
  intro V hxV
  apply CommRingCat.hom_ext
  ext s
  exact congr_arg (fun m => m s) (PresheafedSpace.stalkMap_germ (𝟙 X) V x hxV)

lemma presheafedSpace_stalkMap_comp {X Y Z : PresheafedSpace CommRingCat.{0}}
    (α : X ⟶ Y) (β : Y ⟶ Z) (x : X) :
    (α ≫ β).stalkMap x = β.stalkMap (α.base x) ≫ α.stalkMap x := by
  apply TopCat.Presheaf.stalk_hom_ext Z.presheaf
  intro V hxV
  apply CommRingCat.hom_ext
  ext s
  have h1 : ((α ≫ β).stalkMap x) (Z.presheaf.germ V ((α ≫ β).base x) hxV s) =
      X.presheaf.germ ((TopologicalSpace.Opens.map (α ≫ β).base).obj V) x hxV
        ((α ≫ β).c.app (op V) s) :=
    congr_arg (fun m => m s) (PresheafedSpace.stalkMap_germ (α ≫ β) V x hxV)
  have h2 : (β.stalkMap (α.base x)) (Z.presheaf.germ V (β.base (α.base x)) hxV s) =
      Y.presheaf.germ ((TopologicalSpace.Opens.map β.base).obj V) (α.base x) hxV
        (β.c.app (op V) s) :=
    congr_arg (fun m => m s) (PresheafedSpace.stalkMap_germ β V (α.base x) hxV)
  have h3 : (α.stalkMap x)
        (Y.presheaf.germ ((TopologicalSpace.Opens.map β.base).obj V) (α.base x) hxV
          (β.c.app (op V) s)) =
      X.presheaf.germ ((TopologicalSpace.Opens.map α.base).obj
          ((TopologicalSpace.Opens.map β.base).obj V)) x hxV
        (α.c.app (op ((TopologicalSpace.Opens.map β.base).obj V)) (β.c.app (op V) s)) :=
    congr_arg (fun m => m (β.c.app (op V) s))
      (PresheafedSpace.stalkMap_germ α ((TopologicalSpace.Opens.map β.base).obj V) x hxV)
  change ((α ≫ β).stalkMap x) (Z.presheaf.germ V ((α ≫ β).base x) hxV s) =
    (α.stalkMap x) ((β.stalkMap (α.base x)) (Z.presheaf.germ V (β.base (α.base x)) hxV s))
  exact h1.trans (h3.symm.trans (congr_arg (α.stalkMap x) h2.symm))

lemma presheafedSpace_stalkMap_congr {X Y : PresheafedSpace CommRingCat.{0}}
    {α β : X ⟶ Y} (h : α = β) (x : X) :
    α.stalkMap x = eqToHom (by rw [h]) ≫ β.stalkMap x := by
  subst h
  simp

lemma isIso_stalkMap_of_iso {X Y : PresheafedSpace CommRingCat.{0}}
    (e : X ≅ Y) (x : X) : IsIso (e.hom.stalkMap x) := by
  have hbx : e.inv.base (e.hom.base x) = x := congr_arg (fun m => m.base x) e.hom_inv_id
  let inv_s : X.presheaf.stalk x ⟶ Y.presheaf.stalk (e.hom.base x) :=
    eqToHom (by rw [hbx]) ≫ e.inv.stalkMap (e.hom.base x)
  refine ⟨⟨inv_s, ?_, ?_⟩⟩
  · have h1 := presheafedSpace_stalkMap_comp e.inv e.hom (e.hom.base x)
    have h2 : (e.inv ≫ e.hom).stalkMap (e.hom.base x) =
        eqToHom (by rw [e.inv_hom_id]; rfl) ≫ 𝟙 (Y.presheaf.stalk (e.hom.base x)) := by
      rw [presheafedSpace_stalkMap_congr e.inv_hom_id (e.hom.base x),
        presheafedSpace_stalkMap_id]
      rfl
    have hcomm : ∀ (x1 x2 : X) (hx : x1 = x2),
        e.hom.stalkMap x2 ≫ eqToHom (by rw [hx] : X.presheaf.stalk x2 = X.presheaf.stalk x1) =
        eqToHom (by rw [hx] : Y.presheaf.stalk (e.hom.base x2) = Y.presheaf.stalk (e.hom.base x1)) ≫
          e.hom.stalkMap x1 := by
      rintro x1 _ rfl
      simp
    dsimp only [inv_s]
    rw [← Category.assoc, hcomm (e.inv.base (e.hom.base x)) x hbx, Category.assoc, ← h1, h2,
      Category.comp_id]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  · have h1 := presheafedSpace_stalkMap_comp e.hom e.inv x
    have h2 : (e.hom ≫ e.inv).stalkMap x =
        eqToHom (by rw [e.hom_inv_id]; rfl) ≫ 𝟙 (X.presheaf.stalk x) := by
      rw [presheafedSpace_stalkMap_congr e.hom_inv_id x, presheafedSpace_stalkMap_id]
      rfl
    dsimp only [inv_s]
    rw [Category.assoc, ← h1, h2, Category.comp_id]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

lemma lrs_hom_eq_of_ps_eq {X Y : LocallyRingedSpace.{0}} {f g : X ⟶ Y}
    (h : f.toHom = g.toHom) : f = g := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  cases h
  rfl

noncomputable def lrsIsoOfPresheafedSpaceIso {X Y : LocallyRingedSpace.{0}}
    (e : X.toPresheafedSpace ≅ Y.toPresheafedSpace) : X ≅ Y where
  hom := LocallyRingedSpace.Hom.mk e.hom (fun x => by
    have := isIso_stalkMap_of_iso e x
    exact isLocalHom_of_isIso (e.hom.stalkMap x))
  inv := LocallyRingedSpace.Hom.mk e.inv (fun y => by
    have := isIso_stalkMap_of_iso e.symm y
    exact isLocalHom_of_isIso (e.inv.stalkMap y))
  hom_inv_id := lrs_hom_eq_of_ps_eq e.hom_inv_id
  inv_hom_id := lrs_hom_eq_of_ps_eq e.inv_hom_id

/-! Homeomorphism and sheaf isomorphism `ULRS.restrict (openAt i) ≅ Spec (subringAt i)`. -/

lemma isOpen_primeSpectrum_iff_of_uniformizer {R : Subring K} {π : R}
    (hU : HasUniformizer R π) (S : Set (PrimeSpectrum R)) :
    IsOpen S ↔ S = ∅ ∨ botPrime R ∈ S := by
  constructor
  · intro hS
    by_cases hE : S = ∅
    · exact Or.inl hE
    · right
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hE
      exact botPrime_mem_of_nonempty (V := ⟨S, hS⟩) hx
  · rintro (rfl | hbot)
    · exact isOpen_empty
    · let mP : PrimeSpectrum R :=
        ⟨Ideal.span {π}, by
          let _ : IsLocalRing R := hU.isLocalRing
          have hmax : IsLocalRing.maximalIdeal R = Ideal.span {π} := by
            ext x
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hU.not_isUnit_iff_pi_dvd,
              Ideal.mem_span_singleton]
          rw [← hmax]
          exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
      by_cases hm : mP ∈ S
      · have hSu : S = Set.univ := by
          ext P
          simp only [Set.mem_univ, iff_true]
          rcases hU.prime_eq_bot_or_span P with hP | hP
          · have : P = botPrime R := PrimeSpectrum.ext hP
            exact this ▸ hbot
          · have : P = mP := PrimeSpectrum.ext hP
            exact this ▸ hm
        rw [hSu]
        exact isOpen_univ
      · have hSb : S = (PrimeSpectrum.basicOpen π).carrier := by
          ext P
          change P ∈ S ↔ P ∈ PrimeSpectrum.basicOpen π
          rw [PrimeSpectrum.mem_basicOpen]
          constructor
          · intro hPS hpi
            rcases hU.prime_eq_bot_or_span P with hP | hP
            · rw [hP, Ideal.mem_bot] at hpi
              exact hU.pi_ne_zero hpi
            · exact hm ((show P = mP from PrimeSpectrum.ext hP) ▸ hPS)
          · intro hpi
            rcases hU.prime_eq_bot_or_span P with hP | hP
            · exact (show P = botPrime R from PrimeSpectrum.ext hP) ▸ hbot
            · exfalso
              exact hpi (hP ▸ Ideal.subset_span (Set.mem_singleton π))
        rw [hSb]
        exact PrimeSpectrum.isOpen_basicOpen

noncomputable def maxPrimeOfIdx (i : Idx) : PrimeSpectrum (subringAt i) :=
  let π := Classical.choose (hasUniformizer_subringAt i)
  have hU : HasUniformizer (subringAt i) π := Classical.choose_spec (hasUniformizer_subringAt i)
  ⟨Ideal.span {π}, by
    let _ : IsLocalRing (subringAt i) := hU.isLocalRing
    have hmax : IsLocalRing.maximalIdeal (subringAt i) = Ideal.span {π} := by
      ext x
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hU.not_isUnit_iff_pi_dvd,
        Ideal.mem_span_singleton]
    rw [← hmax]
    exact (IsLocalRing.maximalIdeal.isMaximal (subringAt i)).isPrime⟩

noncomputable def openAtToSpecFun (i : Idx) : ↥(openAt i) → PrimeSpectrum (subringAt i) :=
  fun u => match u.1 with
    | none => botPrime (subringAt i)
    | some _ => maxPrimeOfIdx i

noncomputable def openAtHomeoSpec (i : Idx) :
    TopCat.of ↥(openAt i) ≅ PrimeSpectrum.Top (subringAt i) := by
  classical
  let R := subringAt i
  let π := Classical.choose (hasUniformizer_subringAt i)
  have hU : HasUniformizer R π := Classical.choose_spec (hasUniformizer_subringAt i)
  let mP : PrimeSpectrum R := maxPrimeOfIdx i
  have hmP_asIdeal : mP.asIdeal = Ideal.span {π} := rfl
  have hmne : botPrime R ≠ mP := by
    intro h
    have : (⊥ : Ideal R) = Ideal.span {π} := (congr_arg PrimeSpectrum.asIdeal h).trans hmP_asIdeal
    have hpi : π ∈ (⊥ : Ideal R) := this ▸ Ideal.subset_span (Set.mem_singleton π)
    exact hU.pi_ne_zero (Ideal.mem_bot.mp hpi)
  let toF : ↥(openAt i) → PrimeSpectrum R := openAtToSpecFun i
  let invF : PrimeSpectrum R → ↥(openAt i) := fun P =>
    if P = botPrime R then ⟨none, Or.inl rfl⟩ else ⟨some i, Or.inr rfl⟩
  have hleft : Function.LeftInverse invF toF := by
    intro u
    rcases u with ⟨u, hu⟩
    rcases hu with rfl | rfl
    · change invF (botPrime R) = ⟨none, Or.inl rfl⟩
      simp [invF]
    · change invF mP = ⟨some i, Or.inr rfl⟩
      simp [invF, hmne.symm]
  have hright : Function.RightInverse invF toF := by
    intro P
    rcases hU.prime_eq_bot_or_span P with hP | hP
    · have hPb : P = botPrime R := PrimeSpectrum.ext hP
      subst hPb
      simp only [invF, ↓reduceIte]
      rfl
    · have hPm : P = mP := PrimeSpectrum.ext (hP.trans hmP_asIdeal.symm)
      subst hPm
      simp only [invF, hmne.symm, ↓reduceIte]
      rfl
  have hcont_to : Continuous toF := by
    rw [continuous_def]
    intro S hS
    rw [isOpen_primeSpectrum_iff_of_uniformizer hU] at hS
    rcases hS with rfl | hbot
    · simp
    · rw [isOpen_induced_iff]
      refine ⟨{u : UCarrier | (u = none → botPrime R ∈ S) ∧ (u = some i → mP ∈ S)}, ?_, ?_⟩
      · right
        exact ⟨fun _ => hbot, fun h => by cases h⟩
      · ext ⟨u, hu⟩
        rcases hu with rfl | rfl
        · change ((none : UCarrier) = none → botPrime R ∈ S) ∧
              ((none : UCarrier) = some i → mP ∈ S) ↔ botPrime R ∈ S
          simp [hbot]
        · change ((some i : UCarrier) = none → botPrime R ∈ S) ∧
              ((some i : UCarrier) = some i → mP ∈ S) ↔ mP ∈ S
          simp
  have hcont_inv : Continuous invF := by
    rw [continuous_def]
    intro T hT
    rw [isOpen_primeSpectrum_iff_of_uniformizer hU]
    by_cases hE : invF ⁻¹' T = ∅
    · exact Or.inl hE
    · right
      obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.mpr hE
      rw [isOpen_induced_iff] at hT
      obtain ⟨W, hWopen, hWT⟩ := hT
      have hmemW : (invF P).1 ∈ W := by
        have : invF P ∈ Subtype.val ⁻¹' W := hWT.symm ▸ hP
        exact this
      have hnoneW : (none : UCarrier) ∈ W := none_mem_of_mem_open (W := ⟨W, hWopen⟩) hmemW
      change invF (botPrime R) ∈ T
      rw [← hWT]
      change (invF (botPrime R)).1 ∈ W
      simp only [invF, ↓reduceIte]
      exact hnoneW
  exact
    { hom := TopCat.ofHom ⟨toF, hcont_to⟩
      inv := TopCat.ofHom ⟨invF, hcont_inv⟩
      hom_inv_id := TopCat.ext fun u => hleft u
      inv_hom_id := TopCat.ext fun P => hright P }

noncomputable def restrictOpenAtIsoSpec (i : Idx) :
    ULRS.restrict (openAt i).isOpenEmbedding ≅
      Spec.toLocallyRingedSpace.obj (op (CommRingCat.of (subringAt i))) := by
  classical
  let R := subringAt i
  let π := Classical.choose (hasUniformizer_subringAt i)
  have hU : HasUniformizer R π := Classical.choose_spec (hasUniformizer_subringAt i)
  letI : IsFractionRing R K := hU.isFractionRing
  letI : IsLocalRing R := hU.isLocalRing
  let H := openAtHomeoSpec i
  have hH_none : H.hom ⟨none, Or.inl rfl⟩ = botPrime R := rfl
  have hH_some : (H.hom ⟨some i, Or.inr rfl⟩).asIdeal = Ideal.span {π} := rfl
  let openOf (V : TopologicalSpace.Opens (PrimeSpectrum.Top R)) : TopologicalSpace.Opens UTop :=
    (openAt i).isOpenEmbedding.functor.obj ((TopologicalSpace.Opens.map H.hom).obj V)
  have hnone_mem_iff : ∀ V : TopologicalSpace.Opens (PrimeSpectrum.Top R),
      (none : UCarrier) ∈ openOf V ↔ botPrime R ∈ V := by
    intro V
    constructor
    · rintro ⟨⟨u, hu⟩, huV, hueq⟩
      dsimp only at hueq
      subst hueq
      change H.hom ⟨none, hu⟩ ∈ V at huV
      rwa [hH_none] at huV
    · intro hbot
      refine ⟨⟨none, Or.inl rfl⟩, ?_, rfl⟩
      change H.hom ⟨none, Or.inl rfl⟩ ∈ V
      rwa [hH_none]
  have hsome_mem_iff : ∀ V : TopologicalSpace.Opens (PrimeSpectrum.Top R),
      some i ∈ openOf V ↔ H.hom ⟨some i, Or.inr rfl⟩ ∈ V := by
    intro V
    constructor
    · rintro ⟨⟨u, hu⟩, huV, hueq⟩
      dsimp only at hueq
      subst hueq
      exact huV
    · intro hm
      exact ⟨⟨some i, Or.inr rfl⟩, hm, rfl⟩
  have hsome_other : ∀ (V : TopologicalSpace.Opens (PrimeSpectrum.Top R)) (j : Idx),
      some j ∈ openOf V → j = i := by
    rintro V j ⟨⟨u, hu⟩, _, hueq⟩
    dsimp only at hueq
    subst hueq
    rcases hu with h1 | h2
    · cases h1
    · exact Option.some.inj h2
  let evalR (V : TopologicalSpace.Opens (PrimeSpectrum.Top R)) :
      (Spec.structureSheaf R).obj.obj (op V) →+* RingSection (openOf V) :=
    { toFun := fun s =>
        ⟨fun hnone => evalBot V ((hnone_mem_iff V).mp hnone.down) s,
          fun hnone j hj => by
            have hji : j = i := hsome_other V j hj
            subst hji
            have hmV : H.hom ⟨some j, Or.inr rfl⟩ ∈ V := (hsome_mem_iff V).mp hj
            let mP := H.hom ⟨some j, Or.inr rfl⟩
            let _ : mP.asIdeal.IsPrime := mP.isPrime
            have hval := domainLocToK_val_eq_evalBot V ((hnone_mem_iff V).mp hnone) s ⟨mP, hmV⟩
            dsimp only
            rw [← hval]
            obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective mP.asIdeal.primeCompl
              (s.val ⟨mP, hmV⟩)
            rw [← hab, domainLocToK_mk']
            have hb_not : b.1 ∉ Ideal.span ({π} : Set R) := by
              rw [← hH_some]
              exact b.2
            have hb_unit : IsUnit b.1 := by
              by_contra hnu
              exact hb_not (Ideal.mem_span_singleton.mpr ((hU.not_isUnit_iff_pi_dvd b.1).mp hnu))
            obtain ⟨u, hu⟩ := hb_unit
            have hdiv : (a.1 : K) / (b.1.1 : K) = (a * u.inv : R).1 := by
              change (a.1 : K) / (b.1.1 : K) = (a.1 : K) * (u.inv.1 : K)
              have hbK : (b.1.1 : K) ≠ 0 := by
                intro h0
                have : b.1 = 0 := Subtype.ext h0
                exact hb_not (this ▸ Ideal.zero_mem _)
              rw [div_eq_iff hbK, mul_assoc]
              have h1 : (u.inv.1 : K) * (b.1.1 : K) = 1 := by
                have huv : u.val.1 = b.1.1 := congr_arg Subtype.val hu
                have hmul : (u.inv.1 : K) * (u.val.1 : K) = 1 := congr_arg Subtype.val u.inv_val
                rwa [huv] at hmul
              rw [h1, mul_one]
            change (a.1 : K) / (b.1.1 : K) ∈ R
            rw [hdiv]
            exact (a * u.inv : R).2⟩
      map_one' := by apply Subtype.ext; funext ⟨hnone⟩; exact map_one _
      map_mul' := fun s t => by apply Subtype.ext; funext ⟨hnone⟩; exact map_mul _ s t
      map_zero' := by apply Subtype.ext; funext ⟨hnone⟩; exact map_zero _
      map_add' := fun s t => by apply Subtype.ext; funext ⟨hnone⟩; exact map_add _ s t }
  have hevalR_bij : ∀ V : TopologicalSpace.Opens (PrimeSpectrum.Top R),
      Function.Bijective (evalR V) := by
    intro V
    by_cases hbot : botPrime R ∈ V
    · constructor
      · intro s t hst
        apply evalBot_injective V hbot
        exact congr_arg (fun r => r.val ⟨(hnone_mem_iff V).mpr hbot⟩) hst
      · intro z
        let zK : K := z.val ⟨(hnone_mem_iff V).mpr hbot⟩
        by_cases hmV : H.hom ⟨some i, Or.inr rfl⟩ ∈ V
        · have hzR : zK ∈ R := z.2 ((hnone_mem_iff V).mpr hbot) i ((hsome_mem_iff V).mpr hmV)
          have h1V : V ≤ PrimeSpectrum.basicOpen (1 : R) := fun y _ => y.isPrime.one_notMem
          refine ⟨StructureSheaf.const (⟨zK, hzR⟩ : R) (1 : R) V h1V, ?_⟩
          apply Subtype.ext
          funext ⟨hnone⟩
          have hc := evalBot_const (R := R) (⟨zK, hzR⟩ : R) (1 : R) V hbot h1V
          exact hc.trans (div_one zK)
        · obtain ⟨a, b, hb, hzab⟩ := IsFractionRing.div_surjective (A := R) zK
          have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
          have hbV : V ≤ PrimeSpectrum.basicOpen b := by
            intro y hyV
            change b ∉ y.asIdeal
            rcases hU.prime_eq_bot_or_span y with hy | hy
            · rw [hy, Ideal.mem_bot]
              exact hb0
            · exfalso
              have hyEq : y = H.hom ⟨some i, Or.inr rfl⟩ :=
                PrimeSpectrum.ext (hy.trans hH_some.symm)
              exact hmV (hyEq ▸ hyV)
          refine ⟨StructureSheaf.const a b V hbV, ?_⟩
          apply Subtype.ext
          funext ⟨hnone⟩
          have hc := evalBot_const (R := R) a b V hbot hbV
          exact hc.trans hzab
    · have hVempty : ∀ x : PrimeSpectrum R, x ∉ V := fun x hx =>
        hbot (botPrime_mem_of_nonempty hx)
      have hnoneNot : (none : UCarrier) ∉ openOf V := fun h => hbot ((hnone_mem_iff V).mp h)
      constructor
      · intro s t _
        apply Subtype.ext
        funext ⟨x, hx⟩
        exact absurd hx (hVempty x)
      · intro z
        refine ⟨0, ?_⟩
        apply Subtype.ext
        funext ⟨hnone⟩
        exact absurd hnone hnoneNot
  let cIsoInv : (Spec.structureSheaf R).obj ≅
      (TopCat.Presheaf.pushforward CommRingCat H.hom).obj
        (ULRS.restrict (openAt i).isOpenEmbedding).presheaf :=
    NatIso.ofComponents
      (fun opV =>
        (RingEquiv.ofBijective (evalR (unop opV)) (hevalR_bij (unop opV))).toCommRingCatIso)
      (by
        intro opV opW fVW
        apply CommRingCat.hom_ext
        ext s
        apply Subtype.ext
        funext ⟨hnone⟩
        rfl)
  exact lrsIsoOfPresheafedSpaceIso (PresheafedSpace.isoOfComponents H cIsoInv.symm)

noncomputable def UScheme : Scheme.{0} :=
  Scheme.mk ULRS fun u =>
    match u with
    | none => ⟨⟨openAt (Sum.inr ()), Or.inl rfl⟩, CommRingCat.of (subringAt (Sum.inr ())),
        ⟨restrictOpenAtIsoSpec (Sum.inr ())⟩⟩
    | some i => ⟨⟨openAt i, Or.inr rfl⟩, CommRingCat.of (subringAt i),
        ⟨restrictOpenAtIsoSpec i⟩⟩

/-! Morphism `fMor : UScheme ⟶ Spec (CommRingCat.of A)`. -/

noncomputable def fBaseFun : UCarrier → PrimeSpectrum A
  | none => botPrime A
  | some (Sum.inl P) => P.1
  | some (Sum.inr ()) => originPrime

lemma fBaseFun_continuous : Continuous fBaseFun := by
  rw [continuous_def]
  intro S hS
  by_cases hE : S = ∅
  · subst hE
    exact Or.inl rfl
  · right
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hE
    change botPrime A ∈ S
    exact botPrime_mem_of_nonempty (V := ⟨S, hS⟩) hx

noncomputable def fBase : UTop ⟶ PrimeSpectrum.Top A :=
  TopCat.ofHom ⟨fBaseFun, fBaseFun_continuous⟩

lemma fBaseFun_injective : Function.Injective fBaseFun := by
  intro u₁ u₂ h
  cases u₁ with
  | none =>
    cases u₂ with
    | none => rfl
    | some i₂ =>
      cases i₂ with
      | inl P₂ =>
        exfalso
        obtain ⟨r, hr, hP⟩ := P₂.2
        have hbot : (⊥ : Ideal A) = Ideal.span {r} :=
          (congr_arg PrimeSpectrum.asIdeal h).trans hP
        have hr0 : r ∈ (⊥ : Ideal A) := hbot ▸ Ideal.subset_span (Set.mem_singleton r)
        exact hr.ne_zero (Ideal.mem_bot.mp hr0)
      | inr u =>
        cases u
        exfalso
        have hbot : (⊥ : Ideal A) = originIdeal := congr_arg PrimeSpectrum.asIdeal h
        have hx0 : xA ∈ (⊥ : Ideal A) := hbot ▸ (by simp [originIdeal, xA])
        have hxA0 : xA = 0 := Ideal.mem_bot.mp hx0
        have := congr_arg (MvPolynomial.eval (fun _ => (1 : ℚ))) hxA0
        simp [xA] at this
  | some i₁ =>
    cases u₂ with
    | none =>
      cases i₁ with
      | inl P₁ =>
        exfalso
        obtain ⟨r, hr, hP⟩ := P₁.2
        have hbot : (⊥ : Ideal A) = Ideal.span {r} :=
          (congr_arg PrimeSpectrum.asIdeal h.symm).trans hP
        have hr0 : r ∈ (⊥ : Ideal A) := hbot ▸ Ideal.subset_span (Set.mem_singleton r)
        exact hr.ne_zero (Ideal.mem_bot.mp hr0)
      | inr u =>
        cases u
        exfalso
        have hbot : (⊥ : Ideal A) = originIdeal := congr_arg PrimeSpectrum.asIdeal h.symm
        have hx0 : xA ∈ (⊥ : Ideal A) := hbot ▸ (by simp [originIdeal, xA])
        have hxA0 : xA = 0 := Ideal.mem_bot.mp hx0
        have := congr_arg (MvPolynomial.eval (fun _ => (1 : ℚ))) hxA0
        simp [xA] at this
    | some i₂ =>
      congr 1
      cases i₁ with
      | inl P₁ =>
        cases i₂ with
        | inl P₂ =>
          congr 1
          exact Subtype.ext h
        | inr u =>
          cases u
          exfalso
          obtain ⟨r, hr, hP⟩ := P₁.2
          exact originIdeal_ne_span_prime hr ((congr_arg PrimeSpectrum.asIdeal h.symm).trans hP)
      | inr u =>
        cases u
        cases i₂ with
        | inl P₂ =>
          exfalso
          obtain ⟨r, hr, hP⟩ := P₂.2
          exact originIdeal_ne_span_prime hr ((congr_arg PrimeSpectrum.asIdeal h).trans hP)
        | inr u₂ =>
          cases u₂
          rfl

noncomputable def closedPt (q : ℚ) : PrimeSpectrum A :=
  ⟨RingHom.ker (MvPolynomial.eval ![q, 0]), RingHom.ker_isPrime _⟩

lemma closedPt_not_mem_range {q : ℚ} (hq : q ≠ 0) :
    closedPt q ∉ Set.range fBaseFun := by
  rintro ⟨u, hu⟩
  cases u with
  | none =>
    have hbot : (⊥ : Ideal A) = (closedPt q).asIdeal := congr_arg PrimeSpectrum.asIdeal hu
    have hy : yA ∈ (closedPt q).asIdeal := by simp [closedPt, yA]
    have hy0 : yA = 0 := Ideal.mem_bot.mp (hbot ▸ hy)
    have := congr_arg (MvPolynomial.eval (fun _ => (1 : ℚ))) hy0
    simp [yA] at this
  | some i =>
    cases i with
    | inl P =>
      obtain ⟨r, hr, hP⟩ := P.2
      have heq : (closedPt q).asIdeal = Ideal.span {r} :=
        (congr_arg PrimeSpectrum.asIdeal hu.symm).trans hP
      have hry : r ∣ yA := Ideal.mem_span_singleton.mp (heq ▸ (by simp [closedPt, yA]))
      have hrx : r ∣ xA - MvPolynomial.C q :=
        Ideal.mem_span_singleton.mp (heq ▸ (by simp [closedPt, xA]))
      have hassoc : Associated r yA := prime_dvd_yA_associated hr hry
      have hyx : yA ∣ xA - MvPolynomial.C q := hassoc.dvd_iff_dvd_left.mp hrx
      obtain ⟨c, hc⟩ := hyx
      have h0 := congr_arg (MvPolynomial.eval ![0, 0]) hc
      simp [xA, yA] at h0
      exact hq h0
    | inr u =>
      cases u
      have heq : originIdeal = (closedPt q).asIdeal := congr_arg PrimeSpectrum.asIdeal hu
      have hx : xA ∈ (closedPt q).asIdeal := heq ▸ (by simp [originIdeal, xA])
      have hxq : MvPolynomial.eval ![q, 0] xA = 0 := hx
      simp [xA] at hxq
      exact hq hxq

lemma not_isLocallyClosed_range_fBaseFun : ¬ IsLocallyClosed (Set.range fBaseFun) := by
  rintro ⟨O, Z, hOopen, hZclosed, hrEq⟩
  have hZuniv : Z = Set.univ := by
    ext P
    simp only [Set.mem_univ, iff_true]
    by_contra hPZ
    have hbotZ : botPrime A ∈ Z := by
      have : botPrime A ∈ Set.range fBaseFun := ⟨none, rfl⟩
      rw [hrEq] at this
      exact this.2
    have hbotCompl : botPrime A ∈ Zᶜ :=
      botPrime_mem_of_nonempty (V := ⟨Zᶜ, hZclosed.isOpen_compl⟩) hPZ
    exact hbotCompl hbotZ
  have hRangeOpen : IsOpen (Set.range fBaseFun) := by
    rw [hrEq, hZuniv, Set.inter_univ]
    exact hOopen
  have horiginMem : originPrime ∈ Set.range fBaseFun := ⟨some (Sum.inr ()), rfl⟩
  obtain ⟨_, ⟨g, rfl⟩, horg, hgSub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hRangeOpen originPrime horiginMem
  have hg0 : MvPolynomial.eval 0 g ≠ 0 := (PrimeSpectrum.mem_basicOpen g originPrime).mp horg
  have hpg_eval_gen : ∀ (f : A) (q : ℚ),
      (MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0) f).eval q =
        MvPolynomial.eval ![q, 0] f := by
    intro f q
    induction f using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb =>
      rw [map_add, Polynomial.eval_add, map_add, ha, hb]
    | mul_X a i ha =>
      fin_cases i
      · rw [map_mul, Polynomial.eval_mul, map_mul, ha]
        simp
      · rw [map_mul, Polynomial.eval_mul, map_mul]
        simp
  let pg : Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0) g
  have hpg_eval : ∀ q : ℚ, pg.eval q = MvPolynomial.eval ![q, 0] g := hpg_eval_gen g
  have hpg_ne : pg ≠ 0 := by
    intro h0
    apply hg0
    have hzero : (0 : Fin 2 → ℚ) = ![0, 0] := by
      ext i; fin_cases i <;> rfl
    rw [hzero, ← hpg_eval 0, h0, Polynomial.eval_zero]
  have hexq : ∃ q : ℚ, q ≠ 0 ∧ pg.eval q ≠ 0 := by
    let bad : Finset ℚ := insert 0 pg.roots.toFinset
    obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset bad
    have hq0 : q ≠ 0 := fun h => hq (Finset.mem_insert.mpr (Or.inl h))
    have hqr : q ∉ pg.roots.toFinset := fun h => hq (Finset.mem_insert.mpr (Or.inr h))
    refine ⟨q, hq0, ?_⟩
    intro hev
    exact hqr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpg_ne).mpr hev))
  obtain ⟨q, hq0, hpgq⟩ := hexq
  have hmemBasic : closedPt q ∈ PrimeSpectrum.basicOpen g := by
    rw [PrimeSpectrum.mem_basicOpen]
    change MvPolynomial.eval ![q, 0] g ≠ 0
    rwa [← hpg_eval q]
  exact closedPt_not_mem_range hq0 (hgSub hmemBasic)

/-! Sheaf map `fC : (Spec.structureSheaf A).obj ⟶ pushforward fBase UPresheaf` (an iso!). -/

noncomputable def fApp (V : TopologicalSpace.Opens (PrimeSpectrum.Top A)) :
    (Spec.structureSheaf A).obj.obj (op V) →+*
      RingSection ((TopologicalSpace.Opens.map fBase).obj V) where
  toFun s :=
    ⟨fun hnone => evalBot V hnone.down s,
      fun hnone i hi => by
        cases i with
        | inl P =>
          have hPV : P.1 ∈ V := hi
          have hval := domainLocToK_val_eq_evalBot V hnone s ⟨P.1, hPV⟩
          exact ⟨s.val ⟨P.1, hPV⟩, hval⟩
        | inr u =>
          cases u
          have hoV : originPrime ∈ V := hi
          have hval := domainLocToK_val_eq_evalBot V hnone s ⟨originPrime, hoV⟩
          dsimp only
          rw [← hval]
          let locElem : Localization.AtPrime originIdeal := s.val ⟨originPrime, hoV⟩
          obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective originIdeal.primeCompl locElem
          have hval_eq : domainLocToK originIdeal locElem =
              algebraMap A K a / algebraMap A K b.1 := by
            rw [← hab, domainLocToK_mk']
          change domainLocToK originIdeal locElem ∈ R0
          rw [hval_eq]
          exact eval_zero_ne_zero_mem_R0 b.2⟩
  map_one' := by apply Subtype.ext; funext ⟨hnone⟩; exact map_one _
  map_mul' s t := by apply Subtype.ext; funext ⟨hnone⟩; exact map_mul _ s t
  map_zero' := by apply Subtype.ext; funext ⟨hnone⟩; exact map_zero _
  map_add' s t := by apply Subtype.ext; funext ⟨hnone⟩; exact map_add _ s t

lemma fApp_bijective (V : TopologicalSpace.Opens (PrimeSpectrum.Top A)) :
    Function.Bijective (fApp V) := by
  by_cases hbot : botPrime A ∈ V
  · constructor
    · intro s t hst
      apply evalBot_injective V hbot
      exact congr_arg (fun r => r.val ⟨hbot⟩) hst
    · intro z
      let zK : K := z.val ⟨hbot⟩
      have hloc : ∀ x ∈ V, ∃ (g : A) (a : A) (n : ℕ),
          x ∈ PrimeSpectrum.basicOpen g ∧ PrimeSpectrum.basicOpen g ≤ V ∧
          zK = algebraMap A K a / algebraMap A K (g ^ n) := by
        intro x hxV
        obtain ⟨_, ⟨g, rfl⟩, hxg, hgV⟩ :=
          PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp V.isOpen x hxV
        dsimp only at hxg hgV
        have hg0 : g ≠ 0 := by
          intro h0
          subst h0
          exact (PrimeSpectrum.mem_basicOpen (0 : A) x).mp hxg x.asIdeal.zero_mem
        have hhartogs : ∀ (r : A) (hr : Prime r), ¬ r ∣ g →
            letI : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
            zK ∈ Rp (Ideal.span {r}) := by
          intro r hr hrg
          let _ : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
          let P : Ht1Prime := ⟨⟨Ideal.span {r}, inferInstance⟩, ⟨r, hr, rfl⟩⟩
          have hPV : P.1 ∈ V := by
            apply hgV
            change P.1 ∈ PrimeSpectrum.basicOpen g
            rw [PrimeSpectrum.mem_basicOpen]
            intro hgP
            exact hrg (Ideal.mem_span_singleton.mp hgP)
          exact z.2 hbot (Sum.inl P) hPV
        obtain ⟨a, n, han⟩ := ufd_hartogs g hg0 zK hhartogs
        exact ⟨g, a, n, hxg, hgV, han⟩
      have hmemP : ∀ x : V,
          letI : x.1.asIdeal.IsPrime := x.1.isPrime
          ∃ t : Localization.AtPrime x.1.asIdeal, domainLocToK x.1.asIdeal t = zK := by
        intro x
        let _ : x.1.asIdeal.IsPrime := x.1.isPrime
        obtain ⟨g, a, n, hxg, _, han⟩ := hloc x.1 x.2
        have hgn : g ^ n ∈ x.1.asIdeal.primeCompl := by
          intro hmem
          exact (PrimeSpectrum.mem_basicOpen g x.1).mp hxg (x.1.isPrime.mem_of_pow_mem n hmem)
        refine ⟨IsLocalization.mk' (Localization.AtPrime x.1.asIdeal) a ⟨g ^ n, hgn⟩, ?_⟩
        rw [domainLocToK_mk', han]
      let secFun : ∀ x : V, StructureSheaf.Localizations A x.1 :=
        fun x =>
          letI : x.1.asIdeal.IsPrime := x.1.isPrime
          Classical.choose (hmemP x)
      have hsecFun : ∀ x : V,
          letI : x.1.asIdeal.IsPrime := x.1.isPrime
          domainLocToK x.1.asIdeal (secFun x) = zK :=
        fun x =>
          letI : x.1.asIdeal.IsPrime := x.1.isPrime
          Classical.choose_spec (hmemP x)
      have hsecPred : (StructureSheaf.isLocallyFraction A A).pred secFun := by
        intro x
        obtain ⟨g, a, n, hxg, hgV, han⟩ := hloc x.1 x.2
        refine ⟨PrimeSpectrum.basicOpen g, hxg, homOfLE hgV, a, g ^ n, fun y => ?_⟩
        have hgn : g ^ n ∉ y.1.asIdeal := by
          intro hmem
          exact (PrimeSpectrum.mem_basicOpen g y.1).mp y.2 (y.1.isPrime.mem_of_pow_mem n hmem)
        refine ⟨hgn, ?_⟩
        let _ : y.1.asIdeal.IsPrime := y.1.isPrime
        apply domainLocToK_injective y.1.asIdeal
        have hy_eq : domainLocToK y.1.asIdeal (secFun ⟨y.1, hgV y.2⟩) = zK :=
          hsecFun ⟨y.1, hgV y.2⟩
        rw [hy_eq, domainLocToK_localizedModule_mk, han]
      refine ⟨⟨secFun, hsecPred⟩, ?_⟩
      apply Subtype.ext
      funext ⟨hnone⟩
      exact hsecFun ⟨botPrime A, hnone⟩
  · have hVempty : ∀ x : PrimeSpectrum A, x ∉ V := fun x hx =>
      hbot (botPrime_mem_of_nonempty hx)
    constructor
    · intro s t _
      apply Subtype.ext
      funext ⟨x, hx⟩
      exact absurd hx (hVempty x)
    · intro z
      refine ⟨0, ?_⟩
      apply Subtype.ext
      funext ⟨hnone⟩
      exact absurd hnone hbot

noncomputable def fC :
    (Spec.structureSheaf A).obj ⟶
      (TopCat.Presheaf.pushforward CommRingCat fBase).obj UPresheaf where
  app opV := CommRingCat.ofHom (fApp (unop opV))
  naturality _ _ _ := by
    apply CommRingCat.hom_ext
    ext s
    apply Subtype.ext
    funext ⟨hnone⟩
    rfl

lemma isIso_fC : IsIso fC := by
  have hAppIso : ∀ opV, IsIso (fC.app opV) := by
    intro opV
    let e := (RingEquiv.ofBijective (fApp (unop opV)) (fApp_bijective (unop opV))).toCommRingCatIso
    change IsIso e.hom
    infer_instance
  exact NatIso.isIso_of_isIso_app fC

noncomputable def fPSHom :
    ULRS.toPresheafedSpace ⟶
      (Spec.toLocallyRingedSpace.obj (op (CommRingCat.of A))).toPresheafedSpace :=
  PresheafedSpace.Hom.mk fBase fC

lemma isLocalHom_fPSHom_stalkMap (u : UCarrier) :
    IsLocalHom (CommRingCat.Hom.hom (fPSHom.stalkMap u)) := by
  constructor
  intro r hr
  obtain ⟨V, hfuV, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (Spec.structureSheaf A).obj r
  have hbotV : botPrime A ∈ V := botPrime_mem_of_nonempty hfuV
  have hsm : (fPSHom.stalkMap u)
        (TopCat.Presheaf.germ (Spec.structureSheaf A).obj V (fBaseFun u) hfuV s) =
      UPresheaf.germ ((TopologicalSpace.Opens.map fBase).obj V) u hfuV (fApp V s) :=
    congr_arg (fun m => m s) (PresheafedSpace.stalkMap_germ fPSHom V u hfuV)
  have hrU : IsUnit
      (UPresheaf.germ ((TopologicalSpace.Opens.map fBase).obj V) u hfuV (fApp V s)) := by
    rw [← hsm]
    exact hr
  obtain ⟨W, hfuW, hWV, a, b, hsW⟩ := s.2 ⟨fBaseFun u, hfuV⟩
  have hbotW : botPrime A ∈ W := botPrime_mem_of_nonempty hfuW
  obtain ⟨hb_u, _⟩ := hsW ⟨fBaseFun u, hfuW⟩
  obtain ⟨hb_bot, hsW_bot⟩ := hsW ⟨botPrime A, hbotW⟩
  have hzeq : evalBot V hbotV s = algebraMap A K a / algebraMap A K b := by
    change domainLocToK (⊥ : Ideal A) (s.val ⟨botPrime A, hbotV⟩) = _
    have hsW_bot' : s.val ⟨botPrime A, hbotV⟩ = LocalizedModule.mk a ⟨b, hb_bot⟩ := hsW_bot
    rw [hsW_bot']
    exact domainLocToK_localizedModule_mk (⊥ : Ideal A) a ⟨b, hb_bot⟩
  have ha_not : a ∉ (fBaseFun u).asIdeal := by
    cases u with
    | none =>
      have huK : IsUnit (UStalkIsoBot.inv
          (UPresheaf.germ ((TopologicalSpace.Opens.map fBase).obj V) none hfuV (fApp V s))) :=
        hrU.map (CommRingCat.Hom.hom UStalkIsoBot.inv)
      have hvalK : UStalkIsoBot.inv
          (UPresheaf.germ ((TopologicalSpace.Opens.map fBase).obj V) none hfuV (fApp V s)) =
          evalBot V hbotV s :=
        UStalkIsoBot_inv_germ ((TopologicalSpace.Opens.map fBase).obj V) hfuV (fApp V s)
      rw [hvalK, hzeq] at huK
      intro ha0
      rw [fBaseFun, botPrime, Ideal.mem_bot] at ha0
      subst ha0
      simp at huK
    | some i =>
      have huR : IsUnit ((UStalkIsoAt i).inv
          (UPresheaf.germ ((TopologicalSpace.Opens.map fBase).obj V) (some i) hfuV (fApp V s))) :=
        hrU.map (CommRingCat.Hom.hom (UStalkIsoAt i).inv)
      have hvalR : ((UStalkIsoAt i).inv
          (UPresheaf.germ ((TopologicalSpace.Opens.map fBase).obj V) (some i) hfuV (fApp V s))).1 =
          evalBot V hbotV s :=
        UStalkIsoAt_inv_germ i ((TopologicalSpace.Opens.map fBase).obj V) hfuV (fApp V s)
      cases i with
      | inl P =>
        obtain ⟨uR, huR⟩ := huR
        have hz_eq : uR.val.1 = algebraMap A K a / algebraMap A K b := by
          rw [huR, hvalR, hzeq]
        have ha0 : a ≠ 0 := by
          intro h0
          subst h0
          have : uR.val.1 = 0 := by simp [hz_eq]
          have h1 := congr_arg Subtype.val uR.val_inv
          change uR.val.1 * uR.inv.1 = 1 at h1
          rw [this, zero_mul] at h1
          exact zero_ne_one h1
        have haK : algebraMap A K a ≠ 0 :=
          fun h => ha0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
        have hb0 : b ≠ 0 := fun h => hb_u (h ▸ P.1.asIdeal.zero_mem)
        have hbK : algebraMap A K b ≠ 0 :=
          fun h => hb0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
        have hinv_eq : uR.inv.1 = algebraMap A K b / algebraMap A K a := by
          have h1 := congr_arg Subtype.val uR.val_inv
          change uR.val.1 * uR.inv.1 = 1 at h1
          rw [hz_eq, div_mul_eq_mul_div, div_eq_one_iff_eq hbK] at h1
          rw [eq_div_iff haK, mul_comm]
          exact h1
        obtain ⟨c, d, hd, hcd⟩ := (mem_Rp_iff P.1.asIdeal _).mp (hinv_eq ▸ uR.inv.2)
        have hd0 : d ≠ 0 := fun h => hd (h ▸ P.1.asIdeal.zero_mem)
        have hdK : algebraMap A K d ≠ 0 :=
          fun h => hd0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
        have hcross : b * d = a * c := by
          apply IsFractionRing.injective A K
          rw [map_mul, map_mul]
          have h1 := (div_eq_div_iff haK hdK).mp hcd
          rw [mul_comm (algebraMap A K c)] at h1
          exact h1
        intro haP
        have hbdP : b * d ∈ P.1.asIdeal := hcross ▸ P.1.asIdeal.mul_mem_right c haP
        rcases P.1.isPrime.mem_or_mem hbdP with hbP | hdP
        · exact hb_u hbP
        · exact hd hdP
      | inr u =>
        cases u
        let z0 : R0 := (UStalkIsoAt (Sum.inr ())).inv
          (UPresheaf.germ ((TopologicalSpace.Opens.map fBase).obj V)
            (some (Sum.inr ())) hfuV (fApp V s))
        have huR0 : IsUnit z0 := huR
        rw [isUnit_R0_iff] at huR0
        have hconst_ne : PowerSeries.constantCoeff (phi a) ≠ 0 := by
          intro h0
          apply huR0
          have h1 : (⟨algebraMap A K b, algebraMap_mem_R0 b⟩ : R0) * z0 =
              ⟨algebraMap A K a, algebraMap_mem_R0 a⟩ := by
            apply Subtype.ext
            change algebraMap A K b * z0.1 = algebraMap A K a
            rw [hvalR, hzeq]
            have hb0 : b ≠ 0 := fun h => hb_u (h ▸ originIdeal.zero_mem)
            have hbK : algebraMap A K b ≠ 0 :=
              fun h => hb0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
            exact mul_div_cancel₀ _ hbK
          have h2 := congr_arg (PowerSeries.constantCoeff.comp toPSHom) h1
          simp only [RingHom.comp_apply, map_mul, toPSHom_algebraMap, h0] at h2
          have hb_const : PowerSeries.constantCoeff (phi b) ≠ 0 := by
            rw [constantCoeff_phi]
            intro hb0
            exact hb_u (RingHom.injective ratToL (hb0.trans (map_zero _).symm))
          exact (mul_eq_zero.mp h2).resolve_left hb_const
        intro haO
        apply hconst_ne
        rw [constantCoeff_phi]
        have : MvPolynomial.eval 0 a = 0 := haO
        rw [this, map_zero]
  let W' : TopologicalSpace.Opens (PrimeSpectrum.Top A) := W ⊓ PrimeSpectrum.basicOpen a
  have hfuW' : fBaseFun u ∈ W' := ⟨hfuW, (PrimeSpectrum.mem_basicOpen a (fBaseFun u)).mpr ha_not⟩
  have hW'V : W' ≤ V := inf_le_left.trans (leOfHom hWV)
  have haW' : W' ≤ PrimeSpectrum.basicOpen a := inf_le_right
  let invSec : (Spec.structureSheaf A).obj.obj (op W') := StructureSheaf.const b a W' haW'
  have hprod : ((Spec.structureSheaf A).obj.map (homOfLE hW'V).op s) * invSec = 1 := by
    have hbotW' : botPrime A ∈ W' := botPrime_mem_of_nonempty hfuW'
    apply evalBot_injective W' hbotW'
    rw [map_mul, map_one]
    have hres_eval : evalBot W' hbotW' ((Spec.structureSheaf A).obj.map (homOfLE hW'V).op s) =
        evalBot V hbotV s := rfl
    have hinv_eval : evalBot W' hbotW' invSec = algebraMap A K b / algebraMap A K a :=
      evalBot_const b a W' hbotW' haW'
    rw [hres_eval, hinv_eval, hzeq]
    have ha0 : a ≠ 0 := fun h => ha_not (h ▸ (fBaseFun u).asIdeal.zero_mem)
    have hb0 : b ≠ 0 := fun h => hb_u (h ▸ (fBaseFun u).asIdeal.zero_mem)
    have haK : algebraMap A K a ≠ 0 :=
      fun h => ha0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
    have hbK : algebraMap A K b ≠ 0 :=
      fun h => hb0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
    rw [div_mul_div_comm, mul_comm (algebraMap A K b), div_self (mul_ne_zero haK hbK)]
  have hgerm_res : TopCat.Presheaf.germ (Spec.structureSheaf A).obj W' (fBaseFun u) hfuW'
      ((Spec.structureSheaf A).obj.map (homOfLE hW'V).op s) =
      TopCat.Presheaf.germ (Spec.structureSheaf A).obj V (fBaseFun u) hfuV s :=
    congr_arg (fun m => m s)
      (TopCat.Presheaf.germ_res (Spec.structureSheaf A).obj (homOfLE hW'V) (fBaseFun u) hfuW')
  have hgprod : TopCat.Presheaf.germ (Spec.structureSheaf A).obj W' (fBaseFun u) hfuW'
        ((Spec.structureSheaf A).obj.map (homOfLE hW'V).op s) *
      TopCat.Presheaf.germ (Spec.structureSheaf A).obj W' (fBaseFun u) hfuW' invSec = 1 := by
    have h1 := congr_arg
      (TopCat.Presheaf.germ (Spec.structureSheaf A).obj W' (fBaseFun u) hfuW') hprod
    rw [map_mul, map_one] at h1
    exact h1
  refine ⟨⟨TopCat.Presheaf.germ (Spec.structureSheaf A).obj V (fBaseFun u) hfuV s,
      TopCat.Presheaf.germ (Spec.structureSheaf A).obj W' (fBaseFun u) hfuW' invSec, ?_, ?_⟩, rfl⟩
  · rw [← hgerm_res]
    exact hgprod
  · rw [← hgerm_res]
    exact (mul_comm _ _).trans hgprod

noncomputable def fMor : UScheme ⟶ Spec (CommRingCat.of A) :=
  Scheme.Hom.mk (LocallyRingedSpace.Hom.mk fPSHom isLocalHom_fPSHom_stalkMap)

/-! Morphisms `g1, g2 : Spec (CommRingCat.of L) ⟶ UScheme` witnessing `¬ Mono fMor`. -/

lemma primeSpectrum_field_eq_bot (x : PrimeSpectrum L) : x = botPrime L := by
  apply PrimeSpectrum.ext
  exact (Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top

lemma opens_specL_eq_top_of_mem {V : TopologicalSpace.Opens (PrimeSpectrum.Top L)}
    {x : PrimeSpectrum L} (hx : x ∈ V) : V = ⊤ := by
  apply TopologicalSpace.Opens.ext
  ext y
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  change y ∈ V
  rw [primeSpectrum_field_eq_bot y, ← primeSpectrum_field_eq_bot x]
  exact hx

noncomputable def specLBase : PrimeSpectrum.Top L ⟶ UTop :=
  TopCat.ofHom ⟨fun _ => some (Sum.inr ()), continuous_const⟩

noncomputable def specLApp (ψ : R0 →+* L) (W : TopologicalSpace.Opens UTop) :
    RingSection W →+*
      (Spec.structureSheaf L).obj.obj (op ((TopologicalSpace.Opens.map specLBase).obj W)) :=
  open Classical in
  if h : some (Sum.inr ()) ∈ W then
    { toFun := fun s =>
        (Spec.structureSheaf L).obj.map (homOfLE le_top).op
          ((StructureSheaf.globalSectionsIso L).hom
            (ψ ⟨s.val ⟨none_mem_of_mem_open h⟩,
                s.2 (none_mem_of_mem_open h) (Sum.inr ()) h⟩))
      map_one' := by
        change (Spec.structureSheaf L).obj.map (homOfLE le_top).op
          ((StructureSheaf.globalSectionsIso L).hom (ψ 1)) = 1
        rw [map_one, map_one, map_one]
      map_mul' := fun s t => by
        have hmul : (⟨(s * t).val ⟨none_mem_of_mem_open h⟩,
            (s * t).2 (none_mem_of_mem_open h) (Sum.inr ()) h⟩ : R0) =
          ⟨s.val ⟨none_mem_of_mem_open h⟩, s.2 (none_mem_of_mem_open h) (Sum.inr ()) h⟩ *
          ⟨t.val ⟨none_mem_of_mem_open h⟩, t.2 (none_mem_of_mem_open h) (Sum.inr ()) h⟩ := rfl
        rw [hmul, map_mul, map_mul, map_mul]
      map_zero' := by
        change (Spec.structureSheaf L).obj.map (homOfLE le_top).op
          ((StructureSheaf.globalSectionsIso L).hom (ψ 0)) = 0
        rw [map_zero, map_zero, map_zero]
      map_add' := fun s t => by
        have hadd : (⟨(s + t).val ⟨none_mem_of_mem_open h⟩,
            (s + t).2 (none_mem_of_mem_open h) (Sum.inr ()) h⟩ : R0) =
          ⟨s.val ⟨none_mem_of_mem_open h⟩, s.2 (none_mem_of_mem_open h) (Sum.inr ()) h⟩ +
          ⟨t.val ⟨none_mem_of_mem_open h⟩, t.2 (none_mem_of_mem_open h) (Sum.inr ()) h⟩ := rfl
        rw [hadd, map_add, map_add, map_add] }
  else
    { toFun := fun _ => 0
      map_one' := by
        apply Subtype.ext
        funext ⟨x, hx⟩
        exact absurd hx h
      map_mul' := fun _ _ => (mul_zero 0).symm
      map_zero' := rfl
      map_add' := fun _ _ => (add_zero 0).symm }

lemma specLApp_of_mem (ψ : R0 →+* L) (W : TopologicalSpace.Opens UTop)
    (h : some (Sum.inr ()) ∈ W) (s : RingSection W) :
    specLApp ψ W s =
      (Spec.structureSheaf L).obj.map (homOfLE le_top).op
        ((StructureSheaf.globalSectionsIso L).hom
          (ψ ⟨s.val ⟨none_mem_of_mem_open h⟩,
              s.2 (none_mem_of_mem_open h) (Sum.inr ()) h⟩)) := by
  classical
  simp only [specLApp, dif_pos h]
  rfl

noncomputable def specLC (ψ : R0 →+* L) :
    UPresheaf ⟶
      (TopCat.Presheaf.pushforward CommRingCat specLBase).obj (Spec.structureSheaf L).obj where
  app opW := CommRingCat.ofHom (specLApp ψ (unop opW))
  naturality opW₁ opW₂ fW := by
    apply CommRingCat.hom_ext
    ext s
    change specLApp ψ (unop opW₂) (ringSectionRes (leOfHom fW.unop) s) =
      (Spec.structureSheaf L).obj.map
        ((TopologicalSpace.Opens.map specLBase).map fW.unop).op
        (specLApp ψ (unop opW₁) s)
    by_cases h2 : some (Sum.inr ()) ∈ unop opW₂
    · have h1 : some (Sum.inr ()) ∈ unop opW₁ := (leOfHom fW.unop) h2
      have hL := specLApp_of_mem ψ (unop opW₂) h2 (ringSectionRes (leOfHom fW.unop) s)
      have hR := congr_arg
        ((Spec.structureSheaf L).obj.map ((TopologicalSpace.Opens.map specLBase).map fW.unop).op)
        (specLApp_of_mem ψ (unop opW₁) h1 s)
      have hcomp : (Spec.structureSheaf L).obj.map (homOfLE le_top).op ≫
          (Spec.structureSheaf L).obj.map
            ((TopologicalSpace.Opens.map specLBase).map fW.unop).op =
          (Spec.structureSheaf L).obj.map (homOfLE le_top).op :=
        (Functor.map_comp (Spec.structureSheaf L).obj _ _).symm
      let v : (Spec.structureSheaf L).obj.obj (op ⊤) :=
        (StructureSheaf.globalSectionsIso L).hom
          (ψ ⟨s.val ⟨none_mem_of_mem_open h1⟩,
              s.2 (none_mem_of_mem_open h1) (Sum.inr ()) h1⟩)
      have hmid : (Spec.structureSheaf L).obj.map (homOfLE le_top).op v =
          (Spec.structureSheaf L).obj.map ((TopologicalSpace.Opens.map specLBase).map fW.unop).op
            ((Spec.structureSheaf L).obj.map (homOfLE le_top).op v) :=
        (congr_arg (fun m => m v) hcomp).symm
      exact hL.trans (hmid.trans hR.symm)
    · apply Subtype.ext
      funext ⟨x, hx⟩
      exact absurd hx h2

noncomputable def specLPS (ψ : R0 →+* L) :
    (Spec.toLocallyRingedSpace.obj (op (CommRingCat.of L))).toPresheafedSpace ⟶
      ULRS.toPresheafedSpace :=
  PresheafedSpace.Hom.mk specLBase (specLC ψ)

lemma isLocalHom_specLPS_stalkMap (ψ : R0 →+* L) (hψ : IsLocalHom ψ) (x : PrimeSpectrum L) :
    IsLocalHom (CommRingCat.Hom.hom ((specLPS ψ).stalkMap x)) := by
  constructor
  intro r hr
  obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq UPresheaf r
  have hWmem : some (Sum.inr ()) ∈ W := hW
  have hWpre : x ∈ (TopologicalSpace.Opens.map specLBase).obj W := hW
  have hsm : ((specLPS ψ).stalkMap x) (UPresheaf.germ W (some (Sum.inr ())) hWmem s) =
      TopCat.Presheaf.germ (Spec.structureSheaf L).obj
        ((TopologicalSpace.Opens.map specLBase).obj W) x hWpre (specLApp ψ W s) :=
    congr_arg (fun m => m s) (PresheafedSpace.stalkMap_germ (specLPS ψ) W x hW)
  have hrL : IsUnit
      (TopCat.Presheaf.germ (Spec.structureSheaf L).obj
        ((TopologicalSpace.Opens.map specLBase).obj W) x hWpre (specLApp ψ W s)) := by
    rw [← hsm]
    exact hr
  have hminL : ∀ V : TopologicalSpace.Opens (PrimeSpectrum.Top L), x ∈ V → ⊤ ≤ V := by
    intro V hV
    rw [opens_specL_eq_top_of_mem hV]
  let stalkIsoL : CommRingCat.of L ≅ TopCat.Presheaf.stalk (Spec.structureSheaf L).obj x :=
    StructureSheaf.globalSectionsIso L ≪≫
      germIsoOfMinOpen (Spec.structureSheaf L).obj x ⊤ trivial hminL
  have huL : IsUnit (stalkIsoL.inv
      (TopCat.Presheaf.germ (Spec.structureSheaf L).obj
        ((TopologicalSpace.Opens.map specLBase).obj W) x hWpre (specLApp ψ W s))) :=
    hrL.map (CommRingCat.Hom.hom stalkIsoL.inv)
  have hvalL : stalkIsoL.inv
      (TopCat.Presheaf.germ (Spec.structureSheaf L).obj
        ((TopologicalSpace.Opens.map specLBase).obj W) x hWpre (specLApp ψ W s)) =
      ψ ⟨s.val ⟨none_mem_of_mem_open hWmem⟩,
          s.2 (none_mem_of_mem_open hWmem) (Sum.inr ()) hWmem⟩ := by
    change (StructureSheaf.globalSectionsIso L).inv
      ((germIsoOfMinOpen (Spec.structureSheaf L).obj x ⊤ trivial hminL).inv
        (TopCat.Presheaf.germ (Spec.structureSheaf L).obj
          ((TopologicalSpace.Opens.map specLBase).obj W) x hWpre (specLApp ψ W s))) = _
    have hstep : (germIsoOfMinOpen (Spec.structureSheaf L).obj x ⊤ trivial hminL).inv
        (TopCat.Presheaf.germ (Spec.structureSheaf L).obj
          ((TopologicalSpace.Opens.map specLBase).obj W) x hWpre (specLApp ψ W s)) =
        (Spec.structureSheaf L).obj.map (homOfLE (hminL _ hWpre)).op (specLApp ψ W s) :=
      congr_arg (fun m => m (specLApp ψ W s))
        (germ_comp_germIsoOfMinOpen_inv (Spec.structureSheaf L).obj x ⊤ trivial hminL
          ((TopologicalSpace.Opens.map specLBase).obj W) hWpre)
    rw [hstep, specLApp_of_mem ψ W hWmem s]
    have hmap_id : (Spec.structureSheaf L).obj.map (homOfLE le_top).op ≫
        (Spec.structureSheaf L).obj.map (homOfLE (hminL _ hWpre)).op =
        𝟙 ((Spec.structureSheaf L).obj.obj (op ⊤)) :=
      (Functor.map_comp (Spec.structureSheaf L).obj (homOfLE le_top).op
        (homOfLE (hminL _ hWpre)).op).symm.trans ((Spec.structureSheaf L).obj.map_id (op ⊤))
    let x0 : L := ψ ⟨s.val ⟨none_mem_of_mem_open hWmem⟩,
      s.2 (none_mem_of_mem_open hWmem) (Sum.inr ()) hWmem⟩
    let vL : (Spec.structureSheaf L).obj.obj (op ⊤) :=
      (StructureSheaf.globalSectionsIso L).hom x0
    have hstep2 : (Spec.structureSheaf L).obj.map (homOfLE (hminL _ hWpre)).op
        ((Spec.structureSheaf L).obj.map (homOfLE le_top).op vL) = vL :=
      congr_arg (fun m => m vL) hmap_id
    have hhi : (StructureSheaf.globalSectionsIso L).inv vL = x0 :=
      congr_arg (fun m => m x0) (StructureSheaf.globalSectionsIso L).hom_inv_id
    exact (congr_arg (StructureSheaf.globalSectionsIso L).inv hstep2).trans hhi
  rw [hvalL] at huL
  have huR0 : IsUnit (⟨s.val ⟨none_mem_of_mem_open hWmem⟩,
      s.2 (none_mem_of_mem_open hWmem) (Sum.inr ()) hWmem⟩ : R0) :=
    hψ.map_nonunit _ huL
  have huStalk : IsUnit ((UStalkIsoAt (Sum.inr ())).hom
      ⟨s.val ⟨none_mem_of_mem_open hWmem⟩,
        s.2 (none_mem_of_mem_open hWmem) (Sum.inr ()) hWmem⟩) :=
    huR0.map (CommRingCat.Hom.hom (UStalkIsoAt (Sum.inr ())).hom)
  have hEqGerm : (UStalkIsoAt (Sum.inr ())).hom
      ⟨s.val ⟨none_mem_of_mem_open hWmem⟩,
        s.2 (none_mem_of_mem_open hWmem) (Sum.inr ()) hWmem⟩ =
      UPresheaf.germ W (some (Sum.inr ())) hWmem s := by
    have hres := congr_arg (fun m => m s)
      (UPresheaf.germ_res (homOfLE (openAt_le hWmem)) (some (Sum.inr ())) (Or.inr rfl))
    dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hres
    rw [← hres]
    rfl
  rwa [hEqGerm] at huStalk

noncomputable def mkSpecLMor (ψ : R0 →+* L) (hψ : IsLocalHom ψ) :
    Spec (CommRingCat.of L) ⟶ UScheme :=
  Scheme.Hom.mk (LocallyRingedSpace.Hom.mk (specLPS ψ) (isLocalHom_specLPS_stalkMap ψ hψ))

noncomputable def g1 : Spec (CommRingCat.of L) ⟶ UScheme :=
  mkSpecLMor psi1 isLocalHom_psi1

noncomputable def g2 : Spec (CommRingCat.of L) ⟶ UScheme :=
  mkSpecLMor psi2 isLocalHom_psi2

lemma fC_comp_specLC_eq :
    fC ≫ (TopCat.Presheaf.pushforward CommRingCat fBase).map (specLC psi1) =
      fC ≫ (TopCat.Presheaf.pushforward CommRingCat fBase).map (specLC psi2) := by
  apply NatTrans.ext
  funext opV
  cases opV with
  | op V =>
    apply CommRingCat.hom_ext
    ext s
    change specLApp psi1 ((TopologicalSpace.Opens.map fBase).obj V) (fApp V s) =
      specLApp psi2 ((TopologicalSpace.Opens.map fBase).obj V) (fApp V s)
    by_cases hoV : originPrime ∈ V
    · have hbotV : botPrime A ∈ V := botPrime_mem_of_nonempty hoV
      have hpre : some (Sum.inr ()) ∈ (TopologicalSpace.Opens.map fBase).obj V := hoV
      rw [specLApp_of_mem psi1 _ hpre (fApp V s), specLApp_of_mem psi2 _ hpre (fApp V s)]
      congr 2
      have hval := domainLocToK_val_eq_evalBot V hbotV s ⟨originPrime, hoV⟩
      let locElem : Localization.AtPrime originIdeal := s.val ⟨originPrime, hoV⟩
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective originIdeal.primeCompl locElem
      have hz_div : evalBot V hbotV s = algebraMap A K a / algebraMap A K b.1 := by
        have h1 : domainLocToK originIdeal locElem = evalBot V hbotV s := hval
        rw [← h1, ← hab, domainLocToK_mk']
      have hmulR0 : (⟨evalBot V hbotV s, (fApp V s).2 hbotV (Sum.inr ()) hoV⟩ : R0) *
          ⟨algebraMap A K b.1, algebraMap_mem_R0 b.1⟩ =
          ⟨algebraMap A K a, algebraMap_mem_R0 a⟩ := by
        apply Subtype.ext
        change evalBot V hbotV s * algebraMap A K b.1 = algebraMap A K a
        have hb0 : b.1 ≠ 0 := fun h => b.2 (h ▸ originIdeal.zero_mem)
        have hbK : algebraMap A K b.1 ≠ 0 :=
          fun h => hb0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
        rw [hz_div, div_mul_cancel₀ _ hbK]
      have hp1 := congr_arg psi1 hmulR0
      have hp2 := congr_arg psi2 hmulR0
      rw [map_mul] at hp1 hp2
      rw [← psi1_eq_psi2_on_A b.1, ← psi1_eq_psi2_on_A a] at hp2
      have hbL : psi1 ⟨algebraMap A K b.1, algebraMap_mem_R0 b.1⟩ ≠ 0 := by
        simp only [psi1, RingHom.comp_apply, toPSHom_algebraMap, constantCoeff_phi]
        intro h0
        exact b.2 (RingHom.injective ratToL (h0.trans (map_zero ratToL).symm))
      exact mul_right_cancel₀ hbL (hp1.trans hp2.symm)
    · apply Subtype.ext
      funext ⟨x, hx⟩
      exact absurd hx hoV

lemma g1_comp_fMor_eq_g2_comp_fMor : g1 ≫ fMor = g2 ≫ fMor := by
  apply Scheme.Hom.ext'
  apply lrs_hom_eq_of_ps_eq
  change specLPS psi1 ≫ fPSHom = specLPS psi2 ≫ fPSHom
  exact congr_arg
    (@PresheafedSpace.Hom.mk CommRingCat.{0} _
      (Spec.toLocallyRingedSpace.obj (op (CommRingCat.of L))).toPresheafedSpace
      (Spec.toLocallyRingedSpace.obj (op (CommRingCat.of A))).toPresheafedSpace
      (specLBase ≫ fBase))
    fC_comp_specLC_eq

lemma g1_ne_g2 : g1 ≠ g2 := by
  intro heq
  let W0 : UScheme.Opens := openAt (Sum.inr ())
  have hmem : some (Sum.inr ()) ∈ W0 := Or.inr rfl
  let sec : RingSection W0 := (ringSectionAtEquiv (Sum.inr ())).symm xDivY
  have htop1 : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ g1 ⁻¹ᵁ W0 := fun _ _ => hmem
  have htop2 : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ g2 ⁻¹ᵁ W0 := fun _ _ => hmem
  have happ : g1.appLE W0 ⊤ htop1 sec = g2.appLE W0 ⊤ htop2 sec := by
    have hgen : ∀ (m₁ m₂ : Spec (CommRingCat.of L) ⟶ UScheme)
        (h1 : ⊤ ≤ m₁ ⁻¹ᵁ W0) (h2 : ⊤ ≤ m₂ ⁻¹ᵁ W0),
        m₁ = m₂ → m₁.appLE W0 ⊤ h1 sec = m₂.appLE W0 ⊤ h2 sec := by
      rintro m _ _ _ rfl
      rfl
    exact hgen g1 g2 htop1 htop2 heq
  have hL1 : (StructureSheaf.globalSectionsIso L).inv (g1.appLE W0 ⊤ htop1 sec) = sqrtTwo := by
    change (StructureSheaf.globalSectionsIso L).inv
      ((Spec.structureSheaf L).obj.map (homOfLE htop1).op (specLApp psi1 W0 sec)) = _
    rw [specLApp_of_mem psi1 W0 hmem sec]
    have hsec : (⟨sec.val ⟨none_mem_of_mem_open hmem⟩,
        sec.2 (none_mem_of_mem_open hmem) (Sum.inr ()) hmem⟩ : R0) = xDivY := rfl
    rw [hsec]
    have hid : (Spec.structureSheaf L).obj.map (homOfLE le_top).op ≫
        (Spec.structureSheaf L).obj.map (homOfLE htop1).op =
        𝟙 ((Spec.structureSheaf L).obj.obj (op ⊤)) :=
      (Functor.map_comp (Spec.structureSheaf L).obj (homOfLE le_top).op
        (homOfLE htop1).op).symm.trans ((Spec.structureSheaf L).obj.map_id (op ⊤))
    have hstep : ((Spec.structureSheaf L).obj.map (homOfLE htop1).op)
        (((Spec.structureSheaf L).obj.map (homOfLE le_top).op)
          ((StructureSheaf.globalSectionsIso L).hom (psi1 xDivY))) =
        (StructureSheaf.globalSectionsIso L).hom (psi1 xDivY) :=
      congr_arg (fun m => m ((StructureSheaf.globalSectionsIso L).hom (psi1 xDivY))) hid
    have hhi : (StructureSheaf.globalSectionsIso L).inv
        ((StructureSheaf.globalSectionsIso L).hom (psi1 xDivY)) = psi1 xDivY :=
      congr_arg (fun m => m (psi1 xDivY)) (StructureSheaf.globalSectionsIso L).hom_inv_id
    exact (congr_arg (StructureSheaf.globalSectionsIso L).inv hstep).trans (hhi.trans psi1_xDivY)
  have hL2 : (StructureSheaf.globalSectionsIso L).inv (g2.appLE W0 ⊤ htop2 sec) = -sqrtTwo := by
    change (StructureSheaf.globalSectionsIso L).inv
      ((Spec.structureSheaf L).obj.map (homOfLE htop2).op (specLApp psi2 W0 sec)) = _
    rw [specLApp_of_mem psi2 W0 hmem sec]
    have hsec : (⟨sec.val ⟨none_mem_of_mem_open hmem⟩,
        sec.2 (none_mem_of_mem_open hmem) (Sum.inr ()) hmem⟩ : R0) = xDivY := rfl
    rw [hsec]
    have hid : (Spec.structureSheaf L).obj.map (homOfLE le_top).op ≫
        (Spec.structureSheaf L).obj.map (homOfLE htop2).op =
        𝟙 ((Spec.structureSheaf L).obj.obj (op ⊤)) :=
      (Functor.map_comp (Spec.structureSheaf L).obj (homOfLE le_top).op
        (homOfLE htop2).op).symm.trans ((Spec.structureSheaf L).obj.map_id (op ⊤))
    have hstep : ((Spec.structureSheaf L).obj.map (homOfLE htop2).op)
        (((Spec.structureSheaf L).obj.map (homOfLE le_top).op)
          ((StructureSheaf.globalSectionsIso L).hom (psi2 xDivY))) =
        (StructureSheaf.globalSectionsIso L).hom (psi2 xDivY) :=
      congr_arg (fun m => m ((StructureSheaf.globalSectionsIso L).hom (psi2 xDivY))) hid
    have hhi : (StructureSheaf.globalSectionsIso L).inv
        ((StructureSheaf.globalSectionsIso L).hom (psi2 xDivY)) = psi2 xDivY :=
      congr_arg (fun m => m (psi2 xDivY)) (StructureSheaf.globalSectionsIso L).hom_inv_id
    exact (congr_arg (StructureSheaf.globalSectionsIso L).inv hstep).trans (hhi.trans psi2_xDivY)
  rw [happ] at hL1
  exact sqrtTwo_ne_neg (hL1.symm.trans hL2)

lemma not_mono_fMor : ¬ Mono fMor := by
  intro hmono
  exact g1_ne_g2 (cancel_mono fMor |>.mp g1_comp_fMor_eq_g2_comp_fMor)

lemma fMor_app_surjective (V : (Spec (CommRingCat.of A)).Opens) :
    Function.Surjective (fMor.app V) :=
  (fApp_bijective V).2

lemma fMor_stalk_surjective (x : Spec (CommRingCat.of A)) :
    Function.Surjective
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map fMor.toLRSHom.c) := by
  have : IsIso fMor.toLRSHom.c := isIso_fC
  have : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map fMor.toLRSHom.c) :=
    inferInstance
  intro y
  refine ⟨inv ((TopCat.Presheaf.stalkFunctor CommRingCat x).map fMor.toLRSHom.c) y, ?_⟩
  have h := congr_arg (fun m => m y)
    (IsIso.inv_hom_id ((TopCat.Presheaf.stalkFunctor CommRingCat x).map fMor.toLRSHom.c))
  exact h

end SchemeConstruction

theorem main_proof :
    (∃ (X U : Scheme.{0}) (f : U ⟶ X),
      Function.Injective f ∧
      ¬ IsLocallyClosed (Set.range f) ∧
      (∀ V : X.Opens, Function.Surjective (f.app V)) ∧
      (∀ x : X, Function.Surjective
        ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.toLRSHom.c)) ∧
      ¬ Mono f) ∧
    (∀ (X U : Scheme.{0}) (f : U ⟶ X),
      Topology.IsEmbedding f →
      (∀ x : X, Function.Surjective
        ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.toLRSHom.c)) →
      Mono f) :=
  ⟨⟨Spec (CommRingCat.of A), UScheme, fMor, fBaseFun_injective,
      not_isLocallyClosed_range_fBaseFun, fMor_app_surjective,
      fMor_stalk_surjective, not_mono_fMor⟩,
    mono_of_isEmbedding_of_stalk_surjective⟩

end MO331989

theorem OMA.solution : type_of% @OMA.S_mo_331989.main := MO331989.main_proof
