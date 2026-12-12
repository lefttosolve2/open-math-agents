import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace BealLayers

/-- A common scale lifts the three entries to the three marked powers. -/
def RayScale (U V W i j r D : ℕ) : Prop :=
  ∃ a b c : ℕ, a^i=D*U ∧ b^j=D*V ∧ c^r=D*W

private theorem crt_shift {i M : ℕ} (hi : 0 < i) :
    ∃ e : ℕ, M ∣ e ∧ i ∣ (e+i.gcd M) := by
  let g := i.gcd M
  have gd : g ∣ i := Nat.gcd_dvd_left _ _
  have gl : g ≤ i := Nat.le_of_dvd hi gd
  have compat : i-g ≡ 0 [MOD i.gcd M] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub gd (dvd_refl g))
  obtain ⟨e,he,hm⟩ := Nat.chineseRemainder' compat
  refine ⟨e,Nat.modEq_zero_iff_dvd.mp hm, Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact (he.add_right g).trans (by rw [Nat.sub_add_cancel gl]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl i))

private theorem root_of_column {A B C e f g s i : ℕ}
    (a : i ∣ e+s) (b : i ∣ f) (c : i ∣ g) :
    ∃ z : ℕ, z^i=(A^e*B^f*C^g)*A^s := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  obtain ⟨r,hr⟩ := c
  refine ⟨A^p*B^q*C^r,?_⟩
  calc
    _ = A^(e+s)*B^f*C^g := by simp only [mul_pow,←pow_mul,hp,hq,hr]; ac_rfl
    _ = _ := by rw [pow_add]; ac_rfl

/-- For arbitrary exponents the only marks required to produce some
integral lift are the overlaps with the other two exponents. -/
theorem scale_of_overlap_marks {U V W i j r : ℕ}
    (hU : 0<U) (hV : 0<V) (hW : 0<W) (hi : 0 < i) (hj : 0 < j) (hr : 0 < r)
    (mu : ∃ a : ℕ, U=a^(i.gcd (j.lcm r)))
    (mv : ∃ b : ℕ, V=b^(j.gcd (i.lcm r)))
    (mw : ∃ c : ℕ, W=c^(r.gcd (i.lcm j))) :
    ∃ D : ℕ, 0<D ∧ RayScale U V W i j r D := by
  obtain ⟨a,rfl⟩ := mu
  obtain ⟨b,rfl⟩ := mv
  obtain ⟨c,rfl⟩ := mw
  obtain ⟨ea,ha,hai⟩ := crt_shift (M:=j.lcm r) hi
  obtain ⟨eb,hb,hbj⟩ := crt_shift (M:=i.lcm r) hj
  obtain ⟨ec,hc,hcr⟩ := crt_shift (M:=i.lcm j) hr
  have posbase {m n : ℕ} (hn : 0<n) (hp : 0 < m^n) : 0 < m := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h,hn.ne'] at hp
  have := posbase (Nat.gcd_pos_of_pos_left _ hi) hU
  have := posbase (Nat.gcd_pos_of_pos_left _ hj) hV
  have := posbase (Nat.gcd_pos_of_pos_left _ hr) hW
  refine ⟨a^ea*b^eb*c^ec,by positivity,?_⟩
  obtain ⟨x,hx⟩ := root_of_column (A:=a) (B:=b) (C:=c) hai
    ((Nat.dvd_lcm_left i r).trans hb) ((Nat.dvd_lcm_left i j).trans hc)
  obtain ⟨y,hy⟩ := root_of_column (A:=b) (B:=a) (C:=c) hbj
    ((Nat.dvd_lcm_left j r).trans ha) ((Nat.dvd_lcm_right i j).trans hc)
  obtain ⟨z,hz⟩ := root_of_column (A:=c) (B:=a) (C:=b) hcr
    ((Nat.dvd_lcm_right j r).trans ha) ((Nat.dvd_lcm_right i r).trans hb)
  exact ⟨x,y,z,hx,by rw [hy]; ac_rfl,by rw [hz]; ac_rfl⟩

private theorem coprime_lcm {i j r : ℕ} (ij : i.Coprime j) (ir : i.Coprime r) :
    i.Coprime (j.lcm r) := (ij.mul_right ir).coprime_dvd_right (Nat.lcm_dvd_mul _ _)

/-- Every positive rational ratio U/(U+V) occurs in an actual positive
integer power-sum equation at every pairwise coprime signature. The
construction allows a common divisor of the three powered terms. -/
theorem every_ratio_has_integral_lift {U V i j r : ℕ} (hu : 0<U) (hv : 0<V)
    (hi : 0 < i) (hj : 0 < j) (hr : 0 < r) (ij : i.Coprime j) (ir : i.Coprime r)
    (jr : j.Coprime r) :
    ∃ a b c D : ℕ, 0<D ∧ 0<a ∧ 0<b ∧ 0<c ∧ a^i=D*U ∧ b^j=D*V ∧
      c^r=D*(U+V) ∧ a^i+b^j=c^r ∧ ((a^i:ℕ):ℚ)/(c^r:ℕ)=(U:ℚ)/(U+V) := by
  obtain ⟨D,hD,a,b,c,ha,hb,hc⟩ := scale_of_overlap_marks hu hv (add_pos hu hv) hi hj hr
    ⟨U,by rw [(coprime_lcm ij ir).gcd_eq_one,pow_one]⟩
    ⟨V,by rw [(coprime_lcm ij.symm jr).gcd_eq_one,pow_one]⟩
    ⟨U+V,by rw [(coprime_lcm ir.symm jr.symm).gcd_eq_one,pow_one]⟩
  have posbase {m k t : ℕ} (hp : 0<t) (hk : 0<k) (eq : m^k=D*t) : 0 < m := by
    by_contra! h
    have bad := Nat.mul_pos hD hp
    simp [Nat.eq_zero_of_le_zero h,hk.ne'] at eq
    omega
  refine ⟨a,b,c,D,hD,posbase hu hi ha,posbase hv hj hb,posbase (add_pos hu hv) hr hc,
    ha,hb,hc,by rw [ha,hb,hc,Nat.mul_add],?_⟩
  rw [ha,hc]
  push_cast
  field_simp

/-- On a reduced ray, primitivity of any integral lift is precisely the
arithmetic condition that the common scale is one. -/
theorem primitive_lift_iff_unit_scale {U V D a b i j : ℕ}
    (h : U.Coprime V) (hi : 0 < i) (hj : 0 < j)
    (ax : a^i=D*U) (by' : b^j=D*V) : a.Coprime b ↔ D=1 := by
  rw [←Nat.coprime_pow_left_iff hi,←Nat.coprime_pow_right_iff hj,ax,by']
  change (D*U).gcd (D*V)=1 ↔ _
  rw [Nat.gcd_mul_left,h.gcd_eq_one,mul_one]

/-- Prime-by-prime test on a single entry of a common lift. -/
private theorem scale_valuation {D U a i : ℕ} (hd : 0<D) (hu : 0<U)
    (ha : a^i=D*U) (p : ℕ) : i ∣ D.factorization p + U.factorization p := by
  have e := congrArg (fun n : ℕ => n.factorization p) ha
  simp only [Nat.factorization_pow,Nat.factorization_mul hd.ne' hu.ne',
    Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul] at e
  exact ⟨a.factorization p,e.symm⟩

private theorem power_from_prime_marks {U k : ℕ} (hu : 0<U)
    (h : ∀ p ∈ U.primeFactors, k ∣ U.factorization p) :
    ∃ a : ℕ, U=a^k := by
  refine ⟨∏ p ∈ U.primeFactors, p ^ (U.factorization p / k),?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hu.ne']
  exact Finset.prod_congr rfl (fun p hp => by rw [←pow_mul,Nat.div_mul_cancel (h p hp)])

private theorem overlap_mark_of_scale {U V W D a b c i j r : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hd : 0<D)
    (uv : U.Coprime V) (uw : U.Coprime W)
    (ha : a^i=D*U) (hb : b^j=D*V) (hc : c^r=D*W) :
    ∃ x : ℕ, U=x^(i.gcd (j.lcm r)) := by
  apply power_from_prime_marks hu
  intro p hp
  obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp hp
  have vb := scale_valuation hd hv hb p
  have wc := scale_valuation hd hw hc p
  rw [Nat.factorization_eq_zero_of_not_dvd (pp.coprime_iff_not_dvd.mp (uv.coprime_dvd_left pu)),add_zero] at vb
  rw [Nat.factorization_eq_zero_of_not_dvd (pp.coprime_iff_not_dvd.mp (uw.coprime_dvd_left pu)),add_zero] at wc
  exact (Nat.dvd_add_iff_right ((Nat.gcd_dvd_right i _).trans (Nat.lcm_dvd vb wc))).mpr
    ((Nat.gcd_dvd_left i _).trans (scale_valuation hd hu ha p))

/-- On any reduced ray, the overlap powers are both necessary and sufficient.
This includes repeated exponents. -/
theorem integral_scale_iff_overlap_marks {U V W i j r : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hi : 0 < i) (hj : 0 < j) (hr : 0 < r)
    (uv : U.Coprime V) (uw : U.Coprime W) (vw : V.Coprime W) :
    (∃ D : ℕ, 0<D ∧ RayScale U V W i j r D) ↔
      (∃ a : ℕ, U=a^(i.gcd (j.lcm r))) ∧ (∃ b : ℕ, V=b^(j.gcd (i.lcm r))) ∧
      (∃ c : ℕ, W=c^(r.gcd (i.lcm j))) := by
  constructor
  · rintro ⟨D,hd,a,b,c,ha,hb,hc⟩
    exact ⟨overlap_mark_of_scale hu hv hw hd uv uw ha hb hc,
      overlap_mark_of_scale hv hu hw hd uv.symm vw hb ha hc,
      overlap_mark_of_scale hw hu hv hd uw.symm vw.symm hc ha hb⟩
  · rintro ⟨ma,mb,mc⟩
    exact scale_of_overlap_marks hu hv hw hi hj hr ma mb mc

private theorem scale_exp_mod {D E U a b i : ℕ} (hd : 0<D) (he : 0<E) (hu : 0<U)
    (ha : a^i=D*U) (hb : b^i=E*U) (p : ℕ) :
    D.factorization p ≡ E.factorization p [MOD i] := by
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (U.factorization p))
  exact (Nat.modEq_zero_iff_dvd.mpr (scale_valuation hd hu ha p)).trans
    (Nat.modEq_zero_iff_dvd.mpr (scale_valuation he hu hb p)).symm

/-- All common scales occupy one congruence class at each prime. -/
theorem lifting_scales_have_congruent_valuations {U V W D E i j r : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hd : 0<D) (he : 0<E)
    (s : RayScale U V W i j r D) (t : RayScale U V W i j r E) (p : ℕ) :
    D.factorization p ≡ E.factorization p [MOD i.lcm (j.lcm r)] := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := s
  obtain ⟨a',b',c',ha',hb',hc'⟩ := t
  exact Nat.mod_lcm (scale_exp_mod hd he hu ha ha' p)
    (Nat.mod_lcm (scale_exp_mod hd he hv hb hb' p) (scale_exp_mod hd he hw hc hc' p))

/-- Remove all complete L-th powers from the prime factorization of a scale. -/
def scaleCore (L D : ℕ) : ℕ :=
  D.factorization.prod (fun p e => p ^ (e % L))

private theorem scaleCore_as_product (L D : ℕ) : scaleCore L D =
    (D.factorization.mapRange (fun e => e % L) (Nat.zero_mod _)).prod (· ^ ·) := by
  simp [scaleCore,Finsupp.prod_mapRange_index]

theorem scaleCore_valuation (L D p : ℕ) :
    (scaleCore L D).factorization p = D.factorization p % L := by
  rw [scaleCore_as_product]
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (n:=D) (fun q => Nat.mod_le _ _)]
  rfl

theorem scaleCore_dvd (L D : ℕ) : scaleCore L D ∣ D := by
  rw [scaleCore_as_product]
  exact Nat.prod_pow_dvd_of_le_factorization (n:=D) (fun _ => Nat.mod_le _ _)

private theorem core_pos {D : ℕ} (hd : 0<D) (L : ℕ) : 0<scaleCore L D :=
  Nat.pos_of_dvd_of_pos (scaleCore_dvd L D) hd

private theorem multiply_power_marks {D U k L : ℕ}
    (h : k ∣ L) (a : ℕ) (ea : a^k=D*U) (s : ℕ) :
    ∃ b : ℕ, b^k=(D*s^L)*U := by
  obtain ⟨j,hj⟩ := h
  exact ⟨a*s^j,by rw [mul_pow,←pow_mul,ea,hj,Nat.mul_comm j k]; ac_rfl⟩

/-- A common multiple of the marked exponents gives a whole family of lifts. -/
theorem multiply_scale_by_power {U V W D i j r L : ℕ}
    (di : i ∣ L) (dj : j ∣ L) (dr : r ∣ L)
    (lift : RayScale U V W i j r D) (s : ℕ) : RayScale U V W i j r (D*s^L) := by
  obtain ⟨a,b,c,ea,eb,ec⟩ := lift
  obtain ⟨a',ha⟩ := multiply_power_marks di a ea s
  obtain ⟨b',hb⟩ := multiply_power_marks dj b eb s
  obtain ⟨c',hc⟩ := multiply_power_marks dr c ec s
  exact ⟨a',b',c',ha,hb,hc⟩

private theorem core_lifts_entry {D U a k L : ℕ} (hd : 0<D) (hu : 0<U)
    (h : k ∣ L) (eq : a^k=D*U) : ∃ x : ℕ, x^k=scaleCore L D*U := by
  obtain ⟨x,hx⟩ := power_from_prime_marks (Nat.mul_pos (core_pos hd L) hu) (k:=k) (by
    intro p _
    rw [Nat.factorization_mul (core_pos hd L).ne' hu.ne',Finsupp.add_apply,scaleCore_valuation]
    apply Nat.modEq_zero_iff_dvd.mp
    have m : D.factorization p % L ≡ D.factorization p [MOD L] := Nat.mod_modEq _ _
    exact ((m.of_dvd h).add_right (U.factorization p)).trans (Nat.modEq_zero_iff_dvd.mpr (scale_valuation hd hu eq p)))
  exact ⟨x,hx.symm⟩

theorem scaleCore_lifts {U V W D i j r : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hd : 0<D) (lift : RayScale U V W i j r D) :
    RayScale U V W i j r (scaleCore (i.lcm (j.lcm r)) D) := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := lift
  obtain ⟨a',ea⟩ := core_lifts_entry hd hu (Nat.dvd_lcm_left i (j.lcm r)) ha
  obtain ⟨b',eb⟩ := core_lifts_entry hd hv ((Nat.dvd_lcm_left j r).trans (Nat.dvd_lcm_right i _)) hb
  obtain ⟨c',ec⟩ := core_lifts_entry hd hw ((Nat.dvd_lcm_right j r).trans (Nat.dvd_lcm_right i _)) hc
  exact ⟨a',b',c',ea,eb,ec⟩

private theorem core_times_power {D : ℕ} (hd : 0<D) (L : ℕ) :
    ∃ s : ℕ, 0<s ∧ D=scaleCore L D*s^L := by
  let C := scaleCore L D
  have div : C ∣ D := scaleCore_dvd L D
  have id : C*(D/C)=D := Nat.mul_div_cancel' div
  have hp : 0<D/C := Nat.div_pos (Nat.le_of_dvd hd div) (core_pos hd L)
  obtain ⟨s,hs⟩ := power_from_prime_marks hp (k:=L) (by
    intro p _
    rw [Nat.factorization_div div,Finsupp.tsub_apply]
    change L ∣ D.factorization p - (scaleCore L D).factorization p
    rw [scaleCore_valuation]
    exact (Nat.modEq_iff_dvd' (Nat.mod_le _ _)).mp (Nat.mod_modEq _ _))
  by_cases h : s=0
  · subst s
    by_cases hl : L=0
    · subst L
      exact ⟨1,by decide,by simpa [C,hs] using id.symm⟩
    · rw [zero_pow hl] at hs
      exact (hp.ne' hs).elim
  exact ⟨s,Nat.pos_of_ne_zero h,by rw [←hs]; exact id.symm⟩

/-- All positive common scales on a fixed ray form exactly one family
C*s^L, where L is the lcm of all three exponents. C is computable from
any single lift by reducing each valuation modulo L. -/
theorem all_scales_on_ray {U V W D i j r : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hd : 0<D) (lift : RayScale U V W i j r D)
    (E : ℕ) (he : 0<E) :
    RayScale U V W i j r E ↔ ∃ s : ℕ, 0<s ∧ E=scaleCore (i.lcm (j.lcm r)) D*s^(i.lcm (j.lcm r)) := by
  let L := i.lcm (j.lcm r)
  constructor
  · intro other
    have same : scaleCore L D=scaleCore L E := by
      apply Nat.eq_of_factorization_eq (core_pos hd L).ne' (core_pos he L).ne'
      intro p
      simp only [scaleCore_valuation]
      exact lifting_scales_have_congruent_valuations hu hv hw hd he lift other p
    obtain ⟨s,hs,es⟩ := core_times_power he L
    exact ⟨s,hs,by change E=scaleCore L D*s^L; rwa [same]⟩
  · rintro ⟨s,_,rfl⟩
    exact multiply_scale_by_power (Nat.dvd_lcm_left i _)
      ((Nat.dvd_lcm_left j r).trans (Nat.dvd_lcm_right i _))
      ((Nat.dvd_lcm_right j r).trans (Nat.dvd_lcm_right i _)) (scaleCore_lifts hu hv hw hd lift) s

/-- A prime divides the minimal scale exactly when at least one unscaled
entry fails its own prime-valuation divisibility test. -/
theorem prime_dvd_scaleCore_iff {U V W D i j r p : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hd : 0<D)
    (pp : p.Prime) (lift : RayScale U V W i j r D) :
    p ∣ scaleCore (i.lcm (j.lcm r)) D ↔
      ¬ (i ∣ U.factorization p ∧ j ∣ V.factorization p ∧ r ∣ W.factorization p) := by
  let L := i.lcm (j.lcm r)
  obtain ⟨a,b,c,ha,hb,hc⟩ := lift
  have vi := scale_valuation hd hu ha p
  have vj := scale_valuation hd hv hb p
  have vr := scale_valuation hd hw hc p
  have entry {k e : ℕ} (h : k ∣ D.factorization p + e) : k ∣ e ↔ k ∣ D.factorization p := by
    constructor
    · intro t; exact (Nat.dvd_add_iff_left t).mpr h
    · intro t; exact (Nat.dvd_add_iff_right t).mpr h
  rw [entry vi,entry vj,entry vr,pp.dvd_iff_one_le_factorization (core_pos hd L).ne',scaleCore_valuation]
  change 1 ≤ D.factorization p % L ↔ _
  have aux : L ∣ D.factorization p ↔ i ∣ D.factorization p ∧ j ∣ D.factorization p ∧ r ∣ D.factorization p := by
    constructor
    · intro dvd
      have t := (Nat.dvd_lcm_right i (j.lcm r)).trans dvd
      exact ⟨(Nat.dvd_lcm_left i _).trans dvd,(Nat.dvd_lcm_left j r).trans t,(Nat.dvd_lcm_right j r).trans t⟩
    · rintro ⟨x,y,z⟩; exact Nat.lcm_dvd x (Nat.lcm_dvd y z)
  rw [←aux,Nat.dvd_iff_mod_eq_zero]
  omega

/-- On a reduced ray, precisely the primes in the minimal scale must
divide all three bases in every positive integral realization. -/
theorem unavoidable_common_prime_iff {U V W D i j r p : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hd : 0<D) (uv : U.Coprime V)
    (hi : 0 < i) (hj : 0 < j) (pp : p.Prime) (lift : RayScale U V W i j r D) :
    p ∣ scaleCore (i.lcm (j.lcm r)) D ↔
      ∀ E a b c : ℕ, 0<E → a^i=E*U → b^j=E*V → c^r=E*W → p∣a ∧ p∣b ∧ p∣c := by
  let L := i.lcm (j.lcm r)
  constructor
  · intro pc E a b c he ea eb ec
    obtain ⟨s,_,es⟩ := (all_scales_on_ray hu hv hw hd lift E he).mp ⟨a,b,c,ea,eb,ec⟩
    have pe : p ∣ E := es ▸ dvd_mul_of_dvd_left pc _
    exact ⟨pp.dvd_of_dvd_pow (ea ▸ dvd_mul_of_dvd_left pe _),
      pp.dvd_of_dvd_pow (eb ▸ dvd_mul_of_dvd_left pe _),pp.dvd_of_dvd_pow (ec ▸ dvd_mul_of_dvd_left pe _)⟩
  · intro all
    obtain ⟨a,b,c,ea,eb,ec⟩ := scaleCore_lifts hu hv hw hd lift
    obtain ⟨pa,pb,_⟩ := all _ a b c (core_pos hd L) ea eb ec
    by_contra pc
    have pu := (pp.dvd_mul.mp (ea ▸ dvd_pow pa hi.ne')).resolve_left pc
    have pv := (pp.dvd_mul.mp (eb ▸ dvd_pow pb hj.ne')).resolve_left pc
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pu pv) uv

/-- On a ray with prime denominator p and 0<U<p, every integral lift
has a scale divisible by p to the lcm of the two input exponents. -/
theorem prime_denominator_scale_bound {p U D i j r : ℕ} (pp : p.Prime)
    (hu : 0<U) (lt : U<p) (hd : 0<D) (hr : 2≤r)
    (lift : RayScale U (p-U) p i j r D) : p^(i.lcm j) ∣ D := by
  obtain ⟨a,b,c,ea,eb,ec⟩ := lift
  have a' := scale_valuation hd hu ea p
  have b' := scale_valuation hd (by omega) eb p
  have c' := scale_valuation hd pp.pos ec p
  rw [Nat.factorization_eq_zero_of_lt lt,add_zero] at a'
  rw [Nat.factorization_eq_zero_of_lt (by omega : p-U<p),add_zero] at b'
  rw [pp.factorization_self] at c'
  have nz : 0<D.factorization p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_add,Nat.dvd_one] at c'
    omega
  exact (pp.pow_dvd_iff_le_factorization hd.ne').mpr (Nat.le_of_dvd nz (Nat.lcm_dvd a' b'))

/-- Reduced fractions with an arbitrarily large prime denominator occur
in every open subinterval of the positive unit interval. -/
theorem prime_denominators_in_interval {s t : ℝ} (hs : 0<s) (hst : s<t) (ht : t<1)
    (B : ℕ) : ∃ U p : ℕ, p.Prime ∧ B<p ∧ 0<U ∧ U<p ∧ s<(U:ℝ)/p ∧ (U:ℝ)/p<t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(t-s))
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (max n (B+1))
  have np : n≤p := (le_max_left _ _).trans hp
  have bp : B<p := (le_max_right _ _).trans hp
  have pr : 0<(p:ℝ) := by exact_mod_cast pp.pos
  have bound : 1 < (p:ℝ)*(t-s) := (div_lt_iff₀ (by linarith : 0<t-s)).mp
    (hn.trans_le (by exact_mod_cast np))
  let U := ⌊s*p⌋₊+1
  have low : s*(p:ℝ)<U := by simpa [U] using Nat.lt_floor_add_one (s*p)
  have high : (U:ℝ)<t*p := by
    have f := Nat.floor_le (mul_nonneg hs.le pr.le)
    dsimp [U]; push_cast; nlinarith
  have small : (U:ℝ)<p := high.trans (by nlinarith only [ht,pr,mul_pos (sub_pos.mpr ht) pr])
  exact ⟨U,p,pp,bp,Nat.succ_pos _,by exact_mod_cast small,(lt_div_iff₀ pr).mpr low,(div_lt_iff₀ pr).mpr high⟩

/-- For pairwise coprime exponents the minimal integral scale is unbounded
on every real interval of ratios. This is a topological obstruction to
recovering the arithmetic scale by a continuous real-valued function. -/
theorem minimal_scales_unbounded_on_every_interval {s t : ℝ} (hs : 0<s) (hst : s<t) (ht : t<1)
    {i j r : ℕ} (hi : 0 < i) (hj : 0 < j) (hr : 2≤r) (ij : i.Coprime j)
    (ir : i.Coprime r) (jr : j.Coprime r) (B : ℕ) :
    ∃ U p D : ℕ, p.Prime ∧ B<p ∧ 0<U ∧ U<p ∧ s<(U:ℝ)/p ∧ (U:ℝ)/p<t ∧
      0<D ∧ RayScale U (p-U) p i j r D ∧
      (∀ E : ℕ, 0<E → RayScale U (p-U) p i j r E → p^(i.lcm j) ∣ E) ∧
      B<scaleCore (i.lcm (j.lcm r)) D := by
  obtain ⟨U,p,pp,bp,up,lt,lo,hg⟩ := prime_denominators_in_interval hs hst ht B
  have vp : 0<p-U := by omega
  obtain ⟨a,b,c,D,hd,_,_,_,ea,eb,ec,_,_⟩ := every_ratio_has_integral_lift up vp hi hj (by omega) ij ir jr
  rw [Nat.add_sub_of_le lt.le] at ec
  have lift : RayScale U (p-U) p i j r D := ⟨a,b,c,ea,eb,ec⟩
  have d := Nat.le_of_dvd (core_pos hd _) (prime_denominator_scale_bound pp up lt (core_pos hd _) hr
    (scaleCore_lifts up vp pp.pos hd lift))
  have lb : p≤p^(i.lcm j) := by simpa using Nat.pow_le_pow_right pp.pos (Nat.lcm_pos hi hj)
  exact ⟨U,p,D,pp,bp,up,lt,lo,hg,hd,lift,(fun E he q => prime_denominator_scale_bound pp up lt he hr q),
    bp.trans_le (lb.trans d)⟩

private theorem shift_compatible (i M : ℕ) : i-i.gcd M ≡ 0 [MOD i.gcd M] :=
  Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub (Nat.gcd_dvd_left i M) (dvd_refl _))

/-- Exponent on an overlap root contributing only to its own column.
This is computed by the extended Euclidean algorithm. -/
def overlapShift (i M : ℕ) : ℕ :=
  (Nat.chineseRemainder' (n:=i) (m:=M) (shift_compatible i M)).val

theorem overlapShift_spec {i M : ℕ} (hi : 0 < i) :
    M ∣ overlapShift i M ∧ i ∣ overlapShift i M+i.gcd M := by
  obtain ⟨he,hm⟩ := (Nat.chineseRemainder' (n:=i) (m:=M) (shift_compatible i M)).property
  have gl := Nat.le_of_dvd hi (Nat.gcd_dvd_left i M)
  refine ⟨Nat.modEq_zero_iff_dvd.mp hm,Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact (he.add_right (i.gcd M)).trans (by rw [Nat.sub_add_cancel gl]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl i))

/-- Powers along a ray which have to occur before uniform scaling is possible. -/
def overlapMarks (U V W i j r : ℕ) : Prop :=
  (∃ a : ℕ, U=a^(i.gcd (j.lcm r))) ∧ (∃ b : ℕ, V=b^(j.gcd (i.lcm r))) ∧
  (∃ c : ℕ, W=c^(r.gcd (i.lcm j)))

/-- One explicit seed made from three integer roots and three CRT exponents. -/
def raySeed (U V W i j r : ℕ) : ℕ :=
  (Nat.nthRoot (i.gcd (j.lcm r)) U)^(overlapShift i (j.lcm r)) *
  (Nat.nthRoot (j.gcd (i.lcm r)) V)^(overlapShift j (i.lcm r)) *
  (Nat.nthRoot (r.gcd (i.lcm j)) W)^(overlapShift r (i.lcm j))

def leastRayScale (U V W i j r : ℕ) : ℕ :=
  scaleCore (i.lcm (j.lcm r)) (raySeed U V W i j r)

theorem raySeed_lifts {U V W i j r : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hi : 0 < i) (hj : 0 < j) (hr : 0 < r)
    (marks : overlapMarks U V W i j r) :
    0<raySeed U V W i j r ∧ RayScale U V W i j r (raySeed U V W i j r) := by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := marks
  have gi := (Nat.gcd_pos_of_pos_left (j.lcm r) hi).ne'
  have gj := (Nat.gcd_pos_of_pos_left (i.lcm r) hj).ne'
  have gr := (Nat.gcd_pos_of_pos_left (i.lcm j) hr).ne'
  have nz {x e : ℕ} (hn : e≠0) (h : 0<x^e) : 0<x := by
    by_contra! le
    simp [Nat.eq_zero_of_le_zero le,hn] at h
  have := nz gi hu
  have := nz gj hv
  have := nz gr hw
  simp only [raySeed,Nat.nthRoot_pow gi,Nat.nthRoot_pow gj,Nat.nthRoot_pow gr]
  obtain ⟨ha,hai⟩ := overlapShift_spec (M:=j.lcm r) hi
  obtain ⟨hb,hbj⟩ := overlapShift_spec (M:=i.lcm r) hj
  obtain ⟨hc,hcr⟩ := overlapShift_spec (M:=i.lcm j) hr
  obtain ⟨x,hx⟩ := root_of_column (A:=a) (B:=b) (C:=c) hai
    ((Nat.dvd_lcm_left i r).trans hb) ((Nat.dvd_lcm_left i j).trans hc)
  obtain ⟨y,hy⟩ := root_of_column (A:=b) (B:=a) (C:=c) hbj
    ((Nat.dvd_lcm_left j r).trans ha) ((Nat.dvd_lcm_right i j).trans hc)
  obtain ⟨z,hz⟩ := root_of_column (A:=c) (B:=a) (C:=b) hcr
    ((Nat.dvd_lcm_right j r).trans ha) ((Nat.dvd_lcm_right i r).trans hb)
  exact ⟨by positivity,x,y,z,hx,by rw [hy]; ac_rfl,by rw [hz]; ac_rfl⟩

/-- A reduced positive rational ray and its exponents determine every
integral lift, with no prior lift required as an input. -/
theorem explicit_scale_classification {U V W i j r D : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hi : 0 < i) (hj : 0 < j) (hr : 0 < r)
    (uv : U.Coprime V) (uw : U.Coprime W) (vw : V.Coprime W) (hd : 0<D) :
    RayScale U V W i j r D ↔ overlapMarks U V W i j r ∧
      ∃ s : ℕ, 0<s ∧ D=leastRayScale U V W i j r*s^(i.lcm (j.lcm r)) := by
  constructor
  · intro q
    have m : overlapMarks U V W i j r := (integral_scale_iff_overlap_marks hu hv hw hi hj hr uv uw vw).mp ⟨D,hd,q⟩
    obtain ⟨pos,lift⟩ := raySeed_lifts hu hv hw hi hj hr m
    exact ⟨m,(all_scales_on_ray hu hv hw pos lift D hd).mp q⟩
  · rintro ⟨m,q⟩
    obtain ⟨pos,lift⟩ := raySeed_lifts hu hv hw hi hj hr m
    exact (all_scales_on_ray hu hv hw pos lift D hd).mpr q

theorem primitive_scale_decision {U V W i j r : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hi : 0 < i) (hj : 0 < j) (hr : 0 < r)
    (uv : U.Coprime V) (uw : U.Coprime W) (vw : V.Coprime W) :
    RayScale U V W i j r 1 ↔ overlapMarks U V W i j r ∧ leastRayScale U V W i j r=1 := by
  rw [explicit_scale_classification hu hv hw hi hj hr uv uw vw (by decide : 0<1)]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨s,_,h⟩
    exact Nat.dvd_one.mp (h ▸ dvd_mul_right _ _)
  · intro h; exact ⟨1,by decide,by rw [h,one_pow,mul_one]⟩

end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro X Y Z i j r D
  dsimp only
  intro hx hy hz hi hj hr xy xz yz hd
  exact BealLayers.explicit_scale_classification hx hy hz hi hj hr xy xz yz hd
