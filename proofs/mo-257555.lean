import OMAStatements.S_mo_257555

-- Problem: A colored-partition model for the k-central binomial coefficients
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_257555.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO257555

open Finset Function OMA.S_mo_257555

private def leftShift {A : Type*} (u : ℕ → A) (i : ℕ) := u (i+1)

private theorem shift_eval {A : Type*} (u : ℕ → A) (t i : ℕ) :
    (leftShift^[t] u) i = u (i+t) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change (leftShift^[t] u) (i+1) = _
    rw [ih]
    congr 1
    omega

private theorem period_iff {A : Type*} (u : ℕ → A) (m : ℕ) :
    IsPeriodicPt leftShift m u ↔ Function.Periodic u m := by
  constructor
  · intro h i
    exact (shift_eval u m i).symm.trans (congrFun h i)
  · intro h
    apply funext
    intro i
    exact (shift_eval u m i).trans (h i)

private def expandWord {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) (i : ℕ) :=
  w ⟨i % m, Nat.mod_lt _ hm⟩

private theorem expand_period {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) :
    IsPeriodicPt leftShift m (expandWord hm w) := by
  apply (period_iff _ _).2
  intro i
  simp [expandWord]

private def seqEquiv {A : Type*} {m : ℕ} (hm : 0 < m) :
    (Fin m → A) ≃ {u : ℕ → A // IsPeriodicPt leftShift m u} where
  toFun w := ⟨expandWord hm w, expand_period hm w⟩
  invFun u i := u.val i.val
  left_inv w := by funext i; simp [expandWord, Nat.mod_eq_of_lt i.isLt]
  right_inv u := by
    apply Subtype.ext
    funext i
    exact ((period_iff _ _).1 u.property).map_mod_nat i

private abbrev ExactSeq (A : Type*) (m : ℕ) :=
  {u : ℕ → A // minimalPeriod leftShift u = m}

private theorem exactFinite (A : Type*) [Finite A] (m : ℕ) (hm : 0 < m) :
    Finite (ExactSeq A m) := by
  let : Finite {u : ℕ → A // IsPeriodicPt leftShift m u} :=
    Finite.of_equiv _ (seqEquiv (A := A) hm)
  apply Finite.of_injective
    (fun u : ExactSeq A m => (⟨u.val, isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_of_eq u.property)⟩ :
      {u : ℕ → A // IsPeriodicPt leftShift m u}))
  intro u v h
  exact Subtype.ext (congrArg (fun w : {w : ℕ → A // IsPeriodicPt leftShift m w} => w.val) h)

private noncomputable def decompose {A : Type*} {m : ℕ} (hm : m ≠ 0) :
    {u : ℕ → A // IsPeriodicPt leftShift m u} ≃
    (d : m.divisors) × ExactSeq A d.val where
  toFun u := ⟨⟨_, Nat.mem_divisors.mpr ⟨u.property.minimalPeriod_dvd, hm⟩⟩, ⟨u.val,rfl⟩⟩
  invFun s := ⟨s.2.val, isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (s.2.property.symm ▸ (Nat.mem_divisors.mp s.1.property).1)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨d, hd⟩, ⟨u, hu⟩⟩
    change minimalPeriod leftShift u = d at hu
    subst d
    rfl

private theorem prim_iff {A : Type*} {j : ℕ} (w : Fin (j+1) → A) :
    (∀ s : Fin (j+1), s ≠ 0 → ∃ i : Fin (j+1), w (i+s) ≠ w i) ↔
      minimalPeriod leftShift (expandWord (Nat.succ_pos j) w) = j+1 := by
  let u := expandWord (Nat.succ_pos j) w
  let t := minimalPeriod leftShift u
  have hp := expand_period (Nat.succ_pos j) w
  have ht : 0 < t := hp.minimalPeriod_pos (Nat.succ_pos _)
  have hle : t ≤ j+1 := hp.minimalPeriod_le (Nat.succ_pos _)
  have he (i s : Fin (j+1)) : w (i+s) = u (i.val+s.val) := rfl
  have hw (i : Fin (j+1)) : u i.val = w i := by simp [u, expandWord, Nat.mod_eq_of_lt i.isLt]
  constructor
  · intro h
    change t = j+1
    by_contra hne
    have hlt : t < j+1 := by omega
    let s : Fin (j+1) := ⟨t, hlt⟩
    have hs : s ≠ 0 := by intro h; have := congrArg Fin.val h; simp [s] at this; omega
    obtain ⟨i,hi⟩ := h s hs
    apply hi
    rw [he, ← hw i]
    exact (period_iff u t).1 (isPeriodicPt_minimalPeriod leftShift u) i.val
  · intro h s hs
    change t = j+1 at h
    by_contra! heq
    have ps : IsPeriodicPt leftShift s.val u := by
      apply (period_iff _ _).2
      intro i
      let a : Fin (j+1) := ⟨i % (j+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      calc
        u (i+s.val) = w (a+s) := by
          unfold u expandWord
          congr 1
          apply Fin.ext
          simp [Fin.add_def,a]
        _ = w a := heq a
        _ = u i := rfl
    have hzero := ps.eq_zero_of_lt_minimalPeriod (by change s.val < t; rw [h]; exact s.isLt)
    exact hs (Fin.ext hzero)

private theorem number_exact (k : ℕ) {m : ℕ} (hm : 0 < m) :
    Nat.card (ExactSeq (Fin k × Fin k) m) = primitiveWords k (m-1) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let e := seqEquiv (A := Fin k × Fin k) (Nat.succ_pos j)
  let g : {w : Fin (j+1) → Fin k × Fin k //
      ∀ s : Fin (j+1), s ≠ 0 → ∃ i : Fin (j+1), w (i+s) ≠ w i} ≃
      ExactSeq (Fin k × Fin k) (j+1) := {
    toFun := fun w => ⟨(e w.val).val,(prim_iff w.val).mp w.property⟩
    invFun := fun u => by
      let v : {v : ℕ → Fin k × Fin k // IsPeriodicPt leftShift (j+1) v} :=
        ⟨u.val,isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_of_eq u.property)⟩
      refine ⟨e.symm v, (prim_iff _).mpr ?_⟩
      change minimalPeriod leftShift (e (e.symm v)).val = _
      simpa using u.property
    left_inv := fun w => Subtype.ext (e.symm_apply_apply w.val)
    right_inv := fun u => by
      apply Subtype.ext
      exact congrArg (fun v : {v : ℕ → Fin k × Fin k // IsPeriodicPt leftShift (j+1) v} => v.val) (e.apply_symm_apply _) }
  rw [← Nat.card_congr g]
  unfold primitiveWords
  simp only [Nat.add_one_sub_one]
  apply Nat.subtype_card
  simp

theorem primitive_divisor_sum (k m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, primitiveWords k (d-1) = (k*k)^m := by
  classical
  let A := Fin k × Fin k
  let (d : m.divisors) : Finite (ExactSeq A d.val) :=
    exactFinite A d.val (Nat.pos_of_mem_divisors d.property)
  have h := Nat.card_congr ((seqEquiv (A := A) hm).trans (decompose hm.ne'))
  rw [Nat.card_sigma] at h
  simp only [A, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin] at h
  rw [← Finset.sum_attach]
  convert h.symm using 1
  apply Finset.sum_congr rfl
  intro d hd
  exact (number_exact k (Nat.pos_of_mem_divisors d.property)).symm


private theorem exact_mem {A : Type*} {m : ℕ} (hm : 0 < m) (u : ExactSeq A m) :
    u.val ∈ periodicPts leftShift :=
  (minimalPeriod_pos_iff_mem_periodicPts).mp (u.property.symm ▸ hm)

private theorem length_dvd_exact (A : Type*) [Finite A] (m : ℕ) (hm : 0 < m) :
    m ∣ Nat.card (ExactSeq A m) := by
  classical
  let := exactFinite A m hm
  let := Fintype.ofFinite (ExactSeq A m)
  let π (u : ExactSeq A m) := periodicOrbit leftShift u.val
  have horb (u : ExactSeq A m) :
      (univ.filter fun v : ExactSeq A m => π v = π u).card = m := by
    let orbitAt (i : Fin m) : ExactSeq A m :=
      ⟨leftShift^[i.val] u.val, (minimalPeriod_apply_iterate (exact_mem hm u) i.val).trans u.property⟩
    have eqst : univ.filter (fun v : ExactSeq A m => π v = π u) = univ.image orbitAt := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hv
        have hv' := self_mem_periodicOrbit (exact_mem hm v)
        change v.val ∈ π v at hv'
        rw [hv] at hv'
        obtain ⟨n, hn⟩ := (mem_periodicOrbit_iff (exact_mem hm u)).mp hv'
        refine ⟨⟨n%m,Nat.mod_lt _ hm⟩,Subtype.ext ?_⟩
        change leftShift^[n % m] u.val = v.val
        exact (((isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_of_eq u.property)).iterate_mod_apply n).trans hn)
      · rintro ⟨i,rfl⟩
        exact periodicOrbit_apply_iterate_eq (exact_mem hm u) _
    rw [eqst, Finset.card_image_of_injective]
    · simp
    · intro i j he
      apply Fin.ext
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (u.property.symm ▸ i.isLt) (u.property.symm ▸ j.isLt)).mp (congrArg Subtype.val he)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := univ.image π) (by
    intro x hx
    exact Finset.mem_image_of_mem π hx)]
  apply Finset.dvd_sum
  intro c hc
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hc
  rw [horb]

theorem length_dvd_primitive (k m : ℕ) (hm : 0 < m) : m ∣ primitiveWords k (m-1) := by
  rw [← number_exact k hm]
  exact length_dvd_exact _ _ hm

end MO257555

namespace MO257555

open Finset OMA.S_mo_257555 ArithmeticFunction

private theorem mobiusPrimitive {k : ℕ}
    (hs : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, primitiveWords k (d-1) = (k*k)^m)
    (m : ℕ) (hm : 0 < m) :
    ∑ x ∈ m.divisorsAntidiagonal, moebius x.1 * (k : ℤ)^(2*x.2) =
      (primitiveWords k (m-1) : ℤ) := by
  apply (sum_eq_iff_sum_mul_moebius_eq (f := fun d => (primitiveWords k (d-1) : ℤ))
    (g := fun d => (k : ℤ)^(2*d))).mp _ m hm
  intro n hn
  have h : ∑ d ∈ n.divisors, primitiveWords k (d-1) = k^(2*n) := by
    simpa [pow_mul, pow_two] using hs n hn
  exact_mod_cast h

private theorem boundSquarefree {k m p r a b : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hpk : p ∣ k) (hpow : p^r ∣ m*k) (hab : a*b=m) (ha : Squarefree a) (hb : b ≠ 0) :
    p^r ∣ k^(2*b) := by
  have hm : m ≠ 0 := hab ▸ mul_ne_zero ha.ne_zero hb
  have h₁ := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hm hk.ne')).mp hpow
  rw [Nat.factorization_mul hm hk.ne', Finsupp.add_apply, ← hab,
    Nat.factorization_mul ha.ne_zero hb, Finsupp.add_apply] at h₁
  have h₂ := ha.natFactorization_le_one p
  have h₃ := Nat.factorization_lt p hb
  have h₄ := (hp.dvd_iff_one_le_factorization hk.ne').mp hpk
  apply (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hk.ne')).mpr
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  have hb' : 1 ≤ b := by omega
  have h₅ := Nat.mul_le_mul_left b h₄
  have h₆ := Nat.mul_le_mul_right (k.factorization p) hb'
  nlinarith

theorem primitive_product_dvd {k : ℕ} (hk : 0 < k)
    (hs : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, primitiveWords k (d-1) = (k*k)^m)
    (hl : ∀ m : ℕ, 0 < m → m ∣ primitiveWords k (m-1)) (m : ℕ) (hm : 0 < m) :
    m*k ∣ primitiveWords k (m-1) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p r hp hpow
  by_cases hpk : p ∣ k
  · have h : ((p : ℤ)^r) ∣ (primitiveWords k (m-1) : ℤ) := by
      rw [← mobiusPrimitive hs m hm]
      apply Finset.dvd_sum
      intro x hx
      by_cases hsf : Squarefree x.1
      · apply dvd_mul_of_dvd_right
        have h := boundSquarefree hp hk hpk hpow (Nat.mem_divisorsAntidiagonal.mp hx).1
          hsf (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx)
        exact_mod_cast h
      · simp [moebius_eq_zero_of_not_squarefree hsf]
    exact_mod_cast h
  · have hv := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hm.ne' hk.ne')).mp hpow
    rw [Nat.factorization_mul hm.ne' hk.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpk, add_zero] at hv
    exact dvd_trans ((hp.pow_dvd_iff_le_factorization hm.ne').mpr hv) (hl m hm)

theorem color_sum_of_periods {k : ℕ} (hk : 0 < k)
    (hs : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, primitiveWords k (d-1) = (k*k)^m)
    (hl : ∀ m : ℕ, 0 < m → m ∣ primitiveWords k (m-1)) (d : ℕ) (hd : 0 < d) :
    ∑ m ∈ d.divisors, m * colors k (m-1) = k^(2*d-1) := by
  apply Nat.eq_of_mul_eq_mul_right hk
  calc
    (∑ m ∈ d.divisors, m * colors k (m-1)) * k =
        ∑ m ∈ d.divisors, primitiveWords k (m-1) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro m hm
      have h := Nat.pos_of_mem_divisors hm
      have he := Nat.div_mul_cancel (primitive_product_dvd hk hs hl m h)
      simpa [colors, Nat.sub_add_cancel h, mul_comm, mul_left_comm, mul_assoc] using he
    _ = (k*k)^d := hs d hd
    _ = k^(2*d-1) * k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*d), pow_mul, pow_two]

end MO257555

namespace MO257555

open Finset PowerSeries OMA.S_mo_257555

private abbrev Ser := PowerSeries ℚ

private def Agree (N : ℕ) (f g : Ser) : Prop := ∀ d ≤ N, coeff d f = coeff d g

private theorem agreeMul {N : ℕ} {f g u v : Ser} (h : Agree N f g) (t : Agree N u v) :
    Agree N (f*u) (g*v) := by
  intro d hd
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he := mem_antidiagonal.mp hp
  rw [h p.1 (by omega), t p.2 (by omega)]

private theorem agreeProd {ι : Type*} (s : Finset ι) (f g : ι → Ser) {N : ℕ}
    (h : ∀ i ∈ s, Agree N (f i) (g i)) : Agree N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact agreeMul (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

private noncomputable def geom (m : ℕ) : Ser := PowerSeries.mk fun d => if m ∣ d then 1 else 0

private noncomputable def box (m N : ℕ) : Ser :=
  ∑ r : Fin (N+1), X ^ (m*r.val)

private theorem geomBox (m N : ℕ) (hm : 0 < m) : Agree N (geom m) (box m N) := by
  classical
  intro d hd
  simp only [geom, box, coeff_mk, map_sum, coeff_X_pow]
  by_cases h : m ∣ d
  · obtain ⟨t,rfl⟩ := h
    have ht : t ≤ N := by nlinarith
    let r : Fin (N+1) := ⟨t,by omega⟩
    rw [sum_eq_single r]
    · simp [r]
    · intro b _ hb
      have hne : m * t ≠ m * b.val := fun eq => hb (Fin.ext (by nlinarith))
      simp [hne]
    · simp
  · rw [if_neg h, sum_eq_zero]
    intro b _
    have hne : d ≠ m*b.val := fun eq => h ⟨b.val,eq⟩
    simp [hne]

private noncomputable def series (k N : ℕ) : Ser :=
  ∏ j : Fin N, ∏ _c : Fin (colors k j.val), geom (j.val+1)

private theorem coeffSeries (k N : ℕ) :
    coeff N (series k N) = (Nat.card (ColoredPartition k N) : ℚ) := by
  classical
  let b (j : Fin N) := box (j.val+1) N
  have he : Agree N (series k N) (∏ j : Fin N, ∏ _c : Fin (colors k j.val), b j) :=
    agreeProd _ _ _ fun j _ => agreeProd _ _ _ fun _ _ => geomBox _ _ (by omega)
  rw [he N le_rfl]
  unfold b box
  simp_rw [Fintype.prod_sum]
  simp_rw [prod_pow_eq_pow_sum]
  simp only [map_sum, coeff_X_pow]
  unfold ColoredPartition
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [← mul_sum]
  simp [Finset.sum_boole, eq_comm]

private theorem geomIdentity (m : ℕ) (hm : 0 < m) : (1 - X^m) * geom m = 1 := by
  ext d
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  by_cases h : m ≤ d
  · have hd : d ≠ 0 := by omega
    have hv : m ∣ d-m ↔ m ∣ d := by
      exact Nat.dvd_sub_iff_left h (dvd_refl _)
    simp [geom, h, hv, coeff_one, hd]
  · have hv : m ∣ d ↔ d = 0 := by
      constructor
      · intro hh
        by_contra hn
        exact h (Nat.le_of_dvd (by omega) hh)
      · rintro rfl; exact dvd_zero _
    simp [geom, h, hv, coeff_one]

private noncomputable def ghost (m : ℕ) : Ser := C (m : ℚ) * (geom m - 1)

private theorem eulerGeom (m : ℕ) (hm : 0 < m) :
    X * derivative ℚ (geom m) = geom m * ghost m := by
  have h := geomIdentity m hm
  have hD := congrArg (derivative ℚ) h
  simp only [Derivation.leibniz, map_sub, derivative_one, zero_sub, derivative_pow,
    derivative_X, mul_one, smul_eq_mul] at hD
  have he : X * (X : Ser)^(m-1) = X^m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hc : C (m : ℚ) = (m : Ser) := by simp
  unfold ghost
  rw [hc]
  linear_combination (geom m * X) * hD - (X * derivative ℚ (geom m)) * h -
    (m : Ser) * geom m * h + (m : Ser) * geom m ^ 2 * he

private theorem eulerProd {ι : Type*} (s : Finset ι) (f b : ι → Ser)
    (hf : ∀ i ∈ s, X * derivative ℚ (f i) = f i * b i) :
    X * derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := hf a (by simp)
    have h₂ := ih (fun i hi => hf i (by simp [hi]))
    simp only [prod_insert ha, sum_insert ha, Derivation.leibniz, smul_eq_mul]
    linear_combination (∏ i ∈ s, f i) * h₁ + f a * h₂

private noncomputable def ghosts (k N : ℕ) : Ser :=
  ∑ j : Fin N, ∑ _c : Fin (colors k j.val), ghost (j.val+1)

private theorem eulerSeries (k N : ℕ) :
    X * derivative ℚ (series k N) = series k N * ghosts k N :=
  eulerProd _ _ _ fun j _ => eulerProd _ _ _ fun _ _ => eulerGeom _ (by omega)

private theorem coeffZeroSeries (k N : ℕ) : coeff 0 (series k N) = 1 := by
  simp [series, coeff_zero_eq_constantCoeff, map_prod, geom]

private theorem sumDivs (k N d : ℕ) (hd : 0 < d) (hN : d ≤ N) :
    (∑ j : Fin N, if j.val+1 ∣ d then (j.val+1) * colors k j.val else 0) =
    ∑ m ∈ d.divisors, m * colors k (m-1) := by
  classical
  let f (m : ℕ) := if m ∣ d then m * colors k (m-1) else 0
  have h : (range (N+1)).filter (· ∣ d) = d.divisors := by
    ext t
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    exact ⟨fun ht => ⟨ht.2, hd.ne'⟩, fun ht => ⟨by have := Nat.le_of_dvd hd ht.1; omega, ht.1⟩⟩
  calc
    _ = ∑ j ∈ range N, f (j+1) := by
      change (∑ j : Fin N, f (j.val+1)) = _
      exact Fin.sum_univ_eq_sum_range (fun j => f (j+1)) N
    _ = ∑ m ∈ range (N+1), f m := by rw [sum_range_succ']; simp [f]
    _ = _ := by rw [← h, sum_filter]

private noncomputable def kernel (k : ℕ) : Ser :=
  PowerSeries.mk fun d => if d = 0 then 0 else (k : ℚ)^(2*d-1)

private def ColorSum (k : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∑ m ∈ d.divisors, m * colors k (m-1) = k^(2*d-1)

private theorem ghostAgree (k N : ℕ) (hs : ColorSum k) : Agree N (ghosts k N) (kernel k) := by
  classical
  intro d hd
  cases d with
  | zero => simp [ghosts, ghost, geom, kernel, coeff_zero_eq_constantCoeff]
  | succ e =>
    have h := (sumDivs k N (e+1) (by omega) hd).trans (hs _ (by omega))
    have hh := congrArg (fun x : ℕ => (x : ℚ)) h
    push_cast at hh
    unfold ghosts
    rw [map_sum]
    simp_rw [map_sum]
    simp only [ghost, coeff_C_mul, map_sub, geom, coeff_mk, coeff_one,
      Nat.succ_ne_zero, if_false, sub_zero, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, kernel]
    convert hh using 1
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp_all [mul_comm]

private theorem kernelStep (k : ℕ) :
    (1 - C ((k : ℚ)^2) * X) * kernel k = C (k : ℚ) * X := by
  ext d
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul]
  cases d with
  | zero => simp [kernel]
  | succ d =>
    rw [coeff_succ_X_mul]
    cases d with
    | zero => simp [kernel, coeff_X]
    | succ d =>
      have h : 2*(d+2)-1 = 2*(d+1)-1+2 := by omega
      simp [kernel, coeff_X, h, pow_add]; ring

private theorem seriesStep (k N t : ℕ) (ht : t+1 ≤ N) (hs : ColorSum k) :
    ((t+1 : ℕ) : ℚ) * coeff (t+1) (series k N) =
      (k : ℚ) * (1 + (k : ℚ)*t) * coeff t (series k N) := by
  let F := series k N
  let T : Ser := 1 - C ((k : ℚ)^2) * X
  have hc : Agree N (F * (T * ghosts k N)) (F * (T * kernel k)) :=
    agreeMul (fun _ _ => rfl) (agreeMul (fun _ _ => rfl) (ghostAgree k N hs))
  have he : T * (X * derivative ℚ F) = F * (T * ghosts k N) := by
    rw [show X * derivative ℚ F = F * ghosts k N from eulerSeries k N]
    ring
  have h := hc (t+1) ht
  rw [← he, show T * kernel k = C (k : ℚ) * X from kernelStep k,
    show F * (C (k : ℚ) * X) = C (k : ℚ) * (X*F) by ring] at h
  dsimp only [T] at h
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative] at h
  have hXD : coeff t (X * derivative ℚ F) = t * coeff t F := by
    cases t with
    | zero => simp
    | succ t => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  rw [hXD] at h
  change ((t+1 : ℕ) : ℚ) * coeff (t+1) F = _
  change _ = (k : ℚ) * (1 + (k : ℚ)*t) * coeff t F
  push_cast
  linear_combination h

theorem solution_of_color_sum (k N : ℕ) (hs : ∀ d : ℕ, 0 < d →
    ∑ m ∈ d.divisors, m * colors k (m-1) = k^(2*d-1)) :
    N.factorial * Nat.card (ColoredPartition k N) = k^N * ∏ m ∈ range N, (1+k*m) := by
  have he : ∀ t ≤ N, (t.factorial : ℚ) * coeff t (series k N) =
      (k : ℚ)^t * ∏ m ∈ range t, (1 + (k : ℚ)*m) := by
    intro t
    induction t with
    | zero => intro _; simp [coeffZeroSeries]
    | succ t ih =>
      intro ht
      have h₁ := ih (by omega)
      have h₂ := seriesStep k N t ht hs
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, prod_range_succ]
      linear_combination (t.factorial : ℚ) * h₂ + (k : ℚ)*(1+(k : ℚ)*t) * h₁
  have h := he N le_rfl
  rw [coeffSeries] at h
  exact_mod_cast h

end MO257555

theorem OMA.solution : type_of% @OMA.S_mo_257555.main := by
  intro k n hk
  exact MO257555.solution_of_color_sum k n (MO257555.color_sum_of_periods hk
    (MO257555.primitive_divisor_sum k) (MO257555.length_dvd_primitive k))
