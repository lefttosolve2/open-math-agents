import OMAStatements.S_mo_273661
import Mathlib

open OMA.S_mo_273661 PowerSeries

private theorem stepZero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : PowerSeries R) {s : ℕ} (x : Fin s → S) (h : constantCoeff P = 1) : constantCoeff (PowerSeries.map f P * chern x) = 1 := by
  rw [map_mul, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, h]
  simp [chern]

private theorem total_zero (ds : List ℕ) : constantCoeff (total ds) = 1 := by
  induction ds with
  | nil => simp [total]
  | cons s ds ih => exact stepZero _ _ _ ih

private theorem twice {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (p : PowerSeries R) : PowerSeries.map g (PowerSeries.map f p) = PowerSeries.map (g.comp f) p := by
  ext n
  simp

private theorem map_chern {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (x : Fin m → R) :
    PowerSeries.map f (chern x) = chern (fun i => f (x i)) := by
  ext n
  cases n with
  | zero => simp [chern]
  | succ j => by_cases h : j < m <;> simp [chern, h]

private theorem liftable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : ℕ → R)
    (h : ∀ n, f (u n) = 0) : ∀ a ∈ Ideal.span (Set.range u), f a = 0 := by
  have hh : Ideal.span (Set.range u) ≤ RingHom.ker f := Ideal.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact h n)
  exact fun a ha => hh ha

private theorem elimBlock {R : Type*} [CommRing R] (P : PowerSeries R) (m : ℕ) (hp : constantCoeff P = 1) :
    Nonempty ((MvPolynomial (Fin m) R ⧸ relationsA P m) ≃ₐ[R] (R ⧸ relationsB P m)) := by
  classical
  let I := relationsA P m
  let J := relationsB P m
  let A := MvPolynomial (Fin m) R ⧸ I
  let B := R ⧸ J
  let q := Ideal.Quotient.mk I
  let b := Ideal.Quotient.mk J
  let a := algebraMap R A
  let D := P.invOfUnit 1
  have hD : P * D = 1 := mul_invOfUnit _ _ hp
  let v (i : Fin m) := b (coeff (i.val+1) D)
  let ev : MvPolynomial (Fin m) R →ₐ[R] B := MvPolynomial.aeval v
  have hb : chern v = PowerSeries.map b D := by
    ext n
    cases n with
    | zero => simp [chern, D, coeff_zero_eq_constantCoeff, constantCoeff_invOfUnit]
    | succ j =>
      by_cases h : j < m
      · simp [chern, h, v]
      · simp only [chern, coeff_mk, dif_neg h, coeff_map]
        symm
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.subset_span
        refine ⟨j-m, ?_⟩
        change coeff (m+1+(j-m)) D = coeff (j+1) D
        rw [show m+1+(j-m) = j+1 by omega]
  have hev : PowerSeries.map ev.toRingHom (full P m) = 1 := by
    have hc : ev.toRingHom.comp MvPolynomial.C = b := by ext x; exact ev.commutes x
    simp only [full, map_mul, twice, hc, map_chern]
    change PowerSeries.map b P * chern (fun i => ev (MvPolynomial.X i)) = 1
    simp only [ev, MvPolynomial.aeval_X, hb, ← map_mul, hD, map_one]
  let F : A →ₐ[R] B := Ideal.Quotient.liftₐ I ev (liftable ev.toRingHom _ (by
    intro n
    change ev.toRingHom (coeff n (full P m - 1)) = 0
    rw [← coeff_map, map_sub, hev, map_one, sub_self, map_zero]))
  have hfull : PowerSeries.map q (full P m) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one (PowerSeries.map q), ← map_sub]
    ext n
    rw [coeff_map, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n,rfl⟩)
  have ha : PowerSeries.map a P * chern (fun i => q (MvPolynomial.X i)) = 1 := by
    have hc : q.comp MvPolynomial.C = a := by
      ext x
      exact (Ideal.Quotient.mkₐ R I).commutes x
    simpa only [full, map_mul, twice, hc, map_chern] using hfull
  have hinv : PowerSeries.map a D = chern (fun i => q (MvPolynomial.X i)) := by
    calc
      _ = PowerSeries.map a D * (PowerSeries.map a P * chern (fun i => q (MvPolynomial.X i))) := by rw [ha, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, mul_comm D, hD, map_one, one_mul]
  let G : B →ₐ[R] A := Ideal.Quotient.liftₐ J (Algebra.ofId R A) (liftable a _ (by
    intro j
    change a (coeff (m+1+j) D) = 0
    rw [← coeff_map, hinv, show m+1+j = (m+j)+1 by omega]
    simp [chern, show ¬ m+j < m by omega]))
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext R
    exact AlgHom.ext fun x => (F.comp G).commutes x
  · apply Ideal.Quotient.algHom_ext R
    apply MvPolynomial.algHom_ext
    intro i
    change G (ev (MvPolynomial.X i)) = q (MvPolynomial.X i)
    simp only [ev, MvPolynomial.aeval_X]
    change a (coeff (i.val+1) D) = _
    rw [← coeff_map, hinv]
    simp [chern, i.isLt]

theorem OMA.solution : type_of% @OMA.S_mo_273661.main := by
  intro ds m _ _ _
  exact elimBlock _ _ (total_zero ds)
