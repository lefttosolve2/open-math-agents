import OMAStatements.S_mo_48187
import Mathlib

open Matrix
open scoped MatrixGroups
namespace Ref48187

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
variable {R : Type*} [CommRing R]

private lemma traceInv (A : SL(2,R)) : (A : M R) + (A⁻¹ : SL(2,R)).val = trace (A : M R) • (1 : M R) := by
  let a : M R := A.val
  have hi : (A⁻¹ : SL(2,R)).val = !![a 1 1, -a 0 1; -a 1 0, a 0 0] := by
    rw [SpecialLinearGroup.SL2_inv_expl]
    rfl
  change a + (A⁻¹ : SL(2,R)).val = trace a • (1 : M R)
  rw [hi]
  ext i j; fin_cases i <;> fin_cases j <;> simp [trace_fin_two, Matrix.add_apply, add_comm]


private lemma scalarComm (t : R) (A : M R) : Commute (t • (1 : M R)) A := by
  simp [Commute, SemiconjBy]

private lemma supportOfS3 (A B : SL(2,R)) (a3 : A*A*A = 1) (b2 : B*B = 1)
    (ba : B*A*B = A⁻¹) (ha : A ≠ 1) :
    ∃ t : R, IsIdempotentElem t ∧ (2 : R) * t = 0 ∧ t ≠ 0 := by
  let v : SL(2,R) →* M R := SpecialLinearGroup.coeMonoidHom
  let a := v A
  let b := v B
  let c := v A⁻¹
  have ha3 : a*a*a = 1 := by simpa [a, map_mul] using congrArg v a3
  have hb2 : b*b = 1 := by simpa [b, map_mul] using congrArg v b2
  have hba : b*a*b = c := by simpa [a, b, c, map_mul] using congrArg v ba
  have hca : c*a = 1 := by simp [a, c, ← map_mul]
  have hac : a*c = 1 := by simp [a, c, ← map_mul]
  have bi : B⁻¹ = B := by
    apply mul_right_cancel (b := B)
    rw [inv_mul_cancel, b2]
  have hB : b+b = trace b • (1 : M R) := by
    have hh := traceInv B
    rw [bi] at hh
    exact hh
  rw [← two_smul R b] at hB
  have comm := (scalarComm (trace b) a).eq
  rw [← hB, Matrix.smul_mul, Matrix.mul_smul] at comm
  have h1 : (2 : R) • c = (2 : R) • a := calc
    _ = ((2 : R) • (b*a)) * b := by rw [Matrix.smul_mul, hba]
    _ = ((2 : R) • (a*b)) * b := by rw [comm]
    _ = _ := by rw [Matrix.smul_mul, mul_assoc, hb2, mul_one]
  have h2 : (2 : R) • a = (2 : R) • (1 : M R) := calc
    _ = (((2 : R) • c) * a) * a := by simp [hca]
    _ = (((2 : R) • a) * a) * a := by rw [h1]
    _ = _ := by rw [Matrix.smul_mul, Matrix.smul_mul, ha3]
  let D := a - (1 : M R)
  let t := trace D
  have hD : (2 : R) • D = 0 := by
    change (2 : R) • (a - 1) = 0
    rw [smul_sub, h2, sub_self]
  have htA : a + c = trace a • (1 : M R) := traceInv A
  have hcy : a*a+a+1 = (trace a + 1) • a := calc
    _ = (a+c)*a + a := by rw [add_mul, hca]; abel
    _ = _ := by rw [htA, Matrix.smul_mul, one_mul, add_smul, one_smul]
  have hmul : (a*a+a+1)*D = 0 := by
    change (a*a+a+1)*(a-1) = 0
    rw [mul_sub, mul_one, add_mul, add_mul, ha3, one_mul]
    abel
  have hmul' : (trace a+1) • D = 0 := by
    have hh : c * ((a*a+a+1)*D) = 0 := by rw [hmul, mul_zero]
    rw [hcy, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc c a D, hca, one_mul] at hh
    exact hh
  have htr : trace a + 1 = 2 + 1 + t := by
    simp [t, D, Matrix.trace_sub, Matrix.trace_fin_two]
    ring
  rw [htr, add_smul, add_smul, hD, one_smul, zero_add] at hmul'
  have htD : t • D = D := by
    rw [← neg_eq_of_add_eq_zero_right hmul']
    exact neg_eq_of_add_eq_zero_left (by simpa [two_smul] using hD)
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [IsIdempotentElem, t, trace_smul] using congrArg trace htD
  · simpa [t, trace_smul] using congrArg trace hD
  · intro h; apply ha; apply Subtype.ext
    have hd0 : D = 0 := by simpa [h] using htD.symm
    exact sub_eq_zero.mp hd0
variable {R : Type*} [CommRing R]

private lemma upperFormula (C X : M R) (h : Commute C X) :
    C 0 1 • X = X 0 1 • C + (C 0 1 * X 0 0 - X 0 1 * C 0 0) • (1 : M R) := by
  have e00 := congrFun (congrFun h.eq 0) 0
  have e01 := congrFun (congrFun h.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
  have h00 : C 0 1 * X 1 0 = X 0 1 * C 1 0 := by linear_combination e00
  have h01 : C 0 1 * (X 1 1 - X 0 0) = (C 1 1 - C 0 0) * X 0 1 := by
    linear_combination e01
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply] <;>
    norm_num
  · exact mul_comm _ _
  · exact h00
  · linear_combination h01

variable [IsDomain R]

private lemma upperCentralizer (C X Y : M R) (hx : Commute C X) (hy : Commute C Y)
    (hb : C 0 1 ≠ 0) : Commute X Y := by
  have hy' := upperFormula C Y hy
  have h := congrArg (fun W : M R => X * W - W * X) hy'
  have hc := hx.eq
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, one_mul, hc] at h
  have h' : C 0 1 • (X * Y - Y * X) = 0 := by
    rw [smul_sub, h, sub_self]
  apply sub_eq_zero.mp
  ext i j
  have he := congrFun (congrFun h' i) j
  exact (mul_eq_zero.mp he).resolve_left hb

private lemma diagonalCommute (C X : M R) (hc₁ : C 0 1 = 0) (hc₂ : C 1 0 = 0)
    (hd : C 0 0 ≠ C 1 1) (h : Commute C X) : X 0 1 = 0 ∧ X 1 0 = 0 := by
  have e01 := congrFun (congrFun h.eq 0) 1
  have e10 := congrFun (congrFun h.eq 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hc₁, hc₂, zero_mul, mul_zero, zero_add, add_zero] at e01 e10
  have h1 : (C 0 0 - C 1 1) * X 0 1 = 0 := by linear_combination e01
  have h2 : (C 0 0 - C 1 1) * X 1 0 = 0 := by linear_combination -e10
  exact ⟨(mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hd),
    (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hd)⟩

private lemma nonscalarCentralizer (C X Y : M R) (hx : Commute C X) (hy : Commute C Y)
    (hn : ¬ ∃ t : R, C = t • (1 : M R)) : Commute X Y := by
  by_cases hu : C 0 1 = 0
  · by_cases hl : C 1 0 = 0
    · have hd : C 0 0 ≠ C 1 1 := by
        intro h; apply hn; refine ⟨C 0 0, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hu, hl, h]
      obtain ⟨x₁,x₂⟩ := diagonalCommute C X hu hl hd hx
      obtain ⟨y₁,y₂⟩ := diagonalCommute C Y hu hl hd hy
      show X * Y = Y * X
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, x₁, x₂, y₁, y₂, mul_comm]
    · have tx : Commute C.transpose X.transpose :=
        (by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hx.eq.symm :
          C.transpose * X.transpose = X.transpose * C.transpose)
      have ty : Commute C.transpose Y.transpose :=
        (by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hy.eq.symm :
          C.transpose * Y.transpose = Y.transpose * C.transpose)
      have h := upperCentralizer C.transpose X.transpose Y.transpose tx ty hl
      exact (by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h.eq.symm : X * Y = Y * X)
  · exact upperCentralizer C X Y hx hy hu
section Obstruction
open scoped commutatorElement
variable {R : Type} [CommRing R]

private lemma mulSubEntries (J : Ideal R) (X Y : SL(2,R))
    (hx : ∀ i j, (X.val - (1 : M R)) i j ∈ J)
    (hy : ∀ i j, (Y.val - (1 : M R)) i j ∈ J) :
    ∀ i j, ((⁅X,Y⁆ : SL(2,R)).val - (1 : M R)) i j ∈ J*J := by
  let v : SL(2,R) →* M R := SpecialLinearGroup.coeMonoidHom
  let x := v X
  let y := v Y
  let a := v X⁻¹
  let b := v Y⁻¹
  let U := x - 1
  let V := y - 1
  have hxy : x*y-y*x = U*V-V*U := by
    change x*y-y*x = (x-1)*(y-1)-(y-1)*(x-1)
    noncomm_ring
  have hu i j : (U*V - V*U) i j ∈ J*J := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact Ideal.sub_mem _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hx i k) (hy k j))
      (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hy i k) (hx k j))
  have rightMul (A B : M R) (hA : ∀ i j, A i j ∈ J*J) :
      ∀ i j, (A*B) i j ∈ J*J := by
    intro i j; rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hA i k)
  have ih : y*x*a*b = 1 := by
    change v Y * v X * v X⁻¹ * v Y⁻¹ = 1
    simp [← map_mul]
  have cm : (⁅X,Y⁆ : SL(2,R)).val = x*y*a*b := by
    change v ⁅X,Y⁆ = _
    simp [commutatorElement_def, map_mul, x, y, a, b]
  have hh : (⁅X,Y⁆ : SL(2,R)).val - (1 : M R) = (U*V-V*U)*a*b := by
    rw [← hxy, sub_mul, sub_mul, ih, cm]
  rw [hh]
  exact rightMul _ _ (rightMul _ _ hu)

private lemma rootsDieDomain {S : Type} [CommRing S] [IsDomain S] (X : Fin 6 → SL(2,S))
    (a b : Fin 6 → Fin 6) (hc : ∀ k, ⁅X (a k), X (b k)⁆ = X k)
    (ha : ∀ k, Commute (X k) (X (a k))) (hb : ∀ k, Commute (X k) (X (b k))) :
    ∀ k, X k = 1 := by
  let v : SL(2,S) →* M S := SpecialLinearGroup.coeMonoidHom
  have scalar (k : Fin 6) : ∃ t : S, v (X k) = t • (1 : M S) := by
    by_contra hn
    have h := nonscalarCentralizer (v (X k)) (v (X (a k))) (v (X (b k)))
      ((ha k).map v) ((hb k).map v) hn
    have co : Commute (X (a k)) (X (b k)) := by
      show X (a k) * X (b k) = X (b k) * X (a k)
      apply Subtype.ext
      exact h.eq
    exact hn ⟨1, by rw [← hc k, co.commutator_eq, map_one, one_smul]⟩
  intro k
  rw [← hc k]
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply Subtype.ext
  change v (X (a k)) * v (X (b k)) = v (X (b k)) * v (X (a k))
  obtain ⟨t, ht⟩ := scalar (a k)
  rw [ht]
  exact (scalarComm t (v (X (b k)))).eq

private lemma rootsDie (X : Fin 6 → SL(2,R)) (a b : Fin 6 → Fin 6)
    (hc : ∀ k, ⁅X (a k), X (b k)⁆ = X k)
    (ha : ∀ k, Commute (X k) (X (a k))) (hb : ∀ k, Commute (X k) (X (b k))) :
    ∀ k, X k = 1 := by
  let d (p : Fin 6 × Fin 2 × Fin 2) : R := (X p.1).val p.2.1 p.2.2 - (1 : M R) p.2.1 p.2.2
  let J := Ideal.span (Set.range d)
  have gen k i j : d (k,i,j) ∈ J := Ideal.subset_span ⟨(k,i,j),rfl⟩
  have dj : J ≤ nilradical R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨k,i,j⟩,rfl⟩
    apply mem_nilradical.mpr
    apply nilpotent_iff_mem_prime.mpr
    intro P hP
    let _ : P.IsPrime := hP
    let f := SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk P)
    let Q := X |> fun Y => f ∘ Y
    have hq := rootsDieDomain Q a b
      (fun k => by simpa only [Q, Function.comp_apply, map_commutatorElement] using congrArg f (hc k))
      (fun k => (ha k).map f) (fun k => (hb k).map f) k
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hv := congrArg (fun A : SL(2,R ⧸ P) => A.val i j) hq
    change Ideal.Quotient.mk P ((X k).val i j) = (1 : M (R ⧸ P)) i j at hv
    let fM : M R →+* M (R ⧸ P) := (Ideal.Quotient.mk P).mapMatrix
    have hv1 : (1 : M (R ⧸ P)) i j = Ideal.Quotient.mk P ((1 : M R) i j) :=
      congrFun (congrFun fM.map_one.symm i) j
    rw [hv1] at hv
    change Ideal.Quotient.mk P ((X k).val i j - (1 : M R) i j) = 0
    rw [map_sub, hv, sub_self]
  have fg : J.FG := Submodule.fg_span (Set.finite_range d)
  obtain ⟨n, hn⟩ := fg.isNilpotent_iff_le_nilradical.mpr dj
  have hle : J ≤ J*J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨k,i,j⟩,rfl⟩
    have hh := mulSubEntries J (X (a k)) (X (b k)) (gen (a k)) (gen (b k)) i j
    rwa [hc k] at hh
  have he : J*J = J := le_antisymm Ideal.mul_le_left hle
  have hp : ∀ m : ℕ, J^(m+1) = J := by
    intro m
    induction m with
    | zero => exact pow_one J
    | succ m ih => rw [pow_succ, ih, he]
  have hz : J = 0 := by
    rw [← hp n, pow_succ, hn, zero_mul]
  intro k
  apply Subtype.ext
  ext i j
  apply sub_eq_zero.mp
  have h := gen k i j
  rw [hz] at h
  exact (Submodule.mem_bot R).mp h
end Obstruction

abbrev P3 := Equiv.Perm (Fin 3)
private def signR (R : Type) [CommRing R] (p : P3) : R := (↑(Equiv.Perm.sign p) : ℤ)

private lemma signR_mul (R : Type) [CommRing R] (p q : P3) :
    signR R (p*q) = signR R p * signR R q := by
  simp [signR, Equiv.Perm.sign_mul]

private lemma signR_one (R : Type) [CommRing R] : signR R 1 = 1 := by simp [signR]

private lemma signR_sq (R : Type) [CommRing R] (p : P3) : signR R p * signR R p = 1 := by
  have h : signR R p⁻¹ = signR R p := by simp [signR, Equiv.Perm.sign_inv]
  calc
    _ = signR R p⁻¹ * signR R p := by rw [h]
    _ = 1 := by rw [← signR_mul, inv_mul_cancel, signR_one]

private def signed (R : Type) [CommRing R] : P3 →* SL(3,R) where
  toFun p := ⟨signR R p • permMatrixHom p, by
    rw [det_smul, Fintype.card_fin]
    change signR R p ^ 3 * (p⁻¹.permMatrix R).det = 1
    rw [det_permutation, Equiv.Perm.sign_inv]
    change signR R p ^ 3 * signR R p = 1
    calc
      _ = (signR R p * signR R p) * (signR R p * signR R p) := by ring
      _ = 1 := by rw [signR_sq, mul_one]⟩
  map_one' := by apply Subtype.ext; change signR R 1 • permMatrixHom 1 = 1; simp [signR_one]
  map_mul' p q := by
    apply Subtype.ext
    change signR R (p*q) • permMatrixHom (p*q) =
      (signR R p • permMatrixHom p) * (signR R q • permMatrixHom q)
    rw [signR_mul, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma signed_injective (R : Type) [CommRing R] [Nontrivial R] :
    Function.Injective (signed R) := by
  intro p q h
  have h' : (signR R p • p⁻¹.permMatrix R) = (signR R q • q⁻¹.permMatrix R) :=
    congrArg Subtype.val h
  have hin : p⁻¹ = q⁻¹ := by
    apply Equiv.ext
    intro i
    have hi := congrFun (congrFun h' i) (p⁻¹ i)
    rw [Matrix.smul_apply, Matrix.smul_apply, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_apply, PEquiv.toMatrix_toPEquiv_apply] at hi
    by_contra hn
    change (Equiv.symm p) i ≠ (Equiv.symm q) i at hn
    simp [hn] at hi
    have hp := signR_sq R p
    rw [hi, zero_mul] at hp
    exact zero_ne_one hp
  exact inv_injective hin

private lemma embedTwoFactor (R : Type) [CommRing R] {e : R}
    (he : IsIdempotentElem e) (h2 : (2 : R)*e = 0) (hn : e ≠ 0) :
    ∃ f : SL(3,ZMod 2) →* SL(3,R), Function.Injective f := by
  let I : Ideal R := Ideal.span {e}
  let J : Ideal R := Ideal.span {1-e}
  let Q := R ⧸ J
  let m : R →+* Q := Ideal.Quotient.mk J
  have nek : m 1 ≠ 0 := by
    intro h
    have hJ : (1 : R) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hJ
    have hh := congrArg (fun x => e*x) hr
    have h0 : e*(1-e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    rw [mul_left_comm, h0, mul_zero, mul_one] at hh
    exact hn hh.symm
  let : Nontrivial Q := ⟨⟨1,0,by simpa only [map_one] using nek⟩⟩
  have hJe : m (1-e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hm : m e = 1 := by simpa using (sub_eq_zero.mp (by simpa only [map_sub, map_one] using hJe)).symm
  have hq : (2 : Q) = 0 := by
    have hh := congrArg m h2
    simpa only [map_mul, map_ofNat, hm, mul_one, map_zero] using hh
  let : CharP Q 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr hq
  let z : ZMod 2 →+* Q := ZMod.castHom (dvd_refl 2) Q
  let E : R ≃ₐ[R] (R ⧸ I) × Q :=
    AlgEquiv.prodQuotientOfIsIdempotentElem R he he.one_sub (by ring) (by rw [mul_sub, mul_one, he.eq, sub_self])
  let L (g : SL(3,ZMod 2)) : Matrix (Fin 3) (Fin 3) ((R ⧸ I) × Q) :=
    fun i j => ((1 : Matrix (Fin 3) (Fin 3) (R ⧸ I)) i j, z (g.val i j))
  let f := RingHom.fst (R ⧸ I) Q
  let s := RingHom.snd (R ⧸ I) Q
  let fm : Matrix (Fin 3) (Fin 3) ((R ⧸ I) × Q) →+* _ := f.mapMatrix
  let sm : Matrix (Fin 3) (Fin 3) ((R ⧸ I) × Q) →+* _ := s.mapMatrix
  let zm : Matrix (Fin 3) (Fin 3) (ZMod 2) →+* _ := z.mapMatrix
  have hf (g : SL(3,ZMod 2)) : fm (L g) = 1 := rfl
  have hs (g : SL(3,ZMod 2)) : sm (L g) = zm g.val := rfl
  have both {X Y : Matrix (Fin 3) (Fin 3) ((R ⧸ I) × Q)}
      (h1 : fm X = fm Y) (h2 : sm X = sm Y) : X = Y := by
    apply Matrix.ext
    intro i j
    exact Prod.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  let lift : SL(3,ZMod 2) →* SL(3,(R ⧸ I) × Q) := {
    toFun := fun g => ⟨L g, by
      apply Prod.ext
      · change f (L g).det = 1
        rw [f.map_det]
        change (fm (L g)).det = 1
        rw [hf, Matrix.det_one]
      · change s (L g).det = 1
        rw [s.map_det]
        change (sm (L g)).det = 1
        rw [hs]
        change (z.mapMatrix g.val).det = 1
        rw [← z.map_det, g.prop, map_one]⟩
    map_one' := by
      apply Subtype.ext
      change L 1 = 1
      apply both
      · rw [hf, map_one]
      · rw [hs]
        change zm 1 = sm 1
        rw [map_one, map_one]
    map_mul' := by
      intro g h
      apply Subtype.ext
      change L (g*h) = L g * L h
      apply both
      · rw [map_mul, hf, hf, hf, one_mul]
      · rw [map_mul, hs, hs, hs]
        change zm (g.val*h.val) = zm g.val * zm h.val
        exact zm.map_mul _ _ }
  refine ⟨(SpecialLinearGroup.map E.symm.toRingHom).comp lift, ?_⟩
  intro g h hgh
  apply Subtype.ext
  ext i j
  have hh := congrArg (fun X : SL(3,R) => E (X.val i j)) hgh
  apply (ZMod.castHom_injective (R := Q))
  change E (E.symm (_, z (g.val i j))) = E (E.symm (_, z (h.val i j))) at hh
  exact congrArg Prod.snd (by simpa only [AlgEquiv.apply_symm_apply] using hh)

open scoped commutatorElement

private def roots : Fin 6 → SL(3,ZMod 2) :=
  ![SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) 1,
    SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 2 by decide) 1,
    SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 0 by decide) 1,
    SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 2 by decide) 1,
    SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 0 by decide) 1,
    SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 1 by decide) 1]

private def leftRoot : Fin 6 → Fin 6 := ![1,0,3,2,5,4]
private def rightRoot : Fin 6 → Fin 6 := ![5,3,4,1,2,0]

private lemma root_commutator (k : Fin 6) : ⁅roots (leftRoot k), roots (rightRoot k)⁆ = roots k := by
  fin_cases k <;> decide

private lemma root_commute_left (k : Fin 6) : Commute (roots k) (roots (leftRoot k)) := by
  show roots k * roots (leftRoot k) = roots (leftRoot k) * roots k
  fin_cases k <;> decide

private lemma root_commute_right (k : Fin 6) : Commute (roots k) (roots (rightRoot k)) := by
  show roots k * roots (rightRoot k) = roots (rightRoot k) * roots k
  fin_cases k <;> decide

private lemma root_nontrivial : roots 0 ≠ 1 := by decide

private def p : P3 := Equiv.swap 0 1 * Equiv.swap 1 2
private def q : P3 := Equiv.swap 0 1

private lemma p_cubed : p*p*p = 1 := by decide
private lemma q_squared : q*q = 1 := by decide
private lemma p_conj : q*p*q = p⁻¹ := by decide
private lemma p_ne : p ≠ 1 := by decide

private theorem noSameFiniteGroups (R : Type) [CommRing R] [Nontrivial R]
    (same : ∀ (F : Type) [Group F] [Finite F],
      (∃ f : F →* SL(3,R), Function.Injective f) ↔
      (∃ f : F →* SL(2,R), Function.Injective f)) : False := by
  obtain ⟨f, hf⟩ := (same P3).mp ⟨signed R, signed_injective R⟩
  obtain ⟨e, he, he2, hene⟩ := supportOfS3 (f p) (f q)
    (by rw [← map_mul, ← map_mul, p_cubed, map_one])
    (by rw [← map_mul, q_squared, map_one])
    (by rw [← map_mul, ← map_mul, p_conj, map_inv])
    (fun hh => p_ne (hf (hh.trans f.map_one.symm)))
  obtain ⟨j, hj⟩ := embedTwoFactor R he he2 hene
  obtain ⟨g, hg⟩ := (same SL(3,ZMod 2)).mp ⟨j,hj⟩
  let Y := g ∘ roots
  have hc (k : Fin 6) : ⁅Y (leftRoot k), Y (rightRoot k)⁆ = Y k := by
    have hh := congrArg (fun X : SL(3,ZMod 2) => g X) (root_commutator k)
    change g ⁅roots (leftRoot k), roots (rightRoot k)⁆ = g (roots k) at hh
    rw [map_commutatorElement] at hh
    exact hh
  have h := rootsDie Y leftRoot rightRoot hc
    (fun k => (root_commute_left k).map g) (fun k => (root_commute_right k).map g) 0
  exact root_nontrivial (hg (h.trans g.map_one.symm))
end Ref48187

/-- Signed permutations force a characteristic-two factor. Its six elementary
transvections cannot survive in a two-dimensional special linear group: their
commutator relations put their deviations first in a nilpotent ideal, then in its square. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48187.main) := by
  rintro ⟨R, hR, hnt, same⟩
  let _ : CommRing R := hR
  let _ : Nontrivial R := hnt
  exact Ref48187.noSameFiniteGroups R same
