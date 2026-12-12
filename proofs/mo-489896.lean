import OMAStatements.S_mo_489896
import Mathlib

-- Problem: mo-489896
-- Upstream: https://mathoverflow.net/questions/489896
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_489896
open LinearMap
noncomputable section

abbrev V (n : ℕ) := Fin (n+1) → ℤ
def s (n : ℕ) := (-1 : ℤ)^n
lemma ss (n : ℕ) : s n * s n = 1 := by
  unfold s
  rw [← mul_pow]
  simp
lemma sn (n : ℕ) : s (n+1) = -s n := by simp [s, pow_succ]
lemma sc (n : ℕ) : s n ^ (n+1) = 1 := by
  unfold s
  rw [← pow_mul]
  exact (show Even (n * (n+1)) from by
    rcases Nat.even_or_odd n with h|h
    · exact h.mul_right _
    · exact Even.mul_left (by simpa using h.add_one) _).neg_one_pow

def w (n : ℕ) : V n →ₗ[ℤ] ℤ where
  toFun x := ∑ i, s n ^ i.val * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

def e (n : ℕ) (i : Fin (n+1)) : V n := Pi.single i 1
lemma we (n : ℕ) (i : Fin (n+1)) : w n (e n i) = s n ^ i.val := by
  simp [w, e, Pi.single_apply]
lemma ws (n : ℕ) : Function.Surjective (w n) := by
  intro z
  exact ⟨z • e n 0, by rw [map_smul, we]; simp⟩

lemma wk (n : ℕ) (t : V n →ₗ[ℤ] V n)
    (ht : ∀ x j, t x j = s n * x ⟨(j.val+n)%(n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩) :
    range (LinearMap.id - t) = ker (w n) := by
  have shift (i : Fin (n+1)) :
      t (e n i) = s n • e n ⟨(i.val+1)%(n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    funext j
    rw [ht]
    simp only [e, Pi.single_apply, Pi.smul_apply, smul_eq_mul, Fin.ext_iff]
    have h : (j.val+n)%(n+1) = i.val ↔ j.val = (i.val+1)%(n+1) := by
      by_cases hj : j.val = 0
      · rw [hj, zero_add, Nat.mod_eq_of_lt (by omega : n < n+1)]
        by_cases hi : i.val = n
        · simp [hi]
        · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)]
          omega
      · rw [Nat.mod_eq_sub_mod (by omega : n+1 ≤ j.val+n),
            Nat.mod_eq_of_lt (by omega : j.val+n-(n+1) < n+1)]
        by_cases hi : i.val = n
        · rw [hi, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)]
          omega
    simp [h]
  apply le_antisymm
  · have H : (w n).comp t = w n := by
      apply (Pi.basisFun ℤ (Fin (n+1))).ext
      intro i
      rw [Pi.basisFun_apply]
      change w n (t (e n i)) = w n (e n i)
      rw [shift, map_smul, we, we, smul_eq_mul]
      change s n * s n ^ ((i.val+1)%(n+1)) = s n ^ i.val
      by_cases hi : i.val = n
      · rw [hi, Nat.mod_self, pow_zero, mul_one]
        have a := sc n
        rw [pow_succ] at a
        linear_combination s n ^ n * ss n - s n * a
      · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n+1), pow_succ]
        linear_combination s n ^ i.val * ss n
    rintro _ ⟨x,rfl⟩
    rw [mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_eq_zero]
    exact congrArg (fun f : V n →ₗ[ℤ] ℤ => f x) H.symm
  · let P := range (LinearMap.id - t)
    let q := P.mkQ
    have rel (i : Fin (n+1)) : q (e n i) = (s n ^ i.val) • q (e n 0) := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have a : q (e n i.castSucc) = q (t (e n i.castSucc)) :=
          (Submodule.Quotient.eq P).mpr ⟨e n i.castSucc,rfl⟩
        simp only [shift, map_smul, Fin.val_castSucc, Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)] at a
        rw [Fin.val_succ, pow_succ', mul_smul, ← Fin.val_castSucc i, ← ih, a, ← mul_smul, ss, one_smul]
        rfl
    have H : q = (LinearMap.id.smulRight (q (e n 0))).comp (w n) := by
      apply (Pi.basisFun ℤ (Fin (n+1))).ext
      intro i
      rw [Pi.basisFun_apply]
      change q (e n i) = w n (e n i) • q (e n 0)
      rw [we, rel]
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change q x = 0
    rw [H, comp_apply, show w n x = 0 from hx, map_zero]

def A (m : ℕ) := ∑ i ∈ Finset.range m, s i
lemma As (m : ℕ) : A (m+1) = A m + s m := Finset.sum_range_succ _ _
lemma Ad (m : ℕ) : 2 * A m = 1 - s m := by
  induction m with
  | zero => simp [A,s]
  | succ m ih => rw [As,sn]; omega
lemma alt (n j : ℕ) (hj : j ≤ n) (a b : ℤ) :
    (∑ i : Fin (n+2), (s i.val * (if i.val < j+1 then a else 0) +
      s i.val * (if j ≤ i.val ∧ i.val < n+1 then b else 0))) =
      A (j+1)*a + (A (n+1)-A j)*b := by
  rw [Finset.sum_add_distrib]
  simp only [mul_ite, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j+1 then s i*a else 0),
      Fin.sum_univ_eq_sum_range (fun i => if j ≤ i ∧ i < n+1 then s i*b else 0),
      ← Finset.sum_filter, ← Finset.sum_filter]
  have h₁ : (Finset.range (n+2)).filter (fun i => i < j+1) = Finset.range (j+1) := by
    ext; simp; omega
  have h₂ : (Finset.range (n+2)).filter (fun i => j ≤ i ∧ i < n+1) = Finset.Ico j (n+1) := by
    ext; simp; omega
  rw [h₁,h₂, ← Finset.sum_mul, ← Finset.sum_mul,
    show A (n+1) - A j = ∑ i ∈ Finset.Ico j (n+1), s i from
      sub_eq_iff_eq_add'.mpr (Finset.sum_range_add_sum_Ico s (by omega)).symm]
  rfl

lemma coeff (n i : ℕ) :
    s n ^ i * s n * A i + s n ^ i * (A (n+2)-A i) =
    A (n+2) * s (n+1)^i := by
  have h := Ad (n+2)
  rw [sn,sn,neg_neg] at h
  have d := ss n
  rcases mul_eq_zero.mp (show (s n - 1)*(s n + 1) = 0 by linear_combination d) with p|p
  · have u : s n = 1 := by omega
    rw [u, show A (n+2) = 0 by omega]
    ring
  · have u : s n = -1 := by omega
    rw [sn,u,neg_neg,one_pow,show A (n+2) = 1 by omega]
    change s i * (-1) * A i + s i * (1-A i) = 1 * 1
    linear_combination -s i * Ad i + ss i

lemma raw (n : ℕ) (x : V (n+1)) (y : V n)
    (hy : ∀ j : Fin (n+1), y j = 
            (∑ i : Fin (n + 2),
              ((-1 : ℤ) ^ i.1 *
                (if i.1 < j.1 + 1 then
                  (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ else 0)
                 else 0) +
               (-1 : ℤ) ^ i.1 *
                (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ else 0))) +
            (-1 : ℤ) ^ (n + 1) *
              (if j.1 = 0 then x ⟨0, Nat.succ_pos _⟩ + x ⟨n + 1, Nat.lt_succ_self _⟩
               else x ⟨j.1, by omega⟩)) :
    w n y = A (n+2) * w (n+1) x := by
  let F (i : Fin (n+2)) := s n ^ i.val * s n * A i.val * x i
  let G (i : Fin (n+2)) := s n ^ i.val * (A (n+2)-A i.val) * x i
  have H (j : Fin (n+1)) : s n ^ j.val * y j =
      F j.succ + G j.castSucc + (if j = 0 then s (n+1) * x (Fin.last (n+1)) else 0) := by
    rw [hy]
    simp only [dif_pos (by omega : j.val+1 < n+2)]
    erw [alt n j.val (by omega) (x j.succ) (x j.castSucc)]
    change _ * (_ + s (n+1) * (if j.val = 0 then x 0 + x (Fin.last (n+1)) else x j.castSucc)) = _
    simp only [F,G,Fin.val_succ,Fin.val_castSucc,pow_succ, show ∀ z : ℤ, z * s n * s n = z from fun z => by rw [mul_assoc, ss, mul_one], As (n+1)]
    by_cases hj : j = 0
    · subst j
      simp only [Fin.val_zero, if_true, pow_zero, Fin.castSucc_zero]
      ring
    · rw [if_neg hj, if_neg (show j.val ≠ 0 from fun h => hj (Fin.ext h))]
      ring
  have f : F 0 = 0 := by simp [F,A]
  have g : G (Fin.last (n+1)) = s (n+1) * x (Fin.last (n+1)) := by
    simp [G, sc, As (n+1)]
  change (∑ j, s n ^ j.val * y j) = A (n+2) * ∑ i, s (n+1)^i.val * x i
  simp_rw [H]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  calc
    _ = (∑ i, F i) + ∑ i, G i := by
      rw [Fin.sum_univ_succ F, Fin.sum_univ_castSucc G, f, g]; ring
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold F G
      rw [← add_mul, coeff, mul_assoc]

variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
def QE (P : Submodule ℤ M) (f : M →ₗ[ℤ] N) (hs : Function.Surjective f)
    (h : P = ker f) : (M ⧸ P) ≃ₗ[ℤ] N :=
  (P.quotEquivOfEq _ h).trans (f.quotKerEquivOfSurjective hs)

lemma Qzero (P : Submodule ℤ M) (h : ∀ x ∈ P, x = 0) : Nonempty ((M ⧸ P) ≃+ M) := by
  refine ⟨(QE P LinearMap.id (fun x => ⟨x,rfl⟩) ?_).toAddEquiv⟩
  ext x
  exact ⟨h x, fun hx => (show x = 0 from hx).symm ▸ P.zero_mem⟩

lemma Qsub (f : M →ₗ[ℤ] N) (g : L →ₗ[ℤ] M)
    (h : ∀ x, f x = 0 → ∃ y, g y = x) :
    Subsingleton (ker f ⧸ (range g).comap (ker f).subtype) := by
  have z : ∀ x : ker f ⧸ (range g).comap (ker f).subtype, x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ y => exact (Submodule.Quotient.mk_eq_zero _).mpr (h y y.property)
  exact ⟨fun x y => (z x).trans (z y).symm⟩

lemma weight (P : ∀ n, Submodule ℤ (V n)) (hp : ∀ n, P n = ker (w n))
    (d : ∀ n, V (n+1) →ₗ[ℤ] V n)
    (hd : ∀ n x, w n (d n x) = A (n+2) * w (n+1) x) :
    ∃ b : ∀ n, (V (n+1) ⧸ P (n+1)) →ₗ[ℤ] (V n ⧸ P n),
      (∀ n x, b n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d n x)) ∧
      (∀ n x, b n (b (n+1) x) = 0) ∧
      Nonempty (((V 0 ⧸ P 0) ⧸ range (b 0)) ≃+ ℤ) ∧
      (∀ n, Subsingleton (ker (b n) ⧸ (range (b (n+1))).comap (ker (b n)).subtype)) := by
  let E := fun n => QE (P n) (w n) (ws n) (hp n)
  let b := fun n => (E n).symm.toLinearMap.comp (A (n+2) • (E (n+1)).toLinearMap)
  have he (n) (x : V n) : E n (Submodule.Quotient.mk x) = w n x := rfl
  have hb (n x) : E n (b n x) = A (n+2) * E (n+1) x := by simp [b]
  have ha (n : ℕ) : (A (n+2) = 0 ∧ A (n+3) = 1) ∨ (A (n+2) = 1 ∧ A (n+3) = 0) := by
    have u := Ad (n+2)
    have v := Ad (n+3)
    rw [sn] at v
    rcases mul_eq_zero.mp (show (s (n+2)-1)*(s (n+2)+1) = 0 by linear_combination ss (n+2)) with h|h <;> omega
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro n x
    apply (E n).injective
    rw [hb, he, he, hd]
  · intro n x
    apply (E n).injective
    rw [hb,hb,map_zero]
    rcases ha n with h|h <;> simp [h]
  · have z := Qzero (range (b 0)) (by
      rintro _ ⟨x,rfl⟩
      apply (E 0).injective
      rw [hb,map_zero,show A 2 = 0 by decide,zero_mul])
    exact ⟨z.some.trans (E 0).toAddEquiv⟩
  · intro n
    apply Qsub
    intro x hx
    rcases ha n with h|h
    · refine ⟨(E (n+2)).symm (E (n+1) x), (E (n+1)).injective ?_⟩
      rw [hb,h.2,one_mul,LinearEquiv.apply_symm_apply]
    · refine ⟨0, ?_⟩
      have u := hb n x
      rw [hx,map_zero,h.1,one_mul] at u
      rw [map_zero]
      exact (E (n+1)).injective ((map_zero _).trans u)

def B (n : ℕ) := range ((1 - s n) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
lemma be (k : ℕ) (x : ℤ) : x ∈ B (2*k) ↔ x = 0 := by
  simp [B,s,pow_mul]
lemma bo (k : ℕ) (x : ℤ) : x ∈ B (2*k+1) ↔ ∃ z : ℤ, 2*z = x := by
  simp only [B,mem_range, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,s,pow_succ,pow_mul]
  norm_num

lemma base (k : ℕ) (b : ∀ n : ℕ, (ℤ ⧸ B (n+1)) →ₗ[ℤ] (ℤ ⧸ B n))
    (hb : ∀ n x, b n (Submodule.Quotient.mk x) =
      (B n).mkQ ((if Even (n+1) then (1 : ℤ) else 0) * x)) :
    Nonempty ((ker (b (2*k)) ⧸ (range (b (2*k+1))).comap (ker (b (2*k))).subtype) ≃+ PUnit) ∧
    Nonempty ((ker (b (2*k+1)) ⧸ (range (b (2*k+2))).comap (ker (b (2*k+1))).subtype) ≃+ ℤ) ∧
    Nonempty (((ℤ ⧸ B 0) ⧸ range (b 0)) ≃+ ℤ) := by
  have hz (n : ℕ) (hn : Even n) (x) : b n x = 0 := by
    induction x using Submodule.Quotient.induction_on with
    | _ y => rw [hb, if_neg (by simp [Nat.even_add_one, hn]), zero_mul, map_zero]
  have ho (x) : b (2*k+1) (Submodule.Quotient.mk x) = (B (2*k+1)).mkQ x := by
    rw [hb,if_pos (by exact ⟨k+1,by omega⟩), one_mul]
  refine ⟨?_,?_,?_⟩
  · have := Qsub (b (2*k)) (b (2*k+1)) (by
      intro x _
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ⟨Submodule.Quotient.mk z, ho z⟩)
    let : Unique (ker (b (2*k)) ⧸ (range (b (2*k+1))).comap (ker (b (2*k))).subtype) :=
      uniqueOfSubsingleton 0
    exact ⟨AddEquiv.ofUnique⟩
  · have q := Qzero ((range (b (2*k+2))).comap (ker (b (2*k+1))).subtype) (by
      intro x hx
      obtain ⟨y,hy⟩ := hx
      exact Subtype.ext (hy.symm.trans (hz _ ⟨k+1,by omega⟩ y)))
    let f : ℤ →ₗ[ℤ] ker (b (2*k+1)) :=
      ((B (2*k+2)).mkQ.comp ((2 : ℤ) • LinearMap.id)).codRestrict _ (by
        intro z
        change b (2*k+1) (Submodule.Quotient.mk (2*z)) = 0
        rw [ho, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, bo]
        exact ⟨z,rfl⟩)
    have bij : Function.Bijective f := by
      constructor
      · intro x y heq
        have h : 2*x-2*y ∈ B (2*k+2) :=
          (Submodule.Quotient.eq _).mp (congrArg Subtype.val heq)
        rw [show 2*k+2 = 2*(k+1) by omega, be] at h
        omega
      · rintro ⟨x,hx⟩
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [mem_ker,ho,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,bo] at hx
        obtain ⟨y,rfl⟩ := hx
        exact ⟨y,Subtype.ext rfl⟩
    exact ⟨q.some.trans (LinearEquiv.ofBijective f bij).symm.toAddEquiv⟩
  · have q := Qzero (range (b 0)) (by
      rintro _ ⟨y,rfl⟩
      exact hz 0 (by decide) y)
    exact ⟨q.some.trans (Qzero (B 0) (fun x => (be 0 x).mp)).some⟩

abbrev D := Fin 2 × Fin 2 → ℤ
abbrev T := Fin 2 × Fin 2 × Fin 2 → ℤ
lemma dual (t : D →ₗ[ℤ] D) (ht : ∀ x p, t x p = -x (p.2,p.1))
    (d : T →ₗ[ℤ] D)
    (hd : ∀ x, d x (0,0) = x (0,0,0) ∧ d x (0,1) = 0 ∧
      d x (1,0) = x (0,1,0) + x (0,0,1) + x (1,0,0) ∧
      d x (1,1) = 2*x (0,1,1)) :
    Nonempty (((D ⧸ range (LinearMap.id - t)) ⧸
      range ((Submodule.mkQ _).comp d)) ≃+ ZMod 2) := by
  let P := range (LinearMap.id - t)
  let f : D →ₗ[ℤ] ZMod 2 :=
    (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj (1,1))
  have fe (x : D) : f x = (x (1,1) : ZMod 2) := rfl
  have fk (x : D) : f x = 0 ↔ ∃ z : ℤ, x (1,1) = 2*z := by
    rw [fe,ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num [dvd_def]
  have h : P ≤ ker f := by
    rintro _ ⟨x,rfl⟩
    rw [mem_ker, fk]
    refine ⟨x (1,1), ?_⟩
    rw [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply,ht]
    ring
  let g := P.liftQ f h
  have ge (x : D) : g (Submodule.Quotient.mk x) = f x := rfl
  have gs : Function.Surjective g := by
    intro z
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z
    exact ⟨Submodule.Quotient.mk (fun _ => a),rfl⟩
  refine ⟨(QE _ g gs ?_).toAddEquiv⟩
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    change f (d y) = 0
    exact (fk _).mpr ⟨_,(hd y).2.2.2⟩
  · intro u hu
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective P u
    rw [mem_ker, ge, fk] at hu
    obtain ⟨z,hz⟩ := hu
    let y : T := fun p => if p = (0,0,0) then x (0,0) else
      if p = (0,0,1) then x (1,0)-x (0,1) else if p = (0,1,1) then z else 0
    let a : D := fun p => if p = (0,1) then x (0,1) else 0
    refine ⟨y, Eq.symm ((Submodule.Quotient.eq P).mpr ?_)⟩
    refine ⟨a,?_⟩
    obtain ⟨h0,h1,h2,h3⟩ := hd y
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.sub_apply,ht,h0,h1,h2,h3,hz,a,y]
end
end OMA.Aux_mo_489896

open OMA.Aux_mo_489896

theorem OMA.solution : type_of% @OMA.S_mo_489896.main := by
  refine ⟨?_,?_,?_⟩
  · intro k C b
    exact base k b (fun _ _ => rfl)
  · intro t C d
    exact weight (fun n => LinearMap.range (LinearMap.id - t n))
      (fun n => wk n (t n) (fun _ _ => rfl)) d (fun n x => raw n x _ (fun _ => rfl))
  · intro t C b d
    have h : ∀ x, b x = 0 := by
      intro x
      funext a
      simp only [b,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
      split_ifs <;> ring
    refine ⟨h, Qzero _ ?_, dual t (fun _ _ => rfl) d ?_⟩
    · rintro _ ⟨x,rfl⟩
      exact h x
    · intro x
      simp only [d,LinearMap.coe_mk,AddHom.coe_mk]
      refine ⟨?_,?_,?_,?_⟩ <;> ring
