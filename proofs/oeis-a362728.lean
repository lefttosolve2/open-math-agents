import OMAStatements.S_oeis_a362728
import Mathlib
/- Apéry supercongruences. The proof works simultaneously with A208675 and A108628.
The Euler transform and integral Dwork splitting follow @adammcarter (PR 215714,
crediting Daniel Whorlow). The two elementary seeds adapt @adammcarter (PR 221414,
including the A357506 Jacobsthal lemmas) and @Briggs599 (PR 240168, crediting
oeis-a362729.R1.H3.R1.H3.R1). Local changes include transfer to the common cubic
congruence and removal of the unused lower bound on p for the second seed.
PRs refer to https://github.com/lefttosolve2/open-math-agents/pulls. -/
section
namespace AperyDivision
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]
def A (t : R) : R[X][X] :=
  let n : R[X] := X-C t
  (X-C n)*(X-C n + C (C t))*(X+C n + 1)
def B (t v : R) : R[X][X] := X*((X+C (C t))^2 - C (C v)^2)
def T (t v : R) (Q : R[X][X]) : R[X][X] :=
  A t * Q.comp (X+1) - B t v * Q
theorem T_add (t v : R) (Q Q' : R[X][X]) :
    T t v (Q+Q') = T t v Q + T t v Q' := by
  simp only [T,add_comp]
  ring
theorem T_sub (t v : R) (Q Q' : R[X][X]) :
    T t v (Q-Q') = T t v Q - T t v Q' := by
  simp only [T,sub_comp]
  ring
theorem T_C_mul (t v : R) (e : R[X]) (Q : R[X][X]) :
    T t v (C e * Q) = C e * T t v Q := by
  simp only [T,mul_comp,C_comp]
  ring
theorem T_zero (t v : R) : T t v 0 = 0 := by simp [T]
theorem T_one (t v : R) :
    T t v 1 =
      C (1-X) * X^2 +
      C (-(X-C t)^2 - 2*(X-C t) + C t - C t^2 + C v^2) * X +
      C (((X-C t)^2 - (X-C t)*C t)*(X-C t+1)) := by
  simp only [T,A,B,one_comp,map_sub,map_add,map_one,map_neg,map_pow,map_mul,map_ofNat]
  ring
theorem T_pow_succ (t v : R) (k : ℕ) :
    T t v (X^(k+1)) = T t v (X^k) * X + T t v (X^k) + B t v * X^k := by
  simp only [T,pow_succ,mul_comp,X_comp]
  ring
theorem T_top (t v : R) (k : ℕ) :
    (T t v (X^k)).natDegree ≤ k+2 ∧
    (T t v (X^k)).coeff (k+2) = C ((k+1 : ℕ) : R) - X := by
  induction k with
  | zero =>
    rw [pow_zero,T_one]
    constructor
    · compute_degree!
    · rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C]
      simp [coeff_X_pow,coeff_X]
  | succ k ih =>
    rw [T_pow_succ]
    have hB : (B t v).natDegree ≤ 3 := by unfold B; compute_degree!
    have hb : (B t v).coeff 3 = 1 := by
      have h : B t v = X^3 + C (C (2*t))*X^2 + C (C (t^2-v^2))*X := by
        simp only [B,map_mul,map_pow,map_sub,map_ofNat]
        ring
      rw [h]
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
      simp [coeff_X_pow,coeff_X]
    constructor
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact natDegree_mul_le.trans ((Nat.add_le_add ih.1 natDegree_X_le).trans (by omega))
        · exact ih.1.trans (by omega)
      · exact natDegree_mul_le.trans ((Nat.add_le_add hB (natDegree_X_pow_le k)).trans (by omega))
    · rw [coeff_add,coeff_add,show k.succ + 2 = (k+2)+1 by omega, coeff_mul_X,ih.2,
          coeff_eq_zero_of_natDegree_lt (by have := ih.1; omega),coeff_mul_X_pow',
          if_pos (by omega), show k+2+1-k = 3 by omega,hb]
      simp only [Nat.cast_succ,map_add,map_one]
      ring
theorem quotient (c : R[X]) (h : R) : ∃ e : R[X], c = (C h-X)*e + C (c.eval h) := by
  obtain ⟨e,he⟩ := X_sub_C_dvd_sub_C_eval (p:=c) (a:=h)
  exact ⟨-e,by linear_combination he⟩
theorem eliminate (t v : R) {P : R[X][X]} {k : ℕ} (h : P.natDegree ≤ k+2) :
    ∃ (e : R[X]) (r : R),
      (P - T t v (C e * X^k) - C (C r) * X^(k+2)).natDegree ≤ k+1 := by
  obtain ⟨e,he⟩ := quotient (P.coeff (k+2)) ((k+1 : ℕ) : R)
  refine ⟨e,(P.coeff (k+2)).eval ((k+1 : ℕ) : R),?_⟩
  rw [T_C_mul,natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow]
  by_cases hn' : n = k+2
  · subst n
    rw [(T_top t v k).2,if_pos rfl]
    linear_combination he
  · have h' : k+2 < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt h'),
        coeff_eq_zero_of_natDegree_lt ((T_top t v k).1.trans_lt h'), if_neg hn']
    ring
def LowFree (r : R[X]) : Prop := r.coeff 0 = 0 ∧ r.coeff 1 = 0
def Form (t v : R) (P : R[X][X]) (α β : R[X]) (Q : R[X][X]) (r : R[X]) : Prop :=
  LowFree r ∧ P = C α + C β * X + T t v Q + r.map C
lemma form_small (t v : R) {P : R[X][X]} (h : P.natDegree ≤ 1) :
    Form t v P (P.coeff 0) (P.coeff 1) 0 0 := by
  refine ⟨⟨coeff_zero _,coeff_zero _⟩,?_⟩
  rw [T_zero,Polynomial.map_zero,add_zero,add_zero]
  ext n
  rw [coeff_add,coeff_C,coeff_C_mul,coeff_X]
  match n with
  | 0 => simp
  | 1 => simp
  | k+2 => rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega))]
           simp
theorem form_exists (t v : R) (P : R[X][X]) : ∃ α β Q r, Form t v P α β Q r := by
  suffices ∀ m, P.natDegree ≤ m+1 → ∃ α β Q r, Form t v P α β Q r from
    this P.natDegree (by omega)
  intro m
  induction m generalizing P with
  | zero => exact fun h => ⟨_,_,_,_,form_small t v h⟩
  | succ k ih =>
    intro h
    obtain ⟨e,c,hc⟩ := eliminate t v (k:=k) h
    obtain ⟨α,β,Q,r,⟨hr0,hr1⟩,he⟩ := ih _ hc
    refine ⟨α,β,Q+C e*X^k,r+C c*X^(k+2),⟨?_,?_⟩,?_⟩
    · rw [coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),hr0]
      ring
    · rw [coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),hr1]
      ring
    · rw [T_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
          Polynomial.map_pow,Polynomial.map_X]
      linear_combination he
lemma T_degree_step (t v : R) (Q : R[X][X]) (k : ℕ) (h : Q.natDegree ≤ k)
    (ih : ∀ P : R[X][X], (∀ i, k ≤ i → P.coeff i = 0) →
      (T t v P).natDegree ≤ k+1) :
    (T t v Q).natDegree ≤ k+2 ∧
    (T t v Q).coeff (k+2) = Q.coeff k * (C ((k+1:ℕ) : R) - X) := by
  let Q' := Q - C (Q.coeff k) * X^k
  have he : Q = Q' + C (Q.coeff k) * X^k := (sub_add_cancel _ _).symm
  have hh : ∀ i, k ≤ i → Q'.coeff i = 0 := by
    intro i hi
    simp only [Q',coeff_sub,coeff_C_mul,coeff_X_pow]
    by_cases ht : i = k
    · simp [ht]
    rw [if_neg ht,coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i)]
    ring
  have hd := ih Q' hh
  have hT : T t v Q = T t v Q' + C (Q.coeff k) * T t v (X^k) := by
    rw [← T_C_mul,← T_add,← he]
  rw [hT]
  constructor
  · exact natDegree_add_le_of_degree_le (hd.trans (by omega))
      ((natDegree_C_mul_le _ _).trans (T_top t v k).1)
  · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (T t v Q').natDegree < k+2),
      zero_add,coeff_C_mul,(T_top t v k).2]
theorem T_degree (t v : R) (Q : R[X][X]) (k : ℕ) (h : Q.natDegree ≤ k) :
    (T t v Q).natDegree ≤ k+2 ∧
    (T t v Q).coeff (k+2) = Q.coeff k * (C ((k+1:ℕ) : R) - X) := by
  induction k generalizing Q with
  | zero =>
    apply T_degree_step t v Q 0 h
    intro P hp
    have eq : P = 0 := Polynomial.ext (fun i => (hp i (Nat.zero_le _)).trans (coeff_zero _).symm)
    simp [eq,T_zero]
  | succ k ih =>
    apply T_degree_step t v Q _ h
    intro P hp
    exact (ih P (natDegree_le_iff_coeff_eq_zero.mpr hp)).1
lemma linear_zero (c : R[X]) (r h : R) (he : c * (C h - X) + C r = 0) : c = 0 := by
  have e := congrArg (fun P : R[X] => P.coeff (c.natDegree+1)) he
  simp only [mul_sub,coeff_add,coeff_sub,coeff_mul_X,coeff_mul_C,coeff_C,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),Nat.succ_ne_zero,if_false,
    zero_mul,zero_sub,add_zero,coeff_zero,neg_eq_zero] at e
  exact not_not.mp (fun hn => leadingCoeff_ne_zero.mpr hn e)
set_option maxHeartbeats 600000 in
lemma form_zero {t v : R} {α β : R[X]} {Q : R[X][X]} {r : R[X]}
    (h : Form t v 0 α β Q r) : α = 0 ∧ β = 0 ∧ Q = 0 ∧ r = 0 := by
  obtain ⟨⟨h₀,h₁⟩,he⟩ := h
  have hQ : Q = 0 := by
    have e := congrArg (fun P : R[X][X] => P.coeff (Q.natDegree+2)) he.symm
    rw [coeff_add,coeff_add,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_map,
      (T_degree t v Q _ le_rfl).2,if_neg (by omega),if_neg (by omega),mul_zero,
      zero_add,zero_add,coeff_zero] at e
    exact not_not.mp (fun hn => leadingCoeff_ne_zero.mpr hn (linear_zero (Q.coeff Q.natDegree) _ _ e))
  rw [hQ,T_zero,add_zero] at he
  have ha := congrArg (fun P : R[X][X] => P.coeff 0) he.symm
  have hb := congrArg (fun P : R[X][X] => P.coeff 1) he.symm
  simp only [coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_map,h₀,h₁,map_zero,if_true,
    one_ne_zero,if_false,mul_zero,mul_one,zero_add,add_zero,coeff_zero] at ha hb
  refine ⟨ha,hb,hQ,?_⟩
  rw [ha,hb,map_zero,zero_mul,zero_add,zero_add] at he
  ext i
  apply C_injective
  rw [← coeff_map,← he,coeff_zero,coeff_zero,map_zero]
theorem unique {t v : R} {P : R[X][X]} {α β α' β' : R[X]} {Q Q' : R[X][X]} {r r' : R[X]}
    (h : Form t v P α β Q r) (h' : Form t v P α' β' Q' r') :
    α = α' ∧ β = β' ∧ Q = Q' ∧ r = r' := by
  have he : Form t v 0 (α-α') (β-β') (Q-Q') (r-r') := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [coeff_sub,h.1.1,h'.1.1,sub_zero]
    · rw [coeff_sub,h.1.2,h'.1.2,sub_zero]
    · rw [map_sub,map_sub,T_sub,Polynomial.map_sub]
      linear_combination h.2 - h'.2
  simpa only [sub_eq_zero] using form_zero he
variable {S : Type*} [CommRing S]
lemma map_T (f : R →+* S) (t v : R) (Q : R[X][X]) :
    (T t v Q).map (mapRingHom f) = T (f t) (f v) (Q.map (mapRingHom f)) := by
  simp only [T,A,B,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_comp,Polynomial.map_X,Polynomial.map_one,Polynomial.map_C]
  have x : mapRingHom f X = X := Polynomial.map_X f
  have hc (a : R) : mapRingHom f (C a) = C (f a) := map_C f
  rw [map_sub,x,hc,hc]
lemma Form.map_ring {t v : R} {P : R[X][X]} {α β : R[X]} {Q : R[X][X]} {r : R[X]}
    (h : Form t v P α β Q r) (f : R →+* S) :
    Form (f t) (f v) (P.map (mapRingHom f)) (α.map f) (β.map f)
      (Q.map (mapRingHom f)) (r.map f) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [coeff_map,h.1.1,map_zero]
  · rw [coeff_map,h.1.2,map_zero]
  · rw [h.2,Polynomial.map_add,Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,
        Polynomial.map_X,Polynomial.map_C,Polynomial.map_C,map_T]
    have hm : (r.map C).map (mapRingHom f) = (r.map f).map C := by
      apply Polynomial.ext
      intro k
      rw [coeff_map,coeff_map,coeff_map,coeff_map]
      exact map_C f
    rw [hm]
    rfl
end
end AperyDivision
end
section
namespace AperyTate
noncomputable section
open Polynomial
structure System where
  R : ℕ → Type
  [ring : ∀ n, CommRing (R n)]
  down : ∀ {m n : ℕ}, m ≤ n → (R n →+* R m)
instance systemRing (S : System) (i : ℕ) : CommRing (S.R i) := S.ring i
namespace System
variable (S : System)
def poly : System where
  R n := (S.R n)[X]
  down h := mapRingHom (S.down h)
def compatible : Subring (∀ n, S.R n) where
  carrier := { f | ∀ {m n} (h : m ≤ n), S.down h (f n) = f m }
  one_mem' := by intro m n h; exact map_one _
  zero_mem' := by intro m n h; exact map_zero _
  add_mem' := by
    intro f g hf hg m n h
    exact (map_add (S.down h) (f n) (g n)).trans (congrArg₂ (· + ·) (hf h) (hg h))
  neg_mem' := by
    intro f hf m n h
    exact (map_neg (S.down h) (f n)).trans (congrArg Neg.neg (hf h))
  mul_mem' := by
    intro f g hf hg m n h
    exact (map_mul (S.down h) (f n) (g n)).trans (congrArg₂ (· * ·) (hf h) (hg h))
abbrev Lim := ↥S.compatible
def atN (n : ℕ) : S.Lim →+* S.R n where
  toFun f := f.val n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
def pol (n : ℕ) : S.poly.Lim →+* (S.R n)[X] := S.poly.atN n
variable {S}
lemma down_at {m n : ℕ} (h : m ≤ n) (f : S.Lim) :
    S.down h (S.atN n f) = S.atN m f := f.property h
lemma down_pol {m n : ℕ} (h : m ≤ n) (f : S.poly.Lim) :
    (S.pol n f).map (S.down h) = S.pol m f := f.property h
theorem ext {f g : S.Lim} (h : ∀ n, S.atN n f = S.atN n g) : f = g :=
  Subtype.ext (funext h)
theorem poly_ext {f g : S.poly.Lim} (h : ∀ n, S.pol n f = S.pol n g) : f = g :=
  ext h
variable (S)
def ofPol (f : ∀ n, (S.R n)[X])
    (h : ∀ {m n : ℕ} (e : m ≤ n), (f n).map (S.down e) = f m) : S.poly.Lim :=
  ⟨f,fun e => h e⟩
lemma pol_ofPol (f : ∀ n, (S.R n)[X]) (h) (n : ℕ) :
    S.pol n (S.ofPol f h) = f n := rfl
def varX : S.poly.Lim := S.ofPol (fun _ => X) (fun _ => Polynomial.map_X _)
def const : S.Lim →+* S.poly.Lim where
  toFun f := S.ofPol (fun n => C (S.atN n f)) (by intro m n h; rw [map_C,down_at])
  map_zero' := poly_ext fun n => by rw [pol_ofPol,map_zero,map_zero,map_zero]
  map_one' := poly_ext fun n => by rw [pol_ofPol,map_one,map_one,map_one]
  map_add' f g := poly_ext fun n => by rw [pol_ofPol,map_add,map_add,map_add,pol_ofPol,pol_ofPol]
  map_mul' f g := poly_ext fun n => by rw [pol_ofPol,map_mul,map_mul,map_mul,pol_ofPol,pol_ofPol]
def cf (i : ℕ) (f : S.poly.Lim) : S.Lim :=
  ⟨fun n => (S.pol n f).coeff i, by
    intro m n e
    rw [← coeff_map,down_pol]⟩
lemma at_cf (i n : ℕ) (f : S.poly.Lim) :
    S.atN n (S.cf i f) = (S.pol n f).coeff i := rfl
def subst (x : S.Lim) : S.poly.Lim →+* S.Lim where
  toFun f := ⟨fun n => (S.pol n f).eval (S.atN n x), by
    intro m n e
    dsimp only
    rw [← Polynomial.eval_map_apply,down_at,down_pol]⟩
  map_zero' := ext fun n => show (S.pol n 0).eval (S.atN n x) = 0 by
    rw [map_zero,eval_zero]
  map_one' := ext fun n => show (S.pol n 1).eval (S.atN n x) = 1 by
    rw [map_one,eval_one]
  map_add' f g := ext fun n => show (S.pol n (f+g)).eval (S.atN n x) = _ by
    rw [map_add,eval_add]; rfl
  map_mul' f g := ext fun n => show (S.pol n (f*g)).eval (S.atN n x) = _ by
    rw [map_mul,eval_mul]; rfl
lemma at_subst (n : ℕ) (x : S.Lim) (f : S.poly.Lim) :
    S.atN n (S.subst x f) = (S.pol n f).eval (S.atN n x) := rfl
end System
end
end AperyTate
end
section
namespace AperyTate
noncomputable section
open Polynomial
namespace System
variable (S : System)
lemma pol_const (n : ℕ) (x : S.Lim) : S.pol n (S.const x) = C (S.atN n x) := rfl
lemma pol_X (n : ℕ) : S.pol n S.varX = X := rfl
lemma cf_ext {f g : S.poly.Lim} (h : ∀ i, S.cf i f = S.cf i g) : f = g := by
  apply poly_ext
  intro n
  apply Polynomial.ext
  intro i
  rw [← at_cf,← at_cf,h]
lemma cf_zero (i : ℕ) : S.cf i 0 = 0 := by
  apply System.ext
  intro n
  rw [at_cf,map_zero,coeff_zero,map_zero]
lemma subst_const (x y : S.Lim) : S.subst x (S.const y) = y := by
  apply System.ext
  intro n
  rw [at_subst,pol_const,eval_C]
lemma subst_X (x : S.Lim) : S.subst x S.varX = x := by
  apply System.ext
  intro n
  rw [at_subst,pol_X,eval_X]
lemma subst_zero (f : S.poly.Lim) : S.subst 0 f = S.cf 0 f := by
  apply System.ext
  intro n
  rw [at_subst,at_cf,map_zero,coeff_zero_eq_eval_zero]
def tail (f : S.poly.Lim) : S.poly.Lim :=
  S.ofPol (fun n => divX (S.pol n f)) (by
    intro m n h
    apply Polynomial.ext
    intro i
    rw [coeff_map,coeff_divX,coeff_divX,← coeff_map,down_pol])
lemma cf_tail (f : S.poly.Lim) (i : ℕ) :
    S.cf i (S.tail f) = S.cf (i+1) f := by
  apply System.ext
  intro n
  rw [at_cf,at_cf,tail,pol_ofPol,coeff_divX]
lemma split (f : S.poly.Lim) :
    f = S.varX * S.tail f + S.const (S.cf 0 f) := by
  apply poly_ext
  intro n
  rw [map_add,map_mul,pol_X,pol_const,at_cf,tail,pol_ofPol]
  apply Polynomial.ext
  intro i
  cases i with
  | zero => simp
  | succ i => rw [coeff_add,coeff_X_mul,coeff_divX,coeff_C,if_neg (by omega),add_zero]
lemma subst_tail (f : S.poly.Lim) (x : S.Lim) (h : S.cf 0 f = 0) :
    S.subst x f = x * S.subst x (S.tail f) := by
  have he := congrArg (S.subst x) (S.split f)
  rwa [map_add,map_mul,subst_const,subst_X,h,add_zero] at he
end System
def base (p : ℕ) : System where
  R n := ZMod (p^n)
  down h := ZMod.castHom (pow_dvd_pow p h) _
variable {p : ℕ} [Fact p.Prime]
def rho (p n : ℕ) : (base p).Lim →+* ZMod (p^n) := (base p).atN n
omit [Fact p.Prime] in
lemma rho_compat (a b : ℕ) (h : a ≤ b) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^a))).comp (rho p b) = rho p a := by
  apply RingHom.ext
  intro f
  exact System.down_at (S:=base p) h f
def read (p : ℕ) [Fact p.Prime] : (base p).Lim →+* ℤ_[p] :=
  PadicInt.lift (f:=rho p) rho_compat
lemma read_spec (f : (base p).Lim) (n : ℕ) :
    PadicInt.toZModPow n (read p f) = (base p).atN n f :=
  DFunLike.congr_fun (PadicInt.lift_spec (f:=rho p) rho_compat n) f
lemma read_inj : Function.Injective (read p) := by
  intro f g h
  apply System.ext
  intro n
  rw [← read_spec,← read_spec,h]
def embed (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* (base p).Lim where
  toFun x := ⟨fun n => PadicInt.toZModPow n x,
    by intro a b h; exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow a b h) x⟩
  map_zero' := System.ext fun n => map_zero (PadicInt.toZModPow n)
  map_one' := System.ext fun n => map_one (PadicInt.toZModPow n)
  map_add' _ _ := System.ext fun n => map_add (PadicInt.toZModPow n) _ _
  map_mul' _ _ := System.ext fun n => map_mul (PadicInt.toZModPow n) _ _
lemma embed_spec (x : ℤ_[p]) (n : ℕ) :
    (base p).atN n (embed p x) = PadicInt.toZModPow n x := rfl
lemma read_embed (x : ℤ_[p]) : read p (embed p x) = x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [read_spec,embed_spec]
abbrev Series (p : ℕ) := (base p).poly.Lim
def ev (x : ℤ_[p]) : Series p →+* ℤ_[p] :=
  (read p).comp ((base p).subst (embed p x))
lemma ev_spec (x : ℤ_[p]) (f : Series p) (n : ℕ) :
    PadicInt.toZModPow n (ev x f) =
      ((base p).pol n f).eval (PadicInt.toZModPow n x) := by
  rw [ev,RingHom.comp_apply,read_spec,System.at_subst,embed_spec]
  rfl
lemma ev_eq {x y : ℤ_[p]} {n : ℕ} (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y)
    (f : Series p) : PadicInt.toZModPow n (ev x f) = PadicInt.toZModPow n (ev y f) := by
  rw [ev_spec,ev_spec,h]
lemma ev_origin (f : Series p) :
    ev (0 : ℤ_[p]) f = read p ((base p).cf 0 f) := by
  rw [ev,RingHom.comp_apply,map_zero,System.subst_zero]
lemma ev_factor (f : Series p) (hf : ev (0 : ℤ_[p]) f = 0) (x : ℤ_[p]) :
    ev x f = x * ev x ((base p).tail f) := by
  rw [ev_origin,← map_zero (read p)] at hf
  rw [ev,RingHom.comp_apply,System.subst_tail _ _ _ (read_inj hf),map_mul,read_embed]
  rfl
lemma test_const {f : Series p} (h : ∀ i : ℕ, ev ((p : ℤ_[p])^i) f = 0) :
    ev (0 : ℤ_[p]) f = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have he : PadicInt.toZModPow n 0 = PadicInt.toZModPow n ((p : ℤ_[p])^n) := by
    rw [map_zero,map_pow,map_natCast,← Nat.cast_pow]
    exact ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)).symm
  rw [ev_eq he,h]
theorem test {f : Series p} (h : ∀ i : ℕ, ev ((p : ℤ_[p])^i) f = 0) : f = 0 := by
  apply System.cf_ext
  intro i
  rw [System.cf_zero]
  induction i generalizing f with
  | zero =>
    apply read_inj
    rw [← ev_origin,map_zero,test_const h]
  | succ i ih =>
    rw [← System.cf_tail]
    apply ih
    intro n
    have hh := h n
    rw [ev_factor f (test_const h)] at hh
    have hp : p.Prime := Fact.out
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
end
end AperyTate
end
section
namespace AperyInput
open Finset
def A208675 (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), k.choose j * (k - 1).choose j * (k + j - 1).choose j
def A108628 (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), m.choose j * (m + 1).choose j * (m + j + 1).choose j
def W (n j : ℕ) : ℚ := (n.choose j : ℚ)^2 * (n+j).choose j
def B (n : ℕ) : ℚ := ∑ j ∈ range (n+1), W n j
def M (n : ℕ) : ℚ := ∑ j ∈ range (n+1), (j : ℚ)*W n j
def g (n j : ℕ) : ℚ := (j : ℚ)^3 * W n j / (n+j : ℚ)
lemma lower {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    ((n-1).choose j : ℚ) = (n.choose j : ℚ) * (n-j : ℚ) / n := by
  have h := Nat.choose_mul_succ_eq (n-1) j
  rw [Nat.sub_add_cancel hn] at h
  apply (eq_div_iff (show (n : ℚ) ≠ 0 by positivity)).2
  rw [← Nat.cast_sub hj]
  exact_mod_cast h
lemma lower' {n j : ℕ} (hn : 0 < n) :
    ((n+j-1).choose j : ℚ) = ((n+j).choose j : ℚ) * n / (n+j : ℚ) := by
  rw [lower (by omega : 0 < n+j) (by omega : j ≤ n+j), Nat.cast_add]
  ring
lemma downW {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    W (n-1) j = (n-j : ℚ)^2 * W n j / ((n : ℚ)*(n+j : ℚ)) := by
  rw [W, W, show n-1+j = n+j-1 by omega, lower hn hj, lower' hn]
  field_simp
lemma gstep {n j : ℕ} (hj : j ≤ n) :
    g n (j+1) = (n-j : ℚ)^2 * W n j := by
  have h₁ : (n.choose (j+1) : ℚ) * (j+1 : ℚ) = (n.choose j : ℚ) * (n-j : ℚ) := by
    rw [← Nat.cast_sub hj]
    exact_mod_cast Nat.choose_succ_right_eq n j
  have h₂ : ((n+(j+1)).choose (j+1) : ℚ) * (j+1 : ℚ) =
      (n+j+1 : ℚ) * ((n+j).choose j : ℚ) := by
    rw [← Nat.add_assoc]
    exact_mod_cast (Nat.add_one_mul_choose_eq (n+j) j).symm
  have hp : (j+1 : ℚ) ≠ 0 := by positivity
  rw [g, W, W, (eq_div_iff hp).mpr h₁, (eq_div_iff hp).mpr h₂, Nat.cast_add,
    Nat.cast_one, ← add_assoc]
  field_simp
lemma gtel (n : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (n+1), (f (j+1)*g n (j+1) - f j*g n j)) = 0 := by
  rw [sum_range_sub (fun j => f j*g n j), gstep (Nat.le_refl n)]
  simp [g]
lemma prevB {n : ℕ} (hn : 0 < n) : B (n-1) = ∑ j ∈ range (n+1), W (n-1) j := by
  rw [B,Nat.sub_add_cancel hn,sum_range_succ]
  simp [W,Nat.choose_eq_zero_of_lt (show n-1 < n by omega)]
lemma prevM {n : ℕ} (hn : 0 < n) :
    M (n-1) = ∑ j ∈ range (n+1), (j : ℚ)*W (n-1) j := by
  rw [M,Nat.sub_add_cancel hn,sum_range_succ]
  simp [W,Nat.choose_eq_zero_of_lt (show n-1 < n by omega)]
lemma first_input {n : ℕ} (hn : 0 < n) :
    5*(A208675 n : ℚ) = B n + 2*B (n-1) := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (show (n : ℚ)^2 ≠ 0 by positivity)
  have ht := gtel n (fun _ => 2)
  rw [mul_zero, ← ht,A208675,Nat.cast_sum,B,prevB hn,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [gstep hj',g,downW hn hj']
  simp only [Nat.cast_mul,lower hn hj',lower' hn,W]
  field_simp
  ring
lemma second_sum {n : ℕ} (hn : 0 < n) :
    (A108628 (n-1) : ℚ) = ∑ j ∈ range (n+1), (n-j : ℚ)*W n j/n := by
  rw [A108628,Nat.cast_sum,Nat.sub_add_cancel hn,sum_range_succ _ n,sub_self,zero_mul,
    zero_div,add_zero]
  apply sum_congr rfl
  intro j hj
  rw [show n-1+j+1 = n+j by omega]
  simp only [Nat.cast_mul,lower hn (mem_range.mp hj).le,W]
  ring
lemma second_input {n : ℕ} (hn : 0 < n) :
    5*(A108628 (n-1) : ℚ) = 2*B n - B (n-1) := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (show (n : ℚ)^2 ≠ 0 by positivity)
  have ht := gtel n (fun _ => 4)
  rw [mul_zero,← ht,second_sum hn,B,prevB hn,mul_sum,mul_sum,← sum_sub_distrib,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [gstep hj',g,downW hn hj']
  field_simp
  ring
lemma moment {n : ℕ} (hn : 0 < n) :
    5*M n = (n : ℚ)*(3*B n + B (n-1)) := by
  have h : (n : ℚ)*(A108628 (n-1) : ℚ) = (n : ℚ)*B n - M n := by
    rw [second_sum hn,B,M,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    field_simp
  linear_combination 5 * h - (n : ℚ) * second_input hn
lemma forward {n : ℕ} (hn : 0 < n) :
    2*(n : ℚ)^2*B n = (16*(n : ℚ)^2-10*n)*B (n-1) + 10*((n : ℚ)-1)*M (n-1) := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (show (n : ℚ) ≠ 0 by positivity)
  have ht := gtel n (fun j => 10*j-14*n)
  rw [mul_zero,← ht,B,prevB hn,prevM hn,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [gstep hj',g,downW hn hj',Nat.cast_add,Nat.cast_one]
  field_simp
  ring
theorem recurrence (n : ℕ) :
    ((n : ℚ)+1)^2 * B (n+1) =
    (11*(n : ℚ)*(n+1)+3) * B n + (n : ℚ)^2 * B (n-1) := by
  have h := forward (Nat.succ_pos n)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  by_cases hn : n = 0
  · subst n
    linear_combination h / 2
  · linear_combination h / 2 + (n : ℚ) * moment (Nat.pos_of_ne_zero hn)
def T (n : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j)^2 * (n+j).choose j
lemma castT (n : ℕ) : (T n : ℚ) = B n := by
  simp [T, B, W]
theorem first_nat (n : ℕ) (hn : 0 < n) :
    5*A208675 n = T n + 2*T (n-1) := by
  have h := first_input hn
  rw [← castT, ← castT] at h
  exact_mod_cast h
theorem second_nat (n : ℕ) (hn : 0 < n) :
    5*A108628 (n-1) + T (n-1) = 2*T n := by
  have h := eq_sub_iff_add_eq.mp (second_input hn)
  rw [← castT, ← castT] at h
  exact_mod_cast h
theorem recur_nat (n : ℕ) :
    (n+1)^2 * T (n+1) = (11*n*(n+1)+3)*T n + n^2*T (n-1) := by
  have h := recurrence n
  rw [← castT, ← castT, ← castT] at h
  exact_mod_cast h
end AperyInput
end
section
namespace AperyEdges
open Finset
abbrev Vec (R : Type*) := R × R
section
variable {R : Type*} [CommRing R]
def b (X : Vec R) := X.1 + 2 * X.2
def c (X : Vec R) := 2 * X.1 - X.2
def dot (X Y : Vec R) := X.1 * Y.1 + X.2 * Y.2
def pair (X Y : Vec R) := X.1 * Y.2 + X.2 * Y.1
def L (j : R) (X : Vec R) : Vec R := (X.2, j^2 * (2*X.1 - 11*X.2))
def U (j : R) (X : Vec R) : Vec R := (X.1, j^2 * (11*X.1 + 2*X.2))
def shear (w : R) (V : Vec R) : Vec R := (V.1, V.2 - 5*w*V.1)
theorem complementary (X Y : Vec R) :
    b X * b Y + c X * c Y = 5 * dot X Y := by
  unfold b c dot
  ring
theorem shear_pair (w : R) (X Y : Vec R) :
    pair (shear w X) Y = pair X (shear w Y) := by
  simp only [pair, shear]
  ring
theorem edge_pair (j : R) (X Y : Vec R) :
    pair (L j Y) (U j X) = 2*j^2 * dot X Y := by
  simp only [pair, L, U, dot]
  ring
theorem edge_reverse (j : R) (X Y : Vec R) :
    pair (U j Y) (L j X) = 2*j^2 * dot X Y := by
  simp only [pair, L, U, dot]
  ring
def Tangent (j : R) (X v w : Vec R) : Prop :=
  j^2 * (v.2 - j^2 * (2*w.1 - 11*v.1)) = 3*X.1 - 4*X.2 ∧
  j^2 * (w.2 - j^2 * (11*w.1 + 2*v.1)) = 4*X.1 + 3*X.2
theorem tangent_pair (j : R) (X Y v w : Vec R) (ht : Tangent j X v w) :
    j^2 * (pair (L j Y) w - pair (U j Y) v) = b X * b Y - c X * c Y := by
  simp only [pair, L, U, b, c]
  linear_combination Y.2 * ht.2 - Y.1 * ht.1
def symmTerm (f : Vec R → R) (j : R) (X Y X' Y' D E : Vec R) :=
  j * f D * (f Y' + f Y) - j * f E * (f X' + f X)
theorem symm_scaled (f : Vec R → R) (j : R) (X Y X' Y' D E : Vec R)
    (hX : f X' = f X + j^3 * f D) (hY : f Y' = f Y - j^3 * f E) :
    j^2 * symmTerm f j X Y X' Y' D E = 2*(f X' * f Y' - f X * f Y) := by
  rw [symmTerm, hX, hY]
  ring
end
section
variable {K : Type*} [CommRing K] [IsDomain K]
theorem multiple_pair (j : K) (hj : j ≠ 0) (X Y X' Y' D E v w : Vec K)
    (hX : X' = (X.1 + j^3*D.1, X.2 + j^3*D.2))
    (hY : Y' = (Y.1 - j^3*E.1, Y.2 - j^3*E.2))
    (hi : dot X' Y' = dot X Y)
    (ht : j^2 * (pair (L j Y') w - pair (U j Y') v) =
      (b X' * b Y' - c X' * c Y') - (b X * b Y - c X * c Y)) :
    symmTerm b j X Y X' Y' D E + symmTerm c j X Y X' Y' D E = 0 ∧
    symmTerm b j X Y X' Y' D E - symmTerm c j X Y X' Y' D E =
      2 * (pair (L j Y') w - pair (U j Y') v) := by
  have hb := symm_scaled b j X Y X' Y' D E
    (by rw [hX]; simp only [b]; ring) (by rw [hY]; simp only [b]; ring)
  have hc := symm_scaled c j X Y X' Y' D E
    (by rw [hX]; simp only [c]; ring) (by rw [hY]; simp only [c]; ring)
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hj)
    rw [mul_add, hb, hc, mul_zero]
    linear_combination 2 * complementary X' Y' - 2 * complementary X Y + 10 * hi
  · apply mul_left_cancel₀ (pow_ne_zero 2 hj)
    rw [mul_sub, hb, hc]
    linear_combination -2 * ht
end
section
variable {R : Type*} [CommRing R]
variable (N : ℕ) (X v : ℕ → Vec R)
def pathP (j : ℕ) := pair (L ((N-j : ℕ) : R) (X (N-j))) (v j)
def Chain := ∀ j : ℕ, j < N →
  L ((j+1 : ℕ) : R) (X (j+1)) = shear 1 (U (j : R) (X j))
theorem path_prev (h : Chain N X) {j : ℕ} (hj : 1 ≤ j) (hj' : j < N) :
    pathP N X v (j-1) =
      pair (U ((N-j : ℕ) : R) (X (N-j))) (shear 1 (v (j-1))) := by
  rw [pathP, show N - (j-1) = N-j+1 by omega, h _ (by omega), shear_pair]
theorem reflected (hN : (N : R) = 0) {j : ℕ} (hj : j ≤ N) :
    L ((N-j : ℕ) : R) = L (j : R) ∧ U ((N-j : ℕ) : R) = U (j : R) := by
  rw [Nat.cast_sub hj, hN, zero_sub]
  constructor <;> funext Y <;> simp only [L,U,neg_sq]
theorem trace_zero (h : Chain N X) (hN : (N : R) = 0) {j : ℕ} (hj : j < N) :
    pathP N X (fun i => U (i : R) (X i)) j = 0 := by
  induction j with
  | zero => simp [pathP, pair, U, L, hN]
  | succ j ih =>
    specialize ih (by omega)
    rw [pathP, (reflected N hN hj.le).1, edge_pair, ← edge_reverse]
    have eq := path_prev N X (fun i => U (i : R) (X i)) h
      (show 1 ≤ j+1 by omega) hj
    rw [Nat.succ_sub_one, (reflected N hN hj.le).2, ← h j (by omega)] at eq
    exact eq.symm.trans ih
theorem unit_pair (h : Chain N X) (hN : (N : R) = 0) (h₂ : IsUnit (2 : R))
    (A B : ℕ → R) {j : ℕ} (hj : 1 ≤ j) (hj' : j < N)
    (hu : IsUnit (j : R))
    (ht : Tangent (j : R) (X j) (shear 1 (v (j-1))) (v j))
    (ha : (j : R)^2 * (A j + A (N-j)) = 2*b (X j)*b (X (N-j)))
    (hb : (j : R)^2 * (B j + B (N-j)) = 2*c (X j)*c (X (N-j))) :
    (A j + A (N-j)) + (B j + B (N-j)) = 0 ∧
    (A j + A (N-j)) - (B j + B (N-j)) =
      2 * (pathP N X v j - pathP N X v (j-1)) := by
  obtain ⟨hl,hr⟩ := reflected N hN hj'.le
  have hz := trace_zero N X h hN hj'
  rw [pathP, hl, edge_pair] at hz
  have hh := (h₂.mul (hu.pow 2)).mul_left_cancel (hz.trans (mul_zero _).symm)
  constructor
  · apply (hu.pow 2).mul_left_cancel
    rw [mul_add, ha, hb, mul_zero]
    linear_combination 2 * complementary (X j) (X (N-j)) + 10 * hh
  · apply (hu.pow 2).mul_left_cancel
    rw [mul_sub, ha, hb, path_prev N X v h hj hj', pathP, hl, hr]
    linear_combination -2 * tangent_pair (j : R) (X j) (X (N-j)) _ _ ht
theorem reflect_sum (f : ℕ → R) :
    ∑ j ∈ Ico 1 N, f (N-j) = ∑ j ∈ Ico 1 N, f j := by
  apply sum_bij' (fun i _ => N-i) (fun i _ => N-i)
  all_goals intro i hi
  all_goals simp only [mem_Ico] at *
  all_goals omega
theorem telescope (f : ℕ → R) (hn : 1 ≤ N) :
    ∑ j ∈ Ico 1 N, (f j - f (j-1)) = f (N-1) - f 0 := by
  have he := sum_Ico_add' (fun j : ℕ => f j - f (j-1)) 0 (N-1) 1
  rw [zero_add, Nat.sub_add_cancel hn] at he
  rw [← he]
  simpa only [Nat.add_sub_cancel] using sum_Ico_sub f (Nat.zero_le (N-1))
theorem both_zero (A B P : ℕ → R) (hn : 1 ≤ N) (h₂ : IsUnit (2 : R))
    (hend : P (N-1) = P 0)
    (hedge : ∀ j : ℕ, 1 ≤ j → j < N →
      (A j + A (N-j)) + (B j + B (N-j)) = 0 ∧
      (A j + A (N-j)) - (B j + B (N-j)) = 2*(P j - P (j-1))) :
    (∑ j ∈ Ico 1 N, A j) = 0 ∧ (∑ j ∈ Ico 1 N, B j) = 0 := by
  have hsum := sum_congr (rfl : Ico 1 N = Ico 1 N)
    (fun j hj => (hedge j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2).1)
  have hdiff := sum_congr (rfl : Ico 1 N = Ico 1 N)
    (fun j hj => (hedge j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2).2)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
      reflect_sum N A, reflect_sum N B, sum_const_zero] at hsum
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, reflect_sum N A,
      reflect_sum N B, ← mul_sum, telescope N P hn, hend, sub_self, mul_zero] at hdiff
  constructor
  · apply (h₂.pow 2).mul_left_cancel
    linear_combination hsum + hdiff
  · apply (h₂.pow 2).mul_left_cancel
    linear_combination hsum - hdiff
end
section
variable {R : Type*} [CommRing R]
variable (N : ℕ) (X v : ℕ → Vec R) (A B : ℕ → R)
def EdgeLaws : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < N →
    (IsUnit (j : R) ∧ Tangent (j : R) (X j) (shear 1 (v (j-1))) (v j) ∧
     (j : R)^2 * (A j + A (N-j)) = 2*b (X j)*b (X (N-j)) ∧
     (j : R)^2 * (B j + B (N-j)) = 2*c (X j)*c (X (N-j))) ∨
    ((A j + A (N-j)) + (B j + B (N-j)) = 0 ∧
     (A j + A (N-j)) - (B j + B (N-j)) =
        2 * (pair (L (j : R) (X (N-j))) (v j) -
          pair (U (j : R) (X (N-j))) (shear 1 (v (j-1)))))
theorem cancel (hn : 1 ≤ N) (hN : (N : R) = 0) (h₂ : IsUnit (2 : R))
    (h : Chain N X) (hv : (v 0).2 = 0) (hw : (shear 1 (v (N-1))).2 = 0)
    (hlaws : EdgeLaws N X v A B) :
    (∑ j ∈ Ico 1 N, A j) = 0 ∧ (∑ j ∈ Ico 1 N, B j) = 0 := by
  apply both_zero N A B (pathP N X v) hn h₂
  · have h0 : pathP N X v 0 = 0 := by simp [pathP,L,pair,hN,hv]
    have he : pathP N X v (N-1) =
        pair (U ((N-N : ℕ) : R) (X (N-N))) (shear 1 (v (N-1))) := by
      rw [pathP, show N-(N-1) = N-N+1 by omega, h _ (by omega), shear_pair]
    rw [h0, he]
    simp [pair, U, hw]
  · intro j hj hj'
    rcases hlaws j hj hj' with ⟨hu,ht,ha,hb⟩ | hu
    · exact unit_pair N X v h hN h₂ A B hj hj' hu ht ha hb
    · rw [path_prev N X v h hj hj', pathP, (reflected N hN hj'.le).1,
        (reflected N hN hj'.le).2]
      exact hu
end
end AperyEdges
end
section
namespace EulerApery
noncomputable section
open PowerSeries Finset
open scoped PowerSeries Nat
theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])
theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp
theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]
theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))
theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f+g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]
theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    PowerSeries.expand q hq ((exp ℚ).subst f) = (exp ℚ).subst (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)
theorem formalExp_zero : (exp ℚ).subst (0 : ℚ⟦X⟧) = 1 :=
  (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)
theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    (exp ℚ).subst (C (c : ℚ) * f) = ((exp ℚ).subst f) ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact formalExp_zero
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      formalExp_add (by simp [hf]) hf, ih, pow_succ]
theorem bridge (c : ℕ → ℕ) {E : ℚ⟦X⟧} (h0 : constantCoeff E = 1)
    (hD : X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else (c k : ℚ))) :
    E = (exp ℚ).subst (PowerSeries.mk fun i => (c i : ℚ) / (i : ℚ)) := by
  have hL0 : constantCoeff (PowerSeries.mk fun i => (c i : ℚ) / (i : ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  have hG : (PowerSeries.mk fun k => if k = 0 then 0 else (c k : ℚ)) =
      X * (PowerSeries.mk fun k => (c (k + 1) : ℚ)) := by
    ext k
    rcases k with _ | k
    · simp
    · rw [coeff_succ_X_mul, coeff_mk, coeff_mk, if_neg (Nat.succ_ne_zero k)]
  have hdL : derivative ℚ (PowerSeries.mk fun i => (c i : ℚ) / (i : ℚ)) = PowerSeries.mk fun k => (c (k + 1) : ℚ) := by
    ext k
    rw [coeff_derivative, coeff_mk, coeff_mk]
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at hk ⊢
    field_simp
  have hE' : derivative ℚ E = (PowerSeries.mk fun k => (c (k + 1) : ℚ)) * E := by
    rw [hG] at hD
    ext k
    have h := congrArg (coeff (k + 1)) hD
    rw [coeff_succ_X_mul, show E * (X * (PowerSeries.mk fun k => (c (k + 1) : ℚ))) =
      X * ((PowerSeries.mk fun k => (c (k + 1) : ℚ)) * E) by ring, coeff_succ_X_mul] at h
    exact h
  apply derivative_equation_unique hE'
  · rw [formalExp_derivative hL0, hdL]
  · rw [h0, formalExp_constant hL0]
section Val
variable {ι : Type*}
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem valGE_mono {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : (x = 0 ∨ l ≤ padicValRat p (x))) : (x = 0 ∨ k ≤ padicValRat p (x)) :=
  hx.imp_right (hkl.trans ·)
theorem valGE_add {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x + y = 0 ∨ k ≤ padicValRat p (x + y)) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))
omit [Fact p.Prime] in
theorem valGE_neg {x : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) : (-x = 0 ∨ k ≤ padicValRat p (-x)) := by
  rcases hx with rfl | hx
  · simp
  · exact Or.inr (by rwa [padicValRat.neg])
theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x - y = 0 ∨ k ≤ padicValRat p (x - y)) := by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)
theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ l ≤ padicValRat p (y))) :
    (x * y = 0 ∨ k + l ≤ padicValRat p (x * y)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))
theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (f i = 0 ∨ k ≤ padicValRat p (f i))) :
    (∑ i ∈ s, f i = 0 ∨ k ≤ padicValRat p (∑ i ∈ s, f i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))
omit [Fact p.Prime] in
theorem valGE_nat (j : ℕ) : ((j : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p ((j : ℚ))) := by
  right
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _
omit [Fact p.Prime] in
theorem valGE_int (z : ℤ) : ((z : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p ((z : ℚ))) := by
  right
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _
theorem valGE_p_pow (k : ℕ) : ((p : ℚ) ^ k = 0 ∨ (k : ℤ) ≤ padicValRat p ((p : ℚ) ^ k)) := by
  have hp := Fact.out (p := p.Prime)
  right
  rw [← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow]
theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (hg : ∀ i ≤ n, (coeff i g = 0 ∨ v ≤ padicValRat p (coeff i g))) :
    (coeff n (f * g) = 0 ∨ u + v ≤ padicValRat p (coeff n (f * g))) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))
theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f))) (k : ℕ) :
    (coeff n (f ^ k) = 0 ∨ (k : ℤ) * u ≤ padicValRat p (coeff n (f ^ k))) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf
theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (n : ℕ) : (coeff n ((exp ℚ).subst f - 1) = 0 ∨ u ≤ padicValRat p (coeff n ((exp ℚ).subst f - 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, formalExp_constant hf0]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn]
  have hfact : (1 / (k ! : ℚ) = 0 ∨ -(padicValNat p (k !) : ℤ) ≤ padicValRat p (1 / (k ! : ℚ))) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := valGE_mul hfact (coeff_pow_valGE (n := n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval := padicValNat_factorial_lt_of_ne_zero (p := p) hk0
  have hl : (padicValNat p (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith
theorem local_den {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) : ¬p ∣ x.den := by
  rcases hx with rfl | hx
  · simpa using (Fact.out (p := p.Prime)).not_dvd_one
  intro hd
  have hnum : ¬p ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact (Fact.out (p := p.Prime)).not_dvd_one hg
  have hv := one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def p x, padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega
theorem norm_le_one_of_val {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) :
    ‖(x : ℚ_[p])‖ ≤ 1 := Padic.norm_rat_le_one (local_den hx)
theorem val_one_of_norm_lt {x : ℚ} (hx : ‖(x : ℚ_[p])‖ < 1) : (x = 0 ∨ (1 : ℤ) ≤ padicValRat p (x)) := by
  rcases eq_or_ne x 0 with h | h
  · exact Or.inl h
  right
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero h] at hx
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hx' : (p : ℚ) ^ (-padicValRat p x) < 1 := by exact_mod_cast hx
  have := (zpow_lt_one_iff_right₀ hp1).mp hx'
  omega
private theorem pow_congr_expand {f : ℚ⟦X⟧}
    (hf : ∀ i, (coeff i f = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i f))) (n : ℕ) :
    (coeff n (f ^ p - f.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff n (f ^ p - f.expand p (Fact.out (p := p.Prime)).ne_zero))) := by
  let g : ℤ_[p]⟦X⟧ := PowerSeries.mk (fun i => ⟨((coeff i f : ℚ) : ℚ_[p]), norm_le_one_of_val (hf i)⟩)
  have hg : g.map PadicInt.Coe.ringHom = f.map (Rat.castHom ℚ_[p]) := by
    ext i
    rw [coeff_map, coeff_map]
    simp only [g]
    erw [coeff_mk]
    rfl
  have h : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map PadicInt.toZMod = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand]
    have hF : ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero).map
        (frobenius (ZMod p) p) = (g.map PadicInt.toZMod)^p := by
      exact MvPowerSeries.map_frobenius_expand p (Fact.out (p := p.Prime)).ne_zero
    have hF' : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext x
      exact ZMod.pow_card x
    rw [hF', PowerSeries.map_id] at hF
    change ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero) = _ at hF
    rw [hF, sub_self]
  have hn := congrArg (coeff n) h
  rw [coeff_map, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits] at hn
  have hMap : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map PadicInt.Coe.ringHom =
      (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero).map (Rat.castHom ℚ_[p]) := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hg, map_sub, map_pow, PowerSeries.map_expand]
  have hc := congrArg (coeff n) hMap
  rw [coeff_map, coeff_map] at hc
  apply val_one_of_norm_lt
  rw [PadicInt.norm_def] at hn
  change ‖((coeff n (g^p - g.expand p _) : ℤ_[p]) : ℚ_[p])‖ < 1 at hn
  have : ((coeff n (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero) : ℤ_[p]) : ℚ_[p]) =
    ((coeff n (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero) : ℚ) : ℚ_[p]) := hc
  rwa [this] at hn
private theorem coeff_mul_first {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h := mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp
private theorem pow_first_difference {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ j < n, coeff j f = coeff j g) (k : ℕ) :
    coeff n (f^k-g^k) = ((coeff n f) - (coeff n g))*(k : ℚ) := by
  rw [← (Commute.all f g).mul_geom_sum₂ k, coeff_mul_first (by
    intro j hj
    simp [hfg j hj]), map_sub]
  simp [hf, hg]
theorem integral_of_prime_factor {F G : ℚ⟦X⟧}
    (hF : constantCoeff F = 1)
    (hG : ∀ j, (coeff j (G - 1) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff j (G - 1))))
    (he : F^p = F.expand p (Fact.out (p := p.Prime)).ne_zero * G)
    (n : ℕ) : (coeff n F = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n F)) := by
  have hp1 := (Fact.out (p := p.Prime)).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hF]
    let f : ℚ⟦X⟧ := PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf : ∀ j, (coeff j f = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff j f)) := by
      intro j
      by_cases hj : j < n
      · simpa [f, hj] using ih j hj
      · simp [f, hj]
    have hf0 : constantCoeff f = 1 := by
      simp [f, Nat.pos_of_ne_zero hn, coeff_zero_eq_constantCoeff, hF]
    have hf3 := pow_congr_expand hf n
    have h3eq : (coeff n (F ^ p - F.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff n (F ^ p - F.expand p (Fact.out (p := p.Prime)).ne_zero))) := by
      rw [he, ← mul_sub_one]
      simpa only [zero_add] using coeff_mul_valGE (f := F.expand p (Fact.out (p := p.Prime)).ne_zero)
        (g := G-1) (n := n) (u := 0) (v := 1)
        (fun i hi => (show (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero))) from by
          rw [coeff_expand]
          split
          · exact ih (i/p) (by
              by_cases hi0 : i = 0
              · simpa [hi0] using Nat.pos_of_ne_zero hn
              exact (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) hp1).trans_le hi)
          · exact Or.inl rfl)) (fun j _ => hG j)
    have hE : coeff n (F.expand p (Fact.out (p := p.Prime)).ne_zero) =
        coeff n (f.expand p (Fact.out (p := p.Prime)).ne_zero) := by
      rw [coeff_expand, coeff_expand]
      split <;> simp [f, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1]
    have hdiff := valGE_sub h3eq hf3
    simp only [map_sub, hE, sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub, pow_first_difference (k := p) hF hf0 (by
      intro i hi
      simp [f, hi])] at hdiff
    simp only [f, coeff_mk, lt_irrefl, if_false, sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · exact Or.inl hc
    right
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    have hval := hdiff.resolve_left (mul_ne_zero hc hpQ)
    rw [padicValRat.mul hc hpQ, padicValRat.self hp1] at hval
    omega
theorem log_gauss_gen (b : ℕ → ℚ)
    (hb : ∀ j, (b j = 0 ∨ (0 : ℤ) ≤ padicValRat p (b j)))
    (hg : ∀ m, m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (j : ℕ) :
    (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i : ℚ)).expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i : ℚ)).expand p (Fact.out (p := p.Prime)).ne_zero))) := by
  have hp := Fact.out (p := p.Prime)
  rw [map_sub, coeff_C_mul, coeff_expand]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  by_cases hd : p ∣ j
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hj
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
    simp only [coeff_mk, Nat.cast_mul]
    have he : (p : ℚ)*(b (p*m)/((p : ℚ)*(m : ℚ))) - b m/(m : ℚ) =
        (b (p*m) - b m) * (m : ℚ)⁻¹ := by
      have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    rw [he]
    have hs := hg m hm
    have hv : ((m : ℚ)⁻¹ = 0 ∨ (-(padicValNat p m : ℤ)) ≤ padicValRat p ((m : ℚ)⁻¹)) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    exact valGE_mono (by omega) (valGE_mul hs hv)
  · rw [if_neg hd, sub_zero]
    simp only [coeff_mk, div_eq_mul_inv]
    have hv : ((j : ℚ)⁻¹ = 0 ∨ (0 : ℤ) ≤ padicValRat p ((j : ℚ)⁻¹)) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
      simp
    have hprime : ((p : ℚ) = 0 ∨ (1 : ℤ) ≤ padicValRat p ((p : ℚ))) := Or.inr (padicValRat.self hp.one_lt).ge
    simpa only [add_zero] using valGE_mul hprime (valGE_mul (hb j) hv)
theorem exp_integral_gen (b : ℕ → ℚ)
    (hb : ∀ j, (b j = 0 ∨ (0 : ℤ) ≤ padicValRat p (b j)))
    (hg : ∀ m, m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (n : ℕ) : (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i : ℚ))) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i : ℚ))))) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨L, hLdef⟩ : ∃ L : ℚ⟦X⟧, L = PowerSeries.mk fun i => b i / (i : ℚ) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL0 : constantCoeff L = 0 := by simp [hLdef]
  obtain ⟨d, hddef⟩ : ∃ d : ℚ⟦X⟧, d = C (p : ℚ) * L - L.expand p hp.ne_zero := ⟨_, rfl⟩
  have hd : constantCoeff d = 0 := by
    rw [hddef, ← coeff_zero_eq_constantCoeff, map_sub, coeff_C_mul, coeff_expand]
    simp [coeff_zero_eq_constantCoeff, hL0]
  refine integral_of_prime_factor (F := (exp ℚ).subst L) (G := (exp ℚ).subst d)
    (formalExp_constant hL0)
    (fun j => formalExp_sub_one_valGE le_rfl hd (by
      intro i
      rw [hddef, hLdef]
      exact log_gauss_gen b hb hg i) j) ?_ n
  rw [← formalExp_C_nat_mul hL0 p, formalExp_expand hL0, ← formalExp_add (by simp [hL0]) hd]
  congr 1
  rw [hddef]
  ring
end Val
theorem integral_of_valuations {x : ℚ}
    (h : ∀ p : ℕ, p.Prime → (x = 0 ∨ (0 : ℤ) ≤ padicValRat p x)) : ∃ z : ℤ, x = (z : ℚ) := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra! hd
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  exact local_den (h p hp) hpdiv
theorem input_gauss (c : ℕ → ℕ)
    (hG : ∀ q : ℕ, q.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (c (m * q ^ s) : ℤ) - (c (m * q ^ (s - 1)) : ℤ))
    {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : m ≠ 0) :
    (((c (p * m) : ℕ) : ℚ) - ((c m : ℕ) : ℚ) = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤
      padicValRat p (((c (p * m) : ℕ) : ℚ) - ((c m : ℕ) : ℚ))) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨m0, hm0⟩ : p ^ (padicValNat p m) ∣ m := pow_padicValNat_dvd
  have hm0pos : 0 < m0 := by
    rcases Nat.eq_zero_or_pos m0 with h | h
    · rw [h, mul_zero] at hm0
      exact absurd hm0 hm
    · exact h
  have h := hG p hp m0 (padicValNat p m + 1) hm0pos (by omega)
  have e1 : m0 * p ^ (padicValNat p m + 1) = p * m := by
    conv_rhs => rw [hm0]
    ring
  have e2 : m0 * p ^ (padicValNat p m + 1 - 1) = m := by
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [hm0]
    ring
  rw [e1, e2] at h
  obtain ⟨w, hw⟩ := h
  have hwq := congrArg (Int.cast : ℤ → ℚ) hw
  push_cast at hwq
  rw [hwq]
  have ht := valGE_mul (valGE_p_pow (p := p) (padicValNat p m + 1)) (valGE_int (p := p) w)
  exact valGE_mono (by omega) ht
theorem integral (c : ℕ → ℕ)
    (hG : ∀ q : ℕ, q.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (c (m * q ^ s) : ℤ) - (c (m * q ^ (s - 1)) : ℤ))
    (n k : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk fun i => (c i : ℚ) / (i : ℚ))) ^ n) = (z : ℚ) := by
  apply integral_of_valuations
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  simpa only [mul_zero] using coeff_pow_valGE (p := q) (n := k) (u := 0)
    (fun j _ => exp_integral_gen (p := q) (fun i => ((c i : ℕ) : ℚ))
      (fun j => valGE_nat _) (fun m hm => input_gauss c hG m hm) j) n
theorem log_split (L : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    C ((p * M : ℕ) : ℚ) * L =
      C (M : ℚ) * L.expand p hp.ne' +
        C ((p * M : ℕ) : ℚ) * PowerSeries.mk (fun i => if p ∣ i then
          PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  ext i
  simp only [map_add, coeff_C_mul, coeff_expand, coeff_mk]
  by_cases h : p ∣ i
  · simp only [if_pos h]
    push_cast
    field_simp
    ring
  · simp only [if_neg h]
    ring
lemma v_ne {p : ℕ} {v : ℤ} (h : ¬ (p : ℤ) ∣ v) : (v : ℚ) ≠ 0 := by
  intro h0
  have : v = 0 := by exact_mod_cast h0
  exact h (this ▸ dvd_zero _)
lemma ndvd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a * b := by
  intro h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h1
  · exact ha h1
  · exact hb h1
lemma ndvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 :=
  (Nat.prime_iff_prime_int.mp hp).not_dvd_one
lemma P_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (0 : ℚ) = (p : ℚ) ^ k * u / v :=
  ⟨0, 1, ndvd_one hp, by simp⟩
lemma P_int {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (a : ℚ) = (p : ℚ) ^ 0 * u / v :=
  ⟨a, 1, ndvd_one hp, by simp⟩
lemma P_mono {p k₁ k₂ : ℕ} {x : ℚ}
    (h : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k₂ * u / v) (hle : k₁ ≤ k₂) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k₁ * u / v := by
  obtain ⟨u, v, hv, rfl⟩ := h
  refine ⟨u * (p : ℤ) ^ (k₂ - k₁), v, hv, ?_⟩
  push_cast
  rw [show (p : ℚ) ^ k₂ = (p : ℚ) ^ k₁ * (p : ℚ) ^ (k₂ - k₁) by
    rw [← pow_add, Nat.add_sub_cancel' hle]]
  ring
lemma P_add {p k : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v)
    (hy : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ y = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x + y = (p : ℚ) ^ k * u / v := by
  obtain ⟨u₁, v₁, hv₁, rfl⟩ := hx
  obtain ⟨u₂, v₂, hv₂, rfl⟩ := hy
  refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, ndvd_mul hp hv₁ hv₂, ?_⟩
  have h1 := v_ne hv₁
  have h2 := v_ne hv₂
  push_cast
  field_simp
lemma P_mul {p k₁ k₂ : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k₁ * u / v)
    (hy : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ y = (p : ℚ) ^ k₂ * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x * y = (p : ℚ) ^ (k₁ + k₂) * u / v := by
  obtain ⟨u₁, v₁, hv₁, rfl⟩ := hx
  obtain ⟨u₂, v₂, hv₂, rfl⟩ := hy
  refine ⟨u₁ * u₂, v₁ * v₂, ndvd_mul hp hv₁ hv₂, ?_⟩
  push_cast
  rw [pow_add]
  ring
lemma P_sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ f i = (p : ℚ) ^ k * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ ∑ i ∈ s, f i = (p : ℚ) ^ k * u / v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P_zero hp k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact P_add hp (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma P_div_nat {p k n : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) (hn : ¬ p ∣ n) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x / (n : ℚ) = (p : ℚ) ^ k * u / v := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  have hn' : ¬ (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn
  refine ⟨u, v * n, ndvd_mul hp hv hn', ?_⟩
  push_cast
  ring
lemma P_pow_dvd {p k n : ℕ} (hp : p.Prime) (hd : p ^ k ∣ n) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (n : ℚ) = (p : ℚ) ^ k * u / v := by
  obtain ⟨m, rfl⟩ := hd
  exact ⟨m, 1, ndvd_one hp, by push_cast; ring⟩
lemma P_pow {p k : ℕ} (hp : p.Prime) {x : ℚ}
    (h : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∀ n : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x ^ n = (p : ℚ) ^ (n * k) * u / v
  | 0 => by simpa using P_int hp 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact P_mul hp (P_pow hp h n) h
lemma P_div_val {p a n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {x : ℚ}
    (hva : padicValNat p n ≤ a)
    (h : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ a * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x / (n : ℚ) = (p : ℚ) ^ (a - padicValNat p n) * u / v := by
  have : Fact p.Prime := ⟨hp⟩
  set w := padicValNat p n
  set n' := n / p ^ w
  have hn_eq : n = p ^ w * n' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hn'_nd : ¬ p ∣ n' := by
    intro hd
    have hd1 : p ^ (w + 1) ∣ n := by rw [pow_succ, hn_eq]; exact Nat.mul_dvd_mul_left (p ^ w) hd
    have := (padicValNat_dvd_iff_le hn).mp hd1
    omega
  obtain ⟨u, v, hv, rfl⟩ := h
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn'z : ¬ (p : ℤ) ∣ (n' : ℤ) := by exact_mod_cast hn'_nd
  refine ⟨u, v * n', ndvd_mul hp hv hn'z, ?_⟩
  rw [hn_eq, Nat.cast_mul, Nat.cast_pow]
  have hpow : (p : ℚ) ^ a = (p : ℚ) ^ w * (p : ℚ) ^ (a - w) := by
    rw [← pow_add, Nat.add_sub_of_le hva]
  rw [hpow]
  have hpv0 : (p : ℚ) ^ w ≠ 0 := pow_ne_zero w hp0
  have hn'0 : (n' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0, Nat.mul_zero] at hn_eq; exact hn hn_eq)
  have hv0 := v_ne hv
  push_cast
  field_simp
theorem int_of_pdiv {p : ℕ} (hp : p.Prime) {k : ℕ} {x : ℚ} (z : ℤ) (hz : x = z)
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∃ w : ℤ, x = (p : ℚ) ^ k * w := by
  obtain ⟨u, v, hv, hx⟩ := hx
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have key : z * v = (p : ℤ) ^ k * u := by
    have : (z : ℚ) * v = (p : ℚ) ^ k * u := by
      rw [← hz, hx]; field_simp
    exact_mod_cast this
  have hcop : IsCoprime ((p : ℤ) ^ k) v := by
    apply IsCoprime.pow_left
    exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr hv
  have hd : (p : ℤ) ^ k ∣ z := by
    have : (p : ℤ) ^ k ∣ z * v := ⟨u, key⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, by rw [hz, hw]; push_cast; ring⟩
theorem pow_logDeriv {F G : PowerSeries ℚ}
    (hD : PowerSeries.X * PowerSeries.derivative ℚ F = F * G) (n : ℕ) :
    PowerSeries.X * PowerSeries.derivative ℚ (F ^ n) = F ^ n * (PowerSeries.C (n : ℚ) * G) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [PowerSeries.derivative_pow]
    have hpow : F ^ (n - 1) * F = F ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc PowerSeries.X * ((n : PowerSeries ℚ) * F ^ (n - 1) * PowerSeries.derivative ℚ F)
        = PowerSeries.C (n : ℚ) * (F ^ (n - 1) * (PowerSeries.X * PowerSeries.derivative ℚ F)) := by
          rw [← map_natCast PowerSeries.C n]; ring
      _ = PowerSeries.C (n : ℚ) * (F ^ (n - 1) * (F * G)) := by rw [hD]
      _ = (F ^ (n - 1) * F) * (PowerSeries.C (n : ℚ) * G) := by ring
      _ = F ^ n * (PowerSeries.C (n : ℚ) * G) := by rw [hpow]
theorem coeff_X_deriv (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℚ f) = (k : ℚ) * PowerSeries.coeff k f := by
  rcases k with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
end
end EulerApery
end
section
open PowerSeries Finset
open scoped PowerSeries
namespace EulerApery
noncomputable section
def Seed (c : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣ (c (m * p ^ s) : ℤ) - (c (m * p ^ (s-1)) : ℤ)
def Q (c : ℕ → ℕ) (p N : ℕ) : ℚ :=
  ∑ j ∈ Finset.Ico 1 N,
    (((c j : ℚ) - (if p ∣ j then (c (j/p) : ℚ) else 0)) / (j : ℚ)^2) *
      ((c (N-j) : ℚ) + (if p ∣ j then (c ((N-j)/p) : ℚ) else 0))
def QGood (c : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ N : ℕ, 0 < N → p ∣ N →
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ Q c p N = (p : ℚ) ^ padicValNat p N * u / v
abbrev LocalDiv (p k : ℕ) (x : ℚ) : Prop :=
  ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ)^k * u / v
def SeriesDiv (p k : ℕ) (f : ℚ⟦X⟧) : Prop := ∀ j, LocalDiv p k (coeff j f)
theorem gauss {c : ℕ → ℕ} (h : Seed c) :
    ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ s ∣ (c (m * p ^ s) : ℤ) - (c (m * p ^ (s-1)) : ℤ) := by
  intro p hp m s hm hs
  apply dvd_trans _ (h p hp m s hm hs)
  apply pow_dvd_pow
  split <;> omega
theorem local_neg {p k : ℕ} {x : ℚ} (h : LocalDiv p k x) : LocalDiv p k (-x) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  exact ⟨-a,b,hb,by push_cast; ring⟩
theorem local_sub {p k : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : LocalDiv p k x) (hy : LocalDiv p k y) : LocalDiv p k (x-y) := by
  rw [sub_eq_add_neg]
  exact P_add hp hx (local_neg hy)
theorem local_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : LocalDiv p 0 (n : ℚ) :=
  P_pow_dvd hp (by simp)
theorem ser_mul {p k l : ℕ} (hp : p.Prime) {F G : ℚ⟦X⟧}
    (hF : SeriesDiv p k F) (hG : SeriesDiv p l G) : SeriesDiv p (k+l) (F*G) := by
  intro i
  rw [coeff_mul]
  exact P_sum hp _ _ (fun ij _ => P_mul hp (hF ij.1) (hG ij.2))
theorem ser_pow {p : ℕ} (hp : p.Prime) {F : ℚ⟦X⟧}
    (hF : SeriesDiv p 0 F) (k : ℕ) : SeriesDiv p 0 (F ^ k) := by
  induction k with
  | zero =>
    intro i
    cases i with
    | zero =>
      simp only [pow_zero, coeff_zero_one]
      simpa only [Int.cast_one] using P_int hp 1
    | succ j =>
      rw [pow_zero, coeff_one, if_neg (by omega)]
      exact P_zero hp 0
  | succ k ih =>
    rw [pow_succ]
    exact ser_mul hp ih hF
def θ (F : ℚ⟦X⟧) := X * derivative ℚ F
theorem coeff_theta (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = (n : ℚ) * coeff n F :=
  coeff_X_deriv F n
theorem theta_mul (F G : ℚ⟦X⟧) : θ (F*G) = θ F * G + F * θ G := by
  unfold θ
  rw [Derivation.leibniz]
  ring
def prim (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun j => coeff j F / (j : ℚ)
theorem coeff_prim (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n (prim F) = coeff n F / (n : ℚ) := coeff_mk _ _
theorem prim_zero (F : ℚ⟦X⟧) : coeff 0 (prim F) = 0 := by
  simp [coeff_prim]
theorem theta_prim (F : ℚ⟦X⟧) (h : coeff 0 F = 0) : θ (prim F) = F := by
  ext j
  rw [coeff_theta, coeff_prim]
  by_cases hj : j = 0
  · simp [hj,h]
  · have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
    field_simp
theorem ser_prim {p : ℕ} (hp : p.Prime) {F : ℚ⟦X⟧}
    (h : ∀ j : ℕ, 0 < j → LocalDiv p (padicValNat p j) (coeff j F)) :
    SeriesDiv p 0 (prim F) := by
  intro j
  by_cases hj : j = 0
  · rw [hj, prim_zero]
    exact P_zero hp _
  · rw [coeff_prim]
    exact P_mono (P_div_val hp hj le_rfl (h j (by omega))) (by omega)
def S (c : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if j = 0 then 0 else (c j : ℚ)
def Sp (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : ℚ⟦X⟧ :=
  (S c).expand p hp.ne_zero
def delta (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : ℚ⟦X⟧ := S c - Sp c hp
def defLog (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : ℚ⟦X⟧ := prim (delta c hp)
def liftLog (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : ℚ⟦X⟧ := prim (defLog c hp)
theorem S_zero (c : ℕ → ℕ) : coeff 0 (S c) = 0 := by simp [S]
theorem Sp_zero (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : coeff 0 (Sp c hp) = 0 := by
  simp [Sp,coeff_expand,S_zero]
theorem S_integral (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : SeriesDiv p 0 (S c) := by
  intro j
  rw [S, coeff_mk]
  split
  · exact P_zero hp _
  · exact local_nat hp _
theorem Sp_integral (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : SeriesDiv p 0 (Sp c hp) := by
  intro j
  rw [Sp,coeff_expand]
  split
  · exact S_integral c hp _
  · exact P_zero hp _
theorem Sp_coeff (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    coeff j (Sp c hp) = if p ∣ j then (c (j/p) : ℚ) else 0 := by
  rw [Sp,coeff_expand]
  split
  next hd =>
    have hjp : 0 < j / p := Nat.div_pos (Nat.le_of_dvd hj hd) hp.pos
    simp [S,hjp.ne']
  · rfl
theorem delta_coeff (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    coeff j (delta c hp) = (c j : ℚ) - (if p ∣ j then (c (j/p) : ℚ) else 0) := by
  rw [delta,map_sub,Sp_coeff c hp hj]
  simp [S,hj.ne']
theorem delta_bound {c : ℕ → ℕ} (hs : Seed c) {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    {j : ℕ} (hj : 0 < j) : LocalDiv p (3 * padicValNat p j) (coeff j (delta c hp)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [delta_coeff c hp hj]
  by_cases h : p ∣ j
  · rw [if_pos h]
    set r := padicValNat p j
    have hr : 1 ≤ r := (padicValNat_dvd_iff_le hj.ne').mp (by simpa using h)
    obtain ⟨m,hm⟩ : p ^ r ∣ j := pow_padicValNat_dvd
    have hm0 : 0 < m := by
      by_contra! h0
      rw [show m = 0 by omega, mul_zero] at hm
      omega
    have hseed := hs p hp m r hm0 hr
    have hjm : m * p^r = j := (mul_comm _ _).trans hm.symm
    have hjd : m * p^(r-1) = j/p := by
      apply Nat.eq_div_of_mul_eq_right hp.ne_zero
      rw [mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr, hjm]
    rw [if_pos h7,hjm,hjd] at hseed
    obtain ⟨z,hz⟩ := hseed
    refine ⟨z,1,ndvd_one hp,?_⟩
    rw [Int.cast_one,div_one]
    exact_mod_cast hz
  · rw [if_neg h, sub_zero, padicValNat.eq_zero_of_not_dvd h, mul_zero]
    exact local_nat hp _
theorem liftLog_bound {c : ℕ → ℕ} (hs : Seed c) {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    {j : ℕ} (hj : 0 < j) :
    LocalDiv p (padicValNat p j) (coeff j (liftLog c hp)) := by
  rw [liftLog,defLog,coeff_prim,coeff_prim]
  have h₁ := P_div_val hp hj.ne' (by omega) (delta_bound hs hp h7 hj)
  have h₂ := P_div_val hp hj.ne' (by omega) h₁
  exact P_mono h₂ (by omega)
theorem liftLog_integral {c : ℕ → ℕ} (hs : Seed c) {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    SeriesDiv p 0 (liftLog c hp) := by
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [liftLog,prim_zero]
    exact P_zero hp _
  · exact P_mono (liftLog_bound hs hp h7 hj) (Nat.zero_le _)
theorem defLog_integral {c : ℕ → ℕ} (hs : Seed c) {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    SeriesDiv p 0 (defLog c hp) := by
  apply ser_prim hp
  exact fun _ hj => P_mono (delta_bound hs hp h7 hj) (by omega)
theorem Q_coeff (c : ℕ → ℕ) {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (hd : p ∣ N) :
    coeff N (liftLog c hp * (S c + Sp c hp)) = Q c p N := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    ← sum_range_add_sum_Ico _ (show 1 ≤ N from hN)]
  have h0 : coeff 0 (liftLog c hp) = 0 := prim_zero _
  simp only [sum_range_one,h0,zero_mul,zero_add,Nat.sub_self,map_add,S_zero,Sp_zero,
    add_zero,mul_zero]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hjl,hju⟩ := mem_Ico.mp hj
  have hnj := Nat.sub_pos_of_lt hju
  rw [liftLog,defLog,coeff_prim,coeff_prim,delta_coeff c hp hjl, Sp_coeff c hp hnj]
  simp only [Nat.dvd_sub_iff_right hju.le hd,S,coeff_mk,if_neg hnj.ne']
  ring
theorem Q_prim_integral {c : ℕ → ℕ} (hs : Seed c) (hg : QGood c)
    {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    SeriesDiv p 0 (prim (liftLog c hp * (S c + Sp c hp))) := by
  apply ser_prim hp
  intro j hj
  by_cases h : p ∣ j
  · rw [Q_coeff c hp hj h]
    exact hg p hp h7 j hj h
  · rw [padicValNat.eq_zero_of_not_dvd h]
    have hsp : SeriesDiv p 0 (S c + Sp c hp) := by
      intro i
      rw [map_add]
      exact P_add hp (S_integral c hp _) (Sp_integral c hp _)
    exact ser_mul hp (liftLog_integral hs hp h7) hsp j
end
end EulerApery
end
section
open Finset
open EulerApery AperyInput AperyEdges
namespace AperyResidues
noncomputable section
def second (n : ℕ) := A108628 (n-1)
def pt (R : Type*) [CommRing R] (j : ℕ) : Vec R := (T j, T (j-1))
section
variable (R : Type*) [CommRing R]
lemma pt_chain (N : ℕ) : Chain N (pt R) := by
  intro j _
  have h := congrArg (fun n : ℕ => (n : R)) (recur_nat j)
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  simp only [L, U, shear, pt, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Prod.mk.injEq,
    true_and]
  linear_combination 2 * h
lemma b_pt {j : ℕ} (hj : 0 < j) :
    b (pt R j) = 5*(A208675 j : R) := by
  have h := congrArg (fun n : ℕ => (n : R)) (first_nat j hj)
  simpa only [b,pt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h.symm
lemma c_pt {j : ℕ} (hj : 0 < j) :
    c (pt R j) = 5*(second j : R) := by
  have h := congrArg (fun n : ℕ => (n : R)) (second_nat j hj)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  simp only [c,pt,second]
  linear_combination -h
end
def summand (f : ℕ → ℕ) (p N j : ℕ) : ℚ :=
    (((f j : ℚ) - (if p ∣ j then (f (j/p) : ℚ) else 0)) / (j : ℚ)^2) *
      ((f (N-j) : ℚ) + (if p ∣ j then (f ((N-j)/p) : ℚ) else 0))
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
lemma integrality {f : ℕ → ℕ} (hs : Seed f) (hp : p.Prime) (h7 : 7 ≤ p)
    (N : ℕ) {j : ℕ} (hj : 0 < j) : LocalDiv p 0 (summand f p N j) := by
  have hb := liftLog_integral hs hp h7 j
  rw [liftLog,defLog,coeff_prim,coeff_prim,delta_coeff _ _ hj,div_div,← pow_two] at hb
  have hc : LocalDiv p 0 ((f (N-j) : ℚ) +
      (if p ∣ j then (f ((N-j)/p) : ℚ) else 0)) := by
    split
    · exact P_add hp (local_nat hp _) (local_nat hp _)
    · rw [add_zero]
      exact local_nat hp _
  exact P_mul hp hb hc
omit [Fact p.Prime] in
lemma Q_local {f : ℕ → ℕ} (hs : Seed f) (hp : p.Prime) (h7 : 7 ≤ p)
    (N : ℕ) : LocalDiv p 0 (Q f p N) := by
  change LocalDiv p 0 (∑ j ∈ Ico 1 N, summand f p N j)
  suffices ∀ S : Finset ℕ, (∀ j ∈ S, 0 < j) → LocalDiv p 0 (∑ j ∈ S, summand f p N j) from
    this _ (fun j hj => (mem_Ico.mp hj).1)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [sum_empty]
    exact P_zero hp _
  | @insert i S hi ih =>
    intro h
    rw [sum_insert hi]
    exact P_add hp (integrality hs hp h7 N (h _ (mem_insert_self _ _)))
      (ih fun j hj => h j (mem_insert_of_mem hj))
lemma valuation {s : ℕ} {x : ℚ} (hx : LocalDiv p 0 x) (a : ℤ_[p])
    (ha : (a : ℚ_[p]) = 25 * (x : ℚ_[p])) (he : PadicInt.toZModPow s a = 0)
    (h7 : 7 ≤ p) : LocalDiv p s x := by
  obtain ⟨u,v,hv,hx⟩ := hx
  have hv0 : v ≠ 0 := fun e => hv (e ▸ dvd_zero _)
  rw [pow_zero,one_mul] at hx
  have hh : a * (v : ℤ_[p]) = 25 * (u : ℤ_[p]) := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul,ha,hx]
    push_cast
    field_simp
    rw [show ((25 : ℤ_[p]) : ℚ_[p]) = 25 by exact map_ofNat PadicInt.Coe.ringHom 25]
    ring
  have hmod := congrArg (PadicInt.toZModPow s) hh
  simp only [map_mul,he,zero_mul,map_ofNat,map_intCast] at hmod
  have hp : p.Prime := Fact.out
  have hu : IsUnit (5 : ZMod (p^s)) := by
    simpa using (ZMod.isUnit_iff_coprime 5 (p^s)).2
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 5 < p))).symm.pow_right s)
  have hu' : (u : ZMod (p^s)) = 0 := by
    apply (hu.pow 2).mul_left_cancel
    rw [mul_zero, show (5 : ZMod (p^s))^2 = 25 by norm_num]
    exact hmod.symm
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd u (p^s)).mp hu'
  rw [Nat.cast_pow] at hd
  obtain ⟨w,hw⟩ := hd
  exact ⟨w,v,hv,by rw [hx,hw]; push_cast; rfl⟩
lemma lift_local {x : ℚ} (h : LocalDiv p 0 x) :
    ∃ a : ℤ_[p], (a : ℚ_[p]) = 25 * (x : ℚ_[p]) := by
  obtain ⟨u,v,hv,rfl⟩ := h
  have hv0 : v ≠ 0 := fun e => hv (e ▸ dvd_zero _)
  have hp : p.Prime := Fact.out
  have hu : IsUnit (v : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff, isCoprime_comm]
    exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hv
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu
  have hw' : (v : ℚ_[p]) * (w : ℚ_[p]) = 1 := by
    change (v : ℚ_[p]) * PadicInt.Coe.ringHom w = 1
    simpa using congrArg PadicInt.Coe.ringHom hw
  refine ⟨25 * (u : ℤ_[p]) * w, ?_⟩
  rw [pow_zero,one_mul]
  push_cast
  rw [show ((25 : ℤ_[p]) : ℚ_[p]) = 25 by exact map_ofNat PadicInt.Coe.ringHom 25]
  field_simp
  linear_combination (u : ℚ_[p]) * hw'
def Lift (p N : ℕ) [Fact p.Prime] (f : ℕ → ℕ) (A : ℕ → ℤ_[p]) : Prop :=
  ∀ j, 1 ≤ j → j < N → (A j : ℚ_[p]) = 25 * (summand f p N j : ℚ_[p])
lemma lift_exists {f : ℕ → ℕ} (hs : Seed f) (hp : p.Prime) (h7 : 7 ≤ p) (N : ℕ) :
    ∃ A, Lift p N f A := by
  have H : ∀ j : ℕ, ∃ a : ℤ_[p], 1 ≤ j → j < N →
      (a : ℚ_[p]) = 25 * (summand f p N j : ℚ_[p]) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨a,ha⟩ := lift_local (integrality hs hp h7 N hj)
      exact ⟨a,fun _ _ => ha⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose A hA using H
  exact ⟨A,hA⟩
lemma lift_sum {s N : ℕ} {f : ℕ → ℕ} (hs : Seed f) (hp : p.Prime) (h7 : 7 ≤ p)
    {A : ℕ → ℤ_[p]} (ha : Lift p N f A)
    (he : ∑ j ∈ Ico 1 N, PadicInt.toZModPow s (A j) = 0) : LocalDiv p s (Q f p N) := by
  apply valuation (Q_local hs hp h7 N) (∑ j ∈ Ico 1 N, A j) _ _ h7
  · change PadicInt.Coe.ringHom _ = 25 * (↑(∑ j ∈ Ico 1 N, summand f p N j) : ℚ_[p])
    rw [map_sum, Rat.cast_sum,mul_sum]
    exact sum_congr rfl fun j hj => ha j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  · rw [map_sum]
    exact he
lemma lift_scaled {N j : ℕ} {f : ℕ → ℕ} {A : ℕ → ℤ_[p]} (ha : Lift p N f A)
    (hj : 1 ≤ j) (hj' : j < N) :
    (j : ℤ_[p])^2 * A j =
    (5*(f j : ℤ_[p]) - (if p ∣ j then 5*(f (j/p) : ℤ_[p]) else 0)) *
    (5*(f (N-j) : ℤ_[p]) + (if p ∣ j then 5*(f ((N-j)/p) : ℤ_[p]) else 0)) := by
  apply PadicInt.ext
  rw [PadicInt.coe_mul,ha j hj hj',summand]
  have hh : (j : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have five : ((5 : ℤ_[p]) : ℚ_[p]) = 5 := map_ofNat PadicInt.Coe.ringHom 5
  split <;> push_cast <;> simp only [five] <;> field_simp <;> ring
lemma unit_pair_scaled {s N j : ℕ} (hn : (N : ZMod (p^s)) = 0) (hd : p ∣ N)
    {f : ℕ → ℕ} {A : ℕ → ℤ_[p]} (ha : Lift p N f A)
    (hj : 1 ≤ j) (hj' : j < N) (hu : ¬p ∣ j) :
    (j : ZMod (p^s))^2 * (PadicInt.toZModPow s (A j) + PadicInt.toZModPow s (A (N-j))) =
    2*(5*(f j : ZMod (p^s)))*(5*(f (N-j) : ZMod (p^s))) := by
  have hk : ¬ p ∣ N-j := fun h =>
    hu (by simpa [Nat.sub_sub_self hj'.le] using Nat.dvd_sub hd h)
  have h₁ := lift_scaled ha hj hj'
  have h₂ := lift_scaled ha (show 1 ≤ N-j by omega) (show N-j < N by omega)
  simp only [if_neg hu, if_neg hk, sub_zero,add_zero,Nat.sub_sub_self hj'.le] at h₁ h₂
  have he := congrArg (PadicInt.toZModPow s) (congrArg₂ (· + ·) h₁ h₂)
  simp only [map_add,map_mul,map_pow,map_natCast,map_ofNat] at he
  simp only [Nat.cast_sub hj'.le,hn,zero_sub,neg_sq] at he
  linear_combination he
lemma q_reduce {N s : ℕ} (hN : 1 ≤ N) (hn : (N : ZMod (p^s)) = 0)
    (h7 : 7 ≤ p) (hsb : Seed A208675) (hsc : Seed second)
    {A B : ℕ → ℤ_[p]} (ha : Lift p N A208675 A) (hb : Lift p N second B)
    (v : ℕ → Vec (ZMod (p^s))) (hv : (v 0).2 = 0) (hw : (shear 1 (v (N-1))).2 = 0)
    (hlaw : EdgeLaws N (pt (ZMod (p^s))) v
        (fun i => PadicInt.toZModPow s (A i)) (fun i => PadicInt.toZModPow s (B i))) :
    LocalDiv p s (Q A208675 p N) ∧ LocalDiv p s (Q second p N) := by
  have hp : p.Prime := Fact.out
  have h₂ : IsUnit (2 : ZMod (p^s)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p^s)).2
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))).symm.pow_right s)
  obtain ⟨h₁,h₂'⟩ := AperyEdges.cancel N _ v _ _ hN hn h₂ (pt_chain _ N) hv hw hlaw
  exact ⟨lift_sum hsb hp h7 ha h₁,lift_sum hsc hp h7 hb h₂'⟩
def plus (j : ℤ_[p]) (X D : Vec ℤ_[p]) : Vec ℤ_[p] :=
  (X.1 + j^3*D.1, X.2 + j^3*D.2)
def minus (j : ℤ_[p]) (Y E : Vec ℤ_[p]) : Vec ℤ_[p] :=
  (Y.1 - j^3*E.1, Y.2 - j^3*E.2)
lemma lift_multiple {N j : ℕ} {f : ℕ → ℕ} {A : ℕ → ℤ_[p]} (ha : Lift p N f A)
    (hj : 1 ≤ j) (hj' : j < N) (hd : p ∣ j) (u : ℤ_[p])
    (hu : 5*(f j : ℤ_[p]) = 5*(f (j/p) : ℤ_[p]) + (j : ℤ_[p])^3*u) :
    A j = (j : ℤ_[p]) * u * (5*(f (N-j) : ℤ_[p]) + 5*(f ((N-j)/p) : ℤ_[p])) := by
  have eq := lift_scaled ha hj hj'
  rw [if_pos hd,if_pos hd,hu,add_sub_cancel_left] at eq
  apply mul_left_cancel₀ (show (j : ℤ_[p])^2 ≠ 0 from pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
  rw [eq]
  ring
def proj (s : ℕ) (V : Vec ℤ_[p]) : Vec (ZMod (p^s)) :=
  (PadicInt.toZModPow s V.1, PadicInt.toZModPow s V.2)
lemma proj_L (s j : ℕ) (X : Vec ℤ_[p]) :
    proj s (L (j : ℤ_[p]) X) = L (j : ZMod (p^s)) (proj s X) := by
  simp [map_ofNat,proj,L]
lemma proj_U (s j : ℕ) (X : Vec ℤ_[p]) :
    proj s (U (j : ℤ_[p]) X) = U (j : ZMod (p^s)) (proj s X) := by
  simp [map_ofNat,proj,U]
lemma proj_pair (s : ℕ) (X Y : Vec ℤ_[p]) :
    PadicInt.toZModPow s (pair X Y) = pair (proj s X) (proj s Y) := by
  simp [proj,pair]
lemma proj_pt (s j : ℕ) : proj (p:=p) s (pt ℤ_[p] j) = pt (ZMod (p^s)) j := by
  simp [proj,pt]
lemma proj_shear (s : ℕ) (X : Vec ℤ_[p]) : proj s (shear 1 X) = shear 1 (proj s X) := by
  simp [map_ofNat,proj,shear]
lemma multiple_equation {N j s : ℕ} {f : ℕ → ℕ} {A : ℕ → ℤ_[p]}
    (ha : Lift p N f A) (hj : 1 ≤ j) (hj' : j < N) (hd : p ∣ j) (hn : p ∣ N)
    (F : Vec ℤ_[p] → ℤ_[p])
    (hf : ∀ i : ℕ, 0 < i → F (pt ℤ_[p] i) = 5*(f i : ℤ_[p]))
    (D E E' Y' : Vec ℤ_[p])
    (hx : F (pt ℤ_[p] j) = F (pt ℤ_[p] (j/p)) + (j : ℤ_[p])^3 * F D)
    (hy : F (pt ℤ_[p] (N-j)) = F (pt ℤ_[p] ((N-j)/p)) +
        (((N-j : ℕ) : ℤ_[p]))^3 * F E')
    (hy' : PadicInt.toZModPow s (F (pt ℤ_[p] (N-j))) = PadicInt.toZModPow s (F Y'))
    (he : PadicInt.toZModPow s (((N-j : ℕ) : ℤ_[p]) * F E') =
      -PadicInt.toZModPow s ((j : ℤ_[p]) * F E)) :
    PadicInt.toZModPow s (A j) + PadicInt.toZModPow s (A (N-j)) =
    PadicInt.toZModPow s (symmTerm F (j : ℤ_[p]) (pt ℤ_[p] (j/p)) (pt ℤ_[p] ((N-j)/p))
      (pt ℤ_[p] j) Y' D E) := by
  have hk : 0 < N-j := by omega
  have hd' := Nat.dvd_sub hn hd
  have hx' := Nat.div_pos (Nat.le_of_dvd hj hd) (Fact.out (p:=p.Prime)).pos
  have hy'' := Nat.div_pos (Nat.le_of_dvd hk hd') (Fact.out (p:=p.Prime)).pos
  rw [hf _ hj,hf _ hx'] at hx
  rw [hf _ hk,hf _ hy''] at hy
  rw [lift_multiple ha hj hj' hd (F D) hx,
    lift_multiple ha hk (by omega) hd' (F E') hy, Nat.sub_sub_self hj'.le,
    ← hf _ hj,← hf _ hx',← hf _ hk,← hf _ hy'',symmTerm]
  simp only [map_mul,map_add,map_sub] at he ⊢
  rw [hy',he]
  ring
def ReflectedEdge (p s j k : ℕ) [Fact p.Prime] (u w : Vec (ZMod (p^s))) : Prop :=
  let X := pt ℤ_[p] (j/p)
  let Y := pt ℤ_[p] (k/p)
  let X' := pt ℤ_[p] j
  ∃ D E E' a d : Vec ℤ_[p],
    let Y' := minus (j : ℤ_[p]) Y E
    X' = plus (j : ℤ_[p]) X D ∧
    pt ℤ_[p] k = plus (k : ℤ_[p]) Y E' ∧
    proj s Y' = pt (ZMod (p^s)) k ∧
    PadicInt.toZModPow s ((k : ℤ_[p])*E'.1) = -PadicInt.toZModPow s ((j : ℤ_[p])*E.1) ∧
    PadicInt.toZModPow s ((k : ℤ_[p])*E'.2) = -PadicInt.toZModPow s ((j : ℤ_[p])*E.2) ∧
    proj s a = u ∧ proj s d = w ∧
    dot X' Y' = dot X Y ∧
    (j : ℤ_[p])^2 * (pair (L (j : ℤ_[p]) Y') d - pair (U (j : ℤ_[p]) Y') a) =
      (b X' * b Y' - c X' * c Y') - (b X * b Y - c X * c Y)
lemma reflected_edge_law {N j s : ℕ}
    {A B : ℕ → ℤ_[p]} (ha : Lift p N A208675 A) (hb : Lift p N second B)
    (hj : 1 ≤ j) (hj' : j < N) (hd : p ∣ j) (hn : p ∣ N)
    (u w : Vec (ZMod (p^s))) (h : ReflectedEdge p s j (N-j) u w) :
    let aj := PadicInt.toZModPow s (A j) + PadicInt.toZModPow s (A (N-j))
    let bj := PadicInt.toZModPow s (B j) + PadicInt.toZModPow s (B (N-j))
    aj + bj = 0 ∧ aj - bj =
      2*(pair (L (j : ZMod (p^s)) (pt (ZMod (p^s)) (N-j))) w -
        pair (U (j : ZMod (p^s)) (pt (ZMod (p^s)) (N-j))) u) := by
  dsimp only
  obtain ⟨D,E,E',a,d,hx,hy,hY,he,hf,hv,hw,hi,ht⟩ := h
  let Y' := minus (j : ℤ_[p]) (pt ℤ_[p] ((N-j)/p)) E
  have hyp : proj s (pt ℤ_[p] (N-j)) = proj s Y' := (proj_pt s _).trans hY.symm
  have h1 := congrArg Prod.fst hyp
  have h2 := congrArg Prod.snd hyp
  simp only [proj] at h1 h2
  have hb' := multiple_equation (s:=s) ha hj hj' hd hn b (fun _ hj => b_pt _ hj) D E E' Y'
    (by rw [hx]; simp only [b,plus]; ring) (by rw [hy]; simp only [b,plus]; ring)
    (by simp only [b,map_add,map_mul,h1,h2])
    (by simp only [map_mul] at he hf; simp only [b,map_mul,map_add,map_ofNat]; linear_combination he +
      2 * hf)
  have hc' := multiple_equation (s:=s) hb hj hj' hd hn c (fun _ hj => c_pt _ hj) D E E' Y'
    (by rw [hx]; simp only [c,plus]; ring) (by rw [hy]; simp only [c,plus]; ring)
    (by simp only [c,map_sub,map_mul,h1,h2])
    (by simp only [map_mul] at he hf; simp only [c,map_mul,map_sub,map_ofNat]; linear_combination 2*he - hf)
  have hj0 : (j : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨h₁,h₂⟩ := multiple_pair _ hj0 (pt ℤ_[p] (j/p)) (pt ℤ_[p] ((N-j)/p))
    (pt ℤ_[p] j) Y' D E a d hx rfl hi ht
  rw [hb',hc',← map_add,← map_sub,h₁,h₂,map_zero,map_mul,map_ofNat,map_sub,proj_pair,
      proj_pair,proj_L,proj_U,hv,hw,show proj s Y' = _ from hY]
  exact ⟨rfl,rfl⟩
def Trajectory (p N s : ℕ) [Fact p.Prime] (v : ℕ → Vec (ZMod (p^s))) : Prop :=
  (v 0).2 = 0 ∧ (shear 1 (v (N-1))).2 = 0 ∧
  (∀ j, 1 ≤ j → j < N → ¬p ∣ j →
    Tangent (j : ZMod (p^s)) (pt (ZMod (p^s)) j) (shear 1 (v (j-1))) (v j)) ∧
  ∀ j, 1 ≤ j → j < N → p ∣ j → ReflectedEdge p s j (N-j) (shear 1 (v (j-1))) (v j)
def Curves : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, 7 ≤ p → ∀ N : ℕ, 0 < N → p ∣ N →
    letI : Fact p.Prime := ⟨hp⟩
    ∃ v, Trajectory p N (padicValNat p N) v
theorem fixed_trajectory (hsb : Seed A208675) (hsc : Seed second)
    (h7 : 7 ≤ p) {N : ℕ} (hN : 0 < N) (hd : p ∣ N)
    {s : ℕ} (hs : p^s ∣ N) {v : ℕ → Vec (ZMod (p^s))} (hv : Trajectory p N s v) :
    LocalDiv p s (Q A208675 p N) ∧ LocalDiv p s (Q second p N) := by
  have hp : p.Prime := Fact.out
  obtain ⟨A,ha⟩ := lift_exists hsb hp h7 N
  obtain ⟨B,hb⟩ := lift_exists hsc hp h7 N
  obtain ⟨h₁,h₂,hu,hm⟩ := hv
  have hn := (ZMod.natCast_eq_zero_iff N (p^s)).mpr hs
  refine q_reduce hN hn h7 hsb hsc ha hb v h₁ h₂ ?_
  intro j hj hj'
  by_cases h : p ∣ j
  · exact Or.inr (reflected_edge_law ha hb hj hj' h hd _ _ (hm j hj hj' h))
  · refine Or.inl ⟨(ZMod.isUnit_iff_coprime j (p^s)).mpr
      ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right s),hu j hj hj' h,?_,?_⟩
    · rw [b_pt _ hj,b_pt _ (show 0 < N-j by omega)]
      exact unit_pair_scaled hn hd ha hj hj' h
    · rw [c_pt _ hj,c_pt _ (show 0 < N-j by omega)]
      exact unit_pair_scaled hn hd hb hj hj' h
omit [Fact p.Prime] in
theorem curves_Q (hsb : Seed A208675) (hsc : Seed second) (h : Curves) :
    QGood A208675 ∧ QGood second := by
  constructor
  · intro q hp h7 N hN hd
    let _ : Fact q.Prime := ⟨hp⟩
    obtain ⟨_,hv⟩ := h q hp h7 N hN hd
    exact (fixed_trajectory hsb hsc h7 hN hd pow_padicValNat_dvd hv).1
  · intro q hp h7 N hN hd
    let _ : Fact q.Prime := ⟨hp⟩
    obtain ⟨_,hv⟩ := h q hp h7 N hN hd
    exact (fixed_trajectory hsb hsc h7 hN hd pow_padicValNat_dvd hv).2
end
end AperyResidues
end
section
namespace AperyFrames
noncomputable section
open AperyTate AperyResidues AperyInput EulerApery
variable {p : ℕ} [Fact p.Prime]
private theorem seedDiv {c : ℕ → ℕ} (hc : Seed c) (hp : 7 ≤ p) (h : ℕ) (hh : 0 < h) :
    ((p : ℤ_[p]) * (h : ℤ_[p]))^3 ∣ (c (p*h) : ℤ_[p]) - (c h : ℤ_[p]) := by
  have pr : p.Prime := Fact.out
  obtain ⟨k,m,hpm,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh.ne' p pr.ne_one
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun he => hpm (he ▸ dvd_zero p))
  have hu : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (pr.coprime_iff_not_dvd.mpr hpm))
  have hh' : m*p^k=h := (mul_comm _ _).trans hm.symm
  have he : m*p^(k+1) = p*h := by rw [← hh',pow_succ',mul_left_comm]
  have ht := hc p pr m (k+1) hm0 (by omega)
  rw [if_pos hp,he,Nat.add_sub_cancel,hh'] at ht
  obtain ⟨z,hz⟩ := ht
  have hv : (c (p*h) : ℤ_[p]) - (c h : ℤ_[p]) = (p : ℤ_[p])^(3*(k+1))*(z : ℤ_[p]) := by
    exact_mod_cast hz
  rw [hv]
  apply dvd_mul_of_dvd_left
  rw [mul_comm 3,pow_mul]
  apply pow_dvd_pow_of_dvd
  have hcast : (h : ℤ_[p]) = (p : ℤ_[p])^k * (m : ℤ_[p]) := by
    exact_mod_cast hm
  rw [hcast,← mul_assoc,← pow_succ']
  obtain ⟨u,hu'⟩ := isUnit_iff_dvd_one.mp hu
  exact ⟨u,by rw [mul_assoc,← hu', mul_one]⟩
private theorem pt_both (h : ℕ) (hh : 0 < h) :
    (pt ℤ_[p] h).1 = (A208675 h : ℤ_[p]) + 2*(second h : ℤ_[p]) ∧
    (pt ℤ_[p] h).2 = 2*(A208675 h : ℤ_[p]) - (second h : ℤ_[p]) := by
  have hb := first_nat h hh
  have hc := second_nat h hh
  have he : T h = A208675 h + 2*A108628 (h-1) := by omega
  have he' : T (h-1) + A108628 (h-1) = 2*A208675 h := by omega
  change (T h : ℤ_[p]) = _ ∧ (T (h-1) : ℤ_[p]) = _
  unfold second
  constructor
  · exact_mod_cast he
  · rw [eq_sub_iff_add_eq]
    exact_mod_cast he'
theorem pt_cubic_of_seed (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (h : ℕ) (hh : 0 < h) :
    ((p : ℤ_[p]) * (h : ℤ_[p]))^3 ∣ (pt ℤ_[p] (p*h)).1 - (pt ℤ_[p] h).1 ∧
    ((p : ℤ_[p]) * (h : ℤ_[p]))^3 ∣ (pt ℤ_[p] (p*h)).2 - (pt ℤ_[p] h).2 := by
  have hb' := seedDiv hb hp h hh
  have hc' := seedDiv hc hp h hh
  have hh' := Nat.mul_pos (by omega : 0 < p) hh
  have hbig := pt_both (p:=p) (p*h) hh'
  have hsmall := pt_both (p:=p) h hh
  rw [hbig.1,hbig.2,hsmall.1,hsmall.2]
  constructor
  · convert dvd_add hb' (dvd_mul_of_dvd_right hc' (2 : ℤ_[p])) using 1
    ring
  · convert dvd_sub (dvd_mul_of_dvd_right hb' (2 : ℤ_[p])) hc' using 1
    ring
private theorem pt_red (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (m n : ℕ) (hm : 0 < m) :
    PadicInt.toZMod ((pt ℤ_[p] (p^n*m)).1) = PadicInt.toZMod ((pt ℤ_[p] m).1) ∧
    PadicInt.toZMod ((pt ℤ_[p] (p^n*m)).2) = PadicInt.toZMod ((pt ℤ_[p] m).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    have hmp := Nat.mul_pos (pow_pos (by omega : 0 < p) n) hm
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := pt_cubic_of_seed hb hc hp (p^n*m) hmp
    have h1 := congrArg (PadicInt.toZMod (p:=p)) hu
    have h2 := congrArg (PadicInt.toZMod (p:=p)) hv
    rw [map_sub,map_mul,map_pow,map_mul,map_natCast,ZMod.natCast_self,
      zero_mul,zero_pow (by decide : (3:ℕ) ≠ 0),zero_mul,sub_eq_zero] at h1 h2
    exact ⟨h1.trans ih.1,h2.trans ih.2⟩
def detPt (p n : ℕ) [Fact p.Prime] : ℤ_[p] :=
  (pt ℤ_[p] (p^n*1)).1 * (pt ℤ_[p] (p^n*2)).2 -
  (pt ℤ_[p] (p^n*1)).2 * (pt ℤ_[p] (p^n*2)).1
theorem detPt_unit_of_seed (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (n : ℕ) : IsUnit (detPt p n) := by
  have h1 : pt ℤ_[p] 1 = (3,1) := by
    unfold pt
    rw [show T 1 = 3 by decide +kernel,show T (1-1)=1 by decide +kernel]
    norm_num
  have h2 : pt ℤ_[p] 2 = (19,3) := by
    unfold pt
    rw [show T 2 = 19 by decide +kernel,show T (2-1)=3 by decide +kernel]
    norm_num
  have h10 : (10:ZMod p) ≠ 0 := by
    have hnd : ¬ p ∣ 10 := by
      rw [show 10=2*5 by decide,(Fact.out : p.Prime).dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
    simpa using (mt (ZMod.natCast_eq_zero_iff 10 p).mp hnd)
  obtain ⟨ha,hb'⟩ := pt_red hb hc hp 1 n (by decide)
  obtain ⟨hc',hd⟩ := pt_red hb hc hp 2 n (by decide)
  by_contra h
  have he : PadicInt.toZMod (detPt p n) = 0 := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal]
    exact h
  rw [detPt,map_sub,map_mul,map_mul,ha,hb',hc',hd,h1,h2] at he
  simp only [map_one,map_ofNat] at he
  apply h10
  linear_combination -he
def testRow (f g : Series p) (h : ℕ) : ℤ_[p] :=
  ev (h : ℤ_[p]) f * (pt ℤ_[p] h).1 + ev (h : ℤ_[p]) g * (pt ℤ_[p] h).2
private theorem test_red {f g : Series p}
    (ht : ∀ h : ℕ, 0 < h → (h : ℤ_[p]) ∣ testRow f g h)
    (n m : ℕ) (hm : 0 < m) :
    PadicInt.toZModPow n (ev (0 : ℤ_[p]) f) *
      PadicInt.toZModPow n (pt ℤ_[p] (p^n*m)).1 +
    PadicInt.toZModPow n (ev (0 : ℤ_[p]) g) *
      PadicInt.toZModPow n (pt ℤ_[p] (p^n*m)).2 = 0 := by
  have hm' := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos n) hm
  obtain ⟨u,hu⟩ := ht (p^n*m) hm'
  have he : PadicInt.toZModPow n ((p^n*m : ℕ) : ℤ_[p]) =
      PadicInt.toZModPow n (0 : ℤ_[p]) := by
    rw [map_natCast,map_zero]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
  have hv := congrArg (PadicInt.toZModPow n (p:=p)) hu
  rw [testRow,map_add,map_mul,map_mul,map_mul,ev_eq he,ev_eq he,he,map_zero,zero_mul] at hv
  exact hv
theorem test_origin_of_seed (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (f g : Series p) (ht : ∀ h : ℕ, 0 < h → (h : ℤ_[p]) ∣ testRow f g h) :
    ev (0 : ℤ_[p]) f = 0 ∧ ev (0 : ℤ_[p]) g = 0 := by
  have both (n : ℕ) : PadicInt.toZModPow n (ev (0 : ℤ_[p]) f) = 0 ∧
      PadicInt.toZModPow n (ev (0 : ℤ_[p]) g) = 0 := by
    have h1 := test_red ht n 1 (by decide)
    have h2 := test_red ht n 2 (by decide)
    have hu := (detPt_unit_of_seed hb hc hp n).map (PadicInt.toZModPow n)
    constructor
    · apply hu.mul_left_cancel
      rw [mul_zero,detPt,map_sub,map_mul,map_mul]
      linear_combination PadicInt.toZModPow n (pt ℤ_[p] (p^n*2)).2 * h1 -
        PadicInt.toZModPow n (pt ℤ_[p] (p^n*1)).2 * h2
    · apply hu.mul_left_cancel
      rw [mul_zero,detPt,map_sub,map_mul,map_mul]
      linear_combination PadicInt.toZModPow n (pt ℤ_[p] (p^n*1)).1 * h2 -
        PadicInt.toZModPow n (pt ℤ_[p] (p^n*2)).1 * h1
  exact ⟨PadicInt.ext_of_toZModPow.mp fun n => (both n).1.trans (map_zero _).symm,
         PadicInt.ext_of_toZModPow.mp fun n => (both n).2.trans (map_zero _).symm⟩
theorem split_zero {f : Series p} (h : ev (0 : ℤ_[p]) f = 0) :
    f = (base p).varX * (base p).tail f := by
  rw [ev_origin,← map_zero (read p)] at h
  have he := (base p).split f
  rwa [read_inj h,map_zero,add_zero] at he
theorem independence_div_of_seed (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (f g : Series p) (r : ℕ)
    (ht : ∀ h : ℕ, 0 < h → (h : ℤ_[p])^r ∣ testRow f g h) :
    (base p).varX^r ∣ f ∧ (base p).varX^r ∣ g := by
  induction r generalizing f g with
  | zero => simp
  | succ r ih =>
    have ht' (h : ℕ) (hh : 0 < h) : (h:ℤ_[p]) ∣ testRow f g h :=
      dvd_trans (dvd_pow_self _ (by omega : r+1 ≠ 0)) (ht h hh)
    obtain ⟨hf,hg⟩ := test_origin_of_seed hb hc hp f g ht'
    have ht'' (h : ℕ) (hh : 0 < h) :
        (h : ℤ_[p])^r ∣ testRow ((base p).tail f) ((base p).tail g) h := by
      have he : testRow f g h =
          (h:ℤ_[p])*testRow ((base p).tail f) ((base p).tail g) h := by
        rw [testRow,testRow,ev_factor f hf,ev_factor g hg]
        ring
      have hval := ht h hh
      rw [he,pow_succ'] at hval
      exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hh.ne')).mp hval
    obtain ⟨hu,hv⟩ := ih _ _ ht''
    rw [pow_succ',split_zero hf,split_zero hg]
    exact ⟨mul_dvd_mul_left _ hu,mul_dvd_mul_left _ hv⟩
omit [Fact p.Prime] in
theorem zero_of_all_pow {f : Series p} (h : ∀ r : ℕ, (base p).varX^r ∣ f) : f = 0 := by
  apply (base p).poly_ext
  intro n
  rw [map_zero]
  apply Polynomial.ext
  intro i
  obtain ⟨u,hu⟩ := h (i+1)
  rw [hu,map_mul,map_pow,System.pol_X,Polynomial.coeff_X_pow_mul',
    if_neg (by omega),Polynomial.coeff_zero]
theorem independence_of_seed (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (f g : Series p) (ht : ∀ h : ℕ, 0 < h → testRow f g h = 0) :
    f = 0 ∧ g = 0 := by
  have hv (r : ℕ) := independence_div_of_seed hb hc hp f g r (by
    intro h hh
    rw [ht h hh]
    exact dvd_zero _)
  exact ⟨zero_of_all_pow (fun i => (hv i).1),zero_of_all_pow (fun i => (hv i).2)⟩
theorem scaled_div_of_seed (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (f g : Series p) (k r : ℕ) (hf : (p:Series p)^k ∣ f) (hg : (p:Series p)^k ∣ g)
    (ht : ∀ h : ℕ, 0 < h → (p : ℤ_[p])^k * (h : ℤ_[p])^r ∣ testRow f g h) :
    (p:Series p)^k * (base p).varX^r ∣ f ∧ (p:Series p)^k * (base p).varX^r ∣ g := by
  obtain ⟨F,rfl⟩ := hf
  obtain ⟨G,rfl⟩ := hg
  have ht' (h : ℕ) (hh : 0 < h) : (h : ℤ_[p])^r ∣ testRow F G h := by
    have he : testRow ((p:Series p)^k*F) ((p:Series p)^k*G) h =
        (p : ℤ_[p])^k * testRow F G h := by
      simp only [testRow,map_mul,map_pow,map_natCast]
      ring
    have hv := ht h hh
    rw [he] at hv
    apply (mul_dvd_mul_iff_left _).mp hv
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨hu,hv⟩ := independence_div_of_seed hb hc hp F G r ht'
  exact ⟨mul_dvd_mul_left _ hu,mul_dvd_mul_left _ hv⟩
end
end AperyFrames
end
section
open PowerSeries Finset
open scoped PowerSeries
namespace EulerApery
noncomputable section
theorem ser_add {p : ℕ} (hp : p.Prime) {F G : ℚ⟦X⟧}
    (hF : SeriesDiv p 0 F) (hG : SeriesDiv p 0 G) : SeriesDiv p 0 (F+G) := by
  intro j
  rw [map_add]
  exact P_add hp (hF j) (hG j)
theorem ser_sub {p : ℕ} (hp : p.Prime) {F G : ℚ⟦X⟧}
    (hF : SeriesDiv p 0 F) (hG : SeriesDiv p 0 G) : SeriesDiv p 0 (F-G) := by
  intro j
  rw [map_sub]
  exact local_sub hp (hF j) (hG j)
theorem ser_one {p : ℕ} (hp : p.Prime) : SeriesDiv p 0 1 := by
  simpa only [pow_zero] using ser_pow hp (S_integral (fun _ => 0) hp) 0
def H (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : ℚ⟦X⟧ :=
  prim (liftLog c hp) + prim (liftLog c hp)
  - prim (liftLog c hp * (S c + Sp c hp)) + liftLog c hp * defLog c hp
theorem H_integral {c : ℕ → ℕ} (hs : Seed c) (hg : QGood c)
    {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : SeriesDiv p 0 (H c hp) := by
  have hL : SeriesDiv p 0 (prim (liftLog c hp)) :=
    ser_prim hp (fun _ hj => liftLog_bound hs hp h7 hj)
  exact ser_add hp (ser_sub hp (ser_add hp hL hL) (Q_prim_integral hs hg hp h7))
    (ser_mul hp (liftLog_integral hs hp h7) (defLog_integral hs hp h7))
theorem theta_add (F G : ℚ⟦X⟧) : θ (F+G) = θ F + θ G := by
  simp only [θ,map_add,mul_add]
theorem theta_sub (F G : ℚ⟦X⟧) : θ (F-G) = θ F - θ G := by
  simp only [θ,map_sub,mul_sub]
theorem theta_liftLog (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    θ (liftLog c hp) = defLog c hp :=
  theta_prim _ (prim_zero _)
theorem theta_defLog (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    θ (defLog c hp) = S c - Sp c hp := by
  apply theta_prim
  rw [delta,map_sub,S_zero,Sp_zero,sub_zero]
theorem theta_H (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    θ (H c hp) = defLog c hp ^ 2 + liftLog c hp * (1 - Sp c hp)
      + liftLog c hp * (1 - Sp c hp) := by
  have h0 : coeff 0 (liftLog c hp) = 0 := prim_zero _
  have h1 : coeff 0 (liftLog c hp * (S c + Sp c hp)) = 0 := by
    simp only [coeff_zero_eq_constantCoeff_apply,map_mul,
      ← coeff_zero_eq_constantCoeff_apply (liftLog c hp),h0,zero_mul]
  rw [H,theta_add,theta_sub,theta_add,theta_prim _ h0,theta_prim _ h1,
    theta_mul,theta_liftLog,theta_defLog]
  ring
theorem parts {F G : ℚ⟦X⟧} {N : ℕ} (hF : θ F = C (N : ℚ) * F * G)
    (L : ℚ⟦X⟧) :
    coeff N (F * θ L) = (N : ℚ) * coeff N (F * (L * (1-G))) := by
  have h := coeff_theta (F*L) N
  rw [theta_mul,hF,mul_assoc (C (N : ℚ)),mul_assoc (C (N : ℚ)),map_add,coeff_C_mul] at h
  rw [show F * (L * (1-G)) = F*L - F*G*L by ring, map_sub]
  linear_combination h
def taylor2 (N : ℕ) (D : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  C (N : ℚ) * D + C ((N : ℚ)^2 / 2) * D^2
theorem paired_terms (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime)
    {F : ℚ⟦X⟧} {N : ℕ} (hF : θ F = C (N : ℚ) * F * Sp c hp) :
    coeff N (F * taylor2 N (defLog c hp)) =
      (N : ℚ)^3 * coeff N (F * (H c hp * (1 - Sp c hp))) / 2 := by
  have h₁ := parts hF (liftLog c hp)
  rw [theta_liftLog] at h₁
  have h₂ := parts hF (H c hp)
  rw [theta_H,mul_add,mul_add,map_add,map_add] at h₂
  rw [taylor2,mul_add,mul_left_comm F (C _),mul_left_comm F (C _),map_add,
      coeff_C_mul,coeff_C_mul]
  linear_combination (N : ℚ)*h₁ + (N : ℚ)^2/2*h₂
theorem paired_bound {c : ℕ → ℕ} (hs : Seed c) (hg : QGood c)
    {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) {F : ℚ⟦X⟧} {N r : ℕ}
    (hN : p ^ r ∣ N) (hi : SeriesDiv p 0 F) (hF : θ F = C (N : ℚ) * F * Sp c hp) :
    LocalDiv p (3*r) (coeff N (F * taylor2 N (defLog c hp))) := by
  rw [paired_terms c hp hF]
  have h2 : ¬p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hJ := ser_mul hp hi
    (ser_mul hp (H_integral hs hg hp h7) (ser_sub hp (ser_one hp) (Sp_integral c hp)))
  exact P_div_nat hp (P_mul hp (P_pow hp (P_pow_dvd hp hN) 3) (hJ N)) h2
end
end EulerApery
end
section
open PowerSeries Finset
open scoped PowerSeries
namespace EulerApery
noncomputable section
theorem exp_coeff_extended {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+3), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [exp_coeff_sum hf]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  have hk' : n < k := by
    simp only [mem_range] at hk
    omega
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk'
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  rw [hd,mul_zero]
theorem exp_tail_formula (N : ℕ) (D : ℚ⟦X⟧) (hD : coeff 0 D = 0) (j : ℕ) :
    coeff j ((exp ℚ).subst (C (N : ℚ)*D) - 1 - taylor2 N D) =
      ∑ h ∈ range j, ((N : ℚ)^(h+3) / ((h+3).factorial : ℚ)) * coeff j (D^(h+3)) := by
  have h0 : constantCoeff (C (N : ℚ)*D) = 0 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply D,hD,mul_zero]
  rw [map_sub,map_sub,exp_coeff_extended h0,sum_range_succ',sum_range_succ',
    sum_range_succ',taylor2,map_add]
  simp only [mul_pow, ← map_pow, coeff_C_mul]
  have eq :
      (∑ h ∈ range j, (1 / ((h+3).factorial : ℚ)) *
        ((N : ℚ)^(h+3) * coeff j (D^(h+3)))) =
      ∑ h ∈ range j, ((N : ℚ)^(h+3) / ((h+3).factorial : ℚ)) * coeff j (D^(h+3)) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [← eq]
  norm_num [Nat.factorial]
  ring
theorem exp_tail_bound {p N r : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hr : 0 < r) (hN : p^r ∣ N) {D : ℚ⟦X⟧} (hD : coeff 0 D = 0)
    (hd : SeriesDiv p 0 D) :
    SeriesDiv p (3*r) ((exp ℚ).subst (C (N : ℚ)*D) - 1 - taylor2 N D) := by
  have : Fact p.Prime := ⟨hp⟩
  intro j
  rw [exp_tail_formula N D hD j]
  apply P_sum hp
  intro h _
  have hleg := sub_one_mul_padicValNat_factorial (p := p) (h + 3)
  have hv : (p - 1) * padicValNat p (h + 3).factorial ≤ h + 3 := by omega
  have h6 : 6 * padicValNat p (h + 3).factorial ≤ h + 3 :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hv
  have hNp := P_pow hp (P_pow_dvd hp hN) (h+3)
  have hsplit : (h+3)*r = h*r + 3*r := by ring
  have hH1 : h ≤ h*r := Nat.le_mul_of_pos_right _ hr
  have hq := P_div_val hp (Nat.factorial_ne_zero (h + 3)) (by omega) hNp
  exact P_mono (P_mul hp hq (ser_pow hp hd (h+3) j)) (by omega)
theorem total_bound {c : ℕ → ℕ} (hs : Seed c) (hg : QGood c)
    {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) {F : ℚ⟦X⟧} {N r : ℕ}
    (hr : 0 < r) (hN : p ^ r ∣ N) (hi : SeriesDiv p 0 F)
    (hF : θ F = C (N : ℚ) * F * Sp c hp) :
    LocalDiv p (3*r) (coeff N (F * ((exp ℚ).subst (C (N : ℚ)*defLog c hp) - 1))) := by
  have hlow := paired_bound hs hg hp h7 hN hi hF
  have hhigh := ser_mul hp hi (exp_tail_bound (D := defLog c hp) hp h7 hr hN (prim_zero _)
    (defLog_integral hs hp h7))
  have h := hhigh N
  rw [zero_add,mul_sub F _ (taylor2 _ _),map_sub] at h
  have hadd := P_add hp h hlow
  rw [sub_add_cancel] at hadd
  exact hadd
end
end EulerApery
end
section
open PowerSeries Finset
open scoped PowerSeries
namespace EulerApery
noncomputable section
def logSeries (c : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun i => (c i : ℚ) / (i : ℚ)
theorem logSeries_zero (c : ℕ → ℕ) : constantCoeff (logSeries c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,logSeries,coeff_mk]
  simp
theorem defLog_eq (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    defLog c hp = PowerSeries.mk (fun i => if p ∣ i then coeff i (logSeries c) -
      coeff (i / p) (logSeries c) / (p : ℚ) else coeff i (logSeries c)) := by
  ext i
  rw [defLog,coeff_prim,coeff_mk]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [logSeries]
  rw [delta_coeff c hp hi]
  simp only [logSeries,coeff_mk]
  by_cases h : p ∣ i
  · rw [if_pos h,if_pos h,div_eq_mul_inv,sub_mul]
    rw [← div_mul_eq_div_div, ← Nat.cast_mul, Nat.div_mul_cancel h]
    ring
  · rw [if_neg h,if_neg h,sub_zero]
theorem dwork_split (c : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (M : ℕ)
    {E : ℚ⟦X⟧} (hE : E = (exp ℚ).subst (logSeries c)) :
    E ^ (p*M) = (E^M).expand p hp.ne_zero *
      (exp ℚ).subst (C ((p*M : ℕ) : ℚ) * defLog c hp) := by
  have hL := logSeries_zero c
  have hX : constantCoeff ((logSeries c).expand p hp.ne_zero) = 0 := by simp [hL]
  have hCL : constantCoeff (C (M : ℚ) * (logSeries c).expand p hp.ne_zero) = 0 := by
    simp [hX]
  have hCD : constantCoeff (C ((p*M : ℕ) : ℚ) * defLog c hp) = 0 := by
    rw [map_mul,← coeff_zero_eq_constantCoeff_apply (defLog c hp),defLog,prim_zero,mul_zero]
  rw [hE,← formalExp_C_nat_mul hL (p*M),log_split _ hp.pos M,← defLog_eq c hp,
    formalExp_add hCL hCD,formalExp_C_nat_mul hX,← formalExp_expand hL,map_pow]
theorem theta_expand (F : ℚ⟦X⟧) {p : ℕ} (hp : p.Prime) :
    θ (F.expand p hp.ne_zero) = C (p : ℚ) * (θ F).expand p hp.ne_zero := by
  ext j
  rw [coeff_theta,coeff_C_mul,coeff_expand,coeff_expand,coeff_theta]
  by_cases h : p ∣ j
  · rw [if_pos h,if_pos h, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' h]
  · simp [h]
theorem dwork_logDeriv {c : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (M : ℕ)
    {E : ℚ⟦X⟧} (hD : X * derivative ℚ E = E * S c) :
    θ ((E^M).expand p hp.ne_zero) =
      C ((p*M : ℕ) : ℚ) * (E^M).expand p hp.ne_zero * Sp c hp := by
  rw [theta_expand _ hp,θ,pow_logDeriv hD, map_mul,map_mul,expand_C,Sp,
    Nat.cast_mul,map_mul]
  ring
theorem E_integral {c : ℕ → ℕ} (hs : Seed c)
    {E : ℚ⟦X⟧} (hE : E = (exp ℚ).subst (logSeries c)) (n k : ℕ) :
    ∃ z : ℤ, coeff k (E ^ n) = (z : ℚ) := by
  rw [hE]
  exact integral c (gauss hs) n k
theorem dwork_integral {c : ℕ → ℕ} (hs : Seed c)
    {E : ℚ⟦X⟧} (hE : E = (exp ℚ).subst (logSeries c))
    {p : ℕ} (hp : p.Prime) (M : ℕ) :
    SeriesDiv p 0 ((E^M).expand p hp.ne_zero) := by
  intro j
  rw [coeff_expand]
  split
  · obtain ⟨z,hz⟩ := E_integral hs hE M (j/p)
    rw [hz]
    exact P_int hp z
  · exact P_zero hp _
theorem level_mul {c : ℕ → ℕ} (hs : Seed c) (hg : QGood c)
    {E : ℚ⟦X⟧} (h0 : constantCoeff E = 1) (hD : X * derivative ℚ E = E * S c)
    {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (M r : ℕ) (hr : 0 < r)
    (hN : p ^ r ∣ p*M) :
    ∃ z : ℤ, coeff (p*M) (E^(p*M)) - coeff M (E^M) = (p : ℚ)^(3*r) * z := by
  have hE : E = (exp ℚ).subst (logSeries c) := bridge c h0 hD
  obtain ⟨z₁,hz₁⟩ := E_integral hs hE (p*M) (p*M)
  obtain ⟨z₂,hz₂⟩ := E_integral hs hE M M
  refine int_of_pdiv hp (z₁-z₂) (by rw [hz₁,hz₂,Int.cast_sub]) ?_
  have h := total_bound hs hg hp h7 hr hN (dwork_integral hs hE hp M)
    (dwork_logDeriv hp M hD)
  rw [mul_sub,mul_one,map_sub,← dwork_split c hp M hE,coeff_expand_mul] at h
  exact h
theorem cubic {c : ℕ → ℕ} (hs : Seed c) (hg : QGood c)
    (E : ℚ⟦X⟧) (h0 : constantCoeff E = 1) (hD : X * derivative ℚ E = E * S c)
    (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (n : ℕ) (_hn : 0 < n)
    (r : ℕ) (hr : 0 < r) :
    ∃ z : ℤ, coeff (n*p^r) (E^(n*p^r)) - coeff (n*p^(r-1)) (E^(n*p^(r-1))) =
      (p : ℚ)^(3*r) * z := by
  have hm : n*p^r = p*(n*p^(r-1)) := by
    rw [mul_comm p, mul_assoc,← pow_succ, Nat.sub_add_cancel hr]
  have hN : p^r ∣ p*(n*p^(r-1)) := hm ▸ dvd_mul_left _ _
  rw [hm]
  exact level_mul hs hg h0 hD hp h7 _ _ hr hN
end
end EulerApery
end
section
namespace EulerApery.Seed726
open Finset
theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]
theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]
theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp
theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p
theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n := by
  have := Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega, show n + j - j = n by omega] at this
  exact this
theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j) := by
  have := Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this
theorem term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : k < M) :
    ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) * (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) *
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp
  have ha := choose_sub_id p M hM hp (p * k)
  have hb := choose_add_id p M (p * k)
  rw [hdiv] at ha hb
  set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  have hpk : p * k ≤ p * M := Nat.mul_le_mul_left p hk.le
  have hpM : 0 < p * M := Nat.mul_pos hp hM
  have hc : (((p * M).choose (p * k) : ℕ) : ℤ) * F = ((M.choose k : ℕ) : ℤ) * Q := by
    have c1 := choose_mul_sub (p * M) (p * k) hpM
    have c2 := choose_mul_sub M k hM
    have c1' : (((p * M - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) =
        (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M - p * k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c1
      simp only [Nat.cast_mul, Nat.cast_sub hpk] at this
      exact this
    have c2' : (((M - 1).choose k : ℕ) : ℤ) * (M : ℤ) =
        ((M.choose k : ℕ) : ℤ) * ((M : ℤ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c2
      simp only [Nat.cast_mul, Nat.cast_sub hk.le] at this
      exact this
    have hne : (p : ℤ) * ((M : ℤ) - k) ≠ 0 := by
      have : (k : ℤ) < M := by exact_mod_cast hk
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination (-F) * c1' + ((p : ℤ) * M) * ha + ((p : ℤ) * Q) * c2'
  have hd : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * F =
      (((M + k - 1).choose k : ℕ) : ℤ) * R := by
    have d1 := choose_pred_add_mul (p * M) (p * k) hpM
    have d2 := choose_pred_add_mul M k hM
    have d1' : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M + p * k) =
        (((p * M + p * k).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) := by
      exact_mod_cast d1
    have d2' : (((M + k - 1).choose k : ℕ) : ℤ) * ((M : ℤ) + k) =
        (((M + k).choose k : ℕ) : ℤ) * (M : ℤ) := by
      exact_mod_cast d2
    have hne : (p : ℤ) * ((M : ℤ) + k) ≠ 0 := by
      have : (0 : ℤ) < M := by exact_mod_cast hM
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination F * d1' + ((p : ℤ) * M) * hb - ((p : ℤ) * R) * d2'
  push_cast
  linear_combination ((((M - 1).choose k : ℕ) : ℤ) * Q * (((M + k - 1).choose k : ℕ) : ℤ) * R) * hc
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((M + k - 1).choose k : ℕ) : ℤ) * R) * ha
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((p * M - 1).choose (p * k) : ℕ) : ℤ) * F) * hd
theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases lt_or_ge k M with hk | hk
  · have hid := term_id p M k hp.pos hM hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hN : (((p * M : ℕ) : ℤ) : ZMod (p ^ E)) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hE
    have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
    push_cast at h2 hN
    simp only [hN, zero_sub, zero_add] at h2
    have hQ : (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
      rw [← prod_pow, ← prod_pow]
      apply prod_congr rfl
      intro i _
      ring
    rw [hQ] at h2
    have hu := isUnit_F p E (p * k + 1) hp
    set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
    have hu3 : IsUnit (F ^ 3) := hu.pow 3
    push_cast
    have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) * (((p * M - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        * (((p * M + p * k - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        - ((M.choose k : ℕ) : ZMod (p ^ E)) * (((M - 1).choose k : ℕ) : ZMod (p ^ E))
        * (((M + k - 1).choose k : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
      linear_combination h2
    exact (hu3.mul_left_eq_zero).1 this
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)
theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1),
          (p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), M.choose j * (M - 1).choose j * (M + j - 1).choose j : ℕ) : ℤ) := by
  push_cast
  rw [split_sum p M hp.pos]
  have e : ∀ x y z : ℤ, x + y - z = (x - z) + y := fun x y z => by ring
  rw [e, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    have := term_modE p M k E hp hM hE
    push_cast at this
    exact this
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h'
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h' _) _
theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht
theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw
theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]
theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]
theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]
theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩
theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2
theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring
theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]
theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod
theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2
theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_right p k))]
theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this
theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases le_or_gt M k with hk | hk
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hσa : σ ≤ a + 1 := by omega
  have hid := term_id p M k hp.pos hM hk
  rw [filter_mul_succ] at hid
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hσa' : σ = a + 1 := by omega
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h2 : p ^ (s - σ) ∣ (M + k - 1).choose k := by
      have e := Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega, show M + k - 1 - (k - 1) = M by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, e]
      exact Dvd.dvd.mul_left hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ M.choose k * (M - 1).choose k * (M + k - 1).choose k := by
      rw [two_mul, pow_add]
      exact mul_dvd_mul (Dvd.dvd.mul_right h1 _) h2
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : ((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) * (p * M - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))
        * (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ)
        - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 =
        (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot
theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
theorem t_id (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    ((N.choose j * (N - 1).choose j * (N + j - 1).choose j : ℕ) : ℤ) * (j : ℤ) ^ 3 =
      (N : ℤ) ^ 2 * ((N : ℤ) - j) *
        ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  have b := ch_succ_int (N - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega] at b
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub hj]; simp
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by rw [Nat.cast_sub hN]; simp
  rw [hj1, hN1] at b
  have c := Nat.choose_succ_right_eq (N + j - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega, show N + j - 1 - (j - 1) = N by omega,
    show N + j - 1 = N + (j - 1) by omega] at c
  have c' : (((N + (j - 1)).choose j : ℕ) : ℤ) * (j : ℤ) =
      (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ) * (N : ℤ) := by exact_mod_cast c
  rw [show N + j - 1 = N + (j - 1) by omega]
  push_cast
  set A := (((N - 1).choose (j - 1) : ℕ) : ℤ)
  set B := (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)
  linear_combination (((N - 1).choose j : ℤ) * (j : ℤ) * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * (-a')
    + ((N : ℤ) * A * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * b
    + ((N : ℤ) * A * (A * ((N : ℤ) - j))) * c'
theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this
theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]
theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]
theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this
theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]
theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2
theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _
  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring
theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) := by
  have hN0 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s))) =
      -((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) +
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 3 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (t_id (m * p ^ s) j hN0 hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * ((J * J⁻¹) ^ 2 + J * J⁻¹ + 1) - Nz ^ 2 * Kc * (J⁻¹) ^ 2) * hu + (J⁻¹) ^ 3 * h
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc -((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y) +
      ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * (-(m : ZMod (p ^ (3 * s))) ^ 2 * y +
        (m : ZMod (p ^ (3 * s))) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))) := by ring
    _ = 0 := by rw [h0, zero_mul]
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => (((p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)
theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  intro p hp m s hm hs
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    push_cast at this
    exact_mod_cast this
end EulerApery.Seed726
namespace EulerApery
def input726 (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), k.choose j * (k - 1).choose j * (k + j - 1).choose j
theorem seed726 : Seed input726 := Seed726.seed_full
theorem reduce726 (hg : QGood input726) :
    ∀ E : PowerSeries ℚ, PowerSeries.constantCoeff E = 1 →
    PowerSeries.X * PowerSeries.derivative ℚ E = E * S input726 →
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, PowerSeries.coeff (n*p^r) (E^(n*p^r)) -
          PowerSeries.coeff (n*p^(r-1)) (E^(n*p^(r-1))) = (p : ℚ)^(3*r)*m :=
  cubic seed726 hg
end EulerApery
end
section
namespace EulerApery.Seed728
def c (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), m.choose j * (m+1).choose j * (m+j+1).choose j
open Finset
theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]
theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]
theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp
theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p
theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)
theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)
theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h
theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht
theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw
theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]
theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]
theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]
theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩
theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2
theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring
theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]
theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod
theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2
theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this
theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this
theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]
theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]
theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this
theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]
theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2
theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _
  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring
theorem pk_pred_div (p k : ℕ) (hp : 0 < p) (hk : 0 < k) : (p * k - 1) / p = k - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show p * (k' + 1) - 1 = p * k' + (p - 1) by rw [mul_add, mul_one]; omega,
    Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p)]
  simp
theorem cq_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    (((p * M).choose (p * k) : ℕ) : ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      ((M.choose k : ℕ) : ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hpM : 0 < p * M := Nat.mul_pos hp hM
  have ha := choose_sub_id p M hM hp (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega, pk_pred_div p k hp hk] at ha
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  have e1 := Nat.add_one_mul_choose_eq (p * M - 1) (p * k - 1)
  rw [show p * M - 1 + 1 = p * M by omega, show p * k - 1 + 1 = p * k by omega] at e1
  have e2 := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
  rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e2
  have e1' : ((p : ℤ) * M) * (((p * M - 1).choose (p * k - 1) : ℕ) : ℤ) =
      (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * k) := by exact_mod_cast e1
  have e2' : (M : ℤ) * (((M - 1).choose (k - 1) : ℕ) : ℤ) = ((M.choose k : ℕ) : ℤ) * (k : ℤ) := by
    exact_mod_cast e2
  have hne : (p : ℤ) * k ≠ 0 := by
    have : (0 : ℤ) < p * k := by exact_mod_cast hpk
    omega
  apply mul_right_cancel₀ hne
  linear_combination (-F) * e1' + ((p : ℤ) * Q) * e2' + ((p : ℤ) * M) * ha
theorem cr_id (p M k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + (k - 1)).choose (k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hb := choose_add_id p M (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega, pk_pred_div p k hp hk] at hb
  exact hb
theorem choose_shift (N k : ℕ) (hk : 0 < k) : (N + k - 1).choose N = (N + (k - 1)).choose (k - 1) := by
  rw [show N + k - 1 = N + (k - 1) by omega, Nat.choose_symm_add]
theorem v_term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hc := cq_id p M k hp hM hk
  have hd := cr_id p M k hp hk
  rw [choose_shift (p * M) (p * k) hpk, choose_shift M k hk]
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  push_cast
  linear_combination ((((p * M).choose (p * k) : ℕ) : ℤ) * F + ((M.choose k : ℕ) : ℤ) * Q) *
      (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) * F * hc
    + ((M.choose k : ℕ) : ℤ) ^ 2 * Q ^ 2 * hd
theorem v_zero (N : ℕ) (hN : 0 < N) : (N.choose 0) ^ 2 * (N + 0 - 1).choose N = 0 := by
  rw [Nat.choose_eq_zero_of_lt (by omega : N + 0 - 1 < N), mul_zero]
theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero, v_zero (p * M) (Nat.mul_pos hp.pos hM), v_zero M hM]
    simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hid := v_term_id p M k hp.pos hM hk0
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣ (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ (M.choose k) ^ 2 * (M + k - 1).choose M := by
      rw [mul_comm 2 (s - σ), pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      (((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ)) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : (((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))) ^ 2 *
          (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ)) * F ^ 3 =
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero, v_zero (p * M) (Nat.mul_pos hp.pos hM), v_zero M hM]
    simp
  have hid := v_term_id p M k hp.pos hM hk0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ E)) * (M : ZMod (p ^ E))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M) (p ^ E)).2 hE
    push_cast at this; exact this
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
  push_cast at h2
  rw [hN] at h2
  simp only [zero_sub, zero_add] at h2
  have hQ : (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _
    ring
  rw [hQ] at h2
  have hu := isUnit_F p E (p * k) hp
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
  have hu3 : IsUnit (F ^ 3) := hu.pow 3
  push_cast
  have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) ^ 2 *
        (((p * M + p * k - 1).choose (p * M) : ℕ) : ZMod (p ^ E))
      - ((M.choose k : ℕ) : ZMod (p ^ E)) ^ 2 * (((M + k - 1).choose M : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
    linear_combination h2
  exact (hu3.mul_left_eq_zero).1 this
theorem v_id (N j : ℕ) (hj : 0 < j) :
    (((N.choose j) ^ 2 * (N + j - 1).choose N : ℕ) : ℤ) * (j : ℤ) ^ 2 =
      (N : ℤ) ^ 2 * ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [Nat.choose_eq_zero_of_lt hj]
    simp
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  rw [choose_shift N j hj]
  push_cast
  linear_combination (-((((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)) *
    (((N.choose j : ℕ) : ℤ) * (j : ℤ) + (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ))) * a'
theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ℤ) := by
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ZMod (p ^ (3 * s))) =
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (v_id (m * p ^ s) j hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * (J * J⁻¹ + 1)) * hu + (J⁻¹) ^ 2 * h
  rw [sum_congr rfl hterm, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y)
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * ((m : ZMod (p ^ (3 * s))) ^ 2 * y) := by ring
    _ = 0 := by rw [h0, zero_mul]
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          ((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          ((m * p ^ (s - 1)).choose j) ^ 2 * (m * p ^ (s - 1) + j - 1).choose (m * p ^ (s - 1))
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1), ((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), (M.choose j) ^ 2 * (M + j - 1).choose M : ℕ) : ℤ) := by
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    exact term_modE p M k E hp hM hE
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h' ⊢
    exact Dvd.dvd.mul_right (dvd_pow h' two_ne_zero) _
theorem tele_term (n x : ℕ) :
    ((n.choose (x + 1) * (n + 1).choose (x + 1) * (n + (x + 1) + 1).choose (x + 1) : ℕ) : ℚ) -
      ((((n + 1).choose (x + 1)) ^ 2 * (n + 1 + (x + 1) - 1).choose (n + 1) : ℕ) : ℚ) =
    ((((n.choose (x + 1)) ^ 2 * (n + 1 + (x + 1)).choose (x + 1)) : ℕ) : ℚ) -
      ((((n.choose x) ^ 2 * (n + 1 + x).choose x) : ℕ) : ℚ) := by
  have f1 := Nat.add_one_mul_choose_eq n x
  have f2 := ch_succ_int n x
  have f3 := Nat.add_one_mul_choose_eq (n + 1 + x) x
  have f4 : (n + 1 + (x + 1) - 1).choose (n + 1) = (n + 1 + x).choose x := by
    rw [show n + 1 + (x + 1) - 1 = n + 1 + x by omega, Nat.choose_symm_add]
  rw [f4, show n + (x + 1) + 1 = n + 1 + x + 1 by ring, show n + 1 + (x + 1) = n + 1 + x + 1 by ring]
  have hx : ((x : ℚ) + 1) ≠ 0 := by positivity
  have g1 : (((n + 1).choose (x + 1) : ℕ) : ℚ) = ((n : ℚ) + 1) * ((n.choose x : ℕ) : ℚ) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℕ => (t : ℚ)) f1
    push_cast at this
    linarith
  have g2 : ((n.choose (x + 1) : ℕ) : ℚ) = ((n.choose x : ℕ) : ℚ) * ((n : ℚ) - x) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℤ => (t : ℚ)) f2
    push_cast at this
    linarith
  have g3 : (((n + 1 + x + 1).choose (x + 1) : ℕ) : ℚ) =
      ((n : ℚ) + 1 + x + 1) * (((n + 1 + x).choose x : ℕ) : ℚ) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℕ => (t : ℚ)) f3
    push_cast at this
    linarith
  push_cast
  rw [g1, g2, g3]
  field_simp
  ring
theorem c_eq (n : ℕ) : ((EulerApery.Seed728.c n : ℕ) : ℚ) =
    ∑ j ∈ range (n + 1 + 1), ((((n + 1).choose j) ^ 2 * (n + 1 + j - 1).choose (n + 1) : ℕ) : ℚ) := by
  have step : ∀ L : ℕ, ∑ k ∈ range (L + 1),
      (((n.choose k * (n + 1).choose k * (n + k + 1).choose k : ℕ) : ℚ) -
        ((((n + 1).choose k) ^ 2 * (n + 1 + k - 1).choose (n + 1) : ℕ) : ℚ)) =
      ((((n.choose L) ^ 2 * (n + 1 + L).choose L) : ℕ) : ℚ) := by
    intro L
    induction L with
    | zero =>
      simp
    | succ x ih =>
      rw [sum_range_succ, ih, tele_term n x]
      ring
  have h := step (n + 1)
  rw [Nat.choose_eq_zero_of_lt (show n < n + 1 by omega), sum_sub_distrib] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Nat.cast_zero] at h
  rw [sub_eq_zero] at h
  rw [← h, sum_range_succ, Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]
  unfold EulerApery.Seed728.c
  push_cast
  ring
theorem c_eq_int (N : ℕ) (hN : 0 < N) : ((EulerApery.Seed728.c (N - 1) : ℕ) : ℤ) =
    ((∑ j ∈ range (N + 1), (N.choose j) ^ 2 * (N + j - 1).choose N : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := c_eq n
  exact_mod_cast this
theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (EulerApery.Seed728.c (m * p ^ s - 1) : ℤ) - (EulerApery.Seed728.c (m * p ^ (s - 1) - 1) : ℤ) := by
  intro p hp m s hm hs
  have hN1 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [c_eq_int _ hN1, c_eq_int _ hM]
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    exact_mod_cast this
end EulerApery.Seed728
namespace EulerApery
def input728 (k : ℕ) : ℕ := Seed728.c (k-1)
theorem seed728 : Seed input728 := Seed728.seed_full
theorem reduce728 (hg : QGood input728) :
    ∀ E : PowerSeries ℚ, PowerSeries.constantCoeff E = 1 →
    PowerSeries.X * PowerSeries.derivative ℚ E = E * S input728 →
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, PowerSeries.coeff (n*p^r) (E^(n*p^r)) -
          PowerSeries.coeff (n*p^(r-1)) (E^(n*p^(r-1))) = (p : ℚ)^(3*r)*m :=
  cubic seed728 hg
end EulerApery
end
section
namespace AperyFrames
noncomputable section
open AperyTate AperyResidues EulerApery
variable {p : ℕ} [Fact p.Prime]
theorem independence (hp : 7 ≤ p) (f g : Series p)
    (ht : ∀ h : ℕ, 0 < h →
      ev (h : ℤ_[p]) f * (pt ℤ_[p] h).1 + ev (h : ℤ_[p]) g * (pt ℤ_[p] h).2 = 0) :
    f = 0 ∧ g = 0 :=
  independence_of_seed seed726 seed728 hp f g ht
end
end AperyFrames
end
section
namespace AperyTate
open Polynomial AperyDivision
noncomputable section
namespace System
variable (S : System)
def bi (n : ℕ) : S.poly.poly.Lim →+* (S.R n)[X][X] := S.poly.pol n
lemma down_bi {m n : ℕ} (e : m ≤ n) (f : S.poly.poly.Lim) :
    (S.bi n f).map (mapRingHom (S.down e)) = S.bi m f := f.property e
def Normal (t v : S.Lim) (P : S.poly.poly.Lim) (α β : S.poly.Lim)
    (Q : S.poly.poly.Lim) (r : S.poly.Lim) : Prop :=
  ∀ n, Form (S.atN n t) (S.atN n v) (S.bi n P) (S.pol n α) (S.pol n β) (S.bi n Q) (S.pol n r)
theorem division (t v : S.Lim) (P : S.poly.poly.Lim) :
    ∃ α β Q r, S.Normal t v P α β Q r := by
  choose α β Q r h using fun n => form_exists (S.atN n t) (S.atN n v) (S.bi n P)
  have compat : ∀ {m n : ℕ}, ∀ e : m ≤ n, (α n).map (S.down e) = α m ∧
      (β n).map (S.down e) = β m ∧ (Q n).map (mapRingHom (S.down e)) = Q m ∧
      (r n).map (S.down e) = r m := by
    intro m n e
    have he := (h n).map_ring (S.down e)
    rw [S.down_bi,down_at,down_at] at he
    exact AperyDivision.unique he (h m)
  exact ⟨S.ofPol α fun e => (compat e).1,
         S.ofPol β fun e => (compat e).2.1,
         S.poly.ofPol Q fun e => (compat e).2.2.1,
         S.ofPol r fun e => (compat e).2.2.2, h⟩
end System
end
end AperyTate
end
section
namespace AperyTate
noncomputable section
open Polynomial AperyDivision
variable {R : Type*} [CommRing R]
def sample (h : ℕ) (P : R[X][X]) : R[X] := P.map (evalRingHom (h:R))
def TraceTest (t v : R) (P : R[X][X]) (h : ℕ) : Prop :=
  ∃ φ : R[X] → R, φ (sample h P) = 0 ∧
    (∀ P Q, φ (P+Q) = φ P + φ Q) ∧
    (∀ Q, φ (sample h (T t v Q)) = 0) ∧
    ∀ r : R[X], r.natDegree ≤ h+1 → φ r = r.coeff (h+1)
lemma trace_remainder {t v : R} {P : R[X][X]} {α β : R[X]} {Q : R[X][X]} {r : R[X]}
    (he : Form t v P α β Q r) {h : ℕ} (hφ : TraceTest t v P h) (hr : r.natDegree ≤ h+1) :
    (if h = 0 then β.eval (h:R) else 0) + r.coeff (h+1) = 0 := by
  obtain ⟨φ,hP,hadd,hT,hlo⟩ := hφ
  have hc : sample h (r.map C) = r := by
    ext i
    rw [sample,coeff_map,coeff_map]
    exact eval_C
  have h1 : sample h (C α) = C (α.eval (h:R)) := by rw [sample,map_C]; rfl
  have h2 : sample h (C β * X) = C (β.eval (h:R)) * X := by
    rw [sample,Polynomial.map_mul,map_C,Polynomial.map_X]; rfl
  have ha : ∀ a b : R[X][X], sample h (a+b) = sample h a + sample h b :=
    fun _ _ => Polynomial.map_add _
  rw [he.2,ha,ha,ha,hc,h1,h2,hadd,hadd,hadd,hT,hlo _ hr,
      hlo _ (by rw [natDegree_C]; omega),
      hlo _ (by exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))),
      coeff_C_mul,coeff_X,coeff_C,if_neg (by omega),zero_add,add_zero] at hP
  by_cases h0 : h = 0
  · simpa [h0] using hP
  · simpa [h0,show h+1 ≠ 1 by omega] using hP
theorem rem_zero {t v : R} {P : R[X][X]} {α β : R[X]} {Q : R[X][X]} {r : R[X]}
    (he : Form t v P α β Q r) (hφ : ∀ h : ℕ, 0 < h → TraceTest t v P h) : r = 0 := by
  by_contra hn
  have h : r.coeff r.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have h₂ : 2 ≤ r.natDegree := by
    by_contra h'
    rcases (show r.natDegree = 0 ∨ r.natDegree = 1 by omega) with hrs | hrs
    · exact h (hrs ▸ he.1.1)
    · exact h (hrs ▸ he.1.2)
  have hh := trace_remainder he (hφ (r.natDegree-1) (by omega)) (by omega)
  rw [if_neg (by omega),zero_add,Nat.sub_add_cancel (by omega)] at hh
  exact h hh
theorem beta_zero {t v : R} {P : R[X][X]} {α β : R[X]} {Q : R[X][X]} {r : R[X]}
    (he : Form t v P α β Q r) (hφ : ∀ h : ℕ, TraceTest t v P h) : β.coeff 0 = 0 := by
  have hr := rem_zero he (fun h _ => hφ h)
  have hh := trace_remainder he (hφ 0) (by simp [hr])
  rw [if_pos rfl,hr,coeff_zero,add_zero,Nat.cast_zero] at hh
  exact (coeff_zero_eq_eval_zero _).trans hh
end
end AperyTate
end
section
namespace AperyTate
open Polynomial AperyDivision
noncomputable section
abbrev Params (p : ℕ) := (base p).poly.poly
abbrev Family (p : ℕ) := (Params p).poly.poly.Lim
def tvar (p : ℕ) : (Params p).Lim := (base p).poly.varX
def vvar (p : ℕ) : (Params p).Lim := (base p).poly.const (base p).varX
variable {p : ℕ}
def spec {R : Type*} [CommRing R] (t v : R) : R[X][X] →+* R :=
  (evalRingHom t).comp (mapRingHom (evalRingHom v))
lemma spec_def {R : Type*} [CommRing R] (t v : R) (f : R[X][X]) :
    spec t v f = (f.map (evalRingHom v)).eval t := rfl
def point {n : ℕ} (t v : ZMod (p^n)) : (Params p).R n →+* ZMod (p^n) := spec t v
lemma point_t {n : ℕ} (t v : ZMod (p^n)) :
    point t v ((Params p).atN n (tvar p)) = t := by
  change spec t v X = t
  rw [spec_def,Polynomial.map_X,eval_X]
lemma point_v {n : ℕ} (t v : ZMod (p^n)) :
    point t v ((Params p).atN n (vvar p)) = v := by
  change spec t v (C X) = v
  rw [spec_def,map_C,eval_C]
  exact eval_X
variable [Fact p.Prime]
def System.atV (S : System) (v : S.Lim) (f : S.poly.poly.Lim) : S.poly.Lim :=
  S.ofPol (fun n => (S.bi n f).map (evalRingHom (S.atN n v))) (by
    intro m n e
    apply Polynomial.ext
    intro i
    rw [coeff_map,coeff_map,coeff_map,← S.down_bi e f,coeff_map]
    change S.down e (((S.bi n f).coeff i).eval _) =
      (((S.bi n f).coeff i).map (S.down e)).eval _
    rw [← eval_map_apply, System.down_at])
lemma two_test (f : (Params p).Lim)
    (h : ∀ n (t v : ZMod (p^n)), point t v ((Params p).atN n f) = 0) :
    f = 0 := by
  have h₁ (x : ℤ_[p]) : (base p).atV (embed p x) f = 0 := by
    apply test
    intro i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [ev_spec,map_zero]
    exact h n (PadicInt.toZModPow n ((p : ℤ_[p])^i)) (PadicInt.toZModPow n x)
  apply System.cf_ext
  intro i
  rw [System.cf_zero]
  apply test
  intro j
  have he := h₁ ((p : ℤ_[p])^j)
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hu := congrArg ((base p).pol n) he
  rw [System.atV,System.pol_ofPol,map_zero] at hu
  rw [ev_spec,map_zero]
  have heval := congrArg (fun g : ((base p).R n)[X] => g.coeff i) hu
  simp only [coeff_map,coeff_zero] at heval
  exact heval
def slice (P : Family p) {n : ℕ} (t v : ZMod (p^n)) : (ZMod (p^n))[X][X] :=
  ((Params p).bi n P).map (mapRingHom (point t v))
def Tests (P : Family p) (initial : ℕ) : Prop :=
  ∀ n (t v : ZMod (p^n)), ∀ h, initial ≤ h → TraceTest t v (slice P t v) h
theorem remainder_vanish {P : Family p} {α β : (Params p).poly.Lim}
    {Q : Family p} {r : (Params p).poly.Lim}
    (he : (Params p).Normal (tvar p) (vvar p) P α β Q r) (ht : Tests P 1) :
    r = 0 := by
  apply System.cf_ext
  intro i
  rw [System.cf_zero]
  apply two_test
  intro n t v
  have e := (he n).map_ring (point t v)
  rw [point_t,point_v] at e
  have h0 := rem_zero e (ht n t v)
  rw [System.at_cf,← coeff_map,h0,coeff_zero]
theorem beta_vanish {P : Family p} {α β : (Params p).poly.Lim}
    {Q : Family p} {r : (Params p).poly.Lim}
    (he : (Params p).Normal (tvar p) (vvar p) P α β Q r) (ht : Tests P 0) :
    (Params p).cf 0 β = 0 := by
  apply two_test
  intro n t v
  have e := (he n).map_ring (point t v)
  rw [point_t,point_v] at e
  have h0 := beta_zero e (fun h => ht n t v h (Nat.zero_le _))
  rw [System.at_cf,← coeff_map]
  exact h0
end
end AperyTate
end
section
namespace AperyBlock
noncomputable section
open AperyTate Finset
abbrev Tri (p : ℕ) := (Params p).poly
def a (p : ℕ) : Family p := (Tri p).varX
def t (p : ℕ) : (Tri p).Lim := (Params p).const (tvar p)
def v (p : ℕ) : (Tri p).Lim := (Params p).const (vvar p)
def n (p : ℕ) : (Tri p).Lim := (Params p).varX - t p
def plug (p : ℕ) (i : ℤ) : Family p →+* (Tri p).Lim := (Tri p).subst i
def PG {p : ℕ} (G : ℕ → Family p) := (∑ d ∈ range p, G d) - 1
def PH {p : ℕ} (G : ℕ → Family p) :=
  (∑ d ∈ range p, ((p : Family p)*a p + (d : Family p)) * G d) - (p : Family p)*a p
section
variable {R : Type*} [CommRing R]
def qa (p : ℕ) (x : R) := ∏ i ∈ Ico 1 p, ((p : R)*x + (i : R))
def num (p : ℕ) (n t x : R) := qa p (x-n) * qa p (x-n+t) * qa p (x+n)
def den (p : ℕ) (t v x : R) := qa p (x+t+v) * qa p (x+t-v) * qa p x
def left (p : ℕ) (t v x : R) := x * (x+(p : R)*t+(p : R)*v) * (x+(p : R)*t-(p : R)*v)
def right (p : ℕ) (n t x : R) := (x-(p : R)*n)*(x-(p : R)*n+(p : R)*t)*(x+(p : R)*n+1)
end
structure Laws {p : ℕ} (G : ℕ → Family p) : Prop where
  origin : plug p 0 (G 0) = 1
  step : ∀ i : ℤ, plug p (i+1) (G 0) * den p (t p) (v p) i =
    plug p i (G 0) * num p (n p) (t p) i
  within : ∀ i : ℤ, ∀ d : ℕ, d+1 < p →
    plug p i (G (d+1)) * left p (t p) (v p) ((p : (Tri p).Lim)*i + (d : (Tri p).Lim) + 1) =
    plug p i (G d) * right p (n p) (t p) ((p : (Tri p).Lim)*i + (d : (Tri p).Lim))
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate Finset
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
theorem map_qa (φ : R →+* S) (p : ℕ) (x : R) : φ (qa p x) = qa p (φ x) := by
  simp only [qa,map_prod,map_add,map_mul,map_natCast]
theorem map_num (φ : R →+* S) (p : ℕ) (n t x : R) :
    φ (num p n t x) = num p (φ n) (φ t) (φ x) := by
  simp only [num,map_mul,map_qa,map_add,map_sub]
theorem map_den (φ : R →+* S) (p : ℕ) (t v x : R) :
    φ (den p t v x) = den p (φ t) (φ v) (φ x) := by
  simp only [den,map_mul,map_qa,map_add,map_sub]
theorem map_left (φ : R →+* S) (p : ℕ) (t v x : R) :
    φ (left p t v x) = left p (φ t) (φ v) (φ x) := by
  simp only [left,map_mul,map_natCast,map_add,map_sub]
theorem map_right (φ : R →+* S) (p : ℕ) (n t x : R) :
    φ (right p n t x) = right p (φ n) (φ t) (φ x) := by
  simp only [right,map_mul,map_natCast,map_add,map_sub,map_one]
variable {p : ℕ}
def atPlug (φ : (Tri p).Lim →+* R) (G : ℕ → Family p) (i : ℤ) (d : ℕ) :=
  φ (plug p i (G d))
structure PointLaws (p : ℕ) (n t v : R) (g : ℤ → ℕ → R) : Prop where
  origin : g 0 0 = 1
  step : ∀ i : ℤ, g (i+1) 0 * den p t v i = g i 0 * num p n t i
  within : ∀ i : ℤ, ∀ d : ℕ, d+1 < p →
    g i (d+1) * left p t v ((p:R)*i+d+1) = g i d * right p n t ((p:R)*i+d)
theorem pointLaws (φ : (Tri p).Lim →+* R) {G : ℕ → Family p} (h : Laws G) :
    PointLaws p (φ (n p)) (φ (t p)) (φ (v p)) (atPlug φ G) where
  origin := by rw [atPlug,h.origin,map_one]
  step i := by
    simpa only [atPlug,map_mul,map_den,map_num,map_intCast] using congrArg φ (h.step i)
  within i d hd := by
    simpa only [atPlug,map_mul,map_left,map_right,map_intCast,map_add,map_one,map_natCast]
      using congrArg φ (h.within i d hd)
theorem plug_a (i : ℤ) : plug p i (a p) = i := System.subst_X _ _
theorem plug_PG (φ : (Tri p).Lim →+* R) (G : ℕ → Family p) (i : ℤ) :
    φ (plug p i (PG G)) = (∑ d ∈ range p, atPlug φ G i d) - 1 := by
  simp only [PG,atPlug,map_sub,map_sum,map_one]
theorem plug_PH (φ : (Tri p).Lim →+* R) (G : ℕ → Family p) (i : ℤ) :
    φ (plug p i (PH G)) = (∑ d ∈ range p, ((p:R)*i+d)*atPlug φ G i d) - (p:R)*i := by
  simp only [PH,atPlug,map_sub,map_sum,map_mul,map_add,map_natCast,plug_a,map_intCast]
end
end AperyBlock
end
section
namespace AperyBlock
open PowerSeries
noncomputable section
abbrev Quad (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0
variable {R S : Type*} [CommRing R] [CommRing S]
def inc : R →+* Quad R where
  toFun x := ⟨x,0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := QuadraticAlgebra.ext rfl (zero_add _).symm
  map_mul' _ _ := by
    apply QuadraticAlgebra.ext <;> simp
def quadMap (φ : R →+* S) : Quad R →+* Quad S where
  toFun z := ⟨φ z.re,φ z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one _) (map_zero _)
  map_zero' := QuadraticAlgebra.ext (map_zero _) (map_zero _)
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp
  map_mul' _ _ := by apply QuadraticAlgebra.ext <;> simp
theorem inc_re (x : R) : (inc x).re = x := rfl
theorem inc_im (x : R) : (inc x).im = 0 := rfl
theorem quadMap_re (φ : R →+* S) (x : Quad R) : (quadMap φ x).re = φ x.re := rfl
theorem quadMap_im (φ : R →+* S) (x : Quad R) : (quadMap φ x).im = φ x.im := rfl
theorem quadMap_inc (φ : R →+* S) (x : R) : quadMap φ (inc x) = inc (φ x) :=
  QuadraticAlgebra.ext rfl (map_zero φ)
theorem re_mul_inc (x : Quad R) (r : R) : (x*inc r).re = x.re*r := by
  simp only [QuadraticAlgebra.re_mul,inc_re,inc_im,mul_zero,add_zero]
theorem re_inc_mul (r : R) (x : Quad R) : (inc r*x).re = r*x.re := by
  simp only [QuadraticAlgebra.re_mul,inc_re,inc_im,mul_zero,zero_mul,add_zero]
def imaginary (x : R) : Quad R := ⟨0,x⟩
theorem quadMap_imaginary (φ : R →+* S) (x : R) :
    quadMap φ (imaginary x) = imaginary (φ x) :=
  QuadraticAlgebra.ext (map_zero φ) rfl
theorem imaginary_sq (x : R) : (imaginary x)^2 = inc (-x^2) := by
  rw [pow_two]
  apply QuadraticAlgebra.ext <;> simp [imaginary,inc_re,inc_im,pow_two]
def axis (R : Type*) [CommRing R] : Polynomial R →+* Quad (R⟦X⟧) :=
  Polynomial.eval₂RingHom (inc.comp C) (imaginary X)
def plane (R : Type*) [CommRing R] : Polynomial (Polynomial R) →+* Quad (R⟦X⟧) :=
  Polynomial.eval₂RingHom (axis R) (inc X)
theorem plane_t : plane R Polynomial.X = inc X := Polynomial.eval₂_X _ _
theorem plane_v : plane R (Polynomial.C Polynomial.X) = imaginary X := by
  change Polynomial.eval₂ _ _ _ = _
  rw [Polynomial.eval₂_C]
  exact Polynomial.eval₂_X _ _
theorem axis_map (φ : R →+* S) (f : Polynomial R) :
    quadMap (PowerSeries.map φ) (axis R f) = axis S (f.map φ) := by
  change quadMap (PowerSeries.map φ) (Polynomial.eval₂ (inc.comp C) (imaginary X) f) =
    Polynomial.eval₂ (inc.comp C) (imaginary X) _
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map,quadMap_imaginary,PowerSeries.map_X]
  congr 1
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply,quadMap_inc,PowerSeries.map_C]
theorem plane_map (φ : R →+* S) (f : Polynomial (Polynomial R)) :
    quadMap (PowerSeries.map φ) (plane R f) = plane S (f.map (Polynomial.mapRingHom φ)) := by
  change quadMap (PowerSeries.map φ) (Polynomial.eval₂ (axis R) (inc X) f) =
    Polynomial.eval₂ (axis S) (inc X) _
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map,quadMap_inc,PowerSeries.map_X]
  congr 1
  apply RingHom.ext
  exact axis_map φ
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate PowerSeries
noncomputable section
variable {p : ℕ}
def modPlane (p n : ℕ) : (Params p).Lim →+* Quad ((ZMod (p^n))⟦X⟧) :=
  (plane (ZMod (p^n))).comp ((Params p).atN n)
theorem modPlane_down {m n : ℕ} (e : m ≤ n) (f : (Params p).Lim) :
    quadMap (PowerSeries.map (ZMod.castHom (pow_dvd_pow p e) (ZMod (p^m)))) (modPlane p n f) =
      modPlane p m f := by
  let φ := ZMod.castHom (pow_dvd_pow p e) (ZMod (p^m))
  let F : Polynomial (Polynomial (ZMod (p^n))) := (Params p).atN n f
  let D : Polynomial (Polynomial (ZMod (p^m))) := (Params p).atN m f
  have hd : F.map (Polynomial.mapRingHom φ) = D := System.down_at e f
  exact (plane_map φ F).trans (congrArg (plane _) hd)
def planeRe (f : (Params p).Lim) (i : ℕ) : (base p).Lim :=
  ⟨fun n => coeff i (modPlane p n f).re,by
    intro m n e
    have h := congrArg (fun z => coeff i z.re) (modPlane_down e f)
    rw [quadMap_re,coeff_map] at h
    exact h⟩
def planeIm (f : (Params p).Lim) (i : ℕ) : (base p).Lim :=
  ⟨fun n => coeff i (modPlane p n f).im,by
    intro m n e
    have h := congrArg (fun z => coeff i z.im) (modPlane_down e f)
    rw [quadMap_im,coeff_map] at h
    exact h⟩
variable [Fact p.Prime]
def intPlane (f : (Params p).Lim) : Quad (ℤ_[p]⟦X⟧) :=
  ⟨PowerSeries.mk (fun i => read p (planeRe f i)),PowerSeries.mk (fun i => read p (planeIm f i))⟩
def modQuad (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Quad (ℤ_[p]⟦X⟧) →+* Quad ((ZMod (p^n))⟦X⟧) := quadMap (PowerSeries.map (PadicInt.toZModPow n))
theorem mod_intPlane (f : (Params p).Lim) (n : ℕ) : modQuad p n (intPlane f) = modPlane p n f := by
  apply QuadraticAlgebra.ext
  · ext i
    rw [modQuad,quadMap_re,coeff_map,intPlane]
    simp only [coeff_mk,read_spec]
    rfl
  · ext i
    rw [modQuad,quadMap_im,coeff_map,intPlane]
    simp only [coeff_mk,read_spec]
    rfl
theorem modQuad_ext {x y : Quad (ℤ_[p]⟦X⟧)} (h : ∀ n, modQuad p n x = modQuad p n y) :
    x = y := by
  apply QuadraticAlgebra.ext
  · ext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have he := congrArg (fun z => coeff i z.re) (h n)
    rw [modQuad,quadMap_re,quadMap_re,coeff_map,coeff_map] at he
    exact he
  · ext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have he := congrArg (fun z => coeff i z.im) (h n)
    rw [modQuad,quadMap_im,quadMap_im,coeff_map,coeff_map] at he
    exact he
def intPlaneHom (p : ℕ) [Fact p.Prime] : (Params p).Lim →+* Quad (ℤ_[p]⟦X⟧) where
  toFun := intPlane
  map_one' := by apply modQuad_ext; intro n; rw [mod_intPlane,map_one,map_one]
  map_zero' := by apply modQuad_ext; intro n; rw [mod_intPlane,map_zero,map_zero]
  map_mul' x y := by
    apply modQuad_ext
    intro n
    rw [mod_intPlane,map_mul,map_mul,mod_intPlane,mod_intPlane]
  map_add' x y := by
    apply modQuad_ext
    intro n
    rw [mod_intPlane,map_add,map_add,mod_intPlane,mod_intPlane]
theorem intPlane_t : intPlaneHom p (tvar p) = inc X := by
  apply modQuad_ext
  intro n
  change modQuad p n (intPlane (tvar p)) = _
  rw [mod_intPlane,modQuad,quadMap_inc,PowerSeries.map_X]
  exact plane_t
theorem intPlane_v : intPlaneHom p (vvar p) = imaginary X := by
  apply modQuad_ext
  intro n
  change modQuad p n (intPlane (vvar p)) = _
  rw [mod_intPlane,modQuad,quadMap_imaginary,PowerSeries.map_X]
  exact plane_v
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate Finset PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
def up (n t x : R) := (x-n)*(x-n+t)*(x+n+1)
def down (t x : R) := x*((x+t)^2+t^2)
def denReal (p : ℕ) (t x : R) :=
  (∏ i ∈ Ico 1 p, (((p:R)*(x+t)+i)^2+((p:R)*t)^2)) * qa p x
structure RealLaws (p m : ℕ) (t : R) (g : ℕ → ℕ → R) : Prop where
  origin : g 0 0 = 1
  step : ∀ i : ℕ, g (i+1) 0 * denReal p t i = g i 0 * num p (m:R) t i
  within : ∀ i d : ℕ, d+1 < p →
    g i (d+1)*down ((p:R)*t) ((p:R)*i+d+1) =
    g i d*up ((p:R)*m) ((p:R)*t) ((p:R)*i+d)
theorem conj_product (a b t : R) :
    (inc a + inc b * imaginary t) * (inc a - inc b * imaginary t) =
    inc (a^2+(b*t)^2) := by
  rw [← sq_sub_sq,mul_pow,imaginary_sq,map_add,map_pow,mul_pow,map_mul,map_neg,map_pow,map_pow]
  ring
theorem den_inc (p : ℕ) (t x : R) :
    den p (inc t) (imaginary t) (inc x) = inc (denReal p t x) := by
  rw [den,denReal,map_mul,map_qa]
  congr 1
  rw [qa,qa,← prod_mul_distrib,map_prod]
  apply prod_congr rfl
  intro i _
  rw [← conj_product]
  simp only [map_add,map_mul,map_natCast]
  ring
theorem left_inc (p : ℕ) (t x : R) :
    left p (inc t) (imaginary t) (inc x) = inc (down ((p:R)*t) x) := by
  rw [left,down,map_mul,mul_assoc,← conj_product]
  simp only [map_add,map_mul,map_natCast]
theorem right_inc (p : ℕ) (m t x : R) :
    right p (inc m) (inc t) (inc x) = inc (up ((p:R)*m) ((p:R)*t) x) := by
  simp only [right,up,map_mul,map_natCast,map_sub,map_add,map_one]
theorem real_laws {p m : ℕ} {t : R} {g : ℤ → ℕ → Quad R}
    (h : PointLaws p (inc (m:R)) (inc t) (imaginary t) g) :
    RealLaws p m t (fun i d => (g i d).re) where
  origin := by rw [Nat.cast_zero,h.origin]; rfl
  step i := by
    have he := h.step (i:ℤ)
    rw [Int.cast_natCast,← map_natCast inc i,den_inc,← map_num] at he
    have hh := congrArg QuadraticAlgebra.re he
    rw [re_mul_inc,re_mul_inc,← Nat.cast_succ] at hh
    exact hh
  within i d hd := by
    have he := h.within (i:ℤ) d hd
    have h1 : ((p:Quad R)*(i:ℤ)+d) = inc ((p:R)*i+d) := by
      rw [Int.cast_natCast,map_add,map_mul,map_natCast,map_natCast,map_natCast]
    rw [h1,← map_one inc,← map_add,left_inc,right_inc] at he
    have hh := congrArg QuadraticAlgebra.re he
    rw [re_mul_inc,re_mul_inc] at hh
    exact hh
variable {p : ℕ} [Fact p.Prime]
def formal (p : ℕ) [Fact p.Prime] (m : ℕ) : (Tri p).Lim →+* Quad (ℚ_[p]⟦X⟧) :=
  ((quadMap (PowerSeries.map PadicInt.Coe.ringHom)).comp (intPlaneHom p)).comp
    ((Params p).subst ((m:(Params p).Lim)+tvar p))
theorem formal_t (m : ℕ) : formal p m (t p) = inc X := by
  rw [formal,RingHom.comp_apply,t,System.subst_const,RingHom.comp_apply,
    intPlane_t,quadMap_inc,PowerSeries.map_X]
theorem formal_v (m : ℕ) : formal p m (v p) = imaginary X := by
  rw [formal,RingHom.comp_apply,v,System.subst_const,RingHom.comp_apply,
    intPlane_v,quadMap_imaginary,PowerSeries.map_X]
theorem formal_n (m : ℕ) : formal p m (n p) = inc (m:ℚ_[p]⟦X⟧) := by
  rw [n,map_sub,formal_t,formal,RingHom.comp_apply,System.subst_X,map_add,map_natCast,
    RingHom.comp_apply,intPlane_t,quadMap_inc,PowerSeries.map_X,map_natCast,
    add_sub_cancel_right]
def realG (m : ℕ) (G : ℕ → Family p) (i d : ℕ) :=
  (atPlug (formal p m) G i d).re
theorem formal_laws (m : ℕ) {G : ℕ → Family p} (h : Laws G) :
    RealLaws p m X (realG m G) := by
  have hh := pointLaws (formal p m) h
  rw [formal_n,formal_t,formal_v] at hh
  exact real_laws hh
end
end AperyBlock
end
section
namespace AperyBlock
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {p : ℕ}
theorem prod_shift_one (hp : 0 < p) (f : ℕ → R) :
    (∏ d ∈ range p, f (d+1)) = (∏ i ∈ Ico 1 p, f i) * f p := by
  rw [← Nat.Ico_zero_eq_range,prod_Ico_add',zero_add,prod_Ico_succ_top hp]
theorem prod_zero (hp : 0 < p) (x : R) :
    (∏ d ∈ range p, ((p:R)*x+d)) = (p:R)*x*qa p x := by
  rw [← prod_range_mul_prod_Ico _ (show 1 ≤ p from hp),prod_range_one,Nat.cast_zero,add_zero]
  rfl
theorem prod_one (hp : 0 < p) (x : R) :
    (∏ d ∈ range p, ((p:R)*x+d+1)) = qa p x*((p:R)*(x+1)) := by
  have h := prod_shift_one hp (fun i => (p:R)*x+i)
  simp only [Nat.cast_succ,← add_assoc] at h
  rw [h,mul_add (p:R) x,mul_one]
  rfl
theorem prod_sq (hp : 0 < p) (x y : R) :
    (∏ d ∈ range p, (((p:R)*x+d+1)^2+y^2)) =
    (∏ d ∈ Ico 1 p, (((p:R)*x+d)^2+y^2)) * (((p:R)*(x+1))^2+y^2) := by
  have h := prod_shift_one hp (fun i => ((p:R)*x+i)^2+y^2)
  simp only [Nat.cast_succ,← add_assoc] at h
  rw [h,mul_add (p:R) x,mul_one]
theorem prod_up (hp : 0 < p) (m t x : R) :
    (∏ d ∈ range p, up ((p:R)*m) ((p:R)*t) ((p:R)*x+d)) =
      (p:R)^3 * up m t x * num p m t x := by
  have h : ∀ i : ℕ, up ((p:R)*m) ((p:R)*t) ((p:R)*x+i) =
      ((p:R)*(x-m)+i) * ((p:R)*(x-m+t)+i) * ((p:R)*(x+m)+i+1) := by
    intro i
    rw [up]
    ring
  simp_rw [h]
  rw [prod_mul_distrib,prod_mul_distrib,prod_zero hp,prod_zero hp,prod_one hp,up,num]
  ring
theorem prod_down (hp : 0 < p) (t x : R) :
    (∏ d ∈ range p, down ((p:R)*t) ((p:R)*x+d+1)) =
      (p:R)^3 * down t (x+1) * denReal p t x := by
  have h : ∀ d : ℕ, down ((p:R)*t) ((p:R)*x+d+1) =
      ((p:R)*x+d+1) * (((p:R)*(x+t)+d+1)^2+((p:R)*t)^2) := by
    intro d
    rw [down]
    ring
  simp_rw [h]
  rw [prod_mul_distrib,prod_one hp,prod_sq hp,denReal,down,
      show x+1+t = x+t+1 by ring]
  ring
structure WeightLaw (m : ℕ) (t : R) (w : ℕ → R) : Prop where
  start : w 0 = 1
  step : ∀ i : ℕ, down t ((i:R)+1) * w (i+1) = up (m:R) t i * w i
  units : ∀ i : ℕ, IsUnit (down t ((i:R)+1))
variable {m : ℕ} {t : R} {w : ℕ → R}
theorem WeightLaw.multi (h : WeightLaw m t w) (a d : ℕ) :
    (∏ i ∈ range d, down t ((a:R)+i+1)) * w (a+d) =
    (∏ i ∈ range d, up (m:R) t ((a:R)+i)) * w a := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := h.step (a+d)
    rw [Nat.cast_add] at hs
    rw [prod_range_succ,prod_range_succ,← Nat.add_assoc,mul_assoc,hs,
        mul_left_comm,ih]
    ring
theorem WeightLaw.multi_units (h : WeightLaw m t w) (a d : ℕ) :
    IsUnit (∏ i ∈ range d, down t ((a:R)+i+1)) := by
  induction d with
  | zero => simpa only [prod_range_zero] using (isUnit_one (M:=R))
  | succ d ih =>
    rw [prod_range_succ]
    apply ih.mul
    simpa only [Nat.cast_add] using h.units (a+d)
end
end AperyBlock
end
section
namespace AperyHyper
open Finset
variable {R : Type*} [CommRing R]
def rise (a : R) : ℕ → R
  | 0 => 1
  | n+1 => rise a n * (a+n)
def weight (d : ℕ → R) (a b c : R) (k : ℕ) : R :=
  d k * rise a k * rise b k * rise c k
def Den (d : ℕ → R) (t : R) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n →
    (((k : R)+1) * (((k : R)+1+t)^2+t^2)) * d (k+1) = d k
def F (d : ℕ → R) (a b c : R) (n : ℕ) : R :=
  ∑ k ∈ range (n+1), weight d a b c k
def M (d : ℕ → R) (a b c : R) (n : ℕ) : R :=
  ∑ k ∈ range (n+1), (k:R) * weight d a b c k
def K (d : ℕ → R) (a b c : R) (n : ℕ) : R :=
  ∑ k ∈ range (n+1), (k:R)^2 * weight d a b c k
theorem rise_shift (a : R) (n : ℕ) : a * rise (a+1) n = (a+n) * rise a n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise,rise, ← mul_assoc, ih,Nat.cast_succ]
    ring
theorem rise_end (n : ℕ) : rise (-(n:R)) (n+1) = 0 := by
  rw [rise, neg_add_cancel,mul_zero]
theorem weight_step {d : ℕ → R} {t : R} {n : ℕ} (hd : Den d t n)
    (a b c : R) (ha : a = -(n:R)) (k : ℕ) (hk : k ≤ n) :
    (a+k)*(b+k)*(c+k)*weight d a b c k =
      ((k+1 : ℕ):R) * ((((k+1 : ℕ):R)+t)^2+t^2) * weight d a b c (k+1) := by
  rcases hk.eq_or_lt with he|hl
  · rw [he,ha,neg_add_cancel]
    simp [weight,rise_end]
  · rw [weight,weight,rise,rise,rise,Nat.cast_succ]
    rw [← hd k hl]
    ring
theorem moment {d : ℕ → R} {t : R} {n : ℕ} (hd : Den d t n)
    (a b c : R) (ha : a = -(n:R)) :
    (2*t-a-b-c) * K d a b c n =
    a*b*c * F d a b c n + (a*b+b*c+c*a-2*t^2) * M d a b c n := by
  let z : ℕ → R := fun k => (k:R) * (((k:R)+t)^2+t^2) * weight d a b c k
  have hstep : ∀ k ∈ range (n+1),
      (2*t-a-b-c) * ((k:R)^2 * weight d a b c k) -
       (a*b*c*weight d a b c k + (a*b+b*c+c*a-2*t^2)*((k:R)*weight d a b c k)) =
         z k - z (k+1) := by
    intro k hk
    dsimp only [z]
    rw [← weight_step hd a b c ha k (Nat.le_of_lt_succ (mem_range.mp hk))]
    ring
  have h0 : z 0 = 0 := by simp [z]
  have h1 : z (n+1) = 0 := by simp [z,weight,ha,rise_end]
  rw [← sub_eq_zero,K,F,M,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,
    sum_congr rfl hstep]
  rw [sum_range_sub',h0,h1,sub_zero]
theorem raise_first (d : ℕ → R) (a b c : R) (n : ℕ) :
    a * (F d (a+1) b c n - F d a b c n) = M d a b c n ∧
    a * (M d (a+1) b c n - M d a b c n) = K d a b c n := by
  constructor
  · rw [F,F,M,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold weight
    linear_combination d i * rise b i * rise c i * rise_shift a i
  · rw [M,M,K,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold weight
    linear_combination (i:R) * d i * rise b i * rise c i * rise_shift a i
theorem raise_second (d : ℕ → R) (a b c : R) (n : ℕ) :
    b * (F d a (b+1) c n - F d a b c n) = M d a b c n ∧
    b * (M d a (b+1) c n - M d a b c n) = K d a b c n := by
  constructor
  · rw [F,F,M,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold weight
    linear_combination d i * rise a i * rise c i * rise_shift b i
  · rw [M,M,K,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold weight
    linear_combination (i:R) * d i * rise a i * rise c i * rise_shift b i
theorem raise_third (d : ℕ → R) (a b c : R) (n : ℕ) :
    c * (F d a b (c+1) n - F d a b c n) = M d a b c n ∧
    c * (M d a b (c+1) n - M d a b c n) = K d a b c n := by
  constructor
  · rw [F,F,M,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold weight
    linear_combination d i * rise a i * rise b i * rise_shift c i
  · rw [M,M,K,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold weight
    linear_combination (i:R) * d i * rise a i * rise b i * rise_shift c i
theorem lower_first {d : ℕ → R} {t : R} {n : ℕ} (hd : Den d t n)
    (a b c : R) (ha : a = -(n:R)) (hu : IsUnit a) :
    ((a-t)^2+t^2) * (F d (a+1) b c n - F d a b c n) =
    b*c * F d (a+1) b c n - (2*t-a-b-c) * M d (a+1) b c n := by
  apply hu.mul_left_cancel
  obtain ⟨hF,hM⟩ := raise_first d a b c n
  linear_combination (((a-t)^2+t^2)-b*c)*hF + (2*t-a-b-c)*hM + moment hd a b c ha
theorem lower_second {d : ℕ → R} {t : R} {n : ℕ} (hd : Den d t n)
    (a b c : R) (ha : a = -(n:R)) (hu : IsUnit b) :
    ((b-t)^2+t^2) * (F d a (b+1) c n - F d a b c n) =
    a*c * F d a (b+1) c n - (2*t-a-b-c) * M d a (b+1) c n := by
  apply hu.mul_left_cancel
  obtain ⟨hF,hM⟩ := raise_second d a b c n
  linear_combination (((b-t)^2+t^2)-a*c)*hF + (2*t-a-b-c)*hM + moment hd a b c ha
theorem extend (d : ℕ → R) (b c : R) (n : ℕ) :
    F d (-(n:R)) b c (n+1) = F d (-(n:R)) b c n ∧
    M d (-(n:R)) b c (n+1) = M d (-(n:R)) b c n := by
  constructor <;> simp only [F,M, sum_range_succ _ (n+1),weight,rise_end,
    mul_zero, zero_mul, add_zero]
end AperyHyper
end
section
namespace AperyHyper
open AperyEdges
variable {R : Type*} [CommRing R]
def state (d : ℕ → R) (t : R) (n : ℕ) : Vec R :=
  let f := F d (-(n:R)) (-(n:R)+t) ((n:R)+1) n
  let m := M d (-(n:R)) (-(n:R)+t) ((n:R)+1) n
  (f, 10*((n:R)+t)*m + (5*(n:R)^2 + 10*t^2)*f)
theorem state_zero (d : ℕ → R) (t : R) (hd : d 0 = 1) :
    state d t 0 = (1,10*t^2) := by
  simp [state,M,F,weight,rise,hd]
def plus (j t : R) := 2*((j+t)^2+t^2)*(j^2+t^2)
def minus (j t : R) := 2*((j-t)^2+t^2)*(j^2-t^2)
def diag (j t : R) := 11*j^4+4*t^4
def Raw (j t : R) (l r : Vec R) : Prop :=
  j^2*l.2 = plus j t * r.1 - diag j t * l.1 ∧
  j^2*r.2 = diag j t * r.1 + minus j t * l.1
theorem assemble (j t f g q m x y : R) (hj : IsUnit j)
    (hA : ((j+t)^2+t^2)*x = t*j*f-q)
    (hG : (j^2+t^2)*y = -j^2*f + j*(2*j+t)*x)
    (hF : j*g = j*(f-x)+(t-2*j)*y)
    (hM : j*(j+t)*m = -j^2*(-j+t)*g-((j-t)^2+t^2)*(-j+t)*y) :
    Raw j t (f,10*q+(10*t^2-5*j^2)*f)
      (g,10*(j+t)*m+(5*j^2+10*t^2)*g) := by
  simp only [Raw,plus,minus,diag]
  constructor
  · apply hj.mul_left_cancel
    linear_combination
      (-2*((j+t)^2+t^2)*(j^2+t^2))*hF + (2*((j+t)^2+t^2)*(2*j-t))*hG + (10*j^3)*hA
  · have hb : (2*j+t)*g+5*j*y = (j+t)*f := by
      apply hj.mul_left_cancel
      linear_combination (2*j+t)*hF + hG
    linear_combination 10*j*hM + 2*((j-t)^2+t^2)*(j-t)*hb
theorem raw_aux {d : ℕ → R} {t j : R} {n : ℕ} (hd : Den d t n)
    (hj0 : j = (n:R)) (hj : IsUnit j) (hb : IsUnit (-j+t)) :
    let f := F d (-j+1) (-j+t+1) j n
    let g := F d (-j) (-j+t) (j+1) n
    let q := (j-1+t)*M d (-j+1) (-j+t+1) j n + j*(j-1)*f
    let m := M d (-j) (-j+t) (j+1) n
    Raw j t (f,10*q+(10*t^2-5*j^2)*f)
      (g,10*(j+t)*m+(5*j^2+10*t^2)*g) := by
  let x := F d (-j+1) (-j+t+1) j n - F d (-j) (-j+t+1) j n
  let y := F d (-j) (-j+t+1) j n - F d (-j) (-j+t) j n
  have ha : -j = -(n:R) := congrArg Neg.neg hj0
  obtain ⟨hF,hM⟩ := raise_third d (-j) (-j+t) j n
  have hy := (raise_second d (-j) (-j+t) j n).1
  apply assemble _ _ _ _ _ _ x y hj
  · dsimp only [x]
    linear_combination lower_first hd (-j) (-j+t+1) j ha hj.neg
  · dsimp only [x,y]
    linear_combination lower_second hd (-j) (-j+t) j ha hb +
      (j+t)*(raise_first d (-j) (-j+t+1) j n).1
  · dsimp only [x,y]
    linear_combination hF - hy
  · dsimp only [y]
    linear_combination (j+t)*hM + moment hd (-j) (-j+t) j ha +
      j*(-j+t)*hF + ((j-t)^2+t^2)*hy
theorem raw {d : ℕ → R} {t : R} {n : ℕ} (hd : Den d t (n+1))
    (hj : IsUnit ((n+1:ℕ):R)) (hb : IsUnit (-((n+1:ℕ):R)+t)) :
    Raw ((n+1:ℕ):R) t (shear 1 (state d t n)) (state d t (n+1)) := by
  have h := raw_aux hd rfl hj hb
  obtain ⟨hf,hm⟩ := extend d (-(n:R)+t) ((n:R)+1) n
  dsimp only at h
  rw [Nat.cast_succ, show -((n:R)+1)+t+1 = -(n:R)+t by ring,
    show -((n:R)+1)+1 = -(n:R) by ring,hf,hm] at h
  rw [Nat.cast_succ]
  simp only [state,shear,Nat.cast_succ]
  convert h using 2
  all_goals ring
end AperyHyper
end
section
namespace AperyHyper
open AperyEdges
variable {R : Type*} [CommRing R]
theorem discriminant (j t : R) :
    plus j t * minus j t = 4*(j^4-t^4)*(j^4+4*t^4) := by
  unfold plus minus
  ring
def dilate (p : R) (v : Vec R) : Vec R := (v.1,p^2*v.2)
theorem dilate_shear (p : R) (v : Vec R) :
    dilate p (shear 1 v) = shear (p^2) (dilate p v) := by
  simp only [dilate,shear,Prod.mk.injEq,true_and]
  ring
theorem dilate_raw (p : R) {j t : R} {l r : Vec R} (h : Raw j t l r) :
    Raw (p*j) (p*t) (dilate p l) (dilate p r) := by
  simp only [Raw,plus,minus,diag,dilate] at h ⊢
  constructor
  · linear_combination p^4*h.1
  · linear_combination p^4*h.2
end AperyHyper
end
section
namespace AperyHyper
open AperyEdges PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
def pr (k : ℕ) (x : Vec R⟦X⟧) : Vec R := (coeff k x.1,coeff k x.2)
end
end AperyHyper
end
section
namespace AperyHyper
open AperyEdges PowerSeries
noncomputable section
def Admissible (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → IsUnit ((k+1:ℕ):R)
theorem admissible {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    Admissible R n := fun k _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
variable {R : Type*} [CommRing R]
def recip (t : R) : ℕ → R
  | 0 => 1
  | k+1 => Ring.inverse (((k:R)+1)*(((k:R)+1+t)^2+t^2)) * recip t k
theorem den_recip {n : ℕ} (hn : Admissible R n) {t : R⟦X⟧} (ht : constantCoeff t = 0) :
    Den (recip t) t n := by
  intro k hk
  rw [recip,Ring.mul_inverse_cancel_left]
  apply isUnit_iff_constantCoeff.mpr
  simp only [map_mul,map_add,map_natCast,map_one,map_pow,ht,add_zero,zero_pow (by decide : 2≠0)]
  rw [← Nat.cast_succ]
  exact (hn k hk).mul ((hn k hk).pow 2)
theorem series_raw {n : ℕ} (hn : Admissible R (n+1))
    {t : R⟦X⟧} (ht : constantCoeff t = 0) :
    Raw (C ((n+1:ℕ):R)) t (shear 1 (state (recip t) t n)) (state (recip t) t (n+1)) := by
  rw [map_natCast]
  have hu := hn n (by omega)
  refine raw (den_recip hn ht) ?_ ?_
  · exact isUnit_iff_constantCoeff.mpr (by rw [map_natCast]; exact hu)
  · exact isUnit_iff_constantCoeff.mpr (by rw [map_add,map_neg,map_natCast,ht,add_zero]; exact hu.neg)
theorem shear_smul (a q : R) (x : Vec R) :
    shear a (q • x) = q • shear a x := by
  simp only [shear,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.smul_mk,Prod.mk.injEq,true_and]
  ring
end
end AperyHyper
end
section
namespace AperyBlock
open Finset AperyHyper PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {p m : ℕ} {t : R} {w W : ℕ → R} {g : ℕ → ℕ → R}
theorem scaled_step (a b c d e f P Q Z : R) (h : a*b = c*d) (h' : e*f = P*Q) :
    Z*a*f*(b*e) = Z*c*Q*(d*P) := by
  linear_combination Z*f*e*h + Z*c*d*h'
theorem factor_zero (hp : 0 < p) (hw : WeightLaw m t w)
    (hW : WeightLaw (p*m) ((p:R)*t) W) (hg : RealLaws p m t g) (a : ℕ) :
    W (p*a) = w a * g a 0 := by
  induction a with
  | zero => rw [mul_zero,hW.start,hw.start,hg.origin,one_mul]
  | succ a ih =>
    apply (hW.multi_units (p*a) p).mul_left_cancel
    rw [Nat.mul_succ,hW.multi,ih,Nat.cast_mul,Nat.cast_mul,prod_up hp,prod_down hp]
    exact (scaled_step _ _ _ _ _ _ _ _ _ (hw.step a) (hg.step a)).symm
theorem factor_weight (hp : 0 < p) (hw : WeightLaw m t w)
    (hW : WeightLaw (p*m) ((p:R)*t) W) (hg : RealLaws p m t g) (a : ℕ) {d : ℕ} (hd : d < p) :
    W (p*a+d) = w a * g a d := by
  induction d with
  | zero => exact factor_zero hp hw hW hg a
  | succ d ih =>
    specialize ih (by omega)
    apply (hW.units (p*a+d)).mul_left_cancel
    rw [← Nat.add_assoc,hW.step,ih,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    linear_combination -w a * hg.within a d hd
def hyper (m : ℕ) (t : R) (i : ℕ) :=
  weight (recip t) (-(m:R)) (-(m:R)+t) ((m:R)+1) i
theorem hyper_law {m : ℕ} (ht : ∀ i : ℕ, IsUnit (down t ((i:R)+1))) :
    WeightLaw m t (hyper m t) where
  start := by simp [hyper,weight,recip,rise]
  units := ht
  step i := by
    have hd : down t ((i:R)+1) * recip t (i+1) = recip t i := by
      rw [recip]
      exact Ring.mul_inverse_cancel_left _ _ (ht i)
    rw [hyper,weight,rise,rise,rise,hyper,weight,up,← hd]
    ring
theorem ps_down_units {K : Type*} [Field K] [CharZero K] {t : K⟦X⟧}
    (ht : constantCoeff t = 0) (i : ℕ) : IsUnit (down t ((i:K⟦X⟧)+1)) := by
  have hi : IsUnit ((i+1:ℕ):K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  apply isUnit_iff_constantCoeff.mpr
  simp only [down,map_mul,map_add,map_natCast,map_pow,ht,add_zero,
    zero_pow (show 2 ≠ 0 by decide),← Nat.cast_succ]
  exact hi.mul (hi.pow 2)
theorem hyper_terminal (m : ℕ) (t : R) (i : ℕ) (hi : m < i) : hyper m t i = 0 := by
  have hz : rise (-(m:R)) i = 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|h
      · subst i
        exact rise_end _
      · rw [rise,ih h,zero_mul]
  rw [hyper,weight,hz,mul_zero,zero_mul,zero_mul]
end
end AperyBlock
end
section
namespace AperyLag
open Finset
noncomputable section
structure Params where
  n : ℕ
  l : ℕ
  r : ℕ
  hl : 0 < l
  hn : l ≤ n
  hr : n < r
namespace Params
variable (u : Params)
def h := u.n - u.l
def left : ℤ := u.n + (u.l:ℤ)
def right : ℤ := u.r + 2 * (u.l:ℤ)
def negNodes : Finset ℤ := Ico (-(u.r:ℤ)) (-(u.n:ℤ))
def posNodes : Finset ℤ := Ico 0 ((u.n:ℤ)+1)
def I : Finset ℤ := u.negNodes ∪ u.posNodes
def J : Finset ℤ := Ico (u.left+1) u.right
theorem nodes_disjoint : Disjoint u.negNodes u.posNodes := by
  rw [Finset.disjoint_left]
  simp only [negNodes,posNodes,mem_Ico]
  omega
theorem in_I {a : ℤ} : a ∈ u.I ↔
    (-(u.r:ℤ) ≤ a ∧ a < -(u.n:ℤ)) ∨ (0 ≤ a ∧ a ≤ (u.n:ℤ)) := by
  simp only [I,negNodes,posNodes,mem_union,mem_Ico]
  omega
theorem max_I {a : ℤ} (ha : a ∈ u.I) : a ≤ (u.n:ℤ) := by
  rw [in_I] at ha
  omega
theorem left_lt : u.left < u.right := by
  have := u.hr
  unfold left right
  omega
theorem I_card : u.I.card = u.r+1 := by
  have := u.hr
  rw [I,card_union_of_disjoint u.nodes_disjoint,negNodes,posNodes,Int.card_Ico,Int.card_Ico]
  omega
theorem J_card : u.J.card + (u.h+1) = u.r := by
  have := u.hr
  have := u.hn
  rw [J,Int.card_Ico,left,right,h]
  omega
theorem no_cross {a : ℤ} (ha : a ∈ u.I) : a < u.left := by
  have := u.hl
  have := u.max_I ha
  unfold left
  omega
def fine {p : ℕ} (hp : 0 < p) : Params :=
  ⟨p*u.n,p*u.l,p*u.r,Nat.mul_pos hp u.hl,Nat.mul_le_mul_left _ u.hn,
    Nat.mul_lt_mul_of_pos_left u.hr hp⟩
theorem fine_h {p : ℕ} (hp : 0 < p) : (u.fine hp).h = p*u.h := by
  simp only [fine,h,Nat.mul_sub]
end Params
variable {K : Type*} [Field K] [CharZero K]
def dist (K : Type*) [Field K] (a : ℤ) : K := if a = 0 then 1 else (a:K)
theorem dist_ne (a : ℤ) : dist K a ≠ 0 := by
  unfold dist
  split
  · exact one_ne_zero
  · exact Int.cast_ne_zero.mpr ‹a ≠ 0›
omit [CharZero K] in
theorem dist_eq {a : ℤ} (h : a ≠ 0) : dist K a = (a:K) := if_neg h
def factors (f : ℤ → K) (s : Finset ℤ) (a : ℤ) : K := ∏ i ∈ s, f (a-i)
def lam (K : Type*) [Field K] (u : Params) (a : ℤ) : K :=
  factors (dist K) u.J a / factors (dist K) u.I a
def Λ (u : Params) (f : ℤ → K) := ∑ a ∈ u.I, lam K u a * f a
theorem lam_ne (u : Params) (a : ℤ) : lam K u a ≠ 0 := by
  unfold lam factors
  exact div_ne_zero (prod_ne_zero_iff.mpr fun _ _ => dist_ne _)
    (prod_ne_zero_iff.mpr fun _ _ => dist_ne _)
omit [CharZero K] in
theorem factors_union (f : ℤ → K) {S T : Finset ℤ} (hd : Disjoint S T) (a : ℤ) :
    factors f (S ∪ T) a = factors f S a * factors f T a := prod_union hd
omit [CharZero K] in
theorem factors_ne {f : ℤ → K} (hf : ∀ i, f i ≠ 0) (s : Finset ℤ) (a : ℤ) :
    factors f s a ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hf _
theorem int_Ico_top {L R : ℤ} (h : L ≤ R) : Ico L (R+1) = insert R (Ico L R) := by
  ext i
  simp only [mem_Ico,mem_insert]
  omega
theorem int_Ico_bot {L R : ℤ} (h : L < R) : Ico L R = insert L (Ico (L+1) R) := by
  ext i
  simp only [mem_Ico,mem_insert]
  omega
omit [CharZero K] in
theorem factors_top (f : ℤ → K) {L R : ℤ} (h : L ≤ R) (a : ℤ) :
    factors f (Ico L (R+1)) a = f (a-R)*factors f (Ico L R) a := by
  rw [factors,int_Ico_top h,prod_insert (by simp)]
  rfl
omit [CharZero K] in
theorem factors_bot (f : ℤ → K) {L R : ℤ} (h : L < R) (a : ℤ) :
    factors f (Ico L R) a = f (a-L)*factors f (Ico (L+1) R) a := by
  rw [factors,int_Ico_bot h,prod_insert (by simp)]
  rfl
omit [CharZero K] in
theorem factors_shift (f : ℤ → K) {L R : ℤ} (h : L ≤ R) (a : ℤ) :
    factors f (Ico L R) (a+1) * f (a+1-R) =
    factors f (Ico L R) a * f (a+1-L) := by
  rw [mul_comm,← factors_top f h,factors_bot f (show L < R+1 by omega),mul_comm]
  unfold factors
  rw [← prod_Ico_add' (fun i => f (a+1-i)) L R 1]
  simp only [add_sub_add_right_eq_sub]
end
end AperyLag
end
section
namespace AperyLag
open Finset
noncomputable section
def block (p : ℕ) (a : ℤ) (d : ℕ) : ℤ := (p:ℤ)*a + d
theorem block_mem {p d : ℕ} (hp : 0 < p) {L R a : ℤ}
    (ha : a ∈ Ico L R) (hd : d < p) :
    block p a d ∈ Ico ((p:ℤ)*L) ((p:ℤ)*R) := by
  have h := mem_Ico.mp ha
  have h1 := Int.mul_le_mul_of_nonneg_left h.1 (show 0 ≤ (p:ℤ) by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left (show a+1 ≤ R by omega) (show 0 ≤ (p:ℤ) by omega)
  rw [mul_add,mul_one] at h2
  rw [mem_Ico,block]
  omega
theorem block_div {p d : ℕ} (hp : 0 < p) (a : ℤ) (hd : d < p) :
    block p a d / (p:ℤ) = a := by
  have h : 0 < (p:ℤ) := by omega
  rw [block,add_comm,Int.add_mul_ediv_left _ _ h.ne',
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
theorem block_surj {p : ℕ} (hp : 0 < p) {L R k : ℤ}
    (hk : k ∈ Ico ((p:ℤ)*L) ((p:ℤ)*R)) :
    ∃ a ∈ Ico L R, ∃ d : ℕ, d < p ∧ block p a d = k := by
  have h : 0 < (p:ℤ) := by omega
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  have h0 := Int.emod_nonneg k h.ne'
  have h1 := Int.emod_lt_of_pos k h
  refine ⟨k / (p:ℤ),mem_Ico.mpr ⟨(Int.le_ediv_iff_mul_le h).mpr (by rwa [mul_comm]),
    (Int.ediv_lt_iff_lt_mul h).mpr (by rwa [mul_comm])⟩,(k%(p:ℤ)).toNat,by omega,?_⟩
  rw [block,Int.toNat_of_nonneg h0,add_comm,Int.emod_add_mul_ediv]
theorem prod_blocks {β : Type*} [CommMonoid β] {p : ℕ} (hp : 0 < p) (L R : ℤ) (f : ℤ → β) :
    ∏ k ∈ Ico ((p:ℤ)*L) ((p:ℤ)*R), f k =
      ∏ a ∈ Ico L R, ∏ d ∈ range p, f (block p a d) := by
  rw [← prod_product']
  symm
  refine prod_bij (fun x _ => block p x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,d⟩ h
    obtain ⟨ha,hd⟩ := mem_product.mp h
    exact block_mem hp ha (mem_range.mp hd)
  · rintro ⟨a,d⟩ h₁ ⟨b,e⟩ h₂ he
    have he' : block p a d = block p b e := he
    have hde := congrArg (fun x => x / (p:ℤ)) he'
    rw [block_div hp a (mem_range.mp (mem_product.mp h₁).2),
        block_div hp b (mem_range.mp (mem_product.mp h₂).2)] at hde
    subst b
    rw [block,block] at he'
    have : d = e := by omega
    rw [this]
  · intro k hk
    obtain ⟨a,ha,d,hd,he⟩ := block_surj hp hk
    exact ⟨(a,d),mem_product.mpr ⟨ha,mem_range.mpr hd⟩,he⟩
theorem sum_blocks {β : Type*} [AddCommMonoid β] {p : ℕ} (hp : 0 < p) (L R : ℤ) (f : ℤ → β) :
    ∑ k ∈ Ico ((p:ℤ)*L) ((p:ℤ)*R), f k =
      ∑ a ∈ Ico L R, ∑ d ∈ range p, f (block p a d) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun x _ => block p x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,d⟩ h
    obtain ⟨ha,hd⟩ := mem_product.mp h
    exact block_mem hp ha (mem_range.mp hd)
  · rintro ⟨a,d⟩ h₁ ⟨b,e⟩ h₂ he
    have he' : block p a d = block p b e := he
    have hde := congrArg (fun x => x / (p:ℤ)) he'
    rw [block_div hp a (mem_range.mp (mem_product.mp h₁).2),
        block_div hp b (mem_range.mp (mem_product.mp h₂).2)] at hde
    subst b
    rw [block,block] at he'
    have : d = e := by omega
    rw [this]
  · intro k hk
    obtain ⟨a,ha,d,hd,he⟩ := block_surj hp hk
    exact ⟨(a,d),mem_product.mpr ⟨ha,mem_range.mpr hd⟩,he⟩
namespace Params
variable (u : Params)
def core : Finset ℤ := u.negNodes ∪ Ico 0 (u.n:ℤ)
theorem core_disjoint : Disjoint u.negNodes (Ico 0 (u.n:ℤ)) := by
  rw [Finset.disjoint_left]
  simp only [negNodes,mem_Ico]
  omega
theorem n_not : (u.n:ℤ) ∉ u.core := by
  simp only [core,negNodes,mem_union,mem_Ico]
  omega
theorem core_eq : u.I = insert (u.n:ℤ) u.core := by
  ext i
  rw [in_I,mem_insert,core,mem_union,negNodes,mem_Ico,mem_Ico]
  omega
theorem fine_left {p : ℕ} (hp : 0 < p) : (u.fine hp).left = (p:ℤ)*u.left := by
  simp only [fine,left,Nat.cast_mul,mul_add]
theorem fine_right {p : ℕ} (hp : 0 < p) : (u.fine hp).right = (p:ℤ)*u.right := by
  simp only [fine,right,Nat.cast_mul]
  ring
theorem fine_core {p d : ℕ} (hp : 0 < p) {a : ℤ} (ha : a ∈ u.core) (hd : d < p) :
    block p a d ∈ (u.fine hp).core := by
  rw [core,negNodes,mem_union] at ha ⊢
  simp only [fine,Nat.cast_mul,← mul_neg]
  rcases ha with h|h
  · exact Or.inl (block_mem hp h hd)
  · exact Or.inr (by simpa only [mul_zero] using block_mem hp h hd)
theorem core_I {a : ℤ} (ha : a ∈ u.core) : a ∈ u.I :=
  u.core_eq.symm ▸ mem_insert_of_mem ha
theorem prod_core {β : Type*} [CommMonoid β] {p : ℕ} (hp : 0 < p) (f : ℤ → β) :
    ∏ k ∈ (u.fine hp).core, f k =
      ∏ a ∈ u.core, ∏ d ∈ range p, f (block p a d) := by
  rw [core,prod_union (u.fine hp).core_disjoint,core,prod_union u.core_disjoint,
    negNodes,negNodes,← prod_blocks hp,← prod_blocks hp]
  simp only [fine,Nat.cast_mul,mul_neg,mul_zero]
theorem sum_core {β : Type*} [AddCommMonoid β] {p : ℕ} (hp : 0 < p) (f : ℤ → β) :
    ∑ k ∈ (u.fine hp).core, f k =
      ∑ a ∈ u.core, ∑ d ∈ range p, f (block p a d) := by
  rw [core,sum_union (u.fine hp).core_disjoint,core,sum_union u.core_disjoint,
    negNodes,negNodes,← sum_blocks hp,← sum_blocks hp]
  simp only [fine,Nat.cast_mul,mul_neg,mul_zero]
end Params
end
end AperyLag
end
section
namespace AperyLag
open Finset
noncomputable section
def q (K : Type*) [Field K] (p : ℕ) (x : ℤ) : K :=
  ∏ d ∈ Ico 1 p, ((p:K)*(x:K) + (d:K))
variable {K : Type*} [Field K]
variable {p : ℕ}
theorem add_nonzero (x : ℤ) {d : ℕ} (hd : 0 < d) (hl : d < p) :
    (p:ℤ)*x+d ≠ 0 := by
  intro h
  have h₁ : (p:ℤ) ∣ (d:ℤ) := ⟨-x,by rw [mul_neg]; omega⟩
  have h₂ : p ∣ d := by exact_mod_cast h₁
  exact Nat.not_dvd_of_pos_of_lt hd hl h₂
theorem q_ne [CharZero K] (p : ℕ) (x : ℤ) : q K p x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro d hd
  have h := add_nonzero x (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
  exact_mod_cast h
theorem prod_dist {p : ℕ} (hp : 0 < p) (x : ℤ) :
    (∏ d ∈ range p, dist K ((p:ℤ)*x-d)) = dist K ((p:ℤ)*x) * q K p (x-1) := by
  rw [← prod_range_mul_prod_Ico _ (show 1 ≤ p by omega),prod_range_one,Nat.cast_zero,sub_zero]
  congr 1
  unfold q
  apply prod_bij' (fun d _ => p-d) (fun d _ => p-d)
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i hi
    rw [mem_Ico] at hi
    omega
  · intro i hi
    rw [mem_Ico] at hi
    omega
  · intro i hi
    rw [mem_Ico] at hi
    have he : (p:ℤ)*x-i = (p:ℤ)*(x-1)+(p-i:ℕ) := by
      rw [Nat.cast_sub hi.2.le]
      ring
    rw [he,dist_eq (add_nonzero (x-1) (by omega) (by omega)),
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
def stretch (f : ℤ → K) (p : ℕ) (x : ℤ) := f ((p:ℤ)*x)
theorem grouped {p : ℕ} (hp : 0 < p) (a i : ℤ) :
    (∏ d ∈ range p, dist K ((p:ℤ)*a - block p i d)) =
    stretch (dist K) p (a-i) * q K p (a-i-1) := by
  simp only [block,← sub_sub,← mul_sub]
  exact prod_dist hp (a-i)
theorem stretch_eq {a : ℤ} (hp : 0 < p) (ha : a ≠ 0) :
    stretch (dist K) p a = (p:K) * dist K a := by
  have hp' : (p:ℤ) ≠ 0 := by omega
  rw [stretch,dist_eq (mul_ne_zero hp' ha),dist_eq ha,Int.cast_mul,Int.cast_natCast]
theorem stretch_all (s : Finset ℤ) (hp : 0 < p) {a : ℤ} (ha : a ∉ s) :
    factors (stretch (dist K) p) s a = (p:K)^s.card * factors (dist K) s a := by
  rw [factors,factors,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  exact stretch_eq hp (sub_ne_zero.mpr (by rintro rfl; contradiction))
theorem stretch_nodes {u : Params} (hp : 0 < p) {a : ℤ} (ha : a ∈ u.I) :
    factors (stretch (dist K) p) u.I a = (p:K)^u.r * factors (dist K) u.I a := by
  have h : a ∉ u.I.erase a := notMem_erase _ _
  have hs := stretch_all (K:=K) _ hp h
  rw [card_erase_of_mem ha,u.I_card,Nat.add_sub_cancel] at hs
  rw [factors,factors,← mul_prod_erase _ _ ha,← mul_prod_erase u.I (fun i => dist K (a-i)) ha]
  simp only [sub_self,show stretch (dist K) p 0 = 1 by simp [stretch,dist],
    show dist K 0 = 1 by simp [dist],one_mul]
  exact hs
def qprod (K : Type*) [Field K] (p : ℕ) (s : Finset ℤ) (a : ℤ) :=
  ∏ i ∈ s, q K p (a-i-1)
theorem qprod_ne [CharZero K] (p : ℕ) (s : Finset ℤ) (a : ℤ) : qprod K p s a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => q_ne _ _
theorem qprod_shift {L R : ℤ} (h : L ≤ R) (a : ℤ) :
    qprod K p (Ico L R) (a+1) * q K p (a-R) =
    qprod K p (Ico L R) a * q K p (a-L) := by
  have hi := factors_shift (fun x => q K p (x-1)) h a
  rw [show a+1-R-1 = a-R by omega,show a+1-L-1 = a-L by omega] at hi
  exact hi
theorem fine_den (u : Params) (hp : 0 < p) (a : ℤ) :
    factors (dist K) (u.fine hp).I ((p:ℤ)*a) =
      factors (stretch (dist K) p) u.I a * qprod K p u.core a := by
  rw [factors,factors,(u.fine hp).core_eq,prod_insert (u.fine hp).n_not,
      u.prod_core hp (fun k => dist K ((p:ℤ)*a-k)),
      u.core_eq,prod_insert u.n_not]
  simp_rw [grouped hp]
  rw [prod_mul_distrib,← mul_assoc]
  simp only [Params.fine,Nat.cast_mul,stretch,mul_sub,qprod]
theorem fine_num [CharZero K] (u : Params) (hp : 0 < p) (a : ℤ) :
    factors (dist K) (u.fine hp).J ((p:ℤ)*a) =
      factors (stretch (dist K) p) u.J a * qprod K p (Ico u.left u.right) a := by
  have h : (p:ℤ)*u.left < (p:ℤ)*u.right :=
    Int.mul_lt_mul_of_pos_left u.left_lt (by omega)
  apply mul_left_cancel₀ (dist_ne (K:=K) ((p:ℤ)*(a-u.left)))
  rw [Params.J,u.fine_left,u.fine_right,mul_sub,← factors_bot _ h]
  rw [Params.J,← mul_sub,← mul_assoc]
  change _ = stretch (dist K) p (a-u.left) * _ * _
  rw [← factors_bot _ u.left_lt]
  rw [factors,prod_blocks hp]
  simp_rw [grouped hp]
  rw [prod_mul_distrib]
  rfl
end
end AperyLag
end
section
namespace AperyLag
open Finset
noncomputable section
def A {R : Type*} [CommRing R] (u : Params) (a : R) :=
  (a - u.left)*(a - u.n)*(a + u.n + 1)
def B {R : Type*} [CommRing R] (u : Params) (a : R) :=
  (a - u.right)*a*(a + u.r)
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K] in
theorem I_shift (u : Params) (f : ℤ → K) (a : ℤ) :
    factors f u.I (a+1) * f (a-u.n) * f (a+u.n+1) =
    factors f u.I a * f (a+1) * f (a+1+u.r) := by
  have hn := u.hr
  have h1 := factors_shift f (show -(u.r:ℤ) ≤ -(u.n:ℤ) by omega) a
  have h2 := factors_shift f (show 0 ≤ (u.n:ℤ)+1 by omega) a
  rw [show a+1 - -(u.n:ℤ) = a+u.n+1 by omega,sub_neg_eq_add] at h1
  rw [add_sub_add_right_eq_sub,sub_zero] at h2
  rw [Params.I,factors_union _ u.nodes_disjoint, factors_union _ u.nodes_disjoint]
  unfold Params.negNodes Params.posNodes
  linear_combination
    (factors f (Ico 0 ((u.n:ℤ)+1)) (a+1) * f (a-u.n))*h1 +
    (factors f (Ico (-(u.r:ℤ)) (-(u.n:ℤ))) a * f (a+1+u.r))*h2
omit [CharZero K] in
theorem J_shift (u : Params) (f : ℤ → K) (a : ℤ) :
    factors f u.J (a+1) * f (a+1-u.right) = factors f u.J a * f (a-u.left) := by
  have h := u.left_lt
  have H := factors_shift f (show u.left+1 ≤ u.right by omega) a
  rw [add_sub_add_right_eq_sub] at H
  exact H
theorem ratio_dist (u : Params) (a : ℤ) :
    lam K u (a+1) * (dist K (a+1-u.right)*dist K (a+1)*dist K (a+1+u.r)) =
    lam K u a * (dist K (a-u.left)*dist K (a-u.n)*dist K (a+u.n+1)) := by
  have hl := factors_ne (K:=K) dist_ne u.I (a+1)
  have hr := factors_ne (K:=K) dist_ne u.I a
  unfold lam
  field_simp
  linear_combination
    (dist K (a+1)*dist K (a+1+u.r)*factors (dist K) u.I a) * J_shift u (dist K) a -
    (factors (dist K) u.J a * dist K (a-u.left)) * I_shift u (dist K) a
theorem ratio {u : Params} {a : ℤ} (ha : a ∈ u.I) (hb : a+1 ∈ u.I) :
    lam K u (a+1) * B u ((a:K)+1) = lam K u a * A u (a:K) := by
  have h := ratio_dist (K:=K) u a
  have h1 := u.no_cross ha
  have h2 := u.no_cross hb
  have h3 := u.left_lt
  have := u.hl
  have := u.hn
  rw [Params.in_I] at ha hb
  rw [dist_eq (by omega : a+1-u.right ≠ 0), dist_eq (by omega : a+1 ≠ 0),
      dist_eq (by omega : a+1+u.r ≠ 0), dist_eq (by omega : a-u.left ≠ 0),
      dist_eq (by omega : a-u.n ≠ 0), dist_eq (by omega : a+u.n+1 ≠ 0)] at h
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast,A,B] using h
omit [CharZero K] in
theorem terminal_A {u : Params} {a : ℤ} (ha : a ∈ u.I) (hb : a+1 ∉ u.I) :
    A u (a:K) = 0 := by
  rw [Params.in_I] at ha hb
  have h : a = (u.n:ℤ) ∨ a = -(u.n:ℤ)-1 := by omega
  rcases h with h | h
  · simp [A,h]
  · rw [h,A,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    ring
omit [CharZero K] in
theorem sum_delta (f : ℤ → K) {l r : ℤ} (h : l ≤ r) :
    (∑ a ∈ Ico l r, (f (a+1) - f a)) = f r - f l := by
  have he : (∑ a ∈ Ico l (r+1), f a) = f r + ∑ a ∈ Ico l r, f a := by
    rw [int_Ico_top h,sum_insert (by simp)]
  rw [int_Ico_bot (show l < r+1 by omega),sum_insert (by simp)] at he
  rw [sum_sub_distrib,sum_Ico_add']
  linear_combination he
theorem Λ_T (u : Params) (f : ℤ → K) :
    Λ u (fun a => A u (a:K) * f (a+1) - B u (a:K) * f a) = 0 := by
  let g : ℤ → K := fun a => if a ∈ u.I then lam K u a * B u (a:K) * f a else 0
  have hi : ∀ a ∈ u.I, lam K u a * (A u (a:K) * f (a+1) - B u (a:K) * f a)
      = g (a+1) - g a := by
    intro a ha
    dsimp only [g]
    rw [if_pos ha,mul_sub,← mul_assoc,← mul_assoc]
    by_cases hb : a+1 ∈ u.I
    · rw [if_pos hb,Int.cast_add,Int.cast_one,ratio ha hb]
    · rw [if_neg hb,terminal_A ha hb,mul_zero,zero_mul]
  have := u.hr
  have := u.hl
  have := u.hn
  have h1 : -(u.n:ℤ) ∉ u.I := by rw [Params.in_I]; omega
  have h2 : (u.n:ℤ)+1 ∉ u.I := by rw [Params.in_I]; omega
  have h3 : g 0 = 0 := by simp [g,B]
  have h4 : g (-(u.r:ℤ)) = 0 := by simp [g,B]
  rw [Λ,sum_congr rfl hi,Params.I,sum_union u.nodes_disjoint,Params.negNodes,Params.posNodes,
      sum_delta g (by omega),sum_delta g (by omega),h3,h4]
  simp [g,h1,h2]
end
end AperyLag
end
section
namespace AperyLag
open Finset
noncomputable section
def unitRatio (K : Type*) [Field K] (p : ℕ) (u : Params) (a : ℤ) :=
  qprod K p (Ico u.left u.right) a / qprod K p u.core a
def num (K : Type*) [Field K] (p : ℕ) (u : Params) (a : ℤ) :=
  q K p (a-u.left)*q K p (a-u.n)*q K p (a+u.n)
def den (K : Type*) [Field K] (p : ℕ) (u : Params) (a : ℤ) :=
  q K p (a-u.right)*q K p a*q K p (a+u.r)
variable {K : Type*} [Field K] [CharZero K]
variable {p : ℕ}
theorem unitRatio_ne (p : ℕ) (u : Params) (a : ℤ) : unitRatio K p u a ≠ 0 :=
  div_ne_zero (qprod_ne _ _ _) (qprod_ne _ _ _)
theorem num_ne (p : ℕ) (u : Params) (a : ℤ) : num K p u a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (q_ne _ _) (q_ne _ _)) (q_ne _ _)
theorem den_ne (p : ℕ) (u : Params) (a : ℤ) : den K p u a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (q_ne _ _) (q_ne _ _)) (q_ne _ _)
omit [CharZero K] in
theorem qprod_core_step (p : ℕ) (u : Params) (a : ℤ) :
    qprod K p u.core (a+1)*q K p (a-u.n)*q K p (a+u.n) =
    qprod K p u.core a*q K p a*q K p (a+u.r) := by
  have := u.hr
  have h1 := qprod_shift (p:=p) (K:=K) (show -(u.r:ℤ) ≤ -(u.n:ℤ) by omega) a
  have h2 := qprod_shift (p:=p) (K:=K) (show 0 ≤ (u.n:ℤ) by omega) a
  rw [sub_neg_eq_add,sub_neg_eq_add] at h1
  rw [sub_zero] at h2
  have h : ∀ x, qprod K p u.core x =
      qprod K p (Ico (-(u.r:ℤ)) (-(u.n:ℤ))) x * qprod K p (Ico 0 (u.n:ℤ)) x :=
    fun _ => prod_union u.core_disjoint
  rw [h,h]
  linear_combination
    qprod K p (Ico 0 (u.n:ℤ)) (a+1)*q K p (a-u.n)*h1 +
    qprod K p (Ico (-(u.r:ℤ)) (-(u.n:ℤ))) a*q K p (a+u.r)*h2
theorem unitRatio_step (p : ℕ) (u : Params) (a : ℤ) :
    unitRatio K p u (a+1) * den K p u a = unitRatio K p u a * num K p u a := by
  have hl := qprod_ne (K:=K) p u.core (a+1)
  have hr := qprod_ne (K:=K) p u.core a
  unfold unitRatio num den
  field_simp
  linear_combination
    (q K p a*q K p (a+u.r)*qprod K p u.core a)*qprod_shift (K:=K) (p:=p) u.left_lt.le a -
    (qprod K p (Ico u.left u.right) a*q K p (a-u.left))*qprod_core_step (K:=K) p u a
theorem fine_lam {u : Params} (hp : 0 < p) {a : ℤ} (ha : a ∈ u.I) :
    (p:K)^(u.h+1) * lam K (u.fine hp) ((p:ℤ)*a) = lam K u a * unitRatio K p u a := by
  have hm : a ∉ u.J := by
    have := u.no_cross ha
    rw [Params.J,mem_Ico]
    omega
  have hp' : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [lam,lam,unitRatio,fine_den u hp,fine_num u hp,stretch_nodes hp ha,
    stretch_all _ hp hm,← u.J_card,pow_add (p:K) u.J.card]
  have hn := factors_ne (K:=K) dist_ne u.I a
  have hd := qprod_ne (K:=K) p u.core a
  field_simp
theorem ratio_unique (p : ℕ) (u : Params) (g : ℤ → K)
    (h0 : g 0 = 1) (hs : ∀ a : ℤ, g (a+1)*den K p u a = g a*num K p u a) (a : ℤ) :
    unitRatio K p u a = unitRatio K p u 0 * g a := by
  let P (x : ℤ) := unitRatio K p u x = unitRatio K p u 0 * g x
  have hz : P 0 := by simp [P,h0]
  have step (x : ℤ) : P (x+1) ↔ P x := by
    unfold P
    rw [← mul_left_inj' (den_ne (K:=K) p u x),unitRatio_step,mul_assoc,hs,← mul_assoc]
    exact mul_left_inj' (num_ne (K:=K) p u x)
  change P a
  induction a using Int.induction_on with
  | zero => exact hz
  | succ n ih => exact (step n).mpr ih
  | pred n ih => exact (step _).mp (by rw [sub_add_cancel]; exact ih)
end
end AperyLag
end
section
namespace AperyLag
open Finset Polynomial
noncomputable section
def gridPoly (R : Type*) [CommRing R] (s : Finset ℤ) : R[X] :=
  Lagrange.nodal s (fun i => (i:R))
variable {K : Type*} [Field K] [CharZero K]
theorem grid_inj (s : Finset ℤ) : Set.InjOn (fun i : ℤ => (i:K)) s :=
  fun _ _ _ _ h => Int.cast_injective h
omit [CharZero K] in
theorem fac_num {u : Params} {a : ℤ} (ha : a ∈ u.I) :
    factors (dist K) u.J a = eval (a:K) (gridPoly K u.J) := by
  rw [gridPoly,Lagrange.eval_nodal]
  apply prod_congr rfl
  intro i hi
  have := u.no_cross ha
  rw [Params.J,mem_Ico] at hi
  rw [dist_eq (by omega : a-i ≠ 0),Int.cast_sub]
omit [CharZero K] in
theorem fac_den {u : Params} {a : ℤ} (ha : a ∈ u.I) :
    factors (dist K) u.I a = ∏ i ∈ u.I.erase a, ((a:K)-(i:K)) := by
  rw [factors,← mul_prod_erase _ _ ha,sub_self,show dist K 0 = 1 by simp [dist],one_mul]
  apply prod_congr rfl
  intro i hi
  rw [dist_eq (sub_ne_zero.mpr (mem_erase.mp hi).1.symm),Int.cast_sub]
theorem basis_coeff {u : Params} {a : ℤ} (ha : a ∈ u.I) :
    coeff (Lagrange.basis u.I (fun i => (i:K)) a) u.r = (factors (dist K) u.I a)⁻¹ := by
  have hd := Lagrange.natDegree_basis (grid_inj (K:=K) u.I) ha
  rw [u.I_card,Nat.add_sub_cancel] at hd
  rw [← hd,← leadingCoeff,Lagrange.leadingCoeff_basis (grid_inj _) ha,fac_den ha]
theorem Λ_coeff {u : Params} {f : ℤ → K} {P : K[X]} (hd : P.degree < u.I.card)
    (he : ∀ a ∈ u.I, eval (a:K) P = eval (a:K) (gridPoly K u.J) * f a) :
    Λ u f = P.coeff u.r := by
  have hP := Lagrange.eq_interpolate_of_eval_eq (fun a : ℤ =>
    eval (a:K) (gridPoly K u.J) * f a) (grid_inj u.I) hd he
  rw [hP,Lagrange.interpolate_apply,finsetSum_coeff]
  apply sum_congr rfl
  intro a ha
  rw [coeff_C_mul,basis_coeff ha,lam,fac_num ha,div_eq_mul_inv]
  ring
theorem Λ_poly (u : Params) (P : K[X]) :
    Λ u (fun a => eval (a:K) P) =
      ((gridPoly K u.J * P) %ₘ gridPoly K u.I).coeff u.r := by
  apply Λ_coeff
  · have h := degree_modByMonic_lt (gridPoly K u.J * P)
      (show (gridPoly K u.I).Monic from Lagrange.nodal_monic)
    rwa [gridPoly,gridPoly,Lagrange.degree_nodal] at h
  · intro a ha
    rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,eval_mul]
    have hz : eval (a:K) (gridPoly K u.I) = 0 := Lagrange.eval_nodal_at_node ha
    rw [hz,zero_mul,sub_zero]
theorem Λ_short {u : Params} {k : ℕ} (hk : k ≤ u.h+1) :
    Λ u (fun a => (a:K)^k) = (gridPoly K u.J * X^k).coeff u.r := by
  apply Λ_coeff
  · have h : u.J.card + k < u.I.card := by
      rw [u.I_card,← u.J_card]
      omega
    rw [gridPoly,degree_mul,Lagrange.degree_nodal,degree_X_pow,← Nat.cast_add]
    exact_mod_cast h
  · intro a _
    rw [eval_mul,eval_pow,eval_X]
theorem Λ_low {u : Params} {k : ℕ} (hk : k ≤ u.h) :
    Λ u (fun a => (a:K)^k) = 0 := by
  rw [Λ_short (by omega : k ≤ u.h+1)]
  apply coeff_eq_zero_of_natDegree_lt
  rw [gridPoly,Monic.natDegree_mul Lagrange.nodal_monic (monic_X_pow _),
    Lagrange.natDegree_nodal,natDegree_X_pow]
  have := u.J_card
  omega
theorem Λ_high (u : Params) : Λ u (fun a => (a:K)^(u.h+1)) = 1 := by
  rw [Λ_short le_rfl]
  have hm : (gridPoly K u.J * X^(u.h+1)).Monic :=
    Monic.mul Lagrange.nodal_monic (monic_X_pow _)
  have he := hm.coeff_natDegree
  rw [gridPoly,Monic.natDegree_mul Lagrange.nodal_monic (monic_X_pow _),
    Lagrange.natDegree_nodal,natDegree_X_pow,u.J_card] at he
  exact he
end
end AperyLag
end
section
namespace AperyLag
open Finset Polynomial
noncomputable section
variable {R K : Type*} [CommRing R] [Field K]
theorem map_grid (φ : R →+* K) (s : Finset ℤ) :
    (gridPoly R s).map φ = gridPoly K s := by
  simp only [gridPoly,Lagrange.nodal,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_intCast,map_intCast]
theorem Λ_mul (u : Params) (b : K) (f : ℤ → K) :
    Λ u (fun a => b*f a) = b*Λ u f := by
  rw [Λ,Λ,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem Λ_sub (u : Params) (f g : ℤ → K) :
    Λ u (fun a => f a-g a) = Λ u f - Λ u g := by
  simp only [Λ,mul_sub,sum_sub_distrib]
variable [CharZero K]
theorem Λ_map (u : Params) (φ : R →+* K) (P : R[X]) :
    Λ u (fun a => φ (eval (a:R) P)) =
      φ (((gridPoly R u.J * P) %ₘ gridPoly R u.I).coeff u.r) := by
  have h := Λ_poly u (P.map φ)
  have he : ∀ a : ℤ, eval (a:K) (P.map φ) = φ (eval (a:R) P) := by
    intro a
    rw [← map_intCast φ a,eval_map_apply]
  simp only [he] at h
  rw [h,← coeff_map,map_modByMonic φ (show (gridPoly R u.I).Monic from Lagrange.nodal_monic),
    Polynomial.map_mul,map_grid,map_grid]
end
end AperyLag
end
section
namespace AperyLag
open Finset
noncomputable section
variable {K : Type*} [Field K]
structure Valid (u : Params) {p : ℕ} (hp : 0 < p) (g : ℤ → ℕ → K) : Prop where
  origin : g 0 0 = 1
  step : ∀ a : ℤ, g (a+1) 0 * den K p u a = g a 0 * num K p u a
  within : ∀ a : ℤ, ∀ d : ℕ, d+1 < p →
    g a (d+1) * B (u.fine hp) ((p:K)*a + d + 1) =
    g a d * A (u.fine hp) ((p:K)*a + d)
variable [CharZero K] {p : ℕ} {u : Params} {hp : 0 < p} {g : ℤ → ℕ → K}
theorem block_B_ne (u : Params) (hp : 0 < p) (a : ℤ) {d : ℕ} (hd : d+1 < p) :
    B (u.fine hp) ((p:K)*a + d + 1) ≠ 0 := by
  have h : ∀ x : ℤ, (p:K)*x + d + 1 ≠ 0 := by
    intro x
    rw [add_assoc,← Nat.cast_succ]
    exact_mod_cast add_nonzero x (Nat.succ_pos d) hd
  rw [B,u.fine_right,Int.cast_mul,Int.cast_natCast]
  refine mul_ne_zero (mul_ne_zero ?_ (h a)) ?_
  · convert h (a-u.right) using 1
    rw [Int.cast_sub]
    ring
  · dsimp only [Params.fine]
    rw [Nat.cast_mul]
    convert h (a+u.r) using 1
    rw [Int.cast_add,Int.cast_natCast]
    ring
theorem weight_block_zero (hg : Valid u hp g) {a : ℤ} (ha : a ∈ u.I) :
    (p:K)^(u.h+1) * lam K (u.fine hp) (block p a 0) =
    unitRatio K p u 0 * (lam K u a * g a 0) := by
  rw [block,Nat.cast_zero,add_zero,fine_lam hp ha,
    ratio_unique p u (fun x => g x 0) hg.origin hg.step a]
  ring
theorem block_ratio (hp : 0 < p) {a : ℤ} (ha : a ∈ u.core) {d : ℕ} (hd : d+1 < p) :
    lam K (u.fine hp) (block p a (d+1)) * B (u.fine hp) ((p:K)*a + d + 1) =
    lam K (u.fine hp) (block p a d) * A (u.fine hp) ((p:K)*a + d) := by
  have h0 := (u.fine hp).core_I (u.fine_core hp ha (show d < p by omega))
  have h1 := (u.fine hp).core_I (u.fine_core hp ha hd)
  have he : block p a (d+1) = block p a d + 1 := by rw [block,block,Nat.cast_succ,add_assoc]
  rw [he] at h1 ⊢
  have h := ratio (K:=K) h0 h1
  have hcast : ((block p a d:ℤ):K) = (p:K)*a + d := by
    rw [block,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  rwa [hcast] at h
theorem weight_block (hg : Valid u hp g) {a : ℤ} (ha : a ∈ u.core) {d : ℕ} (hd : d < p) :
    (p:K)^(u.h+1) * lam K (u.fine hp) (block p a d) =
    unitRatio K p u 0 * (lam K u a * g a d) := by
  induction d with
  | zero => exact weight_block_zero hg (u.core_I ha)
  | succ d ih =>
    specialize ih (by omega)
    apply mul_right_cancel₀ (block_B_ne (K:=K) u hp a hd)
    rw [mul_assoc,block_ratio hp ha hd,← mul_assoc,ih]
    linear_combination -unitRatio K p u 0 * lam K u a * hg.within a d hd
theorem weight_missing (hg : Valid u hp g) {d : ℕ} (hd : d < p) (h0 : 0 < d) :
    g u.n d = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    apply mul_right_cancel₀ (block_B_ne (K:=K) u hp (u.n:ℤ) hd)
    rw [hg.within u.n d hd,zero_mul]
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp [A,Params.fine]
    · rw [ih (by omega) h,zero_mul]
theorem Λ_blocks (hg : Valid u hp g) (f : ℤ → K) :
    (p:K)^(u.h+1) * Λ (u.fine hp) f =
      unitRatio K p u 0 * Λ u (fun a => ∑ d ∈ range p, g a d * f (block p a d)) := by
  have hz : (∑ d ∈ range p, g u.n d * f (block p u.n d)) =
      g u.n 0 * f (block p u.n 0) := by
    apply sum_eq_single_of_mem 0 (mem_range.mpr hp)
    intro d hd h
    rw [weight_missing hg (mem_range.mp hd) (Nat.pos_of_ne_zero h),zero_mul]
  have h0 : ((u.fine hp).n:ℤ) = block p u.n 0 := by simp [block,Params.fine]
  rw [Λ,Λ,(u.fine hp).core_eq,sum_insert (u.fine hp).n_not,u.core_eq,sum_insert u.n_not,
    hz,h0,u.sum_core hp (fun k => lam K (u.fine hp) k * f k),mul_add,mul_add]
  congr 1
  · rw [← mul_assoc,weight_block_zero hg (show (u.n:ℤ) ∈ u.I from
        by rw [u.core_eq]; exact mem_insert_self _ _)]
    ring
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [← mul_assoc,weight_block hg ha (mem_range.mp hd)]
    ring
theorem Λ_one (K : Type*) [Field K] [CharZero K] (u : Params) :
    Λ u (fun _ => (1:K)) = 0 := by
  simpa using Λ_low (K:=K) (Nat.zero_le u.h)
theorem Λ_id (K : Type*) [Field K] [CharZero K] (u : Params) (hh : 1 ≤ u.h) :
    Λ u (fun a => (a:K)) = 0 := by
  simpa using Λ_low (K:=K) hh
theorem Λ_G (hg : Valid u hp g) :
    Λ u (fun a => (∑ d ∈ range p, g a d) - 1) = 0 := by
  have h := Λ_blocks hg (fun _ => 1)
  simp only [Λ_one,mul_one,mul_zero] at h
  rw [Λ_sub,Λ_one,sub_zero]
  exact (mul_eq_zero.mp h.symm).resolve_left (unitRatio_ne _ _ _)
theorem Λ_H (hg : Valid u hp g) (hh : 1 ≤ u.h) :
    Λ u (fun a => (∑ d ∈ range p, ((p:K)*a+d)*g a d) - (p:K)*a) = 0 := by
  have h := Λ_blocks hg (fun k => (k:K))
  have hh' : 1 ≤ (u.fine hp).h := by
    rw [u.fine_h]
    exact Nat.mul_pos hp hh
  rw [Λ_id K _ hh',mul_zero] at h
  simp only [block,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_comm (g _ _)] at h
  rw [Λ_sub,Λ_mul u (p:K),Λ_id K u hh,mul_zero,sub_zero]
  exact (mul_eq_zero.mp h.symm).resolve_left (unitRatio_ne _ _ _)
end
end AperyLag
end
section
namespace AperyLag
open Polynomial
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
def Λmod (u : Params) : R[X] →ₗ[R] R where
  toFun P := ((gridPoly R u.J * P) %ₘ gridPoly R u.I).coeff u.r
  map_add' := by
    intro P Q
    rw [mul_add,add_modByMonic,coeff_add]
  map_smul' := by
    intro a P
    rw [mul_smul_comm,smul_modByMonic,coeff_smul]
    rfl
theorem Λmod_add (u : Params) (P Q : R[X]) :
    Λmod u (P+Q) = Λmod u P + Λmod u Q := map_add _ _ _
theorem Λmod_C_mul (u : Params) (a : R) (P : R[X]) :
    Λmod u (C a*P) = a * Λmod u P := by
  rw [C_mul',map_smul,smul_eq_mul]
theorem map_grid_all (φ : R →+* S) (s : Finset ℤ) :
    (gridPoly R s).map φ = gridPoly S s := by
  simp only [gridPoly,Lagrange.nodal,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_intCast,map_intCast]
theorem Λmod_map (u : Params) (φ : R →+* S) (P : R[X]) :
    Λmod u (P.map φ) = φ (Λmod u P) := by
  simp only [Λmod,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← coeff_map,map_modByMonic φ (show (gridPoly R u.I).Monic from Lagrange.nodal_monic),
    Polynomial.map_mul,map_grid_all,map_grid_all]
theorem Λmod_pow_cast (u : Params) (φ : R →+* S) (k : ℕ) :
    Λmod (R:=S) u (X^k) = φ (Λmod u (X^k)) := by
  rw [← Λmod_map,Polynomial.map_pow,Polynomial.map_X]
theorem Λmod_low {u : Params} {k : ℕ} (hk : k ≤ u.h) :
    Λmod (R:=R) u (X^k) = 0 := by
  have h : Λmod (R:=ℚ) u (X^k) = 0 := by
    change ((gridPoly ℚ u.J * X^k) %ₘ gridPoly ℚ u.I).coeff u.r = 0
    rw [← Λ_poly]
    simpa only [eval_pow,eval_X] using Λ_low (K:=ℚ) hk
  rw [Λmod_pow_cast _ (Int.castRingHom ℚ)] at h
  rw [Λmod_pow_cast _ (Int.castRingHom R)]
  have hz : Λmod (R:=ℤ) u (X^k) = 0 := Int.cast_eq_zero.mp h
  rw [hz,map_zero]
theorem Λmod_high (u : Params) :
    Λmod (R:=R) u (X^(u.h+1)) = 1 := by
  have h : Λmod (R:=ℚ) u (X^(u.h+1)) = 1 := by
    change ((gridPoly ℚ u.J * X^(u.h+1)) %ₘ gridPoly ℚ u.I).coeff u.r = 1
    rw [← Λ_poly]
    simpa only [eval_pow,eval_X] using Λ_high (K:=ℚ) u
  rw [Λmod_pow_cast _ (Int.castRingHom ℚ)] at h
  rw [Λmod_pow_cast _ (Int.castRingHom R)]
  have hz : Λmod (R:=ℤ) u (X^(u.h+1)) = 1 := Int.cast_eq_one.mp h
  rw [hz,map_one]
theorem Λmod_short (u : Params) (P : R[X]) (hP : P.natDegree ≤ u.h+1) :
    Λmod u P = P.coeff (u.h+1) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP)]
  rw [map_sum,Finset.sum_range_succ,Λmod_C_mul,Λmod_high,mul_one]
  suffices (∑ i ∈ Finset.range (u.h+1), Λmod u (C (P.coeff i)*X^i)) = 0 by rw [this,zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Λmod_C_mul,Λmod_low (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_zero]
def shift (u : Params) (P : R[X]) := A u X * P.comp (X+1) - B u X * P
theorem map_shift (u : Params) (φ : R →+* S) (P : R[X]) :
    (shift u P).map φ = shift u (P.map φ) := by
  simp only [shift,A,B,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_intCast,Polynomial.map_natCast,map_comp]
theorem Λmod_shift_pow (u : Params) (k : ℕ) :
    Λmod u (shift u (X^k:R[X])) = 0 := by
  have hz : Λmod u (shift u (X^k:ℚ[X])) = 0 := by
    change ((gridPoly ℚ u.J * shift u (X^k)) %ₘ gridPoly ℚ u.I).coeff u.r = 0
    rw [← Λ_poly]
    have ht := Λ_T u (fun a => (a:ℚ)^k)
    simp only [shift,A,B,eval_mul,eval_sub,eval_add,eval_one,eval_X,eval_intCast,eval_natCast,
      eval_comp,eval_pow,Int.cast_add,Int.cast_one] at ht ⊢
    exact ht
  have h1 := Λmod_map u (Int.castRingHom ℚ) (shift u (X^k))
  rw [map_shift,Polynomial.map_pow,Polynomial.map_X,hz] at h1
  have h2 : Λmod u (shift u (X^k:ℤ[X])) = 0 := Int.cast_eq_zero.mp h1.symm
  have h3 := Λmod_map u (Int.castRingHom R) (shift u (X^k))
  rwa [map_shift,Polynomial.map_pow,Polynomial.map_X,h2,map_zero] at h3
theorem Λmod_T (u : Params) (P : R[X]) : Λmod u (shift u P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : shift u (p+q) = shift u p + shift u q := by
      simp only [shift,add_comp]
      ring
    rw [h,map_add,hp,hq,zero_add]
  | monomial n a =>
    have h : shift u (monomial n a) = C a*shift u (X^n) := by
      rw [← C_mul_X_pow_eq_monomial]
      simp only [shift,mul_comp,C_comp]
      ring
    rw [h,Λmod_C_mul,Λmod_shift_pow,mul_zero]
end
end AperyLag
end
section
namespace AperyLag
open AperyTate Polynomial
noncomputable section
variable {R : Type*} [CommRing R]
theorem sample_A (u : Params) :
    sample u.h (AperyDivision.A (-(u.l:R))) = A u (X:R[X]) := by
  have hh : (u.h:R) = (u.n:R)-u.l := Nat.cast_sub u.hn
  simp only [sample,AperyDivision.A,A,Params.left,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_add,Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,coe_evalRingHom,
    eval_sub,eval_X,eval_C]
  simp only [hh,map_sub,map_neg,map_natCast,Int.cast_add,Int.cast_natCast]
  ring
theorem sample_B (u : Params) :
    sample u.h (AperyDivision.B (-(u.l:R)) ((u.r:R)+u.l)) = B u (X:R[X]) := by
  simp only [sample,AperyDivision.B,B,Params.right,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,coe_evalRingHom,
    eval_C]
  simp only [map_add,map_neg,map_natCast,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  ring
theorem sample_T (u : Params) (Q : R[X][X]) :
    sample u.h (AperyDivision.T (-(u.l:R)) ((u.r:R)+u.l) Q) =
    shift u (sample u.h Q) := by
  have ha := sample_A (R:=R) u
  have hb := sample_B (R:=R) u
  simp only [sample,AperyDivision.T,shift,Polynomial.map_sub,Polynomial.map_mul,map_comp,
    Polynomial.map_add,Polynomial.map_X,Polynomial.map_one] at ha hb ⊢
  rw [ha,hb]
theorem traceTest (u : Params) (P : R[X][X]) (hz : Λmod u (sample u.h P) = 0) :
    TraceTest (-(u.l:R)) ((u.r:R)+u.l) P u.h := by
  refine ⟨Λmod u,hz,Λmod_add u,?_,Λmod_short u⟩
  intro Q
  rw [sample_T,Λmod_T]
end
end AperyLag
end
section
namespace AperyLag
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def specialize (P : AperyTate.Family p) (u : Params) (k : ℕ) : (ZMod (p^k))[X] :=
  AperyTate.sample u.h (AperyTate.slice P (-(u.l:ZMod (p^k))) ((u.r:ZMod (p^k))+u.l))
def Matches (P : AperyTate.Family p) (u : Params) (f : ℤ → ℚ_[p]) : Prop :=
  ∀ (a : ℤ) (k : ℕ), ∃ z : ℤ_[p], (z:ℚ_[p]) = f a ∧
    (specialize P u k).eval (a:ZMod (p^k)) = PadicInt.toZModPow k z
def BlockTests (PG PH : AperyTate.Family p) : Prop :=
  ∀ u : Params, ∃ g : ℤ → ℕ → ℚ_[p],
    Valid u (Fact.out : p.Prime).pos g ∧
    Matches PG u (fun a => (∑ d ∈ Finset.range p, g a d)-1) ∧
    Matches PH u (fun a => (∑ d ∈ Finset.range p, ((p:ℚ_[p])*a+d)*g a d) - (p:ℚ_[p])*a)
end
end AperyLag
end
section
namespace AperyLag
open Polynomial Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def loss (p : ℕ) [Fact p.Prime] (u : Params) : ℕ :=
  u.I.sup (fun a => (-(lam ℚ_[p] u a).valuation).toNat)
theorem scaled_integral (p : ℕ) [Fact p.Prime] {u : Params} {a : ℤ} (ha : a ∈ u.I) :
    ∃ z : ℤ_[p], (z:ℚ_[p]) = (p:ℚ_[p])^(loss p u) * lam ℚ_[p] u a := by
  have h : (-(lam ℚ_[p] u a).valuation).toNat ≤ loss p u := Finset.le_sup
    (f:=fun i => (-(lam ℚ_[p] u i).valuation).toNat) ha
  refine ⟨⟨(p:ℚ_[p])^(loss p u)*lam ℚ_[p] u a,?_⟩,rfl⟩
  have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [Padic.norm_le_one_iff_val_nonneg,Padic.valuation_mul (pow_ne_zero _ hp) (lam_ne _ _),
    Padic.valuation_pow,Padic.valuation_p,mul_one]
  omega
theorem toMod_zero {n : ℕ} {x : ℤ_[p]} :
    PadicInt.toZModPow n x = 0 ↔ (p:ℤ_[p])^n ∣ x := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
theorem weighted_diff {u : Params} {a : ℤ} (ha : a ∈ u.I) {x y : ℤ_[p]} {k : ℕ}
    (he : PadicInt.toZModPow (k+loss p u) x = PadicInt.toZModPow (k+loss p u) y) :
    ∃ z : ℤ_[p], lam ℚ_[p] u a * ((x:ℚ_[p]) - (y:ℚ_[p])) = (p:ℚ_[p])^k * z := by
  have hd := toMod_zero.mp (show PadicInt.toZModPow (k+loss p u) (x-y) = 0 by
    rw [map_sub,he,sub_self])
  obtain ⟨w,hw⟩ := hd
  obtain ⟨z,hz⟩ := scaled_integral p ha
  refine ⟨z*w,?_⟩
  rw [← PadicInt.coe_sub,hw,pow_add]
  push_cast
  rw [hz]
  ring
theorem integral_bridge (u : Params) (f : ℤ → ℚ_[p]) (hz : Λ u f = 0)
    (k : ℕ) (Q : ℤ_[p][X])
    (he : ∀ a ∈ u.I, ∃ y : ℤ_[p], (y:ℚ_[p]) = f a ∧
      PadicInt.toZModPow (k+loss p u) (Q.eval (a:ℤ_[p])) =
      PadicInt.toZModPow (k+loss p u) y) :
    PadicInt.toZModPow k (Λmod u Q) = 0 := by
  have hd : ∀ a : ℤ, ∃ z : ℤ_[p], a ∈ u.I →
      lam ℚ_[p] u a * (((Q.eval (a:ℤ_[p]) : ℤ_[p]):ℚ_[p]) - f a) = (p:ℚ_[p])^k * z := by
    intro a
    by_cases ha : a ∈ u.I
    · obtain ⟨y,hy,hq⟩ := he a ha
      obtain ⟨z,hw⟩ := weighted_diff ha hq
      exact ⟨z,fun _ => by rw [← hy]; exact hw⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose Z hZ using hd
  apply toMod_zero.mpr
  refine ⟨∑ a ∈ u.I, Z a,?_⟩
  apply PadicInt.ext
  have ha := Λ_map u (PadicInt.Coe.ringHom (p:=p)) Q
  change Λ u (fun a => ((Q.eval (a:ℤ_[p]) : ℤ_[p]):ℚ_[p])) = ((Λmod u Q : ℤ_[p]):ℚ_[p]) at ha
  rw [← ha,← sub_zero (Λ _ _),← hz,← Λ_sub,Λ]
  change _ = PadicInt.Coe.ringHom (p:=p) ((p:ℤ_[p])^k * ∑ a ∈ u.I, Z a)
  rw [map_mul,map_sum,map_pow,map_natCast,mul_sum]
  exact sum_congr rfl fun i hi => hZ i hi
theorem precision (u : Params) (f : ℤ → ℚ_[p]) (hz : Λ u f = 0)
    (k : ℕ) (P : (ZMod (p^(k+loss p u)))[X])
    (he : ∀ a ∈ u.I, ∃ y : ℤ_[p], (y:ℚ_[p]) = f a ∧
      P.eval (a:ZMod (p^(k+loss p u))) = PadicInt.toZModPow (k+loss p u) y) :
    Λmod u (P.map (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k (loss p u)))
      (ZMod (p^k)))) = 0 := by
  have hs : Function.Surjective (PadicInt.toZModPow (p:=p) (k+loss p u)) := by
    intro z
    exact ⟨(z.val:ℤ_[p]),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective _ hs P
  rw [Polynomial.map_map,PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.le_add_right k (loss p u)),Λmod_map]
  apply integral_bridge u f hz
  intro a ha
  obtain ⟨y,hy,he⟩ := he a ha
  refine ⟨y,hy,?_⟩
  rw [← eval_map_apply,map_intCast]
  exact he
end
end AperyLag
end
section
namespace AperyLag
open Polynomial
open AperyTate (spec sample slice Family Tests TraceTest)
noncomputable section
theorem mapRingHom_apply {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : R[X]) : (mapRingHom φ) P = P.map φ := rfl
theorem map_eval_down {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : R) (P : R[X]) :
    φ ((evalRingHom x) P) = (evalRingHom (φ x)) (P.map φ) := by
  exact (eval_map_apply φ x).symm
theorem map_spec_down {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : R) (P : R[X][X]) :
    φ (spec x y P) = spec (φ x) (φ y) (P.map (mapRingHom φ)) := by
  rw [AperyTate.spec_def,AperyTate.spec_def,← eval_map_apply]
  congr 1
  ext i
  simp only [coeff_map,mapRingHom_apply,map_eval_down]
theorem map_sample_down {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : R) (h : ℕ) (P : R[X][X][X][X]) :
    (sample h (P.map (mapRingHom (spec x y)))).map φ =
    sample h ((P.map (mapRingHom (mapRingHom (mapRingHom φ)))).map
      (mapRingHom (spec (φ x) (φ y)))) := by
  apply Polynomial.ext
  intro i
  simp only [sample,coeff_map,mapRingHom_apply,map_eval_down,map_natCast]
  congr 1
  apply Polynomial.ext
  intro j
  simp only [coeff_map,mapRingHom_apply,map_spec_down]
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem specialize_down (P : Family p) (u : Params) {m n : ℕ} (h : m ≤ n) :
    (specialize P u n).map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))) = specialize P u m := by
  let φ := ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
  have e := (AperyTate.Params p).down_bi h P
  let Q : (ZMod (p^n))[X][X][X][X] := (AperyTate.Params p).bi n P
  let D : (ZMod (p^m))[X][X][X][X] := (AperyTate.Params p).bi m P
  change Q.map (mapRingHom (mapRingHom (mapRingHom φ))) = D at e
  have z := map_sample_down φ (-(u.l:ZMod (p^n))) ((u.r:ZMod (p^n))+u.l) u.h Q
  simp only [e,map_neg,map_add,map_natCast] at z
  exact z
theorem chosen_grid {k : ℕ} (t v : ZMod (p^k)) (h : ℕ) :
    ∃ u : Params, u.h = h ∧ -(u.l:ZMod (p^k)) = t ∧ (u.r:ZMod (p^k))+u.l = v := by
  have lift : ∀ z : ZMod (p^k), ∃ l : ℕ, 0 < l ∧ (l:ZMod (p^k)) = z := by
    intro z
    have hpos : 0 < p^k := pow_pos (Fact.out : p.Prime).pos _
    refine ⟨z.val+p^k,by omega,?_⟩
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
  obtain ⟨l,hl,ht⟩ := lift (-t)
  obtain ⟨b,hb,hv⟩ := lift (v-(h:ZMod (p^k))-l-l)
  refine ⟨⟨h+l,l,h+l+b,hl,by omega,by omega⟩,?_,?_,?_⟩
  · simp [Params.h]
  · exact neg_eq_iff_eq_neg.mpr ht
  · dsimp only
    rw [Nat.cast_add,Nat.cast_add,hv]
    ring
theorem Λmod_vanish {P : Family p} {u : Params} {f : ℤ → ℚ_[p]}
    (hm : Matches P u f) (hz : Λ u f = 0) (k : ℕ) :
    Λmod u (specialize P u k) = 0 := by
  rw [← specialize_down P u (Nat.le_add_right k (loss p u))]
  exact precision u f hz k _ (fun a _ => hm a _)
theorem tests {PG PH : Family p} (h : BlockTests PG PH) :
    Tests PG 0 ∧ Tests PH 1 := by
  constructor
  · intro k t v s _
    obtain ⟨u,rfl,rfl,rfl⟩ := chosen_grid t v s
    obtain ⟨g,hg,hG,_⟩ := h u
    exact traceTest u _ (Λmod_vanish hG (Λ_G hg) k)
  · intro k t v s hs
    obtain ⟨u,rfl,rfl,rfl⟩ := chosen_grid t v s
    obtain ⟨g,hg,_,hH⟩ := h u
    exact traceTest u _ (Λmod_vanish hH (Λ_H hg hs) k)
end
end AperyLag
end
section
namespace AperyBlock
open AperyTate Finset Polynomial
noncomputable section
abbrev Grid := AperyLag.Params
variable {p : ℕ} [Fact p.Prime]
def sampleInt (p : ℕ) [Fact p.Prime] (u : Grid) : (Tri p).Lim →+* ℤ_[p] :=
  (read p).comp (((base p).subst ((u.r:(base p).Lim)+u.l)).comp
    (((base p).poly.subst (-(u.l:(base p).poly.Lim))).comp
      ((Params p).subst (u.h:(Params p).Lim))))
def sampleQ (p : ℕ) [Fact p.Prime] (u : Grid) : (Tri p).Lim →+* ℚ_[p] :=
  (PadicInt.Coe.ringHom (p:=p)).comp (sampleInt p u)
theorem sampleQ_t (u : Grid) : sampleQ p u (t p) = -(u.l:ℚ_[p]) := by
  simp only [sampleQ,sampleInt,RingHom.comp_apply,t,tvar,System.subst_const,
    System.subst_X,map_neg,map_natCast]
theorem sampleQ_v (u : Grid) : sampleQ p u (v p) = (u.r:ℚ_[p])+u.l := by
  simp only [sampleQ,sampleInt,RingHom.comp_apply,v,vvar,System.subst_const,
    System.subst_X,map_add,map_natCast]
theorem sampleQ_n (u : Grid) : sampleQ p u (n p) = (u.n:ℚ_[p]) := by
  rw [n,map_sub,sampleQ_t]
  have h : (u.h:ℚ_[p]) = (u.n:ℚ_[p])-u.l := Nat.cast_sub u.hn
  simp only [sampleQ,sampleInt,RingHom.comp_apply,System.subst_X,map_natCast,h]
  ring
theorem spec_at {R : Type*} [CommRing R] (u : Grid) (i : ℤ) (P : R[X][X][X][X]) :
    (sample u.h (P.map (mapRingHom (spec (-(u.l:R)) ((u.r:R)+u.l))))).eval (i:R) =
    ((((P.eval (i:R[X][X][X])).eval (u.h:R[X][X])).eval (-(u.l:R[X]))).eval
      ((u.r:R)+u.l)) := by
  let e := spec (-(u.l:R)) ((u.r:R)+u.l)
  rw [sample]
  have h1 : (i:R) = (evalRingHom (u.h:R)) (i:R[X]) := (map_intCast _ i).symm
  rw [h1,eval_map_apply]
  change ((P.map (mapRingHom e)).eval (i:R[X])).eval (u.h:R) = _
  have hi : (i:R[X]) = (mapRingHom e) (i:R[X][X][X]) := (Polynomial.map_intCast e i).symm
  rw [hi,eval_map_apply]
  change ((P.eval (i:R[X][X][X])).map e).eval (u.h:R) = _
  rw [← map_natCast e u.h,eval_map_apply]
  rw [show e = spec (-(u.l:R)) ((u.r:R)+u.l) by rfl,spec_def]
  have h2 : -(u.l:R) = (evalRingHom ((u.r:R)+u.l)) (-(u.l:R[X])) :=
    by rw [map_neg,map_natCast]
  rw [h2,eval_map_apply]
  rfl
theorem matches_grid (u : Grid) (P : Family p) :
    AperyLag.Matches P u (fun i => sampleQ p u (plug p i P)) := by
  intro i k
  refine ⟨sampleInt p u (plug p i P),rfl,?_⟩
  simp only [sampleInt,RingHom.comp_apply,read_spec,System.at_subst,map_add,map_natCast,
    plug]
  exact spec_at u i (show (ZMod (p^k))[X][X][X][X] from (Params p).bi k P)
theorem qa_int {K : Type*} [Field K] (p : ℕ) (x : ℤ) :
    qa p (x:K) = AperyLag.q K p x := rfl
theorem num_at {K : Type*} [Field K] (p : ℕ) (u : Grid) (i : ℤ) :
    num p (u.n:K) (-(u.l:K)) (i:K) = AperyLag.num K p u i := by
  simp only [num,AperyLag.num,← qa_int,AperyLag.Params.left,Int.cast_sub,Int.cast_add,
    Int.cast_natCast]
  rw [show (i:K)-u.n + -u.l = (i:K)-(u.n+u.l) by ring]
  ring
theorem den_at {K : Type*} [Field K] (p : ℕ) (u : Grid) (i : ℤ) :
    den p (-(u.l:K)) ((u.r:K)+u.l) (i:K) = AperyLag.den K p u i := by
  simp only [den,AperyLag.den,← qa_int,AperyLag.Params.right,Int.cast_sub,Int.cast_add,
    Int.cast_natCast,Int.cast_mul,Int.cast_ofNat]
  rw [show (i:K)+ -u.l + (u.r+u.l) = (i:K)+u.r by ring,
    show (i:K)+ -u.l - (u.r+u.l) = (i:K)-(u.r+2*u.l) by ring]
  ring
theorem left_at {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (u : Grid) (x : R) :
    left p (-(u.l:R)) ((u.r:R)+u.l) x = AperyLag.B (u.fine hp) x := by
  simp only [left,AperyLag.B,AperyLag.Params.fine,AperyLag.Params.right,Int.cast_add,
    Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,Nat.cast_mul]
  ring
theorem right_at {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (u : Grid) (x : R) :
    right p (u.n:R) (-(u.l:R)) x = AperyLag.A (u.fine hp) x := by
  simp only [right,AperyLag.A,AperyLag.Params.fine,AperyLag.Params.left,Int.cast_add,
    Int.cast_natCast,Int.cast_mul,Nat.cast_mul]
  ring
theorem valid_grid {G : ℕ → Family p} (h : Laws G) (u : Grid) :
    AperyLag.Valid u (Fact.out : p.Prime).pos (atPlug (sampleQ p u) G) := by
  obtain ⟨ho,hs,hw⟩ := pointLaws (sampleQ p u) h
  simp only [sampleQ_n,sampleQ_t,sampleQ_v,num_at,den_at] at hs
  simp only [sampleQ_n,sampleQ_t,sampleQ_v,left_at (Fact.out : p.Prime).pos,
    right_at (Fact.out : p.Prime).pos] at hw
  exact ⟨ho,hs,hw⟩
theorem blockTests {G : ℕ → Family p} (h : Laws G) : AperyLag.BlockTests (PG G) (PH G) := by
  intro u
  refine ⟨_,valid_grid h u,?_,?_⟩
  · simpa only [plug_PG] using matches_grid u (PG G)
  · simpa only [plug_PH] using matches_grid u (PH G)
theorem tests {G : ℕ → Family p} (h : Laws G) : Tests (PG G) 0 ∧ Tests (PH G) 1 :=
  AperyLag.tests (blockTests h)
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate Polynomial
open scoped PowerSeries
noncomputable section
variable {p : ℕ}
def Difference (P Q : Family p) (α β : (Tri p).Lim) : Prop :=
  ∀ i : ℕ, plug p i P = α + β * (i:(Tri p).Lim) +
    (up (n p) (t p) i * plug p (i+1:ℕ) Q -
      ((i:(Tri p).Lim)*(((i:(Tri p).Lim)+t p)^2-(v p)^2)) * plug p i Q)
theorem normal_at (S : System) {P Q : S.poly.poly.Lim} {α β : S.poly.Lim} {t v : S.Lim}
    (h : S.Normal t v P α β Q 0) (i : ℕ) :
    S.poly.subst ((i:ℤ):S.poly.Lim) P = α + β*i +
    (up (S.varX-S.const t) (S.const t) i * S.poly.subst (((i+1:ℕ):ℤ):S.poly.Lim) Q -
      ((i:S.poly.Lim)*(((i:S.poly.Lim)+S.const t)^2-(S.const v)^2)) *
        S.poly.subst ((i:ℤ):S.poly.Lim) Q) := by
  apply System.poly_ext
  intro k
  have hh := (h k).2
  rw [map_zero,Polynomial.map_zero,add_zero] at hh
  have he := congrArg (Polynomial.eval (i:(S.R k)[X])) hh
  simp only [AperyDivision.T,AperyDivision.A,AperyDivision.B,eval_sub,eval_add,eval_mul,
    eval_pow,eval_C,eval_X,eval_one,eval_comp] at he
  have subst (a : S.poly.Lim) (P : S.poly.poly.Lim) :
      S.pol k (S.poly.subst a P) = (S.bi k P).eval (S.pol k a) := rfl
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_succ,subst,map_add,map_sub,map_mul,map_natCast,map_pow,map_one,up,
    System.pol_X,System.pol_const]
  exact he
theorem difference_of_normal {P Q : Family p} {α β r : (Tri p).Lim}
    (h : (Params p).Normal (tvar p) (vvar p) P α β Q r) (hr : r = 0) :
    Difference P Q α β := by
  subst r
  intro i
  exact normal_at (Params p) h i
def reduceAt {R : Type*} [CommRing R] (m : ℕ) (t : R)
    (f q : ℕ → R) (α β : R) : Prop :=
  ∀ i : ℕ, f i = α + β*i + (up (m:R) t i*q (i+1) - down t i*q i)
variable [Fact p.Prime]
def reAt (m : ℕ) (f : (Tri p).Lim) := (formal p m f).re
def realPlug (m : ℕ) (P : Family p) (i : ℕ) := reAt m (plug p i P)
theorem formal_up (m i : ℕ) :
    formal p m (up (n p) (t p) i) = inc (up (m:ℚ_[p]⟦X⟧) PowerSeries.X i) := by
  simp only [up,map_mul,map_add,map_sub,map_one,map_natCast,formal_n,formal_t]
theorem formal_down (m i : ℕ) :
    formal p m ((i:(Tri p).Lim)*(((i:(Tri p).Lim)+t p)^2-(v p)^2)) =
    inc (down PowerSeries.X (i:ℚ_[p]⟦X⟧)) := by
  simp only [down,map_mul,map_add,map_sub,map_natCast,map_pow,formal_v,formal_t,
    imaginary_sq,map_neg,sub_neg_eq_add]
theorem reduce_of_difference {P Q : Family p} {α β : (Tri p).Lim}
    (h : Difference P Q α β) (m : ℕ) :
    reduceAt m PowerSeries.X (realPlug m P) (realPlug m Q) (reAt m α) (reAt m β) := by
  intro i
  have he := congrArg (formal p m) (h i)
  rw [map_add,map_add,map_mul,map_natCast,← map_natCast (inc (R:=ℚ_[p]⟦X⟧)) i] at he
  rw [map_sub,map_mul,map_mul,formal_up,formal_down] at he
  have hr := congrArg QuadraticAlgebra.re he
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_sub,re_mul_inc,re_inc_mul] at hr
  exact hr
omit [Fact p.Prime] in
theorem split_beta {β : (Tri p).Lim} (h0 : (Params p).cf 0 β = 0) :
    β = (Params p).varX * (Params p).tail β := by
  have h := (Params p).split β
  rwa [h0,map_zero,add_zero] at h
theorem reAt_beta (m : ℕ) (b : (Tri p).Lim) :
    reAt m ((Params p).varX * b) = ((m:ℚ_[p]⟦X⟧)+PowerSeries.X) * reAt m b := by
  have h : formal p m (Params p).varX = inc ((m:ℚ_[p]⟦X⟧)+PowerSeries.X) := by
    have hm := formal_n (p:=p) m
    rw [n,map_sub,formal_t] at hm
    rw [map_add,sub_eq_iff_eq_add.mp hm]
  rw [reAt,map_mul,h,re_inc_mul]
  rfl
structure Reduction (G : ℕ → Family p) (α b γ δ : (Tri p).Lim) : Prop where
  first : ∃ Q : Family p, Difference (PG G) Q α ((Params p).varX * b)
  second : ∃ Q : Family p, Difference (PH G) Q γ δ
end
end AperyBlock
end
section
namespace AperyBlock
open Finset AperyHyper PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {p m : ℕ} {t : R} {g : ℕ → ℕ → R}
theorem sum_segments (f : ℕ → R) (p m : ℕ) :
    ∑ i ∈ range (p*m), f i = ∑ a ∈ range m, ∑ d ∈ range p, f (p*a+d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
theorem block_sum (hp : 0 < p) (ht : ∀ i : ℕ, IsUnit (down t ((i:R)+1)))
    (hp' : ∀ i : ℕ, IsUnit (down ((p:R)*t) ((i:R)+1)))
    (hg : RealLaws p m t g) (f : ℕ → R) :
    (∑ i ∈ range (p*m+1), f i * hyper (p*m) ((p:R)*t) i) =
      ∑ a ∈ range (m+1), (∑ d ∈ range p, f (p*a+d) * g a d) * hyper m t a := by
  have hs : range (p*m+1) ⊆ range (p*(m+1)) := range_mono (by rw [Nat.mul_succ]; omega)
  rw [sum_subset hs, sum_segments]
  · apply sum_congr rfl
    intro a _
    rw [sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [factor_weight hp (hyper_law ht) (hyper_law hp') hg a (mem_range.mp hd)]
    ring
  · intro i _ hi
    rw [hyper_terminal _ _ _ (by rw [mem_range] at hi; omega),mul_zero]
def fullF (m : ℕ) (t : R) := ∑ i ∈ range (m+1), hyper m t i
def fullM (m : ℕ) (t : R) := ∑ i ∈ range (m+1), (i:R)*hyper m t i
theorem sum_difference {f q : ℕ → R} {α β : R} (ht : ∀ i : ℕ, IsUnit (down t ((i:R)+1)))
    (he : reduceAt m t f q α β) :
    (∑ i ∈ range (m+1), f i * hyper m t i) = α * fullF m t + β * fullM m t := by
  let A : ℕ → R := fun i => down t i * hyper m t i * q i
  have h (i : ℕ) :
      f i * hyper m t i = α * hyper m t i + β*((i:R)*hyper m t i) + (A (i+1)-A i) := by
    simp only [A,he i,Nat.cast_succ]
    linear_combination -q (i+1) * (hyper_law (m:=m) ht).step i
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,sum_range_sub,fullF,fullM,mul_sum,mul_sum]
  have h1 : A (m+1) = 0 := by simp only [A,hyper_terminal _ _ _ (Nat.lt_succ_self m),mul_zero,zero_mul]
  have h2 : A 0 = 0 := by simp [A,down]
  rw [h1,h2,sub_zero,add_zero]
theorem real_moments (hp : 0 < p) (ht : ∀ i : ℕ, IsUnit (down t ((i:R)+1)))
    (hp' : ∀ i : ℕ, IsUnit (down ((p:R)*t) ((i:R)+1)))
    (hg : RealLaws p m t g) {q r : ℕ → R} {α β γ δ : R}
    (h1 : reduceAt m t (fun a => (∑ d ∈ range p, g a d) - 1) q α β)
    (h2 : reduceAt m t (fun a => (∑ d ∈ range p, ((p:R)*a+d)*g a d) - (p:R)*a) r γ δ) :
    fullF (p*m) ((p:R)*t) = (1+α)*fullF m t + β*fullM m t ∧
    fullM (p*m) ((p:R)*t) = γ*fullF m t + (p+δ)*fullM m t := by
  have hf := block_sum hp ht hp' hg (fun _ => 1)
  have hm := block_sum hp ht hp' hg (fun i => (i:R))
  simp only [one_mul] at hf
  simp only [Nat.cast_add,Nat.cast_mul] at hm
  have ha := sum_difference ht h1
  have hb := sum_difference ht h2
  simp only [sub_mul,one_mul,sum_sub_distrib] at ha hb
  constructor
  · rw [fullF,hf]
    unfold fullF at ha ⊢
    linear_combination ha
  · rw [fullM,hm]
    have he : (∑ i ∈ range (m+1), (p:R)*i*hyper m t i) = (p:R)*fullM m t := by
      simp only [fullM,mul_sum,mul_assoc]
    rw [he] at hb
    linear_combination hb
theorem sum_re (f : ℕ → Quad R) (n : ℕ) :
    (∑ i ∈ range n, f i).re = ∑ i ∈ range n, (f i).re := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,QuadraticAlgebra.re_add,ih]
variable [Fact p.Prime]
theorem realPlug_PG (m : ℕ) (G : ℕ → AperyTate.Family p) (i : ℕ) :
    realPlug m (PG G) i = (∑ d ∈ range p, realG m G i d)-1 := by
  rw [realPlug,reAt,plug_PG,QuadraticAlgebra.re_sub,sum_re]
  rfl
theorem realPlug_PH (m : ℕ) (G : ℕ → AperyTate.Family p) (i : ℕ) :
    realPlug m (PH G) i = (∑ d ∈ range p, ((p:ℚ_[p]⟦X⟧)*i+d)*realG m G i d) -
      (p:ℚ_[p]⟦X⟧)*i := by
  rw [realPlug,reAt,plug_PH,QuadraticAlgebra.re_sub,sum_re]
  simp [realG,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
theorem moment_transfer {G : ℕ → AperyTate.Family p} {α b γ δ : (Tri p).Lim}
    (h : Laws G) (hr : Reduction G α b γ δ) (m : ℕ) :
    fullF (p*m) ((p:ℚ_[p]⟦X⟧)*X) =
      (1+reAt m α)*fullF m X + ((m:ℚ_[p]⟦X⟧)+X)*reAt m b*fullM m X ∧
    fullM (p*m) ((p:ℚ_[p]⟦X⟧)*X) =
      reAt m γ*fullF m X + ((p:ℚ_[p]⟦X⟧)+reAt m δ)*fullM m X := by
  obtain ⟨⟨Q,hQ⟩,⟨T,hT⟩⟩ := hr
  have ha := reduce_of_difference hQ m
  have hb := reduce_of_difference hT m
  rw [reAt_beta,show realPlug m (PG G) = _ from funext (realPlug_PG m G)] at ha
  rw [show realPlug m (PH G) = _ from funext (realPlug_PH m G)] at hb
  exact real_moments (Fact.out : p.Prime).pos (ps_down_units constantCoeff_X)
    (ps_down_units (by rw [map_mul,constantCoeff_X,mul_zero])) (formal_laws m h) ha hb
end
end AperyBlock
end
section
namespace AperyBlock
open PowerSeries AperyTate AperyEdges AperyHyper
noncomputable section
abbrev Mat (R : Type*) := (R × R) × (R × R)
variable {R : Type*} [CommRing R]
def gauge (x t : R) := 5*x^2+10*t^2
def rawMatrix (p x t α b γ δ : R) : Mat R :=
  let Z := gauge x t
  ((10*p^2*(1+α)-p^2*Z*b, b),
   (100*p^3*(x+t)*γ+10*p^4*Z*α-10*p^3*Z*δ-p^4*Z^2*b, 10*p^2+10*p*δ+p^2*Z*b))
theorem matrix_equations (p x t α b γ δ f m F M : R)
    (hf : F = (1+α)*f + (x+t)*b*m) (hm : M = γ*f + (p+δ)*m) :
    let U := rawMatrix p x t α b γ δ
    let y := p^2 * (10*(x+t)*m + gauge x t*f)
    let Y := 10*(p*x+p*t)*M + gauge (p*x) (p*t)*F
    U.1.1*f + U.1.2*y = 10*p^2 * F ∧ U.2.1*f + U.2.2*y = 10*p^2 * Y := by
  have h : gauge (p*x) (p*t) = p^2 * gauge x t := by unfold gauge; ring
  dsimp only [rawMatrix]
  rw [hf,hm,h]
  constructor <;> ring
variable {p : ℕ} [Fact p.Prime]
def matAt (m : ℕ) (α b γ δ : (Tri p).Lim) : Mat (ℚ_[p]⟦X⟧) :=
  rawMatrix (p:ℚ_[p]⟦X⟧) m X (reAt m α) (reAt m b) (reAt m γ) (reAt m δ)
theorem matrix_transfer {G : ℕ → Family p} {α b γ δ : (Tri p).Lim}
    (h : Laws G) (hr : Reduction G α b γ δ) (m : ℕ) :
    let U := matAt m α b γ δ
    let c := dilate (p:ℚ_[p]⟦X⟧) (state (recip X) X m)
    let r := state (recip ((p:ℚ_[p]⟦X⟧)*X)) ((p:ℚ_[p]⟦X⟧)*X) (p*m)
    U.1.1*c.1 + U.1.2*c.2 = 10*(p:ℚ_[p]⟦X⟧)^2*r.1 ∧
    U.2.1*c.1 + U.2.2*c.2 = 10*(p:ℚ_[p]⟦X⟧)^2*r.2 := by
  obtain ⟨hf,hm⟩ := moment_transfer h hr m
  have he := matrix_equations (p:ℚ_[p]⟦X⟧) m X _ _ _ _ _ _ _ _ hf hm
  have hs (t : ℚ_[p]⟦X⟧) (i : ℕ) :
      state (recip t) t i = (fullF i t,10*((i:ℚ_[p]⟦X⟧)+t)*fullM i t +
        gauge (i:ℚ_[p]⟦X⟧) t * fullF i t) := rfl
  simp only [hs,dilate,Nat.cast_mul,matAt]
  exact he
end
end AperyBlock
end
section
namespace AperyFrames
noncomputable section
open AperyEdges AperyResidues
section
variable {R : Type*} [CommRing R]
def scaled (j : R) (X a d : Vec R) : Prop :=
  a.2 - j^2*(2*d.1 - 11*a.1) = 3*X.1 - 4*X.2 ∧
  d.2 - j^2*(11*d.1 + 2*a.1) = 4*X.1 + 3*X.2
def addScaled (j : R) (a v : Vec R) : Vec R := (a.1 + j^2*v.1, a.2 + j^2*v.2)
lemma scaled_pair {j : R} {X a d : Vec R} (h : scaled j X a d) (Y : Vec R) :
    pair (L j Y) d - pair (U j Y) a = b X * b Y - c X * c Y := by
  simp only [pair,L,U,b,c]
  linear_combination Y.2 * h.2 - Y.1 * h.1
def Relation (j : R) (X Y X' Y' v w : Vec R) : Prop :=
  ∃ a d a' d' : Vec R,
    scaled j X a d ∧ scaled j X' (addScaled j a' v) (addScaled j d' w) ∧
    pair (L j Y') d' = pair (L j Y) d ∧ pair (U j Y') a' = pair (U j Y) a
lemma of_relation {j : R} {X Y X' Y' v w : Vec R} (h : Relation j X Y X' Y' v w) :
    j^2 * (pair (L j Y') w - pair (U j Y') v) =
      (b X' * b Y' - c X' * c Y') - (b X * b Y - c X * c Y) := by
  obtain ⟨a,d,a',d',h₁,h₂,h₃,h₄⟩ := h
  rw [← scaled_pair h₂ Y', ← scaled_pair h₁ Y, ← h₃, ← h₄]
  simp only [pair,addScaled]
  ring
end
variable {p : ℕ} [Fact p.Prime]
abbrev Corr (p : ℕ) [Fact p.Prime] := ℤ_[p] → Vec ℤ_[p] → Vec ℤ_[p]
def state (D : Corr p) (h : ℤ_[p]) (X : Vec ℤ_[p]) : Vec ℤ_[p] :=
  plus (p*h) X (D h X)
def Smooth (D : Corr p) : Prop :=
  ∀ (h k : ℤ_[p]) (X : Vec ℤ_[p]), h-k ∣ (D h X).1 - (D k X).1 ∧
    h-k ∣ (D h X).2 - (D k X).2
def index (p j : ℕ) [Fact p.Prime] : ℤ_[p] := ((j / p : ℕ) : ℤ_[p])
lemma cast_scale {j : ℕ} (h : p ∣ j) : (p : ℤ_[p]) * index p j = j := by
  rw [index,← Nat.cast_mul,Nat.mul_div_cancel' h]
lemma state_reflect {j : ℕ} (hd : p ∣ j) (D : Corr p) (Y : Vec ℤ_[p]) :
    state D (-(index p j)) Y = minus (j : ℤ_[p]) Y (D (-(index p j)) Y) := by
  rw [state,mul_neg,cast_scale hd]
  simp only [minus, plus, Prod.mk.injEq]
  constructor <;> ring
lemma weighted {j k s : ℕ} (hj : p ∣ j) (hk : p ∣ k) (hs : p^s ∣ j+k)
    {x y : ℤ_[p]} (h : index p k - -index p j ∣ x-y) :
    PadicInt.toZModPow s ((k : ℤ_[p])*x) = -PadicInt.toZModPow s ((j : ℤ_[p])*y) := by
  have hz : PadicInt.toZModPow s ((j : ℤ_[p]) + (k : ℤ_[p])) = 0 := by
    rw [← Nat.cast_add,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hs
  obtain ⟨t,ht⟩ := h
  have e : (k : ℤ_[p])*x + (j : ℤ_[p])*y = ((j : ℤ_[p])+(k : ℤ_[p]))*(index p k*t+y) := by
    have a : (k : ℤ_[p])*(x-y) = ((j:ℤ_[p])+(k:ℤ_[p]))*index p k*t := by
      rw [ht]
      linear_combination index p k * t * cast_scale hj - index p j * t * cast_scale hk
    linear_combination a
  rw [← add_eq_zero_iff_eq_neg,← map_add,e,map_mul,hz,zero_mul]
lemma reduce_state {j k s : ℕ} (hj : p ∣ j) (hk : p ∣ k) (hs : p^s ∣ j+k)
    {D : Corr p} (hd : Smooth D) (Y : Vec ℤ_[p]) :
    proj s (state D (-index p j) Y) = proj s (state D (index p k) Y) := by
  obtain ⟨h₁,h₂⟩ := hd (index p k) (-index p j) Y
  have hz : (k : ZMod (p^s)) = -(j : ZMod (p^s)) := by
    rw [← add_eq_zero_iff_eq_neg,add_comm,← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hs
  have hh := weighted hj hk hs h₁
  have hg := weighted hj hk hs h₂
  rw [state_reflect hj,state,cast_scale hk]
  simp only [proj,plus,minus,Prod.mk.injEq,map_add,map_sub,map_pow,map_mul,map_natCast,hz] at *
  constructor
  · linear_combination - (j : ZMod (p^s))^2 * hh
  · linear_combination - (j : ZMod (p^s))^2 * hg
structure Frame (p : ℕ) [Fact p.Prime] where
  D : Corr p
  v : ℕ → Vec ℤ_[p]
  smooth : Smooth D
  interp : ∀ j : ℕ, 0 < j → p ∣ j →
    pt ℤ_[p] j = state D (index p j) (pt ℤ_[p] (j/p))
  ortho : ∀ h : ℤ_[p], ∀ X Y, dot (state D h X) (state D (-h) Y) = dot X Y
  start : (v 0).2 = 0
  stop : ∀ j : ℕ, 0 < j → p ∣ j → (j : ℤ_[p]) ∣ (shear 1 (v (j-1))).2
  unit : ∀ j : ℕ, 0 < j → ¬ p ∣ j →
    Tangent (j : ℤ_[p]) (pt ℤ_[p] j) (shear 1 (v (j-1))) (v j)
  block : ∀ j : ℕ, 0 < j → p ∣ j → ∀ Y,
    Relation (j : ℤ_[p]) (pt ℤ_[p] (j/p)) Y (pt ℤ_[p] j) (state D (-index p j) Y)
      (shear 1 (v (j-1))) (v j)
lemma of_frame_edge (F : Frame p) {j k s : ℕ}
    (hj : 0 < j) (hk : 0 < k) (dj : p ∣ j) (dk : p ∣ k) (hs : p^s ∣ j+k) :
    ReflectedEdge p s j k (shear 1 (proj s (F.v (j-1)))) (proj s (F.v j)) := by
  let X := pt ℤ_[p] (j/p)
  let Y := pt ℤ_[p] (k/p)
  have h₁ := F.interp j hj dj
  have h₂ := F.interp k hk dk
  have he := reduce_state dj dk hs F.smooth Y
  have hi := F.ortho (index p j) X Y
  have ht := of_relation (F.block j hj dj Y)
  have ha := F.smooth (index p k) (-index p j) Y
  rw [← h₂,proj_pt,state_reflect dj] at he
  rw [← h₁,state_reflect dj] at hi
  rw [state_reflect dj] at ht
  rw [state,cast_scale dj] at h₁
  rw [state,cast_scale dk] at h₂
  exact ⟨F.D (index p j) X, F.D (-index p j) Y, F.D (index p k) Y,
    shear 1 (F.v (j-1)), F.v j, h₁, h₂, he, weighted dj dk hs ha.1,
    weighted dj dk hs ha.2, proj_shear _ _, rfl, hi, ht⟩
lemma tangent_proj {j s : ℕ} {X a d : Vec ℤ_[p]} (h : Tangent (j : ℤ_[p]) X a d) :
    Tangent (j : ZMod (p^s)) (proj s X) (proj s a) (proj s d) := by
  have h₁ := congrArg (PadicInt.toZModPow s) h.1
  have h₂ := congrArg (PadicInt.toZModPow s) h.2
  simp only [map_mul,map_sub,map_add,map_pow,map_natCast,map_ofNat] at h₁ h₂
  exact ⟨h₁,h₂⟩
theorem frame_trajectory (F : Frame p) {N s : ℕ} (hN : 0 < N) (hd : p ∣ N)
    (hs : p^s ∣ N) : Trajectory p N s (fun i => proj s (F.v i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [proj,F.start]
  · rw [← proj_shear]
    obtain ⟨t,ht⟩ := F.stop N hN hd
    change PadicInt.toZModPow s _ = 0
    rw [ht,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hs,zero_mul]
  · intro j hj _ hu
    have he := tangent_proj (s:=s) (F.unit j hj hu)
    rwa [proj_pt,proj_shear] at he
  · intro j hj hj' dj
    exact of_frame_edge F hj (by omega) dj (Nat.dvd_sub hd dj)
      (by rw [Nat.add_sub_of_le hj'.le]; exact hs)
def Frames : Prop := ∀ p : ℕ, ∀ hp : p.Prime, 7 ≤ p → @Nonempty (@Frame p ⟨hp⟩)
omit [Fact p.Prime] in
theorem curves_of_frames (h : Frames) : Curves := by
  intro q hp h7 N hN hd
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨F⟩ := h q hp h7
  exact ⟨_,frame_trajectory F hN hd pow_padicValNat_dvd⟩
end
end AperyFrames
end
section
namespace AperyFrames
noncomputable section
open AperyTate AperyBlock AperyResidues AperyEdges
variable {R : Type*} [CommRing R]
def mulV (A : Mat R) (X : Vec R) : Vec R :=
  (A.1.1*X.1 + A.1.2*X.2, A.2.1*X.1 + A.2.2*X.2)
def eyeM (R : Type*) [CommRing R] : Mat R := ((1,0),(0,1))
@[simp] theorem eyeM_mulV (X : Vec R) : mulV (eyeM R) X = X := by
  simp [eyeM,mulV]
variable {p : ℕ} [Fact p.Prime]
def evalM (h : ℤ_[p]) (A : Mat (Series p)) : Mat ℤ_[p] :=
  ((ev h A.1.1, ev h A.1.2), (ev h A.2.1, ev h A.2.2))
def corrM (D : Mat (Series p)) : Corr p := fun h X => mulV (evalM h D) X
def Near (A : Mat (Series p)) : Prop :=
  (p:Series p)^3 ∣ A.1.1 - 1 ∧ (p:Series p) ∣ A.1.2 ∧
  (p:Series p)^5 ∣ A.2.1 ∧ (p:Series p)^3 ∣ A.2.2 - 1
def Fits (A : Mat (Series p)) : Prop :=
  ∀ h : ℕ, 0 < h → mulV (evalM (h:ℤ_[p]) A) (U ((p:ℤ_[p])*h) (pt ℤ_[p] h)) =
    U ((p:ℤ_[p])*h) (pt ℤ_[p] (p*h))
structure Conjugates (A D : Mat (Series p)) : Prop where
  smooth : Smooth (corrM D)
  interp : ∀ j : ℕ, 0 < j → p ∣ j →
    pt ℤ_[p] j = state (corrM D) (index p j) (pt ℤ_[p] (j/p))
  acts : ∀ (h : ℤ_[p]) (X : Vec ℤ_[p]),
    mulV (evalM h A) (U ((p:ℤ_[p])*h) X) =
      U ((p:ℤ_[p])*h) (state (corrM D) h X)
  origin : evalM (0 : ℤ_[p]) A = eyeM ℤ_[p]
theorem ev_X (h : ℤ_[p]) : ev h (base p).varX = h := by
  rw [ev,RingHom.comp_apply,System.subst_X,read_embed]
theorem ev_dvd (x y : ℤ_[p]) (f : Series p) : x-y ∣ ev x f - ev y f := by
  by_cases he : x-y = 0
  · rw [sub_eq_zero.mp he,sub_self,sub_self]
  let r := (x-y).valuation
  have hp : PadicInt.toZModPow r x = PadicInt.toZModPow r y := by
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton]
    exact ⟨(PadicInt.unitCoeff he : ℤ_[p]),by rw [mul_comm]; exact PadicInt.unitCoeff_spec he⟩
  have hd : (p:ℤ_[p])^r ∣ ev x f - ev y f := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      map_sub,ev_eq hp,sub_self]
  have hr : x-y ∣ (p:ℤ_[p])^r := by
    refine ⟨((PadicInt.unitCoeff he)⁻¹ : ℤ_[p]ˣ),?_⟩
    calc
      _ = ((PadicInt.unitCoeff he : ℤ_[p]) * (p:ℤ_[p])^r) *
          ((PadicInt.unitCoeff he)⁻¹ : ℤ_[p]ˣ) := by
            rw [mul_right_comm]
            simp
      _ = _ := by rw [← PadicInt.unitCoeff_spec he]
  exact dvd_trans hr hd
theorem smooth_corr (D : Mat (Series p)) : Smooth (corrM D) := by
  intro h k X
  simp only [corrM,mulV,evalM]
  constructor
  · rw [show ev h D.1.1*X.1 + ev h D.1.2*X.2 - (ev k D.1.1*X.1 + ev k D.1.2*X.2) =
      (ev h D.1.1-ev k D.1.1)*X.1 + (ev h D.1.2-ev k D.1.2)*X.2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left (ev_dvd h k _) _) (dvd_mul_of_dvd_left (ev_dvd h k _) _)
  · rw [show ev h D.2.1*X.1 + ev h D.2.2*X.2 - (ev k D.2.1*X.1 + ev k D.2.2*X.2) =
      (ev h D.2.1-ev k D.2.1)*X.1 + (ev h D.2.2-ev k D.2.2)*X.2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left (ev_dvd h k _) _) (dvd_mul_of_dvd_left (ev_dvd h k _) _)
end
end AperyFrames
end
section
namespace AperyFrames
noncomputable section
open AperyTate AperyBlock AperyResidues AperyEdges AperyInput EulerApery
variable {p : ℕ} [Fact p.Prime]
def J (p : ℕ) : Series p := (p : Series p)*(base p).varX
theorem ev_J (h : ℤ_[p]) : ev h (J p) = (p:ℤ_[p])*h := by rw [J,map_mul,map_natCast,ev_X]
private theorem row_factor (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (k : ℕ) (x y : Series p) (hx : (p:Series p)^k ∣ x)
    (hy : (p:Series p)^k ∣ (p:Series p)^2*y)
    (hr : ∀ h : ℕ, 0 < h → ((p:ℤ_[p])*h)^k ∣
      ev (h:ℤ_[p]) x * (pt ℤ_[p] h).1 +
      ev (h:ℤ_[p]) y * (U ((p:ℤ_[p])*h) (pt ℤ_[p] h)).2) :
    ∃ f g : Series p, x+11*(J p)^2*y = (J p)^k*f ∧
      2*(J p)^2*y = (J p)^k*g := by
  have hd : (p:Series p)^k ∣ (J p)^2*y := by
    rw [J,mul_pow,mul_right_comm]
    exact dvd_mul_of_dvd_left hy _
  let f := x+11*(J p)^2*y
  let g := 2*(J p)^2*y
  have hf : (p:Series p)^k ∣ f := by
    unfold f
    rw [mul_assoc]
    exact dvd_add hx (dvd_mul_of_dvd_right hd _)
  have hg : (p:Series p)^k ∣ g := by
    unfold g
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hd _
  have ht (h : ℕ) (hh : 0 < h) :
      (p:ℤ_[p])^k * (h:ℤ_[p])^k ∣ testRow f g h := by
    have he := hr h hh
    rw [mul_pow] at he
    convert he using 1
    simp only [testRow,f,g,ev_J,map_add,map_mul,map_pow,map_ofNat,U]
    ring
  obtain ⟨h1,h2⟩ := scaled_div_of_seed hb hc hp f g k k hf hg ht
  rw [← mul_pow] at h1 h2
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  exact ⟨u,v,hu,hv⟩
private theorem rows (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (A : Mat (Series p)) (ha : Near A) (hf : Fits A) :
    ∃ f g r s : Series p,
      A.1.1-1 + 11*(J p)^2*A.1.2 = (J p)^3*f ∧
      2*(J p)^2*A.1.2 = (J p)^3*g ∧
      A.2.1 + 11*(J p)^2*(A.2.2-1) = (J p)^5*r ∧
      2*(J p)^2*(A.2.2-1) = (J p)^5*s := by
  obtain ⟨h11,h12,h21,h22⟩ := ha
  have ha1 : (p:Series p)^3 ∣ (p:Series p)^2*A.1.2 := by
    rw [pow_succ _ 2]
    exact mul_dvd_mul_left _ h12
  have ha2 : (p:Series p)^5 ∣ (p:Series p)^2*(A.2.2-1) := by
    rw [show 5 = 2+3 by decide,pow_add]
    exact mul_dvd_mul_left _ h22
  obtain ⟨f,g,hf1,hg1⟩ := row_factor hb hc hp 3 (A.1.1-1) A.1.2 h11 ha1 (by
    intro h hh
    have hd := (pt_cubic_of_seed hb hc hp h hh).1
    have hact := congrArg Prod.fst (hf h hh)
    simp only [mulV,evalM,U] at hact
    convert hd using 1
    rw [map_sub,map_one]
    simp only [U]
    linear_combination hact)
  obtain ⟨r,s,hr,hs⟩ := row_factor hb hc hp 5 A.2.1 (A.2.2-1) h21 ha2 (by
    intro h hh
    obtain ⟨hd1,hd2⟩ := pt_cubic_of_seed hb hc hp h hh
    have hact := congrArg Prod.snd (hf h hh)
    simp only [mulV,evalM,U] at hact
    have hd := dvd_add (dvd_mul_of_dvd_right hd1 (11:ℤ_[p]))
      (dvd_mul_of_dvd_right hd2 (2:ℤ_[p]))
    rw [show 5=2+3 by decide,pow_add]
    convert mul_dvd_mul_left (((p:ℤ_[p])*h)^2) hd using 1
    rw [map_sub,map_one]
    simp only [U]
    linear_combination hact)
  exact ⟨f,g,r,s,hf1,hg1,hr,hs⟩
private theorem unit_two (hp : 7 ≤ p) : IsUnit (2 : Series p) := by
  have hu : IsUnit ((2:ℕ):ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hv := hu.map (((base p).const).comp (embed p))
  rw [map_natCast,Nat.cast_ofNat] at hv
  exact hv
omit [Fact p.Prime] in
def RowEquations (A D : Mat (Series p)) : Prop :=
  A.1.1-1 + 11*(J p)^2*A.1.2 = (J p)^3*D.1.1 ∧
  2*(J p)^2*A.1.2 = (J p)^3*D.1.2 ∧
  A.2.1 + 11*(J p)^2*(A.2.2-1) = (J p)^5*(11*D.1.1 + 2*D.2.1) ∧
  2*(J p)^2*(A.2.2-1) = (J p)^5*(11*D.1.2 + 2*D.2.2)
theorem rowEquations_of_seed (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (A : Mat (Series p)) (ha : Near A) (hf : Fits A) :
    ∃ D : Mat (Series p), RowEquations A D := by
  obtain ⟨f,g,r,s,h1,h2,h3,h4⟩ := rows hb hc hp A ha hf
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp (unit_two hp)
  refine ⟨((f,g),((r-11*f)*z,(s-11*g)*z)),h1,h2,?_,?_⟩
  · change _ = (J p)^5*(11*f+2*((r-11*f)*z))
    rw [h3]
    linear_combination (J p)^5*(r-11*f)*hz
  · change _ = (J p)^5*(11*g+2*((s-11*g)*z))
    rw [h4]
    linear_combination (J p)^5*(s-11*g)*hz
theorem RowEquations.acts {A D : Mat (Series p)} (h : RowEquations A D)
    (x : ℤ_[p]) (X : Vec ℤ_[p]) :
    mulV (evalM x A) (U ((p:ℤ_[p])*x) X) =
      U ((p:ℤ_[p])*x) (state (corrM D) x X) := by
  have h1 := congrArg (ev x) h.1
  have h2 := congrArg (ev x) h.2.1
  have h3 := congrArg (ev x) h.2.2.1
  have h4 := congrArg (ev x) h.2.2.2
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,ev_J] at h1 h2 h3 h4
  simp only [mulV,evalM,U,state,plus,corrM,Prod.mk.injEq]
  constructor
  · linear_combination X.1*h1 + X.2*h2
  · linear_combination X.1*h3 + X.2*h4
theorem J_cancel (k : ℕ) {f g : Series p} (h : (J p)^k*f = (J p)^k*g) : f = g := by
  apply sub_eq_zero.mp
  apply AperyTate.test
  intro n
  have hp0 : (p:ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he := congrArg (ev ((p:ℤ_[p])^n)) h
  rw [map_mul,map_mul,map_pow,ev_J] at he
  rw [map_sub,sub_eq_zero]
  exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero hp0 (pow_ne_zero _ hp0))) he
private theorem second_zero (k : ℕ) (hk : 2 < k) {f g : Series p}
    (h : 2*(J p)^2*f = (J p)^k*g) : ev (0 : ℤ_[p]) f = 0 := by
  have he : 2*f = (J p)^(k-2)*g := by
    apply J_cancel 2
    rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hk.le,mul_comm _ 2,h]
  have hh := congrArg (ev (0 : ℤ_[p])) he
  rw [map_mul,map_ofNat,map_mul,map_pow,ev_J,mul_zero,zero_pow (by omega),zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
theorem RowEquations.origin {A D : Mat (Series p)} (h : RowEquations A D) :
    evalM (0 : ℤ_[p]) A = eyeM ℤ_[p] := by
  have h1 := congrArg (ev (0 : ℤ_[p])) h.1
  have h2 := second_zero 3 (by decide) h.2.1
  have h3 := congrArg (ev (0 : ℤ_[p])) h.2.2.1
  have h4 := second_zero 5 (by decide) h.2.2.2
  simp [ev_J,sub_eq_zero] at h1 h3 h4
  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
theorem U_inj {j : ℤ_[p]} (hj : j ≠ 0) : Function.Injective (U j) := by
  intro X Y he
  have hf := congrArg Prod.fst he
  change X.1 = Y.1 at hf
  have hs : j^2 * (11*X.1+2*X.2) = j^2 * (11*Y.1+2*Y.2) :=
    congrArg Prod.snd he
  have hv := mul_left_cancel₀ (pow_ne_zero _ hj) hs
  rw [hf] at hv
  exact Prod.ext hf (mul_left_cancel₀ (by norm_num : (2:ℤ_[p]) ≠ 0) (add_left_cancel hv))
theorem RowEquations.interp {A D : Mat (Series p)} (hr : RowEquations A D) (hf : Fits A)
    (j : ℕ) (hj : 0 < j) (hd : p ∣ j) :
    pt ℤ_[p] j = state (corrM D) (index p j) (pt ℤ_[p] (j/p)) := by
  have hp : p.Prime := Fact.out
  have hh : 0 < j / p := Nat.div_pos (Nat.le_of_dvd hj hd) hp.pos
  have hu := hf (j/p) hh
  rw [Nat.mul_div_cancel' hd,hr.acts] at hu
  exact U_inj (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
    (Nat.cast_ne_zero.mpr hh.ne')) hu.symm
theorem conjugates_of_seed (hb : Seed A208675) (hc : Seed second) (hp : 7 ≤ p)
    (A : Mat (Series p)) (ha : Near A) (hf : Fits A) :
    ∃ D : Mat (Series p), Conjugates A D := by
  obtain ⟨D,hD⟩ := rowEquations_of_seed hb hc hp A ha hf
  exact ⟨D,smooth_corr D,hD.interp hf,hD.acts,hD.origin⟩
end
end AperyFrames
end
section
namespace AperyFrames
open AperyBlock AperyTate EulerApery
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem conjugates (hp : 7 ≤ p) (A : Mat (Series p)) (ha : Near A) (hf : Fits A) :
    ∃ D : Mat (Series p), Conjugates A D :=
  conjugates_of_seed seed726 seed728 hp A ha hf
end
end AperyFrames
end
section
namespace AperyFrames
noncomputable section
open AperyBlock AperyEdges
variable {R S : Type*} [CommRing R] [CommRing S]
def mm (A B : Mat R) : Mat R := (
  (A.1.1*B.1.1 + A.1.2*B.2.1, A.1.1*B.1.2 + A.1.2*B.2.2),
  (A.2.1*B.1.1 + A.2.2*B.2.1, A.2.1*B.1.2 + A.2.2*B.2.2))
def mapM (f : R →+* S) (A : Mat R) : Mat S :=
  ((f A.1.1,f A.1.2),(f A.2.1,f A.2.2))
def mapV (f : R →+* S) (v : Vec R) := (f v.1, f v.2)
def sh (c : R) : Mat R := ((1,0),(-5*c,1))
def detM (A : Mat R) := A.1.1*A.2.2 - A.1.2*A.2.1
theorem mm_assoc (A B D : Mat R) : mm (mm A B) D = mm A (mm B D) := by
  simp only [mm,Prod.mk.injEq]; constructor <;> constructor <;> ring
theorem mmV (A B : Mat R) (v : Vec R) : mulV (mm A B) v = mulV A (mulV B v) := by
  simp only [mm,mulV,Prod.mk.injEq]; constructor <;> ring
theorem mulV_sh (c : R) (v : Vec R) : mulV (sh c) v = shear c v := by
  simp [mulV,sh,shear]; ring
theorem shear_undo (c : R) (v : Vec R) : shear (-c) (shear c v) = v := by
  simp [shear]
theorem mulV_smul (a : R) (A : Mat R) (v : Vec R) :
    mulV A (a • v) = a • mulV A v := by
  simp only [mulV,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.mk.injEq]
  constructor <;> ring
theorem smul_mulV (a : R) (A : Mat R) (v : Vec R) :
    mulV (a • A) v = a • mulV A v := by
  simp only [mulV,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.mk.injEq]
  constructor <;> ring
theorem det_mm (A B : Mat R) : detM (mm A B) = detM A * detM B := by
  simp only [mm,detM]; ring
theorem det_sh (c : R) : detM (sh c) = 1 := by simp [detM,sh]
theorem det_smul (c : R) (A : Mat R) : detM (c • A) = c^2*detM A := by
  simp only [detM,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
theorem map_mm (f : R →+* S) (A B : Mat R) : mapM f (mm A B) = mm (mapM f A) (mapM f B) := by
  simp only [mapM,mm,map_add,map_mul]
theorem map_mulV (f : R →+* S) (A : Mat R) (v : Vec R) :
    mapV f (mulV A v) = mulV (mapM f A) (mapV f v) := by
  simp only [mapV,mapM,mulV,map_add,map_mul]
theorem map_sh (f : R →+* S) (c : R) : mapM f (sh c) = sh (f c) := by
  simp only [sh,mapM,map_one,map_zero,map_mul,map_neg,map_ofNat]
theorem map_smul (f : R →+* S) (c : R) (A : Mat R) : mapM f (c • A) = (f c) • mapM f A := by
  simp only [mapM,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul]
theorem map_det (f : R →+* S) (A : Mat R) : f (detM A) = detM (mapM f A) := by
  simp only [mapM,detM,map_mul,map_sub]
section
open AperyHyper
def numT (j t : R) : Mat R := ((j^2*diag j t, j^4),
  (diag j t ^ 2 + AperyHyper.plus j t * AperyHyper.minus j t, j^2*diag j t))
def denT (j t : R) : R := j^2*AperyHyper.plus j t
theorem rawT {j t : R} {l r : Vec R} (h : Raw j t l r) :
    mulV (numT j t) l = denT j t • r := by
  apply Prod.ext <;> simp only [mulV,numT,denT,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination j^2*h.1
  · linear_combination diag j t*h.1 - AperyHyper.plus j t*h.2
theorem map_numT (f : R →+* S) (j t : R) : mapM f (numT j t) = numT (f j) (f t) := by
  simp only [numT,mapM,diag,AperyHyper.plus,AperyHyper.minus,map_add,map_sub,map_mul,map_ofNat,map_pow]
theorem map_denT (f : R →+* S) (j t : R) : f (denT j t) = denT (f j) (f t) := by
  simp only [denT,AperyHyper.plus,map_add,map_mul,map_ofNat,map_pow]
def seg (b t : R) : ℕ → Mat R
  | 0 => sh 1
  | i+1 => mm (sh 1) (mm (numT (b+(i+1:ℕ)) t) (seg b t i))
def denSeg (b t : R) : ℕ → R
  | 0 => 1
  | i+1 => denT (b+(i+1:ℕ)) t * denSeg b t i
theorem map_seg (f : R →+* S) (b t : R) (k : ℕ) : mapM f (seg b t k) = seg (f b) (f t) k := by
  induction k with
  | zero => rw [seg,seg,map_sh,map_one]
  | succ k ih => rw [seg,seg,map_mm,map_sh,map_one,map_mm,map_numT,map_add,map_natCast,ih]
theorem map_denSeg (f : R →+* S) (b t : R) (k : ℕ) : f (denSeg b t k) = denSeg (f b) (f t) k := by
  induction k with
  | zero => rw [denSeg,denSeg,map_one]
  | succ k ih => rw [denSeg,denSeg,map_mul,map_denT,map_add,map_natCast,ih]
def Link (p : ℕ) (x t : R) (A B : Mat R) : Prop :=
  denSeg ((p:R)*(x-1)) t (p-1) • mm A (numT (p*x) t) =
    mm (numT (p*x) t) (mm (seg ((p:R)*(x-1)) t (p-1)) (mm B (sh (-(p:R)^2))))
theorem Link.map {p : ℕ} {x t : R} {A B : Mat R} (h : Link p x t A B) (f : R →+* S) :
    Link p (f x) (f t) (mapM f A) (mapM f B) := by
  have he := congrArg (mapM f) h
  simp only [map_smul,map_denSeg,map_mul,map_natCast,map_sub,map_one,map_mm,
    map_numT,map_seg,map_sh,map_neg,map_pow] at he
  exact he
end
end
end AperyFrames
end
section
namespace AperyFrames.Reflection
noncomputable section
open AperyBlock AperyEdges AperyTate AperyResidues
variable {R S : Type*} [CommRing R] [CommRing S]
theorem numT_L (j : R) (X : Vec R) :
    mulV (numT j 0) (L j X) = denT j 0 • U j X := by
  apply rawT
  simp only [AperyHyper.Raw,AperyHyper.diag,AperyHyper.plus,AperyHyper.minus,L,U]
  constructor <;> ring
theorem numT_zero (j : R) :
    numT j 0 = ((11*j^6,j^4),(125*j^8,11*j^6)) := by
  simp only [numT,AperyHyper.diag,AperyHyper.plus,AperyHyper.minus,Prod.mk.injEq]
  exact ⟨⟨by ring,trivial⟩,by ring,by ring⟩
theorem denT_zero (j : R) : denT j 0 = 2*j^6 := by
  simp only [denT,AperyHyper.plus]
  ring
theorem numT_pair (j : R) (X Y : Vec R) :
    pair (mulV (numT j 0) X) Y = pair X (mulV (numT (-j) 0) Y) := by
  simp only [pair,mulV,numT_zero]
  ring
theorem seg_first (b : R) (k : ℕ) : seg b 0 (k+1) =
    mm (seg (b+1) 0 k) (mm (numT (b+1) 0) (sh 1)) := by
  induction k with
  | zero => simp [seg]
  | succ k ih =>
    rw [seg,ih,seg,mm_assoc,mm_assoc]
    rw [Nat.cast_succ (k+1),show b+(((k+1:ℕ):R)+1)=b+1+((k+1:ℕ):R) by ring]
theorem den_first (b : R) (k : ℕ) : denSeg b 0 (k+1) =
    denSeg (b+1) 0 k * denT (b+1) 0 := by
  induction k with
  | zero => simp [denSeg]
  | succ k ih =>
    rw [denSeg,ih,denSeg,mul_assoc]
    rw [Nat.cast_succ (k+1),show b+(((k+1:ℕ):R)+1)=b+1+((k+1:ℕ):R) by ring]
theorem seg_pair (b : R) (k : ℕ) (X Y : Vec R) :
    pair (mulV (seg b 0 k) X) Y = pair X (mulV (seg (-(b+(k:R)+1)) 0 k) Y) := by
  induction k generalizing Y with
  | zero => rw [seg,seg,mulV_sh,mulV_sh,shear_pair]
  | succ k ih =>
    rw [seg,mmV,mulV_sh,shear_pair,mmV,numT_pair,ih,seg_first,mmV,mmV,mulV_sh]
    rw [show -(b+((k+1:ℕ):R)+1)+1 = -(b+((k+1:ℕ):R)) by ring,
      Nat.cast_succ,← add_assoc]
theorem den_rev (b : R) (k : ℕ) :
    denSeg b 0 k = denSeg (-(b+(k:R)+1)) 0 k := by
  induction k with
  | zero => rw [denSeg,denSeg]
  | succ k ih =>
    rw [denSeg,ih,den_first,mul_comm]
    rw [show -(b+((k+1:ℕ):R)+1)+1 = -(b+((k+1:ℕ):R)) by ring,
      Nat.cast_succ,← add_assoc,denT_zero,denT_zero]
    ring
theorem pair_smul_l (a : R) (X Y : Vec R) : pair (a • X) Y = a*pair X Y := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
theorem pair_smul_r (a : R) (X Y : Vec R) : pair X (a • Y) = a*pair X Y := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
variable [IsDomain R] [CharZero R]
theorem numT_inj {j : R} (hj : j ≠ 0) : Function.Injective (mulV (numT j 0)) := by
  intro X Y h
  simp only [numT_zero,mulV,Prod.mk.injEq] at h
  have hn : (4:R)*j^12 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hj)
  apply Prod.ext <;> apply mul_left_cancel₀ hn
  · linear_combination j^4*h.2 - 11*j^6*h.1
  · linear_combination 125*j^8*h.1 - 11*j^6*h.2
theorem denSeg_nat (b k : ℕ) : denSeg (b:R) 0 k ≠ 0 := by
  induction k with
  | zero => rw [denSeg]; exact one_ne_zero
  | succ k ih =>
    rw [denSeg,denT_zero,← Nat.cast_add]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))) ih
end
end AperyFrames.Reflection
end
section
namespace AperyFrames.Reflection
noncomputable section
open AperyBlock AperyEdges AperyTate AperyResidues
variable {R S : Type*} [CommRing R] [CommRing S]
def cof (j : R) (v : Vec R) := (v.2+11*j^2*v.1, 2*j^2*v.1)
def vl (j : R) (D : Mat R) (v : Vec R) : Vec R :=
  (2:R) • v + j • L j (mulV D (cof j v))
theorem L_cof (j : R) (v : Vec R) :
    L j (cof j v) = (2*j^2) • v := by
  apply Prod.ext <;> simp only [L,cof,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
theorem vl_smul (j a : R) (D : Mat R) (v : Vec R) :
    vl j D (a • v) = a • vl j D v := by
  apply Prod.ext <;> simp only [vl,L,cof,mulV,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring
theorem vl_zero (D : Mat R) (v : Vec R) : vl 0 D v = (2:R) • v := by simp [vl]
theorem map_vl (f : R →+* S) (j : R) (D : Mat R) (v : Vec R) :
    mapV f (vl j D v) = vl (f j) (mapM f D) (mapV f v) := by
  apply Prod.ext <;> simp only [mapV,mapM,vl,L,cof,mulV,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul,map_add,map_mul,map_sub,map_pow,map_ofNat]
theorem map_sv (f : R →+* S) (a : R) (v : Vec R) :
    mapV f (a • v) = (f a) • mapV f v := by
  apply Prod.ext <;> simp only [mapV,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul]
def step (p : ℕ) (h : R) (A D : Mat R) (v : Vec R) : Prop :=
    denSeg ((p:R)*(h-1)) 0 (p-1) • vl ((p:R)*h) D (mulV (sh ((p:R)^2)) v) =
    (2:R) • mulV (seg ((p:R)*(h-1)) 0 (p-1)) (mulV A v)
variable {p : ℕ} [Fact p.Prime]
theorem vl_L (D : Mat (Series p)) (h : ℤ_[p]) (X : Vec ℤ_[p]) :
    vl (p*h) (evalM h D) (L (p*h) X) = (2:ℤ_[p]) • L (p*h) (state (corrM D) h X) := by
  apply Prod.ext <;> simp only [vl,L,cof,mulV,state,plus,corrM,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring
theorem injective_smul {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0) :
    Function.Injective (fun v : Vec R => a • v) := by
  intro v w h
  exact Prod.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))
    (mul_left_cancel₀ ha (congrArg Prod.snd h))
variable {A D : Mat (Series p)}
theorem vl_T (hc : Conjugates A D) {h : ℤ_[p]} (hh : h ≠ 0) (v : Vec ℤ_[p]) :
    mulV (numT (p*h) 0) (vl (p*h) (evalM h D) v) =
    (2:ℤ_[p]) • mulV (evalM h A) (mulV (numT (p*h) 0) v) := by
  have hj := mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hh
  have aux (X : Vec ℤ_[p]) :
      mulV (numT (p*h) 0) (vl (p*h) (evalM h D) (L (p*h) X)) =
      (2:ℤ_[p]) • mulV (evalM h A) (mulV (numT (p*h) 0) (L (p*h) X)) := by
    rw [vl_L,mulV_smul,numT_L,numT_L,mulV_smul,hc.acts]
  have he := aux (cof (p*h) v)
  rw [L_cof,vl_smul,mulV_smul,mulV_smul,mulV_smul,smul_comm (2:ℤ_[p])] at he
  exact injective_smul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj)) he
theorem forward (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (hc : Conjugates A D) {h : ℤ_[p]} (hh : h ≠ 0) (v : Vec ℤ_[p]) :
    step p h (evalM (h-1) A) (evalM h D) v := by
  have hj := mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hh
  have he := congrArg (fun M => mulV M (shear ((p:ℤ_[p])^2) v)) (ht h)
  simp only [smul_mulV,mmV,mulV_sh,shear_undo] at he
  unfold step
  apply numT_inj hj
  rw [mulV_smul,mulV_smul,vl_T hc hh,mulV_sh,smul_comm _ (2:ℤ_[p]),he]
theorem evalM_red {x y : ℤ_[p]} {n : ℕ}
    (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) (B : Mat (Series p)) :
    mapM (PadicInt.toZModPow n) (evalM x B) = mapM (PadicInt.toZModPow n) (evalM y B) := by
  simp only [mapM,evalM,ev_eq h]
theorem ext_red {X Y : Vec ℤ_[p]} (h : ∀ k, mapV (PadicInt.toZModPow k) X =
    mapV (PadicInt.toZModPow k) Y) : X = Y := by
  exact Prod.ext (PadicInt.ext_of_toZModPow.mp fun k => congrArg Prod.fst (h k))
    (PadicInt.ext_of_toZModPow.mp fun k => congrArg Prod.snd (h k))
theorem segment_left (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (hc : Conjugates A D) (h : ℤ_[p]) (v : Vec ℤ_[p]) :
    denSeg ((p:ℤ_[p])*(h-1)) 0 (p-1) • vl (p*h) (evalM h D) (shear ((p:ℤ_[p])^2) v) =
    (2:ℤ_[p]) • mulV (seg ((p:ℤ_[p])*(h-1)) 0 (p-1)) (mulV (evalM (h-1) A) v) := by
  rw [← mulV_sh]
  by_cases hh : h = 0
  · subst h
    apply ext_red
    intro k
    let x := (p:ℤ_[p])^k
    have hx : x ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have he : PadicInt.toZModPow k x = PadicInt.toZModPow k 0 := by
      rw [map_zero,show x=(p:ℤ_[p])^k from rfl,map_pow,map_natCast,← Nat.cast_pow]
      exact ZMod.natCast_self _
    have he' : PadicInt.toZModPow k (x-1) = PadicInt.toZModPow k (0-1) := by
      rw [map_sub,map_sub,he]
    have hv := congrArg (mapV (PadicInt.toZModPow k)) (forward ht hc hx v)
    simp only [map_sv,map_denSeg,map_mul,map_vl,map_mulV,map_seg,evalM_red he,evalM_red he',
      he,he'] at hv ⊢
    exact hv
  · exact forward ht hc hh v
end
end AperyFrames.Reflection
end
section
namespace AperyFrames.Reflection
noncomputable section
open AperyBlock AperyEdges AperyTate AperyResidues
variable {R S : Type*} [CommRing R] [CommRing S]
variable {p : ℕ} [Fact p.Prime]
variable {A D : Mat (Series p)}
def AtRight (A D : Mat (Series p)) (h : ℤ_[p]) (X : Vec ℤ_[p]) : Prop :=
  ∀ v : Vec ℤ_[p],
    pair (mulV (evalM h A) (U (p*h) X)) (vl (p*(-h)) (evalM (-h) D) v) =
    2*pair (U (p*h) X) v
def AtLeft (A D : Mat (Series p)) (h : ℤ_[p]) (X : Vec ℤ_[p]) : Prop :=
  ∀ v : Vec ℤ_[p],
    pair (vl (p*h) (evalM h D) (L (p*h) X)) (mulV (evalM (-h) A) v) =
    2*pair (L (p*h) X) v
def Isometric (D : Mat (Series p)) (h : ℤ_[p]) (X : Vec ℤ_[p]) : Prop :=
  ∀ Y : Vec ℤ_[p], dot (state (corrM D) h X) (state (corrM D) (-h) Y) = dot X Y
theorem neg_L (j : R) (X : Vec R) : L (-j) X = L j X := by simp [L]
theorem neg_U (j : R) (X : Vec R) : U (-j) X = U j X := by simp [U]
theorem dot_swap (X Y : Vec R) : dot X Y = dot Y X := by unfold dot; ring
theorem isometric_of_left (hc : Conjugates A D) {h : ℤ_[p]} (hh : h ≠ 0) {X : Vec ℤ_[p]}
    (e : AtLeft A D h X) : Isometric D h X := by
  intro Y
  have he := e (U (p*(-h)) Y)
  rw [vl_L,hc.acts,mul_neg,neg_U,neg_U,pair_smul_l,edge_pair,edge_pair] at he
  have hj := mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hh
  rw [dot_swap (state (corrM D) h X), dot_swap X]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℤ_[p]) ≠ 0) (pow_ne_zero 2 hj))
  exact mul_left_cancel₀ (by norm_num : (2:ℤ_[p]) ≠ 0) he
theorem right_of_isometric (hc : Conjugates A D) {h : ℤ_[p]} (hh : h ≠ 0) {X : Vec ℤ_[p]}
    (e : Isometric D h X) : AtRight A D h X := by
  have he (Y : Vec ℤ_[p]) :
      pair (mulV (evalM h A) (U (p*h) X))
        (vl (p*(-h)) (evalM (-h) D) (L (p*(-h)) Y)) =
      2*pair (U (p*h) X) (L (p*(-h)) Y) := by
    rw [vl_L,hc.acts,mul_neg,neg_L,neg_L,pair_smul_r,edge_reverse,edge_reverse,dot_swap _ (state (corrM D) h X),e,dot_swap Y]
  intro v
  have hv := he (cof (p*(-h)) v)
  rw [L_cof,vl_smul,pair_smul_r,pair_smul_r,mul_left_comm (2:ℤ_[p])] at hv
  have hj := mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (neg_ne_zero.mpr hh)
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj)) hv
theorem coarse_step (n : ℕ) :
    L ((p:ℤ_[p])*((n:ℤ_[p])+1)) (pt ℤ_[p] (n+1)) =
      shear ((p:ℤ_[p])^2) (U ((p:ℤ_[p])*n) (pt ℤ_[p] n)) := by
  have hs := pt_chain ℤ_[p] (n+1) n (by omega)
  rw [Nat.cast_succ] at hs
  have he := congrArg Prod.snd hs
  apply Prod.ext
  · exact (show (pt ℤ_[p] (n+1)).2 = (pt ℤ_[p] n).1 from congrArg Prod.fst hs)
  · simp only [L,U,shear] at he ⊢
    linear_combination (p:ℤ_[p])^2*he
theorem next_left (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (hc : Conjugates A D) (n : ℕ) (e : AtRight A D n (pt ℤ_[p] n)) :
    AtLeft A D (n+1) (pt ℤ_[p] (n+1)) := by
  intro v
  let b : ℤ_[p] := p*(n:ℤ_[p])
  have hd : denSeg b 0 (p-1) ≠ 0 := by
    unfold b
    rw [← Nat.cast_mul]
    exact denSeg_nat _ _
  have hr : -(b+((p-1:ℕ):ℤ_[p])+1) = (p:ℤ_[p])*(-(n:ℤ_[p])-1) := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one]
    unfold b
    ring
  have he := den_rev b (p-1)
  rw [hr] at he
  have h₁ := segment_left ht hc ((n:ℤ_[p])+1) (U b (pt ℤ_[p] n))
  rw [add_sub_cancel_right] at h₁
  have h₂ := segment_left ht hc (-(n:ℤ_[p])) v
  rw [← he,show -(n:ℤ_[p])-1 = -((n:ℤ_[p])+1) by ring] at h₂
  rw [show (p:ℤ_[p])*(-(n:ℤ_[p])-1) = (p:ℤ_[p])*(-((n:ℤ_[p])+1)) by ring] at hr
  apply mul_left_cancel₀ hd
  rw [coarse_step,← pair_smul_l,h₁,pair_smul_l,seg_pair,hr,← pair_smul_r,← h₂,
    pair_smul_r,e,shear_pair]
theorem sequence_iso (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (hc : Conjugates A D) (n : ℕ) (hn : 0 < n) :
    Isometric D n (pt ℤ_[p] n) := by
  have hright (k : ℕ) : AtRight A D k (pt ℤ_[p] k) := by
    induction k with
    | zero =>
      intro v
      rw [Nat.cast_zero,neg_zero,mul_zero,vl_zero,hc.origin,eyeM_mulV,pair_smul_r]
    | succ k ih =>
      rw [Nat.cast_succ]
      have hk : (k:ℤ_[p])+1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact right_of_isometric hc hk (isometric_of_left hc hk (next_left ht hc k ih))
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ]
    apply isometric_of_left hc _ (next_left ht hc n (hright n))
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (by omega)
end
end AperyFrames.Reflection
end
section
namespace AperyFrames
noncomputable section
open AperyBlock AperyEdges AperyTate AperyResidues AperyInput EulerApery
variable {p : ℕ} [Fact p.Prime]
namespace Reflection
open Polynomial
def negateArg (f : Series p) : Series p :=
  (base p).ofPol (fun n => ((base p).pol n f).comp (-X)) (by
    intro m n h
    rw [Polynomial.map_comp,Polynomial.map_neg,Polynomial.map_X,System.down_pol])
theorem ev_negateArg (x : ℤ_[p]) (f : Series p) : ev x (negateArg f) = ev (-x) f := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [ev_spec,ev_spec,negateArg,System.pol_ofPol,map_neg]
  erw [eval_comp,eval_neg,eval_X]
  rfl
def negMatrix (D : Mat (Series p)) : Mat (Series p) :=
  ((negateArg D.1.1,negateArg D.1.2),(negateArg D.2.1,negateArg D.2.2))
def embedV (Y : Vec ℤ_[p]) : Vec (Series p) :=
  ((base p).const (embed p Y.1), (base p).const (embed p Y.2))
theorem ev_const (h y : ℤ_[p]) : ev h ((base p).const (embed p y)) = y := by
  rw [ev,RingHom.comp_apply,System.subst_const,read_embed]
def varV {R : Type*} [CommRing R] (j : R) (D : Mat R) (X : Vec R) : Vec R :=
  (X.1 + j^3*(mulV D X).1, X.2 + j^3*(mulV D X).2)
def errorV (D : Mat (Series p)) (Y : Vec ℤ_[p]) : Vec (Series p) :=
  let j := (p:Series p)*(base p).varX
  let W := varV (-j) (negMatrix D) (embedV Y)
  let Dt := ((D.1.1,D.2.1),(D.1.2,D.2.2))
  varV j Dt W - embedV Y
theorem err_spec (D : Mat (Series p)) (h : ℤ_[p]) (X Y : Vec ℤ_[p]) :
    ev h (errorV D Y).1 * X.1 + ev h (errorV D Y).2 * X.2 =
      dot (state (corrM D) h X) (state (corrM D) (-h) Y) - dot X Y := by
  simp only [errorV,varV,embedV,negMatrix,mulV,Prod.fst_sub,Prod.snd_sub,
    map_add,map_mul,map_sub,map_pow,map_natCast,map_neg,ev_negateArg,ev_X,ev_const,
    dot,state,plus,corrM,evalM]
  ring
end Reflection
open Reflection
theorem reflection_of_seed (hb : Seed A208675) (hs : Seed second) (hp : 7 ≤ p)
    {A D : Mat (Series p)}
    (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (hc : Conjugates A D) :
    ∀ h : ℤ_[p], ∀ X Y, dot (state (corrM D) h X) (state (corrM D) (-h) Y) = dot X Y := by
  intro h X Y
  have he (n : ℕ) (hn : 0 < n) : testRow (errorV D Y).1 (errorV D Y).2 n = 0 := by
    rw [testRow,err_spec,sequence_iso ht hc n hn Y,sub_self]
  obtain ⟨ha,hb'⟩ := independence_of_seed hb hs hp _ _ he
  rw [← sub_eq_zero,← err_spec,ha,hb',map_zero,zero_mul,zero_mul,zero_add]
end
end AperyFrames
end
section
namespace AperyFrames
noncomputable section
open AperyBlock AperyEdges AperyTate EulerApery
variable {p : ℕ} [Fact p.Prime]
theorem reflection (hp : 7 ≤ p) {A D : Mat (Series p)}
    (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (hc : Conjugates A D) :
    ∀ h : ℤ_[p], ∀ X Y, dot (state (corrM D) h X) (state (corrM D) (-h) Y) = dot X Y :=
  reflection_of_seed seed726 seed728 hp ht hc
end
end AperyFrames
end
section
namespace AperyFrames
noncomputable section
open AperyBlock AperyEdges AperyResidues AperyTate
section
variable {R : Type*} [CommRing R]
theorem hom_den (j : R) : denT j 0 = 2*j^6 := by
  unfold denT AperyHyper.plus
  ring
theorem hom_num (j : R) (x : Vec R) :
    mulV (numT j 0) (L j x) = denT j 0 • U j x := by
  apply rawT
  simp only [AperyHyper.plus,AperyHyper.minus,AperyHyper.diag,AperyHyper.Raw,U,L]
  constructor <;> ring
theorem hom_det (j : R) : detM (numT j 0) = -(denT j 0)^2 := by
  simp only [detM,numT,AperyHyper.plus,AperyHyper.minus,AperyHyper.diag,hom_den]
  ring
theorem hom_seg_det (b : R) (k : ℕ) :
    detM (seg b 0 k) = (-1:R)^k*(denSeg b 0 k)^2 := by
  induction k with
  | zero => simp only [seg,denSeg,det_sh,pow_zero,one_pow,mul_one]
  | succ k ih =>
    rw [seg,denSeg,det_mm,det_sh,det_mm,hom_det,ih,pow_succ]
    ring
theorem hom_chain (a : R) (n : ℕ) :
    L (a*((n+1:ℕ):R)) (pt R (n+1)) = shear (a^2) (U (a*n) (pt R n)) := by
  have he := congrArg Prod.snd (pt_chain R (n+1) n (Nat.lt_succ_self _))
  simp only [L,U,shear] at he
  simp only [L,U,shear,Prod.mk.injEq]
  constructor
  · simp [pt]
  · linear_combination a^2*he
theorem hom_zero (A : Mat R) : mulV A 0 = 0 := by simp [mulV]
variable [CharZero R] [IsDomain R]
theorem hom_denNat {m : ℕ} (hm : 0 < m) : denT (m:R) 0 ≠ 0 := by
  rw [hom_den]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))
theorem hom_seg_nat (m k : ℕ) : denSeg (m:R) 0 k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    rw [denSeg,← Nat.cast_add]
    exact mul_ne_zero (hom_denNat (by omega)) ih
omit [CharZero R] in
theorem hom_smul_cancel {c : R} {x : Vec R} (hc : c ≠ 0) (he : c • x = 0) : x = 0 := by
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  exact Prod.ext ((mul_eq_zero.mp (show c*x.1 = 0 from hx)).resolve_left hc)
    ((mul_eq_zero.mp (show c*x.2 = 0 from hy)).resolve_left hc)
theorem hom_step {p n : ℕ} (hp : 0 < p) {A B : Mat R} (h : Link p ((n+1:ℕ):R) 0 A B)
    (hb : mulV B (U (p*(n:R)) (pt R n)) = 0) :
    mulV A (U (p*((n+1:ℕ):R)) (pt R (n+1))) = 0 := by
  have he := congrArg (fun M => mulV M (L (p*((n+1:ℕ):R)) (pt R (n+1)))) h
  rw [smul_mulV,mmV,hom_num,mulV_smul,mmV,mmV,mmV,mulV_sh,
      hom_chain,shear_undo,hb,hom_zero,hom_zero] at he
  have hn : ((n+1:ℕ):R)-1 = (n:R) := by simp
  rw [hn,← Nat.cast_mul] at he
  apply hom_smul_cancel _ (hom_smul_cancel (hom_seg_nat _ _) he)
  rw [← Nat.cast_mul]
  exact hom_denNat (Nat.mul_pos hp (Nat.succ_pos n))
theorem hom_step_det {p n : ℕ} (hp : 0 < p) (heven : Even (p-1))
    {A B : Mat R} (h : Link p ((n+1:ℕ):R) 0 A B) : detM A = detM B := by
  have he := congrArg detM h
  rw [det_smul,det_mm,det_mm,det_mm,det_mm,det_sh,hom_det,hom_seg_det,heven.neg_one_pow] at he
  have hn : ((n+1:ℕ):R)-1 = (n:R) := by simp
  rw [hn,← Nat.cast_mul,← Nat.cast_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (hom_seg_nat (R:=R) (p*n) (p-1)))
  apply mul_left_cancel₀ (pow_ne_zero 2 (hom_denNat (R:=R) (Nat.mul_pos hp (Nat.succ_pos n))))
  linear_combination -he
end
variable {p : ℕ} [Fact p.Prime]
theorem hom_ev_eq_zero {f : Series p}
    (h : ∀ n : ℕ, 0 < n → ev (n:ℤ_[p]) f = 0) : f = 0 := by
  apply test
  intro i
  rw [← Nat.cast_pow]
  exact h (p^i) (pow_pos (Fact.out : p.Prime).pos i)
theorem hom_row (hp : 7 ≤ p) (f g : Series p)
    (h : ∀ n : ℕ, 0 < n →
      ev (n:ℤ_[p]) f * (U ((p:ℤ_[p])*n) (pt ℤ_[p] n)).1 +
      ev (n:ℤ_[p]) g * (U ((p:ℤ_[p])*n) (pt ℤ_[p] n)).2 = 0) :
    f = 0 ∧ g = 0 := by
  let y := ((p:Series p)*(base p).varX)^2
  have he : f+g*y*11 = 0 ∧ g*y*2 = 0 := by
    apply independence hp
    intro n hn
    have h' := h n hn
    simp only [y,map_add,map_mul,map_pow,map_ofNat,map_natCast,ev_X]
    simp only [U] at h'
    linear_combination h'
  have hg : g = 0 := by
    apply hom_ev_eq_zero
    intro n hn
    have he' := congrArg (ev (n:ℤ_[p])) he.2
    simp only [y,map_mul,map_pow,map_ofNat,map_natCast,ev_X,map_zero] at he'
    have hpn : ((p:ℤ_[p])*n)^2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (Nat.cast_ne_zero.mpr hn.ne'))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (by norm_num))).resolve_right hpn
  exact ⟨by simpa only [hg,zero_mul,add_zero] using he.1,hg⟩
theorem hom_unique (hp : 7 ≤ p) {A : Mat (Series p)}
    (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (horig : mulV (evalM 0 A) (1,0) = 0) : A = 0 := by
  have hh (n : ℕ) : mulV (evalM (n:ℤ_[p]) A) (U ((p:ℤ_[p])*n) (pt ℤ_[p] n)) = 0 := by
    induction n with
    | zero =>
      have h0 : AperyInput.T 0 = 1 := by simp [AperyInput.T]
      simpa only [Nat.cast_zero,mul_zero,U,pt,h0,Nat.cast_one,zero_pow (by decide : 2 ≠ 0),
        zero_mul] using horig
    | succ n ih =>
      have hs := ht (↑(n+1:ℕ))
      rw [show ((n+1:ℕ):ℤ_[p])-1 = n by simp] at hs
      exact hom_step (by omega) hs ih
  obtain ⟨ha,hb⟩ := hom_row hp A.1.1 A.1.2 (fun n _ => congrArg Prod.fst (hh n))
  obtain ⟨hc,hd⟩ := hom_row hp A.2.1 A.2.2 (fun n _ => congrArg Prod.snd (hh n))
  exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
theorem det_one (hp : 7 ≤ p) {A : Mat (Series p)}
    (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (ho : evalM 0 A = eyeM ℤ_[p]) : detM A = 1 := by
  have heven : Even (p-1) := by
    have h := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := h
    exact ⟨k,by omega⟩
  have hh (n : ℕ) : detM (evalM (n:ℤ_[p]) A) = 1 := by
    induction n with
    | zero => rw [Nat.cast_zero,ho]; simp [detM,eyeM]
    | succ n ih =>
      have hs := ht (↑(n+1:ℕ))
      rw [show ((n+1:ℕ):ℤ_[p])-1 = n by simp] at hs
      exact (hom_step_det (by omega) heven hs).trans ih
  apply sub_eq_zero.mp
  apply hom_ev_eq_zero
  intro n _
  rw [map_sub,map_one,map_det,sub_eq_zero]
  exact hh n
end
end AperyFrames
end
section
namespace AperyBlock
open AperyTate PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def liftSeries (x : ℤ_[p]) (f : ℕ → Series p) : ℚ_[p]⟦X⟧ :=
  PowerSeries.mk (fun i => ((ev x (f i):ℤ_[p]):ℚ_[p]))
def liftMat (x : ℤ_[p]) (U : ℕ → Mat (Series p)) : Mat (ℚ_[p]⟦X⟧) :=
  ((liftSeries x (fun i => (U i).1.1),liftSeries x (fun i => (U i).1.2)),
   (liftSeries x (fun i => (U i).2.1),liftSeries x (fun i => (U i).2.2)))
theorem coeff_liftSeries (x : ℤ_[p]) (f : ℕ → Series p) (i : ℕ) :
    coeff i (liftSeries x f) = ((ev x (f i):ℤ_[p]):ℚ_[p]) := coeff_mk _ _
def WeightedMat (p i : ℕ) (U : Mat (Series p)) : Prop :=
  (p:Series p)^(if i=4 then 4 else 3) ∣ U.1.1 - (if i=0 then 1 else 0) ∧
  (p:Series p)^(if i=4 then 2 else 1) ∣ U.1.2 ∧
  (p:Series p)^5 ∣ U.2.1 ∧
  (p:Series p)^(if i=4 then 4 else 3) ∣ U.2.2 - (if i=0 then 1 else 0)
omit [Fact p.Prime] in
theorem near_zero {U : ℕ → Mat (Series p)} (h : ∀ i, WeightedMat p i (U i)) :
    AperyFrames.Near (U 0) := by
  simpa [WeightedMat,AperyFrames.Near] using h 0
end
end AperyBlock
end
section
namespace AperyHyper
open AperyEdges PowerSeries Finset
noncomputable section
variable {R : Type*} [CommRing R]
variable {p : ℕ} [Fact p.Prime]
end
end AperyHyper
end
section
namespace AperyHyper
open AperyEdges AperyResidues PowerSeries Finset
open AperyInput (T)
noncomputable section
variable {R : Type*} [CommRing R]
end
end AperyHyper
end
section
namespace AperyFrames
open PowerSeries AperyTate AperyBlock AperyEdges AperyResidues AperyHyper
noncomputable section
section
variable {K : Type*} [Field K] [CharZero K]
theorem path_raw {t : K⟦X⟧} (ht : constantCoeff t = 0) (n : ℕ) :
    Raw ((n+1:ℕ):K⟦X⟧) t (shear 1 (AperyHyper.state (recip t) t n))
      (AperyHyper.state (recip t) t (n+1)) := by
  have hh := series_raw (admissible (R:=K) (n+1)) ht
  rwa [map_natCast] at hh
theorem path_seg {t : K⟦X⟧} (ht : constantCoeff t = 0) (b i : ℕ) :
    mulV (seg (b:K⟦X⟧) t i) (AperyHyper.state (recip t) t b) =
      denSeg (b:K⟦X⟧) t i • shear 1 (AperyHyper.state (recip t) t (b+i)) := by
  induction i with
  | zero => rw [seg,denSeg,mulV_sh,one_smul,add_zero]
  | succ i ih =>
    rw [seg,denSeg,mmV,mmV,mulV_sh,ih,mulV_smul,← Nat.cast_add,← Nat.add_assoc,
        rawT (path_raw ht (b+i)),smul_smul,shear_smul,mul_comm]
omit [CharZero K] in
theorem path_rep (j : K) (v : Vec K) : Raw j 0 (L j v) (U j v) := by
  simp only [Raw,L,U,AperyHyper.plus,AperyHyper.minus,diag]
  constructor <;> ring
theorem path_const {t : K⟦X⟧} (ht : constantCoeff t = 0) (n : ℕ) :
    mapV constantCoeff (AperyHyper.state (recip t) t n) = U (n:K) (pt K n) := by
  induction n with
  | zero =>
    rw [state_zero _ _ (recip.eq_1 _)]
    simp [mapV,ht,U,pt,AperyInput.T]
  | succ n ih =>
    have he := congrArg (mapV constantCoeff) (rawT (path_raw ht n))
    rw [map_mulV,map_numT,map_natCast,ht,← mulV_sh,map_mulV,map_sh,map_one,mulV_sh,ih,
        ← pt_chain K (n+1) n (by omega),rawT (path_rep _ _)] at he
    have hm (a : K⟦X⟧) (v : Vec K⟦X⟧) :
        mapV constantCoeff (a • v) = constantCoeff a • mapV constantCoeff v := by
      simp [mapV]
    rw [hm,map_denT,map_natCast,ht] at he
    have hn : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hd : denT ((n+1:ℕ):K) 0 ≠ 0 := by
      simp only [denT,AperyHyper.plus,add_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_ne_zero (pow_ne_zero _ hn)
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hn)) (pow_ne_zero _ hn))
    exact (smul_right_injective _ hd he).symm
end
variable {p : ℕ} [Fact p.Prime]
def OnStates (A : ℕ → Mat (Series p)) : Prop :=
  ∀ m : ℕ, mulV (liftMat (m:ℤ_[p]) A)
    (dilate (p:ℚ_[p]⟦X⟧) (AperyHyper.state (recip X) X m)) =
    AperyHyper.state (recip ((p:ℚ_[p]⟦X⟧)*X)) ((p:ℚ_[p]⟦X⟧)*X) (p*m)
def coarseLeft (p h : ℕ) [Fact p.Prime] : Vec ℚ_[p]⟦X⟧ :=
  shear ((p:ℚ_[p]⟦X⟧)^2) (dilate (p:ℚ_[p]⟦X⟧) (AperyHyper.state (recip X) X (h-1)))
theorem path_dilate {R : Type*} [CommRing R] (x j : R) (v : Vec R) :
    dilate x (U j v) = U (x*j) v ∧ dilate x (L j v) = L (x*j) v := by
  simp only [dilate,U,L,Prod.mk.injEq,true_and]
  constructor <;> ring
theorem path_map_dilate {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (v : Vec R) :
    mapV f (dilate a v) = dilate (f a) (mapV f v) := by
  simp only [mapV,dilate,map_mul,map_pow]
theorem coarseLeft_zero (h : ℕ) (hh : 0 < h) :
    pr 0 (coarseLeft p h) = L ((p:ℚ_[p])*h) (pt ℚ_[p] h) := by
  have hf : pr 0 (coarseLeft p h) = mapV constantCoeff (coarseLeft p h) := by
    simp only [pr,mapV,coeff_zero_eq_constantCoeff_apply]
  rw [hf,coarseLeft,← dilate_shear,path_map_dilate,map_natCast,← mulV_sh,map_mulV,
    map_sh,map_one,mulV_sh,path_const constantCoeff_X,← pt_chain _ h (h-1) (by omega),
    Nat.sub_add_cancel hh,(path_dilate _ _ _).2]
theorem path_lift_const (A : ℕ → Mat (Series p)) (x : ℤ_[p]) :
    mapM constantCoeff (liftMat x A) = mapM PadicInt.Coe.ringHom (evalM x (A 0)) := by
  simp only [mapM,liftMat,← coeff_zero_eq_constantCoeff_apply,coeff_liftSeries]
  rfl
theorem path_map_U (m h : ℕ) :
    mapV PadicInt.Coe.ringHom (U ((p:ℤ_[p])*(h:ℤ_[p])) (pt ℤ_[p] m)) =
      U ((p:ℚ_[p])*h) (pt ℚ_[p] m) := by
  simp only [mapV,U,pt,map_mul,map_add,map_pow,map_ofNat,map_natCast]
theorem OnStates.fits {A : ℕ → Mat (Series p)} (ha : OnStates A) : Fits (A 0) := by
  intro h _
  have he := congrArg (mapV constantCoeff) (ha h)
  have ht : constantCoeff ((p:ℚ_[p]⟦X⟧)*X) = 0 := by rw [map_mul,constantCoeff_X,mul_zero]
  rw [map_mulV,path_lift_const,path_map_dilate,map_natCast,path_const constantCoeff_X,
      path_const ht,(path_dilate _ _ _).1,Nat.cast_mul,← path_map_U,← path_map_U,← map_mulV] at he
  exact Prod.ext (PadicInt.ext (congrArg Prod.fst he)) (PadicInt.ext (congrArg Prod.snd he))
theorem OnStates.path {A : ℕ → Mat (Series p)} (ha : OnStates A) (h : ℕ) (hh : 0 < h) :
    let x : ℚ_[p]⟦X⟧ := h
    let t : ℚ_[p]⟦X⟧ := (p:ℚ_[p]⟦X⟧)*X
    mulV (denSeg ((p:ℚ_[p]⟦X⟧)*(x-1)) t (p-1) •
      mm (liftMat (h:ℤ_[p]) A) (numT (p*x) t)) (coarseLeft p h) =
    mulV (mm (numT (p*x) t)
      (mm (seg ((p:ℚ_[p]⟦X⟧)*(x-1)) t (p-1))
        (mm (liftMat ((h:ℤ_[p])-1) A) (sh (-(p:ℚ_[p]⟦X⟧)^2))))) (coarseLeft p h) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ht : constantCoeff ((p:ℚ_[p]⟦X⟧)*X) = 0 := by rw [map_mul,constantCoeff_X,mul_zero]
  have hc := dilate_raw (p:ℚ_[p]⟦X⟧) (path_raw constantCoeff_X (h-1))
  rw [dilate_shear,Nat.sub_add_cancel hh] at hc
  have hn : p*(h-1)+(p-1)+1 = p*h := by
    rw [Nat.add_assoc,Nat.sub_add_cancel hp,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hh]
  have hf := path_raw ht (p*(h-1)+(p-1))
  rw [hn,Nat.cast_mul] at hf
  have hb : ((p*(h-1):ℕ):ℚ_[p]⟦X⟧) = (p:ℚ_[p]⟦X⟧)*((h:ℚ_[p]⟦X⟧)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub hh,Nat.cast_one]
  have hm : ((h-1:ℕ):ℤ_[p]) = (h:ℤ_[p])-1 := by rw [Nat.cast_sub hh,Nat.cast_one]
  dsimp only [coarseLeft]
  rw [← hb,← hm,smul_mulV,mmV,mmV,mmV,mmV,mulV_sh,shear_undo,
      rawT hc,mulV_smul,ha h,ha (h-1),path_seg ht,mulV_smul,rawT hf]
end
end AperyFrames
end
section
open Polynomial Finset
namespace GammaQ
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def recip (p d : ℕ) [Fact p.Prime] : ℤ_[p] := PadicInt.inv (d : ℤ_[p])
theorem mul_recip (d : ℕ) (hd : 0 < d) (hlt : d < p) :
    (d : ℤ_[p]) * recip p d = 1 := by
  apply PadicInt.mul_inv
  exact PadicInt.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlt))
def q (p : ℕ) [Fact p.Prime] : ℤ_[p][X] :=
  ∏ d ∈ Ico 1 p, (1 + C ((p : ℤ_[p]) * recip p d) * X)
theorem q_zero : (q p).eval 0 = 1 := by
  simp [q,eval_prod]
def normQ (p : ℕ) [Fact p.Prime] : ℤ_[p][X] :=
  ∏ d ∈ Ico 1 p, (1 + C (recip p d) * X)
theorem coeff_comp_scale {R : Type*} [CommRing R] (f : R[X]) (c : R) (i : ℕ) :
    (f.comp (C c * X)).coeff i = (f.coeff i) * c^i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, coeff_add, hf, hg, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst i
      rfl
    · rw [zero_mul]
theorem q_coeff (i : ℕ) :
    (q p).coeff i = (normQ p).coeff i * (p : ℤ_[p])^i := by
  have he : q p = (normQ p).comp (C (p : ℤ_[p]) * X) := by
    unfold q normQ
    rw [Polynomial.prod_comp]
    apply prod_congr rfl
    intro d hd
    rw [add_comp,one_comp,mul_comp,C_comp,X_comp,map_mul]
    ring
  rw [he,coeff_comp_scale]
private theorem mirror {R : Type*} [CommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∏ d ∈ Ico 1 n, f (n-d)) = ∏ d ∈ Ico 1 n, f d := by
  apply prod_bij' (fun d _ => n-d) (fun d _ => n-d)
  · intro d hd
    simp only [mem_Ico] at hd ⊢
    omega
  · intro d hd
    simp only [mem_Ico] at hd ⊢
    omega
  · intro d hd
    simp only [mem_Ico] at hd
    omega
  · intro d hd
    simp only [mem_Ico] at hd
    omega
  · intro d hd
    rfl
private theorem q_as_product :
    q p = (∏ d ∈ Ico 1 p, (C (d : ℤ_[p])+C (p : ℤ_[p])*X)) *
      (∏ d ∈ Ico 1 p, C (recip p d)) := by
  unfold q
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Ico.mp hd
  rw [add_mul, ← map_mul, mul_recip d h1 h2, map_one, map_mul]
  ring
theorem q_reflect (hp : 7 ≤ p) : (q p).comp (-1-X) = q p := by
  have he : Even (p-1) := by
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  let f : ℕ → ℤ_[p][X] := fun d => C (d : ℤ_[p]) + C (p : ℤ_[p])*X
  have hf : (∏ d ∈ Ico 1 p, f d).comp (-1-X) = ∏ d ∈ Ico 1 p, f d := by
    rw [Polynomial.prod_comp]
    calc
      _ = ∏ d ∈ Ico 1 p, (-1)*f (p-d) := by
        apply prod_congr rfl
        intro d hd
        obtain ⟨h1,h2⟩ := mem_Ico.mp hd
        unfold f
        rw [add_comp,C_comp,mul_comp,C_comp,X_comp,Nat.cast_sub h2.le,map_sub]
        ring
      _ = _ := by
        rw [prod_mul_distrib,prod_const,Nat.card_Ico,he.neg_one_pow,one_mul,mirror]
  rw [q_as_product,mul_comp,hf,Polynomial.prod_comp]
  simp only [C_comp]
  rfl
theorem q_neg_one (hp : 7 ≤ p) : (q p).eval (-1) = 1 := by
  have he := congrArg (eval (0 : ℤ_[p])) (q_reflect (p := p) hp)
  simpa [eval_comp,q_zero] using he
private def mulIdx (c : ZMod p) (d : ℕ) := (c*(d : ZMod p)).val
private theorem mulIdx_mem {c : ZMod p} (hc : c ≠ 0) (d : ℕ) (hd : d ∈ Ico 1 p) :
    mulIdx c d ∈ Ico 1 p := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hd
  have hn : (d : ZMod p) ≠ 0 :=
    ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt h2]; exact h1)
  exact mem_Ico.mpr ⟨ZMod.val_pos.mpr (mul_ne_zero hc hn), ZMod.val_lt _⟩
private theorem idx_cancel {a b : ZMod p} (hab : a*b = 1)
    (d : ℕ) (hd : d ∈ Ico 1 p) : mulIdx a (mulIdx b d) = d := by
  unfold mulIdx
  rw [ZMod.natCast_zmod_val, ← mul_assoc,hab,one_mul,
    ZMod.val_natCast_of_lt (mem_Ico.mp hd).2]
private theorem red_mul_recip (d : ℕ) (hd : d ∈ Ico 1 p) :
    (d : ZMod p) * PadicInt.toZMod (recip p d) = 1 := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hd
  simpa using congrArg (PadicInt.toZMod (p := p)) (mul_recip d h1 h2)
private theorem scaled_recip {c : ZMod p} (hc : c ≠ 0) (d : ℕ)
    (hd : d ∈ Ico 1 p) :
    PadicInt.toZMod (recip p (mulIdx c d)) * c = PadicInt.toZMod (recip p d) := by
  have h1 := red_mul_recip (p := p) _ (mulIdx_mem hc d hd)
  have h2 := red_mul_recip (p := p) _ hd
  have hn : (d : ZMod p) ≠ 0 := by
    intro he
    rw [he,zero_mul] at h2
    exact zero_ne_one h2
  unfold mulIdx at h1
  rw [ZMod.natCast_zmod_val] at h1
  apply mul_left_cancel₀ hn
  rw [h2, ← h1]
  unfold mulIdx
  ring
private theorem scaled_normQ {c : ZMod p} (hc : c ≠ 0) :
    (normQ p).map PadicInt.toZMod =
    ((normQ p).map PadicInt.toZMod).comp (C c*X) := by
  unfold normQ
  rw [Polynomial.map_prod,Polynomial.prod_comp]
  apply prod_bij' (fun d _ => mulIdx c d) (fun d _ => mulIdx c⁻¹ d)
    (mulIdx_mem hc) (mulIdx_mem (inv_ne_zero hc))
    (idx_cancel (inv_mul_cancel₀ hc)) (idx_cancel (mul_inv_cancel₀ hc))
  intro d hd
  simp only [Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,add_comp,one_comp,mul_comp,C_comp,X_comp]
  rw [← mul_assoc,← map_mul,scaled_recip hc d hd]
theorem dvd_of_red_zero (x : ℤ_[p]) (hx : PadicInt.toZMod x = 0) :
    (p : ℤ_[p]) ∣ x := by
  rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod,RingHom.mem_ker]
  exact hx
theorem normQ_coeff_dvd (i : ℕ) {c : ZMod p} (hc : c ≠ 0) (hi : c^i ≠ 1) :
    (p : ℤ_[p]) ∣ (normQ p).coeff i := by
  apply dvd_of_red_zero
  have h := congrArg (fun g : (ZMod p)[X] => g.coeff i) (scaled_normQ hc)
  simp only [coeff_comp_scale,coeff_map] at h
  by_contra he
  apply hi
  apply mul_left_cancel₀ he
  rw [mul_one]
  exact h.symm
private theorem small_ne_zero (n : ℕ) (h1 : 0 < n) (h2 : n < p) :
    (n : ZMod p) ≠ 0 := ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt h2]; exact h1)
private theorem two_ne_zero (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using small_ne_zero (p := p) 2 (by decide) (by omega)
private theorem two_sq_ne_one (hp : 7 ≤ p) : (2 : ZMod p)^2 ≠ 1 := by
  have hn : (3 : ZMod p) ≠ 0 := by
    simpa using small_ne_zero (p := p) 3 (by decide) (by omega)
  intro he
  apply hn
  linear_combination he
private theorem neg_one_cube_ne_one (hp : 7 ≤ p) : (-1 : ZMod p)^3 ≠ 1 := by
  intro he
  apply two_ne_zero hp
  linear_combination -he
private theorem q_coeff_high (hp : 7 ≤ p) (i : ℕ) (hi : 2 ≤ i) :
    (p : ℤ_[p])^(if i ≤ 2 then 3 else max 4 i) ∣ (q p - 1).coeff i := by
  rw [coeff_sub,coeff_one,if_neg (by omega : i ≠ 0),sub_zero,q_coeff,mul_comm]
  by_cases h2 : i = 2
  · subst i
    rw [if_pos (by decide : 2 ≤ 2),pow_succ _ 2]
    exact mul_dvd_mul_left _ (normQ_coeff_dvd 2 (two_ne_zero hp) (two_sq_ne_one hp))
  rw [if_neg (by omega : ¬ i ≤ 2)]
  by_cases h3 : i = 3
  · subst i
    rw [show max 4 3 = 4 by decide,pow_succ _ 3]
    exact mul_dvd_mul_left _ (normQ_coeff_dvd 3 (neg_ne_zero.mpr one_ne_zero)
      (neg_one_cube_ne_one hp))
  rw [max_eq_right (show 4 ≤ i by omega)]
  exact dvd_mul_right _ _
private theorem q_coeff_linear (hp : 7 ≤ p) :
    (p : ℤ_[p])^3 ∣ (q p - 1).coeff 1 := by
  let g := q p - 1
  let T := range (g.natDegree+2)
  let F := fun i : ℕ => g.coeff i * (-1 : ℤ_[p])^i
  have hs : ∑ i ∈ T, F i = 0 := by
    unfold T F
    rw [← eval_eq_sum_range' (by omega : g.natDegree < g.natDegree + 2)]
    unfold g
    rw [eval_sub,q_neg_one hp,eval_one,sub_self]
  have hmem : 1 ∈ T := mem_range.mpr (by omega)
  have hdiv : (p : ℤ_[p])^3 ∣ ∑ i ∈ T.erase 1, F i := by
    apply dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_left
    have hn := (mem_erase.mp hi).1
    by_cases h0 : i = 0
    · subst i
      unfold g
      rw [coeff_zero_eq_eval_zero,eval_sub,q_zero,eval_one,sub_self]
      exact dvd_zero _
    · exact dvd_trans (pow_dvd_pow _ (by split <;> omega))
        (q_coeff_high hp i (by omega))
  rw [← sum_erase_add _ _ hmem] at hs
  have he : F 1 = -g.coeff 1 := by simp [F]
  rw [he,← sub_eq_add_neg] at hs
  exact (sub_eq_zero.mp hs) ▸ hdiv
theorem q_bound (hp : 7 ≤ p) (i : ℕ) :
    (p : ℤ_[p])^(if i=0 then 3 else if i≤2 then 3 else max 4 i) ∣ (q p - 1).coeff i := by
  by_cases h0 : i = 0
  · subst i
    rw [coeff_zero_eq_eval_zero,eval_sub,q_zero,eval_one,sub_self]
    exact dvd_zero _
  rw [if_neg h0]
  by_cases h1 : i = 1
  · subst i
    exact q_coeff_linear hp
  exact q_coeff_high hp i (by omega)
private theorem prod_coeff_one {R : Type*} [CommRing R] (f : ℕ → R)
    (s : Finset ℕ) :
    (∏ d ∈ s, (1 + C (f d) * X)).coeff 1 = ∑ d ∈ s, f d := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert d s hd ih =>
    let g := ∏ e ∈ s, (1 + C (f e) * X)
    have h0 : g.coeff 0 = 1 := by simp [g,coeff_zero_eq_eval_zero,eval_prod]
    rw [prod_insert hd,sum_insert hd,add_mul,one_mul,coeff_add,ih,mul_assoc,coeff_C_mul]
    have hx : (X * g).coeff 1 = g.coeff 0 := coeff_X_mul g 0
    rw [hx,h0,mul_one,add_comm]
theorem harmonic_one (hp : 7 ≤ p) :
    (p : ℤ_[p])^2 ∣ ∑ d ∈ Ico 1 p, recip p d := by
  have h := q_coeff_linear hp
  rw [coeff_sub,coeff_one,if_neg (by decide : (1:ℕ) ≠ 0),sub_zero,q_coeff,pow_one,
    pow_succ _ 2,normQ,prod_coeff_one] at h
  exact (mul_dvd_mul_iff_right (show (p : ℤ_[p]) ≠ 0 by exact_mod_cast
    (Fact.out : p.Prime).ne_zero)).mp h
theorem harmonic_mod (i : ℕ) {c : ZMod p} (hc : c ≠ 0) (hi : c^i ≠ 1) :
    (p : ℤ_[p]) ∣ ∑ d ∈ Ico 1 p, (recip p d)^i := by
  apply dvd_of_red_zero
  simp only [map_sum,map_pow]
  let a (d : ℕ) : ZMod p := (PadicInt.toZMod (recip p d))^i
  have he : (∑ d ∈ Ico 1 p, a d) = (∑ d ∈ Ico 1 p, a d) * c^i := by
    rw [Finset.sum_mul]
    apply sum_bij' (fun d _ => mulIdx c d) (fun d _ => mulIdx c⁻¹ d)
      (mulIdx_mem hc) (mulIdx_mem (inv_ne_zero hc))
      (idx_cancel (inv_mul_cancel₀ hc)) (idx_cancel (mul_inv_cancel₀ hc))
    intro d hd
    unfold a
    rw [← mul_pow,scaled_recip hc d hd]
  by_contra hn
  apply hi
  apply mul_left_cancel₀ hn
  rw [mul_one]
  exact he.symm
theorem harmonic_two (hp : 7 ≤ p) :
    (p : ℤ_[p]) ∣ ∑ d ∈ Ico 1 p, (recip p d)^2 :=
  harmonic_mod 2 (two_ne_zero hp) (two_sq_ne_one hp)
end
end GammaQ
end
section
open Polynomial Finset
open scoped fwdDiff
namespace AperyGamma
noncomputable section
def weight (d : ℕ) : ℕ :=
  if d=0 then 0 else if d≤3 then 3 else max 4 ((3*d+3)/4)
lemma wmono {a b : ℕ} (h : a ≤ b) : weight a ≤ weight b := by
  unfold weight
  split_ifs <;> omega
lemma wadd (a b : ℕ) : weight (a+b) ≤ weight a + weight b := by
  unfold weight
  split_ifs <;> omega
lemma wstep (i : ℕ) : weight (i+1) ≤ (if i=0 then 3 else if i≤2 then 3 else max 4 i) := by
  unfold weight
  split_ifs <;> omega
variable {R : Type*} [CommRing R]
def Bound (p : R) (k : ℕ) (f : R[X]) : Prop :=
  ∀ i, p^weight (k+i) ∣ f.coeff i
lemma shifted (f : R[X]) (i : ℕ) :
    (f.comp (X+1)).coeff i =
    ∑ j ∈ range (f.natDegree+1), f.coeff j * j.choose i := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp,finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [mul_comp,C_comp,pow_comp,X_comp,coeff_C_mul,coeff_X_add_one_pow]
lemma bound_shift {p : R} {k : ℕ} {f : R[X]} (hf : Bound p k f) :
    Bound p k (f.comp (X+1)) := by
  intro i
  rw [shifted]
  apply Finset.dvd_sum
  intro j _
  by_cases h : j < i
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]
    exact dvd_zero _
  exact dvd_mul_of_dvd_left ((pow_dvd_pow p (wmono (by omega : k+i ≤ k+j))).trans (hf j)) _
lemma bound_diff {p : R} {k : ℕ} {f : R[X]} (hf : Bound p k f) :
    Bound p (k+1) (f.comp (X+1) - f) := by
  intro i
  rw [coeff_sub]
  by_cases h : i ≤ f.natDegree
  · rw [shifted,← Finset.add_sum_erase _ _ (show i ∈ range (f.natDegree+1) by simpa),
        Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_left]
    apply Finset.dvd_sum
    intro j hj
    have hn := (mem_erase.mp hj).1
    by_cases h' : j < i
    · rw [Nat.choose_eq_zero_of_lt h',Nat.cast_zero,mul_zero]
      exact dvd_zero _
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p (wmono (by omega : k+1+i ≤ k+j))).trans (hf j)) _
  · have h' : f.natDegree < i := by omega
    rw [shifted,coeff_eq_zero_of_natDegree_lt h',sub_zero]
    apply Finset.dvd_sum
    intro j hj
    have := mem_range.mp hj
    rw [Nat.choose_eq_zero_of_lt (by omega : j < i),Nat.cast_zero,mul_zero]
    exact dvd_zero _
lemma bound_mul {p : R} {k l : ℕ} {f g : R[X]} (hf : Bound p k f) (hg : Bound p l g) :
    Bound p (k+l) (f*g) := by
  intro i
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro j hj
  have h := mem_antidiagonal.mp hj
  have hd := mul_dvd_mul (hf j.1) (hg j.2)
  rw [← pow_add] at hd
  apply dvd_trans _ hd
  apply pow_dvd_pow
  rw [show k+l+i = (k+j.1)+(l+j.2) by omega]
  exact wadd _ _
def step (q f : R[X]) := q*f.comp (X+1)-f
lemma bound_step {p : R} {k : ℕ} {q f : R[X]} (hq : Bound p 1 (q-1))
    (hf : Bound p k f) : Bound p (k+1) (step q f) := by
  have h := bound_mul (bound_shift hf) hq
  rw [show step q f = f.comp (X+1)*(q-1) + (f.comp (X+1)-f) by unfold step; ring]
  intro i
  rw [coeff_add]
  exact dvd_add (h _) (bound_diff hf _)
def pol (q : R[X]) : ℕ → R[X]
  | 0 => 1
  | k+1 => step q (pol q k)
lemma bound_pol {p : R} {q : R[X]} (hq : Bound p 1 (q-1)) (k : ℕ) :
    Bound p k (pol q k) := by
  induction k with
  | zero =>
    intro i
    rw [pol,coeff_one]
    split
    · subst i; simp [weight]
    · exact dvd_zero _
  | succ k ih => exact bound_step hq ih
def seq (q : R[X]) (n : ℕ) : R := ∏ j ∈ range n, q.eval (j : R)
lemma differences (q : R[X]) (k n : ℕ) :
    (fwdDiff 1)^[k] (seq q) n = seq q n * (pol q k).eval (n : R) := by
  induction k generalizing n with
  | zero => simp [pol]
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff,ih,ih,pol,step,eval_sub,eval_mul,eval_comp,
      eval_add,eval_X,eval_one,Nat.cast_add,Nat.cast_one]
    unfold seq
    rw [prod_range_succ]
    ring
lemma diff_zero (q : R[X]) (k : ℕ) :
    (fwdDiff 1)^[k] (seq q) 0 = (pol q k).coeff 0 := by
  rw [differences,coeff_zero_eq_eval_zero]
  simp [seq]
variable {p : ℕ} [Fact p.Prime]
def orderBound (k : ℕ) := if k = 0 then 0 else if k ≤ 3 then 3 else max 4 (k/2)
lemma margin (h7 : 7 ≤ p) (k : ℕ) : padicValNat p k.factorial + orderBound k ≤ weight k := by
  by_cases hk : k = 0
  · simp [orderBound,weight,hk]
  have hk' := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hk
  have hm := Nat.mul_le_mul_right (padicValNat p k.factorial) (by omega : 6 ≤ p-1)
  unfold orderBound weight
  split_ifs <;> omega
lemma integral_diff (q : ℤ_[p][X]) (hq : Bound (p : ℤ_[p]) 1 (q-1)) (h7 : 7 ≤ p)
    (k : ℕ) : ∃ b : ℤ_[p], (k.factorial : ℤ_[p])*b = (fwdDiff 1)^[k] (seq q) 0 ∧
      (p : ℤ_[p])^orderBound k ∣ b := by
  have hp : p.Prime := Fact.out
  let r := padicValNat p k.factorial
  obtain ⟨d,hd⟩ : p^r ∣ k.factorial := pow_padicValNat_dvd
  have hu : IsUnit (d : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff,hp.coprime_iff_not_dvd]
    intro hh
    have he : p^(r+1) ∣ k.factorial := by
      rw [hd,pow_succ]
      exact mul_dvd_mul_left _ hh
    have hh' := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp he
    exact Nat.not_succ_le_self _ hh'
  have hh : (p : ℤ_[p])^(r + orderBound k) ∣ (fwdDiff 1)^[k] (seq q) 0 := by
    rw [diff_zero]
    exact (pow_dvd_pow _ (margin h7 k)).trans (bound_pol hq k 0)
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨z,hz⟩ := hh
  refine ⟨(p : ℤ_[p])^orderBound k * (a*z),?_,dvd_mul_right _ _⟩
  rw [hz,hd,Nat.cast_mul,Nat.cast_pow,pow_add]
  linear_combination (p : ℤ_[p])^r * (p : ℤ_[p])^orderBound k * z * ha
lemma vanish {n k : ℕ} (x : ℤ_[p]) (hx : (p : ℤ_[p])^orderBound k ∣ x)
    (hn : 2*n ≤ k) : PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (by unfold orderBound; split_ifs <;> omega : n ≤ orderBound k)).trans hx
lemma vanish4 {k : ℕ} (x : ℤ_[p]) (hx : (p : ℤ_[p])^orderBound k ∣ x)
    (hn : 4 ≤ k) : PadicInt.toZModPow 4 x = 0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (by unfold orderBound; split_ifs <;> omega : 4 ≤ orderBound k)).trans hx
end
end AperyGamma
end
section
namespace AperyGamma
open Polynomial Finset AperyTate
open scoped fwdDiff
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def Newton (b : ℕ → ℤ_[p]) (n k : ℕ) : (ZMod (p^n))[X] :=
  C (PadicInt.toZModPow n (b k)) * descPochhammer _ k
lemma Newton_map (b : ℕ → ℤ_[p]) {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    (Newton b n k).map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))) = Newton b m k := by
  rw [Newton,Newton,Polynomial.map_mul,map_C,descPochhammer_map]
  have he := DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) (b k)
  rw [RingHom.comp_apply] at he
  rw [he]
def CoeffBound (b : ℕ → ℤ_[p]) := ∀ k, (p : ℤ_[p])^orderBound k ∣ b k
lemma Newton_zero {b : ℕ → ℤ_[p]} (hb : CoeffBound b) {n k : ℕ}
    (h : 2*n ≤ k) : Newton b n k = 0 := by
  rw [Newton,vanish _ (hb k) h,map_zero,zero_mul]
def series (b : ℕ → ℤ_[p]) (hb : CoeffBound b) : Series p :=
  (base p).ofPol (fun n => ∑ k ∈ range (2*n+1), Newton b n k) (by
    intro m n h
    change (∑ k ∈ range (2*n+1), Newton b n k).map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))) =
      ∑ k ∈ range (2*m+1), Newton b m k
    rw [Polynomial.map_sum]
    simp_rw [Newton_map b h]
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    exact Newton_zero hb (by omega))
lemma pol_series {b : ℕ → ℤ_[p]} (hb : CoeffBound b) (n : ℕ) :
    (base p).pol n (series b hb) = ∑ k ∈ range (2*n+1), Newton b n k := rfl
lemma eval_term {b : ℕ → ℤ_[p]} (q : ℤ_[p][X])
    (h : ∀ k, (k.factorial : ℤ_[p])*b k = (fwdDiff 1)^[k] (seq q) 0)
    (n k m : ℕ) :
    (Newton b n k).eval (m : ZMod (p^n)) =
      PadicInt.toZModPow n (m.choose k • (fwdDiff 1)^[k] (seq q) 0) := by
  rw [Newton,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,← h,nsmul_eq_mul,map_mul,map_mul,
      map_natCast,map_natCast,Nat.cast_mul]
  ring
theorem interpolation {b : ℕ → ℤ_[p]} (hb : CoeffBound b) (q : ℤ_[p][X])
    (h : ∀ k, (k.factorial : ℤ_[p])*b k = (fwdDiff 1)^[k] (seq q) 0)
    (m : ℕ) : ev (m : ℤ_[p]) (series b hb) = seq q m := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have e := shift_eq_sum_fwdDiff_iter (1:ℕ) (seq q) m 0
  rw [smul_eq_mul,mul_one,zero_add] at e
  rw [ev_spec,map_natCast,pol_series]
  change (∑ k ∈ range (2*n+1), Newton b n k).eval (m : ZMod (p^n)) = _
  rw [eval_finsetSum,e,map_sum]
  by_cases hm : m ≤ 2*n
  · simp_rw [eval_term q h]
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : m < k),zero_smul,map_zero]
  · simp_rw [← eval_term q h]
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    rw [Newton_zero hb (by omega),eval_zero]
def shift (f : Series p) : Series p :=
  (base p).ofPol (fun n => ((base p).pol n f).comp (X+1)) (by
    intro m n h
    rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_one,Polynomial.map_X,
        System.down_pol])
lemma ev_shift (x : ℤ_[p]) (f : Series p) : ev x (shift f) = ev (x+1) f := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [ev_spec,ev_spec,shift,System.pol_ofPol,map_add,map_one]
  erw [eval_comp,eval_add,eval_X,eval_one]
  rfl
def constPoly (q : ℤ_[p][X]) : Series p :=
  (base p).ofPol (fun n => q.map (PadicInt.toZModPow n)) (by
    intro m n h
    change (q.map (PadicInt.toZModPow n)).map
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))) = q.map (PadicInt.toZModPow m)
    rw [Polynomial.map_map,PadicInt.zmod_cast_comp_toZModPow m n h])
lemma ev_constPoly (x : ℤ_[p]) (q : ℤ_[p][X]) : ev x (constPoly q) = q.eval x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [ev_spec]
  exact eval_map_apply _ _
theorem interpolate {b : ℕ → ℤ_[p]} (hb : CoeffBound b) (q : ℤ_[p][X])
    (h : ∀ k, (k.factorial : ℤ_[p])*b k = (fwdDiff 1)^[k] (seq q) 0) :
    shift (series b hb) = constPoly q * series b hb := by
  apply sub_eq_zero.mp
  apply test
  intro i
  rw [map_sub,map_mul,ev_shift,ev_constPoly,← Nat.cast_pow,← Nat.cast_add_one,
    interpolation hb q h,interpolation hb q h]
  unfold seq
  rw [prod_range_succ,mul_comm,sub_self]
lemma small_poly {b : ℕ → ℤ_[p]} (hb : CoeffBound b) :
    ((base p).pol 4 (series b hb)).natDegree ≤ 3 := by
  rw [pol_series]
  change (∑ k ∈ range 9, Newton b 4 k).natDegree ≤ 3
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases hi : 4 ≤ i
  · rw [Newton,vanish4 _ (hb i) hi,map_zero,zero_mul]
    simp
  · have e : ∀ j : ℕ, (descPochhammer (ZMod (p^4)) j).natDegree ≤ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [descPochhammer_succ_right]
        apply natDegree_mul_le.trans
        have hj : (X - (j : (ZMod (p^4))[X])).natDegree ≤ 1 := by compute_degree!
        omega
    exact (natDegree_C_mul_le _ _).trans ((e i).trans (by omega))
lemma start {b : ℕ → ℤ_[p]} (hb : CoeffBound b) (h : b 0 = 1) (n : ℕ) :
    ((base p).pol n (series b hb)).eval 0 = 1 := by
  rw [pol_series]
  change (∑ k ∈ range (2*n+1), Newton b n k).eval 0 = 1
  rw [eval_finsetSum,sum_range_succ']
  simp [Newton,descPochhammer_ne_zero_eval_zero,h]
lemma mod_three {b : ℕ → ℤ_[p]} (hb : CoeffBound b) (h : b 0 = 1) :
    (base p).pol 3 (series b hb) = 1 := by
  rw [pol_series]
  change (∑ k ∈ range 7, Newton b 3 k) = 1
  have hz (i : ℕ) : Newton b 3 (i+1) = 0 := by
    have he : PadicInt.toZModPow 3 (b (i+1)) = 0 := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
      have h3 : 3 ≤ orderBound (i+1) := by
        unfold orderBound
        rw [if_neg (Nat.succ_ne_zero i)]
        split
        · exact le_rfl
        · exact le_trans (by decide : 3 ≤ 4) (le_max_left _ _)
      exact (pow_dvd_pow (p : ℤ_[p]) h3).trans (hb (i+1))
    rw [Newton,he,map_zero,zero_mul]
  rw [sum_range_succ']
  simp only [hz,sum_const_zero,zero_add]
  simp [Newton,h]
structure Gamma (p : ℕ) [Fact p.Prime] where
  G : Series p
  step : shift G = constPoly (GammaQ.q p) * G
  small : ((base p).pol 4 G).natDegree ≤ 3
  low : (base p).pol 3 G = 1
  zero : ∀ n, ((base p).pol n G).eval 0 = 1
theorem gamma_exists (h7 : 7 ≤ p) : Nonempty (Gamma p) := by
  have hq : Bound (p : ℤ_[p]) 1 (GammaQ.q p-1) := by
    intro i
    rw [Nat.add_comm]
    exact (pow_dvd_pow _ (wstep i)).trans (GammaQ.q_bound h7 i)
  choose b h hb using integral_diff _ hq h7
  have b0 := h 0
  simp [seq] at b0
  exact ⟨series b hb,interpolate hb _ h,small_poly hb,mod_three hb b0,start hb b0⟩
end
end AperyGamma
end
section
namespace AperyTate
noncomputable section
open Polynomial Finset
namespace System
variable {S : System} {p : ℕ}
def Regular (p : ℕ) (S : System) : Prop :=
  ∀ (x : S.Lim) (k : ℕ), S.atN k x = 0 →
    ∃ y : S.Lim, x = (p : S.Lim)^k * y ∧
      ∀ n, S.atN (n+k) x = 0 → S.atN n y = 0
lemma Regular.dvd (h : Regular p S) {k : ℕ} {x : S.Lim} (hx : S.atN k x = 0) :
    (p : S.Lim)^k ∣ x := by
  obtain ⟨y,he,_⟩ := h x k hx
  exact ⟨y,he⟩
lemma cf_mulNat (p k i : ℕ) (x : S.poly.Lim) :
    S.cf i ((p : S.poly.Lim)^k*x) = (p : S.Lim)^k * S.cf i x := by
  apply System.ext
  intro n
  rw [at_cf,map_mul,map_pow,map_natCast,map_mul,map_pow,map_natCast,at_cf]
  rw [← C_eq_natCast,← map_pow,coeff_C_mul]
lemma pol_of_coeff (f : ℕ → S.Lim) (d : ℕ → ℕ)
    (hf : ∀ n i, d n < i → S.atN n (f i) = 0) :
    ∃ y : S.poly.Lim, ∀ i, S.cf i y = f i := by
  let P (n : ℕ) := ∑ i ∈ range (d n + 1), C (S.atN n (f i)) * X^i
  have h (n i : ℕ) : (P n).coeff i = S.atN n (f i) := by
    rw [show P n = ∑ i ∈ range (d n + 1), C (S.atN n (f i)) * X^i from rfl,finsetSum_coeff]
    simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range]
    split
    · rfl
    · exact (hf n i (by omega)).symm
  have hc : ∀ {m n : ℕ} (e : m ≤ n), (P n).map (S.down e) = P m := by
    intro m n e
    apply Polynomial.ext
    intro i
    rw [coeff_map,h,h,down_at]
  refine ⟨S.ofPol P hc,?_⟩
  intro i
  apply System.ext
  intro n
  rw [at_cf,pol_ofPol,h]
lemma Regular.poly (h : Regular p S) : Regular p S.poly := by
  intro x k hx
  have hcf : ∀ i, S.atN k (S.cf i x) = 0 := by
    intro i
    change S.pol k x = 0 at hx
    rw [at_cf,hx,coeff_zero]
  choose f he hf using fun i => h _ _ (hcf i)
  have hd : ∀ n i, (S.pol (n+k) x).natDegree < i → S.atN n (f i) = 0 := by
    intro n i hi
    exact hf i n ((S.at_cf _ _ _).trans (coeff_eq_zero_of_natDegree_lt hi))
  obtain ⟨y,hy⟩ := pol_of_coeff f _ hd
  refine ⟨y,?_,?_⟩
  · apply S.cf_ext
    intro i
    rw [cf_mulNat,hy,he]
  · intro n hn
    change S.pol (n+k) x = 0 at hn
    change S.pol n y = 0
    apply Polynomial.ext
    intro i
    rw [← at_cf,hy,coeff_zero]
    apply hf i
    rw [at_cf,hn,coeff_zero]
lemma unit_of_proj {x : S.Lim} (h : ∀ n, IsUnit (S.atN n x)) : IsUnit x := by
  choose f hf using fun i => isUnit_iff_exists_inv.mp (h i)
  have hc : ∀ {m n} (e : m ≤ n), S.down e (f n) = f m := by
    intro m n e
    apply (h m).mul_left_cancel
    rw [hf,← down_at e x,← map_mul,hf,map_one]
  let y : S.Lim := ⟨f,fun e => hc e⟩
  refine isUnit_iff_exists_inv.mpr ⟨y,?_⟩
  apply System.ext
  intro n
  rw [map_mul,map_one]
  exact hf n
end System
theorem regular_base (p : ℕ) [Fact p.Prime] : System.Regular p (base p) := by
  intro x k hx
  rw [← read_spec] at hx
  change PadicInt.toZModPow k (read p x) = 0 at hx
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at hx
  obtain ⟨z,hz⟩ := hx
  refine ⟨embed p z,?_,?_⟩
  · apply read_inj
    rw [map_mul,map_pow,map_natCast,read_embed,hz]
  · intro n hn
    rw [← read_spec,hz] at hn
    change PadicInt.toZModPow (n+k) ((p:ℤ_[p])^k*z) = 0 at hn
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,
        pow_add,mul_comm ((p : ℤ_[p])^n)] at hn
    change PadicInt.toZModPow n z = 0
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    obtain ⟨w,hw⟩ := hn
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero k (show (p : ℤ_[p]) ≠ 0 from
      Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero))
    rw [hw,mul_assoc]
namespace System
variable {p : ℕ} {S : System}
structure Scalar (p : ℕ) (S : System) where
  cast : ∀ n, ZMod (p^n) →+* S.R n
  comp : ∀ {m n} (e : m ≤ n), (S.down e).comp (cast n) =
    (cast m).comp (ZMod.castHom (pow_dvd_pow p e) _)
def Scalar.poly (L : Scalar p S) : Scalar p S.poly where
  cast n := C.comp (L.cast n)
  comp := by
    intro m n h
    apply RingHom.ext
    intro x
    change (C (L.cast n x)).map (S.down h) = C (L.cast m _)
    rw [map_C,← RingHom.comp_apply (S.down h),L.comp h]
    rfl
def scalarBase (p : ℕ) : Scalar p (base p) where
  cast _ := RingHom.id _
  comp := fun _ => rfl
namespace Scalar
variable [Fact p.Prime] (L : Scalar p S)
def incl : ℤ_[p] →+* S.Lim where
  toFun x := ⟨fun n => L.cast n (PadicInt.toZModPow n x), by
    intro m n h
    dsimp only
    rw [← RingHom.comp_apply (S.down h),L.comp h,RingHom.comp_apply,
        ← RingHom.comp_apply (ZMod.castHom _ _),PadicInt.zmod_cast_comp_toZModPow m n h]⟩
  map_zero' := System.ext fun n => map_zero ((L.cast n).comp (PadicInt.toZModPow n))
  map_one' := System.ext fun n => map_one ((L.cast n).comp (PadicInt.toZModPow n))
  map_add' _ _ := System.ext fun n => map_add ((L.cast n).comp (PadicInt.toZModPow n)) _ _
  map_mul' _ _ := System.ext fun n => map_mul ((L.cast n).comp (PadicInt.toZModPow n)) _ _
include L in
omit [Fact p.Prime] in
lemma nil (n : ℕ) : (p : S.R n)^n = 0 := by
  have h : ((p : ZMod (p^n))^n) = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hh := congrArg (L.cast n) h
  rwa [map_pow,map_natCast,map_zero] at hh
include L in
omit [Fact p.Prime] in
lemma one_add (y : S.Lim) : IsUnit (1 + (p:S.Lim)*y) := by
  apply unit_of_proj
  intro n
  rw [map_add,map_one,map_mul,map_natCast]
  apply IsNilpotent.isUnit_one_add
  exact ⟨n,by rw [mul_pow,L.nil,zero_mul]⟩
include L in
lemma good (d : ℕ) (hd : 0 < d) (hlt : d < p) (y : S.Lim) :
    IsUnit ((d : S.Lim) + (p:S.Lim)*y) := by
  have h : IsUnit (d : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact (Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlt)
  have hu := h.map L.incl
  rw [map_natCast] at hu
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hu
  have he : (d:S.Lim) + (p:S.Lim)*y = (d:S.Lim)*(1+(p:S.Lim)*(z*y)) := by
    linear_combination -(p:S.Lim)*y*hz
  rw [he]
  exact hu.mul (L.one_add _)
end Scalar
end System
end
end AperyTate
end
section
namespace AperyTate.System.Scalar
open Polynomial AperyGamma
noncomputable section
variable {p : ℕ} {S : System} (L : Scalar p S)
def run (x : S.Lim) : Series p →+* S.Lim where
  toFun f := ⟨fun n => (((base p).pol n f).map (L.cast n)).eval (S.atN n x), by
    intro m n h
    dsimp only
    rw [← eval_map_apply,down_at]
    erw [Polynomial.map_map,L.comp h,← Polynomial.map_map]
    have he : (((base p).pol n f).map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)))) =
        (base p).pol m f := down_pol h f
    erw [he]⟩
  map_zero' := System.ext fun n => by
    change (((base p).pol n 0).map (L.cast n)).eval (S.atN n x) = _
    rw [map_zero,map_zero]
    erw [Polynomial.map_zero,eval_zero]
  map_one' := System.ext fun n => by
    change (((base p).pol n 1).map (L.cast n)).eval (S.atN n x) = _
    rw [map_one,map_one]
    erw [Polynomial.map_one,eval_one]
  map_add' f g := System.ext fun n => by
    change (((base p).pol n (f+g)).map (L.cast n)).eval (S.atN n x) = _
    rw [map_add]
    erw [Polynomial.map_add,eval_add]
    rfl
  map_mul' f g := System.ext fun n => by
    change (((base p).pol n (f*g)).map (L.cast n)).eval (S.atN n x) = _
    rw [map_mul]
    erw [Polynomial.map_mul,eval_mul]
    rfl
lemma at_run (x : S.Lim) (f : Series p) (n : ℕ) :
    S.atN n (L.run x f) = (((base p).pol n f).map (L.cast n)).eval (S.atN n x) := rfl
lemma run_shift (x : S.Lim) (f : Series p) :
    L.run x (shift f) = L.run (x+1) f := by
  apply System.ext
  intro n
  rw [at_run,at_run,shift,pol_ofPol,map_add,map_one]
  erw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_one,
       eval_comp,eval_add,eval_X,eval_one]
variable [Fact p.Prime]
lemma run_const (x : S.Lim) (q : ℤ_[p][X]) :
    L.run x (constPoly q) = (q.map L.incl).eval x := by
  apply System.ext
  intro n
  rw [at_run,← eval_map_apply,constPoly,pol_ofPol]
  erw [Polynomial.map_map,Polynomial.map_map]
  rfl
lemma gamma_low (g : Gamma p) (x : S.Lim) : S.atN 3 (L.run x g.G) = 1 := by
  rw [at_run,g.low]
  erw [Polynomial.map_one,eval_one]
lemma gamma_dvd (g : Gamma p) (x : S.Lim) (h : Regular p S) :
    (p:S.Lim)^3 ∣ L.run x g.G - 1 := by
  apply h.dvd
  rw [map_sub,gamma_low,map_one,sub_self]
lemma gamma_unit (g : Gamma p) (x : S.Lim) (h : Regular p S) : IsUnit (L.run x g.G) := by
  obtain ⟨y,hy⟩ := L.gamma_dvd g x h
  have he : L.run x g.G = 1 + (p:S.Lim)*((p:S.Lim)^2*y) := by
    linear_combination hy
  rw [he]
  exact L.one_add _
def unitQ (p : ℕ) {R : Type*} [CommRing R] : R :=
  ∏ i ∈ Finset.Ico 1 p, (i : R)
open AperyBlock Finset
lemma q_scaled (x : S.Lim) :
    L.run x (constPoly (GammaQ.q p)) * unitQ p = qa p x := by
  rw [run_const,GammaQ.q,Polynomial.map_prod,eval_prod,unitQ,qa,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  obtain ⟨hi,hp⟩ := mem_Ico.mp hi
  have hh := congrArg L.incl (GammaQ.mul_recip i hi hp)
  rw [map_mul,map_natCast,map_one] at hh
  rw [Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_X,map_C,
      map_mul,map_natCast,eval_add,eval_one,eval_mul,eval_C,eval_X]
  linear_combination (p : S.Lim)*x*hh
lemma gamma_next (g : Gamma p) (x : S.Lim) :
    L.run (x+1) g.G * unitQ p = L.run x g.G * qa p x := by
  rw [← run_shift,g.step,map_mul,← q_scaled L]
  ring
omit [Fact p.Prime] in
lemma run_subst (f : Series p) (a : S.poly.Lim) (i : S.Lim) :
    S.subst i (L.poly.run a f) = L.run (S.subst i a) f := by
  apply System.ext
  intro n
  rw [at_subst,at_run,at_subst]
  change ((S.poly.atN n (L.poly.run a f)).eval (S.atN n i)) = _
  rw [at_run]
  change ((((base p).pol n f).map (C.comp (L.cast n))).eval (S.pol n a)).eval _ = _
  erw [← Polynomial.map_map]
  change evalRingHom (S.atN n i) _ = _
  rw [← eval_map_apply,Polynomial.map_map]
  have he : (evalRingHom (S.atN n i)).comp (C : S.R n →+* (S.R n)[X]) = RingHom.id _ := by
    ext r
    exact eval_C
  erw [he,Polynomial.map_id]
  rfl
end
end AperyTate.System.Scalar
end
section
namespace AperyFrames
open AperyTate AperyBlock AperyResidues AperyEdges PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def eva (x : ℤ_[p]) : Series p →+* ℚ_[p] := PadicInt.Coe.ringHom.comp (ev x)
lemma left_row (hp : 7 ≤ p) (f g : Series p)
    (h : ∀ n : ℕ, 0 < n →
      eva (n:ℤ_[p]) f * (L ((p:ℚ_[p])*n) (pt ℚ_[p] n)).1 +
      eva (n:ℤ_[p]) g * (L ((p:ℚ_[p])*n) (pt ℚ_[p] n)).2 = 0) :
    f = 0 ∧ g = 0 := by
  let y := ((p:Series p)*(base p).varX)^2
  have he : g*y*2 = 0 ∧ f-g*y*11 = 0 := by
    apply independence hp
    intro n hn
    have h' := h n hn
    have hin : Function.Injective (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) := fun _ _ e => PadicInt.ext e
    apply hin
    simp only [y,pt,map_sub,map_add,map_mul,map_pow,map_ofNat,map_natCast,ev_X,map_zero]
    simp only [eva,RingHom.comp_apply,L,pt] at h'
    linear_combination h'
  have hg : g = 0 := by
    apply hom_ev_eq_zero
    intro n hn
    have he' := congrArg (ev (n:ℤ_[p])) he.1
    simp only [y,map_mul,map_pow,map_ofNat,map_natCast,ev_X,map_zero] at he'
    have hpn : ((p:ℤ_[p])*n)^2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (Nat.cast_ne_zero.mpr hn.ne'))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (by norm_num))).resolve_right hpn
  exact ⟨by simpa only [hg,zero_mul,sub_zero] using he.2,hg⟩
lemma vanish_coeff {R : Type*} [CommRing R] (i : ℕ) (a b : R⟦X⟧)
    (h : ∀ j, j < i → coeff j a = 0) : coeff i (a*b) = coeff i a * coeff 0 b := by
  rw [coeff_mul,Finset.sum_eq_single (i,0)]
  · intro z hz hn
    have : z.1 + z.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    rw [h z.1 (by by_contra! h'; exact hn (Prod.ext (by omega) (by omega))), zero_mul]
  · intro hn
    exact (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero _))).elim
theorem ps_row (hp : 7 ≤ p) (f g : (Series p)⟦X⟧)
    (h : ∀ n : ℕ, 0 < n →
      PowerSeries.map (eva (n:ℤ_[p])) f * (coarseLeft p n).1 +
      PowerSeries.map (eva (n:ℤ_[p])) g * (coarseLeft p n).2 = 0) :
    f = 0 ∧ g = 0 := by
  have hw (i : ℕ) : coeff i f = 0 ∧ coeff i g = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      apply left_row hp
      intro n hn
      have hh := congrArg (coeff i) (h n hn)
      rw [map_add,map_zero,vanish_coeff i _ _ (fun j hj => by rw [coeff_map,(ih j hj).1,map_zero]),
        vanish_coeff i _ _ (fun j hj => by rw [coeff_map,(ih j hj).2,map_zero]),
        coeff_map,coeff_map] at hh
      rw [← coarseLeft_zero n hn]
      exact hh
  exact ⟨PowerSeries.ext fun i => (hw i).1.trans (map_zero _).symm,
    PowerSeries.ext fun i => (hw i).2.trans (map_zero _).symm⟩
theorem ps_ext (hp : 7 ≤ p) {A B : Mat (Series p)⟦X⟧}
    (h : ∀ n : ℕ, 0 < n →
      mulV (mapM (PowerSeries.map (eva (n:ℤ_[p]))) A) (coarseLeft p n) =
      mulV (mapM (PowerSeries.map (eva (n:ℤ_[p]))) B) (coarseLeft p n)) : A = B := by
  have row (f g a b : (Series p)⟦X⟧)
      (he : ∀ n : ℕ, 0 < n →
      PowerSeries.map (eva (n:ℤ_[p])) f * (coarseLeft p n).1 +
      PowerSeries.map (eva (n:ℤ_[p])) g * (coarseLeft p n).2 =
      PowerSeries.map (eva (n:ℤ_[p])) a * (coarseLeft p n).1 +
      PowerSeries.map (eva (n:ℤ_[p])) b * (coarseLeft p n).2) : (f,g) = (a,b) := by
    have hh := ps_row hp (f-a) (g-b) (by
      intro n hn
      rw [map_sub,map_sub]
      linear_combination he n hn)
    exact Prod.ext (sub_eq_zero.mp hh.1) (sub_eq_zero.mp hh.2)
  exact Prod.ext (row _ _ _ _ (fun n hn => congrArg Prod.fst (h n hn)))
    (row _ _ _ _ (fun n hn => congrArg Prod.snd (h n hn)))
def back (f : Series p) : Series p :=
  (base p).ofPol (fun n => ((base p).pol n f).comp (Polynomial.X-1)) (by
    intro m n h
    rw [Polynomial.map_comp,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,
        System.down_pol])
lemma ev_back (x : ℤ_[p]) (f : Series p) : ev x (back f) = ev (x-1) f := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [ev_spec,ev_spec,back,System.pol_ofPol,map_sub,map_one]
  erw [Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one]
  rfl
def buildM {R : Type*} [CommRing R] (A : ℕ → Mat R) : Mat R⟦X⟧ :=
  ((PowerSeries.mk (fun i => (A i).1.1),PowerSeries.mk (fun i => (A i).1.2)),
   (PowerSeries.mk (fun i => (A i).2.1),PowerSeries.mk (fun i => (A i).2.2)))
def backM (A : ℕ → Mat (Series p)) (i : ℕ) : Mat (Series p) :=
  ((back (A i).1.1,back (A i).1.2),(back (A i).2.1,back (A i).2.2))
lemma map_build {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : ℕ → Mat R) :
    mapM (PowerSeries.map f) (buildM A) = buildM (fun i => mapM f (A i)) := by
  apply Prod.ext <;> apply Prod.ext <;> apply PowerSeries.ext <;> intro i <;>
    simp only [mapM,buildM,coeff_map,coeff_mk]
lemma map_lift (x : ℤ_[p]) (A : ℕ → Mat (Series p)) :
    mapM (PowerSeries.map (eva x)) (buildM A) = liftMat x A := by
  rw [map_build]
  rfl
lemma map_lift_back (x : ℤ_[p]) (A : ℕ → Mat (Series p)) :
    mapM (PowerSeries.map (eva x)) (buildM (backM A)) = liftMat (x-1) A := by
  rw [map_build]
  simp only [mapM,buildM,backM,eva,RingHom.comp_apply,ev_back]
  rfl
lemma eva_X (n : ℕ) : eva (n:ℤ_[p]) (base p).varX = n := by
  rw [eva,RingHom.comp_apply,ev_X,map_natCast]
set_option maxHeartbeats 700000 in
theorem OnStates.analytic (hp : 7 ≤ p) {A : ℕ → Mat (Series p)} (ha : OnStates A) :
    Link p (C (base p).varX) ((p:(Series p)⟦X⟧)*X) (buildM A) (buildM (backM A)) := by
  apply ps_ext hp
  intro n hn
  simp only [map_smul,map_denSeg,map_mm,map_sh,map_seg,map_numT,map_neg,map_natCast,
    map_mul,map_sub,map_one,map_pow,PowerSeries.map_X,PowerSeries.map_C,eva_X,map_lift_back]
  rw [map_lift]
  exact ha.path n hn
theorem OnStates.integral (hp : 7 ≤ p) {A : ℕ → Mat (Series p)} (ha : OnStates A)
    (x : ℤ_[p]) : Link p (C x) ((p:ℤ_[p]⟦X⟧)*X)
      (buildM fun i => evalM x (A i)) (buildM fun i => evalM (x-1) (A i)) := by
  have h := (ha.analytic hp).map (PowerSeries.map (ev x))
  rw [PowerSeries.map_C,ev_X,map_mul,map_natCast,PowerSeries.map_X,map_build,map_build] at h
  simp only [mapM,backM,ev_back] at h
  exact h
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock AperyTate AperyResidues
noncomputable section
variable {R : Type*} [CommRing R]
def num4 (j : R) : Mat R := ((4*j^2,0),(100*j^4,4*j^2))
def den4 (j : R) : R := 3*j^2
def seg4 (b : R) : ℕ → Mat R
  | 0 => 0
  | i+1 => mm (sh 1)
    (mm (num4 (b+(i+1:ℕ))) (seg b 0 i) + mm (numT (b+(i+1:ℕ)) 0) (seg4 b i))
def denSeg4 (b : R) : ℕ → R
  | 0 => 0
  | i+1 => den4 (b+(i+1:ℕ)) * denSeg b 0 i + denT (b+(i+1:ℕ)) 0 * denSeg4 b i
def Crossing (j p : R) (A B E F : Mat R) : Prop :=
  mm A (numT j 0) = mm (numT j 0) B ∧
  mm E (numT j 0) + p^4 • mm A (num4 j) =
    mm (numT j 0) F + p^4 • mm (num4 j) B
def Between (k : ℕ) (b p : R) (A B E F : Mat R) : Prop :=
  denSeg b 0 k • mm B (sh (p^2)) = mm (seg b 0 k) A ∧
  denSeg b 0 k • mm F (sh (p^2)) + (p^4*denSeg4 b k) • mm B (sh (p^2)) =
    mm (seg b 0 k) E + p^4 • mm (seg4 b k) A
def Fourth (p : R) (E : Mat R) : Prop :=
  p^4 ∣ E.1.1 ∧ p^2 ∣ E.1.2 ∧ p^5 ∣ E.2.1 ∧ p^4 ∣ E.2.2
structure TransportData (p : ℕ) [Fact p.Prime] (A : Mat (Series p)) where
  E : Mat (Series p)
  B : ℤ_[p] → Mat ℤ_[p]
  F : ℤ_[p] → Mat ℤ_[p]
  high : Fourth (p:Series p) E
  initial : (evalM 0 E).2.1 = 0
  edge : ∀ h : ℤ_[p], Crossing (p*h) p (evalM h A) (B h) (evalM h E) (F h)
  interval : ∀ h : ℤ_[p], Between (p-1) (p*(h-1)) p
    (evalM (h-1) A) (B h) (evalM (h-1) E) (F h)
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock AperyTate
noncomputable section
variable {R : Type*} [CommRing R]
def trD (A E : Mat R) : R :=
  A.1.1 * E.2.2 + E.1.1 * A.2.2 - A.1.2 * E.2.1 - E.1.2 * A.2.1
def center (u : R) (A E : Mat R) : Mat R := E - (u * trD A E) • A
def Proj (p : ℕ) (x w : R) (A A' E E' : Mat R) : Prop :=
  let b := (p:R)*(x-1)
  let N := numT (p*x) 0
  let H := num4 (p*x)
  let S := seg b 0 (p-1)
  let Q := seg4 b (p-1)
  let I := sh (-(p:R)^2)
  let d := denSeg b 0 (p-1)
  ∃ c : R, d • (mm E N + w • mm A H) =
    mm N (mm S (mm E' I)) + w • (mm H (mm S (mm A' I)) + mm N (mm Q (mm A' I))) +
      c • mm A N
end
end AperyFrames
end
section
namespace AperyFrames
open AperyBlock AperyHyper PowerSeries Finset
noncomputable section
variable {R : Type*} [CommRing R]
def matCf (i : ℕ) (A : Mat R⟦X⟧) : Mat R :=
  ((coeff i A.1.1,coeff i A.1.2),(coeff i A.2.1,coeff i A.2.2))
theorem matCf_zero (A : Mat R⟦X⟧) : matCf 0 A = mapM constantCoeff A := by
  simp only [matCf,mapM,coeff_zero_eq_constantCoeff_apply]
theorem Link.zero {p : ℕ} {x : R} {A B : Mat R⟦X⟧}
    (h : Link p (C x) ((p:R⟦X⟧)*X) A B) :
    Link p x 0 (matCf 0 A) (matCf 0 B) := by
  rw [matCf_zero,matCf_zero]
  simpa only [constantCoeff_C,map_mul,constantCoeff_X,mul_zero] using h.map constantCoeff
private theorem cf_add (A B : Mat R⟦X⟧) (i : ℕ) :
    matCf i (A+B) = matCf i A + matCf i B := by
  simp only [matCf,Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
private theorem cmm_left (A : Mat R) (B : Mat R⟦X⟧) (i : ℕ) :
    matCf i (mm (mapM C A) B) = mm A (matCf i B) := by
  simp only [matCf,mm,mapM,map_add,coeff_C_mul]
private theorem cmm_right (A : Mat R⟦X⟧) (B : Mat R) (i : ℕ) :
    matCf i (mm A (mapM C B)) = mm (matCf i A) B := by
  simp only [matCf,mm,mapM,map_add,coeff_mul_C]
private theorem cf_smul0 (d : R⟦X⟧) (A : Mat R⟦X⟧) :
    matCf 0 (d • A) = constantCoeff d • matCf 0 A := by
  rw [matCf_zero,matCf_zero,map_smul]
private theorem cf_smul4 (t : R) (A : Mat R⟦X⟧) (i : ℕ) (hi : i ≤ 4) :
    matCf i (((C t * X)^4) • A) = (if i=4 then t^4 else 0) • matCf 0 A := by
  rw [mul_pow,← map_pow]
  by_cases h : i=4
  · subst i
    simp only [matCf,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_assoc,
      coeff_C_mul,coeff_X_pow_mul',le_refl,if_true,tsub_self,Prod.smul_mk]
  · have hi' : ¬ 4 ≤ i := by omega
    simp only [matCf,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_assoc,
      coeff_C_mul,coeff_X_pow_mul',hi',if_false,mul_zero,h,zero_smul]
    rfl
private theorem caddmm (A B D : Mat R) : mm (A+B) D = mm A D + mm B D := by
  simp only [mm,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> constructor <;> ring
private theorem cmmadd (A B D : Mat R) : mm A (B+D) = mm A B + mm A D := by
  simp only [mm,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> constructor <;> ring
private theorem csmulmm (t : R) (A B : Mat R) : mm (t • A) B = t • mm A B := by
  simp only [mm,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  constructor <;> constructor <;> ring
private theorem cmmsmul (t : R) (A B : Mat R) : mm A (t • B) = t • mm A B := by
  simp only [mm,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  constructor <;> constructor <;> ring
private theorem exact_num (j t : R) :
    numT j t = numT j 0 + t^4 • num4 j := by
  simp only [numT,num4,AperyHyper.diag,discriminant,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> constructor <;> ring
private theorem cf_num_left (j t : R) (A : Mat R⟦X⟧) (i : ℕ) (hi : i ≤ 4) :
    matCf i (mm (numT (C j) (C t*X)) A) =
      mm (numT j 0) (matCf i A) + (if i=4 then t^4 else 0) • mm (num4 j) (matCf 0 A) := by
  have h : mapM C (num4 j) = num4 (C j) := by simp [num4,mapM,map_ofNat]
  have e : mapM C (numT j 0) = numT (C j) 0 := by rw [map_numT,map_zero]
  rw [exact_num,← h,← e,caddmm,csmulmm,cf_add,cmm_left,cf_smul4 _ _ _ hi,cmm_left]
private theorem cf_num_right (j t : R) (A : Mat R⟦X⟧) (i : ℕ) (hi : i ≤ 4) :
    matCf i (mm A (numT (C j) (C t*X))) =
      mm (matCf i A) (numT j 0) + (if i=4 then t^4 else 0) • mm (matCf 0 A) (num4 j) := by
  have h : mapM C (num4 j) = num4 (C j) := by simp [num4,mapM,map_ofNat]
  have e : mapM C (numT j 0) = numT (C j) 0 := by rw [map_numT,map_zero]
  rw [exact_num,← h,← e,cmmadd,cmmsmul,cf_add,cmm_right,cf_smul4 _ _ _ hi,cmm_right]
private theorem cf_seg_left (b t : R) (A : Mat R⟦X⟧) (i : ℕ) (hi : i ≤ 4) (k : ℕ) :
    matCf i (mm (seg (C b) (C t*X) k) A) =
      mm (seg b 0 k) (matCf i A) + (if i=4 then t^4 else 0) • mm (seg4 b k) (matCf 0 A) := by
  have h : mapM C (sh (1:R)) = sh 1 := by rw [map_sh,map_one]
  induction k with
  | zero =>
    have z : mm 0 (matCf 0 A) = 0 := by simp [mm]
    rw [seg,seg4,seg,z,smul_zero,add_zero,← h,cmm_left]
  | succ k ih =>
    have e : matCf 0 (mm (seg (C b) (C t*X) k) A) =
        mm (seg b 0 k) (matCf 0 A) := by
      simp only [matCf_zero,map_mm,map_seg,constantCoeff_C,map_mul,constantCoeff_X,mul_zero]
    have eq : C b+((k+1:ℕ):R⟦X⟧) = C (b+((k+1:ℕ):R)) := by rw [map_add,map_natCast]
    rw [seg,seg4,seg,eq,mm_assoc,mm_assoc,← h,cmm_left,cf_num_left _ _ _ i hi,e,ih]
    simp only [mm_assoc,cmmadd,cmmsmul,caddmm,smul_add]
    rw [add_assoc,add_comm (_ • _) (_ • _)]
private theorem cf_smul {A : Mat R⟦X⟧} (d : R⟦X⟧) {i : ℕ} (hi : 0 < i)
    (hu : ∀ j : ℕ, 0 < j → j < i → ∃ c : R, matCf j A = c • matCf 0 A) :
    ∃ c : R, matCf i (d • A) = constantCoeff d • matCf i A + c • matCf 0 A := by
  obtain _|i := i
  · omega
  have hc : ∀ j : ℕ, ∃ c : R, j ≤ i → matCf j A = c • matCf 0 A := by
    intro j
    by_cases hj : j = 0
    · exact ⟨1,by rw [hj,one_smul]; exact fun _ => rfl⟩
    by_cases hk : j ≤ i
    · obtain ⟨c,hh⟩ := hu _ (Nat.pos_of_ne_zero hj) (Nat.lt_succ_of_le hk)
      exact ⟨c,fun _ => hh⟩
    · exact ⟨0,fun h => (hk h).elim⟩
  choose c hc using hc
  let v := ∑ t ∈ antidiagonal i, coeff (t.1+1) d * c t.2
  have hw (f : R⟦X⟧) (hf : ∀ j, j ≤ i → coeff j f = c j * coeff 0 f) :
      coeff (i+1) (d*f) = constantCoeff d * coeff (i+1) f + v * coeff 0 f := by
    rw [coeff_mul,Nat.sum_antidiagonal_succ,coeff_zero_eq_constantCoeff_apply]
    congr 1
    unfold v
    rw [sum_mul]
    apply sum_congr rfl
    intro t ht
    rw [hf _ (by have := mem_antidiagonal.mp ht; omega),mul_assoc]
  have hc' (j : ℕ) (hj : j ≤ i) := hc j hj
  simp only [matCf,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq] at hc'
  refine ⟨v,?_⟩
  simp only [matCf,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq]
  exact ⟨⟨hw _ (fun j h => (hc' j h).1.1),hw _ (fun j h => (hc' j h).1.2)⟩,
    ⟨hw _ (fun j h => (hc' j h).2.1),hw _ (fun j h => (hc' j h).2.2)⟩⟩
theorem Link.proj {p : ℕ} {x : R} {A B : Mat R⟦X⟧}
    (h : Link p (C x) ((p:R⟦X⟧)*X) A B) {i : ℕ} (hi : 0 < i) (hi4 : i ≤ 4)
    (hu : ∀ j : ℕ, 0 < j → j < i → ∃ c : R, matCf j A = c • matCf 0 A) :
    Proj p x (if i=4 then (p:R)^4 else 0)
      (matCf 0 A) (matCf 0 B) (matCf i A) (matCf i B) := by
  let b := (p:R)*(x-1)
  let I := sh (-(p:R)^2)
  let d := denSeg (C b) (C (p:R)*X) (p-1)
  let N := numT (C ((p:R)*x)) (C (p:R)*X)
  let S := seg (C b) (C (p:R)*X) (p-1)
  have e : mm (d • A) N = mm N (mm S (mm B (mapM C I))) := by
    simp only [N,S,d,b,I,csmulmm,map_sh,map_mul,map_natCast,map_sub,map_one,map_neg,map_pow]
    exact h
  obtain ⟨c,hc⟩ := cf_smul d hi hu
  have ed : constantCoeff d = denSeg b 0 (p-1) := by
    simp only [d,map_denSeg,constantCoeff_C,map_mul,constantCoeff_X,mul_zero]
  have he := congrArg (matCf i) e
  unfold N S at he
  rw [cf_num_right _ _ _ i hi4,cf_num_left _ _ _ i hi4,hc,cf_smul0,ed,
    cf_seg_left _ _ _ i hi4,cf_seg_left _ _ _ 0 (by decide : 0 ≤ 4),
    if_neg (by decide : (0:ℕ) ≠ 4),zero_smul,add_zero,cmm_right,cmm_right] at he
  refine ⟨-c,?_⟩
  simp only [caddmm,csmulmm,cmmadd,cmmsmul] at he
  rw [neg_smul,← sub_eq_add_neg,eq_sub_iff_add_eq,smul_add,smul_add,
    smul_comm (denSeg _ _ _) (if i=4 then (p:R)^4 else 0)]
  rw [add_assoc,add_comm (_ • _) (c • _),← add_assoc,he]
  rw [add_assoc,add_comm (_ • _) (_ • _)]
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock AperyTate
noncomputable section
section
variable {R : Type*} [CommRing R]
theorem low_mm_left (A B C : Mat R) (c : R) :
    mm (A - c • B) C = mm A C - c • mm B C := by
  simp only [mm,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,
    Prod.snd_sub,Prod.mk_sub_mk,Prod.mk.injEq]
  constructor <;> constructor <;> ring
theorem low_mm_right (A B C : Mat R) (c : R) :
    mm A (B - c • C) = mm A B - c • mm A C := by
  simp only [mm,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,
    Prod.snd_sub,Prod.mk_sub_mk,Prod.mk.injEq]
  constructor <;> constructor <;> ring
theorem Link.low_sub {p : ℕ} {x t : R} {A A' E E' : Mat R}
    (he : Link p x t E E') (ha : Link p x t A A') (c : R) :
    Link p x t (E - c • A) (E' - c • A') := by
  unfold Link at *
  rw [low_mm_left,low_mm_left,low_mm_right,low_mm_right,smul_sub,
    smul_comm _ c,he,ha]
theorem low_trD (A E : Mat R) (c : R) :
    trD A (E - c • A) = trD A E - 2*c*detM A := by
  simp only [trD,detM,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
  ring
theorem center_trace {A E : Mat R} {u : R} (ha : detM A = 1) (hu : 2*u=1) :
    trD A (center u A E) = 0 := by
  rw [center,low_trD,← mul_assoc 2 u,hu,one_mul,ha,mul_one,sub_self]
theorem low_trD_high {A E : Mat R} {p : R} (he : Fourth p E) (ha : p^5 ∣ A.2.1) :
    p^4 ∣ trD A E := by
  obtain ⟨h11,_,h21,h22⟩ := he
  have h : p^4 ∣ p^5 := pow_dvd_pow p (by decide)
  exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right h22 _) (dvd_mul_of_dvd_left h11 _))
    (dvd_mul_of_dvd_right (h.trans h21) _)) (dvd_mul_of_dvd_right (h.trans ha) _)
theorem low_center_high {A E : Mat R} {p : R} (he : Fourth p E) (ha : p^5 ∣ A.2.1) (u : R) :
    Fourth p (center u A E) := by
  have hd : p^4 ∣ u * trD A E := dvd_mul_of_dvd_right (low_trD_high he ha) _
  have hs : p^2 ∣ u * trD A E := (pow_dvd_pow p (by decide : 2 ≤ 4)).trans hd
  simp only [Fourth,center,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨dvd_sub he.1 (dvd_mul_of_dvd_left hd _),dvd_sub he.2.1 (dvd_mul_of_dvd_left hs _),
    dvd_sub he.2.2.1 (dvd_mul_of_dvd_right ha _),dvd_sub he.2.2.2 (dvd_mul_of_dvd_left hd _)⟩
end
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem center_high {U : ℕ → Mat (Series p)} (h : ∀ i, WeightedMat p i (U i)) (u : Series p) :
    Fourth (p:Series p) (center u (U 0) (U 4)) := by
  apply low_center_high _ (h 0).2.2.1
  simpa [WeightedMat,Fourth] using h 4
theorem low_eval_sub (x : ℤ_[p]) (A E : Mat (Series p)) (c : Series p) :
    evalM x (E - c • A) = evalM x E - ev x c • evalM x A := by
  simp only [evalM,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,
    Prod.snd_sub,map_sub,map_mul,Prod.mk_sub_mk]
theorem low_zero_of_unique
    (unique : ∀ {M : Mat (Series p)}, (∀ h : ℤ_[p], Link p h 0 (evalM h M) (evalM (h-1) M)) →
      mulV (evalM 0 M) (1,0) = 0 → M = 0)
    {A E : Mat (Series p)} (hd : detM A = 1)
    (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (ho : evalM 0 A = eyeM ℤ_[p])
    (he : ∀ h : ℤ_[p], Link p h 0 (evalM h E) (evalM (h-1) E))
    (he0 : (evalM 0 E).2.1 = 0) (htr : trD A E = 0) : E = 0 := by
  let v := (evalM 0 E).1.1
  let c := (base p).const (embed p v)
  have hc (x : ℤ_[p]) : ev x c = v := by
    unfold c
    rw [ev,RingHom.comp_apply,System.subst_const,read_embed]
  have hh : E - c • A = 0 := by
    apply unique
    · intro h
      rw [low_eval_sub,low_eval_sub,hc,hc]
      exact (he h).low_sub (ht h) v
    · rw [low_eval_sub,hc,ho]
      apply Prod.ext <;> simp [mulV,eyeM,v,he0]
  have hc' := low_trD A E c
  rw [hh,htr,hd,mul_one,show trD A 0 = 0 by simp [trD]] at hc'
  have hc'' := congrArg (ev (0:ℤ_[p])) hc'
  rw [map_zero,map_sub,map_zero,map_mul,map_ofNat,hc,eq_comm,sub_eq_zero,eq_comm] at hc''
  have hv : v = 0 := (mul_eq_zero.mp hc'').resolve_left (by norm_num)
  have hcz : c = 0 := by simp [c,hv]
  simpa [hcz] using hh
end
end AperyFrames
end
section
namespace AperyFrames
open AperyBlock AperyTate
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem low_zero (hp : 7 ≤ p) {A E : Mat (Series p)}
    (ht : ∀ h : ℤ_[p], Link p h 0 (evalM h A) (evalM (h-1) A))
    (ho : evalM 0 A = eyeM ℤ_[p])
    (he : ∀ h : ℤ_[p], Link p h 0 (evalM h E) (evalM (h-1) E))
    (he0 : (evalM 0 E).2.1 = 0) (htr : trD A E = 0) : E = 0 :=
  low_zero_of_unique (fun {_} => hom_unique hp) (det_one hp ht ho) ht ho he he0 htr
end
end AperyFrames
end
section
namespace AperyFrames
open PowerSeries AperyTate AperyBlock AperyEdges AperyHyper
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ℕ → Mat (Series p)}
theorem OnStates.origin_fix (ha : OnStates A) :
    let d := C ((10:ℚ_[p])*p^2)*X^2
    mulV (liftMat 0 A) (1,d) = (1,d) := by
  have hf := ha 0
  rw [Nat.cast_zero,mul_zero,state_zero _ _ (recip.eq_1 _),
    state_zero _ _ (recip.eq_1 _)] at hf
  have he : C ((10:ℚ_[p])*p^2)*X^2 = 10*((p:ℚ_[p]⟦X⟧)*X)^2 := by
    simp [mul_pow,map_ofNat,mul_assoc]
  dsimp only
  rw [he]
  rw [show dilate (p:ℚ_[p]⟦X⟧) (1,10*X^2) = (1,10*((p:ℚ_[p]⟦X⟧)*X)^2) by
    simp only [dilate,Prod.mk.injEq,true_and]; ring] at hf
  exact hf
theorem OnStates.origin_coeff (ha : OnStates A) (i : ℕ) :
    let d := (10:ℚ_[p])*(p:ℚ_[p])^2
    (((evalM 0 (A i)).1.1:ℚ_[p]) +
      d*(if 2 ≤ i then ((evalM 0 (A (i-2))).1.2:ℚ_[p]) else 0) =
      (if i=0 then 1 else 0)) ∧
    (((evalM 0 (A i)).2.1:ℚ_[p]) +
      d*(if 2 ≤ i then ((evalM 0 (A (i-2))).2.2:ℚ_[p]) else 0) =
      (if i=2 then d else 0)) := by
  have hf := ha.origin_fix
  simp only [mulV,mul_one,Prod.mk.injEq] at hf
  have h₁ := congrArg (coeff i) hf.1
  have h₂ := congrArg (coeff i) hf.2
  rw [mul_comm _ (C _ * X^2),mul_assoc,map_add,coeff_C_mul,coeff_X_pow_mul',coeff_one] at h₁
  rw [mul_comm _ (C _ * X^2),mul_assoc,map_add,coeff_C_mul,coeff_X_pow_mul',
    coeff_C_mul_X_pow] at h₂
  simp only [liftMat,coeff_liftSeries] at h₁ h₂
  exact ⟨h₁,h₂⟩
theorem OnStates.origin_low_all (ha : OnStates A)
    (ho : evalM 0 (A 0) = eyeM ℤ_[p]) {i : ℕ} (hi : 0 < i)
    (h : ∀ j : ℕ, 0 < j → j < i → ∃ c : ℤ_[p], evalM 0 (A j) = c • eyeM ℤ_[p]) :
    (evalM 0 (A i)).2.1 = 0 := by
  have hs (j : ℕ) (hj : j < i) : ∃ c : ℤ_[p], evalM 0 (A j) = c • eyeM ℤ_[p] := by
    by_cases h0 : j = 0
    · exact ⟨1,by rw [h0,ho,one_smul]⟩
    exact h j (Nat.pos_of_ne_zero h0) hj
  have hd (j : ℕ) (hj : j < i) : ((evalM 0 (A j)).2.2:ℚ_[p]) = if j=0 then 1 else 0 := by
    have hf := (ha.origin_coeff j).1
    obtain ⟨c,hc⟩ := hs j hj
    obtain ⟨d,he⟩ := hs (j-2) (by omega)
    rw [hc,he] at hf
    rw [hc]
    simpa [eyeM] using hf
  have hf := (ha.origin_coeff i).2
  rw [hd (i-2) (by omega)] at hf
  apply PadicInt.ext
  rw [PadicInt.coe_zero]
  split_ifs at hf <;> first | omega | simpa using hf
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock AperyTate AperyResidues
noncomputable section
namespace Interval
variable {R : Type*} [CommRing R]
lemma add_A (A B : Mat R) (v : Vec R) :
    mulV (A + B) v = mulV A v + mulV B v := by
  simp only [mulV,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> ring
lemma add_V (A : Mat R) (v w : Vec R) :
    mulV A (v+w) = mulV A v + mulV A w := by
  simp only [mulV,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> ring
lemma cancel_scale {c : R} (hc : IsUnit c) {v w : Vec R} (h : c • v = c • w) : v = w := by
  apply Prod.ext
  · exact hc.mul_left_cancel (congrArg Prod.fst h)
  · exact hc.mul_left_cancel (congrArg Prod.snd h)
lemma edge (j : R) (X : Vec R) :
    mulV (numT j 0) (L j X) = denT j 0 • U j X := by
  apply Prod.ext <;>
    simp only [mulV,numT,denT,L,U,AperyHyper.plus,AperyHyper.minus,AperyHyper.diag,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
lemma edge4 {j : R} {X v w : Vec R} (h : Tangent j X v w) :
    mulV (numT j 0) v + mulV (num4 j) (L j X) =
      denT j 0 • w + den4 j • U j X := by
  apply Prod.ext <;>
    simp only [mulV,numT,denT,L,U,AperyHyper.plus,AperyHyper.minus,AperyHyper.diag,num4,den4,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination j^2*h.1
  · linear_combination 11*j^4*h.1 - 2*j^4*h.2
lemma tangent_exists {j : R} (h2 : IsUnit (2:R)) (hj : IsUnit j)
    (X v : Vec R) : ∃ w : Vec R, Tangent j X v w := by
  have hu := h2.mul (hj.pow 4)
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (hj.pow 2)
  let x := a*(j^2*(v.2+11*j^2*v.1)-3*X.1+4*X.2)
  refine ⟨(x, j^2*(11*x+2*v.1) + b*(4*X.1+3*X.2)),?_,?_⟩
  · dsimp only [x]
    linear_combination -(j^2*(v.2+11*j^2*v.1)-3*X.1+4*X.2)*ha
  · dsimp only
    linear_combination (4*X.1+3*X.2)*hb
def right (R : Type*) [CommRing R] (m : ℕ) := U (m:R) (pt R m)
lemma chain (m : ℕ) : shear 1 (right R m) = L ((m+1:ℕ):R) (pt R (m+1)) :=
  (pt_chain R (m+1) m (by omega)).symm
lemma seg0 (b k : ℕ) :
    mulV (seg (b:R) 0 k) (right R b) = denSeg (b:R) 0 k • shear 1 (right R (b+k)) := by
  induction k with
  | zero => rw [seg,denSeg,mulV_sh,one_smul,Nat.add_zero]
  | succ k ih =>
    rw [seg,denSeg,mmV,mmV,ih,chain,← Nat.cast_add,← Nat.add_assoc,mulV_smul,
      edge,mulV_smul,mulV_smul,mulV_sh,← mul_smul,mul_comm]
    rfl
end Interval
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock AperyTate AperyResidues
noncomputable section
namespace Interval
variable {R : Type*} [CommRing R]
variable {p : ℕ} [Fact p.Prime]
lemma unit_num {n : ℕ} (hn : ¬p ∣ n) : IsUnit (n:ℤ_[p]) := by
  rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
lemma unit2 (hp : 7 ≤ p) : IsUnit (2:ℤ_[p]) := by
  simpa using unit_num (p:=p) (n:=2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
omit [Fact p.Prime] in
lemma internal (h i : ℕ) (hi : i < p-1) : ¬ p ∣ p*h+i+1 := by
  rw [Nat.add_assoc,Nat.dvd_add_right (dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
lemma unit_den (hp : 7 ≤ p) (h k : ℕ) (hk : k ≤ p-1) :
    IsUnit (denSeg ((p*h:ℕ):ℤ_[p]) 0 k) := by
  induction k with
  | zero => rw [denSeg]; exact isUnit_one
  | succ k ih =>
    have hu := unit_num (internal h k hk)
    rw [denSeg,← Nat.cast_add,← Nat.add_assoc]
    apply IsUnit.mul _ (ih (by omega))
    have hd (j : ℤ_[p]) : denT j 0 = 2*j^6 := by
      simp only [denT,AperyHyper.plus]
      ring
    rw [hd]
    exact (unit2 hp).mul (hu.pow 6)
lemma initial_exists {E : Mat (Series p)} (he : Fourth (p:Series p) E)
    (h : ℕ) : ∃ w : Vec ℤ_[p], (p:ℤ_[p])^4 • w =
      mulV (evalM (h:ℤ_[p]) E) (U ((p:ℤ_[p])*h) (pt ℤ_[p] h)) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := he
  let u := ev (h:ℤ_[p])
  let X := pt ℤ_[p] h
  let z := (h:ℤ_[p])^2 * (11*X.1+2*X.2)
  refine ⟨(u a*X.1+u b*z,(p:ℤ_[p])*u c*X.1+(p:ℤ_[p])^2*u d*z),?_⟩
  apply Prod.ext <;>
    simp only [mulV,evalM,U,ha,hb,hc,hd,u,X,z,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      map_mul,map_pow,map_natCast] <;> ring
def fill (hp : 7 ≤ p) (w : ℕ → Vec ℤ_[p]) : ℕ → Vec ℤ_[p]
  | 0 => w 0
  | j+1 => if h : p ∣ j+1 then w ((j+1)/p)
    else Classical.choose (tangent_exists (unit2 hp) (unit_num h) (pt ℤ_[p] (j+1))
      (shear 1 (fill hp w j)))
lemma fill_at (hp : 7 ≤ p) (w : ℕ → Vec ℤ_[p]) (h : ℕ) : fill hp w (p*h) = w h := by
  have aux (n : ℕ) (hd : p ∣ n) : fill hp w n = w (n/p) := by
    cases n with
    | zero => rw [fill,Nat.zero_div]
    | succ n => rw [fill,dif_pos hd]
  rw [aux _ (dvd_mul_right p h),Nat.mul_div_cancel_left _ (by omega)]
lemma fill_unit (hp : 7 ≤ p) (w : ℕ → Vec ℤ_[p]) (j : ℕ) (hj : 0 < j) (hd : ¬ p ∣ j) :
    Tangent (j:ℤ_[p]) (pt ℤ_[p] j) (shear 1 (fill hp w (j-1))) (fill hp w j) := by
  obtain _|j := j
  · omega
  rw [Nat.succ_sub_one,fill.eq_2,dif_neg hd]
  exact Classical.choose_spec _
end Interval
end
end AperyFrames
end
section
namespace AperyFrames
open AperyBlock
noncomputable section
variable {R : Type*} [CommRing R]
namespace CenterCalc
theorem d_add (A B D : Mat R) : trD A (B + D) = trD A B + trD A D := by
  simp only [trD, Prod.fst_add, Prod.snd_add]; ring
theorem d_scale (A B : Mat R) (c : R) : trD A (c • B) = c * trD A B := by
  simp only [trD, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem scale_d (A B : Mat R) (c : R) : trD (c • A) B = c * trD A B := by
  simp only [trD, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem d_self (A : Mat R) : trD A A = 2 * detM A := by
  simp only [trD, detM]; ring
theorem d_left (A B D : Mat R) : trD (mm A B) (mm D B) = trD A D * detM B := by
  simp only [trD, mm, detM]; ring
theorem d_right (A B D : Mat R) : trD (mm A B) (mm A D) = detM A * trD B D := by
  simp only [trD, mm, detM]; ring
theorem edge_det (j : R) : detM (numT j 0) = -(denT j 0)^2 := by
  simp only [detM,numT,denT,AperyHyper.plus,AperyHyper.minus,AperyHyper.diag]; ring
theorem edge_der (j : R) : trD (numT j 0) (num4 j) = -2*denT j 0*den4 j := by
  simp only [trD,numT,num4,denT,den4,AperyHyper.plus,AperyHyper.minus,AperyHyper.diag]; ring
theorem seg_form (b : R) (k : ℕ) :
    detM (seg b 0 k) = (-1:R)^k * denSeg b 0 k ^ 2 ∧
    trD (seg b 0 k) (seg4 b k) = (-1:R)^k * 2 * denSeg b 0 k * denSeg4 b k := by
  induction k with
  | zero => simp [seg,denSeg,seg4,denSeg4,det_sh,trD]
  | succ k ih =>
    rw [seg,denSeg,seg4,denSeg4,det_mm,det_sh,det_mm,edge_det,ih.1,
      d_right,det_sh,d_add,d_left,d_right,edge_der,ih.1,edge_det,ih.2,pow_succ]
    constructor <;> ring
end CenterCalc
theorem det_seg_zero (b : R) (k : ℕ) : detM (seg b 0 k) = (-1:R)^k * denSeg b 0 k ^ 2 :=
  (CenterCalc.seg_form b k).1
theorem trD_seg_zero (b : R) (k : ℕ) :
    trD (seg b 0 k) (seg4 b k) = (-1:R)^k * 2 * denSeg b 0 k * denSeg4 b k :=
  (CenterCalc.seg_form b k).2
namespace CenterCalc
theorem d_LHS (d w : R) (A E N H : Mat R) (ha : detM A = 1) :
    trD (d • mm A N) (d • (mm E N + w • mm A H)) =
      d^2 * (trD A E * detM N + w * trD N H) := by
  rw [scale_d,d_scale,d_add,d_scale,d_left,d_right,ha]
  ring
theorem d_RHS (c d w : R) (A A' E' N H S Q I : Mat R) (ha : detM A = 1)
    (ha' : detM A' = 1) (hi : detM I = 1)
    (hl : d • mm A N = mm N (mm S (mm A' I))) :
    trD (mm N (mm S (mm A' I))) (mm N (mm S (mm E' I)) +
      w • (mm H (mm S (mm A' I)) + mm N (mm Q (mm A' I))) + c • mm A N) =
    detM N * detM S * trD A' E' + w * (trD N H * detM S + detM N * trD S Q) +
      c * d * 2 * detM N := by
  rw [d_add,d_scale _ _ c,← hl,scale_d _ (mm A N),d_self,det_mm,ha,hl]
  rw [d_add,d_scale,d_add,d_right,d_right,d_left,d_left,d_right,d_left,
    det_mm,det_mm,ha',hi]
  ring
variable [IsDomain R]
theorem seg_data {d e r : R} {A A' N S Q I : Mat R}
    (hs : detM S = r * d^2) (hq : trD S Q = r * 2 * d * e)
    (hn : detM N ≠ 0) (hd : d ≠ 0) (ha : detM A = 1) (ha' : detM A' = 1)
    (hi : detM I = 1) (hl : d • mm A N = mm N (mm S (mm A' I))) :
    detM S = d^2 ∧ trD S Q = 2 * d * e := by
  have he := congrArg detM hl
  rw [det_smul,det_mm,ha,det_mm,det_mm,det_mm,ha',hi,one_mul,one_mul,mul_one,
    mul_comm _ (detM N)] at he
  have hsd : detM S = d^2 := (mul_left_cancel₀ hn he).symm
  have hr := mul_right_cancel₀ (pow_ne_zero 2 hd)
    (show r * d^2 = 1 * d^2 by rw [← hs,hsd,one_mul])
  rw [hr,one_mul] at hq
  exact ⟨hsd,hq⟩
theorem scalar {c d e w u : R} {A A' E E' N H S Q I : Mat R}
    (hn : detM N ≠ 0) (hd : d ≠ 0) (ha : detM A = 1) (ha' : detM A' = 1)
    (hi : detM I = 1) (hs : detM S = d^2) (hq : trD S Q = 2 * d * e)
    (hu : 2*u = 1)
    (hl : d • mm A N = mm N (mm S (mm A' I)))
    (h : d • (mm E N + w • mm A H) =
      mm N (mm S (mm E' I)) + w • (mm H (mm S (mm A' I)) + mm N (mm Q (mm A' I))) +
      c • mm A N) :
    c - d * (u * trD A E) = -(w * e) - (u * trD A' E') * d := by
  have deriv := d_LHS d w A E N H ha
  rw [hl,h,d_RHS c d w A A' E' N H S Q I ha ha' hi hl,hs,hq] at deriv
  have reduced : d * trD A E = d * trD A' E' + 2 * w * e + 2 * c := by
    apply mul_left_cancel₀ (mul_ne_zero hd hn)
    linear_combination -deriv
  linear_combination -u * reduced - (c + w*e) * hu
end CenterCalc
namespace CenterCalc
theorem mul_cent (A E N : Mat R) (u : R) :
    mm (center u A E) N = mm E N - (u*trD A E) • mm A N := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [mm,center,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    ring
theorem mul_diff (N A E : Mat R) (u : R) :
    mm N (E - u • A) = mm N E - u • mm N A := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [mm,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    ring
theorem adjust {c d a a' e : R} {X Y V K P : Mat R}
    (hs : c - d*a = e - a'*d)
    (h : d • (X + V) = Y + K + c • P) :
    d • (X - a • P + V) = Y - a' • (d • P) + K + e • P := by
  rw [sub_add_eq_add_sub,smul_sub,h,← mul_smul,← mul_smul,add_sub_assoc,
    ← sub_smul,hs,sub_smul,← add_sub_assoc,sub_add_eq_add_sub,sub_add_eq_add_sub]
end CenterCalc
open CenterCalc in
theorem Proj.centered [IsDomain R] [CharZero R] {p : ℕ} {x u w : R}
    {A A' E E' : Mat R} (h : Proj p x w A A' E E') (hl : Link p x 0 A A')
    (hu : 2*u=1) (hj : (p:R)*x ≠ 0) (hd : IsUnit (denSeg ((p:R)*(x-1)) 0 (p-1)))
    (ha : detM A=1) (ha' : detM A'=1) :
    let b := (p:R)*(x-1)
    let N := numT (p*x) 0
    let H := num4 (p*x)
    let S := seg b 0 (p-1)
    let Q := seg4 b (p-1)
    let I := sh (-(p:R)^2)
    let d := denSeg b 0 (p-1)
    d • (mm (center u A E) N + w • mm A H) =
      mm N (mm S (mm (center u A' E') I)) +
      w • (mm H (mm S (mm A' I)) + mm N (mm Q (mm A' I))) +
      (-(w*denSeg4 b (p-1))) • mm A N := by
  obtain ⟨c,h⟩ := h
  have hn : detM (numT ((p:R)*x) 0) ≠ 0 := by
    have he : denT ((p:R)*x) 0 = 2 * ((p:R)*x)^6 := by
      unfold denT AperyHyper.plus
      ring
    rw [edge_det,he]
    exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hj)))
  obtain ⟨hs,hq⟩ := seg_data (det_seg_zero _ _) (trD_seg_zero _ _) hn hd.ne_zero
    ha ha' (det_sh _) hl
  have hc := scalar hn hd.ne_zero ha ha' (det_sh _) hs hq hu hl h
  dsimp only
  rw [mul_cent,mul_cent,mul_diff,mul_diff,← hl]
  exact adjust hc h
end
end AperyFrames
end
section
namespace AperyFrames
open AperyBlock
noncomputable section
variable {R : Type*} [CommRing R]
theorem Proj.centered_all [IsDomain R] [CharZero R] {p : ℕ} {x u w : R}
    {A A' E E' : Mat R} (h : Proj p x w A A' E E') (hl : Link p x 0 A A')
    (hu : 2*u=1) (hd : IsUnit (denSeg ((p:R)*(x-1)) 0 (p-1)))
    (ha : detM A=1) (ha' : detM A'=1) :
    let b := (p:R)*(x-1)
    let N := numT (p*x) 0
    let H := num4 (p*x)
    let S := seg b 0 (p-1)
    let Q := seg4 b (p-1)
    let I := sh (-(p:R)^2)
    let d := denSeg b 0 (p-1)
    d • (mm (center u A E) N + w • mm A H) =
      mm N (mm S (mm (center u A' E') I)) +
      w • (mm H (mm S (mm A' I)) + mm N (mm Q (mm A' I))) +
      (-(w*denSeg4 b (p-1))) • mm A N := by
  by_cases hj : (p:R)*x = 0
  · have hN : numT ((p:R)*x) 0 = 0 := by
      simp [hj,numT,AperyHyper.plus,AperyHyper.minus,AperyHyper.diag]
    have hH : num4 ((p:R)*x) = 0 := by simp [hj,num4]
    have hz (Z : Mat R) : mm 0 Z = 0 := by simp [mm]
    have hz' (Z : Mat R) : mm Z 0 = 0 := by simp [mm]
    simp only [hN,hH,hz,hz',smul_zero,add_zero]
  exact h.centered hl hu hj hd ha ha'
theorem Proj.hom_link [IsDomain R] [CharZero R] {p : ℕ} {x u : R}
    {A A' E E' : Mat R} (h : Proj p x 0 A A' E E') (hl : Link p x 0 A A')
    (hu : 2*u=1) (hd : IsUnit (denSeg ((p:R)*(x-1)) 0 (p-1)))
    (ha : detM A=1) (ha' : detM A'=1) :
    Link p x 0 (center u A E) (center u A' E') := by
  simpa only [Link,zero_mul,neg_zero,zero_smul,add_zero] using
    h.centered_all hl hu hd ha ha'
end
end AperyFrames
end
section
namespace AperyFrames
open AperyBlock
noncomputable section
variable {R : Type*} [CommRing R]
namespace CenterCalc
theorem add_r (A B C : Mat R) : mm A (B+C) = mm A B + mm A C := by
  simp only [mm,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> constructor <;> ring
theorem add_l (A B C : Mat R) : mm (A+B) C = mm A C + mm B C := by
  simp only [mm,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> constructor <;> ring
theorem sc_r (a : R) (A B : Mat R) : mm A (a • B) = a • mm A B := by
  simp only [mm,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  constructor <;> constructor <;> ring
theorem sc_l (a : R) (A B : Mat R) : mm (a • A) B = a • mm A B := by
  simp only [mm,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  constructor <;> constructor <;> ring
theorem undo_sh (A : Mat R) (t : R) : mm (mm A (sh (-t))) (sh t) = A := by
  apply Prod.ext <;> apply Prod.ext <;> simp only [mm,sh] <;> ring
theorem mat_div {d : R} (hd : IsUnit d) (A : Mat R) : ∃ B, d • B = A := by
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp hd
  exact ⟨q • A,by rw [← mul_smul,hq,one_smul]⟩
theorem mat_cancel {d : R} (hd : IsUnit d) {A B : Mat R} (h : d • A = d • B) : A = B := by
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp hd
  have hh := congrArg (fun M : Mat R => q • M) h
  rw [← mul_smul,← mul_smul,mul_comm q,hq,one_smul,one_smul] at hh
  exact hh
theorem decompose {d v w : R} {N H A S T C : Mat R} (hd : IsUnit d)
    (hl : d • A = mm N C) {X : Mat R}
    (h : d • X = mm N S + w • (mm H C + mm N T) + (-v) • A) :
    ∃ B F : Mat R, A = mm N B ∧ X = mm N F + w • mm H B ∧
      d • B = C ∧ d • F + v • B = S + w • T := by
  obtain ⟨B,hB⟩ := mat_div hd C
  obtain ⟨F,hF⟩ := mat_div hd (S + w • T - v • B)
  have h0 : A = mm N B := mat_cancel hd (by rw [← sc_r,hB,hl])
  refine ⟨B,F,h0,?_,hB,by rw [hF,sub_add_cancel]⟩
  apply mat_cancel hd
  rw [h,h0,← hB,smul_add d,← sc_r d N F,hF,mul_diff,add_r,sc_r,sc_r,smul_add w,
    neg_smul,smul_comm d w]
  abel
theorem undo_interval {d v w t : R} {A E S Q B F : Mat R}
    (hB : d • B = mm S (mm A (sh (-t))))
    (hF : d • F + v • B = mm S (mm E (sh (-t))) + w • mm Q (mm A (sh (-t)))) :
    d • mm B (sh t) = mm S A ∧
    d • mm F (sh t) + v • mm B (sh t) = mm S E + w • mm Q A := by
  have h0 := congrArg (fun M => mm M (sh t)) hB
  have h4 := congrArg (fun M => mm M (sh t)) hF
  rw [sc_l,mm_assoc,undo_sh] at h0
  rw [add_l,sc_l,sc_l,add_l,sc_l,mm_assoc,undo_sh,mm_assoc,undo_sh] at h4
  exact ⟨h0,h4⟩
end CenterCalc
open CenterCalc in
theorem Proj.cross_between [IsDomain R] [CharZero R] {p : ℕ} {x u : R}
    {A A' E E' : Mat R} (h : Proj p x ((p:R)^4) A A' E E') (hl : Link p x 0 A A')
    (hu : 2*u=1) (hd : IsUnit (denSeg ((p:R)*(x-1)) 0 (p-1)))
    (ha : detM A=1) (ha' : detM A'=1) :
    ∃ B F : Mat R, Crossing (p*x) p A B (center u A E) F ∧
      Between (p-1) (p*(x-1)) p A' B (center u A' E') F := by
  have he := h.centered_all hl hu hd ha ha'
  obtain ⟨B,F,h0,h4,hB,hF⟩ := decompose hd hl he
  exact ⟨B,F,⟨h0,h4⟩,undo_interval hB hF⟩
end
end AperyFrames
end
section
namespace AperyFrames
open AperyTate AperyBlock
noncomputable section
variable {p : ℕ} [Fact p.Prime]
lemma den_unit_all (hp : 7 ≤ p) (x : ℤ_[p]) (k : ℕ) (hk : k < p) :
    IsUnit (denSeg ((p:ℤ_[p])*x) 0 k) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih =>
    rw [denSeg,hom_den]
    refine ((Interval.unit2 hp).mul (IsUnit.pow 6 ?_)).mul (ih (by omega))
    by_contra h
    have hm : ((p:ℤ_[p])*x + ((k+1:ℕ):ℤ_[p])) ∈ IsLocalRing.maximalIdeal ℤ_[p] := h
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_add,map_mul,map_natCast,
      ZMod.natCast_self,zero_mul,zero_add,map_natCast,ZMod.natCast_eq_zero_iff] at hm
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hk hm
def incS (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Series p :=
  (base p).const.comp (embed p)
lemma ev_incS (h u : ℤ_[p]) : ev h (incS p u) = u := by
  rw [ev,incS,RingHom.comp_apply,RingHom.comp_apply,System.subst_const,read_embed]
lemma eval_center (h u : ℤ_[p]) (A E : Mat (Series p)) :
    evalM h (center (incS p u) A E) = center u (evalM h A) (evalM h E) := by
  rw [center,low_eval_sub,map_mul,ev_incS]
  simp only [center,trD,map_add,map_mul,map_sub,evalM]
lemma eval_det {A : Mat (Series p)} (h : ℤ_[p]) (hd : detM A = 1) :
    detM (evalM h A) = 1 := by
  have he := congrArg (ev h) hd
  rw [map_det,map_one] at he
  exact he
lemma matCf_build {R : Type*} [CommRing R] (A : ℕ → Mat R) (i : ℕ) :
    matCf i (buildM A) = A i := by
  simp only [matCf,buildM,PowerSeries.coeff_mk]
variable {A : ℕ → Mat (Series p)}
theorem OnStates.degree_zero (hp : 7 ≤ p) (ha : OnStates A) (x : ℤ_[p]) :
    Link p x 0 (evalM x (A 0)) (evalM (x-1) (A 0)) := by
  simpa only [matCf_build] using (ha.integral hp x).zero
def Prior (A : ℕ → Mat (Series p)) (i : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < i → ∀ x : ℤ_[p], ∃ c : ℤ_[p], evalM x (A j) = c • evalM x (A 0)
lemma OnStates.extract (hp : 7 ≤ p) (ha : OnStates A) {i : ℕ} (hi : 0 < i) (hi4 : i ≤ 4)
    (hs : Prior A i) (x : ℤ_[p]) :
    Proj p x (if i = 4 then (p:ℤ_[p])^4 else 0)
      (evalM x (A 0)) (evalM (x-1) (A 0)) (evalM x (A i)) (evalM (x-1) (A i)) := by
  have ht := (ha.integral hp x).proj hi hi4 (by
    intro j hj hj'
    simp only [matCf_build]
    exact hs j hj hj' x)
  simpa only [matCf_build] using ht
lemma OnStates.origin_center (ha : OnStates A) (ho : evalM 0 (A 0) = eyeM ℤ_[p])
    {i : ℕ} (hi : 0 < i) (hs : Prior A i) (u : ℤ_[p]) :
    (evalM 0 (center (incS p u) (A 0) (A i))).2.1 = 0 := by
  have hh := ha.origin_low_all ho hi (by
    intro j hj hj'
    rw [← ho]
    exact hs j hj hj' 0)
  rw [eval_center,center,ho]
  simp only [Prod.snd_sub,Prod.fst_sub,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
    eyeM,hh,mul_zero,sub_zero]
theorem OnStates.low (hp : 7 ≤ p) (ha : OnStates A) (ho : evalM 0 (A 0) = eyeM ℤ_[p])
    {u : ℤ_[p]} (hu : 2*u=1) : Prior A 4 := by
  have hz := ha.degree_zero hp
  have hd := det_one hp hz ho
  intro i hi hi4
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hs : Prior A i := fun j hj hj' => ih j hj' hj (by omega)
    have h0 : center (incS p u) (A 0) (A i) = 0 := by
      refine low_zero hp hz ho ?_ (ha.origin_center ho hi hs u) (center_trace hd ?_)
      · intro x
        rw [eval_center,eval_center]
        have h := ha.extract hp hi hi4.le hs x
        rw [if_neg (by omega)] at h
        exact h.hom_link (hz x) hu (den_unit_all hp _ _ (by omega))
          (eval_det x hd) (eval_det (x-1) hd)
      · simpa only [map_mul,map_ofNat,map_one] using congrArg (incS p) hu
    intro x
    have h := congrArg (evalM x) h0
    rw [eval_center,center,show evalM x 0 = 0 by simp [evalM],sub_eq_zero] at h
    exact ⟨_,h⟩
theorem OnStates.transport (hp : 7 ≤ p) (ha : OnStates A)
    (ho : evalM 0 (A 0) = eyeM ℤ_[p]) (hw : ∀ i, WeightedMat p i (A i)) :
    Nonempty (TransportData p (A 0)) := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (Interval.unit2 hp)
  have hz := ha.degree_zero hp
  have hd := det_one hp hz ho
  have hs := ha.low hp ho hu
  let E := center (incS p u) (A 0) (A 4)
  have both (x : ℤ_[p]) :
      ∃ B F : Mat ℤ_[p], Crossing (p*x) p (evalM x (A 0)) B (evalM x E) F ∧
        Between (p-1) (p*(x-1)) p (evalM (x-1) (A 0)) B (evalM (x-1) E) F := by
    have h := ha.extract hp (show 0 < 4 by decide) le_rfl hs x
    rw [if_pos rfl] at h
    simp only [E,eval_center]
    exact h.cross_between (hz x) hu (den_unit_all hp _ _ (by omega))
      (eval_det x hd) (eval_det (x-1) hd)
  choose B F hb using both
  exact ⟨E,B,F,center_high hw _,ha.origin_center ho (by decide) hs u,
    fun x => (hb x).1,fun x => (hb x).2⟩
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock
noncomputable section
namespace Crossing
variable {R : Type*} [CommRing R] {j p : R} {A B E F : Mat R}
variable {X Y X' Y' v w : Vec R}
private lemma act_addV (M : Mat R) (a b : Vec R) :
    mulV M (a+b) = mulV M a + mulV M b := by
  simp only [mulV,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> ring
private lemma act_addM (M N : Mat R) (a : Vec R) :
    mulV (M+N) a = mulV M a + mulV N a := by
  simp only [mulV,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> ring
private lemma act_L (j : R) (Z : Vec R) :
    mulV (numT j 0) (L j Z) = (2*j^6) • U j Z := by
  simp only [numT,AperyHyper.diag,AperyHyper.plus,AperyHyper.minus,
    mulV,L,U,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  constructor <;> ring
private lemma act_N (h : Crossing j p A B E F) (Z : Vec R) :
    mulV (numT j 0) (mulV B Z) = mulV A (mulV (numT j 0) Z) := by
  rw [← mmV,← mmV,h.1]
private lemma act_inj [IsDomain R] [CharZero R] (hj : j ≠ 0) :
    Function.Injective (mulV (numT j 0)) := by
  intro x y he
  simp only [mulV,numT,AperyHyper.diag,AperyHyper.plus,AperyHyper.minus,Prod.mk.injEq] at he
  apply Prod.ext
  · apply mul_left_cancel₀ (show (4:R) * j^8 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hj))
    linear_combination he.2 - 11*j^2*he.1
  · apply mul_left_cancel₀ (show (4:R) * j^8 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hj))
    linear_combination 125*j^4*he.1 - 11*j^2*he.2
theorem acts_left [IsDomain R] [CharZero R]
    (h : Crossing j p A B E F) (hj : j ≠ 0) (hX : mulV A (U j X) = U j X') :
    mulV B (L j X) = L j X' := by
  apply act_inj hj
  rw [act_N h,act_L,mulV_smul,hX,act_L]
private def lin (j : R) (Z a d : Vec R) : Prop :=
    mulV (numT j 0) a + j^2 • mulV (num4 j) (L j Z) =
      (2*j^6) • d + (3*j^4) • U j Z
private lemma to_lin {a d : Vec R} (h : scaled j X a d) : lin j X a d := by
  apply Prod.ext
  all_goals simp only [numT,num4,AperyHyper.diag,AperyHyper.plus,AperyHyper.minus,mulV,L,U,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination j^4*h.1
  · linear_combination 11*j^6*h.1 - 2*j^6*h.2
private lemma of_lin [IsDomain R] [CharZero R] (hj : j ≠ 0)
    {a d : Vec R} (h : lin j X a d) : scaled j X a d := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [numT,num4,AperyHyper.diag,AperyHyper.plus,AperyHyper.minus,mulV,L,U,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h₁ h₂
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 4 hj)
    linear_combination h₁
  · apply mul_left_cancel₀ (show (2:R)*j^6 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hj))
    linear_combination 11*j^2*h₁ - h₂
private lemma cancel_smul [IsDomain R] {k : R} (hk : k ≠ 0) {u v : Vec R}
    (h : k • u = k • v) : u = v := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h₁ h₂
  exact Prod.ext (mul_left_cancel₀ hk h₁) (mul_left_cancel₀ hk h₂)
theorem tangent_vector [IsDomain R] (h : Crossing j p A B E F) (hp : p ≠ 0)
    (hv : p^4 • v = mulV F (L j X)) (hw : p^4 • w = mulV E (U j X)) :
    mulV (numT j 0) v + mulV (num4 j) (mulV B (L j X)) =
      (2*j^6) • w + mulV A (mulV (num4 j) (L j X)) := by
  have he := congrArg (fun M => mulV M (L j X)) h.2
  simp only [act_addM,smul_mulV,mmV,act_L,mulV_smul,← hv,← hw] at he
  apply cancel_smul (pow_ne_zero 4 hp)
  rw [smul_add,smul_add,smul_comm (p^4) (2*j^6) w]
  exact he.symm
private lemma scale_add (j : R) (a v : Vec R) : addScaled j a v = a + j^2 • v := by
  apply Prod.ext <;> rfl
private lemma transport_scaled [IsDomain R] [CharZero R]
    (h : Crossing j p A B E F) (hj : j ≠ 0) (hp : p ≠ 0)
    (hX : mulV A (U j X) = U j X')
    (hv : p^4 • v = mulV F (L j X)) (hw : p^4 • w = mulV E (U j X))
    {a d : Vec R} (hs : scaled j X a d) :
    scaled j X' (addScaled j (mulV B a) v) (addScaled j (mulV A d) w) := by
  have hbase := congrArg (mulV A) (to_lin hs)
  simp only [act_addV,mulV_smul] at hbase
  apply of_lin hj
  rw [lin,scale_add,scale_add,act_addV,mulV_smul,act_N h,
    ← acts_left h hj hX,← hX,add_assoc,← smul_add,tangent_vector h hp hv hw,smul_add,
    smul_comm (j^2) (2*j^6) w,smul_add (2*j^6) (mulV A d)]
  rw [← add_assoc,add_right_comm,hbase,add_right_comm]
theorem relation [IsDomain R] [CharZero R]
    (h : Crossing j p A B E F) (hj : j ≠ 0) (hp : p ≠ 0)
    (hX : mulV A (U j X) = U j X')
    (hY : ∀ Z, pair (L j Y') (mulV A Z) = pair (L j Y) Z)
    (hYB : ∀ Z, pair (U j Y') (mulV B Z) = pair (U j Y) Z)
    (hv : p^4 • v = mulV F (L j X)) (hw : p^4 • w = mulV E (U j X)) :
    Relation j X Y X' Y' v w := by
  let a := ((0:R), 3*X.1 - 4*X.2)
  let d := ((0:R), 4*X.1 + 3*X.2)
  have hs : scaled j X a d := by simp [scaled,a,d]
  exact ⟨a,d,mulV B a,mulV A d,hs,transport_scaled h hj hp hX hv hw hs,hY d,hYB a⟩
private lemma pair_scale (a : R) (X Z : Vec R) : pair X (a • Z) = a * pair X Z := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
theorem pairings [IsDomain R] [CharZero R]
    (h : Crossing j p A B E F) (hj : j ≠ 0)
    (M : Vec R → Vec R) (ha : ∀ Z, mulV A (U j Z) = U j (M Z))
    (ho : ∀ Z, dot (M Z) Y' = dot Z Y) :
    (∀ Z, pair (L j Y') (mulV A Z) = pair (L j Y) Z) ∧
    (∀ Z, pair (U j Y') (mulV B Z) = pair (U j Y) Z) := by
  have hk : (2:R)*j^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hj)
  constructor
  · intro Z
    let W := (2*j^2*Z.1,Z.2-11*j^2*Z.1)
    have he : U j W = (2*j^2) • Z := by
      apply Prod.ext <;> simp only [U,W,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    apply mul_left_cancel₀ hk
    rw [← pair_scale,← pair_scale,← mulV_smul,← he,ha,edge_pair,edge_pair,
      ho]
  · intro Z
    let W := (Z.2+11*j^2*Z.1,2*j^2*Z.1)
    have he : L j W = (2*j^2) • Z := by
      apply Prod.ext <;> simp only [L,W,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    apply mul_left_cancel₀ hk
    rw [← pair_scale,← pair_scale,← mulV_smul,← he,h.acts_left hj (ha W),
      edge_reverse,edge_reverse,ho]
theorem relation_of_ortho [IsDomain R] [CharZero R]
    (h : Crossing j p A B E F) (hj : j ≠ 0) (hp : p ≠ 0)
    (M : Vec R → Vec R) (ha : ∀ Z, mulV A (U j Z) = U j (M Z))
    (ho : ∀ Z, dot (M Z) Y' = dot Z Y)
    (hv : p^4 • v = mulV F (L j X)) (hw : p^4 • w = mulV E (U j X)) :
    Relation j X Y (M X) Y' v w := by
  obtain ⟨hy,hyb⟩ := h.pairings hj M ha ho
  exact h.relation hj hp (ha X) hy hyb hv hw
end Crossing
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock
noncomputable section
namespace Crossing
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
variable {j p : R} {A B E F : Mat R} {X v w : Vec R}
theorem stop
    (h : Crossing j p A B E F) (hj : j ≠ 0) (hp : p ≠ 0)
    (D : Vec R → Vec R)
    (ha : ∀ Z, mulV A (U j Z) = U j (Z.1 + j^3*(D Z).1,Z.2 + j^3*(D Z).2))
    (hv : p^4 • v = mulV F (L j X)) (hw : p^4 • w = mulV E (U j X)) :
    j ∣ v.2 := by
  let W := (2*X.2, 2*X.1 + 3*X.2)
  have ht := h.tangent_vector hp hv hw
  rw [h.acts_left hj (ha X)] at ht
  have h₁ := congrArg Prod.fst ht
  have h₂ := congrArg Prod.fst (ha W)
  refine ⟨2*j*w.1 + 2*(D W).1 - 11*j*v.1 - 4*(D X).2,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 hj)
  simp only [numT,num4,AperyHyper.diag,AperyHyper.plus,AperyHyper.minus,mulV,L,U,W,
    Prod.fst_add,Prod.smul_fst,smul_eq_mul] at h₁ h₂
  dsimp only [W]
  linear_combination h₁ + 2*j^2*h₂
end Crossing
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock AperyTate AperyResidues
noncomputable section
namespace Interval
variable {R : Type*} [CommRing R]
lemma linear_step {N M : Mat R} {d e s t : R} {x v X V a b : Vec R}
    (hx : mulV N x = d • X)
    (hv : mulV N v + mulV M x = d • V + e • X)
    (hs : a + b = s • v + t • x) :
    mulV N a + (mulV M (s • x) + mulV N b) =
      (d*s) • V + (e*s + d*t) • X := by
  rw [add_comm (mulV M _),← add_assoc,← add_V,hs,add_V,mulV_smul,mulV_smul,mulV_smul,
    hx,add_right_comm,← smul_add,hv,smul_add,← mul_smul,← mul_smul,← mul_smul,
    mul_comm s d,mul_comm s e,mul_comm t d,add_smul,add_assoc]
lemma seg_tangent (b k : ℕ) (v : ℕ → Vec R)
    (hv : ∀ i : ℕ, i < k → Tangent ((b+i+1:ℕ):R) (pt R (b+i+1))
      (shear 1 (v (b+i))) (v (b+i+1))) :
    mulV (seg (b:R) 0 k) (v b) + mulV (seg4 (b:R) k) (right R b) =
      denSeg (b:R) 0 k • shear 1 (v (b+k)) +
      denSeg4 (b:R) k • shear 1 (right R (b+k)) := by
  induction k with
  | zero =>
    rw [seg,seg4,denSeg,denSeg4,mulV_sh,one_smul,zero_smul,Nat.add_zero]
    simp [mulV]
  | succ k ih =>
    specialize ih (fun i hi => hv i (by omega))
    rw [seg,seg4,denSeg,denSeg4,mmV,mmV,mmV,add_A,mmV,mmV,
      ← add_V,seg0,← Nat.cast_add,← Nat.add_assoc]
    rw [chain] at ih ⊢
    rw [linear_step (edge _ _) (edge4 (hv k (by omega))) ih,add_V,mulV_smul,mulV_smul,
      mulV_sh,mulV_sh]
    rfl
lemma terminal {k b : ℕ} {p : R} {A B E F : Mat R}
    {x : Vec R} {v : ℕ → Vec R}
    (h : Between k (b:R) p A B E F)
    (hd : IsUnit (denSeg (b:R) 0 k))
    (hx : mulV A x = right R b) (he : mulV E x = p^4 • v b)
    (hv : ∀ i : ℕ, i < k → Tangent ((b+i+1:ℕ):R) (pt R (b+i+1))
      (shear 1 (v (b+i))) (v (b+i+1))) :
    p^4 • shear 1 (v (b+k)) = mulV F (shear (p^2) x) := by
  have h0 := congrArg (fun W => mulV W x) h.1
  simp only [smul_mulV,mmV,mulV_sh,hx,seg0] at h0
  have hb := cancel_scale hd h0
  have h4 := congrArg (fun W => mulV W x) h.2
  simp only [add_A,smul_mulV,mmV,mulV_sh,hx,hb,he,mulV_smul] at h4
  rw [← smul_add,seg_tangent b k v hv,smul_add,smul_comm (p^4) (denSeg (b:R) 0 k),
    ← mul_smul (p^4) (denSeg4 (b:R) k)] at h4
  exact cancel_scale hd (add_right_cancel h4.symm)
end Interval
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock AperyTate AperyResidues
noncomputable section
namespace Interval
variable {R : Type*} [CommRing R]
variable {p : ℕ} [Fact p.Prime]
lemma coarse_next (r : R) (h : ℕ) :
    shear (r^2) (U (r*h) (pt R h)) = L (r*(h+1:ℕ)) (pt R (h+1)) := by
  have hu (j : R) (x : Vec R) : U (r*j) x = AperyHyper.dilate r (U j x) := by
    simp only [U,AperyHyper.dilate,mul_pow,mul_assoc]
  have hl (j : R) (x : Vec R) : L (r*j) x = AperyHyper.dilate r (L j x) := by
    simp only [L,AperyHyper.dilate,mul_pow,mul_assoc]
  rw [hu,hl,← AperyHyper.dilate_shear,← pt_chain R (h+1) h (by omega)]
lemma right_conj {A D : Mat (Series p)} (hc : Conjugates A D) (h : ℕ) :
    mulV (evalM (h:ℤ_[p]) A) (U ((p:ℤ_[p])*h) (pt ℤ_[p] h)) =
      right ℤ_[p] (p*h) := by
  by_cases hh : h = 0
  · subst h
    rw [Nat.cast_zero,hc.origin,eyeM_mulV,Nat.mul_zero,right,Nat.cast_zero,mul_zero]
  have hp := (Fact.out : p.Prime).pos
  have hpt := hc.interp (p*h) (Nat.mul_pos hp (Nat.pos_of_ne_zero hh)) (dvd_mul_right _ _)
  rw [index,Nat.mul_div_cancel_left _ hp] at hpt
  rw [hc.acts,← hpt,right,Nat.cast_mul]
end Interval
open _root_.AperyFrames.Interval
theorem interval_exists {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) {A D : Mat (Series p)}
    (hc : Conjugates A D) (T : TransportData p A) :
    ∃ v : ℕ → Vec ℤ_[p],
      (∀ h : ℕ, (p:ℤ_[p])^4 • v (p*h) =
        mulV (evalM (h:ℤ_[p]) T.E) (U ((p:ℤ_[p])*h) (pt ℤ_[p] h))) ∧
      (∀ h : ℕ, 0 < h → (p:ℤ_[p])^4 • shear 1 (v (p*h-1)) =
        mulV (T.F h) (L ((p:ℤ_[p])*h) (pt ℤ_[p] h))) ∧
      (∀ j : ℕ, 0 < j → ¬ p ∣ j →
        Tangent (j:ℤ_[p]) (pt ℤ_[p] j) (shear 1 (v (j-1))) (v j)) := by
  choose w hw using initial_exists T.high
  have ho (h : ℕ) : (p:ℤ_[p])^4 • fill hp w (p*h) =
      mulV (evalM (h:ℤ_[p]) T.E) (U ((p:ℤ_[p])*h) (pt ℤ_[p] h)) := by
    rw [fill_at,hw]
  refine ⟨fill hp w,ho,?_,fill_unit hp w⟩
  intro h hh
  obtain _|h := h
  · omega
  have hi := T.interval ((h+1:ℕ):ℤ_[p])
  rw [Nat.cast_succ,add_sub_cancel_right,← Nat.cast_mul] at hi
  have hv (i : ℕ) (hij : i < p-1) :
      Tangent ((p*h+i+1:ℕ):ℤ_[p]) (pt ℤ_[p] (p*h+i+1))
        (shear 1 (fill hp w (p*h+i))) (fill hp w (p*h+i+1)) := by
    exact fill_unit hp w (p*h+i+1) (by omega) (internal h i hij)
  have hend := terminal hi (unit_den hp h (p-1) le_rfl) (right_conj hc h) (ho h).symm hv
  rw [coarse_next,← Nat.cast_succ] at hend
  rw [show p*(h+1)-1 = p*h + (p-1) by rw [Nat.mul_succ]; omega]
  exact hend
end
end AperyFrames
end
section
namespace AperyFrames
open AperyEdges AperyBlock AperyTate AperyResidues
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A D : Mat (Series p)}
theorem frame_build (hc : Conjugates A D)
    (ho : ∀ h X Y, dot (state (corrM D) h X) (state (corrM D) (-h) Y) = dot X Y)
    (T : TransportData p A) (hp : 7 ≤ p) : Nonempty (Frame p) := by
  obtain ⟨v,hw,hv,hu⟩ := interval_exists hp hc T
  have hp0 : 0 < p := by omega
  have hpn : (p:ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hz : (v 0).2 = 0 := by
    have hh := congrArg Prod.snd (hw 0)
    simp only [Nat.cast_zero,mul_zero,Prod.smul_snd,smul_eq_mul,mulV,U,
      T.initial,zero_mul,zero_pow (by decide : 2≠0),add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hpn)
  have hboth (j : ℕ) (hj : 0 < j) (hd : p ∣ j) :
      (j:ℤ_[p]) ∣ (shear 1 (v (j-1))).2 ∧
      ∀ Y, Relation (j:ℤ_[p]) (pt ℤ_[p] (j/p)) Y (pt ℤ_[p] j)
        (state (corrM D) (-index p j) Y) (shear 1 (v (j-1))) (v j) := by
    have hq : 0 < j/p := Nat.div_pos (Nat.le_of_dvd hj hd) hp0
    have hjn : (j:ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have he := T.edge (index p j)
    have ha := hc.acts (index p j)
    have hl := hv (j/p) hq
    have hr := hw (j/p)
    rw [cast_scale hd] at he ha
    rw [Nat.mul_div_cancel' hd,← Nat.cast_mul,Nat.mul_div_cancel' hd] at hl hr
    constructor
    · have hc' := ha
      unfold state plus at hc'
      rw [cast_scale hd] at hc'
      exact he.stop hjn hpn (corrM D (index p j)) hc' hl hr
    · intro Y
      rw [hc.interp j hj hd]
      exact he.relation_of_ortho hjn hpn (state (corrM D) (index p j)) ha
        (fun Z => ho (index p j) Z Y) hl hr
  exact ⟨⟨corrM D,v,hc.smooth,hc.interp,ho,hz,
    fun j hj hd => (hboth j hj hd).1, hu,fun j hj hd => (hboth j hj hd).2⟩⟩
end
end AperyFrames
end
section
namespace AperyBlock
open AperyTate PowerSeries
noncomputable section
abbrev Three (R : Type*) [CommRing R] := Polynomial (Polynomial (Polynomial R))
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
def tripleMap (φ : R →+* S) : Three R →+* Three S :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom φ))
theorem tripleMap_comp (φ : R →+* S) (ψ : S →+* T) (f : Three R) :
    tripleMap ψ (tripleMap φ f) = tripleMap (ψ.comp φ) f := by
  change (f.map _).map _ = f.map _
  rw [Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro P
  change (P.map _).map _ = P.map _
  rw [Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro Q
  exact Polynomial.map_map _ _ _
theorem mapId {A : Type*} [CommRing A] : Polynomial.mapRingHom (RingHom.id A) =
    RingHom.id (Polynomial A) := by
  apply RingHom.ext
  intro P
  exact Polynomial.map_id
theorem tripleMap_id (f : Three R) : tripleMap (RingHom.id R) f = f := by
  rw [tripleMap,mapId,mapId,mapId]
  rfl
def qEval (h : R) : Three R →+* Quad (R⟦X⟧) :=
  Polynomial.eval₂RingHom (plane R) (inc (C h + X))
theorem qEval_map (φ : R →+* S) (h : R) (f : Three R) :
    quadMap (PowerSeries.map φ) (qEval h f) = qEval (φ h) (tripleMap φ f) := by
  change quadMap (PowerSeries.map φ) (Polynomial.eval₂ (plane R) (inc (C h + X)) f) =
    Polynomial.eval₂ (plane S) (inc (C (φ h)+X)) (f.map _)
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map,quadMap_inc,map_add,
    PowerSeries.map_C,PowerSeries.map_X]
  congr 1
  apply RingHom.ext
  exact plane_map φ
theorem qEval_nat (m : ℕ) (f : Three R) :
    qEval (m:R) f = plane R (f.eval ((m:Polynomial (Polynomial R))+Polynomial.X)) := by
  rw [← Polynomial.eval₂_at_apply,map_add,map_natCast,plane_t]
  change Polynomial.eval₂ (plane R) (inc (C (m:R)+X)) f = _
  rw [map_add,map_natCast,map_natCast]
def horizontal (R : Type*) [CommRing R] :
    Three R →+* Quad ((Polynomial R)⟦X⟧) :=
  (qEval Polynomial.X).comp (tripleMap Polynomial.C)
theorem horizontal_map (φ : R →+* S) (f : Three R) :
    quadMap (PowerSeries.map (Polynomial.mapRingHom φ)) (horizontal R f) =
      horizontal S (tripleMap φ f) := by
  have hx : (Polynomial.mapRingHom φ) Polynomial.X = Polynomial.X := Polynomial.map_X φ
  have hc : (Polynomial.mapRingHom φ).comp Polynomial.C = Polynomial.C.comp φ := by
    apply RingHom.ext
    intro x
    exact Polynomial.map_C _
  rw [horizontal,horizontal,RingHom.comp_apply,RingHom.comp_apply,
    qEval_map,hx,tripleMap_comp,tripleMap_comp,hc]
theorem horizontal_eval (h : R) (f : Three R) :
    quadMap (PowerSeries.map (Polynomial.evalRingHom h)) (horizontal R f) = qEval h f := by
  have hx : Polynomial.evalRingHom h Polynomial.X = h := Polynomial.eval_X
  have hc : (Polynomial.evalRingHom h).comp Polynomial.C = RingHom.id R := by
    apply RingHom.ext
    intro x
    exact Polynomial.eval_C
  rw [horizontal,RingHom.comp_apply,qEval_map,hx,tripleMap_comp,hc,tripleMap_id]
variable {p : ℕ}
def atTri (p n : ℕ) : (Tri p).Lim →+* Three (ZMod (p^n)) := (Tri p).atN n
theorem downTri {m n : ℕ} (h : m ≤ n) (f : (Tri p).Lim) :
    tripleMap (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))) (atTri p n f) =
      atTri p m f := System.down_at h f
def Ri (i : ℕ) (f : (Tri p).Lim) : Series p :=
  (base p).ofPol (fun n => coeff i (horizontal _ (atTri p n f)).re)
    (by
      intro m n h
      let φ := ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
      have he := horizontal_map φ (atTri p n f)
      rw [downTri h f] at he
      have hc := congrArg (fun z => coeff i z.re) he
      rw [quadMap_re,coeff_map] at hc
      exact hc)
theorem Ri_spec (i : ℕ) (f : (Tri p).Lim) (k : ℕ) :
    (base p).pol k (Ri i f) = coeff i (horizontal _ (atTri p k f)).re := rfl
theorem Ri_eval_mod (i m k : ℕ) (f : (Tri p).Lim) :
    ((base p).pol k (Ri i f)).eval (m:ZMod (p^k)) =
      coeff i (modPlane p k ((Params p).subst ((m:(Params p).Lim)+tvar p) f)).re := by
  have he := horizontal_eval (m:ZMod (p^k)) (atTri p k f)
  rw [qEval_nat] at he
  have hc := congrArg (fun z => coeff i z.re) he
  rw [quadMap_re,coeff_map] at hc
  have hs := (Params p).at_subst k ((m:(Params p).Lim)+tvar p) f
  rw [map_add,map_natCast] at hs
  have hh : modPlane p k ((Params p).subst ((m:(Params p).Lim)+tvar p) f) =
      plane (ZMod (p^k)) ((atTri p k f).eval ((m:Polynomial (Polynomial (ZMod (p^k)))) +
        Polynomial.X)) :=
    congrArg (plane (ZMod (p^k))) hs
  rw [hh]
  exact hc
variable [Fact p.Prime]
theorem Ri_ev (m i : ℕ) (f : (Tri p).Lim) :
    ((ev (m:ℤ_[p]) (Ri i f) : ℤ_[p]) : ℚ_[p]) =
      coeff i (reAt m f) := by
  let F := (Params p).subst ((m:(Params p).Lim)+tvar p) f
  have h : ev (m:ℤ_[p]) (Ri i f) = coeff i (intPlane F).re := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    rw [ev_spec,map_natCast]
    have he := congrArg (fun z => coeff i z.re) (mod_intPlane F k)
    rw [modQuad,quadMap_re,coeff_map] at he
    exact (Ri_eval_mod i m k f).trans he.symm
  rw [h]
  change _ = coeff i (quadMap (PowerSeries.map (PadicInt.Coe.ringHom (p:=p))) (intPlane F)).re
  rw [quadMap_re,coeff_map]
  rfl
end
end AperyBlock
end
section
namespace AperyBlock
open PowerSeries AperyTate
noncomputable section
variable {p : ℕ}
theorem Ri_add (i : ℕ) (f g : (Tri p).Lim) : Ri i (f+g) = Ri i f + Ri i g := by
  apply System.poly_ext
  intro k
  rw [map_add,Ri_spec,Ri_spec,Ri_spec,map_add,map_add,QuadraticAlgebra.re_add,map_add]
  rfl
theorem Ri_sub (i : ℕ) (f g : (Tri p).Lim) : Ri i (f-g) = Ri i f - Ri i g := by
  apply System.poly_ext
  intro k
  rw [map_sub,Ri_spec,Ri_spec,Ri_spec,map_sub,map_sub,QuadraticAlgebra.re_sub,map_sub]
  rfl
theorem Ri_zero (i : ℕ) : Ri i (0:(Tri p).Lim) = 0 := by
  apply System.poly_ext
  intro k
  rw [map_zero,Ri_spec,map_zero,map_zero,QuadraticAlgebra.re_zero,map_zero]
  rfl
def RiHom (p i : ℕ) : (Tri p).Lim →+ Series p where
  toFun := Ri i
  map_zero' := Ri_zero i
  map_add' := Ri_add i
theorem Ri_nat_mul (i n : ℕ) (f : (Tri p).Lim) : Ri i ((n:(Tri p).Lim)*f) = (n:Series p)*Ri i f :=
  by rw [← nsmul_eq_mul,← nsmul_eq_mul]; exact map_nsmul (RiHom p i) n f
variable [Fact p.Prime]
theorem series_ext_nat {x y : Series p}
    (h : ∀ m : ℕ, ((ev (m:ℤ_[p]) x:ℤ_[p]):ℚ_[p]) =
      ((ev (m:ℤ_[p]) y:ℤ_[p]):ℚ_[p])) : x = y := by
  apply sub_eq_zero.mp
  apply test
  intro j
  rw [map_sub,← Nat.cast_pow,sub_eq_zero]
  exact PadicInt.ext (h (p^j))
theorem ev_var (x : ℤ_[p]) : ev x (base p).varX = x := by
  rw [ev,RingHom.comp_apply,System.subst_X,read_embed]
theorem Ri_n (i : ℕ) (f : (Tri p).Lim) : Ri i (n p * f) = (base p).varX * Ri i f := by
  apply series_ext_nat
  intro m
  rw [Ri_ev,map_mul,ev_var,PadicInt.coe_mul,Ri_ev,reAt,map_mul,formal_n,re_inc_mul,
    PadicInt.coe_natCast]
  have hm : (m:ℚ_[p]⟦X⟧) = C (m:ℚ_[p]) := (map_natCast C m).symm
  rw [hm,coeff_C_mul]
  rfl
theorem Ri_t_succ (i : ℕ) (f : (Tri p).Lim) : Ri (i+1) (t p*f) = Ri i f := by
  apply series_ext_nat
  intro m
  rw [Ri_ev,Ri_ev,reAt,map_mul,formal_t,re_inc_mul,coeff_succ_X_mul]
  rfl
end
end AperyBlock
end
section
namespace GammaV
noncomputable section
open AperyBlock Finset
variable {p : ℕ} {R : Type*} [CommRing R]
def Good (p : ℕ) (R : Type*) [CommRing R] :=
  ∀ d : ℕ, 0 < d → d < p → ∀ y : R, IsUnit ((d:R)+(p:R)*y)
def V (p : ℕ) (n t v a : R) : ℕ → R
  | 0 => 1
  | d+1 =>
      V p n t v a d * right p n t ((p:R)*a + (d:R)) *
      Ring.inverse (left p t v ((p:R)*a + (d:R)+1))
@[simp] theorem V_zero (p : ℕ) (n t v a : R) : V p n t v a 0 = 1 := rfl
theorem left_eq (t v a : R) (d : ℕ) :
    left p t v ((p:R)*a+(d:R)+1) =
      ((↑(d+1 : ℕ) : R)+(p:R)*a) *
      ((↑(d+1 : ℕ) : R)+(p:R)*(a+t+v)) *
      ((↑(d+1 : ℕ) : R)+(p:R)*(a+t-v)) := by
  unfold left
  push_cast
  ring
theorem right_eq (n t a : R) (d : ℕ) :
    right p n t ((p:R)*a+(d:R)) =
      ((d:R)+(p:R)*(a-n))*((d:R)+(p:R)*(a-n+t))*
        ((↑(d+1 : ℕ) : R)+(p:R)*(a+n)) := by
  unfold right
  push_cast
  ring
theorem left_unit (hu : Good p R) (t v a : R) (d : ℕ) (hd : d+1 < p) :
    IsUnit (left p t v ((p:R)*a+(d:R)+1)) := by
  rw [left_eq]
  exact ((hu _ (by omega) hd _).mul (hu _ (by omega) hd _)).mul (hu _ (by omega) hd _)
theorem step (hu : Good p R) (n t v a : R) (d : ℕ) (hd : d+1 < p) :
    V p n t v a (d+1) * left p t v ((p:R)*a+(d:R)+1) =
    V p n t v a d * right p n t ((p:R)*a+(d:R)) := by
  rw [V,mul_assoc, Ring.inverse_mul_cancel _ (left_unit hu t v a d hd), mul_one]
section degree
open Polynomial
variable {S : Type*} [CommRing S]
def Weighted (p : ℕ) (f : S[X]) : Prop := ∀ i : ℕ, (p : S)^i ∣ f.coeff i
theorem Weighted.const (c : S) : Weighted p (C c) := by
  intro i
  rw [coeff_C]
  split
  · subst i
    simp
  · exact dvd_zero _
theorem Weighted.one : Weighted p (1 : S[X]) := by
  simpa only [map_one] using (Weighted.const (p := p) (1 : S))
theorem Weighted.nat (d : ℕ) : Weighted p (d : S[X]) := by
  simpa only [map_natCast] using (Weighted.const (p := p) (d : S))
theorem Weighted.add {f g : S[X]} (hf : Weighted p f) (hg : Weighted p g) :
    Weighted p (f+g) := by
  intro i
  rw [coeff_add]
  exact dvd_add (hf _) (hg _)
theorem Weighted.sub {f g : S[X]} (hf : Weighted p f) (hg : Weighted p g) :
    Weighted p (f-g) := by
  intro i
  rw [coeff_sub]
  exact dvd_sub (hf _) (hg _)
theorem Weighted.mul {f g : S[X]} (hf : Weighted p f) (hg : Weighted p g) :
    Weighted p (f*g) := by
  intro i
  rw [coeff_mul]
  apply dvd_sum
  intro z hz
  have h : z.1+z.2=i := mem_antidiagonal.mp hz
  rw [← h,pow_add]
  exact mul_dvd_mul (hf _) (hg _)
theorem Weighted.sum {f : ℕ → S[X]} (s : Finset ℕ) (hf : ∀ i ∈ s, Weighted p (f i)) :
    Weighted p (∑ i ∈ s, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact dvd_sum (fun i hi => hf i hi j)
theorem Weighted.linear {f : S[X]} (h : f.natDegree ≤ 1) :
    Weighted p ((p : S[X])*f) := by
  intro i
  rw [← map_natCast (C : S →+* S[X]) p, coeff_C_mul]
  by_cases hi : 1 < i
  · rw [natDegree_le_iff_coeff_eq_zero.mp h i hi,mul_zero]
    exact dvd_zero _
  rcases show i=0 ∨ i=1 by omega with h0|h1
  · subst i
    simp
  · subst i
    rw [pow_one]
    exact dvd_mul_right _ _
theorem Weighted.right_cancel {f g : S[X]} (hf : Weighted p (f*g))
    (hg : Weighted p g) (hu : IsUnit g) : Weighted p f := by
  have h0 : IsUnit (g.coeff 0) := by
    rw [coeff_zero_eq_eval_zero]
    exact hu.map (evalRingHom 0)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hi : (i,0) ∈ antidiagonal i := mem_antidiagonal.mpr (Nat.add_zero i)
    have h1 := hf i
    rw [coeff_mul,← sum_erase_add _ _ hi] at h1
    have h2 : (p : S)^i ∣ ∑ z ∈ (antidiagonal i).erase (i,0),
        f.coeff z.1 * g.coeff z.2 := by
      apply dvd_sum
      rintro ⟨j,k⟩ hj
      obtain ⟨hjk,hij⟩ := mem_erase.mp hj
      have he : j+k=i := mem_antidiagonal.mp hij
      have hl : j < i := by
        by_contra h
        exact hjk (Prod.ext (by change j=i; omega) (by change k=0; omega))
      rw [← he,pow_add]
      exact mul_dvd_mul (ih j hl) (hg k)
    have h3 : (p : S)^i ∣ f.coeff i * g.coeff 0 := by
      simpa only [add_sub_cancel_left] using dvd_sub h1 h2
    obtain ⟨r,hr⟩ := isUnit_iff_dvd_one.mp h0
    have h4 := dvd_mul_of_dvd_left h3 r
    rwa [mul_assoc,← hr,mul_one] at h4
theorem Weighted.degree {f : S[X]} (hf : Weighted p f) {k : ℕ}
    (hp0 : (p : S)^(k+1) = 0) : f.natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hv := dvd_trans (pow_dvd_pow (p : S) (show k+1 ≤ i by omega)) (hf i)
  rwa [hp0,zero_dvd_iff] at hv
theorem V_weight (hu : Good p R) (n t v a : R) (σ : R →+* S[X])
    (hn : (σ n).natDegree ≤ 1) (ht : (σ t).natDegree ≤ 1)
    (hv : (σ v).natDegree ≤ 1) (ha : (σ a).natDegree ≤ 1) (d : ℕ) (hd : d < p) :
    Weighted p (σ (V p n t v a d)) := by
  induction d with
  | zero =>
    rw [V_zero,map_one]
    exact Weighted.one
  | succ d ih =>
    have hstep := congrArg σ (step hu n t v a d hd)
    rw [map_mul,map_mul] at hstep
    apply Weighted.right_cancel (g := σ (left p t v ((p:R)*a+(d:R)+1)))
    · rw [hstep]
      apply (ih (by omega)).mul
      simp only [right,map_add,map_sub,map_mul,map_natCast,map_one]
      have h1 : Weighted p ((p : S[X])*σ a+(d : S[X])) :=
        (Weighted.linear ha).add (Weighted.nat _)
      have h2 := h1.sub (Weighted.linear hn)
      exact (h2.mul (h2.add (Weighted.linear ht))).mul
        ((h1.add (Weighted.linear hn)).add Weighted.one)
    · simp only [left,map_add,map_sub,map_mul,map_natCast,map_one]
      have h1 : Weighted p ((p : S[X])*σ a+(d : S[X])+1) :=
        ((Weighted.linear ha).add (Weighted.nat _)).add Weighted.one
      have h2 := h1.add (Weighted.linear ht)
      exact (h1.mul (h2.add (Weighted.linear hv))).mul (h2.sub (Weighted.linear hv))
    · exact (left_unit hu t v a d hd).map σ
theorem sumdV_degree (hu : Good p R) (n t v a : R) (σ : R →+* S[X])
    (hn : (σ n).natDegree ≤ 1) (ht : (σ t).natDegree ≤ 1)
    (hv : (σ v).natDegree ≤ 1) (ha : (σ a).natDegree ≤ 1)
    (hp0 : (p : S)^5 = 0) :
    (σ (∑ d ∈ range p, (d:R)*V p n t v a d)).natDegree ≤ 4 := by
  simp only [map_sum,map_mul,map_natCast]
  apply Weighted.degree (p := p) _ hp0
  exact Weighted.sum _ (fun i hi => (Weighted.nat i).mul
    (V_weight hu n t v a σ hn ht hv ha i (mem_range.mp hi)))
end degree
section expansion
private theorem combine (P B x y : R) (h4 : P^4 = 0) :
    P^2*B*(1+P*x)*(1+P*y) = P^2*B*(1+P*(x+y)) := by
  linear_combination B*x*y*h4
private theorem normalize (P j r x : R) (hr : j*r=1) :
    j+P*x = j*(1+P*(r*x)) := by
  linear_combination -P*x*hr
private theorem norm_sq (P j r x y : R) (hr : j*r=1) :
    r^2 * ((j+P*x)*(j+P*y)) = (1+P*(r*x))*(1+P*(r*y)) := by
  have hx (z : R) : r*(j+P*z) = 1+P*(r*z) := by
    rw [mul_add,mul_comm r j,hr]
    ring
  rw [← hx,← hx]
  ring
private theorem pair_mul (P B K j r x y : R) (h4 : P^4=0) (hr : j*r=1) :
    (P^2*B*r^2*(1+P*K))*((j+P*x)*(j+P*y)) =
    P^2*B*(1+P*(K+r*(x+y))) := by
  rw [mul_right_comm (P^2*B) (r^2),mul_assoc _ (r^2),norm_sq _ _ _ _ _ hr,
    ← mul_assoc,combine _ _ _ _ h4,combine _ _ _ _ h4,mul_add r,add_assoc K]
private theorem triple_mul (P B K j r u v w z : R) (h4 : P^4=0) (hr : j*r=1) :
    P^2*B*r^2*(1+P*(K+r*(z-u-v-w))) * ((j+P*u)*(j+P*v)*(j+P*w)) =
    P^2*B*(1+P*K)*(j+P*z) := by
  rw [← mul_assoc _ ((j+P*u)*(j+P*v)), pair_mul _ _ _ _ _ _ _ h4 hr,
    normalize P j r w hr,normalize P j r z hr,
    ← mul_assoc, mul_right_comm _ j, combine _ _ _ _ h4,
    ← mul_assoc (P^2*B*(1+P*K)) j, mul_right_comm (P^2*B*(1+P*K)) j,
    combine _ _ _ _ h4]
  ring
private theorem solve (P B K j r a t v n Y : R) (h4 : P^4=0) (hr : j*r=1)
    (hu : IsUnit ((j+P*a)*(j+P*(a+t+v))*(j+P*(a+t-v))))
    (he : Y*((j+P*a)*(j+P*(a+t+v))*(j+P*(a+t-v))) =
      P^2*B*(1+P*K)*(j+P*(a+n))) :
    Y = P^2*B*r^2*(1+P*(K - (n+t)*r - (a-n+(a-n+t))*r)) := by
  apply hu.mul_right_cancel
  rw [he, show K-(n+t)*r-(a-n+(a-n+t))*r =
    K+r*((a+n)-a-(a+t+v)-(a+t-v)) by ring]
  exact (triple_mul P B K j r a (a+t+v) (a+t-v) (a+n) h4 hr).symm
def part (f : ℕ → R) (d : ℕ) : R := ∑ i ∈ Ico 1 (d+1), f i
@[simp] theorem part_zero (f : ℕ → R) : part f 0 = 0 := by simp [part]
theorem part_succ (f : ℕ → R) (d : ℕ) : part f (d+1) = part f d + f (d+1) := by
  exact sum_Ico_succ_top (by omega : 1 ≤ d+1) f
private theorem V_small (hu : Good p R) (n t v a : R) (h4 : (p:R)^4=0)
    (f : ℕ → R) (hf : ∀ i ∈ Ico 1 p, (i:R)*f i = 1)
    (d : ℕ) (hd : d < p) :
    (V p n t v a d * (((d:R)+(p:R)*(a-n))*((d:R)+(p:R)*(a-n+t))) =
      (p:R)^2*((a-n)*(a-n+t))*(1+(p:R)*(-(n+t)*part f d))) ∧
    (0 < d → V p n t v a d =
      (p:R)^2*((a-n)*(a-n+t))*(f d)^2 *
        (1+(p:R)*(-(n+t)*part f d-(a-n+(a-n+t))*f d))) := by
  induction d with
  | zero =>
    constructor
    · rw [V_zero,part_zero,Nat.cast_zero]
      ring
    · intro h
      omega
  | succ d ih =>
    have hr := hf (d+1) (mem_Ico.mpr ⟨by omega,hd⟩)
    have hl := left_unit hu t v a d hd
    rw [left_eq] at hl
    have he := step hu n t v a d hd
    rw [left_eq,right_eq,← mul_assoc (V p n t v a d), (ih (by omega)).1] at he
    have hv := solve _ _ _ _ _ _ _ _ _ _ h4 hr hl he
    have heq : -(n+t)*part f d-(n+t)*f (d+1) = -(n+t)*part f (d+1) := by
      rw [part_succ]
      ring
    rw [heq] at hv
    refine ⟨?_,fun _ => hv⟩
    rw [hv, pair_mul _ _ _ _ _ _ _ h4 hr]
    ring
private theorem part_pair (f : ℕ → R) (k : ℕ) :
    2 * part (fun i => f i * part f i) k =
      (part f k)^2 + part (fun i => (f i)^2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [part_succ,part_succ f,part_succ (fun i => (f i)^2)]
    linear_combination ih
private theorem pair_sum (f : ℕ → R) (hp : 1 ≤ p) :
    2 * ∑ i ∈ Ico 1 p, f i * part f i =
      (∑ i ∈ Ico 1 p, f i)^2 + ∑ i ∈ Ico 1 p, (f i)^2 := by
  have he := part_pair f (p-1)
  unfold part at *
  rw [Nat.sub_add_cancel hp] at he
  exact he
private theorem sum_reduce (f : ℕ → R) (hp : 1 ≤ p) :
    (∑ i ∈ range p, f i) - f 0 = ∑ i ∈ Ico 1 p, f i := by
  simpa using (sum_Ico_eq_sub f hp).symm
private theorem nilV (hu : Good p R) (n t v a : R) (h3 : (p:R)^3=0)
    (f : ℕ → R) (hf : ∀ i ∈ Ico 1 p, (i:R)*f i = 1)
    (hp : 1 ≤ p) (h2 : (p:R) ∣ (∑ i ∈ Ico 1 p, (f i)^2)) :
    (∑ i ∈ range p, V p n t v a i) - 1 = 0 := by
  have h4 : (p:R)^4 = 0 := by rw [pow_succ _ 3,h3,zero_mul]
  rw [show (1 : R) = V p n t v a 0 from rfl, sum_reduce _ hp]
  calc
    _ = ∑ i ∈ Ico 1 p, (p:R)^2*((a-n)*(a-n+t))*(f i)^2 := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
      rw [(V_small hu n t v a h4 f hf i hhi).2 hlo]
      generalize -(n+t)*part f i-(a-n+(a-n+t))*f i = y
      linear_combination ((a-n)*(a-n+t))*(f i)^2*y*h3
    _ = 0 := by
      rw [← mul_sum]
      obtain ⟨b,hb⟩ := h2
      rw [hb]
      linear_combination ((a-n)*(a-n+t))*b*h3
private theorem weighted_term (P B j r s x y : R) (hr : j*r=1) :
    j * (P^2*B*r^2*(1+P*(s*x-y*r))) =
    P^2*B*r + P^3*B*s*(r*x) + P^3*B*(-y)*r^2 := by
  have he : j*r^2=r := by rw [sq,← mul_assoc,hr,one_mul]
  linear_combination P^2*B*(1+P*(s*x-y*r))*he
private theorem nil_dV (hu : Good p R) (n t v a : R) (h4 : (p:R)^4=0)
    (f : ℕ → R) (hf : ∀ i ∈ Ico 1 p, (i:R)*f i = 1)
    (hp : 7 ≤ p) (h1 : (p:R)^2 ∣ (∑ i ∈ Ico 1 p, f i))
    (h2 : (p:R) ∣ (∑ i ∈ Ico 1 p, (f i)^2)) :
    (∑ i ∈ range p, (i:R)*V p n t v a i) = 0 := by
  have hsum := sum_reduce (fun i => (i:R)*V p n t v a i) (by omega : 1 ≤ p)
  simp only [Nat.cast_zero,zero_mul,sub_zero] at hsum
  rw [hsum]
  let P : R := p
  let B := (a-n)*(a-n+t)
  let s := -(n+t)
  let y := a-n+(a-n+t)
  have he (i : ℕ) (hi : i ∈ Ico 1 p) : (i:R)*V p n t v a i =
      P^2*B*f i + P^3*B*s*(f i*part f i) + P^3*B*(-y)*(f i)^2 := by
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    rw [(V_small hu n t v a h4 f hf i hhi).2 hlo]
    exact weighted_term P B i (f i) s (part f i) y (hf i hi)
  rw [sum_congr rfl he,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  have h1' : P^2*B*(∑ i ∈ Ico 1 p, f i) = 0 := by
    rw [hb]
    unfold P
    linear_combination B*b*h4
  have h2' : P^3*B*(-y)*(∑ i ∈ Ico 1 p, (f i)^2) = 0 := by
    rw [hc]
    unfold P
    linear_combination -B*y*c*h4
  have h3' : P^3*B*s*(∑ i ∈ Ico 1 p, f i*part f i) = 0 := by
    have h2u : IsUnit (2 : R) := by
      simpa using hu 2 (by decide) (by omega) 0
    apply h2u.mul_left_cancel
    rw [mul_left_comm,pair_sum f (by omega),hb,hc,mul_zero]
    unfold P
    linear_combination B*s*((p:R)^3*b^2+c)*h4
  rw [h1',h2',h3',zero_add,zero_add]
end expansion
theorem Good.map {S : Type*} [CommRing S] (hu : Good p R) (σ : R →+* S)
    (hs : Function.Surjective σ) : Good p S := by
  intro d hd hdp y
  obtain ⟨z,rfl⟩ := hs y
  simpa only [map_add,map_mul,map_natCast] using (hu d hd hdp z).map σ
theorem mapV {S : Type*} [CommRing S] (hu : Good p R) (hu' : Good p S)
    (σ : R →+* S) (n t v a : R) (d : ℕ) (hd : d < p) :
    σ (V p n t v a d) = V p (σ n) (σ t) (σ v) (σ a) d := by
  induction d with
  | zero => simp only [V_zero,map_one]
  | succ d ih =>
    apply (left_unit hu' (σ t) (σ v) (σ a) d hd).mul_right_cancel
    rw [step hu' _ _ _ _ d hd]
    have he := congrArg σ (step hu n t v a d hd)
    simp only [left,right,map_mul,map_add,map_sub,map_one,map_natCast,ih (by omega)] at he ⊢
    exact he
private theorem power_zero (p k : ℕ) (R : Type*) [CommRing R] :
    (p : R ⧸ Ideal.span {(p:R)^k})^k = 0 := by
  let I : Ideal R := Ideal.span {(p:R)^k}
  have he : Ideal.Quotient.mk I ((p:R)^k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  rw [map_pow,map_natCast] at he
  exact he
section sums
variable [Fact p.Prime]
private theorem recip_rel (φ : ℤ_[p] →+* R) (d : ℕ) (hd : d ∈ Ico 1 p) :
    (d:R)*φ (GammaQ.recip p d) = 1 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  simpa only [map_mul,map_natCast,map_one] using congrArg φ (GammaQ.mul_recip d hl hu)
private theorem h_one (hp : 7 ≤ p) (φ : ℤ_[p] →+* R) :
    (p:R)^2 ∣ ∑ i ∈ Ico 1 p, φ (GammaQ.recip p i) := by
  simpa only [map_sum,map_pow,map_natCast] using map_dvd φ (GammaQ.harmonic_one hp)
private theorem h_two (hp : 7 ≤ p) (φ : ℤ_[p] →+* R) :
    (p:R) ∣ ∑ i ∈ Ico 1 p, (φ (GammaQ.recip p i))^2 := by
  simpa only [map_sum,map_pow,map_natCast] using map_dvd φ (GammaQ.harmonic_two hp)
theorem sumV (hp : 7 ≤ p) (φ : ℤ_[p] →+* R) (hu : Good p R) (n t v a : R) :
    (p:R)^3 ∣ (∑ d ∈ range p, V p n t v a d) - 1 := by
  let I : Ideal R := Ideal.span {(p:R)^3}
  let π := Ideal.Quotient.mk I
  have hq := hu.map π Ideal.Quotient.mk_surjective
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change π _ = 0
  rw [map_sub,map_sum,map_one]
  have he (d : ℕ) (hd : d ∈ range p) :=
    mapV hu hq π n t v a d (mem_range.mp hd)
  rw [sum_congr rfl he]
  let ψ := π.comp φ
  exact nilV hq _ _ _ _ (power_zero p 3 R) (fun i => ψ (GammaQ.recip p i))
    (recip_rel ψ) (by omega) (h_two hp ψ)
theorem sumdV (hp : 7 ≤ p) (φ : ℤ_[p] →+* R) (hu : Good p R) (n t v a : R) :
    (p:R)^4 ∣ ∑ d ∈ range p, (d:R)*V p n t v a d := by
  let I : Ideal R := Ideal.span {(p:R)^4}
  let π := Ideal.Quotient.mk I
  have hq := hu.map π Ideal.Quotient.mk_surjective
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change π _ = 0
  simp only [map_sum,map_mul,map_natCast]
  have he (d : ℕ) (hd : d ∈ range p) :
      (d : R ⧸ I) * π (V p n t v a d) =
      (d : R ⧸ I) * V p (π n) (π t) (π v) (π a) d :=
    congrArg ((d : R ⧸ I) * ·) (mapV hu hq π n t v a d (mem_range.mp hd))
  rw [sum_congr rfl he]
  let ψ := π.comp φ
  exact nil_dV hq _ _ _ _ (power_zero p 4 R) (fun i => ψ (GammaQ.recip p i))
    (recip_rel ψ) hp (h_one hp ψ) (h_two hp ψ)
end sums
end
end GammaV
end
section
namespace AperyBlock
noncomputable section
open AperyTate AperyGamma Finset
open AperyTate.System.Scalar
abbrev scal (p : ℕ) : System.Scalar p (Tri p) := (System.scalarBase p).poly.poly.poly
abbrev full (p : ℕ) : System.Scalar p (Tri p).poly := (scal p).poly
abbrev liftT (p : ℕ) := (Tri p).const
abbrev liftN (p : ℕ) := liftT p (n p)
abbrev liftY (p : ℕ) := liftT p (t p)
abbrev liftV (p : ℕ) := liftT p (v p)
variable {p : ℕ} [Fact p.Prime] {S : System}
lemma regT (p : ℕ) [Fact p.Prime] : System.Regular p (Tri p) :=
  (regular_base p).poly.poly.poly
lemma regF (p : ℕ) [Fact p.Prime] : System.Regular p (Tri p).poly :=
  (regT p).poly
def upG (L : System.Scalar p S) (g : Gamma p) (n t x : S.Lim) :=
  L.run (x-n) g.G * L.run (x-n+t) g.G * L.run (x+n) g.G
def dnG (L : System.Scalar p S) (g : Gamma p) (t v x : S.Lim) :=
  L.run (x+t+v) g.G * L.run (x+t-v) g.G * L.run x g.G
lemma up_unit (L : System.Scalar p S) (g : Gamma p) (r : System.Regular p S) (n t x : S.Lim) :
    IsUnit (upG L g n t x) :=
  ((L.gamma_unit g _ r).mul (L.gamma_unit g _ r)).mul (L.gamma_unit g _ r)
lemma dn_unit (L : System.Scalar p S) (g : Gamma p) (r : System.Regular p S) (t v x : S.Lim) :
    IsUnit (dnG L g t v x) :=
  ((L.gamma_unit g _ r).mul (L.gamma_unit g _ r)).mul (L.gamma_unit g _ r)
lemma up_step (L : System.Scalar p S) (g : Gamma p) (n t x : S.Lim) :
    upG L g n t (x+1) * (unitQ p)^3 = upG L g n t x * num p n t x := by
  have h := congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (L.gamma_next g (x-n)) (L.gamma_next g (x-n+t))) (L.gamma_next g (x+n))
  simp only [upG,num,show x+1-n=x-n+1 by ring,show x-n+1+t=x-n+t+1 by ring,
    show x+1+n=x+n+1 by ring]
  linear_combination h
lemma dn_step (L : System.Scalar p S) (g : Gamma p) (t v x : S.Lim) :
    dnG L g t v (x+1) * (unitQ p)^3 = dnG L g t v x * den p t v x := by
  have h := congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (L.gamma_next g (x+t+v)) (L.gamma_next g (x+t-v))) (L.gamma_next g x)
  simp only [dnG,den,show x+1+t=x+t+1 by ring,show x+t+1+v=x+t+v+1 by ring,
    show x+t+1-v=x+t-v+1 by ring]
  linear_combination h
def raw (g : Gamma p) : Family p :=
  (upG (full p) g (liftN p) (liftY p) (a p) * dnG (full p) g (liftY p) (liftV p) 0) *
  Ring.inverse (dnG (full p) g (liftY p) (liftV p) (a p) * upG (full p) g (liftN p) (liftY p) 0)
def blocks (g : Gamma p) (d : ℕ) : Family p :=
  raw g * GammaV.V p (liftN p) (liftY p) (liftV p) (a p) d
lemma raw_spec (g : Gamma p) :
    raw g * (dnG (full p) g (liftY p) (liftV p) (a p) * upG (full p) g (liftN p) (liftY p) 0) =
    upG (full p) g (liftN p) (liftY p) (a p) * dnG (full p) g (liftY p) (liftV p) 0 := by
  rw [raw,mul_assoc,Ring.inverse_mul_cancel _
    ((dn_unit (full p) g (regF p) _ _ _).mul (up_unit (full p) g (regF p) _ _ _)),mul_one]
abbrev N (g : Gamma p) := upG (scal p) g (n p) (t p)
abbrev D (g : Gamma p) := dnG (scal p) g (t p) (v p)
lemma plug_spec (g : Gamma p) (i : ℤ) :
    plug p i (raw g) * (D g i * N g 0) = N g i * D g 0 := by
  have h := congrArg (plug p i) (raw_spec g)
  simp only [dnG,upG,full,plug,liftY,liftV,liftN,liftT,a,map_mul,run_subst,map_sub,map_add,
    System.subst_X,System.subst_const,map_zero] at h
  exact h
lemma raw_step (g : Gamma p) (i : ℤ) :
    plug p (i+1) (raw g) * den p (t p) (v p) i =
    plug p i (raw g) * num p (n p) (t p) i := by
  have hd := dn_step (scal p) g (t p) (v p) i
  have hn := up_step (scal p) g (n p) (t p) i
  have hu : IsUnit (D g i * N g 0) :=
    (dn_unit (scal p) g (regT p) _ _ _).mul (up_unit (scal p) g (regT p) _ _ _)
  apply hu.mul_right_cancel
  have hi := plug_spec g (i+1)
  rw [Int.cast_add,Int.cast_one] at hi
  change D g (i+1) * unitQ p ^ 3 = D g i * _ at hd
  change N g (i+1) * unitQ p ^ 3 = N g i * _ at hn
  linear_combination
    -plug p (i+1) (raw g) * N g 0 * hd + unitQ p ^ 3 * hi +
    D g 0 * hn - num p (n p) (t p) (i : (Tri p).Lim) * plug_spec g i
lemma raw_zero (g : Gamma p) : plug p 0 (raw g) = 1 := by
  have hu : IsUnit (D g 0 * N g 0) :=
    (dn_unit (scal p) g (regT p) _ _ _).mul (up_unit (scal p) g (regT p) _ _ _)
  apply hu.mul_right_cancel
  simpa only [Int.cast_zero,one_mul,mul_comm (N g 0)] using plug_spec g 0
lemma blocks_laws (g : Gamma p) : Laws (blocks g) := by
  constructor
  · rw [blocks,GammaV.V_zero,mul_one,raw_zero]
  · intro i
    rw [blocks,GammaV.V_zero,mul_one]
    exact raw_step g i
  · intro i d hd
    have h := GammaV.step (p:=p) (R:=Family p) (full p).good (liftN p) (liftY p) (liftV p)
      (a p) d hd
    have he := congrArg (plug p i) h
    simp only [plug,left,right,map_add,map_mul,map_sub,map_natCast,map_one,liftT,liftN,liftY,liftV,
      a,System.subst_X,System.subst_const] at he
    rw [blocks,blocks,map_mul,map_mul,mul_assoc,mul_assoc]
    exact congrArg (fun x => plug p i (raw g) * x) he
lemma raw_low (g : Gamma p) : (Tri p).poly.atN 3 (raw g) = 1 := by
  have he := congrArg ((Tri p).poly.atN 3) (raw_spec g)
  simp only [upG,dnG,map_mul,gamma_low,mul_one] at he
  exact he
lemma raw_dvd (g : Gamma p) : (p : Family p)^3 ∣ raw g - 1 := by
  apply (regF p).dvd
  rw [map_sub,raw_low,map_one,sub_self]
lemma pg_id (g : Gamma p) : PG (blocks g) =
    raw g * ((∑ d ∈ range p, GammaV.V p (liftN p) (liftY p) (liftV p) (a p) d) - 1) +
    (raw g - 1) := by
  simp only [PG,blocks,← mul_sum]
  ring
lemma ph_id (g : Gamma p) : PH (blocks g) =
    (p:Family p)*a p*PG (blocks g) +
    raw g * (∑ d ∈ range p, (d:Family p)*GammaV.V p (liftN p) (liftY p) (liftV p) (a p) d) := by
  rw [PH,PG,mul_sub,mul_one,mul_sum,mul_sum,sub_add_eq_add_sub,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [blocks]
  ring
lemma pg_div (g : Gamma p) (h7 : 7 ≤ p) : (p : Family p)^3 ∣ PG (blocks g) := by
  rw [pg_id]
  exact dvd_add (dvd_mul_of_dvd_right
    (GammaV.sumV h7 (full p).incl (full p).good _ _ _ _) _) (raw_dvd g)
lemma ph_div (g : Gamma p) (h7 : 7 ≤ p) : (p : Family p)^4 ∣ PH (blocks g) := by
  rw [ph_id]
  apply dvd_add
  · rw [show (4:ℕ) = 3+1 by rfl,pow_succ']
    exact mul_dvd_mul (dvd_mul_right _ _) (pg_div g h7)
  · exact dvd_mul_of_dvd_right (GammaV.sumdV h7 (full p).incl (full p).good _ _ _ _) _
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate PowerSeries
noncomputable section
variable {p : ℕ}
theorem Ri_pow_mul (i k : ℕ) (f : (Tri p).Lim) :
    Ri i ((p:(Tri p).Lim)^k * f) = (p:Series p)^k * Ri i f := by
  rw [← Nat.cast_pow,Ri_nat_mul,Nat.cast_pow]
theorem Ri_dvd (i : ℕ) {k : ℕ} {f : (Tri p).Lim} (hd : (p:(Tri p).Lim)^k ∣ f) :
    (p:Series p)^k ∣ Ri i f := by
  obtain ⟨g,rfl⟩ := hd
  exact ⟨Ri i g,Ri_pow_mul i k g⟩
variable [Fact p.Prime]
end
end AperyBlock
end
section
namespace GammaDegree
noncomputable section
open AperyDivision Polynomial Finset
variable {R S : Type*} [CommRing R] [CommRing S]
def Deg (σ : R →+* S[X]) (k : ℕ) (f : R[X]) : Prop :=
  ∀ i, σ (f.coeff i) ≠ 0 → (σ (f.coeff i)).natDegree + i ≤ k
def BiDeg (σ : R →+* S[X]) (k : ℕ) (P : R[X][X]) : Prop :=
  ∀ i j, σ ((P.coeff i).coeff j) ≠ 0 →
    (σ ((P.coeff i).coeff j)).natDegree + j + i ≤ k
structure Filtration (R : Type*) [CommRing R] where
  has : ℤ → R → Prop
  zero : ∀ k, has k 0
  one : has 0 1
  mono : ∀ {k l x}, k ≤ l → has k x → has l x
  add : ∀ {k x y}, has k x → has k y → has k (x+y)
  sub : ∀ {k x y}, has k x → has k y → has k (x-y)
  mul : ∀ {k l x y}, has k x → has l y → has (k+l) (x*y)
namespace Filtration
def base (σ : R →+* S[X]) : Filtration R where
  has k x := σ x ≠ 0 → ((σ x).natDegree : ℤ) ≤ k
  zero := by intro k h; exact (h (map_zero _)).elim
  one := by simp
  mono := fun h h1 h2 => le_trans (h1 h2) h
  add := by
    intro k x y hx hy h
    rw [map_add] at h ⊢
    by_cases h1 : σ x = 0
    · rw [h1, zero_add] at h ⊢
      exact hy h
    by_cases h2 : σ y = 0
    · rw [h2, add_zero] at h ⊢
      exact hx h
    have := natDegree_add_le (σ x) (σ y)
    specialize hx h1
    specialize hy h2
    omega
  sub := by
    intro k x y hx hy h
    rw [map_sub] at h ⊢
    by_cases h1 : σ x = 0
    · rw [h1,zero_sub,neg_ne_zero] at h
      rw [h1,zero_sub,natDegree_neg]
      exact hy h
    by_cases h2 : σ y = 0
    · rw [h2,sub_zero]
      exact hx h1
    have := natDegree_sub_le (σ x) (σ y)
    specialize hx h1
    specialize hy h2
    omega
  mul := by
    intro k l x y hx hy h
    rw [map_mul] at h ⊢
    have h1 : σ x ≠ 0 := fun e => h (by rw [e,zero_mul])
    have h2 : σ y ≠ 0 := fun e => h (by rw [e,mul_zero])
    have := natDegree_mul_le (p := σ x) (q := σ y)
    specialize hx h1
    specialize hy h2
    omega
variable (L : Filtration R)
theorem sum {ι : Type*} (s : Finset ι) {k : ℤ} {f : ι → R}
    (h : ∀ i ∈ s, L.has k (f i)) : L.has k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact L.zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact L.add (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))
theorem nat (i : ℕ) : L.has 0 (i : R) := by
  induction i with
  | zero => rw [Nat.cast_zero]; exact L.zero _
  | succ i ih => rw [Nat.cast_succ]; exact L.add ih L.one
theorem pow1 {x : R} (hx : L.has 1 x) (i : ℕ) : L.has (i : ℤ) (x^i) := by
  induction i with
  | zero => rw [pow_zero,Int.ofNat_zero]; exact L.one
  | succ i ih => rw [pow_succ,Int.natCast_succ]; exact L.mul ih hx
def poly : Filtration R[X] where
  has k f := ∀ i : ℕ, L.has (k-i) (f.coeff i)
  zero := by intro k i; rw [coeff_zero]; exact L.zero _
  one := by
    intro i
    rw [coeff_one]
    split
    · subst i
      simpa only [Nat.cast_zero,sub_zero] using L.one
    · exact L.zero _
  mono := by
    intro k l x hl hx i
    exact L.mono (by omega : k-i ≤ l-i) (hx i)
  add := by
    intro k x y hx hy i
    rw [coeff_add]
    exact L.add (hx i) (hy i)
  sub := by
    intro k x y hx hy i
    rw [coeff_sub]
    exact L.sub (hx i) (hy i)
  mul := by
    intro k l x y hx hy i
    rw [coeff_mul]
    apply L.sum
    intro z hz
    have he : z.1+z.2=i := mem_antidiagonal.mp hz
    exact L.mono (by omega : k-(z.1:ℤ)+(l-(z.2:ℤ)) ≤ k+l-i) (L.mul (hx z.1) (hy z.2))
theorem C_mem {k : ℤ} {x : R} (hx : L.has k x) : L.poly.has k (C x) := by
  intro i
  rw [coeff_C]
  split
  · subst i
    simpa using hx
  · exact L.zero _
theorem X_mem : L.poly.has 1 X := by
  intro i
  rw [coeff_X]
  split
  · subst i
    simpa using L.one
  · exact L.zero _
theorem X_pow (i : ℕ) : L.poly.has i (X^i) := L.poly.pow1 L.X_mem i
theorem div_linear {e : R[X]} {c h : R} {k : ℤ} (hh : L.has 0 h)
    (hc : L.poly.has k (e*(C h-X)+C c)) :
    L.poly.has (k-1) e := by
  suffices ∀ m j : ℕ, e.natDegree < j+m → L.has (k-1-j) (e.coeff j) by
    intro j
    exact this (e.natDegree+1) j (by omega)
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega : e.natDegree < j)]
    exact L.zero _
  | succ m ih =>
    intro j hj
    have he := hc (j+1)
    simp only [mul_sub,coeff_add,coeff_sub,coeff_mul_X,coeff_mul_C,coeff_C,
      Nat.succ_ne_zero,if_false,add_zero] at he
    have hv := L.mul (ih (j+1) (by omega)) hh
    have he' := L.mono (by omega : k-((j+1 : ℕ):ℤ) ≤ k-1-j) he
    have hv' := L.mono (by omega : k-1-((j+1 : ℕ):ℤ)+0 ≤ k-1-j) hv
    simpa only [sub_sub_cancel] using L.sub hv' he'
theorem T_pow {t v : R} (ht : L.has 1 t) (hv : L.has 1 v) (m : ℕ) :
    L.poly.poly.has ((m:ℤ)+3) (T t v (X^m)) := by
  let F := L.poly.poly
  have ha : F.has 1 X := L.poly.X_mem
  have h1 : F.has 1 1 := F.mono (by decide : (0:ℤ) ≤ 1) F.one
  have hn : F.has 1 (C (X-C t)) := L.poly.C_mem (L.poly.sub L.X_mem (L.C_mem ht))
  have ht' : F.has 1 (C (C t)) := L.poly.C_mem (L.C_mem ht)
  have hv' : F.has 1 (C (C v)) := L.poly.C_mem (L.C_mem hv)
  have hA : F.has 3 (A t) :=
    F.mul (F.mul (F.sub ha hn) (F.add (F.sub ha hn) ht')) (F.add (F.add ha hn) h1)
  have hB : F.has 3 (B t v) :=
    F.mul ha (F.sub (F.pow1 (F.add ha ht') 2) (F.pow1 hv' 2))
  rw [T,pow_comp,X_comp,add_comm (m:ℤ)]
  exact F.sub (F.mul hA (F.pow1 (F.add ha h1) m)) (F.mul hB (L.poly.X_pow m))
private theorem coeff_top {t v : R} {P Q : R[X][X]} {α β r : R[X]}
    (hf : Form t v P α β Q r) (m : ℕ) (h : Q.natDegree ≤ m) :
    P.coeff (m+2) = Q.coeff m * (C ((m+1:ℕ):R) - X) + C (r.coeff (m+2)) := by
  rw [hf.2,coeff_add,coeff_add,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_map,
    (T_degree t v Q _ h).2,if_neg (by omega),if_neg (by omega),mul_zero,zero_add,zero_add]
theorem form_zeroQ {t v : R} {P : R[X][X]} {α β r : R[X]} {k : ℤ}
    (hP : L.poly.poly.has k P) (hf : Form t v P α β 0 r) :
    L.poly.has k α ∧ L.poly.has (k-1) β ∧ L.poly.has k r := by
  obtain ⟨⟨h0,h1⟩,he⟩ := hf
  rw [T_zero,add_zero] at he
  have ha := hP 0
  have hb := hP 1
  simp only [he,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_map,h0,h1,map_zero,if_true,
    one_ne_zero,if_false,mul_zero,mul_one,zero_add,add_zero,
    Nat.cast_zero,Nat.cast_one,sub_zero] at ha hb
  refine ⟨ha,hb,?_⟩
  intro i
  by_cases hi : i=0
  · rw [hi,h0]
    exact L.zero _
  by_cases hi' : i=1
  · rw [hi',h1]
    exact L.zero _
  have hc := hP i
  rw [he,coeff_add,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_map,if_neg hi,if_neg (Ne.symm hi'),
    mul_zero,zero_add,zero_add] at hc
  have hr := hc 0
  rw [coeff_C_zero,Nat.cast_zero,sub_zero] at hr
  exact hr
theorem reduce {t v : R} {P Q : R[X][X]} {α β r : R[X]} {k : ℤ}
    (ht : L.has 1 t) (hv : L.has 1 v) (hP : L.poly.poly.has k P)
    (hf : Form t v P α β Q r) :
    L.poly.has k α ∧ L.poly.has (k-1) β ∧ L.poly.poly.has (k-3) Q ∧ L.poly.has k r := by
  suffices ∀ m : ℕ, (∀ i, m ≤ i → Q.coeff i = 0) →
      L.poly.has k α ∧ L.poly.has (k-1) β ∧ L.poly.poly.has (k-3) Q ∧ L.poly.has k r from
    this (Q.natDegree+1) (fun i h => coeff_eq_zero_of_natDegree_lt h)
  intro m
  induction m generalizing P Q with
  | zero =>
    intro h
    have he : Q = 0 := Polynomial.ext (fun i => (h i (Nat.zero_le _)).trans (coeff_zero _).symm)
    subst Q
    obtain ⟨ha,hb,hr⟩ := L.form_zeroQ hP hf
    exact ⟨ha,hb,L.poly.poly.zero _,hr⟩
  | succ m ih =>
    intro h
    have hQ := natDegree_le_iff_coeff_eq_zero.mpr h
    have hc := hP (m+2)
    rw [coeff_top hf m hQ] at hc
    have hd := L.div_linear (L.nat (m+1)) hc
    let e := Q.coeff m
    let D := C e * X^m
    let Q' := Q - D
    let P' := P - T t v D
    have he : L.poly.has (k-m-3) e := L.poly.mono (by omega) hd
    have hD : L.poly.poly.has (k-3) D :=
      L.poly.poly.mono (by omega) (L.poly.poly.mul (L.poly.C_mem he) (L.poly.X_pow m))
    have hP' : L.poly.poly.has k P' := by
      apply L.poly.poly.sub hP
      unfold D
      rw [T_C_mul]
      exact L.poly.poly.mono (by omega)
        (L.poly.poly.mul (L.poly.C_mem he) (L.T_pow ht hv m))
    have hf' : Form t v P' α β Q' r := by
      refine ⟨hf.1,?_⟩
      unfold P' Q'
      rw [hf.2,T_sub]
      ring
    have hQ' : ∀ i, m ≤ i → Q'.coeff i = 0 := by
      intro i hi
      unfold Q' D e
      rw [coeff_sub,coeff_C_mul,coeff_X_pow]
      by_cases hmi : i=m
      · simp [hmi]
      rw [if_neg hmi,h i (by omega),mul_zero,sub_zero]
    obtain ⟨ha,hb,hq,hr⟩ := ih hP' hf' hQ'
    refine ⟨ha,hb,?_,hr⟩
    simpa only [Q',sub_add_cancel] using L.poly.poly.add hq hD
end Filtration
theorem form_degree_full (σ : R →+* S[X]) (k : ℕ)
    {t v : R} {P : R[X][X]} {α β : R[X]} {Q : R[X][X]} {r : R[X]}
    (ht : (σ t).natDegree ≤ 1) (hv : (σ v).natDegree ≤ 1) (hP : BiDeg σ k P)
    (hf : Form t v P α β Q r) :
    Deg σ k α ∧
    (∀ i, σ (β.coeff i) ≠ 0 → (σ (β.coeff i)).natDegree+i+1 ≤ k) ∧
    (∀ i j, σ ((Q.coeff i).coeff j) ≠ 0 →
      (σ ((Q.coeff i).coeff j)).natDegree+j+i+3 ≤ k) ∧
    Deg σ k r := by
  let L := Filtration.base σ
  have ht' : L.has 1 t := by
    intro _
    omega
  have hv' : L.has 1 v := by
    intro _
    omega
  have hP' : L.poly.poly.has k P := by
    intro i j hn
    change ((σ ((P.coeff i).coeff j)).natDegree : ℤ) ≤ (k:ℤ)-i-j
    have := hP i j hn
    omega
  obtain ⟨ha,hb,hq,hr⟩ := L.reduce ht' hv' hP' hf
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have : ((σ (α.coeff i)).natDegree : ℤ) ≤ (k:ℤ)-i := ha i hi
    omega
  · intro i hi
    have : ((σ (β.coeff i)).natDegree : ℤ) ≤ (k:ℤ)-1-i := hb i hi
    omega
  · intro i j hi
    have : ((σ ((Q.coeff i).coeff j)).natDegree : ℤ) ≤ (k:ℤ)-3-i-j := hq i j hi
    omega
  · intro i hi
    have : ((σ (r.coeff i)).natDegree : ℤ) ≤ (k:ℤ)-i := hr i hi
    omega
theorem form_degree (σ : R →+* S[X]) (k : ℕ)
    {t v : R} {P : R[X][X]} {α β : R[X]} {Q : R[X][X]} {r : R[X]}
    (ht : (σ t).natDegree ≤ 1) (hv : (σ v).natDegree ≤ 1) (hP : BiDeg σ k P)
    (hf : Form t v P α β Q r) : Deg σ k α ∧ Deg σ (k-1) β := by
  obtain ⟨ha,hb,_⟩ := form_degree_full σ k ht hv hP hf
  refine ⟨ha,?_⟩
  intro i hi
  have := hb i hi
  omega
def dilate (σ : R →+* S[X]) : R[X] →+* S[X][X] :=
  eval₂RingHom ((mapRingHom C).comp σ) (C X * X)
@[simp] theorem dilate_C (σ : R →+* S[X]) (c : R) :
    dilate σ (C c) = (σ c).map C := eval₂_C _ _
@[simp] theorem dilate_X (σ : R →+* S[X]) : dilate σ X = C X * X := eval₂_X _ _
theorem dilate_coeff (σ : R →+* S[X]) (f : R[X]) (i j : ℕ) :
    ((dilate σ f).coeff (j+i)).coeff i = (σ (f.coeff i)).coeff j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,coeff_add,coeff_add,hf,hg,coeff_add,map_add,coeff_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,dilate_X,dilate_C,mul_pow,
      ← map_pow,← mul_assoc,coeff_mul_X_pow',coeff_C_mul_X_pow]
    by_cases h : i=n
    · subst n
      rw [if_pos (by omega),Nat.add_sub_cancel,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,
        if_pos rfl,if_pos rfl]
    rw [if_neg h,map_zero,coeff_zero]
    split
    · rw [coeff_mul_C,coeff_map,coeff_C_mul_X_pow,if_neg h]
    · rw [coeff_zero]
theorem transfer (σ : R →+* S[X]) {f : R[X]} {k : ℤ}
    (h : (Filtration.base (dilate σ)).has k f) : (Filtration.base σ).poly.has k f := by
  intro i hi
  let j := (σ (f.coeff i)).natDegree
  have he : (dilate σ f).coeff (j+i) ≠ 0 := by
    intro he
    have hc := dilate_coeff σ f i j
    rw [he,coeff_zero] at hc
    exact leadingCoeff_ne_zero.mpr hi hc.symm
  have hg := le_natDegree_of_ne_zero he
  have hn : dilate σ f ≠ 0 := by
    intro hn
    exact he (hn ▸ coeff_zero _)
  have hk : ((dilate σ f).natDegree:ℤ) ≤ k := h hn
  change (j:ℤ) ≤ k-i
  omega
theorem biDeg_of_dilate (σ : R →+* S[X]) (k : ℕ) (P : R[X][X])
    (h : (dilate (dilate σ) P).natDegree ≤ k) : BiDeg σ k P := by
  have h0 : (Filtration.base (dilate (dilate σ))).has k P := by
    intro _
    omega
  intro i j hi
  have : ((σ ((P.coeff i).coeff j)).natDegree:ℤ) ≤ (k:ℤ)-i-j :=
    transfer σ (transfer _ h0 i) j hi
  omega
abbrev dil2 (R : Type*) [CommRing R] := dilate (dilate (C : R →+* R[X]))
abbrev dil4 (R : Type*) [CommRing R] := dilate (dilate (dil2 R))
theorem dilate_X_degree (σ : R →+* S[X]) :
    (dilate σ X).natDegree ≤ 1 := by
  rw [dilate_X]
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le
theorem dilate_C_degree (σ : R →+* S[X]) (r : R) :
    (dilate σ (C r)).natDegree ≤ (σ r).natDegree := by
  rw [dilate_C]
  exact natDegree_map_le
theorem dil4_a (R : Type*) [CommRing R] : (dil4 R X).natDegree ≤ 1 :=
  dilate_X_degree _
theorem dil4_s (R : Type*) [CommRing R] : (dil4 R (C X)).natDegree ≤ 1 :=
  (dilate_C_degree _ _).trans (dilate_X_degree _)
theorem dil4_t (R : Type*) [CommRing R] : (dil4 R (C (C X))).natDegree ≤ 1 :=
  (dilate_C_degree _ _).trans ((dilate_C_degree _ _).trans (dilate_X_degree _))
theorem dil4_v (R : Type*) [CommRing R] : (dil4 R (C (C (C X)))).natDegree ≤ 1 :=
  (dilate_C_degree _ _).trans ((dilate_C_degree _ _).trans
    ((dilate_C_degree _ _).trans (dilate_X_degree _)))
theorem dil2_t (R : Type*) [CommRing R] : (dil2 R X).natDegree ≤ 1 :=
  dilate_X_degree _
theorem dil2_v (R : Type*) [CommRing R] : (dil2 R (C X)).natDegree ≤ 1 :=
  (dilate_C_degree _ _).trans (dilate_X_degree _)
theorem deg_monomial {k : ℕ} {P : R[X][X][X]} (h : Deg (dil2 R) k P)
    (i j l : ℕ) (hne : ((P.coeff i).coeff j).coeff l ≠ 0) : l+j+i ≤ k := by
  have hi : (Filtration.base (dil2 R)).has ((k:ℤ)-i) (P.coeff i) := by
    intro he
    have := h i he
    omega
  have hz := transfer C (transfer _ hi j) l
  have hn : C (((P.coeff i).coeff j).coeff l) ≠ 0 := by
    rw [Ne,C_eq_zero]
    exact hne
  have hv : ((C (((P.coeff i).coeff j).coeff l)).natDegree:ℤ) ≤ (k:ℤ)-i-j-l := hz hn
  omega
end
end GammaDegree
end
section
namespace AperyBlock
open AperyTate PowerSeries GammaDegree
noncomputable section
variable {R : Type*} [CommRing R]
def shortPS (k : ℤ) (f : R⟦X⟧) : Prop := ∀ i : ℕ, k < (i:ℤ) → coeff i f = 0
theorem short_zero (k : ℤ) : shortPS k (0:R⟦X⟧) := fun _ _ => map_zero _
theorem short_C (x : R) : shortPS 0 (C x) := by
  intro i hi
  rw [coeff_C,if_neg (by omega)]
theorem short_X : shortPS 1 (X:R⟦X⟧) := by
  intro i hi
  rw [coeff_X,if_neg (by omega)]
theorem shortPS_mul {k l : ℤ} {f g : R⟦X⟧} (hf : shortPS k f) (hg : shortPS l g) :
    shortPS (k+l) (f*g) := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  by_cases h : k < (q.1:ℤ)
  · rw [hf _ h,zero_mul]
  · rw [hg _ (by omega),mul_zero]
def qFiltration (R : Type*) [CommRing R] : Filtration (Quad (R⟦X⟧)) where
  has k z := shortPS k z.re ∧ shortPS k z.im
  zero k := ⟨short_zero _,short_zero _⟩
  one := ⟨show shortPS 0 (1:R⟦X⟧) by simpa only [map_one] using short_C (1:R),short_zero _⟩
  mono := by
    intro k l z h hz
    exact ⟨fun i hi => hz.1 i (lt_of_le_of_lt h hi),fun i hi => hz.2 i (lt_of_le_of_lt h hi)⟩
  add := by
    intro k z w hz hw
    constructor <;> intro i hi
    · rw [QuadraticAlgebra.re_add,map_add,hz.1 _ hi,hw.1 _ hi,add_zero]
    · rw [QuadraticAlgebra.im_add,map_add,hz.2 _ hi,hw.2 _ hi,add_zero]
  sub := by
    intro k z w hz hw
    constructor <;> intro i hi
    · rw [QuadraticAlgebra.re_sub,map_sub,hz.1 _ hi,hw.1 _ hi,sub_zero]
    · rw [QuadraticAlgebra.im_sub,map_sub,hz.2 _ hi,hw.2 _ hi,sub_zero]
  mul := by
    intro k l z w hz hw
    constructor <;> intro i hi
    · rw [QuadraticAlgebra.re_mul,neg_one_mul,neg_mul,map_add,map_neg,
        shortPS_mul hz.1 hw.1 _ hi,shortPS_mul hz.2 hw.2 _ hi]
      simp
    · rw [QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero,map_add,
        shortPS_mul hz.1 hw.2 _ hi,shortPS_mul hz.2 hw.1 _ hi,add_zero]
theorem filt_eval {A B : Type*} [CommRing A] [CommRing B] (L : Filtration B)
    (φ : A →+* B) (x : B) (hx : L.has 1 x) (P : Polynomial A) (k : ℤ)
    (h : ∀ i : ℕ, L.has (k-i) (φ (P.coeff i))) :
    L.has k (Polynomial.eval₂RingHom φ x P) := by
  change L.has k (P.eval₂ φ x)
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply L.sum
  intro i _
  exact L.mono (by omega) (L.mul (h i) (L.pow1 hx i))
theorem horizontal_degree {d : ℕ} {P : Three R} (hd : Deg (dil2 R) d P) :
    (qFiltration (Polynomial R)).has d (horizontal R P) := by
  let L := qFiltration (Polynomial R)
  have ht : L.has 1 (inc X) := ⟨short_X,short_zero _⟩
  have hv : L.has 1 (imaginary X) := ⟨short_zero _,short_X⟩
  have hc (x : Polynomial R) : L.has 0 (inc (C x)) := ⟨short_C _,short_zero _⟩
  have hs : L.has 1 (inc (C Polynomial.X + X)) := by
    rw [map_add]
    exact L.add (L.mono (by decide : (0:ℤ) ≤ 1) (hc _)) ht
  rw [horizontal,RingHom.comp_apply,qEval]
  apply filt_eval L _ _ hs
  intro i
  rw [plane]
  apply filt_eval L _ _ ht
  intro j
  rw [axis]
  apply filt_eval L _ _ hv
  intro l
  simp only [RingHom.comp_apply,tripleMap,AperyLag.mapRingHom_apply,Polynomial.coeff_map]
  by_cases he : ((P.coeff i).coeff j).coeff l = 0
  · rw [he,map_zero,map_zero,map_zero]
    exact L.zero _
  · have h := deg_monomial hd i j l he
    exact L.mono (by omega) (hc _)
variable {p : ℕ} [Fact p.Prime]
theorem Ri_of_degree {f : (Tri p).Lim} {k d i : ℕ}
    (hd : Deg (dil2 (ZMod (p^k))) d ((Params p).pol k f)) (hi : d < i) :
    (p:Series p)^k ∣ Ri i f := by
  have hz : (base p).pol k (Ri i f) = 0 := by
    rw [Ri_spec]
    exact (horizontal_degree hd).1 i (by omega)
  exact (AperyTate.regular_base p).poly.dvd hz
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate PowerSeries
noncomputable section
def entryMap {R S : Type*} (f : R → S) (M : Mat R) : Mat S :=
  ((f M.1.1,f M.1.2),(f M.2.1,f M.2.2))
theorem map_rawMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p x t α b γ δ : R) :
    entryMap φ (rawMatrix p x t α b γ δ) =
      rawMatrix (φ p) (φ x) (φ t) (φ α) (φ b) (φ γ) (φ δ) := by
  simp only [entryMap,rawMatrix,gauge,map_mul,map_add,map_sub,map_one,map_pow,map_ofNat]
theorem re_matrix {R : Type*} [CommRing R]
    (p x t : R) (α b γ δ : Quad R) :
    entryMap QuadraticAlgebra.re (rawMatrix (inc p) (inc x) (inc t) α b γ δ) =
      rawMatrix p x t α.re b.re γ.re δ.re := by
  have hg : gauge (inc x) (inc t) = inc (gauge x t) := by
    simp only [gauge,map_add,map_mul,map_pow,map_ofNat]
  have h1 : (1:Quad R) = inc 1 := (map_one inc).symm
  have h10 : (10:Quad R) = inc 10 := (map_ofNat inc _).symm
  have h100 : (100:Quad R) = inc 100 := (map_ofNat inc _).symm
  simp only [entryMap,rawMatrix,hg,h1,h10,h100,← map_pow,← map_mul,← map_add,
    re_inc_mul,inc_re,QuadraticAlgebra.re_add,QuadraticAlgebra.re_sub]
variable {p : ℕ}
def triMat (α b γ δ : (Tri p).Lim) : Mat (Tri p).Lim :=
  rawMatrix (p:(Tri p).Lim) (n p) (t p) α b γ δ
variable [Fact p.Prime]
theorem triMat_eval (m : ℕ) (α b γ δ : (Tri p).Lim) :
    entryMap (reAt m) (triMat α b γ δ) = matAt m α b γ δ := by
  change entryMap QuadraticAlgebra.re (entryMap (formal p m) (rawMatrix _ _ _ _ _ _ _)) = _
  rw [map_rawMatrix,formal_n,formal_t,map_natCast,← map_natCast (inc (R:=ℚ_[p]⟦X⟧)),re_matrix]
  rfl
theorem triMat_coeff (i m : ℕ) (α b γ δ : (Tri p).Lim) :
    entryMap (fun f => ((ev (m:ℤ_[p]) (Ri i f) : ℤ_[p]) : ℚ_[p])) (triMat α b γ δ) =
    entryMap (coeff i) (matAt m α b γ δ) := by
  rw [← triMat_eval]
  simp only [entryMap,Ri_ev]
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate
noncomputable section
variable {p : ℕ}
def diagOrd (i : ℕ) := if i=4 then 4 else 3
def upperOrd (i : ℕ) := if i=4 then 2 else 1
def eye (i : ℕ) (R : Type*) [CommRing R] : R := if i=0 then 1 else 0
theorem Ri_one (i : ℕ) : Ri i (1:(Tri p).Lim) = eye i (Series p) := by
  apply System.poly_ext
  intro k
  rw [Ri_spec,map_one,map_one,QuadraticAlgebra.re_one,PowerSeries.coeff_one,eye]
  split <;> simp only [map_one,map_zero] <;> rfl
theorem Ri_ten (i : ℕ) (f : (Tri p).Lim) :
    Ri i (10*f) = 10*Ri i f := by
  simpa only [Nat.cast_ofNat] using Ri_nat_mul i 10 f
theorem Ri_five (i : ℕ) (f : (Tri p).Lim) :
    Ri i (5*f) = 5*Ri i f := by
  simpa only [Nat.cast_ofNat] using Ri_nat_mul i 5 f
theorem Ri_base (i : ℕ) :
    Ri i (10*(p:(Tri p).Lim)^2) = 10*(p:Series p)^2*eye i (Series p) := by
  rw [Ri_ten,← mul_one ((p:(Tri p).Lim)^2),Ri_pow_mul,Ri_one,mul_assoc]
def gaugeT (p : ℕ) := gauge (n p) (t p)
theorem Ri_gauge [Fact p.Prime] (b : (Tri p).Lim) :
    Ri 4 (gaugeT p*b) =
      5*(base p).varX*((base p).varX * Ri 4 b)+10*Ri 2 b := by
  rw [gaugeT,gauge,add_mul,mul_assoc,mul_assoc (10:_),pow_two,pow_two,
    mul_assoc (n p),mul_assoc (t p),Ri_add,Ri_five,Ri_ten,Ri_n,Ri_n]
  have hk : Ri 4 (t p*(t p*b)) = Ri 2 b := (Ri_t_succ 3 _).trans (Ri_t_succ 2 b)
  rw [hk,mul_assoc (5:Series p) (base p).varX]
theorem Ri_A (i : ℕ) (α b γ δ : (Tri p).Lim) :
    Ri i (triMat α b γ δ).1.1 - 10*(p:Series p)^2*eye i (Series p) =
    (p:Series p)^2 * (10*Ri i α - Ri i (gaugeT p*b)) := by
  have h : (triMat α b γ δ).1.1 =
      10*(p:(Tri p).Lim)^2 + (p:(Tri p).Lim)^2*(10*α-gaugeT p*b) := by
    simp only [triMat,rawMatrix,gaugeT]
    ring
  rw [h,Ri_add,Ri_base,Ri_pow_mul,Ri_sub,Ri_ten]
  ring
theorem Ri_D (i : ℕ) (α b γ δ : (Tri p).Lim) :
    Ri i (triMat α b γ δ).2.2 - 10*(p:Series p)^2*eye i (Series p) =
    (p:Series p) * (10*Ri i δ) + (p:Series p)^2 * Ri i (gaugeT p*b) := by
  have h : (triMat α b γ δ).2.2 =
      10*(p:(Tri p).Lim)^2 + (p:(Tri p).Lim)*(10*δ) + (p:(Tri p).Lim)^2*(gaugeT p*b) := by
    simp only [triMat,rawMatrix,gaugeT]
    ring
  rw [h,Ri_add,Ri_add,Ri_base,Ri_nat_mul,Ri_ten,Ri_pow_mul]
  ring
theorem C_div {α b γ δ : (Tri p).Lim}
    (ha : (p:(Tri p).Lim)^3 ∣ α) (hb : (p:(Tri p).Lim)^3 ∣ b)
    (hc : (p:(Tri p).Lim)^4 ∣ γ) (hd : (p:(Tri p).Lim)^4 ∣ δ) :
    (p:(Tri p).Lim)^7 ∣ (triMat α b γ δ).2.1 := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨g,rfl⟩ := hc
  obtain ⟨d,rfl⟩ := hd
  refine ⟨100*(n p+t p)*g+10*gaugeT p*a-10*gaugeT p*d-(gaugeT p)^2*b,?_⟩
  simp only [triMat,rawMatrix,gaugeT]
  ring
theorem A_div (i : ℕ) {α b γ δ : (Tri p).Lim}
    (ha : (p:Series p)^diagOrd i ∣ Ri i α)
    (hb : (p:Series p)^diagOrd i ∣ Ri i (gaugeT p*b)) :
    (p:Series p)^(2+diagOrd i) ∣
      Ri i (triMat α b γ δ).1.1 - 10*(p:Series p)^2*eye i (Series p) := by
  rw [Ri_A,pow_add]
  exact mul_dvd_mul_left _ (dvd_sub (dvd_mul_of_dvd_right ha _) hb)
theorem D_div (i : ℕ) {α b γ δ : (Tri p).Lim}
    (hb : (p:Series p)^diagOrd i ∣ Ri i (gaugeT p*b))
    (hd : (p:Series p)^(diagOrd i+1) ∣ Ri i δ) :
    (p:Series p)^(2+diagOrd i) ∣
      Ri i (triMat α b γ δ).2.2 - 10*(p:Series p)^2*eye i (Series p) := by
  rw [Ri_D]
  apply dvd_add
  · rw [show 2+diagOrd i = 1+(diagOrd i+1) by omega,pow_add,pow_one]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hd _)
  · rw [pow_add]
    exact mul_dvd_mul_left _ hb
variable [Fact p.Prime]
theorem gauge_div (i : ℕ) {b : (Tri p).Lim}
    (hb : (p:(Tri p).Lim)^3 ∣ b)
    (h4 : (p:Series p)^4 ∣ Ri 4 b) (h2 : (p:Series p)^4 ∣ Ri 2 b) :
    (p:Series p)^diagOrd i ∣ Ri i (gaugeT p*b) := by
  by_cases hi : i = 4
  · subst i
    rw [Ri_gauge]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h4 _) _)
      (dvd_mul_of_dvd_right h2 _)
  · rw [diagOrd,if_neg hi]
    exact Ri_dvd i (dvd_mul_of_dvd_right hb _)
end
end AperyBlock
end
section
namespace AperyBlock
open Polynomial Finset AperyTate AperyGamma
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def approx (g : Gamma p) (x : Family p) :=
  ∑ i ∈ range (((base p).pol 4 g.G).natDegree+1),
    (((((base p).pol 4 g.G).coeff i : ZMod (p^4)).val : ℕ) : Family p) * x^i
lemma approx_eq (g : Gamma p) (x : Family p) :
    (p:Family p)^4 ∣ (full p).run x g.G - approx g x := by
  apply (regF p).dvd
  rw [map_sub,sub_eq_zero,System.Scalar.at_run,approx,map_sum]
  let P : (ZMod (p^4))[X] := (base p).pol 4 g.G
  change (P.map ((full p).cast 4)).eval _ = ∑ i ∈ range (P.natDegree+1),
    (Tri p).poly.atN 4 (((P.coeff i).val:Family p)*x^i)
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.map_sum,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    eval_mul,eval_C,eval_pow,eval_X,map_mul,map_natCast,map_pow]
  rw [← map_natCast ((full p).cast 4) (P.coeff i).val, ZMod.natCast_zmod_val]
section
variable {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S[X]) (z : S)
omit [Fact p.Prime] in
lemma kill {d : ℕ} (h : z * (p:S)^d = 0) (x : R) (hx : (p:R)^d ∣ x) :
    C z * σ x = 0 := by
  obtain ⟨t,ht⟩ := hx
  rw [ht,map_mul,map_pow,map_natCast,← mul_assoc,← C_eq_natCast,
      ← map_pow,← map_mul,h,map_zero,zero_mul]
def Short (p : ℕ) (σ : R →+* S[X]) (z : S) (x : R) : Prop :=
  (p:R)^3 ∣ x-1 ∧ (C z * σ x).natDegree ≤ 3
omit [Fact p.Prime] in
lemma deg_add {f g : S[X]} {k : ℕ} (hf : f.natDegree ≤ k) (hg : g.natDegree ≤ k) :
    (f+g).natDegree ≤ k := natDegree_add_le_of_degree_le hf hg
omit [Fact p.Prime] in
lemma deg_sub {f g : S[X]} {k : ℕ} (hf : f.natDegree ≤ k) (hg : g.natDegree ≤ k) :
    (f-g).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hf hg)
omit [Fact p.Prime] in
lemma short_id (h : z * (p:S)^4 = 0) {x y : R}
    (hx : (p:R)^3 ∣ x-1) (hy : (p:R)^3 ∣ y-1) :
    C z * σ (x*y) = C z * σ x + C z * σ y - C z := by
  have ht := mul_dvd_mul hx hy
  rw [← pow_add] at ht
  have he := kill σ z h _ ((pow_dvd_pow (p:R) (by decide : 4 ≤ 3+3)).trans ht)
  rw [map_mul,map_sub,map_sub,map_one] at he
  rw [map_mul]
  linear_combination he
omit [Fact p.Prime] in
lemma short_mul (h : z * (p:S)^4 = 0) {x y : R}
    (hx : Short p σ z x) (hy : Short p σ z y) : Short p σ z (x*y) := by
  constructor
  · rw [show x*y-1 = (x-1)*y+(y-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx.1 _) hy.1
  · rw [short_id σ z h hx.1 hy.1]
    exact deg_sub (deg_add hx.2 hy.2) (by simp)
omit [Fact p.Prime] in
lemma short_quotient (h : z * (p:S)^4 = 0) {x y w : R}
    (hx : (p:R)^3 ∣ x-1) (hy : Short p σ z y) (hw : Short p σ z w)
    (he : x*y = w) : Short p σ z x := by
  refine ⟨hx,?_⟩
  have ht := short_id σ z h hx hy.1
  rw [he] at ht
  rw [show C z * σ x = C z * σ w + C z - C z * σ y by linear_combination -ht]
  exact deg_sub (deg_add hw.2 (by simp)) hy.2
end
section
variable {S : Type*} [CommRing S] (σ : Family p →+* S[X]) (z : S)
lemma gamma_short (h : z * (p:S)^4 = 0) (g : Gamma p)
    {x : Family p} (hx : (σ x).natDegree ≤ 1) : Short p σ z ((full p).run x g.G) := by
  refine ⟨(full p).gamma_dvd g _ (regF p),?_⟩
  have he := kill σ z h _ (approx_eq g x)
  rw [map_sub,mul_sub,sub_eq_zero] at he
  rw [he,approx,map_sum]
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [map_mul,map_pow,map_natCast]
  apply natDegree_mul_le.trans
  have hn := natDegree_pow_le_of_le i hx
  have hs := g.small
  have := mem_range.mp hi
  rw [natDegree_natCast]
  omega
variable (g : Gamma p)
def LinearInputs : Prop :=
  (σ (liftN p)).natDegree ≤ 1 ∧ (σ (liftY p)).natDegree ≤ 1 ∧
  (σ (liftV p)).natDegree ≤ 1 ∧ (σ (a p)).natDegree ≤ 1
lemma raw_short (h : z * (p:S)^4 = 0) (hl : LinearInputs σ) :
    Short p σ z (raw g) := by
  obtain ⟨hn,ht,hv,ha⟩ := hl
  have hh (x : Family p) (hx : (σ x).natDegree ≤ 1) :
      Short p σ z (upG (full p) g (liftN p) (liftY p) x) := by
    simp only [upG]
    apply short_mul σ z h
    · apply short_mul σ z h
      · apply gamma_short σ z h
        rw [map_sub]
        exact deg_sub hx hn
      · apply gamma_short σ z h
        rw [map_add,map_sub]
        exact deg_add (deg_sub hx hn) ht
    · apply gamma_short σ z h
      rw [map_add]
      exact deg_add hx hn
  have hh' (x : Family p) (hx : (σ x).natDegree ≤ 1) :
      Short p σ z (dnG (full p) g (liftY p) (liftV p) x) := by
    simp only [dnG]
    apply short_mul σ z h
    · apply short_mul σ z h
      · apply gamma_short σ z h
        rw [map_add,map_add]
        exact deg_add (deg_add hx ht) hv
      · apply gamma_short σ z h
        rw [map_sub,map_add]
        exact deg_sub (deg_add hx ht) hv
    · exact gamma_short σ z h _ hx
  have h0 : (σ 0).natDegree ≤ 1 := by simp
  exact short_quotient σ z h (raw_dvd g)
    (short_mul σ z h (hh' _ ha) (hh 0 h0)) (short_mul σ z h (hh _ ha) (hh' 0 h0)) (raw_spec g)
lemma sum_short (h7 : 7 ≤ p) (h : z * (p:S)^4 = 0) (hl : LinearInputs σ) :
    Short p σ z (∑ d ∈ range p, GammaV.V p (liftN p) (liftY p) (liftV p) (a p) d) := by
  refine ⟨GammaV.sumV h7 (full p).incl (full p).good _ _ _ _,?_⟩
  obtain ⟨hn,ht,hv,ha⟩ := hl
  rw [map_sum,natDegree_le_iff_coeff_eq_zero]
  have hw := GammaV.Weighted.sum (range p) (fun d hd =>
    GammaV.V_weight (full p).good _ _ _ _ σ hn ht hv ha d (mem_range.mp hd))
  intro i hi
  rw [coeff_C_mul]
  obtain ⟨t,he⟩ := (pow_dvd_pow (p:S) (show 4 ≤ i by omega)).trans (hw i)
  rw [he,← mul_assoc,h,zero_mul]
lemma pg_short (h7 : 7 ≤ p) (h : z*(p:S)^4 = 0) (hl : LinearInputs σ) :
    (C z * σ (PG (blocks g))).natDegree ≤ 3 := by
  have hh := (short_mul σ z h (raw_short σ z g h hl) (sum_short σ z h7 h hl)).2
  simp only [PG,blocks,← mul_sum,map_sub,map_one,mul_sub,mul_one]
  exact deg_sub hh (by simp)
lemma pg_degree (h7 : 7 ≤ p) (h : (p:S)^4 = 0) (hl : LinearInputs σ) :
    (σ (PG (blocks g))).natDegree ≤ 3 := by
  simpa only [map_one,one_mul] using pg_short σ 1 g h7 (by rw [one_mul,h]) hl
lemma ph_degree (h7 : 7 ≤ p) (h : (p:S)^5 = 0) (hl : LinearInputs σ) :
    (σ (PH (blocks g))).natDegree ≤ 4 := by
  have hg := pg_short σ (p:S) g h7 (by rw [← pow_succ',h]) hl
  rw [map_natCast] at hg
  obtain ⟨hn,ht,hv,ha⟩ := hl
  let w := ∑ d ∈ range p, (d:Family p)*GammaV.V p (liftN p) (liftY p) (liftV p) (a p) d
  have hw : (p:Family p)^4 ∣ w := GammaV.sumdV h7 (full p).incl (full p).good _ _ _ _
  have hkill : σ ((raw g-1)*w) = 0 := by
    have hd := mul_dvd_mul (raw_dvd g) hw
    rw [← pow_add] at hd
    have hz := kill σ 1 (by simp [h] : 1 * (p:S)^5 = 0) _
      ((pow_dvd_pow _ (by decide : 5 ≤ 3+4)).trans hd)
    simpa only [map_one,one_mul] using hz
  rw [ph_id,map_add]
  apply deg_add
  · rw [mul_right_comm,map_mul,map_mul,map_natCast]
    exact natDegree_mul_le.trans (Nat.add_le_add hg ha)
  · change (σ (raw g*w)).natDegree ≤ 4
    rw [show raw g*w = (raw g-1)*w+w by ring,map_add,hkill,zero_add]
    exact GammaV.sumdV_degree (full p).good _ _ _ _ σ hn ht hv ha h
end
end
end AperyBlock
end
section
namespace AperyBlock
open Polynomial AperyTate AperyGamma GammaDegree
noncomputable section
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
abbrev ring4 (p k : ℕ) := (Tri p).poly.R k
set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
def sigma4 (p k : ℕ) : Family p →+* (ring4 p k)[X] :=
  (dil4 (ZMod (p^k))).comp ((Params p).bi k)
set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
omit [Fact p.Prime] in
lemma linear4 (k : ℕ) : LinearInputs (S:=ring4 p k) (p:=p) (sigma4 p k) := by
  have hn : sigma4 p k (liftN p) =
      dil4 (ZMod (p^k)) (C X) - dil4 (ZMod (p^k)) (C (C X)) := by
    rw [liftN,n,map_sub,map_sub]
    rfl
  refine ⟨?_,dil4_t _,dil4_v _,dil4_a _⟩
  rw [hn]
  exact deg_sub (dil4_s _) (dil4_t _)
set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
abbrev Small (d k : ℕ) (f : (Tri p).Lim) :=
  Deg (dil2 (ZMod (p^k))) d ((Params p).pol k f)
set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
lemma bounds {P Q : Family p} {α β r : (Tri p).Lim} {k d : ℕ}
    (hf : (Params p).Normal (tvar p) (vvar p) P α β Q r)
    (hd : (p:Family p)^k ∣ P)
    (hg : (sigma4 p (k+1) P).natDegree ≤ d) :
    (p:(Tri p).Lim)^k ∣ α ∧ (p:(Tri p).Lim)^k ∣ β ∧
    Small d (k+1) α ∧ Small (d-1) (k+1) β := by
  have h := hf k
  have h0 : (Params p).bi k P = 0 := by
    obtain ⟨y,hy⟩ := hd
    have hh : (p : ((Params p).R k)[X][X])^k = 0 := (full p).nil k
    rw [hy,map_mul,map_pow,map_natCast,hh,zero_mul]
  rw [h0] at h
  obtain ⟨ha,hb,_⟩ := AperyDivision.form_zero h
  refine ⟨(regT p).dvd ha,(regT p).dvd hb,?_⟩
  exact form_degree _ _ (dil2_t _) (dil2_v _)
    (biDeg_of_dilate _ _ _ hg) (hf (k+1))
set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
lemma bounds_tail {β : (Tri p).Lim} (hd : (p:(Tri p).Lim)^3 ∣ β) (hg : Small 2 4 β) :
    (p:(Tri p).Lim)^3 ∣ (Params p).tail β ∧ Small 1 4 ((Params p).tail β) := by
  constructor
  · apply (regT p).dvd
    change (Params p).pol 3 _ = 0
    obtain ⟨y,hy⟩ := hd
    have hh : (p : ((Params p).R 3)[X])^3 = 0 := (scal p).nil 3
    rw [System.tail,System.pol_ofPol,hy,map_mul,map_pow,map_natCast,hh,zero_mul,divX_zero]
  · intro i hi
    erw [System.tail,System.pol_ofPol,coeff_divX] at hi ⊢
    have := hg (i+1) hi
    omega
set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
structure Certified (g : Gamma p) (α b γ δ : (Tri p).Lim) : Prop extends
    Reduction (blocks g) α b γ δ where
  ha : (p:(Tri p).Lim)^3 ∣ α
  hb : (p:(Tri p).Lim)^3 ∣ b
  hc : (p:(Tri p).Lim)^4 ∣ γ
  hd : (p:(Tri p).Lim)^4 ∣ δ
  da : Small 3 4 α
  db : Small 1 4 b
  dc : Small 4 5 γ
  dd : Small 3 5 δ
set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
theorem certified (hp : 7 ≤ p) (g : Gamma p) :
    ∃ α b γ δ : (Tri p).Lim, Certified g α b γ δ := by
  obtain ⟨hG,hH⟩ := tests (blocks_laws g)
  obtain ⟨α,β,Q,r,hq⟩ := (Params p).division (tvar p) (vvar p) (PG (blocks g))
  obtain ⟨γ,δ,W,s,hw⟩ := (Params p).division (tvar p) (vvar p) (PH (blocks g))
  have hG' : Tests (PG (blocks g)) 1 := fun k t v i _ => hG k t v i (Nat.zero_le _)
  have h1 := difference_of_normal hq (remainder_vanish hq hG')
  have h2 := difference_of_normal hw (remainder_vanish hw hH)
  rw [split_beta (beta_vanish hq hG)] at h1
  obtain ⟨ha,hb,da,db⟩ := bounds hq (pg_div g hp)
    (pg_degree (S:=ring4 p 4) (sigma4 p 4) g hp ((full p).nil 4) (linear4 4))
  obtain ⟨hc,hd,dc,dd⟩ := bounds hw (ph_div g hp)
    (ph_degree (S:=ring4 p 5) (sigma4 p 5) g hp ((full p).nil 5) (linear4 5))
  obtain ⟨hb',db'⟩ := bounds_tail hb db
  exact ⟨α,_,γ,δ,⟨⟨Q,h1⟩,W,h2⟩,ha,hb',hc,hd,da,db',dc,dd⟩
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate AperyGamma PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem unit_ten (h7 : 7 ≤ p) : IsUnit (10:Series p) := by
  have hp : p.Prime := Fact.out
  have hd : ¬p ∣ 10 := by
    rw [show 10 = 2*5 by rfl]
    intro he
    rcases hp.dvd_mul.mp he with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) h
  have hu : IsUnit (10:(base p).Lim) := by
    apply System.unit_of_proj
    intro k
    rw [map_ofNat]
    change IsUnit (10:ZMod (p^k))
    simpa using (ZMod.isUnit_iff_coprime 10 (p^k)).mpr
      ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right k)
  simpa only [map_ofNat] using hu.map (base p).const
theorem divide_entry (h7 : 7 ≤ p) {x y : Series p} {k : ℕ}
    (h : (p:Series p)^(2+k) ∣ x - 10*(p:Series p)^2*y) :
    ∃ z : Series p, x = 10*(p:Series p)^2*z ∧ (p:Series p)^k ∣ z-y := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp (unit_ten h7)
  refine ⟨y+(p:Series p)^k*(e*d),?_,e*d,?_⟩
  · rw [pow_add] at hd
    linear_combination hd - (p:Series p)^2*(p:Series p)^k*d*he
  · ring
def Evaluates (p i m : ℕ) [Fact p.Prime] (U : Mat (Series p))
    (V : Mat (ℚ_[p]⟦X⟧)) : Prop :=
  10*(p:ℚ_[p])^2*((ev (m:ℤ_[p]) U.1.1:ℤ_[p]):ℚ_[p]) = coeff i V.1.1 ∧
  10*(p:ℚ_[p])^2*((ev (m:ℤ_[p]) U.1.2:ℤ_[p]):ℚ_[p]) = coeff i V.1.2 ∧
  10*(p:ℚ_[p])^2*((ev (m:ℤ_[p]) U.2.1:ℤ_[p]):ℚ_[p]) = coeff i V.2.1 ∧
  10*(p:ℚ_[p])^2*((ev (m:ℤ_[p]) U.2.2:ℤ_[p]):ℚ_[p]) = coeff i V.2.2
theorem eval10 (x : Series p) (m : ℕ) :
    ((ev (m:ℤ_[p]) (10*(p:Series p)^2*x):ℤ_[p]):ℚ_[p]) =
      10*(p:ℚ_[p])^2*((ev (m:ℤ_[p]) x:ℤ_[p]):ℚ_[p]) := by
  change PadicInt.Coe.ringHom (p:=p) (ev (m:ℤ_[p]) (10*(p:Series p)^2*x)) = _
  simp only [map_mul,map_ofNat,map_pow,map_natCast]
  rfl
theorem adic_entry (h7 : 7 ≤ p) {g : Gamma p} {α b γ δ : (Tri p).Lim}
    (h : Certified g α b γ δ) (i : ℕ) :
    ∃ U : Mat (Series p), WeightedMat p i U ∧ ∀ m : ℕ, Evaluates p i m U (matAt m α b γ δ) := by
  have ha : (p:Series p)^diagOrd i ∣ Ri i α := by
    by_cases hi : i = 4
    · subst i
      exact Ri_of_degree h.da (by decide)
    · rw [diagOrd,if_neg hi]
      exact Ri_dvd i h.ha
  have hb : (p:Series p)^(2+upperOrd i) ∣ Ri i b := by
    by_cases hi : i = 4
    · subst i
      exact Ri_of_degree h.db (by decide)
    · rw [upperOrd,if_neg hi]
      exact Ri_dvd i h.hb
  have hd : (p:Series p)^(diagOrd i+1) ∣ Ri i δ := by
    by_cases hi : i = 4
    · subst i
      exact Ri_of_degree h.dd (by decide)
    · rw [diagOrd,if_neg hi]
      exact Ri_dvd i h.hd
  have hg := gauge_div i h.hb (Ri_of_degree h.db (by decide)) (Ri_of_degree h.db (by decide))
  obtain ⟨a,ea,wa⟩ := divide_entry h7 (A_div (γ:=γ) (δ:=δ) i ha hg)
  obtain ⟨d,ed,wd⟩ := divide_entry h7 (D_div (α:=α) (γ:=γ) i hg hd)
  obtain ⟨b',eb,wb⟩ := divide_entry h7 (k:=upperOrd i) (x:=Ri i (triMat α b γ δ).1.2)
    (y:=0) (by rw [mul_zero,sub_zero]; exact hb)
  obtain ⟨c,ec,wc⟩ := divide_entry h7 (k:=5) (x:=Ri i (triMat α b γ δ).2.1)
    (y:=0) (by rw [mul_zero,sub_zero]; exact Ri_dvd i (C_div h.ha h.hb h.hc h.hd))
  rw [sub_zero] at wb wc
  refine ⟨((a,b'),(c,d)),⟨wa,wb,wc,wd⟩,?_⟩
  intro m
  have he := triMat_coeff i m α b γ δ
  simp only [entryMap,Prod.mk.injEq,ea,eb,ec,ed,eval10] at he
  exact ⟨he.1.1,he.1.2,he.2.1,he.2.2⟩
theorem adic_matrix (h7 : 7 ≤ p) {g : Gamma p} {α b γ δ : (Tri p).Lim}
    (h : Certified g α b γ δ) :
    ∃ U : ℕ → Mat (Series p), (∀ i, WeightedMat p i (U i)) ∧
      ∀ i m : ℕ, Evaluates p i m (U i) (matAt m α b γ δ) := by
  choose U hU he using adic_entry h7 h
  exact ⟨U,hU,he⟩
end
end AperyBlock
end
section
namespace AperyBlock
open AperyTate AperyGamma PowerSeries AperyFrames
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem lift_entry (m : ℕ) (u : ℕ → Series p) (v : ℚ_[p]⟦X⟧)
    (h : ∀ i, 10*(p:ℚ_[p])^2 * ((ev (m:ℤ_[p]) (u i):ℤ_[p]):ℚ_[p]) = coeff i v) :
    10*(p:ℚ_[p]⟦X⟧)^2 * liftSeries (m:ℤ_[p]) u = v := by
  have he : 10*(p:ℚ_[p]⟦X⟧)^2 = C (10*(p:ℚ_[p])^2) := by
    rw [map_mul,map_pow,map_natCast,map_ofNat]
  ext i
  rw [he,coeff_C_mul,coeff_liftSeries,h]
theorem lift_matrix (m : ℕ) {U : ℕ → Mat (Series p)} {V : Mat (ℚ_[p]⟦X⟧)}
    (h : ∀ i, Evaluates p i m (U i) V) :
    (10*(p:ℚ_[p]⟦X⟧)^2) • liftMat (m:ℤ_[p]) U = V := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact lift_entry m (fun i => (U i).1.1) V.1.1 (fun i => (h i).1)
  · exact lift_entry m (fun i => (U i).1.2) V.1.2 (fun i => (h i).2.1)
  · exact lift_entry m (fun i => (U i).2.1) V.2.1 (fun i => (h i).2.2.1)
  · exact lift_entry m (fun i => (U i).2.2) V.2.2 (fun i => (h i).2.2.2)
theorem acts_on_states {g : Gamma p} {α b γ δ : (Tri p).Lim}
    (h : Certified g α b γ δ) {U : ℕ → Mat (Series p)}
    (he : ∀ i m : ℕ, Evaluates p i m (U i) (matAt m α b γ δ)) : OnStates U := by
  intro m
  have hn : (10*(p:ℚ_[p]⟦X⟧)^2) ≠ 0 := by
    intro h0
    have hc := congrArg constantCoeff h0
    rw [map_mul,map_pow,map_natCast,map_ofNat,map_zero] at hc
    have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hp)) hc
  apply smul_right_injective _ hn
  dsimp only
  rw [← smul_mulV,lift_matrix m (fun i => he i m)]
  have hm := matrix_transfer (blocks_laws g) h.toReduction m
  exact Prod.ext hm.1 hm.2
theorem states_exist (h7 : 7 ≤ p) :
    ∃ U : ℕ → Mat (Series p), (∀ i, WeightedMat p i (U i)) ∧ OnStates U := by
  obtain ⟨g⟩ := gamma_exists h7
  obtain ⟨α,b,γ,δ,h⟩ := certified h7 g
  obtain ⟨U,hU,hE⟩ := adic_matrix h7 h
  exact ⟨U,hU,acts_on_states h hE⟩
end
end AperyBlock
end
section
namespace OMA.S_oeis_a362728
open PowerSeries in
theorem reduced_main (h : EulerApery.QGood EulerApery.input728) : ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else (A108628 (k - 1) : ℚ)) →
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, diag E (n * p ^ r) - diag E (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * m := by
  exact EulerApery.reduce728 h
end OMA.S_oeis_a362728
end
section
namespace OMA.S_oeis_a362728
open PowerSeries in
theorem of_curves (h : AperyResidues.Curves) : ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else (A108628 (k-1) : ℚ)) →
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, diag E (n * p ^ r) - diag E (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * m := by
  exact reduced_main (AperyResidues.curves_Q EulerApery.seed726 EulerApery.seed728 h).2
end OMA.S_oeis_a362728
end
section
namespace AperyFrames
open AperyBlock
theorem all_frames : Frames := by
  intro p hp h7
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,hw,ha⟩ := states_exist h7
  obtain ⟨D,hc⟩ := conjugates h7 (A 0) (near_zero hw) ha.fits
  obtain ⟨T⟩ := ha.transport h7 hc.origin hw
  exact frame_build hc (reflection h7 (ha.degree_zero h7) hc) T h7
theorem all_curves : AperyResidues.Curves := curves_of_frames all_frames
end AperyFrames
namespace OMA.S_oeis_a362728
open PowerSeries in
theorem solved : ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else (A108628 (k - 1) : ℚ)) →
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, diag E (n * p ^ r) - diag E (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * m := by
  exact of_curves AperyFrames.all_curves
end OMA.S_oeis_a362728
end
theorem OMA.solution : type_of% @OMA.S_oeis_a362728.main := by
  exact OMA.S_oeis_a362728.solved
