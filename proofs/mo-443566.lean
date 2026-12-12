import OMAStatements.S_mo_443566
import Mathlib

/-!
# A length obstruction and billiard models in the disk

The common-polynomial argument comes from our spherical-net solution
to MO 407338, with the derivation lemma from @bufoproover, MO 481200.
Here there are radial reaction terms. The relation r · (|p|² − 1) = 0
survives passage to the ultraproduct, so r · p · Dp always vanishes.

For a target t let h be the first integer strictly above t/(2π).
Use a regular star walk with h turns. As the number n of edges increases
its length tends to 2πh. Stop the first time it exceeds t. To see that
the overshoot vanishes, put a = πh/n. Then n(a − sin a) < π. Since
a − sin a is increasing and positive for positive a, the half-angle
must be small. The preceding walk has longer chords, so we overshoot
by at most one chord.
-/

namespace DiskNets
open scoped TensorProduct
-- Derivation on a transcendental element, from @bufoproover, MO 481200.
lemma fieldDeriv {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (a : K) (ha : Transcendental k a) : ∃ D : Derivation k K K, D a = 1 := by
  classical
  let v : ({a} : Set K) := ⟨a, Set.mem_singleton a⟩
  have hs : AlgebraicIndepOn k id {a} :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun z : ({a} : Set K) => (z : K)) v).mpr ha
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  let B := Algebra.adjoin k (Set.range ((↑) : t → K))
  let T := IntermediateField.adjoin k (Set.range ((↑) : t → K))
  let _ : Algebra (↥B) (↥T) := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin k _
  have : IsScalarTower (↥B) (↥T) K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing (↥B) (↥T) := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin k _
  have : Algebra.IsAlgebraic T K := ht.isAlgebraic_field
  have : Algebra.FormallyEtale T K := Algebra.FormallyEtale.of_isSeparable T K
  have : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallyEtale B K := Algebra.FormallyEtale.comp B T K
  let e := ht.1.aevalEquiv
  let b : t := ⟨a, hst (Set.mem_singleton a)⟩
  let φ : MvPolynomial t k →ₐ[k] K := (Algebra.ofId B K).restrictScalars k |>.comp e.toAlgHom
  let db : B →ₗ[k] K := (φ.toLinearMap.comp (MvPolynomial.pderiv b).toLinearMap).comp e.symm.toLinearMap
  let d : Derivation k B K := Derivation.mk' db (by
    intro x y
    simp only [db, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, Algebra.smul_def, AlgHom.toLinearMap_apply, φ]
    aesop)
  let bmap : K →ₗ[K] Ω[B⁄k] →ₗ[B] K := {
    toFun := fun x => x • d.liftKaehlerDifferential
    map_add' := fun _ _ => add_smul _ _ _
    map_smul' := fun _ _ => smul_assoc _ _ _ }
  let g : K ⊗[B] Ω[B⁄k] →ₗ[K] K := TensorProduct.AlgebraTensorModule.lift bmap
  let D : Derivation k K K := (g.comp (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k B K).symm.toLinearMap).compDer (KaehlerDifferential.D k K)
  let z : B := e (MvPolynomial.X b)
  have hz : algebraMap B K z = a := by
    change (MvPolynomial.aeval ((↑) : t → K) (MvPolynomial.X b)) = a
    simp [b]
  refine ⟨D, ?_⟩
  rw [← hz]
  change g ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k B K).symm
    ((KaehlerDifferential.D k K) (algebraMap B K z))) = 1
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [g, bmap, d, db, z]

end DiskNets

namespace DiskNets
open Filter Polynomial
noncomputable section

/-- One relation for a whole family. If no such polynomial exists, select
a realization avoiding each finite list of polynomials. In the ultraproduct
their value would be transcendental, detected by a derivation. -/
lemma common {T : Type} (f : T → ℝ)
    (rigid : ∀ {ι K : Type} [Field K] [CharZero K] (x : ι → T)
      (φ : (ι → ℝ) →+* K) (D : Derivation ℚ K K), D (φ (f ∘ x)) = 0) :
    ∃ P : ℚ[X], P ≠ 0 ∧ ∀ t, aeval (f t) P = 0 := by
  classical
  by_contra! bad
  let J := {p : ℚ[X] // p ≠ 0}
  let ι := Finset J
  have e (s : ι) : ∃ t, ∀ p ∈ s, aeval (f t) p.val ≠ 0 := by
    obtain ⟨t,h⟩ := bad (∏ p ∈ s, p.val)
      (Finset.prod_ne_zero_iff.mpr fun p _ => p.property)
    rw [map_prod] at h
    exact ⟨t,Finset.prod_ne_zero_iff.mp h⟩
  choose x hx using e
  let U := Ultrafilter.of (atTop : Filter ι)
  let K := Germ (U : Filter ι) ℝ
  let φ : (ι → ℝ) →+* K := Germ.coeRingHom (R := ℝ) (U : Filter ι)
  let _ : Field K := inferInstanceAs (Field (Germ (U : Filter ι) ℝ))
  have : CharZero K := charZero_of_injective_ringHom ((φ.comp (Pi.constRingHom ι ℝ)).injective)
  let v := f ∘ x
  have alg : IsAlgebraic ℚ (φ v) := by
    by_contra tr
    obtain ⟨D,h⟩ := fieldDeriv (φ v) (show Transcendental ℚ (φ v) from tr)
    exact zero_ne_one ((rigid x φ D).symm.trans h)
  obtain ⟨p,hn,h⟩ := alg
  have c : φ (aeval v p) = 0 :=
    (aeval_algHom_apply φ.toRatAlgHom v p).symm.trans h
  have z : aeval v p =ᶠ[(U:Filter ι)] (0 : ι → ℝ) :=
    Germ.coe_eq.mp (c.trans (map_zero φ).symm)
  let P : J := ⟨p,hn⟩
  have hP : ∀ᶠ s in (U:Filter ι), P ∈ s :=
    ((eventually_ge_atTop ({P}:ι)).mono (fun s h => h (Finset.mem_singleton_self P))).filter_mono
      (Ultrafilter.of_le _)
  obtain ⟨s,b,k⟩ := (z.and hP).exists
  apply hx s P k
  exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ι => ℝ) s) v p).trans b

end
end DiskNets

namespace DiskNets
open OMA.S_mo_443566
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def inner2 (p v : Fin 2 → K) : K := ∑ j, p j*v j
def action (D : Derivation ℚ K K) (p v : Fin 2 → K) := ∑ j, D (p j)*v j

lemma tangent (D : Derivation ℚ K K) {p : Fin 2 → K} (h : inner2 p p = 1) :
    action D p p = 0 := by
  have d := congrArg D h
  simp only [inner2,map_sum,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at d
  rw [Finset.sum_add_distrib,←two_mul] at d
  unfold action
  simp_rw [mul_comm (D _)]
  exact (mul_eq_zero.mp d).resolve_left two_ne_zero

variable {n k : ℕ}
omit [CharZero K] in
lemma tally (g : Graph n k) (h : Fin k → Fin n) (P : Fin n → Fin 2 → K)
    (V : Fin k → Fin 2 → K) :
    (∑ i, ∑ j, P i j * ∑ e, (weight g e : K) * (if h e = i then V e j else 0)) =
    ∑ e, (weight g e : K) * ∑ j, P (h e) j * V e j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans _ (Finset.sum_comm (f := fun j e => (weight g e : K)*(P (h e) j*V e j)))
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp [mul_ite,mul_left_comm]

lemma edge (D : Derivation ℚ K K) {p v : Fin 2 → K} {l : K}
    (hv : inner2 v v = 1) :
    action D (fun j => p j + l*v j) v - action D p v = D l := by
  have e : action D (fun j => p j + l*v j) v - action D p v =
      l * action D v v + D l * inner2 v v := by
    simp only [action,inner2,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_add,Derivation.leibniz,smul_eq_mul]
    ring
  rw [e,tangent D hv,hv]
  ring

lemma stationary {n k : ℕ} (D : Derivation ℚ K K) (g : Graph n k)
    (p : Fin n → Fin 2 → K) (v : Fin k → Fin 2 → K) (l : Fin k → K) (r : Fin n → K)
    (radial : ∀ i, r i * (inner2 (p i) (p i) - 1) = 0)
    (unit : ∀ e, inner2 (v e) (v e) = 1)
    (seg : ∀ e, p (g.dst e) = fun j => p (g.src e) j + l e*v e j)
    (bal : ∀ i j, ∑ e, (weight g e:K) *
      ((if g.dst e = i then v e j else 0)-(if g.src e = i then v e j else 0)) = r i*p i j) :
    D (∑ e, (weight g e:K)*l e) = 0 := by
  have h (e : Fin k) : D (l e) =
      action D (p (g.dst e)) (v e) - action D (p (g.src e)) (v e) := by
    rw [seg]
    exact (edge D (unit e)).symm
  simp only [map_sum,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,
    mul_zero,add_zero,h,mul_sub,Finset.sum_sub_distrib,action] at bal ⊢
  rw [←tally g g.dst (fun i j => D (p i j)) v,←tally g g.src (fun i j => D (p i j)) v]
  simp only [←Finset.sum_sub_distrib,←mul_sub,bal]
  apply Finset.sum_eq_zero
  intro i _
  rw [show (∑ j, D (p i j)*(r i*p i j)) = r i * action D (p i) (p i) by
    simp only [action,Finset.mul_sum,mul_left_comm (D _)]]
  rcases mul_eq_zero.mp (radial i) with hr|hu
  · rw [hr,zero_mul]
  · rw [tangent D (sub_eq_zero.mp hu),mul_zero]

end
end DiskNets

namespace DiskNets
open OMA.S_mo_443566 Real
noncomputable section
variable {n k : ℕ}

lemma equation (g : Graph n k) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ ∀ a, net g a → Polynomial.aeval (total g a) P = 0 := by
  let T := {a : Frame n k // net g a}
  let f := fun x : T => total g x.val
  suffices u : ∃ P : Polynomial ℚ, P ≠ 0 ∧ ∀ t, Polynomial.aeval (f t) P = 0 by
    obtain ⟨P,hp,e⟩ := u
    exact ⟨P,hp,fun a h => e ⟨a,h⟩⟩
  apply common
  intro ι K _ _ x F D
  let p := fun i j (y : ι) => (x y).val.p i j
  let v := fun e j (y : ι) => (x y).val.u e j
  let l := fun e (y : ι) => (x y).val.len e
  let r := fun i (y : ι) => (x y).val.reaction i
  have t : f ∘ x = ∑ e, (weight g e : ι → ℝ) * l e := by
    funext y
    simp only [Function.comp_apply,f,total,Finset.sum_apply,Pi.mul_apply,Pi.natCast_apply,l]
  rw [t,map_sum]
  simp only [map_mul,map_natCast]
  apply stationary D g (fun i j => F (p i j)) (fun e j => F (v e j))
    (fun e => F (l e)) (fun i => F (r i))
  · intro i
    have h : r i * ((∑ j, p i j * p i j) - 1) = 0 := by
      funext y
      rw [Pi.mul_apply,Pi.sub_apply,Finset.sum_apply]
      exact ((x y).property.1 i).2
    simpa only [inner2,map_zero,map_one,map_sub,map_sum,map_mul] using congrArg F h
  · intro e
    have h : ∑ j, v e j * v e j = 1 := by
      funext y
      rw [Finset.sum_apply]
      exact ((x y).property.2.1 e).2.1
    simpa only [inner2,map_one,map_sum,map_mul] using congrArg F h
  · intro e
    funext j
    have u : p (g.dst e) j = p (g.src e) j + l e * v e j := by
      funext y
      exact ((x y).property.2.1 e).2.2 j
    rw [u,map_add,map_mul]
  · intro i j
    have h : ∑ e, (weight g e : ι → ℝ) *
        ((if g.dst e = i then v e j else 0) -
         (if g.src e = i then v e j else 0)) = r i * p i j := by
      funext y
      rw [Finset.sum_apply]
      apply Eq.trans _ ((x y).property.2.2 i j)
      apply Finset.sum_congr rfl
      intro e _
      simp only [Pi.mul_apply,Pi.natCast_apply,Pi.sub_apply,ite_apply,Pi.zero_apply,v]
    simpa only [map_sum,map_mul,map_natCast,apply_ite F,map_zero,map_sub] using congrArg F h

lemma rigidity (g : Graph n k) : (spectrum g).Finite ∧
    ∀ L ∈ spectrum g, IsAlgebraic ℚ L ∧ ∀ p : ℕ, IsAlgebraic ℚ (L / √p) := by
  obtain ⟨P,hP,H⟩ := equation g
  constructor
  · apply (P.aroots ℝ).finite_toSet.subset
    rintro _ ⟨a,h,rfl⟩
    exact Polynomial.mem_aroots.mpr ⟨hP,H a h⟩
  rintro _ ⟨a,h,rfl⟩
  have u : IsAlgebraic ℚ (total g a) := ⟨P,hP,H a h⟩
  refine ⟨u,fun p => ?_⟩
  have b : IsAlgebraic ℚ (√p) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [sq_sqrt (by positivity)]
    exact isAlgebraic_natCast p
  rw [div_eq_mul_inv]
  exact u.mul b.inv

end
end DiskNets

namespace DiskNets
open OMA.S_mo_443566 Real Filter
open scoped Topology
noncomputable section

lemma turns_pos (t : ℝ) : 0 < turns t := Nat.succ_pos _

lemma angle {h N : ℕ} (hp : 0 < h) (hl : 2*h < N) :
    0 < π*h/N ∧ π*h/N < π/2 := by
  have np : 0 < N := by omega
  refine ⟨by positivity,(div_lt_iff₀ (by positivity : (0:ℝ)<N)).mpr ?_⟩
  have u : 2 * (h:ℝ) < N := by exact_mod_cast hl
  nlinarith [mul_lt_mul_of_pos_left u pi_pos]

lemma chord (b a : ℝ) :
    (cos (b+2*a) - cos b)^2 + (sin (b+2*a) - sin b)^2 = (2 * sin a)^2 := by
  have t : (cos (b+2*a) - cos b)^2 + (sin (b+2*a) - sin b)^2 =
      2 - 2 * cos ((b+2*a)-b) := by
    rw [cos_sub]
    linear_combination cos_sq_add_sin_sq (b+2*a) + cos_sq_add_sin_sq b
  rw [t,show b+2*a-b=2*a by ring,cos_two_mul']
  linear_combination -2 * cos_sq_add_sin_sq a

lemma path {h N : ℕ} (hp : 0 < h) (hl : 2*h < N) : billiard N (step h N) := by
  have np : 0 < N := by omega
  let a := π*h/N
  have ap : 0 < a := (angle hp hl).1
  have aq : a < π/2 := (angle hp hl).2
  have sp := sin_pos_of_pos_of_lt_pi ap (by linarith [pi_pos])
  have sq := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ a) le_rfl aq
  rw [sin_pi_div_two] at sq
  refine ⟨np,show 0 < 2*sin a by positivity,show 2*sin a < 2 by linarith,
    fun j => cos (j*(2*a)),fun j => sin (j*(2*a)),?_⟩
  intro j
  have per : ((j+N:ℕ):ℝ)*(2*a) = j*(2*a) + h*(2*π) := by
    unfold a
    push_cast
    field_simp
  have nxt : ((j+1:ℕ):ℝ)*(2*a) = j*(2*a) + 2*a := by push_cast;ring
  have prv : (j:ℝ)*(2*a) = ((j+1:ℕ):ℝ)*(2*a) - 2*a := by push_cast;ring
  have nxt2 : ((j+2:ℕ):ℝ)*(2*a) = ((j+1:ℕ):ℝ)*(2*a) + 2*a := by push_cast;ring
  dsimp only
  refine ⟨cos_sq_add_sin_sq _,?_,?_,?_,2*cos (2*a),?_,?_⟩
  · rw [per,cos_add_nat_mul_two_pi]
  · rw [per,sin_add_nat_mul_two_pi]
  · rw [nxt]
    exact chord _ a
  · rw [prv,nxt2,cos_add,cos_sub];ring
  · rw [prv,nxt2,sin_add,sin_sub];ring

lemma exists_over (t : ℝ) : ∃ N, exceeds t N := by
  let h := turns t
  have hp : 0 < h := turns_pos t
  have lim : Tendsto (fun m : ℕ => π*h/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l := (continuous_sinc.tendsto 0).comp lim
  rw [sinc_zero] at l
  have f := l.const_mul (2*π*h)
  rw [mul_one] at f
  have g : t < 2*π*h := by
    unfold h turns
    rw [Nat.cast_add,Nat.cast_one,mul_comm (2*π)]
    exact (div_lt_iff₀ two_pi_pos).mp (Nat.lt_floor_add_one _)
  obtain ⟨N,hN,b⟩ := ((eventually_gt_atTop (2*h)).and (f.eventually (lt_mem_nhds g))).exists
  refine ⟨N,hN,b.trans_eq ?_⟩
  change 2*π*h*sinc (π*h/N) = N * step h N
  rw [sinc_of_ne_zero (angle hp hN).1.ne']
  have np : 0 < N := by omega
  unfold step
  field_simp

end
end DiskNets

namespace DiskNets
open OMA.S_mo_443566 Real Filter
open scoped Topology
noncomputable section

/-- Above a threshold every star crossing its target with this winding
number has small half-angle. Use monotonicity of x − sin x via Lipschitz. -/
lemma small {d t : ℝ} {n : ℕ} (hd : 0 < d)
    (ht : 2*π/(d - sin d) < t) (H : exceeds t n) : π * turns t / n < d := by
  have dp : 0 < d - sin d := sub_pos.mpr (sin_lt hd)
  have tp : 0 < t := lt_trans (by positivity) ht
  let h := turns t
  have hn : 2*h < n := H.1
  have np : 0 < n := by omega
  let a := π*h/n
  have w : t < (n:ℝ)*(2*sin a) := H.2
  have top : t < 2*(n:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left (sin_le_one a) (Nat.cast_nonneg (α:=ℝ) n)]
  have low : 2*π*(h:ℝ) ≤ t + 2*π := by
    have c := (le_div_iff₀ two_pi_pos).mp
      (Nat.floor_le (div_nonneg tp.le two_pi_pos.le))
    unfold h turns
    push_cast
    linarith
  have form : a*(n:ℝ) = π*h := div_mul_cancel₀ _ (by positivity)
  change a < d
  by_contra! hda
  have b := le_trans (le_abs_self _) (abs_sin_sub_sin_le a d)
  rw [abs_of_nonneg (sub_nonneg.mpr hda)] at b
  have c := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) n)
  have large := (div_lt_iff₀ dp).mp (ht.trans top)
  linarith

lemma gap {d t : ℝ} {n : ℕ} (hd : 0 < d) (du : d ≤ π/4)
    (ht : 2*π/(d - sin d) < t) (H : IsLeast {m | exceeds t m} n) :
    star (turns t) n - t < 2*d := by
  let h := turns t
  have hp : 0 < h := turns_pos t
  have hn : 2*h < n := H.1.1
  have np : 0 < n := by omega
  have s : π*h/n < d := small hd ht H.1
  have w := (div_lt_iff₀ (show (0:ℝ) < n by positivity)).mp (s.trans_le du)
  have b : (4:ℝ) * h < n := by
    apply lt_of_mul_lt_mul_left _ pi_pos.le
    linarith
  have b' : 4*h < n := by exact_mod_cast b
  let m := n-1
  have hm : 2*h < m := by unfold m;omega
  have mn : m < n := by unfold m;omega
  have prev : star h m ≤ t := le_of_not_gt fun v => mn.not_ge (H.2 ⟨hm,v⟩)
  have cmp : π*h/n ≤ π*h/m :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < m by omega))
      (by exact_mod_cast mn.le)
  have ok := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ π*h/n by linarith [(angle hp hn).1,pi_pos]) (angle hp hm).2.le cmp
  have step_le : step h n ≤ step h m := mul_le_mul_of_nonneg_left ok (by norm_num)
  have step_lt : step h n < 2*d :=
    mul_lt_mul_of_pos_left ((sin_le (angle hp hn).1.le).trans_lt s) (by norm_num)
  have size : (n:ℝ) = (m:ℝ)+1 := by exact_mod_cast (by unfold m;omega : n=m+1)
  change star h n - t < 2*d
  unfold OMA.S_mo_443566.star at prev ⊢
  rw [size]
  linarith [mul_le_mul_of_nonneg_left step_le (Nat.cast_nonneg (α:=ℝ) m)]

end
end DiskNets

open DiskNets OMA.S_mo_443566 Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_443566.main := by
  classical
  let N (t : ℝ) := Nat.find (exists_over t)
  have best (t : ℝ) : IsLeast {m | exceeds t m} (N t) :=
    ⟨Nat.find_spec (exists_over t),fun _ v => Nat.find_min' (exists_over t) v⟩
  have lim : Tendsto (fun t => star (turns t) (N t) - t) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · exact fun b hb => Eventually.of_forall fun t => hb.trans (sub_pos.mpr (best t).1.2)
    intro b hb
    let d := min (π/4) (b/2)
    have hd : 0 < d := by unfold d;positivity
    filter_upwards [eventually_gt_atTop (2*π/(d-sin d))] with t ht
    exact (gap hd (min_le_left _ _) ht (best t)).trans_le
      (by linarith [show d ≤ b/2 from min_le_right _ _])
  refine ⟨fun _ _ => rigidity,N,fun t =>
    ⟨best t,DiskNets.path (turns_pos t) (best t).1.1⟩,lim,?_⟩
  exact lim.comp ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pi_pos)
