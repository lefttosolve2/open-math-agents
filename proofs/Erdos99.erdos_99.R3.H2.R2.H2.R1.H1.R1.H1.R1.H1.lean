import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1

/-
# A planar stress inequality from a polygon of cumulative forces

Solution of Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.H1.
Parent formulation by @ddanila in PR 266215. The triangle exclusion is
unnecessary for this step. No claim is made here about the full conjecture.

Related background: R. Connelly, Rigidity and energy, Invent. Math. 66
(1982), Theorem 5, on stresses of convex polygons. Here the positive
contact network can have interior vertices. We use a different direct
argument, passing to an auxiliary convex polygon on the dual side.

1. For a symmetric form annihilating the affine functions of a strictly
   convex polygon, positive off-diagonal entries away from the boundary
   edges suffice. Prove this by peeling off positive parts of affine
   functions, with a chord or supporting line as the zero set.
2. In the contact graph, disjoint paths cannot link alternating exposed
   points. Sum the principal angular increments of their difference on
   the product grid of the two paths. This avoids any topological
   regularity assumptions on the paths.
3. Order the loaded diameter endpoints by outward normal. The partial
   sums of the loads form a strictly convex polygon: use the oriented
   areas of triples of points on a circle and sum over three blocks.
   No proper nonempty interval has zero total force, so the noncrossing
   partition into contact components must consist of one class.
4. Solve the contact network for injections at consecutive terminals.
   The maximum principle and step 2 give a sign for every separated
   pair of injections. Under the cyclic difference map, the inverse
   contact form and its antipodal translate, subtracted from the
   diagonal compliance, have the sign in step 1. Equilibrium kills
   the coordinates of the force polygon, giving positive semidefiniteness.
5. Apply this bound to opposite loads on paired terminals and complete
   the square. Compress repeated edges only in the diameter term.
   Apply the scalar result to the two real coordinates separately.
-/

/- A hinge proof for polygon stresses. -/
namespace ForcePolygon
open Finset
variable {I : Type} {τ : Equiv.Perm I}
    {Q : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ}

def Apart (τ : Equiv.Perm I) (f g : I → ℝ) : Prop :=
  ∀ i j, 0 < f i → 0 < g j → i ≠ j ∧ τ i ≠ j ∧ τ j ≠ i

def Off (τ : Equiv.Perm I) (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f g, (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) → Apart τ f g → 0 ≤ Q f g

def Cuts (τ : Equiv.Perm I) (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ S : Finset I, S.Nonempty → ∃ z : I → ℝ,
    (∀ y, Q z y = 0) ∧ (∃ i, 0 < z i) ∧ (∀ i, 0 < z i → i ∈ S) ∧
    (∀ i ∈ S, z i ≠ 0) ∧ (∀ i, 0 ≤ z i * z (τ i))

lemma gap {z : I → ℝ} (hz : ∀ i, 0 ≤ z i * z (τ i))
    {i j : I} (hi : 0 < z i) (hj : z j < 0) : i ≠ j ∧ τ i ≠ j ∧ τ j ≠ i := by
  refine ⟨?_,?_,?_⟩
  · intro h
    subst j
    exact hi.not_ge hj.le
  · rintro rfl
    exact (mul_neg_of_pos_of_neg hi hj).not_ge (hz _)
  · rintro rfl
    exact (mul_neg_of_neg_of_pos hj hi).not_ge (hz _)

lemma hinge_pair (off : Off τ Q) {z : I → ℝ} (hz : ∀ i, 0 ≤ z i * z (τ i))
    (hker : ∀ y, Q z y = 0) {g : I → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hs : ∀ i, 0 < g i → z i ≠ 0) :
    0 ≤ Q (fun i => max (z i) 0) g := by
  let p := fun i => max (z i) 0
  let q := fun i => max (-z i) 0
  let u := fun i => if 0 < z i then g i else 0
  let v := fun i => if 0 < z i then 0 else g i
  have he : z = p-q := by ext i; simp [p,q]
  have hge : g = u+v := by ext i; simp [u,v]; split <;> simp
  have hpu : Q p u = Q q u := by
    have H := hker u
    rw [he,map_sub,LinearMap.sub_apply] at H
    exact sub_eq_zero.mp H
  have hv : 0 ≤ Q p v := by
    apply off _ _ (fun i => le_max_right _ _) (fun i => by unfold v; split <;> simp [hg])
    intro i j hi hj
    have hi' : 0 < z i := by simpa [p] using hi
    have hj' : z j < 0 := by
      unfold v at hj
      split at hj
      · exact False.elim (lt_irrefl _ hj)
      next h => exact lt_of_le_of_ne (le_of_not_gt h) (hs j hj)
    exact gap hz hi' hj'
  have hu : 0 ≤ Q q u := by
    apply off _ _ (fun i => le_max_right _ _) (fun i => by unfold u; split <;> simp [hg])
    intro i j hi hj
    have hi' : z i < 0 := by simpa [q] using hi
    have hj' : 0 < z j := by unfold u at hj; split at hj <;> grind
    obtain ⟨a,b,c⟩ := gap hz hj' hi'
    exact ⟨Ne.symm a,c,b⟩
  change 0 ≤ Q p g
  rw [hge,map_add,hpu]
  exact add_nonneg hu hv

variable [Fintype I]

lemma reduce_height (off : Off τ Q) (cuts : Cuts τ Q)
    (sym : ∀ x y, Q x y = Q y x) (S : Finset I)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∀ i, i ∈ S ↔ 0 < f i) :
    0 ≤ Q f f := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · have h0 : f = 0 := by
        ext i
        exact le_antisymm (le_of_not_gt fun hi => by simpa [h] using (hs i).mpr hi) (hf i)
      simp [h0]
    obtain ⟨z,hk,⟨a,ha⟩,hp,hz,hno⟩ := cuts S h
    let P := univ.filter (fun i => 0 < z i)
    obtain ⟨j,hj,hmin⟩ := P.exists_min_image (fun i => f i / z i)
      ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    have hj' := (mem_filter.mp hj).2
    let t := f j / z j
    have ht : 0 < t := div_pos ((hs j).mp (hp j hj')) hj'
    let p := fun i => max (z i) 0
    let g := f - t • p
    have hg (i) : 0 ≤ g i := by
      change 0 ≤ f i - t * max (z i) 0
      rcases le_or_gt (z i) 0 with hi|hi
      · simpa [max_eq_right hi] using hf i
      rw [max_eq_left hi.le, sub_nonneg]
      exact (le_div_iff₀ hi).mp (hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    have hj0 : g j = 0 := by
      change f j - (f j / z j) * max (z j) 0 = 0
      rw [max_eq_left hj'.le,div_mul_cancel₀ _ hj'.ne',sub_self]
    let T := univ.filter (fun i => 0 < g i)
    have hT (i) : i ∈ T ↔ 0 < g i := by simp [T]
    have hsub : T ⊆ S := by
      intro i hi
      have h' := (hT i).mp hi
      change 0 < f i - t * max (z i) 0 at h'
      exact (hs i).mpr ((mul_nonneg ht.le (le_max_right _ _)).trans_lt (sub_pos.mp h'))
    have hne : ¬ S ⊆ T := fun h' => ((hT j).mp (h' (hp j hj'))).ne' hj0
    have hgg := ih T ⟨hsub,hne⟩ g hg hT
    have hpf : 0 ≤ Q p f := hinge_pair off hno hk hf (fun i hi => hz i ((hs i).mpr hi))
    have hpg : 0 ≤ Q p g :=
      hinge_pair off hno hk hg (fun i hi => hz i (hsub ((hT i).mpr hi)))
    have eq : Q g g + t * Q p g + t * Q p f = Q f f := by
      have h1 : Q g g + t * Q p g = Q f g := by
        have H : Q g g = Q f g - t * Q p g := by
          exact (congrArg (fun L : (I → ℝ) →ₗ[ℝ] ℝ => L g) (show Q g = Q f - t • Q p by rw [show g = f - t • p from rfl,map_sub,map_smul]))
        linarith
      rw [h1,sym f g]
      simp [g,LinearMap.sub_apply,LinearMap.smul_apply]
    rw [← eq]
    exact add_nonneg (add_nonneg hgg (mul_nonneg ht.le hpg)) (mul_nonneg ht.le hpf)

/-- A finite hinge criterion for positive semidefiniteness. -/
theorem semidefinite (off : Off τ Q) (cuts : Cuts τ Q)
    (sym : ∀ x y, Q x y = Q y x) (h0 : ∀ c : ℝ, ∀ x, Q (fun _ => c) x = 0)
    (f : I → ℝ) : 0 ≤ Q f f := by
  classical
  obtain ⟨c,hc⟩ := (univ.image fun i => -f i).exists_le
  let g := f + fun _ => c
  have hg (i) : 0 ≤ g i := by
    change 0 ≤ f i + c
    linarith [hc (-f i) (mem_image_of_mem _ (mem_univ i))]
  have H := reduce_height off cuts sym (univ.filter fun i => 0 < g i) g hg (by simp)
  have he : Q g g = Q f f := by
    unfold g
    rw [map_add Q,LinearMap.add_apply,h0,add_zero,sym,map_add Q,LinearMap.add_apply,h0,add_zero]
  rwa [he] at H

end ForcePolygon

/- Angular increments on the grid of two disjoint contact paths. -/
namespace ContactTurns
open Real
noncomputable section

def turn (a b : ℂ) : ℝ := (b / a).arg
def Acute (a b : ℂ) : Prop := 0 < a.re * b.re + a.im * b.im

lemma Acute.left {a b : ℂ} (h : Acute a b) : a ≠ 0 := by
  rintro rfl
  simp [Acute] at h

lemma Acute.symm {a b : ℂ} (h : Acute a b) : Acute b a := by
  simpa [Acute,mul_comm] using h

lemma Acute.right {a b : ℂ} (h : Acute a b) : b ≠ 0 := h.symm.left

lemma Acute.bound {a b : ℂ} (h : Acute a b) : |turn a b| < π / 2 := by
  refine Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ?_)
  rw [Complex.div_re,← add_div]
  exact div_pos (by simpa [Acute,mul_comm] using h) (Complex.normSq_pos.mpr h.left)

lemma Acute.by_norm {a b : ℂ} (h : ‖b-a‖^2 < ‖a‖^2 + ‖b‖^2) : Acute a b := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at h
  unfold Acute
  nlinarith

lemma Acute.unit {a b : ℂ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) (hab : ‖b-a‖ ≤ 1) :
    Acute a b := by
  apply by_norm
  nlinarith [norm_nonneg (b-a)]

lemma join {a b c : ℂ} (h : Acute a b) (h' : Acute b c) :
    turn a b + turn b c = turn a c := by
  have H := h.bound
  have H' := h'.bound
  unfold turn at *
  rw [← (Complex.arg_mul_eq_add_arg_iff (div_ne_zero h.right h.left)
    (div_ne_zero h'.right h'.left)).mpr]
  · congr 1
    field_simp [h.left,h.right]
  · constructor <;> linarith [(abs_lt.mp H).1,(abs_lt.mp H).2,(abs_lt.mp H').1,(abs_lt.mp H').2]

lemma cancel {a b : ℂ} (h : Acute a b) : turn a b = -turn b a := by
  apply eq_neg_of_add_eq_zero_left
  rw [join h h.symm]
  simp [turn,h.left]

lemma opposite (a b : ℂ) : turn (-a) (-b) = turn a b := by simp [turn]

lemma subtract {a b c : ℂ} (h : Acute a b) (h' : Acute a c) :
    turn b c = turn a c - turn a b := by
  rw [← join h.symm h',cancel h.symm]
  ring

lemma lift {x y : ℝ} (hx : |x| < π) (hy : -π < y ∧ y ≤ π)
    (he : (x : Real.Angle) = (y : Real.Angle)) : x = y := by
  rw [← Real.Angle.toReal_coe_eq_self_iff.mpr
    ⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩,he,Real.Angle.toReal_coe_eq_self_iff.mpr hy]

lemma comparison {a b d : ℂ} (ha : Acute a d) (hb : Acute b (-d)) (h : a.arg < b.arg) :
    turn a d - turn b (-d) = b.arg - a.arg - π := by
  apply lift
  · have A := abs_lt.mp ha.bound
    have B := abs_lt.mp hb.bound
    rw [abs_lt]
    constructor <;> linarith
  · constructor <;> linarith [Complex.neg_pi_lt_arg a,Complex.arg_le_pi b]
  simp only [turn,Real.Angle.coe_sub,Complex.arg_div_coe_angle ha.right ha.left,
    Complex.arg_div_coe_angle hb.right hb.left, Complex.arg_neg_coe_angle ha.right]
  abel

lemma cell {a b c d : ℂ} (hab : Acute a b) (hbd : Acute b d)
    (hac : Acute a c) (hcd : Acute c d) :
    turn a b + turn b d = turn a c + turn c d := by rw [join hab hbd,join hac hcd]

variable {X J : Type} {r : X → X → Prop}

def Chain (r : X → X → Prop) (S : X → Prop) (a c : X) : Prop :=
  ∀ P : X → Prop, P a → (∀ x y, S x → S y → r x y → P x → P y) → P c

lemma Chain.refl (r : X → X → Prop) (S : X → Prop) (x : X) : Chain r S x x :=
  fun _ h _ => h

lemma Chain.step {S : X → Prop} {a x y : X}
    (h : Chain r S a x) (hx : S x) (hy : S y) (e : r x y) : Chain r S a y :=
  fun P ha f => f x y hx hy e (h P ha f)

variable {p : X → ℂ} {a c b d : X} {S T : X → Prop}
    {A B C D : ℂ}

def Exposed (p : X → ℂ) (a : X) (A : ℂ) : Prop :=
  ∀ x, a ≠ x → Acute A (p a - p x)

def side (p : X → ℂ) (a : X) (A : ℂ) (y : X) := turn A (p a - p y)

lemma side_diff (ha : Exposed p a A) {x y : X} (hx : a ≠ x) (hy : a ≠ y) :
    side p a A y - side p a A x = turn (p a - p x) (p a - p y) :=
  (subtract (ha x hx) (ha y hy)).symm

lemma across (ha : Exposed p a A) {x y : X} (hx : a ≠ x) (hy : a ≠ y) :
    side p a A y - side p a A x = turn (p x - p a) (p y - p a) := by
  rw [side_diff ha hx hy, ← opposite (p x - p a) (p y - p a),neg_sub,neg_sub]

lemma rectangle (sep : ∀ x y, x ≠ y → 1 ≤ ‖p x - p y‖)
    (step : ∀ x y, r x y → ‖p x - p y‖ ≤ 1)
    (disj : ∀ x y, S x → T y → x ≠ y)
    {x x' y y' : X} (hx : S x) (hx' : S x') (hy : T y) (hy' : T y')
    (e : r x x') (e' : r y y') :
    turn (p x - p y) (p x' - p y) + turn (p x' - p y) (p x' - p y') =
    turn (p x - p y) (p x - p y') + turn (p x - p y') (p x' - p y') := by
  have H (u v) (hu : S u) (hv : T v) := sep u v (disj u v hu hv)
  have he (v) : ‖(p x' - p v) - (p x - p v)‖ ≤ 1 := by
    rw [sub_sub_sub_cancel_right,norm_sub_rev]
    exact step _ _ e
  have he' (u) : ‖(p u - p y') - (p u - p y)‖ ≤ 1 := by
    rw [sub_sub_sub_cancel_left]
    exact step _ _ e'
  exact cell (Acute.unit (H _ _ hx hy) (H _ _ hx' hy) (he _))
    (Acute.unit (H _ _ hx' hy) (H _ _ hx' hy') (he' _))
    (Acute.unit (H _ _ hx hy) (H _ _ hx hy') (he' _))
    (Acute.unit (H _ _ hx hy') (H _ _ hx' hy') (he _))

/-- The angular increment on the rectangular grid has zero circulation.
This proof propagates a primitive and needs no Jordan curve theorem. -/
theorem chain_identity (sep : ∀ x y, x ≠ y → 1 ≤ ‖p x - p y‖)
    (step : ∀ x y, r x y → ‖p x - p y‖ ≤ 1)
    (disj : ∀ x y, S x → T y → x ≠ y)
    (ha : S a) (hb : T b) (hc : S c) (hd : T d)
    (hA : Exposed p a A) (hB : Exposed p b B) (hC : Exposed p c C) (hD : Exposed p d D)
    (f : Chain r S a c) (g : Chain r T b d) :
    (side p a A b - side p b B a) + (side p b B c - side p c C b) +
    (side p c C d - side p d D c) + (side p d D a - side p a A d) = 0 := by
  let P (x : X) := ∃ F : X → ℝ,
      (∀ y y', T y → T y' → r y y' →
        F y' - F y = turn (p x - p y) (p x - p y')) ∧
      F b = side p a A b + (side p b B x - side p b B a) ∧
      F d = side p a A d + (side p d D x - side p d D a)
  have pa : P a := by
    refine ⟨side p a A,?_,by ring,by ring⟩
    exact fun y y' hy hy' _ => side_diff hA (disj _ _ ha hy) (disj _ _ ha hy')
  have move (x x') (hx : S x) (hx' : S x') (e : r x x') (h : P x) : P x' := by
    obtain ⟨F,hF,h1,h2⟩ := h
    refine ⟨fun y => F y + turn (p x - p y) (p x' - p y),?_,?_,?_⟩
    · intro y y' hy hy' e'
      linarith only [hF _ _ hy hy' e',rectangle sep step disj hx hx' hy hy' e e']
    · linarith only [h1,across hB (disj _ _ hx hb).symm (disj _ _ hx' hb).symm]
    · linarith only [h2,across hD (disj _ _ hx hd).symm (disj _ _ hx' hd).symm]
  obtain ⟨F,hF,h1,h2⟩ := f P pa move
  have H : F d - side p c C d = F b - side p c C b := by
    refine g (fun y => F y - side p c C y = F b - side p c C b) rfl ?_
    intro y y' hy hy' e h
    linarith only [h,hF _ _ hy hy' e,side_diff hC (disj _ _ hc hy) (disj _ _ hc hy')]
  linarith only [H,h1,h2]

end
end ContactTurns

/- A cyclic successor on an injective list of directions. -/
namespace ContactTurns
open Real Finset
noncomputable section
variable {I : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I}

def turnBy (a b : ℝ) : ℝ := if a < b then b-a else b-a+2*π
def rot (θ : I → ℝ) (i j : I) := turnBy (θ i) (θ j)

structure OrderCircle (θ : I → ℝ) : Prop where
  inj : Function.Injective θ
  span : ∀ i j, θ i - θ j < 2*π

def Follows (θ : I → ℝ) (τ : Equiv.Perm I) : Prop :=
  ∀ i j, rot θ i (τ i) ≤ rot θ i j

lemma turn_coe (a b : ℝ) : (turnBy a b : Real.Angle) = (b : Real.Angle) - a := by
  unfold turnBy
  split <;> simp only [Real.Angle.coe_add, Real.Angle.coe_sub, Real.Angle.coe_two_pi, add_zero]

lemma self (θ : I → ℝ) (a : I) : rot θ a a = 2*π := by simp [rot,turnBy]

lemma OrderCircle.between (h : OrderCircle θ) (a b : I) : 0 < rot θ a b ∧ rot θ a b ≤ 2*π := by
  have H := h.span a b
  have H' := h.span b a
  unfold rot turnBy
  split <;> constructor <;> linarith

lemma OrderCircle.rotated (h : OrderCircle θ) (a : I) : OrderCircle (rot θ a) := by
  constructor
  · intro i j he
    apply h.inj
    unfold rot turnBy at he
    split at he <;> split at he <;> linarith [h.span i j,h.span j i]
  · intro i j
    linarith [(h.between a i).2,(h.between a j).1]

lemma rotation (h : OrderCircle θ) (a i j : I) :
    rot (rot θ a) i j = rot θ i j := by
  unfold rot turnBy
  split_ifs <;> linarith [h.span i j,h.span j i,h.span a i,h.span i a,h.span a j,h.span j a,
    Real.pi_pos]

lemma Follows.rotate (h : OrderCircle θ) (H : Follows θ τ) (a : I) :
    Follows (rot θ a) τ := by
  intro i j
  rw [rotation h,rotation h]
  exact H i j

lemma Follows.forward (H : Follows θ τ) (h : OrderCircle θ)
    {i k : I} (hik : θ i < θ k) : θ i < θ (τ i) ∧ θ (τ i) ≤ θ k := by
  have he := H i k
  unfold rot turnBy at he
  rw [if_pos hik] at he
  split at he <;> constructor <;> linarith [h.span k (τ i)]

lemma Follows.first (H : Follows θ τ) {i : I} (hi : ∀ j, θ j ≤ θ i) (k) :
    θ (τ i) ≤ θ k := by
  have he := H i k
  simp only [rot,turnBy,if_neg (not_lt.mpr (hi _))] at he
  linarith

lemma Follows.start (H : Follows θ τ) (i j : I) : rot θ i (τ i) ≤ rot θ i j := H i j

lemma Follows.next_rot (H : Follows θ τ) (h : OrderCircle θ)
    {a i : I} (hi : i ≠ a) : rot θ a i < rot θ a (τ i) := by
  have hlt : rot θ a i < rot θ a a := lt_of_le_of_ne (by rw [self]; exact (h.between a i).2)
    (fun e => hi ((h.rotated a).inj e))
  exact ((H.rotate h a).forward (h.rotated a) hlt).1

lemma successor_exists [Fintype I] (h : OrderCircle θ) :
    ∃ τ : Equiv.Perm I, Follows θ τ := by
  classical
  have next (i : I) : ∃ j, ∀ k, rot θ i j ≤ rot θ i k := by
    obtain ⟨j,_,hj⟩ := univ.exists_min_image (rot θ i) ⟨i,mem_univ i⟩
    exact ⟨j,fun k => hj k (mem_univ k)⟩
  choose t ht using next
  have inj : Function.Injective t := by
    intro i j e
    by_contra hn
    have hl : rot θ i j < rot θ i i :=
      lt_of_le_of_ne (by rw [self]; exact (h.between i j).2) fun eq => hn ((h.rotated i).inj eq.symm)
    have H := ht j i
    rw [← rotation h i j (t j),← rotation h i j i,← e] at H
    change turnBy (rot θ i j) (rot θ i (t i)) ≤ turnBy (rot θ i j) (rot θ i i) at H
    rw [turnBy, turnBy, if_neg (not_lt.mpr (ht i j)),if_pos hl,self] at H
    linarith [(h.between i (t i)).1]
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj),ht⟩

end
end ContactTurns

namespace ContactTurns
open Real Finset
noncomputable section
variable {I : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I}

lemma near_uniq {a b : ℝ} (ha : 0 < a ∧ a ≤ 2*π) (hb : 0 < b ∧ b ≤ 2*π)
    (he : (a : Real.Angle) = (b : Real.Angle)) : a = b := by
  have ha' : -π < a-π ∧ a-π ≤ π := by constructor <;> linarith
  have hb' : -π < b-π ∧ b-π ≤ π := by constructor <;> linarith
  have h : ((a-π:ℝ) : Real.Angle) = ((b-π:ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub,Real.Angle.coe_sub,he]
  have h' := congrArg Real.Angle.toReal h
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr ha',Real.Angle.toReal_coe_eq_self_iff.mpr hb'] at h'
  linarith

lemma Follows.comm (H : Follows θ τ) (h : OrderCircle θ)
    (eq : ∀ i j, rot θ (ρ i) (ρ j) = rot θ i j) (i : I) :
    τ (ρ i) = ρ (τ i) := by
  apply (h.rotated (ρ i)).inj
  apply le_antisymm (H (ρ i) _)
  rw [eq,← ρ.apply_symm_apply (τ (ρ i)),eq]
  exact H i _

def angle (u : I → ℂ) (i : I) := (u i).arg

lemma angle_order {u : I → ℂ} (hi : Function.Injective (angle u)) :
    OrderCircle (angle u) := by
  refine ⟨hi,fun i j => ?_⟩
  unfold angle
  linarith [Complex.arg_le_pi (u i),Complex.neg_pi_lt_arg (u j)]

lemma antipode {u : I → ℂ} (hi : Function.Injective (angle u))
    (hu : ∀ i, u i ≠ 0) (hn : ∀ i, u (ρ i) = -u i)
    (i j : I) : rot (angle u) (ρ i) (ρ j) = rot (angle u) i j := by
  have h := angle_order hi
  apply near_uniq (h.between _ _) (h.between _ _)
  simp only [rot,turn_coe,angle,hn,Complex.arg_neg_coe_angle (hu _)]
  abel

variable {X : Type} {p : X → ℂ} {u : I → ℂ} {v : I → X}
    {r : X → X → Prop} {S T : X → Prop}

lemma comparison_rot (ex : ∀ i, Exposed p (v i) (u i))
    (vi : Function.Injective v) (h : OrderCircle (angle u)) (a i j : I)
    (lt : rot (angle u) a i < rot (angle u) a j) :
    side p (v i) (u i) (v j) - side p (v j) (u j) (v i) =
      rot (angle u) a j - rot (angle u) a i - π := by
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
  have ha := ex i _ (vi.ne hn)
  have hb := ex j _ (vi.ne hn.symm)
  have h' : side p (v i) (u i) (v j) - side p (v j) (u j) (v i)
      = rot (angle u) i j - π := by
    rcases lt_or_gt_of_ne (h.inj.ne hn) with hl|hl
    · have hbn : Acute (u j) (-(p (v i) - p (v j))) := by simpa using hb
      rw [rot,turnBy,if_pos hl]
      simpa only [side,neg_sub,angle] using comparison ha hbn hl
    have han : Acute (u i) (-(p (v j) - p (v i))) := by simpa using ha
    have H := comparison hb han hl
    rw [neg_sub] at H
    rw [rot,turnBy,if_neg hl.not_gt]
    unfold side angle
    linarith
  rw [h',← rotation h a i j]
  change turnBy _ _ - π = _
  rw [turnBy,if_pos lt]

/-- Disjoint contact chains cannot have alternating exposed endpoints. -/
theorem no_cross (sep : ∀ x y, x ≠ y → 1 ≤ ‖p x - p y‖)
    (step : ∀ x y, r x y → ‖p x - p y‖ ≤ 1) (ex : ∀ i, Exposed p (v i) (u i))
    (vi : Function.Injective v) (h : OrderCircle (angle u))
    (disj : ∀ x y, S x → T y → x ≠ y)
    (a i j k l : I) (h1 : rot (angle u) a i < rot (angle u) a j)
    (h2 : rot (angle u) a j < rot (angle u) a k)
    (h3 : rot (angle u) a k < rot (angle u) a l)
    (hi : S (v i)) (hj : T (v j)) (hk : S (v k)) (hl : T (v l))
    (f : Chain r S (v i) (v k)) (g : Chain r T (v j) (v l)) : False := by
  have H := chain_identity sep step disj hi hj hk hl (ex i) (ex j) (ex k) (ex l) f g
  linarith only [H, comparison_rot ex vi h a i j h1,comparison_rot ex vi h a j k h2,
    comparison_rot ex vi h a k l h3,comparison_rot ex vi h a i l (h1.trans (h2.trans h3)),pi_pos]

end
end ContactTurns

namespace ContactTurns
open Finset Real
noncomputable section
variable {I : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I} {w : I → ℝ} {u : I → ℂ} {D : ℝ}

def area : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ where
  toFun x := x.re • Complex.imLm - x.im • Complex.reLm
  map_add' x y := by simp only [Complex.add_re,Complex.add_im,add_smul]; abel
  map_smul' t x := by simp [smul_sub,smul_smul]

lemma area_val (x y : ℂ) : area x y = x.re*y.im - x.im*y.re := rfl
lemma area_swap (x y : ℂ) : area x y = - area y x := by simp only [area_val]; ring
@[simp] lemma area_self (x : ℂ) : area x x = 0 := by simp [area_val,mul_comm]

lemma sin_delta {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : x+y < 2*π) :
    0 < sin x + sin y - sin (x+y) := by
  have E : sin x + sin y - sin (x+y) =
      2 * sin ((x+y)/2) * (cos ((x-y)/2) - cos ((x+y)/2)) := by
    rw [Real.sin_add_sin,mul_sub,← Real.sin_two_mul,show 2*((x+y)/2)=x+y by ring]
  rw [E,Real.cos_sub_cos,show ((x-y)/2+(x+y)/2)/2=x/2 by ring,
    show ((x-y)/2-(x+y)/2)/2= -(y/2) by ring,Real.sin_neg]
  have px := Real.sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith) (by linarith)
  have py := Real.sin_pos_of_pos_of_lt_pi (show 0 < y/2 by linarith) (by linarith)
  have ps := Real.sin_pos_of_pos_of_lt_pi (show 0 < (x+y)/2 by linarith) (by linarith)
  rw [neg_mul,neg_mul_neg]
  positivity

lemma area_angle (rad : ∀ i, ‖u i‖ = D) (a i j : I) :
    area (u i) (u j) = D^2 * sin (rot (angle u) a j - rot (angle u) a i) := by
  have e : ((rot (angle u) a j - rot (angle u) a i : ℝ) : Real.Angle) =
      (((u j).arg - (u i).arg : ℝ) : Real.Angle) := by
    simp only [Real.Angle.coe_sub,rot,turn_coe,angle]
    abel
  have es := congrArg Real.Angle.sin e
  simp only [Real.Angle.sin_coe] at es
  rw [es,Real.sin_sub,area_val,← Complex.norm_mul_cos_arg (u i),← Complex.norm_mul_sin_arg (u j),
      ← Complex.norm_mul_sin_arg (u i),← Complex.norm_mul_cos_arg (u j),rad,rad]
  ring

lemma pos_triple (hd : 0 < D) (rad : ∀ i, ‖u i‖ = D) (h : OrderCircle (angle u))
    {a i j k : I} (ij : rot (angle u) a i < rot (angle u) a j)
    (jk : rot (angle u) a j < rot (angle u) a k) :
    0 < area (u i) (u j) + area (u j) (u k) + area (u k) (u i) := by
  rw [area_swap (u k),area_angle rad a,area_angle rad a,area_angle rad a,← mul_add,← mul_neg,
    ← mul_add,← sub_eq_add_neg]
  apply mul_pos (pow_pos hd 2)
  rw [show rot (angle u) a k - rot (angle u) a i =
    rot (angle u) a j - rot (angle u) a i + (rot (angle u) a k - rot (angle u) a j) by ring]
  exact sin_delta (by linarith) (by linarith) (by linarith [(h.rotated a).span k i])

def initial [Fintype I] (θ : I → ℝ) (i : I) := univ.filter fun k => θ k ≤ θ i

@[simp] lemma mem_initial [Fintype I] (θ : I → ℝ) (i k : I) :
    k ∈ initial θ i ↔ θ k ≤ θ i := by simp [initial]

lemma OrderCircle.last (h : OrderCircle θ) (a i : I) : rot θ a i ≤ rot θ a a := by
  rw [self]; exact (h.between a i).2

lemma OrderCircle.before (h : OrderCircle θ) {a i : I} (hne : i ≠ a) :
    rot θ a i < rot θ a a :=
  lt_of_le_of_ne (h.last a i) fun e => hne ((h.rotated a).inj e)

section
variable [Fintype I] {M : Type} [AddCommGroup M]
def partialSum (θ : I → ℝ) (f : I → M) (i : I) := ∑ k ∈ initial θ i, f k

def diff (τ : Equiv.Perm I) (z : I → M) (i : I) := z i - z (τ.symm i)

lemma partial_end (h : OrderCircle θ) (f : I → M) (a : I) :
    partialSum (rot θ a) f a = ∑ k, f k := by
  have E : initial (rot θ a) a = univ := by ext k; simp [h.last]
  rw [partialSum,E]

lemma first_val (h : OrderCircle θ) (H : Follows θ τ) (f : I → M) (a : I) :
    partialSum (rot θ a) f (τ a) = f (τ a) := by
  classical
  have E : initial (rot θ a) (τ a) = {τ a} := by
    ext k
    simp only [mem_initial,mem_singleton]
    exact ⟨fun e => (h.rotated a).inj (le_antisymm e (H a k)), fun e => e ▸ le_rfl⟩
  rw [partialSum,E,sum_singleton]

lemma partial_step (h : OrderCircle θ) (H : Follows θ τ) (f : I → M)
    {i a : I} (hne : i ≠ a) :
    partialSum (rot θ a) f (τ i) = f (τ i) + partialSum (rot θ a) f i := by
  classical
  have hi := H.next_rot h hne
  have E : initial (rot θ a) (τ i) = insert (τ i) (initial (rot θ a) i) := by
    ext k
    simp only [mem_initial,mem_insert]
    constructor
    · intro he
      rcases le_or_gt (rot θ a k) (rot θ a i) with hki|hki
      · exact Or.inr hki
      exact Or.inl ((h.rotated a).inj (le_antisymm he
        (((H.rotate h a).forward (h.rotated a) hki).2)))
    · rintro (rfl|hle)
      · exact le_rfl
      · exact hle.trans hi.le
  rw [partialSum,E,sum_insert (by simpa using hi.not_ge)]
  rfl

lemma diff_partial (h : OrderCircle θ) (H : Follows θ τ) (f : I → M) (hf : ∑ k, f k = 0)
    (a i : I) : diff τ (partialSum (rot θ a) f) i = f i := by
  obtain ⟨i,rfl⟩ := τ.surjective i
  rw [diff,τ.symm_apply_apply]
  by_cases hi : i = a
  · subst i; rw [first_val h H,partial_end h,hf,sub_zero]
  · rw [partial_step h H _ hi,add_sub_cancel_right]
end

def tri (x : ℂ) (l : ℝ) (y : ℂ) (m : ℝ) (z : ℂ) (n : ℝ) :=
  n * area x y + l * area y z + m * area z x

lemma tri_cycle (x : ℂ) (l : ℝ) (y : ℂ) (m : ℝ) (z : ℂ) (n : ℝ) :
    tri x l y m z n = tri y m z n x l := by unfold tri; ring

lemma pos_mix (hw : ∀ i, 0 < w i) {s : Finset I} (hs : s.Nonempty)
    {x y : ℂ} {l m : ℝ} (pos : ∀ i ∈ s, 0 < tri (u i) 1 x l y m) :
    0 < tri x l y m (∑ i ∈ s, w i • u i) (∑ i ∈ s, w i) := by
  rw [← tri_cycle]
  have h := Finset.sum_pos (fun i hi => mul_pos (hw i) (pos i hi)) hs
  refine lt_of_lt_of_eq h ?_
  simp only [tri,map_sum,LinearMap.sum_apply,Finset.sum_mul,Finset.mul_sum,map_smul,
    LinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The signed area is trilinear in homogeneous coordinates. Sum over
three nonempty successive blocks and use balance to eliminate the third. -/
lemma pos_blocks (hd : 0 < D) (rad : ∀ i, ‖u i‖ = D) (h : OrderCircle (angle u))
    (hw : ∀ i, 0 < w i) {A B C : Finset I} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (a : I)
    (ab : ∀ i ∈ A, ∀ j ∈ B, rot (angle u) a i < rot (angle u) a j)
    (bc : ∀ j ∈ B, ∀ k ∈ C, rot (angle u) a j < rot (angle u) a k)
    (bal : (∑ i ∈ A, w i • u i) + (∑ i ∈ B, w i • u i) + (∑ i ∈ C, w i • u i) = 0) :
    0 < area (∑ i ∈ A, w i • u i) (∑ i ∈ B, w i • u i) := by
  have hh : 0 < tri (∑ i ∈ A, w i • u i) (∑ i ∈ A, w i)
      (∑ i ∈ B, w i • u i) (∑ i ∈ B, w i) (∑ i ∈ C, w i • u i) (∑ i ∈ C, w i) := by
    refine pos_mix hw hC fun k hk => pos_mix hw hB fun j hj => pos_mix hw hA fun i hi => ?_
    simpa only [tri,one_mul] using pos_triple hd rad h (ab i hi j hj) (bc j hj k hk)
  have he := eq_neg_of_add_eq_zero_right bal
  rw [tri,he] at hh
  simp only [map_neg,map_add,LinearMap.neg_apply,LinearMap.add_apply,area_self,add_zero,zero_add,
    area_swap (∑ i ∈ B, w i • u i) (∑ i ∈ A, w i • u i),neg_neg] at hh
  rw [← add_mul,← add_mul] at hh
  exact pos_of_mul_pos_right hh (add_nonneg
    (add_nonneg (sum_nonneg fun i _ => (hw i).le) (sum_nonneg fun i _ => (hw i).le))
      (sum_nonneg fun i _ => (hw i).le))

variable [Fintype I]

def polygon (θ : I → ℝ) (w : I → ℝ) (u : I → ℂ) (a : I) :=
  partialSum (rot θ a) (fun i => w i • u i)

lemma strict_turn (hd : 0 < D) (rad : ∀ i, ‖u i‖ = D) (h : OrderCircle (angle u))
    (hw : ∀ i, 0 < w i) (bal : ∑ i, w i • u i = 0)
    {a i j : I} (ij : rot (angle u) a i < rot (angle u) a j) (ja : j ≠ a) :
    0 < area (polygon (angle u) w u a i) (polygon (angle u) w u a j) := by
  classical
  let φ := rot (angle u) a
  let A := initial φ i
  let U := initial φ j
  let B := U \ A
  let C := univ \ U
  have hA : A.Nonempty := ⟨i,by simp [A]⟩
  have hB : B.Nonempty := ⟨j,by simp [B,A,U,φ,ij.not_ge]⟩
  have hC : C.Nonempty := ⟨a,by simp [C,U,φ,(h.before ja).not_ge]⟩
  have ha : A ⊆ U := by
    intro k hk
    exact (mem_initial _ _ _).mpr (((mem_initial _ _ _).mp hk).trans ij.le)
  have f : (∑ k ∈ A, w k • u k) + (∑ k ∈ B, w k • u k) = ∑ k ∈ U, w k • u k := by
    rw [add_comm]; exact sum_sdiff ha
  have g : (∑ k ∈ A, w k • u k) + (∑ k ∈ B, w k • u k) + (∑ k ∈ C, w k • u k) = 0 := by
    rw [f,add_comm]
    exact (sum_sdiff (subset_univ U)).trans bal
  change 0 < area (∑ k ∈ A, w k • u k) (∑ k ∈ U, w k • u k)
  rw [← f,map_add,area_self,zero_add]
  apply pos_blocks hd rad h hw hA hB hC a _ _ g
  · intro x hx y hy
    simp only [B,A,mem_sdiff,mem_initial,not_le] at hx hy
    exact hx.trans_lt hy.2
  · intro y hy z hz
    simp only [B,C,U,mem_sdiff,mem_initial,not_le] at hy hz
    exact hy.1.trans_lt hz.2

structure ClosedForces (θ : I → ℝ) (τ : Equiv.Perm I) (w : I → ℝ) (u : I → ℂ) : Prop where
  ord : OrderCircle θ
  next : Follows θ τ
  bal : ∑ i, w i • u i = 0
  nz : ∀ i, w i • u i ≠ 0
  strict : ∀ {a i j : I}, rot θ a i < rot θ a j → j ≠ a →
    0 < area (polygon θ w u a i) (polygon θ w u a j)

namespace ClosedForces

lemma end_zero (F : ClosedForces θ τ w u) (a : I) : polygon θ w u a a = 0 :=
  (partial_end F.ord _ a).trans F.bal

lemma delta (F : ClosedForces θ τ w u) (a i : I) : diff τ (polygon θ w u a) i = w i • u i :=
  diff_partial F.ord F.next _ F.bal a i

lemma other (F : ClosedForces θ τ w u) (a : I) : τ a ≠ a := by
  have he : polygon θ w u a (τ a) = w (τ a) • u (τ a) := first_val F.ord F.next _ a
  intro e
  apply F.nz (τ a)
  rw [← he,e,F.end_zero]

lemma nonzero (F : ClosedForces θ τ w u) {a i : I} (ha : i ≠ a) : polygon θ w u a i ≠ 0 := by
  by_cases e : τ a = i
  · subst i
    rw [polygon,first_val F.ord F.next]
    exact F.nz (τ a)
  have hh := F.strict (lt_of_le_of_ne (F.next a i) fun e' => e ((F.ord.rotated a).inj e')) ha
  intro he
  rw [he,map_zero] at hh
  exact lt_irrefl _ hh
end ClosedForces

end
end ContactTurns

namespace ContactTurns
open Finset Real
noncomputable section
variable {I : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I} {w : I → ℝ} {u : I → ℂ} {D : ℝ}

lemma enter_block (h : OrderCircle θ) (H : Follows θ τ) (S : Finset I)
    (hs : S.Nonempty) (o : I) (ho : o ∉ S) : ∃ a : I, a ∉ S ∧ τ a ∈ S := by
  obtain ⟨i,hi,hle⟩ := S.exists_min_image (rot θ o) hs
  obtain ⟨a,rfl⟩ := τ.surjective i
  refine ⟨a,fun e => ?_,hi⟩
  have hn : a ≠ o := by rintro rfl; contradiction
  exact (H.next_rot h hn).not_ge (hle a e)

lemma positive_form {x : ℂ} (hx : x ≠ 0) : ∃ L : ℂ →ₗ[ℝ] ℝ, 0 < L x := by
  refine ⟨x.re • Complex.reLm + x.im • Complex.imLm,?_⟩
  change 0 < x.re * x.re + x.im * x.im
  exact Complex.normSq_pos.mpr hx

variable [Fintype I]

lemma ClosedForces.tangent (F : ClosedForces θ τ w u) (a : I) :
    ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ i, i ≠ a → 0 < L (polygon θ w u a i) := by
  classical
  let P := polygon θ w u a
  let U := univ.erase a
  have hu : U.Nonempty := ⟨τ a,mem_erase.mpr ⟨F.other a,mem_univ _⟩⟩
  obtain ⟨b,hb,hb'⟩ := U.exists_max_image (rot θ a) hu
  have bne := (mem_erase.mp hb).1
  have right (i) (hi : i ≠ a) := hb' i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have left (i) := F.next a i
  by_cases e : τ a = b
  · obtain ⟨L,hL⟩ := positive_form (F.nonzero bne)
    refine ⟨L,fun i hi => ?_⟩
    have H := left i
    rw [e] at H
    rwa [(F.ord.rotated a).inj (le_antisymm (right i hi) H)]
  refine ⟨area (P (τ a)) - area (P b),fun i hi => ?_⟩
  change 0 < area (P (τ a)) (P i) - area (P b) (P i)
  rw [area_swap (P b),sub_neg_eq_add]
  have lt1 (n : τ a ≠ i) : 0 < area (P (τ a)) (P i) :=
    F.strict (lt_of_le_of_ne (left i) fun h => n ((F.ord.rotated a).inj h)) hi
  have lt2 (n : i ≠ b) : 0 < area (P i) (P b) :=
    F.strict (lt_of_le_of_ne (right i hi) fun h => n ((F.ord.rotated a).inj h)) bne
  by_cases fi : τ a = i
  · rw [fi,area_self,zero_add]; exact lt2 (fi ▸ e)
  by_cases ib : i = b
  · rw [← ib,area_self,add_zero]; exact lt1 fi
  exact add_pos (lt1 fi) (lt2 ib)

lemma ClosedForces.slice (F : ClosedForces θ τ w u) {a b : I} (hb : b ≠ a) :
    ∃ L : ℂ →ₗ[ℝ] ℝ,
      (∀ i, 0 < L (polygon θ w u a i) ↔ rot θ a i < rot θ a b) ∧
      (∀ i, i ≠ a → i ≠ b → L (polygon θ w u a i) ≠ 0) ∧
      (∀ i, 0 ≤ L (polygon θ w u a i) * L (polygon θ w u a (τ i))) := by
  let P := polygon θ w u a
  let L := -area (P b)
  have ha : L (P a) = 0 := by simp [P,F.end_zero]
  have he : L (P b) = 0 := by simp [L]
  have lt (i) (hi : rot θ a i < rot θ a b) : 0 < L (P i) := by
    change 0 < -area (P b) (P i)
    rw [← area_swap]
    exact F.strict hi hb
  have gt (i) (hi : rot θ a b < rot θ a i) (ne : i ≠ a) : L (P i) < 0 :=
    neg_lt_zero.mpr (F.strict hi ne)
  have iff (i) : 0 < L (P i) ↔ rot θ a i < rot θ a b := by
    refine ⟨fun h => ?_,lt i⟩
    have ia : i ≠ a := fun e => (e ▸ h : 0 < L (P a)).ne' ha
    rcases lt_trichotomy (rot θ a i) (rot θ a b) with h'|h'|h'
    · exact h'
    · rw [(F.ord.rotated a).inj h',he] at h; exact (lt_irrefl _ h).elim
    · exact (h.asymm (gt i h' ia)).elim
  refine ⟨L,iff,?_,?_⟩
  · intro i ia ib
    rcases lt_or_gt_of_ne ((F.ord.rotated a).inj.ne ib) with h|h
    · exact (lt i h).ne'
    · exact (gt i h ia).ne
  intro i
  change 0 ≤ L (P i) * L (P (τ i))
  by_cases ia : i = a
  · rw [ia,ha,zero_mul]
  by_cases ib : i = b
  · rw [ib,he,zero_mul]
  rcases lt_or_gt_of_ne ((F.ord.rotated a).inj.ne ib) with h|h
  · apply mul_nonneg (lt i h).le
    rcases (((F.next.rotate F.ord a).forward (F.ord.rotated a) h).2).eq_or_lt with e|e
    · rw [(F.ord.rotated a).inj e,he]
    exact (lt _ e).le
  apply mul_nonneg_of_nonpos_of_nonpos (gt i h ia).le
  exact le_of_not_gt (fun e => (h.trans (F.next.next_rot F.ord ia)).asymm ((iff _).mp e))

theorem ClosedForces.cuts (F : ClosedForces θ τ w u)
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ)
    (const : ∀ c : ℝ, ∀ y, Q (fun _ => c) y = 0)
    (ann : ∀ a (L : ℂ →ₗ[ℝ] ℝ) y, Q (fun i => L (polygon θ w u a i)) y = 0) :
    ForcePolygon.Cuts τ Q := by
  classical
  intro S hs
  by_cases hall : ∀ i, i ∈ S
  · obtain ⟨i,_⟩ := hs
    exact ⟨fun _ => 1,const 1,⟨i,one_pos⟩,fun i _ => hall i,fun _ _ => one_ne_zero,
      fun i => by simp⟩
  obtain ⟨o,ho⟩ := not_forall.mp hall
  obtain ⟨a,ha,ha'⟩ := enter_block F.ord F.next S hs o ho
  have hn (i) (hi : i ∈ S) : i ≠ a := fun e => ha (e ▸ hi)
  let T := univ.filter fun i => i ∉ S
  have ht : T.Nonempty := ⟨a,by simp [T,ha]⟩
  obtain ⟨b,hb,hb'⟩ := T.exists_min_image (rot θ a) ht
  have hnb := (mem_filter.mp hb).2
  have mem (i) (hi : rot θ a i < rot θ a b) : i ∈ S := by
    by_contra he
    exact hi.not_ge (hb' i (mem_filter.mpr ⟨mem_univ i,he⟩))
  by_cases e : b = a
  · subst b
    obtain ⟨L,hL⟩ := F.tangent a
    have nonneg (i) : 0 ≤ L (polygon θ w u a i) := by
      by_cases h : i = a
      · simp [h,F.end_zero]
      exact (hL i h).le
    refine ⟨_,ann a L,⟨τ a,hL _ (F.other a)⟩,?_,fun i hi => (hL i (hn _ hi)).ne',
      fun i => mul_nonneg (nonneg i) (nonneg (τ i))⟩
    intro i hi
    apply mem
    apply F.ord.before
    rintro rfl
    simp [F.end_zero] at hi
  obtain ⟨L,h1,h2,h3⟩ := F.slice e
  have htau : τ a ≠ b := fun eq => hnb (eq ▸ ha')
  have hf : rot θ a (τ a) < rot θ a b :=
    lt_of_le_of_ne (F.next a b) fun eq => htau ((F.ord.rotated a).inj eq)
  exact ⟨_,ann a L,⟨τ a,(h1 _).mpr hf⟩,fun i hi => mem i ((h1 i).mp hi),
    fun i hi => h2 i (hn _ hi) (fun eq => hnb (eq ▸ hi)),h3⟩

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {I X : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I} {w : I → ℝ} {u : I → ℂ}
  {v : I → X} {r : X → X → Prop}

def Planar (r : X → X → Prop) (θ : I → ℝ) (v : I → X) : Prop :=
  ∀ {S T : X → Prop}, (∀ x y, S x → T y → x ≠ y) →
    ∀ a i j k l, rot θ a i < rot θ a j → rot θ a j < rot θ a k → rot θ a k < rot θ a l →
    S (v i) → T (v j) → S (v k) → T (v l) →
    Chain r S (v i) (v k) → Chain r T (v j) (v l) → False

def Conn (r : X → X → Prop) (x y : X) := Chain r (fun _ => True) x y
variable {x y z : X} {S : X → Prop}

lemma Chain.trans (f : Chain r S x y) (g : Chain r S y z) : Chain r S x z :=
  fun P hx h => g P (f P hx h) h

lemma Chain.rev (hs : ∀ a b, r a b → r b a) (f : Chain r S x y) : Chain r S y x := by
  refine f (fun a => Chain r S a x) (Chain.refl _ _ _) ?_
  intro a b ha hb e h
  exact ((Chain.refl r S b).step hb ha (hs _ _ e)).trans h

lemma Conn.refl (r : X → X → Prop) (x : X) : Conn r x x := Chain.refl _ _ _
lemma Conn.trans (f : Conn r x y) (g : Conn r y z) : Conn r x z := Chain.trans f g

lemma Conn.rev (hs : ∀ a b, r a b → r b a) (f : Conn r x y) : Conn r y x :=
  Chain.rev hs f

lemma Conn.step (f : Conn r x y) (e : r y z) : Conn r x z := Chain.step f trivial trivial e

lemma Conn.inside (f : Conn r x y) : Chain r (Conn r x) x y := by
  refine (f (fun t => Conn r x t ∧ Chain r (Conn r x) x t) ⟨Conn.refl _ _,Chain.refl _ _ _⟩ ?_).2
  rintro a b _ _ e ⟨ha,h⟩
  exact ⟨ha.step e,h.step ha (ha.step e) e⟩

lemma Planar.components (pl : Planar r θ v) (hs : ∀ a b, r a b → r b a)
    {a i j k l : I} (ij : rot θ a i < rot θ a j) (jk : rot θ a j < rot θ a k)
    (kl : rot θ a k < rot θ a l)
    (ik : Conn r (v i) (v k)) (jl : Conn r (v j) (v l)) : Conn r (v i) (v j) := by
  by_contra hn
  have hd : ∀ x y, Conn r (v i) x → Conn r (v j) y → x ≠ y := by
    rintro x _ hx hy rfl
    exact hn (hx.trans (hy.rev hs))
  exact pl hd a i j k l ij jk kl (Conn.refl _ _) (Conn.refl _ _) ik jl ik.inside jl.inside

/-- A noncrossing partition has a class with no gaps in the linear order. -/
lemma Planar.interval [Fintype I] (pl : Planar r θ v) (hs : ∀ a b, r a b → r b a)
    (h : OrderCircle θ) (a : I) :
    ∃ b c, rot θ a b ≤ rot θ a c ∧
      ∀ i, Conn r (v b) (v i) ↔ rot θ a b ≤ rot θ a i ∧ rot θ a i ≤ rot θ a c := by
  classical
  let φ := rot θ a
  let U := fun i => univ.filter fun k => Conn r (v i) (v k)
  have hu (i) : (U i).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ i,Conn.refl _ _⟩⟩
  have lo (i) : ∃ j, Conn r (v i) (v j) ∧ ∀ k, Conn r (v i) (v k) → φ j ≤ φ k := by
    obtain ⟨j,hj,hj'⟩ := (U i).exists_min_image φ (hu i)
    exact ⟨j,(mem_filter.mp hj).2,fun k hk => hj' k (mem_filter.mpr ⟨mem_univ k,hk⟩)⟩
  choose m hm hm' using lo
  obtain ⟨o,_,ho⟩ := univ.exists_max_image (fun i => φ (m i)) ⟨a,mem_univ a⟩
  let b := m o
  obtain ⟨c,hc,hc'⟩ := (U b).exists_max_image φ (hu b)
  have bc : Conn r (v b) (v c) := (mem_filter.mp hc).2
  have first (i) (hi : Conn r (v b) (v i)) : φ b ≤ φ i := hm' o i ((hm o).trans hi)
  have inj := (h.rotated a).inj
  refine ⟨b,c,first c bc,fun i => ⟨fun hi => ⟨first i hi,hc' _ (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩,?_⟩⟩
  rintro ⟨bi,ic⟩
  rcases bi.eq_or_lt with e|e
  · rw [← inj e]; exact Conn.refl _ _
  rcases ic.eq_or_lt with f|f
  · rwa [inj f]
  rcases (ho i (mem_univ i)).eq_or_lt with g|g
  · rw [← show m i = b from inj g]
    exact (hm i).rev hs
  have H := pl.components hs g e f ((hm i).rev hs) bc
  exact (H.rev hs).trans ((hm i).rev hs)

variable [Fintype I]

lemma ClosedForces.interval_all (F : ClosedForces θ τ w u) (a b c : I)
    (bc : rot θ a b ≤ rot θ a c)
    (bal : ∑ i ∈ univ with rot θ a b ≤ rot θ a i ∧ rot θ a i ≤ rot θ a c,
      w i • u i = 0) :
    ∀ i, rot θ a b ≤ rot θ a i ∧ rot θ a i ≤ rot θ a c := by
  classical
  let φ := rot θ a
  let B := univ.filter (fun i => φ i < φ b)
  let f := fun i => w i • u i
  have he : polygon θ w u a c = ∑ i ∈ B, f i := by
    have e : (initial φ c).filter (fun i => φ b ≤ φ i) =
        univ.filter (fun i => φ b ≤ φ i ∧ φ i ≤ φ c) := by
      ext k; simp [and_comm]
    have e' : (initial φ c).filter (fun i => ¬φ b ≤ φ i) = B := by
      ext k
      simp only [B,mem_filter,mem_initial,not_le,mem_univ,true_and]
      exact ⟨And.right,fun h => ⟨h.le.trans bc,h⟩⟩
    have H := sum_filter_add_sum_filter_not (initial φ c) (fun i => φ b ≤ φ i) f
    rw [e,e'] at H
    change ∑ i ∈ univ with φ b ≤ φ i ∧ φ i ≤ φ c, f i = 0 at bal
    rw [bal,zero_add] at H
    exact H.symm
  have empty : ¬B.Nonempty := by
    intro hn
    obtain ⟨d,hd,hd'⟩ := B.exists_max_image φ hn
    have db := (mem_filter.mp hd).2
    have da : d ≠ a := fun e => db.not_ge (e.symm ▸ F.ord.last a b)
    have ed : B = initial φ d := by
      ext i
      rw [mem_initial]
      exact ⟨hd' i,fun e => mem_filter.mpr ⟨mem_univ i,e.trans_lt db⟩⟩
    rw [ed] at he
    change polygon θ w u a c = polygon θ w u a d at he
    by_cases ca : c = a
    · exact F.nonzero da (he.symm.trans (ca ▸ F.end_zero a))
    have hh := F.strict (db.trans_le bc) ca
    rw [he,area_self] at hh
    exact lt_irrefl _ hh
  rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at he
  have ca : c = a := by_contra fun hn => F.nonzero hn he
  subst c
  exact fun i => ⟨le_of_not_gt fun e => empty ⟨i,mem_filter.mpr ⟨mem_univ i,e⟩⟩,F.ord.last _ _⟩

lemma ClosedForces.connected (F : ClosedForces θ τ w u) (pl : Planar r θ v)
    (hs : ∀ a b, r a b → r b a)
    (bal : ∀ S : X → Prop, ∀ [DecidablePred S], (∀ x y, r x y → (S x ↔ S y)) →
      ∑ i ∈ univ with S (v i), w i • u i = 0) (x y : I) : Conn r (v x) (v y) := by
  classical
  obtain ⟨b,c,hbc,h⟩ := pl.interval hs F.ord x
  have hl (s t) (e : r s t) : Conn r (v b) s ↔ Conn r (v b) t :=
    ⟨fun g => g.step e, fun g => g.step (hs _ _ e)⟩
  have he := bal (Conn r (v b)) hl
  have hu : univ.filter (fun i => Conn r (v b) (v i)) =
      univ.filter (fun i => rot θ x b ≤ rot θ x i ∧ rot θ x i ≤ rot θ x c) := by
    ext i; simp only [mem_filter,h i]
  rw [hu] at he
  have all (i) := (h i).mpr (F.interval_all x b c hbc he i)
  exact ((all x).rev hs).trans (all y)

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {I X : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I} {w : I → ℝ} {u : I → ℂ}
  {v : I → X} {r : X → X → Prop}

abbrev Form (X : Type) := (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] ℝ

structure Network (r : X → X → Prop) (A : Form X) : Prop where
  rev : ∀ a b, r a b → r b a
  sym : ∀ x y, A x y = A y x
  flat : ∀ y, (∀ a b, r a b → y a = y b) → ∀ x, A x y = 0
  mono : ∀ x y, (∀ a b, r a b → 0 ≤ (x a - x b) * (y a - y b)) →
    0 ≤ A x y ∧ (A x y = 0 → ∀ a b, r a b → (x a - x b) * (y a - y b) = 0)

def Dipole (A : Form X) (x y : X) (z : X → ℝ) : Prop := ∀ f, A z f = f x - f y

variable {A : Form X} {x y : X} {z : X → ℝ}

lemma Network.nonneg (N : Network r A) (f : X → ℝ) : 0 ≤ A f f :=
  (N.mono f f fun _ _ _ => mul_self_nonneg _).1

lemma Network.propagate (N : Network r A) (f : X → ℝ) (hz : A f f = 0)
    (h : Conn r x y) : f x = f y := by
  have hh := (N.mono f f fun _ _ _ => mul_self_nonneg _).2 hz
  refine h (fun t => f x = f t) rfl ?_
  intro a b _ _ e eq
  have h0 := or_self_iff.mp (mul_eq_zero.mp (hh a b e))
  exact eq.trans (sub_eq_zero.mp h0)

lemma Dipole.neg (dz : Dipole A x y z) : Dipole A y x (-z) := by
  intro f; simp [map_neg,LinearMap.neg_apply,dz f]

/-- Test the dipole equation by the indicator of the reachable high set.
A separating cut has strictly positive current, so the source lies inside. -/
lemma Network.high (N : Network r A) (dz : Dipole A x y z)
    {s t : X} (st : Conn r s t) (ν : ℝ) (hs : ν < z s) (ht : z t ≤ ν) :
    ν < z x ∧ Chain r (fun i => ν < z i) s x := by
  classical
  let R (a : X) := ν < z a ∧ Chain r (fun i => ν < z i) s a
  let g (a : X) : ℝ := if R a then 1 else 0
  have boundary (a b) (e : r a b) (ha : R a) (hb : ¬R b) : 0 < (z a-z b)*(g a-g b) := by
    have low : z b ≤ ν := le_of_not_gt fun h => hb ⟨h,ha.2.step ha.1 h e⟩
    simp [g,ha,hb,low.trans_lt ha.1]
  have mono (a b) (e : r a b) : 0 ≤ (z a-z b)*(g a-g b) := by
    by_cases ha : R a <;> by_cases hb : R b
    · simp [g,ha,hb]
    · exact (boundary _ _ e ha hb).le
    · rw [← neg_sub (z b),← neg_sub (g b),neg_mul_neg]
      exact (boundary _ _ (N.rev _ _ e) hb ha).le
    · simp [g,ha,hb]
  obtain ⟨nonneg,zero⟩ := N.mono z g mono
  by_contra hx
  have nx : ¬R x := hx
  have eq : A z g = 0 := by
    apply le_antisymm _ nonneg
    rw [dz g]
    simp only [g,if_neg nx]
    split <;> norm_num
  have hR : R t := by
    refine st R ⟨hs,Chain.refl _ _ _⟩ ?_
    intro a b _ _ e ha
    by_contra hb
    exact (boundary _ _ e ha hb).ne' (zero eq a b e)
  exact ht.not_gt hR.1

theorem Network.ordered (N : Network r A) (pl : Planar r θ v)
    (h : OrderCircle θ) (H : Follows θ τ) (connected : ∀ i j, Conn r (v i) (v j))
    {i j : I} (dz : Dipole A (v j) (v (τ j)) z)
    (ij : i ≠ j) (f : τ i ≠ j) (g : τ j ≠ i) : z (v i) ≤ z (v (τ i)) := by
  by_contra! e
  obtain ⟨ν,h1,h2⟩ := exists_between e
  obtain ⟨hj,p⟩ := N.high dz (connected i (τ i)) ν h2 h1.le
  obtain ⟨hl,q⟩ := N.high dz.neg (connected (τ i) i) (-ν) (neg_lt_neg h1) (neg_le_neg h2.le)
  have hd : ∀ x y, -ν < (-z) x → ν < z y → x ≠ y := by
    rintro x _ h3 h4 rfl; simp at h3; linarith
  have h3 := lt_of_le_of_ne (H i j) fun e' => f ((h.rotated i).inj e')
  exact pl hd i (τ i) j (τ j) i h3 (H.next_rot h ij.symm) (h.before g)
    (neg_lt_neg h1) hj hl h2 q (p.rev N.rev)

lemma Network.supply [Fintype X] (N : Network r A) (h : Conn r x y) :
    ∃ z, Dipole A x y z := by
  let L : (X → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x - LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y
  have hh : L ∈ A.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro f hf
    have e : A f f = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
    exact sub_eq_zero.mpr (N.propagate f e h)
  obtain ⟨B,hB⟩ := hh
  obtain ⟨z,rfl⟩ := (Module.evalEquiv ℝ (X → ℝ)).surjective B
  refine ⟨z,fun f => ?_⟩
  rw [N.sym]
  exact DFunLike.congr_fun hB f

variable [Fintype I] {p : X → ℂ}
def MatchForces (A : Form X) (p : X → ℂ) (v : I → X) (w : I → ℝ) (u : I → ℂ) :=
  ∀ (L : ℂ →ₗ[ℝ] ℝ) (f : X → ℝ), A (fun x => L (p x)) f =
    ∑ i, w i * L (u i) * f (v i)

lemma Network.balance (N : Network r A) (M : MatchForces A p v w u)
    (S : X → Prop) [DecidablePred S] (hf : ∀ a b, r a b → (S a ↔ S b)) :
    ∑ i ∈ univ with S (v i), w i • u i = 0 := by
  by_contra hn
  obtain ⟨L,hL⟩ := positive_form hn
  let g (x : X) : ℝ := if S x then 1 else 0
  have eg (a b) (e : r a b) : g a = g b := by simp [g,hf a b e]
  have he := (M L g).symm.trans (N.flat g eg _)
  simp only [map_sum,map_smul,smul_eq_mul] at hL
  rw [sum_filter] at hL
  simp only [g,mul_ite,mul_one,mul_zero] at he
  exact hL.ne' he

lemma Network.balance_all (N : Network r A) (M : MatchForces A p v w u) :
    ∑ i, w i • u i = 0 := by
  simpa using N.balance M (fun _ => True) (fun _ _ _ => Iff.rfl)

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {I X : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I} {w : I → ℝ} {u : I → ℂ}
  {v : I → X} {r : X → X → Prop}

def shift (ρ : Equiv.Perm I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun h i := h (ρ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma diff_shift (e : ∀ i, τ (ρ i) = ρ (τ i)) (h : I → ℝ) (i : I) :
    diff τ (shift ρ h) i = diff τ h (ρ i) := by
  have E : τ.symm (ρ i) = ρ (τ.symm i) := by
    apply τ.injective
    rw [e,τ.apply_symm_apply,τ.apply_symm_apply]
  change h (ρ i) - h (ρ (τ.symm i)) = h (ρ i) - h (τ.symm (ρ i))
  rw [E]

lemma apart_shift (e : ∀ i, τ (ρ i) = ρ (τ i)) {f g : I → ℝ}
    (h : ForcePolygon.Apart τ f g) : ForcePolygon.Apart τ (shift ρ f) (shift ρ g) := by
  intro i j hi hj
  obtain ⟨a,b,c⟩ := h (ρ i) (ρ j) hi hj
  rw [e] at b c
  exact ⟨fun e => a (congrArg ρ e),fun e => b (congrArg ρ e),fun e => c (congrArg ρ e)⟩

lemma apart_diff {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : ForcePolygon.Apart τ f g) (i) : diff τ f i * diff τ g i = 0 := by
  rcases (hf i).eq_or_lt with a|a <;> rcases (hf (τ.symm i)).eq_or_lt with b|b
  · rw [diff,← a,← b,sub_self,zero_mul]
  all_goals
    have h1 : g i = 0 := by
      by_contra hb
      have c := lt_of_le_of_ne (hg i) (Ne.symm hb)
      first | exact (h i i a c).1 rfl | exact (h _ _ b c).2.1 (τ.apply_symm_apply _)
    have h2 : g (τ.symm i) = 0 := by
      by_contra hb
      have c := lt_of_le_of_ne (hg _) (Ne.symm hb)
      first | exact (h _ _ a c).2.2 (τ.apply_symm_apply _) | exact (h _ _ b c).1 rfl
    simp [diff,h1,h2]

variable [Fintype I]

def potential (Y : I → X → ℝ) : (I → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun h := ∑ i, h i • Y i
  map_add' h k := by simp [add_smul,sum_add_distrib]
  map_smul' t h := by simp [Finset.smul_sum,smul_smul]

def charges (τ : Equiv.Perm I) (w : I → ℝ) : Form I :=
  LinearMap.mk₂ ℝ (fun f g => ∑ i, diff τ f i * diff τ g i / w i)
    (by intro a b c; simp only [diff,Pi.add_apply,add_sub_add_comm,add_mul,add_div,sum_add_distrib])
    (by intro t a c; simp only [diff,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_assoc,mul_div_assoc,Finset.mul_sum])
    (by intro a b c; simp only [diff,Pi.add_apply,add_sub_add_comm,mul_add,add_div,sum_add_distrib])
    (by intro t a c; simp only [diff,Pi.smul_apply,smul_eq_mul,← mul_sub,Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring)

/-- In difference coordinates the dual form is the diagonal load cost
less the two contact energies, for the original and the reflected load. -/
def transfer (τ ρ : Equiv.Perm I) (w : I → ℝ) (A : Form X) (Y : I → X → ℝ) : Form I :=
  charges τ w - A.compl₁₂ (potential Y) (potential Y) -
    A.compl₁₂ ((potential Y).comp (shift ρ)) ((potential Y).comp (shift ρ))

lemma transfer_val (h k : I → ℝ) {A : Form X} {Y : I → X → ℝ} :
    transfer τ ρ w A Y h k = (∑ i, diff τ h i * diff τ k i / w i)
      - A (potential Y h) (potential Y k) - A (potential Y (shift ρ h)) (potential Y (shift ρ k)) := rfl

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {I X : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I} {w : I → ℝ} {u : I → ℂ}
  {v : I → X} {r : X → X → Prop}

variable [Fintype I] {Y : I → X → ℝ} {A : Form X}
structure Responses (τ : Equiv.Perm I) (v : I → X) (A : Form X) (Y : I → X → ℝ) : Prop where
  dip : ∀ i, Dipole A (v i) (v (τ i)) (Y i)
  order : ∀ i j, i ≠ j → τ i ≠ j → τ j ≠ i → Y j (v i) ≤ Y j (v (τ i))

namespace Responses

lemma pairing (R : Responses τ v A Y) (h : I → ℝ) (x : X → ℝ) :
    A (potential Y h) x = ∑ i, h i * (x (v i)-x (v (τ i))) := by
  change A (∑ i, h i • Y i) x = _
  rw [map_sum,LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul,LinearMap.smul_apply,smul_eq_mul,R.dip i]

lemma pairing_diff (R : Responses τ v A Y) (h : I → ℝ) (x : X → ℝ) :
    A (potential Y h) x = ∑ i, diff τ h i * x (v i) := by
  rw [R.pairing]
  simp only [diff,mul_sub,sub_mul,sum_sub_distrib]
  congr 1
  simpa only [τ.symm_apply_apply] using
    (Equiv.sum_comp τ fun i => h (τ.symm i) * x (v i))

lemma separate (R : Responses τ v A Y) (f g : I → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (apart : ForcePolygon.Apart τ f g) : A (potential Y f) (potential Y g) ≤ 0 := by
  rw [R.pairing]
  refine sum_nonpos fun i _ => ?_
  rcases (hf i).eq_or_lt with h|h
  · rw [← h,zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos h.le
  apply sub_nonpos.mpr
  change (∑ j, g j • Y j) (v i) ≤ (∑ j, g j • Y j) (v (τ i))
  rw [Finset.sum_apply,Finset.sum_apply]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  rcases (hg j).eq_or_lt with e|e
  · simp [← e]
  obtain ⟨ij,a,b⟩ := apart i j h e
  exact mul_le_mul_of_nonneg_left (R.order i j ij a b) e.le

lemma off (R : Responses τ v A Y) (comm : ∀ i, τ (ρ i) = ρ (τ i)) (w : I → ℝ) :
    ForcePolygon.Off τ (transfer τ ρ w A Y) := by
  intro f g hf hg apart
  rw [transfer_val]
  have h := R.separate f g hf hg apart
  have h' := R.separate (shift ρ f) (shift ρ g) (fun i => hf (ρ i)) (fun i => hg (ρ i)) (apart_shift comm apart)
  simp only [apart_diff hf hg apart,zero_div,sum_const_zero]
  linarith

lemma constant (R : Responses τ v A Y) (w : I → ℝ) (ρ : Equiv.Perm I) (c : ℝ) (y : I → ℝ) :
    transfer τ ρ w A Y (fun _ => c) y = 0 := by
  rw [transfer_val,R.pairing_diff,R.pairing_diff]
  have E : shift ρ (fun _ => c) = fun _ => c := rfl
  simp [E,diff]
end Responses

lemma transfer_sym (τ ρ : Equiv.Perm I) (w : I → ℝ) (Y : I → X → ℝ)
    (N : Network r A) (f g : I → ℝ) : transfer τ ρ w A Y f g = transfer τ ρ w A Y g f := by
  rw [transfer_val,transfer_val,N.sym (potential Y f),N.sym (potential Y (shift ρ f))]
  simp only [mul_comm]

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {I X : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I} {w : I → ℝ} {u : I → ℂ}
  {v : I → X} {r : X → X → Prop}

structure Paired (ρ : Equiv.Perm I) (w : I → ℝ) : Prop where
  inv : ∀ i, ρ (ρ i) = i
  same : ∀ i, w (ρ i) = w i
  pos : ∀ i, 0 < w i

def loads (ρ : Equiv.Perm I) (w : I → ℝ) (v : I → X) (x : X → ℝ) (i : I) :=
  w i * (x (v i)-x (v (ρ i)))

lemma Paired.odd (h : Paired ρ w) (v : I → X) (x : X → ℝ) (i : I) :
    loads ρ w v x (ρ i) = - loads ρ w v x i := by
  rw [loads,loads,h.same,h.inv,← neg_sub (x (v i)),mul_neg]

variable [Fintype I] {Y : I → X → ℝ} {A : Form X} {p : X → ℂ}

lemma Paired.total (h : Paired ρ w) (v : I → X) (x : X → ℝ) :
    ∑ i, loads ρ w v x i = 0 := by
  have E := Equiv.sum_comp ρ (loads ρ w v x)
  simp only [h.odd,sum_neg_distrib] at E
  linarith

lemma Paired.energy (h : Paired ρ w) (v : I → X) (x : X → ℝ) :
    ∑ i, loads ρ w v x i * x (v i) =
      (∑ i, w i * (x (v i) - x (v (ρ i)))^2) / 2 := by
  have E := Equiv.sum_comp ρ (fun i => loads ρ w v x i * x (v i))
  have ee : ∑ i, w i * (x (v i) - x (v (ρ i)))^2 =
      (∑ i, loads ρ w v x i * x (v i)) + ∑ i, loads ρ w v x (ρ i) * x (v (ρ i)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [h.odd,loads]
    ring
  linarith

lemma Responses.minus (R : Responses τ v A Y) (comm : ∀ i, τ (ρ i) = ρ (τ i))
    {h : I → ℝ} (odd : ∀ i, diff τ h (ρ i) = - diff τ h i) (x : X → ℝ) :
    A (potential Y (shift ρ h)) x = - A (potential Y h) x := by
  rw [R.pairing_diff,R.pairing_diff]
  simp only [diff_shift comm,odd,neg_mul,sum_neg_distrib]

lemma Responses.dual (R : Responses τ v A Y) (comm : ∀ i, τ (ρ i) = ρ (τ i))
    (W : Paired ρ w) {h : I → ℝ} (x : X → ℝ)
    (step : ∀ i, diff τ h i = loads ρ w v x i)
    (lift : ∀ y, A (potential Y h) y = A x y)
    (N : Network r A) (g : I → ℝ) : transfer τ ρ w A Y h g = 0 := by
  have odd (i) : diff τ h (ρ i) = -diff τ h i := by rw [step,step,W.odd]
  have es : ∑ i, diff τ (shift ρ g) i * x (v i) =
      ∑ i, diff τ g i * x (v (ρ i)) := by
    rw [← Equiv.sum_comp ρ (fun i => diff τ (shift ρ g) i * x (v i))]
    simp only [diff_shift comm,W.inv]
  rw [transfer_val,R.minus comm odd,lift,lift,N.sym x,N.sym x,R.pairing_diff,R.pairing_diff,es]
  rw [sub_neg_eq_add]
  have main : (∑ i, diff τ h i * diff τ g i / w i) =
      (∑ i, diff τ g i * x (v i)) - ∑ i, diff τ g i * x (v (ρ i)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [step,loads]
    field_simp [(W.pos i).ne']

  linarith

lemma Responses.hinge (R : Responses τ v A Y) (N : Network r A)
    (F : ClosedForces θ τ w u) (M : MatchForces A p v w u)
    (comm : ∀ i, τ (ρ i) = ρ (τ i)) (W : Paired ρ w)
    (pu : ∀ i, u i = p (v i) - p (v (ρ i))) (a : I) (L : ℂ →ₗ[ℝ] ℝ)
    (g : I → ℝ) :
    transfer τ ρ w A Y (fun i => L (polygon θ w u a i)) g = 0 := by
  let z := fun i => L (polygon θ w u a i)
  have he (i) : diff τ z i = w i * L (u i) := by
    change L _ - L _ = _
    rw [← map_sub,show polygon θ w u a i - polygon θ w u a (τ.symm i) =
      w i • u i from F.delta a i,map_smul,smul_eq_mul]
  refine R.dual comm W (h := z) (fun x => L (p x)) ?_ ?_ N g
  · intro i; rw [he,pu,map_sub,loads]
  intro y
  rw [R.pairing_diff,M L y]
  simp only [he]

lemma Responses.energy (R : Responses τ v A Y) (N : Network r A)
    (F : ClosedForces θ τ w u) (comm : ∀ i, τ (ρ i) = ρ (τ i))
    (W : Paired ρ w) (pos : ∀ h, 0 ≤ transfer τ ρ w A Y h h) (x : X → ℝ) :
    (∑ i, w i * (x (v i)-x (v (ρ i)))^2) / 2 ≤ A x x := by
  rcases isEmpty_or_nonempty I with h|hh
  · simpa using N.nonneg x
  let a := Classical.choice hh
  let f := partialSum (rot θ a) (loads ρ w v x)
  have he (i) : diff τ f i = loads ρ w v x i :=
    diff_partial F.ord F.next _ (W.total v x) _ _
  have odd (i) : diff τ f (ρ i) = -diff τ f i := by rw [he,he,W.odd]
  have hw : (∑ i, diff τ f i * diff τ f i / w i) =
      ∑ i, w i * (x (v i)-x (v (ρ i)))^2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [he,loads]
    field_simp [(W.pos i).ne']
  have hh := pos f
  rw [transfer_val,hw,R.minus comm odd,N.sym (potential Y f) (potential Y (shift ρ f)),
    R.minus comm odd] at hh
  have hx : A (potential Y f) x = (∑ i, w i * (x (v i)-x (v (ρ i)))^2) / 2 := by
    rw [R.pairing_diff,← W.energy v x]
    simp only [he]
  have hb := N.nonneg (x - potential Y f)
  rw [map_sub A,LinearMap.sub_apply,map_sub,map_sub,N.sym x (potential Y f)] at hb
  linarith

/-- From the sign on disjoint dipoles to the full scalar inequality. -/
theorem Network.bound [Fintype X] (N : Network r A)
    (pl : Planar r θ v) (F : ClosedForces θ τ w u) (M : MatchForces A p v w u)
    (comm : ∀ i, τ (ρ i) = ρ (τ i)) (W : Paired ρ w)
    (pu : ∀ i, u i = p (v i) - p (v (ρ i))) (x : X → ℝ) :
    (∑ i, w i * (x (v i)-x (v (ρ i)))^2) / 2 ≤ A x x := by
  have hc := F.connected pl N.rev (N.balance M)
  choose Y hY using fun i => N.supply (hc i (τ i))
  have R : Responses τ v A Y :=
    ⟨hY,fun _ j => N.ordered pl F.ord F.next hc (hY j)⟩
  have cuts := F.cuts _ (R.constant w ρ) (R.hinge N F M comm W pu)
  have psd := ForcePolygon.semidefinite (R.off comm w) cuts (transfer_sym τ ρ w Y N) (R.constant w ρ)
  exact R.energy N F comm W psd x

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {I X : Type} {θ : I → ℝ} {τ ρ : Equiv.Perm I} {w : I → ℝ} {u : I → ℂ}
  {v : I → X} {r : X → X → Prop}

variable {p : X → ℂ}

lemma direction_injective {D : ℝ} (vi : Function.Injective v) (rad : ∀ i, ‖u i‖ = D)
    (ex : ∀ i, Exposed p (v i) (u i)) : Function.Injective (angle u) := by
  intro i j eq
  have E : u i = u j := by
    change (u i).arg = (u j).arg at eq
    apply Complex.ext
    · rw [← Complex.norm_mul_cos_arg (u i),← Complex.norm_mul_cos_arg (u j),rad,rad,eq]
    · rw [← Complex.norm_mul_sin_arg (u i),← Complex.norm_mul_sin_arg (u j),rad,rad,eq]
  by_contra hn
  have h1 := ex i _ (vi.ne hn)
  have h2 := ex j _ (vi.ne (Ne.symm hn))
  simp only [Acute,E,Complex.sub_re,Complex.sub_im] at h1 h2
  linarith

variable [Fintype I] {A : Form X}

theorem Network.geometric [Fintype X] (N : Network r A) {D : ℝ} (hd : 0 < D)
    (sep : ∀ x y, x ≠ y → 1 ≤ ‖p x - p y‖) (step : ∀ x y, r x y → ‖p x - p y‖ ≤ 1)
    (diam : ∀ x y, ‖p x - p y‖ ≤ D) (vi : Function.Injective v)
    (W : Paired ρ w) (pu : ∀ i, u i = p (v i) - p (v (ρ i))) (rad : ∀ i, ‖u i‖ = D)
    (M : MatchForces A p v w u) (x : X → ℝ) :
    (∑ i, w i * (x (v i)-x (v (ρ i)))^2) / 2 ≤ A x x := by
  have ex (i) : Exposed p (v i) (u i) := by
    intro y hy
    apply Acute.by_norm
    rw [rad,pu,sub_sub_sub_cancel_left]
    have h := diam (v (ρ i)) y
    nlinarith [norm_nonneg (p (v (ρ i)) - p y),sep _ _ hy]
  have hi := direction_injective vi rad ex
  have h := angle_order hi
  obtain ⟨τ,H⟩ := successor_exists h
  have hu (i) : u i ≠ 0 := norm_pos_iff.mp ((rad i).symm ▸ hd)
  have hn (i) : u (ρ i) = -u i := by rw [pu,pu,W.inv,neg_sub]
  have F : ClosedForces (angle u) τ w u :=
    ⟨h,H,N.balance_all M,fun i => smul_ne_zero (W.pos i).ne' (hu i),
      fun {_ _ _} => strict_turn hd rad h W.pos (N.balance_all M)⟩
  have pl : Planar r (angle u) v := by
    intro S T disj
    exact no_cross sep step ex vi h disj
  exact N.bound pl F M (H.comm h (antipode hi hu hn)) W pu x

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {X E : Type} {a b : E → X} {c d : E → ℝ} {D : ℝ} {p : X → ℂ}

def linked (a b : E → X) (c : E → ℝ) (s t : X) :=
  ∃ e, 0 < c e ∧ ((a e = s ∧ b e = t) ∨ (a e = t ∧ b e = s))

lemma link_rev {s t : X} (h : linked a b c s t) : linked a b c t s := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.symm⟩

lemma forward_link (a b : E → X) {e : E} (he : 0 < c e) : linked a b c (a e) (b e) :=
  ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩

lemma link_length {s t : X} (len : ∀ e, 0 < c e → ‖p (a e) - p (b e)‖ = D)
    (h : linked a b c s t) : ‖p s - p t‖ = D := by
  obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact len e he
  rw [norm_sub_rev]; exact len e he

variable [Fintype E]

def dirichlet (a b : E → X) (c : E → ℝ) : Form X :=
  LinearMap.mk₂ ℝ (fun x y => ∑ e, c e * (x (a e) - x (b e)) * (y (a e) - y (b e)))
    (by intro x y z; simp only [Pi.add_apply,add_sub_add_comm,mul_add,add_mul,sum_add_distrib])
    (by intro t x y; simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring)
    (by intro x y z; simp only [Pi.add_apply,add_sub_add_comm,mul_add,sum_add_distrib])
    (by intro t x y; simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring)

lemma dirichlet_apply (x y : X → ℝ) :
    dirichlet a b c x y = ∑ e, c e * (x (a e) - x (b e)) * (y (a e) - y (b e)) := rfl

lemma network (a b : E → X) (hc : ∀ e, 0 ≤ c e) : Network (linked a b c) (dirichlet a b c) := by
  refine ⟨fun _ _ => link_rev,?_,?_,?_⟩
  · intro x y; rw [dirichlet_apply,dirichlet_apply]
    exact sum_congr rfl fun _ _ => by ring
  · intro y hy x; rw [dirichlet_apply]
    apply sum_eq_zero
    intro e _
    rcases (hc e).eq_or_lt with h|h
    · simp [← h]
    simp [hy _ _ (forward_link a b h)]
  intro x y h
  rw [dirichlet_apply]
  have pos (e : E) (_ : e ∈ univ) :
      0 ≤ c e * (x (a e)-x (b e)) * (y (a e)-y (b e)) := by
    rcases (hc e).eq_or_lt with he|he
    · simp [← he]
    rw [mul_assoc]
    exact mul_nonneg he.le (h _ _ (forward_link a b he))
  refine ⟨sum_nonneg pos,?_⟩
  intro eq i j hij
  obtain ⟨e,he,hor⟩ := hij
  have E := (sum_eq_zero_iff_of_nonneg pos).mp eq e (mem_univ e)
  rw [mul_assoc] at E
  have H := (mul_eq_zero.mp E).resolve_left he.ne'
  rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact H
  rw [← neg_sub (x (a e)),← neg_sub (y (a e)),neg_mul_neg]
  exact H

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {X E : Type} {a b : E → X} {c d : E → ℝ} {D : ℝ} {p : X → ℂ}

variable [Fintype E] [Fintype X]

/-- Convert either orientation of a long edge to the same pair of terminals.
The total identity counts each edge in each direction once. -/
lemma compress (a b : E → X) (hc : ∀ e, 0 ≤ c e)
    (uniq : ∀ s t z, linked a b c s t → linked a b c s z → t = z) :
    ∃ (I : Type) (_ : Fintype I) (v : I → X) (ρ : Equiv.Perm I) (w : I → ℝ),
      Function.Injective v ∧ Paired ρ w ∧ (∀ i, linked a b c (v i) (v (ρ i))) ∧
        ∀ F : X → X → ℝ, (∑ i, w i * F (v i) (v (ρ i))) =
          ∑ e, c e * (F (a e) (b e) + F (b e) (a e)) := by
  classical
  let I := {x : X // ∃ y, linked a b c x y}
  let v : I → X := Subtype.val
  have vi : Function.Injective v := Subtype.val_injective
  have exist (i : I) : ∃ j : I, linked a b c (v i) (v j) := by
    obtain ⟨y,hy⟩ := i.property
    exact ⟨⟨y,_,link_rev hy⟩,hy⟩
  choose t ht using exist
  have inv (i) : t (t i) = i := vi (uniq _ _ _ (ht (t i)) (link_rev (ht i)))
  let ρ : Equiv.Perm I := ⟨t,t,inv,inv⟩
  let l (x : X) (i : I) := if v i = x then (1:ℝ) else 0
  let m (i : I) (e : E) := c e * (l (a e) i + l (b e) i)
  let w (i) := ∑ e, m i e
  have pos (i) : 0 < w i := by
    obtain ⟨e,he,h⟩ := ht i
    refine sum_pos' (fun j _ => ?_) ⟨e,mem_univ _,?_⟩
    · apply mul_nonneg (hc j)
      unfold l
      split_ifs <;> norm_num
    apply mul_pos he
    rcases h with ⟨h,_⟩|⟨_,h⟩ <;> simp only [l,h,if_pos rfl] <;> split_ifs <;> norm_num
  have eval (F : X → X → ℝ) (x y) (h : linked a b c x y) :
      ∑ i, l x i * F (v i) (v (ρ i)) = F x y := by
    let j : I := ⟨x,y,h⟩
    have e : v (ρ j) = y := uniq _ _ _ (ht j) h
    rw [sum_eq_single j]
    · simp [l,e,show v j = x from rfl]
    · intro i _ ne
      have n : v i ≠ x := fun eq => ne (vi eq)
      simp [l,n]
    · simp
  have total (F : X → X → ℝ) : ∑ i, w i * F (v i) (v (ρ i)) =
      ∑ e, c e * (F (a e) (b e) + F (b e) (a e)) := by
    simp only [w,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rcases (hc e).eq_or_lt with he|he
    · simp [m,← he]
    have h := forward_link a b he
    simp only [m,mul_assoc,add_mul,← Finset.mul_sum,sum_add_distrib,eval F _ _ h,
      eval F _ _ (link_rev h)]
  have same (i) : w (ρ i) = w i := by
    have eq : ∑ j, w j * (if v (ρ j) = v i then 1 else 0) =
        ∑ j, w j * (if v j = v i then 1 else 0) := by
      rw [total (fun _ y => if y = v i then 1 else 0),total (fun x _ => if x = v i then 1 else 0)]
      exact sum_congr rfl fun _ _ => by rw [add_comm]
    have E (j) : v (ρ j) = v i ↔ j = ρ i :=
      ⟨fun h => (show j = ρ (ρ j) from (inv j).symm).trans (congrArg ρ (vi h)),
       fun h => by rw [h,show ρ (ρ i) = i from inv i]⟩
    rw [sum_eq_single (ρ i),sum_eq_single i] at eq
    · simpa only [E,if_true,mul_one] using eq
    · intro j _ ne; simp [vi.ne ne]
    · simp
    · intro j _ ne; simp [E j,ne]
    · simp
  exact ⟨I,inferInstance,v,ρ,w,vi,⟨inv,same,pos⟩,ht,total⟩

theorem dominate (hd : 0 < D) (sep : ∀ x y, x ≠ y → 1 ≤ ‖p x - p y‖)
    (diam : ∀ x y, ‖p x - p y‖ ≤ D)
    (mate : ∀ x y z, ‖p x - p y‖ = D → ‖p x - p z‖ = D → y = z)
    (hc : ∀ e, 0 ≤ c e) (hw : ∀ e, 0 ≤ d e)
    (short : ∀ e, 0 < c e → ‖p (a e) - p (b e)‖ = 1)
    (long : ∀ e, 0 < d e → ‖p (a e) - p (b e)‖ = D)
    (equilibrium : ∀ (L : ℂ →ₗ[ℝ] ℝ) (x : X → ℝ),
      dirichlet a b c (fun i => L (p i)) x = dirichlet a b d (fun i => L (p i)) x)
    (x : X → ℝ) : dirichlet a b d x x ≤ dirichlet a b c x x := by
  have uniq : ∀ s t z, linked a b d s t → linked a b d s z → t = z :=
    fun s t z h h' => mate s t z (link_length long h) (link_length long h')
  obtain ⟨I,fi,v,ρ,w,vi,W,edge,total⟩ := compress a b hw uniq
  let u := fun i => p (v i) - p (v (ρ i))
  have M : MatchForces (dirichlet a b c) p v w u := by
    intro L f
    rw [equilibrium L f,dirichlet_apply]
    have H := total (fun s t => L (p s-p t) * f s)
    simp only [← mul_assoc] at H
    change _ = ∑ i, w i * L (p (v i)-p (v (ρ i))) * f (v i)
    rw [H]
    exact sum_congr rfl fun e _ => by simp only [map_sub]; ring
  have rad (i) : ‖u i‖ = D := link_length long (edge i)
  have st : ∀ s t, linked a b c s t → ‖p s - p t‖ ≤ 1 :=
    fun _ _ h => (link_length short h).le
  have h := (network a b hc).geometric hd sep st diam vi W (fun _ => rfl) rad M x
  apply le_trans _ h
  have he := total (fun s t => (x s - x t)^2)
  rw [he,dirichlet_apply,le_div_iff₀ (by norm_num : (0:ℝ) < 2),Finset.sum_mul]
  exact sum_le_sum fun e _ => le_of_eq (by ring)

end
end ContactTurns

namespace ContactTurns
open Finset
noncomputable section
variable {X E : Type} {a b : E → X} {c d : E → ℝ} {D : ℝ} {p : X → ℂ}

open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def embed : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

lemma norm_embed (x y : Plane) : ‖embed x - embed y‖ = dist x y := by
  rw [← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm]

lemma represent (L : ℂ →ₗ[ℝ] ℝ) : ∃ t : Plane, ∀ x : Plane, L (embed x) = ⟪x,t⟫ := by
  let K := (L.comp embed.toLinearEquiv.toLinearMap).toContinuousLinearMap
  obtain ⟨t,ht⟩ := (InnerProductSpace.toDual ℝ Plane).surjective K
  refine ⟨t,fun x => ?_⟩
  rw [real_inner_comm,← InnerProductSpace.toDual_apply_apply,ht]
  rfl

variable [Fintype E]

lemma proj_eq (a b : E → X) (c : E → ℝ) (q : X → Plane) (L : ℂ →ₗ[ℝ] ℝ)
    (t : Plane) (ht : ∀ y : Plane, L (embed y) = ⟪y,t⟫) (x : X → ℝ) :
    dirichlet a b c (fun i => L (embed (q i))) x =
      ∑ e, c e * ⟪q (a e)-q (b e), x (a e) • t - x (b e) • t⟫ := by
  rw [dirichlet_apply]
  apply sum_congr rfl
  intro e _
  rw [ht,ht,← sub_smul,real_inner_smul_right,inner_sub_left]
  ring

lemma coords (a b : E → X) (c : E → ℝ) (x : X → Plane) :
    (∑ e, c e * ⟪x (a e)-x (b e),x (a e)-x (b e)⟫) =
      ∑ j : Fin 2, dirichlet a b c (fun i => x i j) (fun i => x i j) := by
  simp only [real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,
    PiLp.sub_apply,Finset.mul_sum,dirichlet_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring

variable [Fintype X]

/-- A version without the hypothesis excluding equilateral triangles. -/
theorem signed_energy (q : X → Plane) (hd : 0 < D)
    (sep : ∀ x y, x ≠ y → 1 ≤ dist (q x) (q y))
    (diam : ∀ x y, dist (q x) (q y) ≤ D)
    (mate : ∀ x y z, dist (q x) (q y) = D → dist (q x) (q z) = D → y = z)
    (a b : E → X) (edge : ∀ e, dist (q (a e)) (q (b e)) = 1 ∨ dist (q (a e)) (q (b e)) = D)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ x : X → Plane, ∑ e, w e * (2 * ((if dist (q (a e)) (q (b e)) = 1 then 1 else -1) *
      ⟪q (a e)-q (b e), x (a e)-x (b e)⟫)) = 0)
    (x : X → Plane) :
    0 ≤ ∑ e, w e * ((if dist (q (a e)) (q (b e)) = 1 then 1 else -1) *
      ⟪x (a e)-x (b e), x (a e)-x (b e)⟫) := by
  let c (e) := if dist (q (a e)) (q (b e)) = 1 then w e else 0
  let d (e) := if dist (q (a e)) (q (b e)) = 1 then 0 else w e
  have hc (e) : 0 ≤ c e := by unfold c; split <;> simp [hw]
  have hw' (e) : 0 ≤ d e := by unfold d; split <;> simp [hw]
  let p := fun i => embed (q i)
  have he (s t) : ‖p s - p t‖ = dist (q s) (q t) := norm_embed _ _
  have short (e) (pos : 0 < c e) : ‖p (a e) - p (b e)‖ = 1 := by
    rw [he]
    by_contra hn
    simp [c,hn] at pos
  have long (e) (pos : 0 < d e) : ‖p (a e) - p (b e)‖ = D := by
    rw [he]
    exact (edge e).resolve_left fun hn => by simp [d,hn] at pos
  have eq (L : ℂ →ₗ[ℝ] ℝ) (f : X → ℝ) :
      dirichlet a b c (fun i => L (p i)) f = dirichlet a b d (fun i => L (p i)) f := by
    obtain ⟨t,ht⟩ := represent L
    unfold p
    rw [proj_eq a b c q L t ht,proj_eq a b d q L t ht]
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    refine (mul_eq_zero.mp ?_).resolve_left (show (2:ℝ) ≠ 0 by norm_num)
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (h (fun i => f i • t))
    refine sum_congr rfl fun e _ => ?_
    unfold c d
    split <;> ring
  have scalar := dominate hd (p := p) (by simpa only [he] using sep)
    (by simpa only [he] using diam) (by simpa only [he] using mate) hc hw' short long eq
  have hh : (∑ e, d e * ⟪x (a e)-x (b e),x (a e)-x (b e)⟫) ≤
      ∑ e, c e * ⟪x (a e)-x (b e),x (a e)-x (b e)⟫ := by
    rw [coords,coords]
    exact sum_le_sum fun _ _ => scalar _
  have h0 := sub_nonneg.mpr hh
  rw [← sum_sub_distrib] at h0
  exact h0.trans_eq (sum_congr rfl fun e _ => by unfold c d; split <;> ring)

end
end ContactTurns

open ContactTurns

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro A sep _ D hd unique S hS V d σ B R stress T w hw x
  have far (i j k : A) (hij : dist i.val j.val = D) (hik : dist i.val k.val = D) : j = k := by
    apply Subtype.ext
    by_contra hn
    exact unique ⟨_,i.property,_,j.property,_,k.property,hn,hij,hik⟩
  have bound (i j : A) : dist i.val j.val ≤ D :=
    Metric.dist_le_diam_of_mem (Set.Finite.isBounded A.finite_toSet) i.property j.property
  exact signed_energy (fun i : A => i.val) (by linarith : 0 < D)
    (fun i j ne => sep _ i.property _ j.property (fun e => ne (Subtype.ext e)))
    bound far (fun e : S => e.val.1) (fun e : S => e.val.2)
    (fun e => hS _ e.property) w hw.1 hw.2.2 x

