import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1

/-
# Infinitesimal detection for a triangle-free planar framework

Solution of Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.H2.
Parent formulation by @ddanila in PR 266215. This concerns the case in
which the diameter graph is a matching. It is not the whole conjecture.

* First recover positivity of the stress energy from our companion H1.
* Prove a strict edge bound, at most 2n−3, for the union of unit contacts
  with a matching of diameters of length at least two. The general
  triangle-free penny graph bound is not enough on its own. We use
  angular integrals modulo gradients to count internal regions, and
  analyze the extremal case. The four-dart labels force rhombi. Boundary
  directions then pair up, the boundary makes exactly one positive
  turn, and central symmetry puts all terminals on a circle. The
  degree-two corner forced by counting would have a short diagonal.
* In the absence of a detected motion, polarization makes every flex
  a null vector of the stress form. Its angular velocities times the
  given weights define another stress. This gives an injection of
  flexes modulo translations into stresses, contrary to the edge bound.
* Sum the stresses from the hypothesis, work in one loaded component,
  combine opposite orientations, and extend its motion by zero.

Background on the contact edge count: D. Eppstein, Edge Bounds and
Degeneracy of Triangle-Free Penny Graphs and Squaregraphs, JGAA 22 (2018).
All counting, including the strict case for matched diameters, is proved
below. No external geometric bound is assumed.
-/

/- The following positivity argument is from our companion PR 276160
   on H1. Credit: @rautej1. Proof files cannot import each other. -/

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

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

/- Angular integrals for a planar contact graph. A dart is a directed contact.
At a dart (x,y), start a cut just after the ray from x to y. Nonincident
edges contribute their visual angles at x, and an incident edge uses this
cut to fix its branch of the angle. -/
def spoke (p : X → ℂ) (x y t : X) := turn (p y - p x) (p x - p t)
def watch (p : X → ℂ) (x s t : X) := turn (p s - p x) (p t - p x)

lemma watch_near (sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖)
    (len : ‖p s-p t‖ = 1) (xs : x ≠ s) (xt : x ≠ t) :
    Acute (p s-p x) (p t-p x) := by
  apply Acute.unit (sep _ _ xs.symm) (sep _ _ xt.symm)
  rw [sub_sub_sub_cancel_right,norm_sub_rev,len]

lemma start_watch (sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖)
    (xy : ‖p x-p y‖ = 1) (xt : ‖p x-p t‖ = 1) (yt : y ≠ t) :
    spoke p x y t - watch p y x t = - watch p t x y := by
  have xn : x ≠ y := by intro e; simp [e] at xy
  have tn : x ≠ t := by intro e; simp [e] at xt
  have h1 := watch_near sep xt xn.symm yt
  have h2 := watch_near sep xy tn.symm yt.symm
  have he : Acute (p y-p x) (p y-p t) := by
    simpa [Acute,Complex.sub_re,Complex.sub_im] using
      (show Acute (-(p x-p y)) (-(p t-p y)) by simpa only [Acute,Complex.neg_re,Complex.neg_im,neg_mul_neg] using h1)
  unfold spoke watch
  rw [← join he h2.symm,cancel h2.symm,← opposite (p x-p y) (p t-p y),neg_sub,neg_sub]
  ring

lemma watch_box (sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖)
    (xy : ‖p x-p y‖ = 1) (st : ‖p s-p t‖ = 1)
    (xs : x ≠ s) (xt : x ≠ t) (ys : y ≠ s) (yt : y ≠ t) :
    watch p x s t - watch p y s t = watch p s x y - watch p t x y := by
  have h1 := watch_near sep xy xs.symm ys.symm
  have h2 := watch_near sep st ys yt
  have h3 := watch_near sep st xs xt
  have h4 := watch_near sep xy xt.symm yt.symm
  have u2 : Acute (p y-p s) (p y-p t) := by
    simpa only [neg_sub] using (show Acute (-(p s-p y)) (-(p t-p y)) by simpa only [Acute,Complex.neg_re,Complex.neg_im,neg_mul_neg] using h2)
  have u3 : Acute (p x-p s) (p x-p t) := by
    simpa only [neg_sub] using (show Acute (-(p s-p x)) (-(p t-p x)) by simpa only [Acute,Complex.neg_re,Complex.neg_im,neg_mul_neg] using h3)
  have H := cell h1 u2 u3 h4
  unfold watch
  rw [← opposite (p s-p x) (p t-p x),← opposite (p s-p y) (p t-p y)]
  simp only [neg_sub]
  linarith

lemma spoke_self (h : ‖p x-p y‖ = 1) : spoke p x y y = π := by
  have ne : p y - p x ≠ 0 := by rw [← norm_pos_iff,norm_sub_rev,h]; norm_num
  rw [spoke,turn,← neg_sub (p y),neg_div,div_self ne,Complex.arg_neg_one]

lemma watch_end₁ (p : X → ℂ) (x y : X) : watch p x x y = 0 := by simp [watch,turn]
lemma watch_end₂ (p : X → ℂ) (x y : X) : watch p y x y = 0 := by simp [watch,turn]
def score [DecidableEq X] (p : X → ℂ) (x y s t : X) :=
  if x = s then spoke p x y t else if x = t then -spoke p x y s else watch p x s t

def signal [DecidableEq X] (x y s t : X) : ℝ :=
  (if x = s ∧ y = t then 1 else 0) - (if x = t ∧ y = s then 1 else 0)

lemma unit_ne (h : ‖p x-p y‖ = 1) : x ≠ y := by intro e; simp [e] at h

lemma unit_flip (h : ‖p x-p y‖ = 1) : ‖p y-p x‖ = 1 := by rw [norm_sub_rev,h]

lemma watch_flip (sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖)
    (st : ‖p s-p t‖ = 1) (x) : watch p x t s = -watch p x s t := by
  by_cases xs : x = s
  · subst s; simp [watch_end₁,watch_end₂]
  by_cases xt : x = t
  · subst t; simp [watch_end₁,watch_end₂]
  exact cancel (watch_near sep (unit_flip st) xt xs)

/-- Across one edge the changes are a gradient and a signed full turn on
this edge alone. This is the discrete form of the jump in winding number. -/
lemma score_gap [DecidableEq X] (sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖)
    (xy : ‖p x-p y‖ = 1) (st : ‖p s-p t‖ = 1) :
    score p x y s t - score p y x s t =
      watch p s x y - watch p t x y + 2*π*signal x y s t := by
  have xn := unit_ne xy
  have sn := unit_ne st
  by_cases xs : x = s
  · subst s
    by_cases yt : y = t
    · subst t
      simp [score,signal,watch_end₁,watch_end₂,xn,xn.symm,spoke_self xy,spoke_self (unit_flip xy)]
      ring
    simp [score,signal,xn.symm,yt,start_watch sep xy st yt,watch_end₁]
  by_cases xt : x = t
  · subst t
    by_cases ys : y = s
    · subst s
      simp [score,signal,watch_end₁,watch_end₂,xn,xn.symm,spoke_self xy,spoke_self (unit_flip xy)]
      ring
    simp [score,signal,xs,ys,xn.symm,watch_end₁,watch_flip sep (unit_flip st) y]
    linarith [start_watch sep xy (unit_flip st) ys]
  by_cases ys : y = s
  · subst s
    simp [score,signal,xs,xt,watch_end₂]
    linarith [start_watch sep (unit_flip xy) st xt,watch_flip sep xy t]
  by_cases yt : y = t
  · subst t
    simp [score,signal,xs,xt,ys,watch_end₂]
    linarith [start_watch sep (unit_flip xy) (unit_flip st) xs,watch_flip sep xy s,
      watch_flip sep (unit_flip st) x]
  simp [score,signal,xs,xt,ys,yt,watch_box sep xy st xs xt ys yt]
def ray (p : X → ℂ) (x y : X) := (p x - p y).arg
def gap (p : X → ℂ) (x y z : X) := rot (ray p x) y z

lemma gap_bounds (p : X → ℂ) (x y z : X) : 0 < gap p x y z ∧ gap p x y z ≤ 2*π := by
  unfold gap rot ray turnBy
  split <;> constructor <;> linarith [Complex.arg_le_pi (p x-p y),Complex.arg_le_pi (p x-p z),
    Complex.neg_pi_lt_arg (p x-p y),Complex.neg_pi_lt_arg (p x-p z)]

lemma gap_coe (p : X → ℂ) (x y z : X) :
    (gap p x y z : Real.Angle) = (ray p x z : Real.Angle) - ray p x y := turn_coe _ _

lemma spoke_gap (xy : ‖p x-p y‖ = 1) (xt : ‖p x-p t‖ = 1) :
    spoke p x y t = gap p x y t - π := by
  have hn : p x-p y ≠ 0 := by rw [← norm_pos_iff,xy]; norm_num
  have ht : p x-p t ≠ 0 := by rw [← norm_pos_iff,xt]; norm_num
  have e : (spoke p x y t : Real.Angle) = ((gap p x y t - π : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub,gap_coe,spoke,turn,← neg_sub (p x),
      Complex.arg_div_coe_angle ht (neg_ne_zero.mpr hn),Complex.arg_neg_coe_angle hn]
    unfold ray
    abel
  have l : -π < spoke p x y t ∧ spoke p x y t ≤ π :=
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have r : -π < gap p x y t - π ∧ gap p x y t - π ≤ π := by
    constructor <;> linarith [gap_bounds p x y t]
  have h := congrArg Real.Angle.toReal e
  rwa [Real.Angle.toReal_coe_eq_self_iff.mpr l,Real.Angle.toReal_coe_eq_self_iff.mpr r] at h

lemma gap_inj (sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖)
    (xz : ‖p x-p z‖ = 1) (xt : ‖p x-p t‖ = 1)
    (e : gap p x y z = gap p x y t) : z = t := by
  have a : (p x - p z).arg = (p x - p t).arg := by
    have H := congrArg (fun r : ℝ => (r : Real.Angle)) e
    simp only [gap_coe,sub_left_inj,ray] at H
    simpa using congrArg Real.Angle.toReal H
  have he : p x-p z = p x-p t := by
    apply Complex.ext
    · rw [← Complex.norm_mul_cos_arg (p x-p z),← Complex.norm_mul_cos_arg (p x-p t),xz,xt,a]
    · rw [← Complex.norm_mul_sin_arg (p x-p z),← Complex.norm_mul_sin_arg (p x-p t),xz,xt,a]
  by_contra hn
  have h := sep z t hn
  simp [sub_right_inj.mp he] at h
  linarith
lemma gap_add (p : X → ℂ) (x y z t : X) (h : gap p x y z < gap p x y t) :
    gap p x z t = gap p x y t - gap p x y z := by
  apply near_uniq (gap_bounds _ _ _ _)
  · constructor <;> linarith [gap_bounds p x y t,gap_bounds p x y z]
  simp only [Real.Angle.coe_sub,gap_coe]
  abel

lemma gap_swap (p : X → ℂ) (x y z : X) (h : gap p x y z < 2*π) :
    gap p x z y = 2*π - gap p x y z := by
  simpa only [gap,ContactTurns.self] using
    gap_add p x y z y (by simpa only [gap,ContactTurns.self] using h)

lemma gap_spoke_step [DecidableEq X] (sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖)
    (xy : ‖p x-p y‖ = 1) (xz : ‖p x-p z‖ = 1) (xt : ‖p x-p t‖ = 1)
    (h : gap p x y z ≤ gap p x y t) :
    spoke p x y t - spoke p x z t =
      gap p x y z - 2*π*(if z = t then 1 else 0) := by
  rw [spoke_gap xy xt,spoke_gap xz xt]
  by_cases e : z = t
  · subst t
    rw [if_pos rfl,show gap p x z z = 2*π from ContactTurns.self _ _]
    ring
  rw [if_neg e,gap_add p _ _ _ _ (lt_of_le_of_ne h (fun H => e (gap_inj sep xz xt H)))]
  ring
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

def Next (p : X → ℂ) (r : X → X → Prop) (x y z : X) :=
  r x y ∧ r x z ∧ ∀ t, r x t → gap p x y z ≤ gap p x y t

structure Draw (p : X → ℂ) (r : X → X → Prop) : Prop where
  sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖
  rev : ∀ i j, r i j → r j i
  unit : ∀ i j, r i j → ‖p i - p j‖ = 1

lemma Next.shift [DecidableEq X] (G : Draw p r) (N : Next p r x y z) (st : r s t) :
    score p x y s t - score p x z s t =
      ((if s = x then gap p x y z else 0) - (if t = x then gap p x y z else 0)) -
        2*π*signal x z s t := by
  have ne := unit_ne (G.unit _ _ st)
  by_cases xs : x = s
  · subst s
    have H := gap_spoke_step G.sep (G.unit _ _ N.1) (G.unit _ _ N.2.1) (G.unit _ _ st) (N.2.2 _ st)
    simpa [signal,score,ne.symm,ne] using H
  by_cases xt : x = t
  · subst t
    have e := G.rev _ _ st
    have H := gap_spoke_step G.sep (G.unit _ _ N.1) (G.unit _ _ N.2.1) (G.unit _ _ e) (N.2.2 _ e)
    simp [score,signal,ne.symm,ne]
    simp [mul_ite] at H
    linarith
  simp [signal,score,xs,xt,Ne.symm xs,Ne.symm xt]

/-- The two darts bounding a corner have equal scores modulo gradients. -/
lemma Next.coherent [DecidableEq X] (G : Draw p r) (N : Next p r x y z) :
    ∃ f : X → ℝ, ∀ s t, r s t → score p x y s t - score p z x s t = f s - f t := by
  refine ⟨fun s => watch p s x z + if s = x then gap p x y z else 0,?_⟩
  intro s t st
  linarith only [N.shift G st,score_gap G.sep (G.unit _ _ N.2.1) (G.unit _ _ st)]

lemma spoke_side {A : ℂ} (ex : Exposed p x A)
    (hy : x ≠ y) (ht : x ≠ t) (le : side p x A t ≤ side p x A y) :
    spoke p x y t = side p x A t - (side p x A y - π) := by
  have hn := (ex _ hy).right
  have hn' := (ex _ ht).right
  have E : (spoke p x y t : Real.Angle) =
      ((side p x A t - (side p x A y - π) : ℝ) : Real.Angle) := by
    rw [show side p x A t - (side p x A y - π) = (side p x A t - side p x A y) + π by ring,
      side_diff ex hy ht,Real.Angle.coe_add,spoke,turn,turn,← neg_sub (p x),
      Complex.arg_div_coe_angle hn' (neg_ne_zero.mpr hn),Complex.arg_neg_coe_angle hn,
      Complex.arg_div_coe_angle hn' hn]
    rw [sub_add_eq_sub_sub, sub_eq_add_neg _ (π : Real.Angle),Real.Angle.neg_coe_pi]
  have h1 : |side p x A y| < π / 2 := (ex y hy).bound
  have h2 : |side p x A t| < π / 2 := (ex t ht).bound
  have l : -π < spoke p x y t ∧ spoke p x y t ≤ π :=
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have r : -π < side p x A t - (side p x A y - π) ∧ side p x A t - (side p x A y - π) ≤ π := by
    constructor <;> linarith [pi_pos,(abs_lt.mp h1).2,(abs_lt.mp h2).1]
  have h := congrArg Real.Angle.toReal E
  rwa [Real.Angle.toReal_coe_eq_self_iff.mpr l,Real.Angle.toReal_coe_eq_self_iff.mpr r] at h

lemma outer_score [DecidableEq X] (G : Draw p r) {A : ℂ} (ex : Exposed p x A)
    (xy : r x y) (le : ∀ t, r x t → side p x A t ≤ side p x A y) :
    ∃ f : X → ℝ, ∀ s t, r s t → score p x y s t = f s - f t := by
  refine ⟨fun s => -(if x = s then side p x A y - π else side p x A s),?_⟩
  intro s t st
  have hn := unit_ne (G.unit _ _ xy)
  have ne := unit_ne (G.unit _ _ st)
  by_cases xs : x = s
  · subst s; simp [score,ne,spoke_side ex hn ne (le _ st)]; ring
  by_cases xt : x = t
  · subst t; simp [score,ne.symm,spoke_side ex hn ne.symm (le _ (G.rev _ _ st))]; ring
  simp only [score,if_neg xs,if_neg xt,neg_sub_neg]
  exact (across ex xs xt).symm
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)}

def touch (D : Finset (X × X)) (x y : X) := (x,y) ∈ D

structure Half (D E : Finset (X × X)) : Prop where
  mem : ∀ {i j}, (i,j) ∈ D ↔ (i,j) ∈ E ∨ (j,i) ∈ E
  once : ∀ {i j}, (i,j) ∈ E → (j,i) ∉ E

def grad (E : Finset (X × X)) : (X → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f e := f e.val.1 - f e.val.2
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [mul_sub]

/-- Work modulo gradients so that no topological face theory is needed. -/
abbrev Co (E : Finset (X × X)) := (E → ℝ) ⧸ (grad E).range

lemma q_grad (E : Finset (X × X)) (f : X → ℝ) :
    (grad E).range.mkQ (grad E f) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ]
  exact ⟨f,rfl⟩

lemma Half.plus (H : Half D E) (e : E) : (e.val.1,e.val.2) ∈ D := H.mem.mpr (Or.inl e.property)
lemma Half.minus (H : Half D E) (e : E) : (e.val.2,e.val.1) ∈ D := H.mem.mpr (Or.inr e.property)

lemma gradient_count [Fintype X] [Nonempty X] (E : Finset (X × X)) :
    E.card + 1 ≤ Module.finrank ℝ (Co E) + Fintype.card X := by
  have h1 := (grad E).finrank_range_add_finrank_ker
  have h2 := (grad E).range.finrank_quotient_add_finrank
  have nt : Nontrivial (grad E).ker := by
    refine ⟨⟨⟨fun _ => 1,LinearMap.mem_ker.mpr (by ext; simp [grad])⟩,0,?_⟩⟩
    intro he
    obtain ⟨x⟩ := ‹Nonempty X›
    exact one_ne_zero (show (1:ℝ) = 0 from congrFun (congrArg Subtype.val he) x)
  have h3 := Module.finrank_pos (R := ℝ) (M := (grad E).ker)
  simp only [Module.finrank_pi,Fintype.card_coe] at h1 h2
  unfold Co
  omega

variable [DecidableEq X]

def mark (p : X → ℂ) (E : Finset (X × X)) (d : X × X) : Co E :=
  (grad E).range.mkQ (fun e => score p d.1 d.2 e.val.1 e.val.2)

lemma mark_next (G : Draw p (touch D)) (H : Half D E) (N : Next p (touch D) x y z) :
    mark p E (x,y) = mark p E (z,x) := by
  obtain ⟨f,h⟩ := N.coherent G
  rw [← sub_eq_zero,mark,mark,← map_sub]
  convert q_grad E f using 2
  exact funext fun e => h _ _ (H.mem.mpr (Or.inl e.property))

lemma mark_outer (G : Draw p (touch D)) (H : Half D E) {A : ℂ} (ex : Exposed p x A)
    (xy : touch D x y) (le : ∀ t, touch D x t → side p x A t ≤ side p x A y) :
    mark p E (x,y) = 0 := by
  obtain ⟨f,h⟩ := outer_score G ex xy le
  unfold mark
  convert q_grad E f using 2
  exact funext fun e => h _ _ (H.mem.mpr (Or.inl e.property))

lemma mark_pair (G : Draw p (touch D)) (H : Half D E) (e : E) :
    mark p E (e.val.1,e.val.2) - mark p E (e.val.2,e.val.1) =
      (2*π) • (grad E).range.mkQ (Pi.single e 1) := by
  let f (s) := watch p s e.val.1 e.val.2
  have he (k : E) : signal e.val.1 e.val.2 k.val.1 k.val.2 = (Pi.single e 1 : E → ℝ) k := by
    have hh : ¬(e.val.1 = k.val.2 ∧ e.val.2 = k.val.1) := by
      rintro ⟨a,b⟩
      exact H.once e.property (by rw [a,b]; exact k.property)
    have h : (e.val.1 = k.val.1 ∧ e.val.2 = k.val.2) ↔ k = e :=
      ⟨fun a => Subtype.ext (Prod.ext a.1.symm a.2.symm),by rintro rfl; exact ⟨rfl,rfl⟩⟩
    simp [signal,hh,h,Pi.single_apply]
  rw [mark,mark,← map_sub,← map_smul,← zero_add ((grad E).range.mkQ ((2*π) • Pi.single e 1)),
    ← q_grad E f,← map_add]
  congr 1
  funext k
  have hw := score_gap G.sep (G.unit _ _ (H.plus e)) (G.unit _ _ (H.plus k))
  rw [he] at hw
  exact hw

/-- The differences across edges span the whole quotient. -/
lemma mark_generate (G : Draw p (touch D)) (H : Half D E) (T : Submodule ℝ (Co E))
    (h : ∀ d ∈ D, mark p E d ∈ T) : T = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro u
  obtain ⟨f,rfl⟩ := (grad E).range.mkQ_surjective u
  rw [← (Pi.basisFun ℝ E).sum_repr f,map_sum]
  apply T.sum_mem
  intro e _
  rw [map_smul,Pi.basisFun_apply]
  apply T.smul_mem
  have hh := T.sub_mem (h _ (H.plus e)) (h _ (H.minus e))
  rw [mark_pair G H] at hh
  have hm := T.smul_mem (2*π)⁻¹ hh
  rwa [inv_smul_smul₀ (by positivity : 2*π ≠ 0)] at hm

lemma generator_count [Fintype X] [Nonempty X] (G : Draw p (touch D)) (H : Half D E)
    (F : Finset (Co E)) (h : ∀ d ∈ D, mark p E d ≠ 0 → mark p E d ∈ F) :
    E.card + 1 ≤ F.card + Fintype.card X := by
  have ht := mark_generate G H (Submodule.span ℝ (F : Set (Co E))) (by
    intro d hd
    by_cases hz : mark p E d = 0
    · rw [hz]; exact Submodule.zero_mem _
    exact Submodule.subset_span (h d hd hz))
  have hs : Module.finrank ℝ (Submodule.span ℝ (F : Set (Co E))) ≤ F.card :=
    finrank_span_finset_le_card F
  rw [ht,finrank_top] at hs
  exact (gradient_count E).trans (Nat.add_le_add_right hs _)
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

def neighbors [DecidableEq X] (D : Finset (X × X)) (x : X) := D.filter (fun d => d.1 = x)

structure Frame [DecidableEq X] (p : X → ℂ) (D : Finset (X × X)) (T : Finset X) : Prop extends Draw p (touch D) where
  free : ∀ i j k, touch D i j → touch D i k → ‖p j - p k‖ ≠ 1
  two : ∀ i, 2 ≤ (neighbors D i).card
  three : ∀ i, i ∉ T → 3 ≤ (neighbors D i).card
  outer : ∀ i ∈ T, ∃ A, Exposed p i A

def Steps (p : X → ℂ) (D : Finset (X × X)) (g : X → X → X) : Prop :=
  ∀ x y, touch D x y → Next p (touch D) x y (g x y)

def walk (g : X → X → X) (d : X × X) := (g d.1 d.2,d.1)

lemma neighbor_mem [DecidableEq X] (D : Finset (X × X)) (x y : X) :
    (x,y) ∈ neighbors D x ↔ touch D x y := by simp [neighbors,touch]

lemma steps_exist [DecidableEq X] (p : X → ℂ) (D : Finset (X × X)) : ∃ g, Steps p D g := by
  have hh (x y) : ∃ z, touch D x y → Next p (touch D) x y z := by
    by_cases h : touch D x y
    · obtain ⟨⟨a,b⟩,he,hb⟩ := (neighbors D x).exists_min_image (fun d => gap p x y d.2)
        ⟨(x,y),(neighbor_mem _ _ _).mpr h⟩
      obtain ⟨hd,hx⟩ := mem_filter.mp he
      change a = x at hx; subst a
      exact ⟨b,fun _ => ⟨h,hd,fun t ht => hb (x,t) ((neighbor_mem _ _ _).mpr ht)⟩⟩
    exact ⟨x,fun e => (h e).elim⟩
  choose g hg using hh
  exact ⟨g,hg⟩

lemma Steps.mem (W : Steps p D g) (G : Draw p (touch D))
    {d} (hd : d ∈ D) : walk g d ∈ D := G.rev _ _ (W _ _ hd).2.1

lemma Steps.change [DecidableEq X] (W : Steps p D g) (G : Frame p D T) (xy : touch D x y) :
    g x y ≠ y := by
  have h := W x y xy
  intro e
  have small : neighbors D x ⊆ {(x,y)} := by
    rintro ⟨s,t⟩ hd
    obtain ⟨ht,hx⟩ := mem_filter.mp hd
    change s = x at hx; subst s
    have le := h.2.2 t ht
    rw [e] at le
    have eq := gap_inj G.sep (G.unit _ _ xy) (G.unit _ _ ht)
      (le_antisymm le (by rw [show gap p x y y = 2*π from ContactTurns.self _ _];exact (gap_bounds _ _ _ _).2))
    simp [eq]
  have lt := (G.two x).trans (card_le_card small)
  simp at lt

lemma Steps.four [DecidableEq X] (W : Steps p D g) (G : Frame p D T)
    {d : X × X} (hd : d ∈ D) :
    d.1 ≠ (walk g d).1 ∧ d.1 ≠ (walk g (walk g d)).1 ∧
      d.1 ≠ (walk g (walk g (walk g d))).1 := by
  rcases d with ⟨x,y⟩
  have h1 := (W _ _ hd).2.1
  have h2 := (W _ _ (G.rev _ _ h1)).2.1
  have h3 := (W _ _ (G.rev _ _ h2)).2.1
  refine ⟨unit_ne (G.unit _ _ h1),(W.change G (G.rev _ _ h1)).symm,?_⟩
  change x ≠ g (g (g x y) x) (g x y)
  intro e
  apply G.free _ _ _ (G.rev _ _ h1) h2
  exact (congrArg (fun z => ‖p z - p (g (g x y) x)‖) e).trans (G.unit _ _ (G.rev _ _ h3))
variable [DecidableEq X]

lemma four_darts (W : Steps p D g) (G : Frame p D T) {d : X × X} (hd : d ∈ D) :
    ({d,walk g d,walk g (walk g d),walk g (walk g (walk g d))} : Finset _).card = 4 := by
  obtain ⟨a,b,c⟩ := W.four G hd
  have h := W.mem G.toDraw hd
  obtain ⟨e,f,_⟩ := W.four G h
  have k := W.mem G.toDraw h
  have j := (W.four G k).1
  have ne {i k : X × X} (n : i.1 ≠ k.1) : i ≠ k := fun he => n (congrArg Prod.fst he)
  simp [ne a,ne b,ne c,ne e,ne f,ne j]

lemma outside (G : Frame p D T) (H : Half D E) (x) (hx : x ∈ T) :
    ∃ y, (x,y) ∈ D ∧ mark p E (x,y) = 0 := by
  obtain ⟨A,hA⟩ := G.outer x hx
  have ne : (neighbors D x).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (G.two x))
  obtain ⟨⟨a,b⟩,hab,hb⟩ := (neighbors D x).exists_max_image (fun d => side p x A d.2) ne
  obtain ⟨e,rfl⟩ := mem_filter.mp hab
  exact ⟨b,e,mark_outer G.toDraw H hA e fun t ht => hb (a,t) ((neighbor_mem D _ _).mpr ht)⟩
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

variable [DecidableEq X]
open Classical

def fiber (p : X → ℂ) (D E : Finset (X × X)) (c : Co E) :=
  D.filter fun d => mark p E d = c

def colors (p : X → ℂ) (D E : Finset (X × X)) := (D.image (mark p E)).erase 0

def quad (g : X → X → X) (d : X × X) :=
  ({d,walk g d,walk g (walk g d),walk g (walk g (walk g d))} : Finset _)

@[simp] lemma mem_fiber {c : Co E} {d : X × X} :
    d ∈ fiber p D E c ↔ d ∈ D ∧ mark p E d = c := mem_filter

lemma Half.card (H : Half D E) : D.card = 2*E.card := by
  have he : D = E ∪ E.image Prod.swap := by
    ext ⟨x,y⟩
    rw [H.mem,mem_union,mem_image]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr ⟨(y,x),h,rfl⟩
    rintro (h|⟨⟨i,j⟩,h,e⟩)
    · exact Or.inl h
    · change (j,i) = (x,y) at e; cases e; exact Or.inr h
  have hd : Disjoint E (E.image Prod.swap) := by
    rw [disjoint_left]
    rintro d hd he'
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp he'
    exact H.once h hd
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,two_mul]

lemma quad_in (W : Steps p D g) (G : Draw p (touch D)) (H : Half D E)
    {c : Co E} {d} (hd : d ∈ fiber p D E c) : quad g d ⊆ fiber p D E c := by
  have step {t} (ht : t ∈ fiber p D E c) : walk g t ∈ fiber p D E c := by
    obtain ⟨ht1,ht2⟩ := mem_fiber.mp ht
    exact mem_fiber.mpr ⟨W.mem G ht1,(mark_next G H (W _ _ ht1)).symm.trans ht2⟩
  simp only [quad,insert_subset_iff,singleton_subset_iff]
  exact ⟨hd,step hd,step (step hd),step (step (step hd))⟩

lemma cover (G : Frame p D T) (H : Half D E) :
    T ⊆ (fiber p D E 0).image Prod.fst := by
  intro i hi
  obtain ⟨j,hj,h⟩ := outside G H i hi
  exact mem_image.mpr ⟨(i,j),mem_fiber.mpr ⟨hj,h⟩,rfl⟩
structure Tight (p : X → ℂ) (D E : Finset (X × X)) (T : Finset X) : Prop where
  outer : (fiber p D E 0).card = T.card
  inside : ∀ c ∈ colors p D E, (fiber p D E c).card = 4
  size : D.card = T.card + 4*(colors p D E).card

lemma faces_count (p : X → ℂ) (D E : Finset (X × X)) :
    D.card = (fiber p D E 0).card + ∑ c ∈ colors p D E, (fiber p D E c).card := by
  have hh : Set.MapsTo (mark p E) D (insert 0 (colors p D E) : Finset _) := by
    intro d hd
    by_cases h : mark p E d = 0
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,mem_image_of_mem _ hd⟩))
  rw [card_eq_sum_card_fiberwise hh,sum_insert (by simp [colors])]
  rfl

lemma four_le (G : Frame p D T) (H : Half D E) (W : Steps p D g)
    (c) (hc : c ∈ colors p D E) : 4 ≤ (fiber p D E c).card := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_erase.mp hc).2
  rw [← four_darts W G hd]
  exact card_le_card (quad_in W G.toDraw H (mem_fiber.mpr ⟨hd,rfl⟩))

/-- Counting four distinct darts per nonzero label and one zero dart at
each exposed terminal leaves only the quadrangular equality case. -/
lemma tight_of_dense [Fintype X] [Nonempty X] (G : Frame p D T) (H : Half D E)
    (dense : 4 * Fintype.card X ≤ D.card + T.card + 4) :
    Tight p D E T ∧ D.card + T.card + 4 = 4 * Fintype.card X := by
  obtain ⟨g,W⟩ := steps_exist p D
  have cor := generator_count G.toDraw H (colors p D E)
    (fun d hd hn => mem_erase.mpr ⟨hn,mem_image_of_mem _ hd⟩)
  have hc := H.card
  have ho : T.card ≤ (fiber p D E 0).card := (card_le_card (cover G H)).trans card_image_le
  have ht := faces_count p D E
  have hi := four_le G H W
  have hh : (∑ _c ∈ colors p D E, 4 : ℕ) ≤ ∑ c ∈ colors p D E, (fiber p D E c).card :=
    sum_le_sum hi
  have hs : (∑ _c ∈ colors p D E, 4 : ℕ) = 4*(colors p D E).card := by
    simp [mul_comm]
  refine ⟨⟨by omega,?_,by omega⟩,by omega⟩
  have he := (sum_eq_sum_iff_of_le hi).mp (by omega)
  exact fun c hc => (he c hc).symm
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

variable [DecidableEq X]
open Classical
lemma Tight.starts (K : Tight p D E T) (G : Frame p D T) (H : Half D E) :
    (fiber p D E 0).image Prod.fst = T ∧ Set.InjOn Prod.fst (↑(fiber p D E 0) : Set (X × X)) := by
  have he := eq_of_subset_of_card_le (cover G H) ((card_image_le).trans K.outer.le)
  exact ⟨he.symm,card_image_iff.mp (by rw [← he,K.outer])⟩

lemma Tight.out_origin (K : Tight p D E T) (G : Frame p D T) (H : Half D E)
    {d} (hd : d ∈ fiber p D E 0) : d.1 ∈ T := by
  rw [← (K.starts G H).1]
  exact mem_image_of_mem _ hd

lemma walk_fiber (W : Steps p D g) (G : Draw p (touch D)) (H : Half D E)
    {c : Co E} {d} (hd : d ∈ fiber p D E c) : walk g d ∈ fiber p D E c := by
  obtain ⟨h,hc⟩ := mem_fiber.mp hd
  exact mem_fiber.mpr ⟨W.mem G h,(mark_next G H (W _ _ h)).symm.trans hc⟩

lemma Tight.quads (K : Tight p D E T) (G : Frame p D T) (H : Half D E)
    (W : Steps p D g) {d} (hd : d ∈ D) (hn : mark p E d ≠ 0) :
    quad g d = fiber p D E (mark p E d) := by
  apply eq_of_subset_of_card_le (quad_in W G.toDraw H (mem_fiber.mpr ⟨hd,rfl⟩))
  exact le_of_eq ((K.inside _ (mem_erase.mpr ⟨hn,mem_image_of_mem _ hd⟩)).trans
    (four_darts W G hd).symm)

lemma Tight.return_four (K : Tight p D E T) (G : Frame p D T) (H : Half D E)
    (W : Steps p D g) {d} (hd : d ∈ D) (hn : mark p E d ≠ 0) :
    walk g (walk g (walk g (walk g d))) = d := by
  have h := walk_fiber W G.toDraw H (c := mark p E d) (d := d) (mem_fiber.mpr ⟨hd,rfl⟩)
  have f := walk_fiber W G.toDraw H h
  have k := walk_fiber W G.toDraw H f
  have l := walk_fiber W G.toDraw H k
  rw [← K.quads G H W hd hn] at l
  simp only [quad,mem_insert,mem_singleton] at l
  rcases l with h'|h'|h'|h'
  · exact h'
  · exact ((W.four G (mem_fiber.mp h).1).2.2 (congrArg Prod.fst h'.symm)).elim
  · exact ((W.four G (mem_fiber.mp f).1).2.1 (congrArg Prod.fst h'.symm)).elim
  · exact ((W.four G (mem_fiber.mp k).1).1 (congrArg Prod.fst h'.symm)).elim
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

def dot (u v : ℂ) := u.re * v.re + u.im * v.im

lemma cos_between {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cos (v.arg - u.arg) = dot u v := by
  rw [Real.cos_sub,dot,← Complex.norm_mul_cos_arg u,← Complex.norm_mul_cos_arg v,
    ← Complex.norm_mul_sin_arg u,← Complex.norm_mul_sin_arg v,hu,hv]
  ring

lemma gap_dot (xy : ‖p x-p y‖ = 1) (xz : ‖p x-p z‖ = 1) :
    cos (gap p x y z) = dot (p x-p y) (p x-p z) := by
  have E := congrArg Real.Angle.cos (gap_coe p x y z)
  rw [Real.Angle.cos_coe,← Real.Angle.coe_sub,Real.Angle.cos_coe] at E
  exact E.trans (cos_between xy xz)

lemma small_arc {a : ℝ} (ha : 0 < a) (hb : a ≤ 2*π) (h : cos a < 1 / 2) :
    π/3 < a ∧ a < 5*π/3 := by
  have hh (t) (ht : 0 ≤ t) (e : cos t < 1 / 2) : π/3 < t := by
    by_contra! h
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi ht (show π/3 ≤ π by linarith [pi_pos]) h,
      Real.cos_pi_div_three]
  exact ⟨hh a ha.le h,by linarith [hh (2*π-a) (by linarith) (by rwa [Real.cos_two_pi_sub])]⟩

lemma large_arc {a : ℝ} (h : -(1 / 2) < cos a) :
    a < 2*π/3 ∨ 4*π/3 < a := by
  have hh (t) (ht : t ≤ π) (e : -(1 / 2) < cos t) : t < 2*π/3 := by
    by_contra! h
    have H := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ht h
    rw [show 2*π/3 = π - π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three] at H
    linarith
  rcases le_total a π with ha|ha
  · exact Or.inl (hh a ha h)
  exact Or.inr (by linarith [hh (2*π-a) (by linarith) (by rwa [Real.cos_two_pi_sub])])

lemma sub_sq (u v : ℂ) : ‖u-v‖^2 = ‖u‖^2 + ‖v‖^2 - 2*dot u v := by
  simp only [Complex.sq_norm,Complex.normSq_apply,dot,Complex.sub_re,Complex.sub_im]
  ring

lemma add_sq (u v : ℂ) : ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 + 2*dot u v := by
  simp only [Complex.sq_norm,Complex.normSq_apply,dot,Complex.add_re,Complex.add_im]
  ring

lemma Frame.wide [DecidableEq X] (G : Frame p D T) (xy : touch D x y) (xz : touch D x z)
    (ne : y ≠ z) : π/3 < gap p x y z ∧ gap p x y z < 5*π/3 := by
  apply small_arc (gap_bounds _ _ _ _).1 (gap_bounds _ _ _ _).2
  rw [gap_dot (G.unit _ _ xy) (G.unit _ _ xz)]
  have he := sub_sq (p x-p y) (p x-p z)
  rw [G.unit _ _ xy,G.unit _ _ xz,sub_sub_sub_cancel_left,norm_sub_rev] at he
  have hl := lt_of_le_of_ne (G.sep _ _ ne) (G.free _ _ _ xy xz).symm
  nlinarith
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

lemma circle_sum {J : Type} [Fintype J] [Nonempty J] {θ : J → ℝ} {τ : Equiv.Perm J}
    (h : OrderCircle θ) (H : Follows θ τ) : ∑ i, rot θ i (τ i) = 2*π := by
  classical
  obtain ⟨b,_,hb⟩ := univ.exists_max_image θ univ_nonempty
  have he (i) : rot θ i (τ i) = (θ (τ i) - θ i) + if i = b then 2*π else 0 := by
    by_cases e : i = b
    · subst i
      rw [rot,turnBy,if_neg (hb _ (mem_univ _)).not_gt,if_pos rfl]
    have hi : θ i < θ b := lt_of_le_of_ne (hb _ (mem_univ _)) (h.inj.ne e)
    simp [rot,turnBy,(H.forward h hi).1,e]
  simp only [he,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp τ θ,sub_self,zero_add]
  simp

def sector (p : X → ℂ) (g : X → X → X) (d : X × X) :=
  gap p d.1 d.2 (g d.1 d.2)
def inc (p : X → ℂ) (g : X → X → X) (d : X × X) := sector p g d - π

variable [DecidableEq X]

lemma Steps.sum (W : Steps p D g) (G : Frame p D T) (x : X) :
    ∑ d ∈ neighbors D x, sector p g d = 2*π := by
  let J := ↥(neighbors D x)
  let v (i : J) := i.val.2
  have src (i : J) : i.val.1 = x := (mem_filter.mp i.property).2
  have edge (i : J) : touch D x (v i) := by
    rw [← src i]; exact (mem_filter.mp i.property).1
  have inj : Function.Injective v := fun i j he =>
    Subtype.ext (Prod.ext ((src i).trans (src j).symm) he)
  let θ (i : J) := ray p x (v i)
  have ord : OrderCircle θ := by
    constructor
    · intro i j h
      apply inj
      refine gap_inj (y := v i) G.sep (G.unit _ _ (edge i)) (G.unit _ _ (edge j)) ?_
      change turnBy (θ i) (θ i) = turnBy (θ i) (θ j)
      rw [h]
    · intro i j
      unfold θ ray
      linarith [Complex.arg_le_pi (p x - p (v i)),Complex.neg_pi_lt_arg (p x - p (v j))]
  obtain ⟨τ,H⟩ := successor_exists ord
  have eq (i : J) : g x (v i) = v (τ i) := by
    have N := W x (v i) (edge i)
    let k : J := ⟨(x,g x (v i)),(neighbor_mem _ _ _).mpr N.2.1⟩
    exact gap_inj (y := v i) G.sep (G.unit _ _ N.2.1) (G.unit _ _ (edge (τ i)))
      (le_antisymm (N.2.2 _ (edge (τ i))) (H i k))
  have : Nonempty J := (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (G.two x))).to_subtype
  rw [← Finset.sum_attach]
  refine Eq.trans ?_ (circle_sum ord H)
  exact sum_congr rfl fun i _ => by
    rw [sector,src i]
    change gap p x (v i) (g x (v i)) = _
    rw [eq]; rfl

lemma Steps.one (W : Steps p D g) (G : Frame p D T) {d} (hd : d ∈ D) :
    π/3 < sector p g d ∧ sector p g d < 5*π/3 :=
  G.wide hd (W _ _ hd).2.1 (W.change G hd).symm

lemma Steps.inj (W : Steps p D g) (G : Frame p D T) : Set.InjOn (walk g) (↑D : Set (X × X)) := by
  rintro ⟨x,y⟩ hy ⟨a,z⟩ hz eq
  have ax : x = a := congrArg Prod.snd eq
  subst a
  have h : g x y = g x z := congrArg Prod.fst eq
  by_contra hn
  have ne : y ≠ z := fun e => hn (by rw [e])
  have e := (W _ _ hy).2.1
  have e' := (W _ _ hz).2.1
  have t : gap p x y (g x y) < gap p x y z := by
    apply lt_of_le_of_ne ((W _ _ hy).2.2 z hz)
    intro ee
    exact W.change G hz (h.symm.trans (gap_inj G.sep (G.unit _ _ e) (G.unit _ _ hz) ee))
  have s := (W _ _ hz).2.2 y hy
  rw [← h] at s
  have k := gap_add p _ _ _ _ t
  have ke : gap p x (g x y) z < 2*π := by
    linarith [(gap_bounds p x y z).2,(gap_bounds p x y (g x y)).1]
  rw [gap_swap p x (g x y) z ke,gap_swap p x y z (by linarith [(G.wide hy hz ne).2,pi_pos])] at s
  linarith [(gap_bounds p x y (g x y)).1]
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

def vec (p : X → ℂ) (d : X × X) := p d.1 - p d.2

/-- A closed unit quadrilateral with no backtracking is a parallelogram. -/
lemma unit_four {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) (eq : a+b+c+d = 0) (ab : a+b ≠ 0) (bc : b+c ≠ 0) : c = -a := by
  have inv (z : ℂ) (h : ‖z‖ = 1) : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  have es := congrArg star eq
  simp only [star_add,star_zero] at es
  have h : b*c*d + a*c*d + a*b*d + a*b*c = 0 := by
    linear_combination a*b*c*d * es - b*c*d * inv a ha - a*c*d * inv b hb -
      a*b*d * inv c hc - a*b*c * inv d hd
  have prod : (a+b)*(b+c)*(a+c) = 0 := by
    linear_combination (b*c+a*c+a*b)*eq-h
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero ab bc))

lemma not_back [DecidableEq X] (W : Steps p D g) (G : Frame p D T) {d} (hd : d ∈ D) :
    vec p d + vec p (walk g d) ≠ 0 := by
  rcases d with ⟨x,y⟩
  change p x - p y + (p (g x y)-p x) ≠ 0
  rw [add_comm,sub_add_sub_cancel,← norm_pos_iff]
  exact lt_of_lt_of_le zero_lt_one (G.sep _ _ (W.change G hd))

lemma rhombus [DecidableEq X] (W : Steps p D g) (G : Frame p D T)
    {d} (hd : d ∈ D) (hc : walk g (walk g (walk g (walk g d))) = d) :
    vec p (walk g (walk g d)) = -vec p d := by
  have h := W.mem G.toDraw hd
  have e := W.mem G.toDraw h
  have f := W.mem G.toDraw e
  apply unit_four (G.unit _ _ hd) (G.unit _ _ h) (G.unit _ _ e) (G.unit _ _ f)
    _ (not_back W G hd) (not_back W G h)
  have he : (walk g (walk g (walk g d))).1 = d.2 := congrArg Prod.snd hc
  change (p d.1-p d.2) + (p (walk g d).1-p d.1) +
    (p (walk g (walk g d)).1-p (walk g d).1) +
    (p (walk g (walk g (walk g d))).1-p (walk g (walk g d)).1) = 0
  rw [he]; abel
lemma diagonal [DecidableEq X] (W : Steps p D g) (G : Frame p D T)
    {d} (hd : d ∈ D) (hc : walk g (walk g (walk g (walk g d))) = d) :
    1 < ‖vec p d - vec p (walk g d)‖ := by
  have hh := rhombus W G hd hc
  change p (walk g (walk g d)).1 - p (walk g d).1 = -vec p d at hh
  have eq : vec p d - vec p (walk g d) = p d.1 - p (walk g (walk g d)).1 := by
    change vec p d - (p (walk g d).1 - p d.1) = _
    rw [show vec p d = -(p (walk g (walk g d)).1 - p (walk g d).1) by rw [hh,neg_neg]]
    abel
  rw [eq]
  have h1 := G.rev _ _ (W _ _ hd).2.1
  have h2 := (W _ _ h1).2.1
  exact lt_of_le_of_ne (G.sep _ _ (W.four G hd).2.1) (G.free _ _ _ h1 h2).symm

lemma narrow_corner [DecidableEq X] (W : Steps p D g) (G : Frame p D T)
    {d} (hd : d ∈ D) (hc : walk g (walk g (walk g (walk g d))) = d) :
    gap p d.1 d.2 (g d.1 d.2) < 2*π/3 ∨ 4*π/3 < gap p d.1 d.2 (g d.1 d.2) := by
  have h := diagonal W G hd hc
  let z := g d.1 d.2
  have hz : ‖p d.1 - p z‖ = 1 := G.unit _ _ (W _ _ hd).2.1
  have hy : ‖p d.1 - p d.2‖ = 1 := G.unit _ _ hd
  apply large_arc
  rw [gap_dot hy hz]
  change 1 < ‖(p d.1 - p d.2) - (p z - p d.1)‖ at h
  rw [← neg_sub (p d.1) (p z),sub_neg_eq_add] at h
  have he := add_sq (p d.1 - p d.2) (p d.1-p z)
  rw [hy,hz] at he
  nlinarith
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

variable [DecidableEq X]
open Classical
lemma out_gap (K : Tight p D E T) (G : Frame p D T) (H : Half D E) (W : Steps p D g)
    {d} (hd : d ∈ fiber p D E 0) : π < sector p g d := by
  rcases d with ⟨x,y⟩
  have hx := K.out_origin G H hd
  obtain ⟨A,hA⟩ := G.outer _ hx
  have hxy := (mem_fiber.mp hd).1
  have ne : (neighbors D x).Nonempty := ⟨(x,y),(neighbor_mem _ _ _).mpr hxy⟩
  obtain ⟨⟨a,b⟩,hab,hb⟩ := (neighbors D x).exists_max_image (fun d => side p x A d.2) ne
  obtain ⟨e,he⟩ := mem_filter.mp hab
  change a = x at he; subst a
  have le : ∀ t, touch D x t → side p x A t ≤ side p x A b :=
    fun t ht => hb (x,t) ((neighbor_mem D _ _).mpr ht)
  have he := mark_outer G.toDraw H hA e le
  have eq := (K.starts G H).2 hd (mem_fiber.mpr ⟨e,he⟩) rfl
  have ey : y = b := congrArg Prod.snd eq
  subst b
  have hy := G.unit _ _ hxy
  have hq := (W _ _ hxy).2.1
  have hz := G.unit _ _ hq
  have hh := spoke_side hA (unit_ne hy) (unit_ne hz) (le _ hq)
  rw [spoke_gap hy hz] at hh
  have h1 : |side p x A y| < π / 2 := (hA y (unit_ne hy)).bound
  have h2 : |side p x A (g x y)| < π / 2 := (hA _ (unit_ne hz)).bound
  change π < gap p x y (g x y)
  linarith [(abs_lt.mp h1).2,(abs_lt.mp h2).1]

lemma sector_card (G : Frame p D T) (W : Steps p D g) {d} (hd : d ∈ D)
    (h : 4*π/3 < sector p g d) : (neighbors D d.1).card = 2 := by
  let s := neighbors D d.1
  have hm : d ∈ s := mem_filter.mpr ⟨hd,rfl⟩
  have he := sum_erase_add s (sector p g) hm
  rw [show ∑ e ∈ s, sector p g e = 2*π from W.sum G _] at he
  have hl : ∑ _e ∈ s.erase d, π/3 ≤ ∑ e ∈ s.erase d, sector p g e :=
    sum_le_sum fun i hi => (W.one G (mem_filter.mp (mem_of_mem_erase hi)).1).1.le
  rw [sum_const,nsmul_eq_mul] at hl
  have lt : (s.erase d).card < 2 := by
    by_contra! h2
    have hh : (2:ℝ) ≤ ((s.erase d).card : ℝ) := by exact_mod_cast h2
    nlinarith [pi_pos]
  rw [card_erase_of_mem hm] at lt
  have h2 : 2 ≤ s.card := G.two _
  change s.card = 2
  omega

/-- A reflex rhombus sector leaves room for just two contacts, forcing a
terminal. At a terminal only the zero class can have that sector. -/
lemma no_reflex (K : Tight p D E T) (G : Frame p D T) (H : Half D E) (W : Steps p D g)
    {d} (hd : d ∈ D) (hn : mark p E d ≠ 0) : sector p g d ≤ 4*π/3 := by
  by_contra! h
  have h2 := sector_card G W hd h
  have ht : d.1 ∈ T := by
    by_contra h'
    have h3 := G.three _ h'; omega
  obtain ⟨b,hb,hb'⟩ := outside G H _ ht
  have ne : d ≠ (d.1,b) := fun e => hn ((congrArg (mark p E) e).trans hb')
  have hp := out_gap K G H W (mem_fiber.mpr ⟨hb,hb'⟩)
  have hs : {d,(d.1,b)} ⊆ neighbors D d.1 := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hd,rfl⟩,(neighbor_mem _ _ _).mpr hb⟩
  have eq := eq_of_subset_of_card_le hs (by simp [h2,ne])
  have he := W.sum G d.1
  rw [← eq,sum_pair ne] at he
  linarith [pi_pos]
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

variable [DecidableEq X]
open Classical
lemma vector_inc (G : Frame p D T) (W : Steps p D g) {d} (hd : d ∈ D) :
    (inc p g d : Real.Angle) = (angle (vec p) (walk g d) : Real.Angle) - angle (vec p) d := by
  have hn : p d.1 - p (g d.1 d.2) ≠ 0 := by
    rw [← norm_pos_iff,G.unit _ _ (W _ _ hd).2.1]; norm_num
  rw [inc,sector,Real.Angle.coe_sub,gap_coe]
  unfold angle vec
  change _ = (Complex.arg (p (g d.1 d.2)-p d.1) : Real.Angle) - _
  rw [← neg_sub (p d.1) (p (g d.1 d.2)),Complex.arg_neg_coe_angle hn,
    sub_eq_add_neg _ (π : Real.Angle),Real.Angle.neg_coe_pi]
  unfold ray
  abel

lemma interior_gap (K : Tight p D E T) (G : Frame p D T) (H : Half D E) (W : Steps p D g)
    {d} (hd : d ∈ D) (hn : mark p E d ≠ 0) : sector p g d < 2*π/3 :=
  (narrow_corner W G hd (K.return_four G H W hd hn)).resolve_right
    (not_lt.mpr (no_reflex K G H W hd hn))

lemma inc_pair (K : Tight p D E T) (G : Frame p D T) (H : Half D E) (W : Steps p D g)
    {d} (hd : d ∈ D) (hn : mark p E d ≠ 0) :
    inc p g d + inc p g (walk g d) = -π := by
  have h := W.mem G.toDraw hd
  have h' : mark p E (walk g d) ≠ 0 := fun e => hn ((mark_next G.toDraw H (W _ _ hd)).trans e)
  have hv : vec p d ≠ 0 := by
    rw [← norm_pos_iff,show ‖vec p d‖ = 1 from G.unit _ _ hd]; norm_num
  have he : (inc p g d : Real.Angle) + inc p g (walk g d) = π := by
    rw [vector_inc G W hd,vector_inc G W h,angle,angle,angle,
      rhombus W G hd (K.return_four G H W hd hn), Complex.arg_neg_coe_angle hv]
    abel
  have a : 0 < -(inc p g d + inc p g (walk g d)) ∧ -(inc p g d + inc p g (walk g d)) ≤ 2*π := by
    unfold inc
    constructor <;> linarith [interior_gap K G H W hd hn,interior_gap K G H W h h',
      (W.one G hd).1,(W.one G h).1,pi_pos]
  have b : 0 < π ∧ π ≤ 2*π := by constructor <;> linarith [pi_pos]
  have E := near_uniq a b (by rw [Real.Angle.coe_neg,Real.Angle.coe_add,he,Real.Angle.neg_coe_pi])
  linarith
lemma need_four (K : Tight p D E T) (G : Frame p D T) (H : Half D E) (W : Steps p D g)
    {x} (hx : x ∉ T) : 4 ≤ (neighbors D x).card := by
  have ne : (neighbors D x).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (G.two x))
  have hs : ∑ d ∈ neighbors D x, sector p g d <
      ∑ _d ∈ neighbors D x, (2*π/3) := by
    refine sum_lt_sum_of_nonempty ne fun d hd => ?_
    obtain ⟨hd,hx'⟩ := mem_filter.mp hd
    exact interior_gap K G H W hd fun e => hx (hx' ▸ K.out_origin G H (mem_fiber.mpr ⟨hd,e⟩))
  rw [W.sum G,sum_const,nsmul_eq_mul] at hs
  by_contra! h
  have hl : ((neighbors D x).card : ℝ) ≤ 3 := by exact_mod_cast (show (neighbors D x).card ≤ 3 by omega)
  nlinarith [pi_pos]

lemma degree_two [Fintype X] (K : Tight p D E T) (G : Frame p D T) (H : Half D E)
    (W : Steps p D g) (eq : D.card + T.card + 4 = 4*Fintype.card X) :
    ∃ x ∈ T, (neighbors D x).card = 2 := by
  by_contra! hn
  have deg (x) : 4 ≤ (neighbors D x).card + if x ∈ T then 1 else 0 := by
    by_cases h : x ∈ T
    · rw [if_pos h]; have h2 := G.two x; have h3 := hn x h; omega
    rw [if_neg h,add_zero]
    exact need_four K G H W h
  have hi := sum_le_sum (s := univ) (fun i _ => deg i)
  have he : (∑ i, (neighbors D i).card) = D.card :=
    (card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)
      (fun _ _ => mem_univ _)).symm
  rw [sum_add_distrib,he,sum_const,card_univ,smul_eq_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] at hi
  omega
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

lemma resummation {J : Type} (S : Finset J) (f : J → ℝ) (q : J → J)
    (hf : ∀ i ∈ S, q i ∈ S) (hi : Set.InjOn q (↑S : Set J)) :
    ∑ i ∈ S, f (q i) = ∑ i ∈ S, f i := by
  classical
  have he : S.image q = S := eq_of_subset_of_card_le (image_subset_iff.mpr hf)
    (card_image_iff.mpr hi).symm.le
  exact (sum_image hi).symm.trans (congrArg (fun T => ∑ i ∈ T, f i) he)

variable [DecidableEq X]
open Classical

def inside (p : X → ℂ) (D E : Finset (X × X)) := D.filter (fun d => mark p E d ≠ 0)

lemma inside_mem {d} : d ∈ inside p D E ↔ d ∈ D ∧ mark p E d ≠ 0 := mem_filter
lemma split_marks (p : X → ℂ) (D E : Finset (X × X)) (f : X × X → ℝ) :
    (∑ d ∈ fiber p D E 0, f d) + (∑ d ∈ inside p D E, f d) = ∑ d ∈ D, f d :=
  sum_filter_add_sum_filter_not D (fun d => mark p E d = 0) f

lemma walk_inside (W : Steps p D g) (G : Draw p (touch D)) (H : Half D E) {d}
    (hd : d ∈ inside p D E) : walk g d ∈ inside p D E := by
  obtain ⟨h,hn⟩ := inside_mem.mp hd
  exact inside_mem.mpr ⟨W.mem G h,fun e => hn ((mark_next G H (W _ _ h)).trans e)⟩

lemma inside_sums (W : Steps p D g) (G : Frame p D T) (H : Half D E)
    (f : X × X → ℝ) : ∑ d ∈ inside p D E, f (walk g d) = ∑ d ∈ inside p D E, f d := by
  refine resummation _ _ _ (fun d hd => walk_inside W G.toDraw H hd) ?_
  exact fun _ ha _ hb => W.inj G (inside_mem.mp ha).1 (inside_mem.mp hb).1

lemma outer_sums (W : Steps p D g) (G : Frame p D T) (H : Half D E)
    (f : X × X → ℝ) : ∑ d ∈ fiber p D E 0, f (walk g d) = ∑ d ∈ fiber p D E 0, f d := by
  refine resummation _ _ _ (fun d hd => walk_fiber W G.toDraw H hd) ?_
  exact fun _ ha _ hb => W.inj G (mem_fiber.mp ha).1 (mem_fiber.mp hb).1

/-- Opposite orientations cancel globally. Each interior four-cycle also
cancels by itself, so the remaining boundary directions pair up. -/
lemma outer_odd (K : Tight p D E T) (W : Steps p D g) (G : Frame p D T) (H : Half D E)
    (f : ℂ → ℝ) (hf : ∀ v, f (-v) = -f v) : ∑ d ∈ fiber p D E 0, f (vec p d) = 0 := by
  let L d := f (vec p d)
  have he : ∑ d ∈ D, L d = 0 := by
    have hh := resummation D L Prod.swap (fun d hd => G.rev _ _ hd)
      (Prod.swap_injective.injOn)
    have h d : L (Prod.swap d) = -L d := by
      change f (p d.2-p d.1) = -f (p d.1-p d.2)
      rw [← neg_sub,hf]
    simp only [h,sum_neg_distrib] at hh
    linarith
  have hz : ∑ d ∈ inside p D E, L d = 0 := by
    have hh := (inside_sums W G H (fun d => L (walk g d))).trans (inside_sums W G H L)
    have eq : ∑ d ∈ inside p D E, L (walk g (walk g d)) = ∑ d ∈ inside p D E, -L d := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨h,n⟩ := inside_mem.mp hd
      unfold L
      rw [rhombus W G h (K.return_four G H W h n),hf]
    rw [eq,sum_neg_distrib] at hh
    linarith
  have h := split_marks p D E L
  rw [hz,add_zero,he] at h
  exact h

lemma outer_mate (K : Tight p D E T) (W : Steps p D g) (G : Frame p D T) (H : Half D E)
    {d} (hd : d ∈ fiber p D E 0) : ∃ e ∈ fiber p D E 0, vec p e = -vec p d := by
  let f (z : ℂ) : ℝ := (if z = vec p d then 1 else 0) - (if z = -vec p d then 1 else 0)
  have odd (z) : f (-z) = -f z := by
    simp [f,neg_eq_iff_eq_neg]
  have h := outer_odd K W G H f odd
  by_contra! hn
  have hp : 0 < ∑ e ∈ fiber p D E 0, f (vec p e) := by
    apply sum_pos'
    · intro e he
      simp only [f,if_neg (hn e he),sub_zero]
      split <;> norm_num
    exact ⟨d,hd,by simp [f,hn d hd]⟩
  exact hp.ne' h
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

variable [DecidableEq X]
open Classical
/-- In the equality case the zero darts make exactly one full turn. -/
lemma total_turn [Fintype X] (K : Tight p D E T) (W : Steps p D g) (G : Frame p D T)
    (H : Half D E) (eq : D.card + T.card + 4 = 4*Fintype.card X) :
    ∑ d ∈ fiber p D E 0, inc p g d = 2*π := by
  have he : (∑ d ∈ D, sector p g d) = (Fintype.card X : ℝ) * (2*π) := by
    rw [← sum_fiberwise D Prod.fst]
    change (∑ i, ∑ d ∈ neighbors D i, sector p g d) = _
    simp [W.sum G]
  have hi : ∑ d ∈ inside p D E, (inc p g d + inc p g (walk g d)) =
      ∑ _d ∈ inside p D E, -π := by
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd,hn⟩ := inside_mem.mp hd
    exact inc_pair K G H W hd hn
  rw [sum_add_distrib,inside_sums W G H (inc p g),sum_const,nsmul_eq_mul] at hi
  have hh : ∑ d ∈ D, inc p g d = (Fintype.card X : ℝ) * (2*π) - (D.card : ℝ) * π := by
    simp only [inc,sum_sub_distrib,he,sum_const,nsmul_eq_mul]
  have co : (fiber p D E 0).card + (inside p D E).card = D.card :=
    card_filter_add_card_filter_not _
  rw [K.outer] at co
  have hc : (inside p D E).card + 4*Fintype.card X = 2*D.card + 4 := by omega
  have hcr : ((inside p D E).card : ℝ) + 4*Fintype.card X = 2*(D.card:ℝ) + 4 := by exact_mod_cast hc
  linarith only [hi,hh,split_marks p D E (inc p g),congrArg (fun x : ℝ => x*π) hcr]
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {J : Type} {S : Finset J} {q : J → J} {u : J → ℂ} {a b i j : J} {δ : J → ℝ}
structure Lap (S : Finset J) (q : J → J) (u : J → ℂ) (δ : J → ℝ) : Prop where
  mem : ∀ i ∈ S, q i ∈ S
  sum : ∀ f : J → ℝ, ∑ i ∈ S, f (q i) = ∑ i ∈ S, f i
  unit : ∀ i ∈ S, ‖u i‖ = 1
  bound : ∀ i ∈ S, 0 < δ i ∧ δ i < 2*π
  angle_eq : ∀ i ∈ S, (δ i : Real.Angle) = (angle u (q i) : Real.Angle) - angle u i
  lap : ∑ i ∈ S, δ i = 2*π

lemma arg_bounds (u : J → ℂ) (b i : J) : 0 < rot (angle u) b i ∧ rot (angle u) b i ≤ 2*π := by
  unfold rot turnBy angle
  split <;> constructor <;> linarith [Complex.neg_pi_lt_arg (u i),Complex.arg_le_pi (u i),
    Complex.neg_pi_lt_arg (u b),Complex.arg_le_pi (u b)]

lemma Lap.cyclic (L : Lap S q u δ) (b : J) (hi : i ∈ S) :
    δ i = rot (rot (angle u) b) i (q i) := by
  apply near_uniq ⟨(L.bound _ hi).1,(L.bound _ hi).2.le⟩
  · have h := arg_bounds u b i
    have h' := arg_bounds u b (q i)
    change 0 < turnBy (rot (angle u) b i) (rot (angle u) b (q i)) ∧ _
    change _ ∧ turnBy (rot (angle u) b i) (rot (angle u) b (q i)) ≤ _
    rw [turnBy]
    split_ifs <;> constructor <;> linarith
  rw [L.angle_eq _ hi]
  simp only [rot,turn_coe]
  abel

/-- Cut at b. Since the total increase is exactly one turn, every other
step is strictly increasing in the resulting linear order. -/
lemma Lap.advance (L : Lap S q u δ) (hb : b ∈ S) (hi : i ∈ S) (n : i ≠ b) :
    rot (angle u) b i < rot (angle u) b (q i) := by
  classical
  let f := rot (angle u) b
  let t (j : J) := δ j - (f (q j) - f j)
  have he : ∑ j ∈ S, t j = 2*π := by
    simp only [t,sum_sub_distrib,L.sum f,L.lap,sub_self,sub_zero]
  have nonneg (j) (hj : j ∈ S) : (if j = b then 2*π else 0) ≤ t j := by
    unfold t
    rw [L.cyclic b hj]
    change _ ≤ turnBy (f j) (f (q j)) - _
    by_cases h : j = b
    · subst j
      have hh : f (q b) ≤ f b := by
        unfold f; rw [ContactTurns.self]; exact (arg_bounds _ _ _).2
      rw [turnBy,if_neg hh.not_gt,if_pos rfl]; linarith
    rw [if_neg h,turnBy]; split <;> linarith [pi_pos]
  have hh := (sum_eq_sum_iff_of_le nonneg).mp (by rw [he];simp [hb]) i hi
  rw [if_neg n] at hh
  change 0 = δ i - (f (q i) - f i) at hh
  change f i < f (q i)
  linarith [(L.bound _ hi).1]

lemma Lap.preimage (L : Lap S q u δ) (hi : i ∈ S) : ∃ j ∈ S, q j = i := by
  classical
  by_contra! h
  have he := L.sum (fun j => if j = i then 1 else 0)
  rw [sum_eq_zero (fun j hj => if_neg (h j hj))] at he
  simp [hi] at he

lemma Lap.first (L : Lap S q u δ) (hb : b ∈ S) (hi : i ∈ S) :
    rot (angle u) b (q b) ≤ rot (angle u) b i := by
  obtain ⟨a,ha,hm⟩ := S.exists_min_image (rot (angle u) b) ⟨i,hi⟩
  obtain ⟨j,hj,rfl⟩ := L.preimage ha
  have eq : j = b := by
    by_contra hn
    exact (L.advance hb hj hn).not_ge (hm _ hj)
  subst j; exact hm _ hi

lemma Lap.inj (L : Lap S q u δ) (hi : i ∈ S) (hj : j ∈ S)
    (e : angle u i = angle u j) : i = j := by
  by_contra hn
  have he := L.advance hj hi hn
  rw [show rot (angle u) j i = 2*π by rw [rot,e,turnBy,if_neg (lt_irrefl _),sub_self,zero_add]] at he
  exact he.not_ge (arg_bounds _ _ _).2
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {J : Type} {S : Finset J} {q : J → J} {u : J → ℂ} {a b i j : J} {δ : J → ℝ}
lemma Lap.propagate (L : Lap S q u δ) (hb : b ∈ S) (P : J → Prop)
    (pb : P b) (move : ∀ i ∈ S, P i → P (q i)) (hi : i ∈ S) : P i := by
  classical
  by_contra hn
  obtain ⟨k,hk,hmin⟩ := (S.filter fun k => ¬P k).exists_min_image (rot (angle u) b)
    ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨hk,nk⟩ := mem_filter.mp hk
  obtain ⟨j,hj,rfl⟩ := L.preimage hk
  have nj : ¬P j := fun h => nk (move j hj h)
  have ne : j ≠ b := fun e => nj (e.symm ▸ pb)
  exact (L.advance hb hj ne).not_ge (hmin j (mem_filter.mpr ⟨hj,nj⟩))

lemma Lap.opposite (L : Lap S q u δ) (hi : i ∈ S) (_hj : j ∈ S)
    (ha : a ∈ S) (_hb : b ∈ S) (e : u j = -u i) (f : u b = -u a) :
    rot (angle u) j b = rot (angle u) i a := by
  have ni : u i ≠ 0 := by rw [← norm_pos_iff,L.unit _ hi]; norm_num
  have na : u a ≠ 0 := by rw [← norm_pos_iff,L.unit _ ha]; norm_num
  apply near_uniq (arg_bounds _ _ _) (arg_bounds _ _ _)
  simp only [rot,turn_coe,angle,e,f,Complex.arg_neg_coe_angle ni,Complex.arg_neg_coe_angle na]
  abel

lemma Lap.parallel (L : Lap S q u δ) (mate : ∀ i ∈ S, ∃ j ∈ S, u j = -u i)
    (hi : i ∈ S) (hj : j ∈ S) (e : u j = -u i) : u (q j) = -u (q i) := by
  obtain ⟨a,ha,ha'⟩ := mate _ (L.mem i hi)
  obtain ⟨b,hb,hb'⟩ := mate _ (L.mem j hj)
  have ef : rot (angle u) j (q j) = rot (angle u) j a := by
    refine le_antisymm (L.first hj ha) ?_
    rw [L.opposite hi hj (L.mem _ hi) ha e ha',← L.opposite hj hi (L.mem _ hj) hb
      (by rw [e,neg_neg]) hb']
    exact L.first hi hb
  have eq := congrArg (fun t : ℝ => (t : Real.Angle)) ef
  simp only [rot,turn_coe,sub_left_inj] at eq
  have he : angle u (q j) = angle u a := by
    simpa [angle] using congrArg Real.Angle.toReal eq
  rw [L.inj (L.mem j hj) ha he,ha']

/-- The opposite edge must advance to the opposite of the next edge.
Consequently all the corresponding vertex pairs have the same midpoint. -/
lemma Lap.center (L : Lap S q u δ) (hb : b ∈ S) (mate : ∀ i ∈ S, ∃ j ∈ S, u j = -u i)
    (z : J → ℂ) (step : ∀ i ∈ S, z (q i) = z i + u (q i)) :
    ∃ c, ∀ i ∈ S, ∃ j ∈ S, z i + z j = c := by
  obtain ⟨a,ha,e⟩ := mate _ hb
  let c := z b + z a
  let P (i) := ∃ j ∈ S, u j = -u i ∧ z i + z j = c
  have move (i) (hi : i ∈ S) (h : P i) : P (q i) := by
    obtain ⟨j,hj,he,hc⟩ := h
    have next := L.parallel mate hi hj he
    refine ⟨q j,L.mem _ hj,next,?_⟩
    rw [step _ hi,step _ hj,next,← hc]
    abel
  refine ⟨c,fun i hi => ?_⟩
  obtain ⟨j,hj,_,he⟩ := L.propagate hb P ⟨a,ha,e,rfl⟩ move hi
  exact ⟨j,hj,he⟩
variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

lemma central [Fintype X] [DecidableEq X] (K : Tight p D E T) (W : Steps p D g)
    (G : Frame p D T) (H : Half D E) (eq : D.card + T.card + 4 = 4*Fintype.card X)
    (ht : T.Nonempty) : ∃ c : ℂ, ∀ x ∈ T, ∃ y ∈ T, p x + p y = c := by
  let S := fiber p D E 0
  have lap : Lap S (walk g) (vec p) (inc p g) := by
    refine ⟨fun _ h => walk_fiber W G.toDraw H h,outer_sums W G H,
      fun _ h => G.unit _ _ (mem_fiber.mp h).1,?_,
      fun _ h => vector_inc G W (mem_fiber.mp h).1,total_turn K W G H eq⟩
    intro d hd
    unfold inc
    constructor <;> linarith [out_gap K G H W hd,(W.one G (mem_fiber.mp hd).1).2,pi_pos]
  obtain ⟨x,hx⟩ := ht
  obtain ⟨d,hd,_⟩ := mem_image.mp (cover G H hx)
  let z (i : X × X) := p i.1
  have st (i : X × X) (_ : i ∈ S) : z (walk g i) = z i + vec p (walk g i) := by
    change p (g i.1 i.2) = p i.1 + (p (g i.1 i.2)-p i.1)
    abel
  obtain ⟨c,hc⟩ := lap.center hd (fun _ h => outer_mate K W G H h) z st
  refine ⟨c,fun i hi => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp (cover G H hi)
  obtain ⟨f,hf,hs⟩ := hc e he
  exact ⟨f.1,K.out_origin G H hf,hs⟩
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

lemma radius {R : ℝ} {c : ℂ} {T : Finset X} (symm : ∀ i ∈ T, ∃ j ∈ T, p i + p j = c)
    (diam : ∀ i j, ‖p i - p j‖ ≤ R)
    (far : ∀ i ∈ T, ∃ j ∈ T, ‖p i - p j‖ = R)
    (x) (hx : x ∈ T) : ‖p x + p x - c‖ = R := by
  have up (i) (hi : i ∈ T) : ‖p i + p i - c‖ ≤ R := by
    obtain ⟨j,_,hj⟩ := symm _ hi
    rw [← hj,add_sub_add_left_eq_sub]
    exact diam i j
  obtain ⟨y,hy,he⟩ := far _ hx
  have e : (p x + p x - c) - (p y + p y - c) = (2:ℝ) • (p x-p y) := by
    rw [two_smul]; abel
  have bound := norm_sub_le (p x + p x - c) (p y + p y - c)
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),he] at bound
  exact le_antisymm (up x hx) (by linarith [up _ hy])

lemma norm_chord {a u : ℂ} (ha : ‖a‖ = ‖a - (u+u)‖) (hu : ‖u‖ = 1) : dot a u = 1 := by
  have e := congrArg (fun x : ℝ => x^2) ha
  change ‖a‖^2 = ‖a-(u+u)‖^2 at e
  have h : ‖u‖^2 = 1 := by rw [hu]; norm_num
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im] at e h
  unfold dot
  linarith

lemma chord_bound {a u v : ℂ} (ha : 2 ≤ ‖a‖) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ne : u ≠ v) (cu : dot a u = 1) (cv : dot a v = 1) : ‖u+v‖ ≤ 1 := by
  have h1 : dot a (u-v) = 0 := by
    simp only [dot,Complex.sub_re,Complex.sub_im] at cu cv ⊢
    linarith
  have h2 : dot (u+v) (u-v) = 0 := by
    have e : ‖u‖^2 = ‖v‖^2 := by rw [hu,hv]
    simp only [Complex.sq_norm,Complex.normSq_apply] at e
    simp only [dot,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
    linarith
  have h3 : dot a (u+v) = 2 := by
    simp only [dot,Complex.add_re,Complex.add_im] at cu cv ⊢
    linarith
  have hm (x y z : ℂ) : area x y * ‖z‖^2 =
      dot x z * area z y + dot y z * area x z := by
    simp only [dot,area_val,Complex.sq_norm,Complex.normSq_apply]
    ring
  have he := hm a (u+v) (u-v)
  rw [h1,h2,zero_mul,zero_mul,add_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)))
  have eq (x y : ℂ) : dot x y ^ 2 + area x y ^ 2 = ‖x‖^2 * ‖y‖^2 := by
    simp only [dot,area_val,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hh := eq a (u+v)
  rw [h3,hz] at hh
  by_contra! h
  have hp := mul_le_mul_of_nonneg_right (show (2:ℝ)^2 ≤ ‖a‖^2 by nlinarith) (sq_nonneg ‖u+v‖)
  nlinarith
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

lemma out_target [DecidableEq X] (K : Tight p D E T) (G : Frame p D T) (H : Half D E)
    (W : Steps p D g) {d} (hd : d ∈ fiber p D E 0) : d.2 ∈ T := by
  classical
  by_contra hn
  have hh := outer_sums W G H (fun b => if b = d then 1 else 0)
  rw [sum_eq_zero (fun b hb => if_neg (show walk g b ≠ d from
    fun e => hn ((congrArg Prod.snd e) ▸ K.out_origin G H hb)))] at hh
  simp [hd] at hh

lemma terminal_corner {c : ℂ} {R : ℝ} (hd : 2 ≤ R)
    (cent : ∀ i ∈ T, ‖p i + p i - c‖ = R)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (xy : ‖p x-p y‖ = 1) (xz : ‖p x-p z‖ = 1) (ne : p y ≠ p z) :
    ‖(p x-p z) - (p y-p x)‖ ≤ 1 := by
  have eq (i) (hi : i ∈ T) (e : ‖p x-p i‖ = 1) : dot (p x + p x - c) (p x-p i) = 1 := by
    refine norm_chord ?_ e
    rw [show p x + p x - c - (p x - p i + (p x - p i)) = p i + p i - c by abel,
      cent _ hx,cent _ hi]
  rw [← neg_sub (p x) (p y),sub_neg_eq_add]
  exact chord_bound (hd.trans (cent _ hx).symm.le) xz xy (by simpa using ne.symm) (eq z hz xz) (eq y hy xy)

/-- The terminals would lie on a circle of radius at least one. At a
degree-two vertex the adjacent unit chords then make a rhombus with a
short diagonal of length at most one, contrary to triangle exclusion. -/
theorem frame_bound [DecidableEq X] [Fintype X] [Nonempty X]
    (G : Frame p D T) (H : Half D E) {R : ℝ} (hd : 2 ≤ R)
    (diam : ∀ i j, ‖p i - p j‖ ≤ R)
    (far : ∀ i ∈ T, ∃ j ∈ T, ‖p i - p j‖ = R) :
    D.card + T.card + 4 < 4 * Fintype.card X := by
  by_contra! h
  obtain ⟨K,eq⟩ := tight_of_dense G H h
  obtain ⟨g,W⟩ := steps_exist p D
  obtain ⟨x,hx,h2⟩ := degree_two K G H W eq
  obtain ⟨c,hc⟩ := central K W G H eq ⟨x,hx⟩
  have cent := radius hc diam far
  obtain ⟨y,e,he⟩ := outside G H x hx
  have ho : (x,y) ∈ fiber p D E 0 := mem_fiber.mpr ⟨e,he⟩
  have hy : y ∈ T := out_target K G H W ho
  let z := g x y
  have hz : z ∈ T := K.out_origin G H (walk_fiber W G.toDraw H ho)
  have f : (x,z) ∈ D := (W _ _ e).2.1
  have ne : z ≠ y := W.change G e
  have hf : mark p E (x,z) ≠ 0 := by
    intro en
    have ee := (K.starts G H).2 (mem_fiber.mpr ⟨f,en⟩) ho rfl
    exact ne (congrArg Prod.snd ee)
  have d2 : ({(x,y),(x,z)} : Finset (X × X)) = neighbors D x := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨(neighbor_mem _ _ _).mpr e,(neighbor_mem _ _ _).mpr f⟩
    simp [h2,ne.symm]
  have next : g x z = y := by
    have hh := (neighbor_mem D x (g x z)).mpr (W _ _ f).2.1
    rw [← d2] at hh
    simpa [W.change G f] using hh
  have hlo := diagonal W G f (K.return_four G H W f hf)
  have n : p y ≠ p z := fun e => by
    have h' := G.sep _ _ ne.symm
    rw [e,sub_self,norm_zero] at h'; linarith
  change 1 < ‖(p x-p z) - (p (g x z)-p x)‖ at hlo
  rw [next] at hlo
  exact hlo.not_ge (terminal_corner hd cent hx hy hz (G.unit _ _ e) (G.unit _ _ f) n)
end
end ContactCount

namespace ContactCount
open Real Finset ContactTurns
noncomputable section
variable {X : Type} {p : X → ℂ} {r : X → X → Prop} {x y z s t : X}

variable {D E : Finset (X × X)} {T : Finset X} {g : X → X → X}

structure Layout (p : X → ℂ) (R : ℝ) : Prop where
  sep : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖
  free : ∀ i j k, ‖p i - p j‖ = 1 → ‖p i - p k‖ = 1 → ‖p j - p k‖ ≠ 1
  large : 2 ≤ R
  diam : ∀ i j, ‖p i - p j‖ ≤ R
  unique : ∀ i j k, ‖p i - p j‖ = R → ‖p i - p k‖ = R → j = k

structure Active (p : X → ℂ) (R : ℝ) (D : Finset (X × X)) : Prop where
  rev : ∀ i j, touch D i j → touch D j i
  edge : ∀ i j, touch D i j → ‖p i - p j‖ = 1 ∨ ‖p i - p j‖ = R

variable {R : ℝ}

lemma Layout.inj (L : Layout p R) : Function.Injective p := by
  intro i j h
  by_contra hn
  have H := L.sep _ _ hn
  rw [h,sub_self,norm_zero] at H
  linarith

lemma Layout.extreme (L : Layout p R) {i j} (h : ‖p i-p j‖ = R) :
    Exposed p i (p i-p j) := by
  intro k hk
  apply Acute.by_norm
  rw [h,sub_sub_sub_cancel_left]
  nlinarith [L.sep _ _ hk,L.diam j k,norm_nonneg (p j-p k)]

lemma Active.distinct (G : Active p R D) (L : Layout p R)
    {i j} (h : touch D i j) : i ≠ j := by
  rintro rfl
  have H := G.edge _ _ h
  rw [sub_self,norm_zero] at H
  rcases H with h|h <;> linarith [L.large]

lemma half_exists [Fintype X] (rev : ∀ i j, touch D i j → touch D j i)
    (distinct : ∀ i j, touch D i j → i ≠ j) : ∃ E, Half D E := by
  let f := Fintype.equivFin X
  refine ⟨D.filter (fun d => f d.1 < f d.2),⟨?_,?_⟩⟩
  · intro i j
    simp only [mem_filter]
    constructor
    · intro hd
      rcases lt_or_gt_of_ne (f.injective.ne (distinct _ _ hd)) with h|h
      · exact Or.inl ⟨hd,h⟩
      exact Or.inr ⟨rev _ _ hd,h⟩
    exact fun h => h.elim And.left (fun h => rev _ _ h.1)
  · intro i j h h'
    exact (mem_filter.mp h).2.asymm (mem_filter.mp h').2

lemma high_degree [Fintype X] [DecidableEq X] [Nonempty X]
    (L : Layout p R) (G : Active p R D) (high : ∀ i, 3 ≤ (neighbors D i).card) :
    D.card + 4 < 4*Fintype.card X := by
  classical
  let C := D.filter (fun d => ‖p d.1 - p d.2‖ = 1)
  let B := D.filter (fun d => ¬‖p d.1 - p d.2‖ = 1)
  let T := B.image Prod.fst
  have dr : Draw p (touch C) := by
    refine ⟨L.sep,?_,fun i j h => (mem_filter.mp h).2⟩
    intro i j h
    obtain ⟨h,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨G.rev _ _ h,unit_flip he⟩
  have far {i j} (h : (i,j) ∈ B) : ‖p i-p j‖ = R :=
    (G.edge _ _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2
  have long (i) (hi : i ∈ T) : ∃ j ∈ T, ‖p i-p j‖ = R := by
    obtain ⟨⟨x,j⟩,h,rfl⟩ := mem_image.mp hi
    have e := far h
    have hb : (j,x) ∈ B := mem_filter.mpr ⟨G.rev _ _ (mem_filter.mp h).1,
      fun eq => by have h' := unit_flip eq; linarith [L.large]⟩
    exact ⟨j,mem_image.mpr ⟨(j,x),hb,rfl⟩,e⟩
  have hi : Set.InjOn Prod.fst (↑B : Set (X × X)) := by
    rintro ⟨x,y⟩ h ⟨z,t⟩ h' e
    change x = z at e; subst z
    exact Prod.ext rfl (L.unique _ _ _ (far h) (far h'))
  have deg (i) : (neighbors D i).card = (neighbors C i).card + (neighbors B i).card := by
    unfold neighbors C B
    simp only [filter_filter]
    rw [show (D.filter (fun d => ‖p d.1-p d.2‖ = 1 ∧ d.1 = i)) =
          ((D.filter (fun d => d.1 = i)).filter (fun d => ‖p d.1-p d.2‖ = 1)) by ext; simp only [mem_filter]; tauto,
        show (D.filter (fun d => ¬‖p d.1-p d.2‖ = 1 ∧ d.1 = i)) =
          ((D.filter (fun d => d.1 = i)).filter (fun d => ¬‖p d.1-p d.2‖ = 1)) by ext; simp only [mem_filter]; tauto,
        card_filter_add_card_filter_not]
  have two (i) : 2 ≤ (neighbors C i).card := by
    have hh : (neighbors B i).card ≤ 1 := card_le_one.mpr fun _ h _ h' =>
      hi (mem_filter.mp h).1 (mem_filter.mp h').1 ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
    have h := high i
    rw [deg] at h; omega
  have three (i) (hn : i ∉ T) : 3 ≤ (neighbors C i).card := by
    have he : neighbors B i = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun d hd =>
        hn (mem_image.mpr ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2⟩)
    have h := high i
    rwa [deg,he,card_empty,add_zero] at h
  have fr : Frame p C T := by
    refine ⟨dr,fun i j k e f => L.free i j k (dr.unit _ _ e) (dr.unit _ _ f),two,three,?_⟩
    intro i he
    obtain ⟨j,_,hj⟩ := long i he
    exact ⟨_,L.extreme hj⟩
  obtain ⟨E,H⟩ := half_exists dr.rev (fun _ _ h => unit_ne (dr.unit _ _ h))
  have hs : C.card + B.card = D.card := card_filter_add_card_filter_not _
  have ht : T.card = B.card := card_image_iff.mpr hi
  rw [← hs,← ht]
  exact frame_bound fr H L.large L.diam long
lemma Layout.restrict (L : Layout p R) {Y : Type} {v : Y → X} (inj : Function.Injective v) :
    Layout (fun i => p (v i)) R :=
  ⟨fun _ _ h => L.sep _ _ (inj.ne h),fun _ _ _ => L.free _ _ _,L.large,
    fun _ _ => L.diam _ _,fun _ _ _ h h' => inj (L.unique _ _ _ h h')⟩

lemma Active.small [Fintype X] (L : Layout p R) (G : Active p R D) :
    D.card + Fintype.card X ≤ Fintype.card X * Fintype.card X := by
  classical
  let Q : Finset (X × X) := univ.image fun i : X => (i,i)
  have he : Q.card = Fintype.card X := by
    unfold Q
    rw [card_image_of_injective _ (fun i j e => congrArg Prod.fst e),card_univ]
  have dis : Disjoint D Q := by
    rw [disjoint_left]
    intro d hd hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact G.distinct L hd rfl
  have hh := card_le_univ (D ∪ Q)
  rwa [card_union_of_disjoint dis,he,Fintype.card_prod] at hh

def induced [DecidableEq X] (D : Finset (X × X)) (U : Finset X) : Finset (U × U) :=
  univ.filter (fun d => (d.1.val,d.2.val) ∈ D)

lemma Active.induced [DecidableEq X] (G : Active p R D) (U : Finset X) :
    Active (fun i : U => p i.val) R (ContactCount.induced D U) := by
  refine ⟨fun i j h => mem_filter.mpr ⟨mem_univ _,G.rev _ _ (mem_filter.mp h).2⟩,
    fun i j h => G.edge _ _ (mem_filter.mp h).2⟩

lemma Active.remove [DecidableEq X] [Fintype X] (G : Active p R D) (i : X) :
    D.card ≤ (ContactCount.induced D (univ.erase i)).card + 2*(neighbors D i).card := by
  let U := univ.erase i
  let F : U × U → X × X := fun e => (e.1.val,e.2.val)
  have sub : D ⊆ (ContactCount.induced D U).image F ∪
      (neighbors D i ∪ (neighbors D i).image Prod.swap) := by
    rintro ⟨x,y⟩ h
    by_cases xi : x = i
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,xi⟩))))
    by_cases yi : y = i
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨(y,x),mem_filter.mpr ⟨G.rev _ _ h,yi⟩,rfl⟩))))
    exact mem_union.mpr (Or.inl (mem_image.mpr
      ⟨(⟨x,by simp [U,xi]⟩,⟨y,by simp [U,yi]⟩),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le
    ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_image_le))))

/-- Strict sparsity for unit contacts augmented by a matching of diameters. -/
theorem sparse [Fintype X] (L : Layout p R) (G : Active p R D) (h : 2 ≤ Fintype.card X) :
    D.card + 4 < 4*Fintype.card X := by
  classical
  generalize hn : Fintype.card X = n at *
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases he : n = 2
    · have h' := Active.small L G
      rw [hn,he] at h'; omega
    by_cases high : ∀ i, 3 ≤ (neighbors D i).card
    · have hx : Nonempty X := Fintype.card_pos_iff.mp (by omega)
      rw [← hn]
      exact high_degree L G high
    push Not at high
    obtain ⟨i,hi⟩ := high
    let U := univ.erase i
    have hu : Fintype.card U + 1 = n := by
      rw [Fintype.card_coe,show U = univ.erase i from rfl,card_erase_of_mem (mem_univ i),card_univ]
      omega
    have h' := ih (Fintype.card U) (by omega) (L.restrict (v := fun i : U => i.val)
      Subtype.val_injective) (G.induced U) rfl (by omega)
    have le := G.remove i
    change D.card ≤ (induced D U).card + 2 * (neighbors D i).card at le
    omega
end
end ContactCount

namespace ContactCount
open Finset ContactTurns
noncomputable section
variable {X J : Type} {a b : J → X} {p : X → ℂ} {c : J → ℝ}
def bar (a b : J → X) (v : X → ℂ) (e : J) := v (a e) - v (b e)

lemma dot_self (u : ℂ) : dot u u = ‖u‖^2 := by rw [dot,Complex.sq_norm,Complex.normSq_apply]
lemma dot_add (u v w : ℂ) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot,Complex.add_re,Complex.add_im]; ring
lemma dot_smul (t : ℝ) (u v : ℂ) : dot u (t • v) = t * dot u v := by
  simp only [dot,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring
lemma dot_symm (u v : ℂ) : dot u v = dot v u := by unfold dot; ring

def linearStrain (p : X → ℂ) (a b : J → X) : (X → ℂ) →ₗ[ℝ] (J → ℝ) where
  toFun v e := dot (bar a b p e) (bar a b v e)
  map_add' v u := by ext; simp [bar,add_sub_add_comm,dot_add]
  map_smul' t v := by ext; simp only [bar,Pi.smul_apply,← smul_sub,dot_smul,RingHom.id_apply,smul_eq_mul]

variable [Fintype J]

def moment (a b : J → X) (c : J → ℝ) (v z : X → ℂ) :=
  ∑ e, c e * dot (bar a b v e) (bar a b z e)

def spins (p : X → ℂ) (a b : J → X) (c : J → ℝ) :
    (X → ℂ) →ₗ[ℝ] Module.Dual ℝ (J → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun v k => ∑ e, c e / ‖bar a b p e‖^2 * area (bar a b p e) (bar a b v e) * k e)
    (by intro x y z; simp only [bar,Pi.add_apply,add_sub_add_comm,map_add,mul_add,add_mul,sum_add_distrib])
    (by intro t x y
        simp only [bar,Pi.smul_apply,← smul_sub,map_smul,smul_eq_mul,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring)
    (by intro x y z; simp only [Pi.add_apply,mul_add,sum_add_distrib])
    (by intro t x y
        simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring)

lemma spins_val (v : X → ℂ) (k : J → ℝ) :
    spins p a b c v k = ∑ e, c e / ‖bar a b p e‖^2 * area (bar a b p e) (bar a b v e) * k e := rfl

lemma annihilate (pos : ∀ z, 0 ≤ moment a b c z z) {v} (h : moment a b c v v = 0)
    (x : X → ℂ) : moment a b c v x = 0 := by
  have he (t : ℝ) : moment a b c (t • v + x) (t • v + x) =
      t^2 * moment a b c v v + 2*t * moment a b c v x + moment a b c x x := by
    simp only [moment,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have eq : bar a b (t • v + x) e = t • bar a b v e + bar a b x e := by
      simp only [bar,Pi.add_apply,Pi.smul_apply,smul_sub]; abel
    rw [eq]
    simp only [dot,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  by_contra hn
  let t := -(moment a b c x x + 1) / (2 * moment a b c v x)
  have ht := pos (t • v + x)
  rw [he,h] at ht
  have h' : 2*t*moment a b c v x = -(moment a b c x x+1) := by
    unfold t; field_simp
  linarith

lemma spin_moment (nz : ∀ i, bar a b p i ≠ 0) {v : X → ℂ}
    (h : linearStrain p a b v = 0) (z : X → ℂ) :
    spins p a b c v (linearStrain p a b z) =
    moment a b c v (fun i => Complex.I * z i) := by
  rw [spins_val,moment]
  refine sum_congr rfl fun e _ => ?_
  have h0 : dot (bar a b p e) (bar a b v e) = 0 := congrFun h e
  have he (x y u : ℂ) : area x y * dot x u - dot x y * area x u =
      ‖x‖^2 * dot y (Complex.I*u) := by
    simp only [dot,area_val,Complex.sq_norm,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  have hm := he (bar a b p e) (bar a b v e) (bar a b z e)
  rw [h0,zero_mul,sub_zero] at hm
  change _ * dot (bar a b p e) (bar a b z e) = c e * dot (bar a b v e)
    (Complex.I*z (a e) - Complex.I*z (b e))
  rw [← mul_sub,mul_assoc,hm,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz e)))]
  rfl

lemma spins_zero (nz : ∀ i, bar a b p i ≠ 0) (nc : ∀ i, c i ≠ 0)
    {v : X → ℂ} (h : linearStrain p a b v = 0) (s : spins p a b c v = 0) :
    ∀ e, v (a e) = v (b e) := by
  classical
  intro e
  have h0 : dot (bar a b p e) (bar a b v e) = 0 := congrFun h e
  have eq : spins p a b c v (Pi.single e 1) = 0 := by rw [s]; rfl
  rw [spins_val,sum_eq_single e] at eq
  · rw [Pi.single_eq_same,mul_one] at eq
    have er := (mul_eq_zero.mp eq).resolve_left
      (div_ne_zero (nc e) (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz e))))
    have he (x y : ℂ) : dot x y ^ 2 + area x y ^ 2 = ‖x‖^2 * ‖y‖^2 := by
      simp only [dot,area_val,Complex.sq_norm,Complex.normSq_apply]; ring
    have eh := he (bar a b p e) (bar a b v e)
    rw [h0,er] at eh
    have en : ‖bar a b v e‖ ^ 2 = 0 := (mul_eq_zero.mp
      (show ‖bar a b p e‖^2 * ‖bar a b v e‖^2 = 0 by linarith)).resolve_left
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz e)))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp en))
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,mul_zero]
  · simp

lemma linear_bound {V Z : Type} [AddCommGroup V] [AddCommGroup Z] [Module ℝ V] [Module ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] (A : V →ₗ[ℝ] Z) (B : V →ₗ[ℝ] ℂ)
    (h : ∀ v, A v = 0 → B v = 0 → v = 0) :
    Module.finrank ℝ V ≤ Module.finrank ℝ Z + 2 := by
  have inj : Function.Injective (A.prod B) := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    · rw [map_sub,sub_eq_zero]; exact congrArg Prod.fst he
    · rw [map_sub,sub_eq_zero]; exact congrArg Prod.snd he
  have hh := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod,Complex.finrank_real_complex] at hh

/-- A flex with zero stress energy is taken by angular velocity, times the
given stress, to a stress of the original framework. The kernel consists of
translations for a connected support. -/
theorem detection [Fintype X] (nz : ∀ i, bar a b p i ≠ 0) (nc : ∀ i, c i ≠ 0)
    (pos : ∀ z, 0 ≤ moment a b c z z)
    (con : ∀ v : X → ℂ, (∀ e, v (a e) = v (b e)) → ∀ i j, v i = v j)
    (count : Fintype.card J + 2 < 2 * Fintype.card X) (x : X) :
    ∃ v, linearStrain p a b v = 0 ∧ 0 < moment a b c v v := by
  by_contra! h
  let L := linearStrain p a b
  let M := spins p a b c
  have st (v : L.ker) : M v.val ∈ L.range.dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).mpr ?_
    rintro _ ⟨z,rfl⟩
    have hv := LinearMap.mem_ker.mp v.property
    have h0 := le_antisymm (h v.val hv) (pos v.val)
    exact (spin_moment nz hv z).trans (annihilate pos h0 _)
  let A := (M.domRestrict L.ker).codRestrict L.range.dualAnnihilator st
  let B := (LinearMap.proj (R := ℝ) (φ := fun _ : X => ℂ) x).domRestrict L.ker
  have he : Module.finrank ℝ L.ker ≤ Module.finrank ℝ L.range.dualAnnihilator + 2 := by
    refine linear_bound (V := ↥L.ker) (Z := ↥L.range.dualAnnihilator) A B ?_
    intro v hv x0
    have m : M v.val = 0 := congrArg Subtype.val hv
    have hc := con v.val (spins_zero nz nc (LinearMap.mem_ker.mp v.property) m)
    exact Subtype.ext (funext fun j => (hc j x).trans x0)
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq L.range
  rw [Module.finrank_pi] at hd
  have hr := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at hr
  simp only [Complex.finrank_real_complex,sum_const,card_univ,smul_eq_mul] at hr
  omega

end
end ContactCount

namespace ContactCount
open Finset ContactTurns
noncomputable section
variable {X J : Type} {a b : J → X} {p : X → ℂ} {c : J → ℝ}

def same (x y z t : X) := (x = z ∧ y = t) ∨ (x = t ∧ y = z)

lemma same.symm {x y z t : X} (h : same x y z t) : same z t x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

lemma same.value {x y z t : X} (h : same x y z t) {V : Type} (F : X → X → V)
    (sym : ∀ i j, F i j = F j i) : F x y = F z t := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact sym _ _

lemma Half.identify {D E : Finset (X × X)} (H : Half D E) {e f : E}
    (h : same e.val.1 e.val.2 f.val.1 f.val.2) : e = f := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Subtype.ext (Prod.ext a b)
  exact (H.once e.property (by rw [a,b]; exact f.property)).elim

lemma Half.exists_edge {Y : Type} {D E : Finset (Y × Y)} (H : Half D E)
    {x y} (e : touch D x y) : ∃ f : E, same f.val.1 f.val.2 x y := by
  rcases H.mem.mp e with h|h
  · exact ⟨⟨(x,y),h⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(y,x),h⟩,Or.inr ⟨rfl,rfl⟩⟩

variable [Fintype J] {w : J → ℝ}
open Classical

def coeff (a b : J → X) (w : J → ℝ) (x y : X) :=
  ∑ e, if same (a e) (b e) x y then w e else 0

lemma coeff_pos (nonneg : ∀ e, 0 ≤ w e) {x y : X} (h : linked a b w x y) :
    0 < coeff a b w x y := by
  obtain ⟨e,he,h⟩ := h
  refine sum_pos' (fun i _ => ?_) ⟨e,mem_univ _,?_⟩
  · split <;> simp [nonneg]
  rw [if_pos (show same (a e) (b e) x y from h)]
  exact he

lemma accumulate {Y : Type} {D E : Finset (Y × Y)}
    (H : Half D E) (v : Y → X) (vi : Function.Injective v) (hw : ∀ i, 0 ≤ w i)
    (F : X → X → ℝ) (sym : ∀ x y, F x y = F y x)
    (support : ∀ i, 0 < w i → F (a i) (b i) ≠ 0 →
      ∃ x y, touch D x y ∧ a i = v x ∧ b i = v y) :
    ∑ e : E, coeff a b w (v e.val.1) (v e.val.2) * F (v e.val.1) (v e.val.2) =
      ∑ i, w i * F (a i) (b i) := by
  simp only [coeff,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases zero : w i = 0
  · simp [zero]
  by_cases he : F (a i) (b i) = 0
  · rw [he,mul_zero]
    apply sum_eq_zero
    intro e _
    split
    · rename_i h
      rw [← h.value F sym,he,mul_zero]
    · rw [zero_mul]
  obtain ⟨x,y,hxy,hx,hy⟩ := support i (lt_of_le_of_ne (hw i) (Ne.symm zero)) he
  obtain ⟨e,h⟩ := H.exists_edge hxy
  have he' : same (a i) (b i) (v e.val.1) (v e.val.2) := by
    rw [hx,hy]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  rw [sum_eq_single e]
  · rw [if_pos he',he'.value F sym]
  · intro j _ n
    have ne : ¬same (a i) (b i) (v j.val.1) (v j.val.2) := by
      intro h'
      apply n
      apply H.identify
      rw [hx,hy] at h'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h' with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl ⟨(vi h1).symm,(vi h2).symm⟩
      · exact Or.inr ⟨(vi h2).symm,(vi h1).symm⟩
      · exact Or.inr ⟨(vi h1).symm,(vi h2).symm⟩
      · exact Or.inl ⟨(vi h2).symm,(vi h1).symm⟩
    rw [if_neg ne,zero_mul]
  · simp

end
end ContactCount

namespace ContactCount
open Finset ContactTurns
noncomputable section
variable {X J : Type} {a b : J → X} {p : X → ℂ} {c : J → ℝ}

def sign (p : X → ℂ) (i j : X) : ℝ := if ‖p i - p j‖ = 1 then 1 else -1

lemma sign_swap (p : X → ℂ) (i j) : sign p i j = sign p j i := by
  unfold sign; rw [norm_sub_rev]

def spring (p : X → ℂ) (z : X → ℂ) (i j) := sign p i j * ‖z i - z j‖^2

lemma spring_sym (p z : X → ℂ) (i j) : spring p z i j = spring p z j i := by
  rw [spring,spring,sign_swap,norm_sub_rev]

lemma bar_flip (a b c d : ℂ) : dot (a-b) (c-d) = dot (b-a) (d-c) := by
  simp only [dot,Complex.sub_re,Complex.sub_im]; ring

variable {P : X → Prop} {D E : Finset (Subtype P × Subtype P)}
  {w : J → ℝ} {R : ℝ}

def extend (P : X → Prop) [DecidablePred P] (z : Subtype P → ℂ) (i : X) :=
  if h : P i then z ⟨i,h⟩ else 0

lemma component_constant {x : X} (v : {y // Conn (linked a b w) x y} → ℂ)
    (flat : ∀ i j : {y // Conn (linked a b w) x y}, linked a b w i.val j.val → v i = v j) :
    ∀ i j, v i = v j := by
  let root : {y // Conn (linked a b w) x y} := ⟨x,Conn.refl _ _⟩
  have he (i) : v root = v i := by
    refine i.property (fun t => ∀ h : Conn (linked a b w) x t, v root = v ⟨t,h⟩) (fun _ => rfl) ?_ i.property
    intro u s _ _ e h hs
    have hu := hs.step (link_rev e)
    exact (h hu).trans (flat _ _ e)
  exact fun i j => (he i).symm.trans (he j)

lemma move_from_half [DecidablePred P]
    (H : Half D E) (hd : ∀ i j : Subtype P, touch D i j ↔ linked a b w i.val j.val)
    (closed : ∀ i j, linked a b w i j → (P i ↔ P j))
    (v : Subtype P → ℂ)
    (h : ∀ e : E, dot (p e.val.1.val - p e.val.2.val) (v e.val.1 - v e.val.2) = 0)
    (j) (hj : 0 < w j) :
    dot (p (a j)-p (b j)) (extend P v (a j)-extend P v (b j)) = 0 := by
  have he := forward_link a b hj
  have iff := closed _ _ he
  by_cases ha : P (a j)
  · have hb := iff.mp ha
    obtain ⟨e,hs⟩ := H.exists_edge ((hd ⟨a j,ha⟩ ⟨b j,hb⟩).mpr he)
    have hh := h e
    simp only [extend,dif_pos ha,dif_pos hb]
    rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩
    · rwa [h1,h2] at hh
    rw [bar_flip]; rwa [h1,h2] at hh
  have hb : ¬P (b j) := mt iff.mpr ha
  simp [extend,ha,hb,dot]

variable [Fintype J]

lemma value_from_half [DecidablePred P] (H : Half D E) (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ i j : Subtype P, touch D i j ↔ linked a b w i.val j.val)
    (closed : ∀ i j, linked a b w i j → (P i ↔ P j)) (p : X → ℂ)
    (v : Subtype P → ℂ) :
    moment (fun e : E => e.val.1) (fun e : E => e.val.2)
      (fun e => coeff a b w e.val.1.val e.val.2.val * sign p e.val.1.val e.val.2.val) v v =
      ∑ j, w j * spring p (extend P v) (a j) (b j) := by
  have he (j) (hj : 0 < w j) (hn : spring p (extend P v) (a j) (b j) ≠ 0) :
      ∃ s t : Subtype P, touch D s t ∧ a j = s.val ∧ b j = t.val := by
    have h := forward_link a b hj
    have iff := closed _ _ h
    by_cases ha : P (a j)
    · exact ⟨⟨_,ha⟩,⟨_,iff.mp ha⟩,(hd _ _).mpr h,rfl,rfl⟩
    have hb : ¬P (b j) := mt iff.mpr ha
    simp [spring,extend,ha,hb] at hn
  rw [← accumulate H Subtype.val Subtype.val_injective hw _ (spring_sym p (extend P v)) he]
  unfold moment
  apply sum_congr rfl
  intro e _
  rw [dot_self,spring,mul_assoc]
  simp only [extend,dif_pos e.val.1.property,dif_pos e.val.2.property,bar]

end
end ContactCount

namespace ContactCount
open Finset ContactTurns
noncomputable section
variable {X J : Type} {a b : J → X} {p : X → ℂ} {c : J → ℝ}

theorem motion [Fintype X] [Fintype J] {w : J → ℝ} {R : ℝ} (L : Layout p R)
    (edge : ∀ j, ‖p (a j)-p (b j)‖ = 1 ∨ ‖p (a j)-p (b j)‖ = R)
    (hw : ∀ j, 0 ≤ w j) (loaded : ∃ j, 0 < w j)
    (psd : ∀ z, 0 ≤ ∑ j, w j * spring p z (a j) (b j)) :
    ∃ z, (∀ j, 0 < w j → dot (p (a j)-p (b j)) (z (a j)-z (b j)) = 0) ∧
      0 < ∑ j, w j * spring p z (a j) (b j) := by
  classical
  obtain ⟨j,hj⟩ := loaded
  let P := Conn (linked a b w) (a j)
  let Y := Subtype P
  let D := (univ : Finset (Y × Y)).filter fun e => linked a b w e.1.val e.2.val
  let q := fun i : Y => p i.val
  let root : Y := ⟨a j,Conn.refl _ _⟩
  let tip : Y := ⟨b j,root.property.step (forward_link a b hj)⟩
  have lq : Layout q R := L.restrict Subtype.val_injective
  have hd (i k : Y) : touch D i k ↔ linked a b w i.val k.val := by simp [touch,D]
  have cl (i k) (h : linked a b w i k) : P i ↔ P k :=
    ⟨fun f => f.step h,fun f => f.step (link_rev h)⟩
  have active : Active q R D := by
    refine ⟨fun i k h => (hd k i).mpr (link_rev ((hd i k).mp h)),?_⟩
    intro i k h
    obtain ⟨e,_,h'⟩ := (hd i k).mp h
    change ‖p i.val-p k.val‖ = 1 ∨ ‖p i.val-p k.val‖ = R
    rcases h' with ⟨e1,e2⟩|⟨e1,e2⟩
    · rw [← e1,← e2]; exact edge e
    rw [norm_sub_rev,← e1,← e2]; exact edge e
  have hrt : root ≠ tip := active.distinct lq ((hd root tip).mpr (forward_link a b hj))
  have card : 2 ≤ Fintype.card Y := by
    have h := card_le_univ ({root,tip} : Finset Y)
    simpa [hrt] using h
  obtain ⟨E,H⟩ := half_exists active.rev (fun _ _ h => active.distinct lq h)
  let s (e : E) := e.val.1
  let t (e : E) := e.val.2
  let k (e : E) := coeff a b w (s e).val (t e).val * sign p (s e).val (t e).val
  have nz (e) : bar s t q e ≠ 0 :=
    sub_ne_zero.mpr (lq.inj.ne (active.distinct lq (H.plus e)))
  have nc (e) : k e ≠ 0 := by
    refine mul_ne_zero (coeff_pos hw ((hd _ _).mp (H.plus e))).ne' ?_
    unfold sign
    split <;> norm_num
  have eq (z : Y → ℂ) : moment s t k z z =
      ∑ i, w i * spring p (extend P z) (a i) (b i) := value_from_half H hw hd cl p z
  have pos (z) : 0 ≤ moment s t k z z := (eq z).symm ▸ psd (extend P z)
  have con (v : Y → ℂ) (h : ∀ e, v (s e) = v (t e)) : ∀ i j, v i = v j := by
    apply component_constant v
    intro i l hi
    obtain ⟨e,he⟩ := H.exists_edge ((hd i l).mpr hi)
    have h' : v e.val.1 = v e.val.2 := h e
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h'
    exact h'.symm
  have count : Fintype.card E + 2 < 2 * Fintype.card Y := by
    have hh := sparse lq active card
    rw [H.card] at hh
    rw [Fintype.card_coe]
    omega
  obtain ⟨z,hz,hpos⟩ := detection nz nc pos con count root
  exact ⟨extend P z,move_from_half H hd cl z (fun e => congrFun hz e),(eq z) ▸ hpos⟩

open scoped RealInnerProductSpace

lemma back_dot (i j : Plane) (v w : ℂ) :
    ⟪i-j,embed.symm v-embed.symm w⟫ = dot (embed i - embed j) (v-w) := by
  rw [← embed.inner_map_map,map_sub,map_sub,embed.apply_symm_apply,embed.apply_symm_apply]
  linarith only [norm_sub_sq_real (embed i - embed j) (v-w),sub_sq (embed i - embed j) (v-w)]

lemma back_energy (v w : ℂ) :
    ⟪embed.symm v-embed.symm w,embed.symm v-embed.symm w⟫ = ‖v-w‖^2 := by
  rw [real_inner_self_eq_norm_sq,← map_sub,LinearIsometryEquiv.norm_map]

end
end ContactCount

open ContactTurns ContactCount
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro A sep free D hd unique S hS V d σ B R stress T hT full
  have far (i j k : A) (hij : dist i.val j.val = D) (hik : dist i.val k.val = D) : j = k := by
    apply Subtype.ext
    by_contra hn
    exact unique ⟨_,i.property,_,j.property,_,k.property,hn,hij,hik⟩
  have bound (i j : A) : dist i.val j.val ≤ D :=
    Metric.dist_le_diam_of_mem (Set.Finite.isBounded A.finite_toSet) i.property j.property
  have hsep (i j : A) (ne : i ≠ j) : 1 ≤ dist i.val j.val :=
    sep _ i.property _ j.property (fun e => ne (Subtype.ext e))
  let p := fun i : A => embed i.val
  let a := fun e : S => e.val.1
  let b := fun e : S => e.val.2
  have deq (i j : A) : ‖p i - p j‖ = dist i.val j.val := norm_embed _ _
  have G : Layout p D := by
    refine ⟨fun i j ne => (deq i j).symm ▸ hsep i j ne,?_,hd,?_,?_⟩
    · intro i j k h h' h''
      rw [deq] at h h' h''
      exact free ⟨_,i.property,_,j.property,_,k.property,h,h'',h'⟩
    · intro i j; rw [deq]; exact bound _ _
    · intro i j k h h'
      rw [deq] at h h'
      exact far i j k h h'
  have edge (e : S) : ‖p (a e)-p (b e)‖ = 1 ∨ ‖p (a e)-p (b e)‖ = D := by
    rw [deq]; exact hS _ e.property
  choose f hf using fun i : T => full i.val i.property
  let w (e : S) := ∑ i : T, f i e
  have hw : stress T w := by
    refine ⟨fun e => Finset.sum_nonneg fun i _ => (hf i).1.1 e,
      fun e he => Finset.sum_eq_zero fun i _ => (hf i).1.2.1 e he,?_⟩
    intro x
    simp only [w,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => (hf i).1.2.2 x
  have pos (e) (he : e ∈ T) : 0 < w e :=
    Finset.sum_pos' (fun i _ => (hf i).1.1 e) ⟨⟨e,he⟩,Finset.mem_univ _,(hf ⟨e,he⟩).2⟩
  obtain ⟨i,hi⟩ := hT
  let back := fun (z : A → ℂ) (j : A) => embed.symm (z j)
  have he (z : A → ℂ) (e : S) : B e (back z) (back z) = spring p z (a e) (b e) := by
    change (if dist (a e).val (b e).val = 1 then 1 else -1) *
      ⟪embed.symm (z (a e))-embed.symm (z (b e)),embed.symm (z (a e))-embed.symm (z (b e))⟫ = _
    rw [back_energy,spring,ContactCount.sign,deq]
  have psd (z) : 0 ≤ ∑ e, w e * spring p z (a e) (b e) := by
    simp only [← he]
    exact signed_energy (fun i : A => i.val) (by linarith : 0 < D)
      hsep bound far a b (fun e => hS _ e.property) w hw.1 hw.2.2 (back z)
  obtain ⟨z,hz,hp⟩ := motion G edge hw.1 ⟨i,pos _ hi⟩ psd
  refine ⟨w,back z,hw,?_,?_⟩
  · intro j hj
    change 2 * (σ j * ⟪(a j).val-(b j).val,embed.symm (z (a j))-embed.symm (z (b j))⟫) = 0
    rw [back_dot,show dot (embed (a j).val-embed (b j).val) (z (a j)-z (b j)) = 0
      from hz j (pos j hj),mul_zero,mul_zero]
  · simpa only [he] using hp
