import OMAStatements.S_mo_207633
import Mathlib
open OMA.S_mo_207633
open scoped Pointwise

def carry (n a r : ℤ) : ZMod 2 := ((r+a)/n-r/n : ℤ)

lemma carry_add (n a b r : ℤ) :
    carry n a r + carry n b (r+a) = carry n (a+b) r := by
  simp only [carry, Int.cast_sub]
  rw [← add_assoc r a b]
  ring

structure Motion (n : ℤ) where
  x : ℤ
  y : ℤ
  f : ℤ → ℤ → ZMod 2
  periodic : ∀ r s, f (r+n) s = f r s
  lower : ∃ L : ℤ, ∀ r s, s ≤ L → f r s = carry n x r
  upper : ∃ H : ℤ, ∀ r s, H ≤ s → f r s = 0

lemma motion_ext {n : ℤ} {a b : Motion n}
    (hx : a.x = b.x) (hy : a.y = b.y) (hf : a.f = b.f) : a = b := by
  cases a
  cases b
  simp_all

instance {n : ℤ} : One (Motion n) :=
  ⟨⟨0, 0, fun _ _ => 0, by simp, ⟨0, by simp [carry]⟩, ⟨0, by simp⟩⟩⟩

instance {n : ℤ} : Mul (Motion n) :=
  ⟨fun a b =>
    ⟨a.x+b.x, a.y+b.y, fun r s => a.f r s + b.f (r+a.x) (s+a.y), by
      intro r s
      rw [a.periodic, show r+n+a.x = r+a.x+n by ring, b.periodic], by
      obtain ⟨L,hL⟩ := a.lower
      obtain ⟨M,hM⟩ := b.lower
      refine ⟨min L (M-a.y), ?_⟩
      intro r s hs
      rw [hL _ _ (le_trans hs (min_le_left _ _)),
        hM _ _ (by have := le_trans hs (min_le_right L (M-a.y)); omega), carry_add], by
      obtain ⟨L,hL⟩ := a.upper
      obtain ⟨M,hM⟩ := b.upper
      refine ⟨max L (M-a.y), ?_⟩
      intro r s hs
      rw [hL _ _ (le_trans (le_max_left _ _) hs),
        hM _ _ (by have := le_trans (le_max_right L (M-a.y)) hs; omega), add_zero]⟩⟩

instance {n : ℤ} : Inv (Motion n) :=
  ⟨fun a =>
    ⟨-a.x, -a.y, fun r s => -a.f (r-a.x) (s-a.y), by
      intro r s
      rw [show r+n-a.x = r-a.x+n by ring, a.periodic], by
      obtain ⟨L,hL⟩ := a.lower
      refine ⟨L+a.y, ?_⟩
      intro r s hs
      rw [hL _ _ (by omega)]
      simp [carry, sub_eq_add_neg, add_comm, add_left_comm], by
      obtain ⟨H,hH⟩ := a.upper
      exact ⟨H+a.y, fun r s hs => by rw [hH _ _ (by omega), neg_zero]⟩⟩⟩

instance {n : ℤ} : Group (Motion n) :=
  Group.ofLeftAxioms (by
    intro a b c
    apply motion_ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · funext r s
      change (_ + _) + _ = _ + (_ + _)
      simp only [add_assoc]
      rfl) (by
    intro a
    apply motion_ext
    · exact zero_add _
    · exact zero_add _
    · funext r s
      change 0 + a.f (r+0) (s+0) = _
      simp) (by
    intro a
    apply motion_ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · funext r s
      change -a.f (r-a.x) (s-a.y) + a.f (r + -a.x) (s + -a.y) = 0
      simp only [sub_eq_add_neg, neg_add_cancel])

lemma ediv_period (r n : ℤ) (hn : n ≠ 0) : (r+n)/n = r/n+1 := by
  simpa using Int.add_mul_ediv_right r 1 hn

def motionGen (n : ℤ) (hn : n ≠ 0) (a b : ℤ) : Motion n :=
  ⟨a, b, fun r s => if s ≤ 0 then carry n a r else 0, by
    intro r s
    congr 1
    unfold carry
    rw [show r+n+a = r+a+n by ring, ediv_period _ _ hn, ediv_period _ _ hn]
    congr 1
    ring, ⟨0, by intro r s hs; simp [hs]⟩, ⟨1, by intro r s hs; simp [show ¬ s ≤ 0 by omega]⟩⟩

def motionX (n : ℤ) : Motion n →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.x
  map_one' := rfl
  map_mul' _ _ := rfl

def motionY (n : ℤ) : Motion n →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.y
  map_one' := rfl
  map_mul' _ _ := rfl

lemma motion_square {n : ℤ} (u v t : Motion n) (h : u*v*u⁻¹*v⁻¹=t^2) :
    u*v=v*u := by
  rw [pow_two] at h
  have hx := congrArg (fun a : Motion n => a.x) h
  have hy := congrArg (fun a : Motion n => a.y) h
  change u.x+v.x + -u.x + -v.x = t.x+t.x at hx
  change u.y+v.y + -u.y + -v.y = t.y+t.y at hy
  have htx : t.x=0 := by omega
  have hty : t.y=0 := by omega
  have ht : t*t=1 := by
    apply motion_ext
    · change t.x+t.x=0
      omega
    · change t.y+t.y=0
      omega
    · funext r s
      change t.f r s + t.f (r+t.x) (s+t.y) = 0
      rw [htx, hty, add_zero, add_zero, ← two_mul]
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hh := congrArg (fun a => a * v * u) (h.trans ht)
  simpa [mul_assoc] using hh

lemma motion_noncomm {n : ℤ} (hn : n ≠ 0) (u v : Motion n)
    (hx : u.x=n) (hy : u.y=0) (hv : v.y ≠ 0) : u*v ≠ v*u := by
  intro h
  have hf (r s : ℤ) : u.f r s = u.f (r+v.x) (s+v.y) := by
    have hh := congrArg (fun a : Motion n => a.f r s) h
    change u.f r s + v.f (r+u.x) (s+u.y) = v.f r s + u.f (r+v.x) (s+v.y) at hh
    rw [hx, hy, add_zero, v.periodic, add_comm (v.f r s)] at hh
    exact add_right_cancel hh
  have hr (m : ℕ) (r s : ℤ) : u.f r s = u.f (r+m*v.x) (s+m*v.y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, hf (r+m*v.x) (s+m*v.y)]
      push_cast
      congr 1 <;> ring
  obtain ⟨L,hL⟩ := u.lower
  obtain ⟨H,hH⟩ := u.upper
  have low (r s : ℤ) (hs : s ≤ L) : u.f r s = 1 := by
    rw [hL _ _ hs, hx, carry, ediv_period _ _ hn]
    simp
  by_cases hp : 0 < v.y
  · let m := (H-L).toNat
    have hm : H ≤ L + (m : ℤ)*v.y := by
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ v.y by omega) (Int.natCast_nonneg m)
      rw [mul_one] at hh
      dsimp [m] at *
      omega
    have hh := hr m 0 L
    rw [low _ _ le_rfl, hH _ _ hm] at hh
    exact one_ne_zero hh
  · let m := (H-L).toNat
    have hm : H + (m : ℤ)*v.y ≤ L := by
      have hh := mul_le_mul_of_nonneg_left (show v.y ≤ -1 by omega) (Int.natCast_nonneg m)
      rw [mul_neg_one] at hh
      dsimp [m] at *
      omega
    have hh := hr m 0 H
    rw [hH _ _ le_rfl, low _ _ hm] at hh
    exact zero_ne_one hh

def expt (f : Fin 2 → ℤ) (w : FreeGroup (Fin 2)) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun i => Multiplicative.ofAdd (f i)) w)

@[simp] lemma expt_of (f : Fin 2 → ℤ) (i : Fin 2) : expt f (FreeGroup.of i) = f i := by
  simp [expt]

@[simp] lemma expt_mul (f : Fin 2 → ℤ) (a b : FreeGroup (Fin 2)) :
    expt f (a*b) = expt f a + expt f b := by
  simp [expt]

@[simp] lemma expt_inv (f : Fin 2 → ℤ) (a : FreeGroup (Fin 2)) :
    expt f a⁻¹ = -expt f a := by
  simp [expt]

@[simp] lemma expt_one (f : Fin 2 → ℤ) : expt f 1 = 0 := by
  simp [expt]

def ax (i : Fin 2) : ℤ := if i=0 then 1 else 0
def ay (i : Fin 2) : ℤ := if i=0 then 0 else 1

lemma expt_det (a b : ℤ) (w : FreeGroup (Fin 2)) :
    expt (fun i => a*ay i-b*ax i) w = a*expt ay w-b*expt ax w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => simp
  | inv_of i ih => simp only [expt_inv, ih]; ring
  | mul u v hu hv => simp only [expt_mul, hu, hv]; ring

lemma lift_motion_x (n : ℤ) (hn : n ≠ 0) (f g : Fin 2 → ℤ) (w : FreeGroup (Fin 2)) :
    (FreeGroup.lift (fun i => motionGen n hn (f i) (g i)) w).x = expt f w := by
  have hh : (motionX n).comp (FreeGroup.lift (fun i => motionGen n hn (f i) (g i))) =
      FreeGroup.lift (fun i => Multiplicative.ofAdd (f i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [motionX, motionGen]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hh w)

lemma lift_motion_y (n : ℤ) (hn : n ≠ 0) (f g : Fin 2 → ℤ) (w : FreeGroup (Fin 2)) :
    (FreeGroup.lift (fun i => motionGen n hn (f i) (g i)) w).y = expt g w := by
  have hh : (motionY n).comp (FreeGroup.lift (fun i => motionGen n hn (f i) (g i))) =
      FreeGroup.lift (fun i => Multiplicative.ofAdd (g i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [motionY, motionGen]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hh w)

lemma free_obstruction (x y z t : FreeGroup (Fin 2)) :
    let u := x^3 * FreeGroup.of 0
    let v := y⁻¹ * z^3 * FreeGroup.of 1 * y
    u*v*u⁻¹*v⁻¹ ≠ t^2 := by
  dsimp only
  intro he
  let u := x^3 * FreeGroup.of (0 : Fin 2)
  let v := y⁻¹ * z^3 * FreeGroup.of (1 : Fin 2) * y
  let n := expt ax u
  let b := expt ay u
  have hu₁ : n = 3*expt ax x+1 := by simp [n, u, pow_succ, ax]; ring
  have hu₂ : b = 3*expt ay x := by simp [b, u, pow_succ, ay]; ring
  have hv₁ : expt ax v = 3*expt ax z := by simp [v, pow_succ, ax]; ring
  have hv₂ : expt ay v = 3*expt ay z+1 := by simp [v, pow_succ, ay]; ring
  have hn : n ≠ 0 := by omega
  have hd : n*expt ay v-b*expt ax v ≠ 0 := by
    intro hh
    have hh' := congrArg (fun i : ℤ => (i : ZMod 3)) hh
    have hz : (3 : ZMod 3) = 0 := by decide
    simp [hu₁, hu₂, hv₁, hv₂, Int.cast_add, Int.cast_mul, hz] at hh'
  let g := fun i => n*ay i-b*ax i
  let F := FreeGroup.lift (fun i => motionGen n hn (ax i) (g i))
  have hE : F u * F v * (F u)⁻¹ * (F v)⁻¹ = (F t)^2 := by
    change u*v*u⁻¹*v⁻¹=t^2 at he
    simpa only [map_mul, map_inv, map_pow] using congrArg F he
  refine motion_noncomm hn _ _ ?_ ?_ ?_ (motion_square _ _ _ hE)
  · exact lift_motion_x n hn ax g u
  · rw [show (F u).y = expt g u from lift_motion_y n hn ax g u, expt_det]
    change n*b-b*n=0
    ring
  · rw [show (F v).y = expt g v from lift_motion_y n hn ax g v, expt_det]
    exact hd

def alternateWord : FreeGroup (Fin 5 ⊕ Fin 2) :=
  let x := FreeGroup.of (Sum.inl 0)
  let y := FreeGroup.of (Sum.inl 1)
  let z := FreeGroup.of (Sum.inl 2)
  let t := FreeGroup.of (Sum.inl 3)
  let a := FreeGroup.of (Sum.inr 0)
  let b := FreeGroup.of (Sum.inr 1)
  let u := x^3*a
  let v := y⁻¹*z^3*b*y
  u*v*u⁻¹*v⁻¹*(t^2)⁻¹

lemma alternate_eval {G : Type} [Group G] (φ : FreeGroup (Fin 2) →* G)
    (w : Fin 5 → G) :
    eval alternateWord φ w = 1 ↔
      let u := w 0 ^ 3 * φ (FreeGroup.of 0)
      let v := (w 1)⁻¹ * w 2 ^ 3 * φ (FreeGroup.of 1) * w 1
      u*v*u⁻¹*v⁻¹=w 3 ^ 2 := by
  simp [eval, alternateWord, mul_inv_eq_one]

lemma split_three (N : ℕ) (hN : 0 < N) :
    ∃ n r : ℕ, N = 3^n*r ∧ r % 3 ≠ 0 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : 3 ∣ N
    · obtain ⟨k,hk⟩ := h
      have hk₁ : k < N := by omega
      have hk₂ : 0 < k := by omega
      obtain ⟨n,r,hr,hm⟩ := ih k hk₁ hk₂
      refine ⟨n+1,r,?_,hm⟩
      rw [hk, hr, pow_succ]
      ring
    · exact ⟨0,N,by simp, by exact fun hm => h (Nat.dvd_of_mod_eq_zero hm)⟩

lemma sylow_cube {G : Type} [Group G] [Finite G] (g : G) :
    ∃ x : G, ∃ P : Sylow 3 G, x^3*g ∈ P := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n,r,hr,hm⟩ := split_three (orderOf g) (orderOf_pos g)
  let j : ℕ := if r % 3 = 1 then 1 else 2
  have hj : (j*r)%3=1 := by
    dsimp [j]
    split <;> omega
  have hh : ((j*r)/3)*3+1=j*r := by omega
  let x := g^((j*r)/3)
  have he : x^3*g=g^(j*r) := by
    dsimp [x]
    rw [← pow_mul, ← pow_succ, hh]
  have hp : (x^3*g)^(3^n)=1 := by
    rw [he, ← pow_mul, show j*r*3^n=j*(3^n*r) by ring, ← hr, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow]
  let w := x^3*g
  have hs : IsPGroup 3 (Subgroup.zpowers w) := by
    intro b
    refine ⟨n, ?_⟩
    apply Subtype.ext
    change (b : G) ^ (3 ^ n) = 1
    obtain ⟨k,hk⟩ := b.property
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp, one_zpow]
  obtain ⟨P,hP⟩ := hs.exists_le_sylow
  exact ⟨x,P,hP (Subgroup.mem_zpowers w)⟩

lemma finite_equation {G : Type} [Group G] [Finite G] (a b : G) :
    ∃ x y z t : G,
      let u := x^3*a
      let v := y⁻¹*z^3*b*y
      u*v*u⁻¹*v⁻¹=t^2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x,P,hP⟩ := sylow_cube a
  obtain ⟨z,Q,hQ⟩ := sylow_cube b
  obtain ⟨y,hy⟩ := MulAction.exists_smul_eq G P Q
  have hv : y⁻¹*(z^3*b)*y ∈ P := by
    change z^3*b ∈ (Q : Set G) at hQ
    have hs := @Sylow.coe_smul 3 G _ y P
    rw [hy] at hs
    rw [hs] at hQ
    change z^3*b ∈ (P : Subgroup G).map (MulAut.conj y).toMonoidHom at hQ
    obtain ⟨w, hw, he⟩ := hQ
    change y*w*y⁻¹ = z^3*b at he
    rw [← he]
    simpa [mul_assoc] using hw
  let u : P := ⟨x^3*a,hP⟩
  let v : P := ⟨y⁻¹*(z^3*b)*y,hv⟩
  let c := u*v*u⁻¹*v⁻¹
  obtain ⟨n,hn⟩ := P.isPGroup' c
  have ho : Odd (3^n) := (show Odd (3 : ℕ) by decide).pow
  obtain ⟨k,hk⟩ := ho
  have hs : (c^(k+1))^2=c := by
    rw [← pow_mul, show (k+1)*2=3^n+1 by omega, pow_succ, hn, one_mul]
  refine ⟨x,y,z,((c^(k+1) : P) : G),?_⟩
  have hh := congrArg (fun w : P => (w : G)) hs
  simpa [c,u,v,mul_assoc] using hh.symm

theorem OMA.solution : type_of% @OMA.S_mo_207633.main := by
  refine ⟨5,2,alternateWord,⟨?_,?_⟩,?_⟩
  · intro G _ _ φ _
    obtain ⟨x,y,z,t,h⟩ := finite_equation (φ (FreeGroup.of 0)) (φ (FreeGroup.of 1))
    refine ⟨![x,y,z,t,1], (alternate_eval φ _).2 ?_⟩
    simpa using h
  · rintro ⟨w,hw⟩
    exact free_obstruction (w 0) (w 1) (w 2) (w 3)
      ((alternate_eval _ _).1 hw)
  · exact id
