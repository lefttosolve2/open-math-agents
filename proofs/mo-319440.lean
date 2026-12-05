import OMAStatements.S_mo_319440
import Mathlib

namespace G3K

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  (g : V ≃ₗ[A] Module.Dual A V) (d : V → A → A) (b : V → V → V)

structure Hyp : Prop where
  hs : ∀ x y, g x y = g y x
  d1 : ∀ x y f, d (x+y) f = d x f + d y f
  d2 : ∀ (f : A) x h, d (f • x) h = f * d x h
  d3 : ∀ x f h, d x (f+h) = d x f + d x h
  d4 : ∀ x f h, d x (f*h) = d x f * h + f * d x h
  b1 : ∀ x y z, b (x+y) z = b x z + b y z
  b2 : ∀ x y, b x y = - b y x
  b3 : ∀ (f : A) x y, b (f • x) y = f • b x y - d y f • x

def K (x y z : V) : A :=
  d x (g y z) + d y (g z x) - d z (g x y) + g (b x y) z - g (b y z) x + g (b z x) y

variable {g d b}

lemma b1' (h : Hyp g d b) (x y z : V) : b x (y+z) = b x y + b x z := by
  rw [h.b2 x (y+z), h.b1 y z x, h.b2 y x, h.b2 z x]; abel

lemma b3' (h : Hyp g d b) (f : A) (x y : V) : b x (f • y) = f • b x y + d x f • y := by
  rw [h.b2 x (f • y), h.b3 f y x, h.b2 y x, smul_neg]; abel

lemma K_add_z (h : Hyp g d b) (x y z z' : V) :
    K g d b x y (z + z') = K g d b x y z + K g d b x y z' := by
  simp only [K, map_add, LinearMap.add_apply, h.d1, h.d3, h.b1, b1' h]
  ring

lemma K_smul_z (h : Hyp g d b) (f : A) (x y z : V) :
    K g d b x y (f • z) = f * K g d b x y z := by
  simp only [K, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, h.d2, h.d4, h.b3, b3' h]
  rw [h.hs z y]; ring

lemma K1 (h : Hyp g d b) (x x' y z : V) :
    K g d b (x + x') y z = K g d b x y z + K g d b x' y z := by
  simp only [K, map_add, LinearMap.add_apply, h.d1, h.d3, h.b1, b1' h]
  ring

lemma K2 (h : Hyp g d b) (f : A) (x y z : V) :
    K g d b (f • x) y z = f * K g d b x y z := by
  simp only [K, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, h.d2, h.d4, h.b3, b3' h]
  rw [h.hs z x]; ring

lemma K3 (h : Hyp g d b) (x y y' z : V) :
    K g d b x (y + y') z = K g d b x y z + K g d b x y' z := by
  simp only [K, map_add, LinearMap.add_apply, h.d1, h.d3, h.b1, b1' h]
  ring

lemma K4 (h : Hyp g d b) (f : A) (x y z : V) :
    K g d b x (f • y) z = f * K g d b x y z + 2 * d x f * g y z := by
  simp only [K, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, h.d2, h.d4, h.b3, b3' h]
  rw [h.hs y x]; ring

lemma K5 (h : Hyp g d b) (x y z : V) :
    K g d b x y z - K g d b y x z = 2 * g (b x y) z := by
  simp only [K]
  rw [h.hs z x, h.hs z y, h.hs y x, h.b2 y x, h.b2 z y, h.b2 z x]
  simp only [map_neg, LinearMap.neg_apply]
  ring

lemma K6 (h : Hyp g d b) (x y z : V) :
    K g d b x y z + K g d b x z y = 2 * d x (g y z) := by
  simp only [K]
  rw [h.hs z x, h.hs z y, h.hs y x, h.b2 y x, h.b2 z y, h.b2 z x]
  simp only [map_neg, LinearMap.neg_apply]
  ring

def phi (h : Hyp g d b) (c : A) (x y : V) : Module.Dual A V where
  toFun z := c * K g d b x y z
  map_add' z z' := by rw [K_add_z h]; ring
  map_smul' f z := by
    rw [K_smul_z h]; simp only [RingHom.id_apply, smul_eq_mul]; ring

noncomputable def C (h : Hyp g d b) (c : A) (x y : V) : V := g.symm (phi h c x y)

lemma gC (h : Hyp g d b) (c : A) (x y z : V) :
    g (C h c x y) z = c * K g d b x y z := by
  unfold C
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma ext_g (g : V ≃ₗ[A] Module.Dual A V) {u v : V} (H : ∀ z, g u z = g v z) : u = v :=
  g.injective (LinearMap.ext H)

end G3K

open G3K in
theorem OMA.solution : type_of% @OMA.S_mo_319440.main := by
  intro A V _ _ _ _ g hs d b hd1 hd2 hd3 hd4 hb1 hb2 hb3
  have h : Hyp g d b := ⟨hs, hd1, hd2, hd3, hd4, hb1, hb2, hb3⟩
  obtain ⟨c, hc⟩ : ∃ c : A, 2 * c = 1 := by
    refine ⟨algebraMap ℂ A (1/2), ?_⟩
    have h2 : (2 : A) = algebraMap ℂ A 2 := (map_ofNat (algebraMap ℂ A) 2).symm
    rw [h2, ← map_mul]
    have : (2 : ℂ) * (1/2) = 1 := by norm_num
    rw [this, map_one]
  refine ⟨C h c, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y z
    apply ext_g g; intro w
    simp only [map_add, LinearMap.add_apply, gC, K1 h]
    ring
  · intro f x y
    apply ext_g g; intro w
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, gC, K2 h]
    ring
  · intro x y z
    apply ext_g g; intro w
    simp only [map_add, LinearMap.add_apply, gC, K3 h]
    ring
  · intro f x y
    apply ext_g g; intro w
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, gC,
      K4 h]
    linear_combination (d x f * g y w) * hc
  · intro x y
    apply ext_g g; intro w
    simp only [map_sub, LinearMap.sub_apply, gC]
    have := K5 h x y w
    linear_combination c * this + (g (b x y) w) * hc
  · intro x y z
    rw [hs y (C h c x z), gC, gC]
    have := K6 h x y z
    linear_combination (-c) * this - d x (g y z) * hc
  · rintro C' ⟨-, -, -, -, q5, q6⟩
    funext x y
    apply ext_g g; intro z
    rw [gC]
    have e1 := q6 x y z
    have e2 := q6 y z x
    have e3 := q6 z x y
    have t1 : g (b x y) z = g (C' x y) z - g (C' y x) z := by
      rw [← q5 x y, map_sub, LinearMap.sub_apply]
    have t2 : g (b y z) x = g (C' y z) x - g (C' z y) x := by
      rw [← q5 y z, map_sub, LinearMap.sub_apply]
    have t3 : g (b z x) y = g (C' z x) y - g (C' x z) y := by
      rw [← q5 z x, map_sub, LinearMap.sub_apply]
    have s1 := hs y (C' x z)
    have s2 := hs z (C' y x)
    have s3 := hs x (C' z y)
    simp only [K]
    linear_combination (-c) * e1 - c * e2 + c * e3 - c * t1 + c * t2 - c * t3 - c * s1 - c * s2 + c * s3 - (g (C' x y) z) * hc
