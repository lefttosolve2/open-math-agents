import OMAStatements.S_mo_278816
import Mathlib

namespace OMA.MO278816

open OMA.S_mo_278816

open OMA.S_mo_278816

theorem l_sa {K : Type} [CommRing K] (a b : K) : a - b + b = a := by ring

theorem l_as {K : Type} [CommRing K] (a b : K) : a + b - b = a := by ring

theorem partOne (K : Type) [CommRing K] (hK : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) :
    (∀ x y : K, x * y = 0 ↔ y = 0 ∨ x = 0) ∧
    (∀ x y : K, (y = 0 ∧ x = 0) ↔ (x, y) = (0, 0)) ∧
    (∀ t t_inv : K, t * t_inv = 1 →
      ∃ (toGm : K × K → K × K) (ofGm : K × K → K × K),
        (∀ p : K × K, p.1 * p.2 = t → (toGm p).1 * (toGm p).2 = 1) ∧
        (∀ q : K × K, q.1 * q.2 = 1 → (ofGm q).1 * (ofGm q).2 = t) ∧
        (∀ p : K × K, p.1 * p.2 = t → ofGm (toGm p) = p) ∧
        (∀ q : K × K, q.1 * q.2 = 1 → toGm (ofGm q) = q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      rcases hK x y h with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h | h)
      · rw [h, mul_zero]
      · rw [h, zero_mul]
  · intro x y
    constructor
    · rintro ⟨hy, hx⟩
      rw [hx, hy]
    · intro h
      exact ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
  · intro t t_inv ht
    refine ⟨fun p => (p.1, p.2 * t_inv), fun q => (q.1, q.2 * t), ?_, ?_, ?_, ?_⟩
    · intro p hp
      show p.1 * (p.2 * t_inv) = 1
      rw [← mul_assoc, hp, ht]
    · intro q hq
      show q.1 * (q.2 * t) = t
      rw [← mul_assoc, hq, one_mul]
    · intro p _
      have e : p.2 * t_inv * t = p.2 := by
        rw [mul_assoc, mul_comm t_inv t, ht, mul_one]
      exact Prod.ext rfl e
    · intro q _
      have e : q.2 * t * t_inv = q.2 := by
        rw [mul_assoc, ht, mul_one]
      exact Prod.ext rfl e

theorem partThree (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (N : V →ₗ[R] V) (Wm1 W0 : V → Prop)
    (_h1 : ∀ v, N (N v) = 0) (h2 : ∀ v, Wm1 (N v)) (h3 : ∀ v, W0 v → N v = 0)
    (h4 : ∀ u v, N u = N v → W0 (u - v)) (h5 : ∀ w, Wm1 w → ∃ v, N v = w) :
    (∀ w, Wm1 w ↔ ∃ v, N v = w) ∧ (∀ v, W0 v ↔ N v = 0) := by
  constructor
  · intro w
    constructor
    · exact h5 w
    · rintro ⟨v, rfl⟩
      exact h2 v
  · intro v
    constructor
    · exact h3 v
    · intro h
      have t := h4 v 0 (by rw [h, map_zero])
      rw [sub_zero] at t
      exact t

theorem p4a {K : Type} [CommRing K] (a : K) :
    ((a - -a, ((0:K) - 0, (0:K) - 0), -(0:K) - 0) : K × (K × K) × K) =
      (2 * a, (2 * 0, 2 * 0), 2 * 0) := by
  have e1 : a - -a = 2 * a := by ring
  have e2 : (0:K) - 0 = 2 * 0 := by ring
  have e3 : -(0:K) - 0 = 2 * 0 := by ring
  rw [e1, e3, e2]

theorem p4b {K : Type} [CommRing K] (a : K) :
    (((0:K) - 0, ((0:K) - 0, (0:K) - 0), -a - a) : K × (K × K) × K) =
      (-2 * 0, (-2 * 0, -2 * 0), -2 * a) := by
  have e1 : (0:K) - 0 = -2 * 0 := by ring
  have e2 : -a - a = -2 * a := by ring
  rw [e1, e2]

theorem p4c {K : Type} [CommRing K] (a b : K) :
    ((a - 0, ((0:K) - 0, (0:K) - 0), 0 - b) : K × (K × K) × K) = (a, ((0:K), (0:K)), -b) := by
  rw [sub_zero, sub_zero, zero_sub]

theorem p4d1 {K : Type} [CommRing K] (v : K × (K × K) × K) :
    ((v.1 + 0, (0 + v.2.1.1, 0 + v.2.1.2), v.2.2 + 0) : K × (K × K) × K) = v := by
  have e1 : v.1 + 0 = v.1 := add_zero _
  have e2 : (0:K) + v.2.1.1 = v.2.1.1 := zero_add _
  have e3 : (0:K) + v.2.1.2 = v.2.1.2 := zero_add _
  have e4 : v.2.2 + 0 = v.2.2 := add_zero _
  exact Prod.ext e1 (Prod.ext (Prod.ext e2 e3) e4)

theorem p4d5 {K : Type} [CommRing K] :
    (((0:K), ((0:K), (0:K)), -(0:K)) : K × (K × K) × K) = (0, (0, 0), 0) := by
  rw [neg_zero]

theorem uniqE {K : Type} [CommRing K]
    (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0) (h3 : ∀ x : K, (3 : K) * x = 0 → x = 0)
    (E' : K × (K × K) × K → K × (K × K) × K)
    (ADD : ∀ a b c d a' b' c' d' : K,
      E' (a + a', (b + b', c + c'), d + d') =
        ((E' (a, (b, c), d)).1 + (E' (a', (b', c'), d')).1,
         ((E' (a, (b, c), d)).2.1.1 + (E' (a', (b', c'), d')).2.1.1,
          (E' (a, (b, c), d)).2.1.2 + (E' (a', (b', c'), d')).2.1.2),
         (E' (a, (b, c), d)).2.2 + (E' (a', (b', c'), d')).2.2))
    (SM : ∀ k a b c d : K,
      E' (k * a, (k * b, k * c), k * d) =
        (k * (E' (a, (b, c), d)).1,
         (k * (E' (a, (b, c), d)).2.1.1, k * (E' (a, (b, c), d)).2.1.2),
         k * (E' (a, (b, c), d)).2.2))
    (HE : ∀ a b c d : K,
      ((E' (a, (b, c), d)).1 - (E' (a, (0, 0), -d)).1,
       ((0:K) - (E' (a, (0, 0), -d)).2.1.1, (0:K) - (E' (a, (0, 0), -d)).2.1.2),
       -(E' (a, (b, c), d)).2.2 - (E' (a, (0, 0), -d)).2.2) =
      (2 * (E' (a, (b, c), d)).1,
       (2 * (E' (a, (b, c), d)).2.1.1, 2 * (E' (a, (b, c), d)).2.1.2),
       2 * (E' (a, (b, c), d)).2.2))
    (EF : ∀ a b c d : K,
      ((E' (0, (0, 0), a)).1 - 0,
       ((E' (0, (0, 0), a)).2.1.1 - 0, (E' (0, (0, 0), a)).2.1.2 - 0),
       (E' (0, (0, 0), a)).2.2 - (E' (a, (b, c), d)).1) = (a, ((0:K), (0:K)), -d))
    (a b c d : K) : E' (a, (b, c), d) = (d, (0, 0), 0) := by
  have z0 : E' (0, (0, 0), 0) = (0, (0, 0), 0) := by
    have t := SM 0 0 0 0 0
    simp only [zero_mul] at t
    exact t
  have z1 : (E' (0, (0, 0), 0)).1 = 0 := congrArg Prod.fst z0
  have z2 : (E' (0, (0, 0), 0)).2.1.1 = 0 :=
    congrArg (fun x : K × (K × K) × K => x.2.1.1) z0
  have z3 : (E' (0, (0, 0), 0)).2.1.2 = 0 :=
    congrArg (fun x : K × (K × K) × K => x.2.1.2) z0
  have z4 : (E' (0, (0, 0), 0)).2.2 = 0 :=
    congrArg (fun x : K × (K × K) × K => x.2.2) z0
  have w1 : ∀ a : K, E' (a, (0, 0), 0) = (0, (0, 0), 0) := by
    intro a
    have t := HE a 0 0 0
    rw [neg_zero] at t
    simp only [Prod.mk.injEq] at t
    obtain ⟨t1, ⟨t2, t3⟩, t4⟩ := t
    have p1 : (E' (a, (0, 0), 0)).1 = 0 := h2 _ (by linear_combination -t1)
    have p2 : (E' (a, (0, 0), 0)).2.1.1 = 0 := h3 _ (by linear_combination -t2)
    have p3 : (E' (a, (0, 0), 0)).2.1.2 = 0 := h3 _ (by linear_combination -t3)
    have p4 : (E' (a, (0, 0), 0)).2.2 = 0 := h2 _ (h2 _ (by linear_combination -t4))
    exact Prod.ext p1 (Prod.ext (Prod.ext p2 p3) p4)
  have w0 : ∀ b c : K, E' (0, (b, c), 0) = (0, (0, 0), 0) := by
    intro b c
    have t := HE 0 b c 0
    rw [neg_zero, z1, z2, z3, z4] at t
    simp only [Prod.mk.injEq] at t
    obtain ⟨t1, ⟨t2, t3⟩, t4⟩ := t
    have q1 : (E' (0, (b, c), 0)).1 = 0 := by linear_combination -t1
    have q2 : (E' (0, (b, c), 0)).2.1.1 = 0 := h2 _ (by linear_combination -t2)
    have q3 : (E' (0, (b, c), 0)).2.1.2 = 0 := h2 _ (by linear_combination -t3)
    have q4 : (E' (0, (b, c), 0)).2.2 = 0 := h3 _ (by linear_combination -t4)
    exact Prod.ext q1 (Prod.ext (Prod.ext q2 q3) q4)
  have wm : ∀ d : K, E' (0, (0, 0), d) = (d, (0, 0), 0) := by
    intro d
    have n := SM (-1) 0 0 0 d
    rw [mul_zero, neg_one_mul d] at n
    have n1 : (E' (0, (0, 0), -d)).1 = -1 * (E' (0, (0, 0), d)).1 := congrArg Prod.fst n
    have n2 : (E' (0, (0, 0), -d)).2.1.1 = -1 * (E' (0, (0, 0), d)).2.1.1 :=
      congrArg (fun x : K × (K × K) × K => x.2.1.1) n
    have n3 : (E' (0, (0, 0), -d)).2.1.2 = -1 * (E' (0, (0, 0), d)).2.1.2 :=
      congrArg (fun x : K × (K × K) × K => x.2.1.2) n
    have n4 : (E' (0, (0, 0), -d)).2.2 = -1 * (E' (0, (0, 0), d)).2.2 :=
      congrArg (fun x : K × (K × K) × K => x.2.2) n
    have t := HE 0 0 0 d
    rw [n1, n2, n3, n4] at t
    simp only [Prod.mk.injEq] at t
    obtain ⟨-, ⟨t2, t3⟩, t4⟩ := t
    have s := EF d 0 0 0
    have s1 : (E' (0, (0, 0), d)).1 - 0 = d := congrArg Prod.fst s
    have r1 : (E' (0, (0, 0), d)).1 = d := by linear_combination s1
    have r2 : (E' (0, (0, 0), d)).2.1.1 = 0 := by linear_combination -t2
    have r3 : (E' (0, (0, 0), d)).2.1.2 = 0 := by linear_combination -t3
    have r4 : (E' (0, (0, 0), d)).2.2 = 0 := h2 _ (by linear_combination -t4)
    exact Prod.ext r1 (Prod.ext (Prod.ext r2 r3) r4)
  have B : E' (0, (b, c), d) = (d, (0, 0), 0) := by
    have A2 := ADD 0 b c 0 0 0 0 d
    rw [add_zero, add_zero, add_zero, zero_add, w0 b c, wm d] at A2
    exact A2.trans
      (Prod.ext (zero_add d) (Prod.ext (Prod.ext (zero_add 0) (zero_add 0)) (zero_add 0)))
  have A1 := ADD a 0 0 0 0 b c d
  rw [add_zero, zero_add, zero_add, zero_add, w1 a, B] at A1
  exact A1.trans
    (Prod.ext (zero_add d) (Prod.ext (Prod.ext (zero_add 0) (zero_add 0)) (zero_add 0)))

theorem main' : 
    (∀ (K : Type) [CommRing K],
      (∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) →
      (∀ x y : K, x * y = 0 ↔ y = 0 ∨ x = 0) ∧
      (∀ x y : K, (y = 0 ∧ x = 0) ↔ (x, y) = (0, 0)) ∧
      (∀ t t_inv : K, t * t_inv = 1 →
        ∃ (toGm : K × K → K × K) (ofGm : K × K → K × K),
          (∀ p : K × K, p.1 * p.2 = t → (toGm p).1 * (toGm p).2 = 1) ∧
          (∀ q : K × K, q.1 * q.2 = 1 → (ofGm q).1 * (ofGm q).2 = t) ∧
          (∀ p : K × K, p.1 * p.2 = t → ofGm (toGm p) = p) ∧
          (∀ q : K × K, q.1 * q.2 = 1 → toGm (ofGm q) = q))) ∧
    (∀ (K : Type) [CommRing K],
      let canX : K → K × K := fun a => (0, a)
      let canY : K → K × K := fun b => (0, b)
      let varX : K × K → K := fun p => p.1
      let varY : K × K → K := fun p => p.1
      let NO : K × K → K × K := fun p => (0, p.1)
      let TO : K × K → K × K := fun p => (p.1, p.2 + p.1)
      let TinvO : K × K → K × K := fun p => (p.1, p.2 - p.1)
      (∀ a, varX (canX a) = 0) ∧
      (∀ b, varY (canY b) = 0) ∧
      (∀ a, NO (canX a) = canX 0) ∧
      (∀ b, NO (canY b) = canY 0) ∧
      (∀ p, varX (NO p) = 0) ∧
      (∀ p, varY (NO p) = 0) ∧
      (∀ p, NO (NO p) = (0, 0)) ∧
      ((1 : K) ≠ 0 → NO (1, 0) ≠ (0, 0)) ∧
      (∀ p, TO (TinvO p) = p ∧ TinvO (TO p) = p) ∧
      (∀ a, TO (canX a) = canX a) ∧
      (∀ b, TO (canY b) = canY b) ∧
      (∀ p, varX (TO p) = varX p) ∧
      (∀ p, varY (TO p) = varY p) ∧
      (∀ p : K × K, (∃ q : K × K, NO q = p) ↔ p.1 = 0) ∧
      (∀ p : K × K, NO p = (0, 0) ↔ p.1 = 0) ∧
      (∀ p : K × K, p.1 = 0 → varX p = 0 ∧ varY p = 0) ∧
      (∀ a : K, (canX a).1 = 0) ∧
      (∀ b : K, (canY b).1 = 0)) ∧
    (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
      (N : V →ₗ[R] V) (Wm1 W0 : V → Prop),
      (∀ v, N (N v) = 0) →
      (∀ v, Wm1 (N v)) →
      (∀ v, W0 v → N v = 0) →
      (∀ u v, N u = N v → W0 (u - v)) →
      (∀ w, Wm1 w → ∃ v, N v = w) →
      (∀ w, Wm1 w ↔ ∃ v, N v = w) ∧
      (∀ v, W0 v ↔ N v = 0)) ∧
    (∀ (K : Type) [CommRing K],
      (∀ x : K, (2 : K) * x = 0 → x = 0) →
      (∀ x : K, (3 : K) * x = 0 → x = 0) →
      let Gr := K × (K × K) × K
      let H : Gr → Gr := fun v => (v.1, (0, 0), -v.2.2)
      let F : Gr → Gr := fun v => (0, (0, 0), v.1)
      let E : Gr → Gr := fun v => (v.2.2, (0, 0), 0)
      let addGr : Gr → Gr → Gr := fun u v => (u.1 + v.1, (u.2.1.1 + v.2.1.1, u.2.1.2 + v.2.1.2), u.2.2 + v.2.2)
      let subGr : Gr → Gr → Gr := fun u v => (u.1 - v.1, (u.2.1.1 - v.2.1.1, u.2.1.2 - v.2.1.2), u.2.2 - v.2.2)
      let smulGr : K → Gr → Gr := fun c v => (c * v.1, (c * v.2.1.1, c * v.2.1.2), c * v.2.2)
      (∀ v, subGr (H (E v)) (E (H v)) = smulGr 2 (E v)) ∧
      (∀ v, subGr (H (F v)) (F (H v)) = smulGr (-2) (F v)) ∧
      (∀ v, subGr (E (F v)) (F (E v)) = H v) ∧
      (∀ v : Gr,
        let v1 : Gr := (v.1, (0, 0), v.2.2)
        let v0 : Gr := (0, v.2.1, 0)
        addGr v1 v0 = v ∧
        (H v1).2.1 = (0, 0) ∧ (F v1).2.1 = (0, 0) ∧ (E v1).2.1 = (0, 0) ∧
        H v0 = (0, (0, 0), 0) ∧ F v0 = (0, (0, 0), 0) ∧ E v0 = (0, (0, 0), 0)) ∧
      (∀ (E' : Gr → Gr),
        (∀ u v, E' (addGr u v) = addGr (E' u) (E' v)) →
        (∀ c v, E' (smulGr c v) = smulGr c (E' v)) →
        (∀ v, subGr (H (E' v)) (E' (H v)) = smulGr 2 (E' v)) →
        (∀ v, subGr (E' (F v)) (F (E' v)) = H v) →
        ∀ v, E' v = E v))
    := by
  refine ⟨partOne, ?_, partThree, ?_⟩
  · intro K _ _ _ _ _ _ _ _
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, fun _ => rfl,
      fun _ => rfl⟩
    · intro h1 h
      exact h1 (congrArg Prod.snd h)
    · intro p
      exact ⟨Prod.ext rfl (l_sa p.2 p.1), Prod.ext rfl (l_as p.2 p.1)⟩
    · intro a
      exact Prod.ext rfl (add_zero a)
    · intro b
      exact Prod.ext rfl (add_zero b)
    · intro p
      constructor
      · rintro ⟨q, hq⟩
        exact (congrArg Prod.fst hq).symm
      · intro h
        exact ⟨(p.2, 0), Prod.ext h.symm rfl⟩
    · intro p
      constructor
      · intro h
        exact congrArg Prod.snd h
      · intro h
        exact Prod.ext rfl h
    · intro p h
      exact ⟨h, h⟩
  · intro K _ h2 h3 _ _ _ _ _ _ _
    refine ⟨fun v => p4a v.2.2, fun v => p4b v.1, fun v => p4c v.1 v.2.2, ?_, ?_⟩
    · intro v _ _
      exact ⟨p4d1 v, rfl, rfl, rfl, p4d5, rfl, rfl⟩
    · intro E' hadd hsm hHE hEF v
      exact uniqE h2 h3 E'
        (fun a b c d a' b' c' d' => hadd (a, (b, c), d) (a', (b', c'), d'))
        (fun k a b c d => hsm k (a, (b, c), d))
        (fun a b c d => hHE (a, (b, c), d))
        (fun a b c d => hEF (a, (b, c), d)) v.1 v.2.1.1 v.2.1.2 v.2.2

end OMA.MO278816

theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  exact OMA.MO278816.main'
