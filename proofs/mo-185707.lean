import OMAStatements.S_mo_185707

namespace OMA.P_mo_185707

private lemma part1
    (R V W : Type) [CommRing R] [AddCommGroup V] [AddCommGroup W]
    (pair : W →+ V →+ R)
    (hnd : ∀ v : V, (∀ w : W, pair w v = 0) → v = 0)
    (ε : V →+ V)
    (m1 : V →+ V)
    (m2 : V →+ V →+ V)
    (m3 : V →+ V →+ V →+ V)
    (d1 : W →+ W)
    (d2 : W →+ V →+ V →+ R)
    (d3 : W →+ V →+ V →+ V →+ R)
    (hd1 : ∀ w x, pair (d1 w) x = pair w (m1 x))
    (hd2 : ∀ w x y, d2 w x y = pair w (m2 x y))
    (hd3 : ∀ w x y z, d3 w x y z = pair w (m3 x y z)) :
    ((∀ w x, pair (d1 (d1 w)) x = 0) ↔ (∀ x, m1 (m1 x) = 0)) ∧
    ((∀ w x y, d2 (d1 w) x y - d2 w (m1 x) y - d2 w (ε x) (m1 y) = 0) ↔
     (∀ x y, m1 (m2 x y) - m2 (m1 x) y - m2 (ε x) (m1 y) = 0)) ∧
    ((∀ w x y z,
        d2 w (m2 x y) z - d2 w x (m2 y z) +
        d3 (d1 w) x y z + d3 w (m1 x) y z +
        d3 w (ε x) (m1 y) z + d3 w (ε x) (ε y) (m1 z) = 0) ↔
     (∀ x y z,
        m2 (m2 x y) z - m2 x (m2 y z) +
        m1 (m3 x y z) + m3 (m1 x) y z +
        m3 (ε x) (m1 y) z + m3 (ε x) (ε y) (m1 z) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h x
      apply hnd
      intro w
      rw [← hd1, ← hd1]
      exact h w x
    · intro h w x
      rw [hd1, hd1, h x, map_zero]
  · constructor
    · intro h x y
      apply hnd
      intro w
      rw [map_sub, map_sub, ← hd1, ← hd2, ← hd2, ← hd2]
      exact h w x y
    · intro h w x y
      rw [hd2, hd1, hd2, hd2, ← map_sub, ← map_sub, h x y, map_zero]
  · constructor
    · intro h x y z
      apply hnd
      intro w
      rw [map_add, map_add, map_add, map_add, map_sub, ← hd1, ← hd2, ← hd2, ← hd3, ← hd3, ← hd3,
        ← hd3]
      exact h w x y z
    · intro h w x y z
      rw [hd2, hd2, hd3, hd1, hd3, hd3, hd3, ← map_sub, ← map_add, ← map_add, ← map_add, ← map_add,
        h x y z, map_zero]

private lemma part2
    (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (v0 : V)
    (α1 : V →ₗ[R] R)
    (α2 : V →ₗ[R] V →ₗ[R] R)
    (α3 : V →ₗ[R] V →ₗ[R] V →ₗ[R] R)
    (hα1 : α1 v0 = 0)
    (hα2L : ∀ y, α2 v0 y = 0)
    (hα2R : ∀ x, α2 x v0 = 0)
    (hα3_1 : ∀ y z, α3 v0 y z = 0)
    (hα3_2 : ∀ x z, α3 x v0 z = 0)
    (hα3_3 : ∀ x y, α3 x y v0 = 0) :
    let f1 : V → V := fun x => x + α1 x • v0
    let f2 : V → V → V := fun x y => α2 x y • v0
    let f3 : V → V → V → V := fun x y z => α3 x y z • v0
    let g1 : V → V := fun x => x - α1 x • v0
    let g2 : V → V → V := fun x y => -(α2 x y • v0)
    let g3 : V → V → V → V := fun x y z => -(α3 x y z • v0)
    (∀ x, g1 (f1 x) = x) ∧
    (∀ x y, g1 (f2 x y) + g2 (f1 x) (f1 y) = 0) ∧
    (∀ x y z, g1 (f3 x y z) + g2 (f2 x y) (f1 z) + g2 (f1 x) (f2 y z) +
      g3 (f1 x) (f1 y) (f1 z) = 0) ∧
    (∀ x, f1 (g1 x) = x) ∧
    (∀ x y, f1 (g2 x y) + f2 (g1 x) (g1 y) = 0) ∧
    (∀ x y z, f1 (g3 x y z) + f2 (g2 x y) (g1 z) + f2 (g1 x) (g2 y z) +
      f3 (g1 x) (g1 y) (g1 z) = 0) := by
  intro f1 f2 f3 g1 g2 g3
  have hα1_smul : ∀ (r : R), α1 (r • v0) = 0 := fun r => by
    rw [map_smul, hα1, smul_zero]
  have hα2_f1 : ∀ x y, α2 (f1 x) (f1 y) = α2 x y := fun x y => by
    simp [f1, hα2L, hα2R]
  have hα2_g1 : ∀ x y, α2 (g1 x) (g1 y) = α2 x y := fun x y => by
    simp [g1, hα2L, hα2R]
  have hα3_f1 : ∀ x y z, α3 (f1 x) (f1 y) (f1 z) = α3 x y z := fun x y z => by
    simp [f1, hα3_1, hα3_2, hα3_3]
  have hα3_g1 : ∀ x y z, α3 (g1 x) (g1 y) (g1 z) = α3 x y z := fun x y z => by
    simp [g1, hα3_1, hα3_2, hα3_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change (x + α1 x • v0) - α1 (x + α1 x • v0) • v0 = x
    rw [map_add, hα1_smul, add_zero, add_sub_cancel_right]
  · intro x y
    change (α2 x y • v0 - α1 (α2 x y • v0) • v0) + -(α2 (f1 x) (f1 y) • v0) = 0
    rw [hα1_smul, zero_smul, sub_zero, hα2_f1, add_neg_cancel]
  · intro x y z
    change (α3 x y z • v0 - α1 (α3 x y z • v0) • v0) +
      -(α2 (α2 x y • v0) (f1 z) • v0) + -(α2 (f1 x) (α2 y z • v0) • v0) +
      -(α3 (f1 x) (f1 y) (f1 z) • v0) = 0
    rw [hα1_smul, zero_smul, sub_zero, map_smul, LinearMap.smul_apply, hα2L, smul_zero,
      zero_smul, neg_zero, add_zero, map_smul, hα2R, smul_zero, zero_smul, neg_zero, add_zero,
      hα3_f1, add_neg_cancel]
  · intro x
    change (x - α1 x • v0) + α1 (x - α1 x • v0) • v0 = x
    rw [map_sub, hα1_smul, sub_zero, sub_add_cancel]
  · intro x y
    change (-(α2 x y • v0) + α1 (-(α2 x y • v0)) • v0) + α2 (g1 x) (g1 y) • v0 = 0
    rw [map_neg, hα1_smul, neg_zero, zero_smul, add_zero, hα2_g1, neg_add_cancel]
  · intro x y z
    change (-(α3 x y z • v0) + α1 (-(α3 x y z • v0)) • v0) +
      α2 (-(α2 x y • v0)) (g1 z) • v0 + α2 (g1 x) (-(α2 y z • v0)) • v0 +
      α3 (g1 x) (g1 y) (g1 z) • v0 = 0
    rw [map_neg, hα1_smul, neg_zero, zero_smul, add_zero, map_neg, map_smul,
      LinearMap.neg_apply, LinearMap.smul_apply, hα2L, smul_zero, neg_zero, zero_smul, add_zero,
      map_neg, map_smul, hα2R, smul_zero, neg_zero, zero_smul, add_zero,
      hα3_g1, neg_add_cancel]

private lemma part3
    (R V : Type) [CommRing R] [AddCommGroup V]
    (ε : V →+ V)
    (m1 : V →+ V)
    (m2 : V →+ V →+ V)
    (m3 : V →+ V →+ V →+ V)
    (hm1 : ∀ x, m1 (m1 x) = 0)
    (hm2 : ∀ x y, m1 (m2 x y) - m2 (m1 x) y - m2 (ε x) (m1 y) = 0)
    (hm3 : ∀ x y z,
      m2 (m2 x y) z - m2 x (m2 y z) +
      m1 (m3 x y z) + m3 (m1 x) y z +
      m3 (ε x) (m1 y) z + m3 (ε x) (ε y) (m1 z) = 0) :
    let εS : (V × R × R) → (V × R × R) := fun p => (ε p.1, p.2.1, -p.2.2)
    let m1S : (V × R × R) → (V × R × R) := fun p => (m1 p.1, p.2.2, 0)
    let m2S : (V × R × R) → (V × R × R) → (V × R × R) :=
      fun p q => (m2 p.1 q.1, 0, 0)
    let m3S : (V × R × R) → (V × R × R) → (V × R × R) → (V × R × R) :=
      fun p q r => (m3 p.1 q.1 r.1, 0, 0)
    let ι : V → (V × R × R) := fun v => (v, 0, 0)
    let π : (V × R × R) → V := fun p => p.1
    let h : (V × R × R) → (V × R × R) := fun p => (0, 0, p.2.1)
    (∀ p, m1S (m1S p) = (0, 0, 0)) ∧
    (∀ p q,
      (m1S (m2S p q)).1 - (m2S (m1S p) q).1 - (m2S (εS p) (m1S q)).1 = 0 ∧
      (m1S (m2S p q)).2 = (0, 0)) ∧
    (∀ p q r,
      (m2S (m2S p q) r).1 - (m2S p (m2S q r)).1 +
      (m1S (m3S p q r)).1 + (m3S (m1S p) q r).1 +
      (m3S (εS p) (m1S q) r).1 + (m3S (εS p) (εS q) (m1S r)).1 = 0) ∧
    (∀ v, m1S (ι v) = ι (m1 v)) ∧
    (∀ u v, m2S (ι u) (ι v) = ι (m2 u v)) ∧
    (∀ u v w, m3S (ι u) (ι v) (ι w) = ι (m3 u v w)) ∧
    (∀ p, π (m1S p) = m1 (π p)) ∧
    (∀ p q, π (m2S p q) = m2 (π p) (π q)) ∧
    (∀ p q r, π (m3S p q r) = m3 (π p) (π q) (π r)) ∧
    (∀ v, π (ι v) = v) ∧
    (∀ p,
      (p.1 - (ι (π p)).1, p.2.1 - (ι (π p)).2.1, p.2.2 - (ι (π p)).2.2) =
      ((m1S (h p)).1 + (h (m1S p)).1, (m1S (h p)).2.1 + (h (m1S p)).2.1,
       (m1S (h p)).2.2 + (h (m1S p)).2.2)) ∧
    (∀ p, h (h p) = (0, 0, 0)) ∧
    (∀ v, h (ι v) = (0, 0, 0)) ∧
    (∀ p, π (h p) = 0) := by
  intro εS m1S m2S m3S ι π h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    change (m1 (m1 p.1), 0, 0) = (0, 0, 0)
    rw [hm1]
  · intro p q
    exact ⟨hm2 p.1 q.1, rfl⟩
  · intro p q r
    exact hm3 p.1 q.1 r.1
  · intro v; rfl
  · intro u v; rfl
  · intro u v w; rfl
  · intro p; rfl
  · intro p q; rfl
  · intro p q r; rfl
  · intro v; rfl
  · intro p
    change (p.1 - p.1, p.2.1 - 0, p.2.2 - 0) = (m1 0 + 0, p.2.1 + 0, 0 + p.2.2)
    rw [sub_self, sub_zero, sub_zero, map_zero, add_zero, add_zero, zero_add]
  · intro p; rfl
  · intro v; rfl
  · intro p; rfl

private lemma part4
    (V : Type) [AddCommGroup V]
    (ε m1 : V →+ V) (m2 f2 : V →+ V →+ V)
    (hε2 : ∀ x, ε (ε x) = x)
    (hm1 : ∀ x, m1 (m1 x) = 0)
    (hm1ε : ∀ x, m1 (ε x) = -ε (m1 x))
    (hLeib : ∀ x y, m1 (m2 x y) = m2 (m1 x) y + m2 (ε x) (m1 y)) :
    let m2' : V → V → V :=
      fun x y => m2 x y + m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)
    (∀ x y, m1 (m2' x y) = m2' (m1 x) y + m2' (ε x) (m1 y)) ∧
    (∀ x y, m2' x y - m2 x y = m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)) ∧
    (∀ x y, m2 x y - m2' x y = m1 (-f2 x y) + (-f2 (m1 x) y) + (-f2 (ε x) (m1 y))) := by
  intro m2'
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change m1 (m2 x y + m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)) =
      (m2 (m1 x) y + m1 (f2 (m1 x) y) + f2 (m1 (m1 x)) y + f2 (ε (m1 x)) (m1 y)) +
      (m2 (ε x) (m1 y) + m1 (f2 (ε x) (m1 y)) + f2 (m1 (ε x)) (m1 y) + f2 (ε (ε x)) (m1 (m1 y)))
    rw [map_add, map_add, map_add, hLeib, hm1, add_zero, hm1, map_zero, AddMonoidHom.zero_apply,
      add_zero, hε2, hm1, map_zero, add_zero, hm1ε, map_neg, AddMonoidHom.neg_apply]
    set a := m2 (m1 x) y
    set b := m2 (ε x) (m1 y)
    set c := m1 (f2 (m1 x) y)
    set d := m1 (f2 (ε x) (m1 y))
    set e := f2 (ε (m1 x)) (m1 y)
    calc
      a + b + c + d = a + c + (b + d) := by
        rw [add_assoc a b c, add_comm b c, ← add_assoc a c b, add_assoc]
      _ = (a + c + e) + (b + d + -e) := by
        rw [add_assoc (a + c) e, add_comm e (b + d + -e), add_assoc (b + d) (-e) e,
          neg_add_cancel, add_zero]
  · intro x y
    change (m2 x y + m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)) - m2 x y =
      m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)
    rw [add_assoc (m2 x y), add_assoc (m2 x y), add_sub_cancel_left]
  · intro x y
    change m2 x y - (m2 x y + m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)) =
      m1 (-f2 x y) + -f2 (m1 x) y + -f2 (ε x) (m1 y)
    rw [add_assoc (m2 x y), add_assoc (m2 x y), sub_add_eq_sub_sub, sub_self, zero_sub,
      map_neg, neg_add, neg_add, add_assoc]

end OMA.P_mo_185707

theorem OMA.solution : type_of% @OMA.S_mo_185707.main :=
  ⟨OMA.P_mo_185707.part1, OMA.P_mo_185707.part2, OMA.P_mo_185707.part3, OMA.P_mo_185707.part4⟩
