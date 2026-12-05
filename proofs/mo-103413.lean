import OMAStatements.S_mo_103413

open OMA.S_mo_103413

lemma mo_solution_level (x y z u : ℚ) (h : x*y*z ≠ 0) :
    Solutions x y z (x*y*z*u) ↔ Level u x y z := by
  unfold Solutions Level
  constructor
  · intro hs
    apply mul_left_cancel₀ h
    linear_combination hs
  · intro hl
    linear_combination (x*y*z) * hl

lemma mo_nonzero {x y z t : ℚ} (h : Solutions x y z t) (ht : t ≠ 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ y-z ≠ 0 ∧ z-x ≠ 0 ∧ x-y ≠ 0 := by
  unfold Solutions at h
  have hp : x*(y-z)*y*(z-x)*z*(x-y) ≠ 0 := by
    rw [h]
    exact pow_ne_zero _ ht
  simp only [mul_ne_zero_iff] at hp
  rcases hp with ⟨⟨⟨⟨⟨hx, hyz⟩, hy⟩, hzx⟩, hz⟩, hxy⟩
  exact ⟨hx, hy, hz, hyz, hzx, hxy⟩

lemma mo_normalized (s a b u : ℚ) (hs : s ≠ 0) (ha : a ≠ 1) :
    Level u (s*a) s (s*b) ↔ b^2 - B a u * b + a = 0 := by
  have hsub : a-1 ≠ 0 := sub_ne_zero.mpr ha
  have hb : (a-1)*B a u = (a-1)*(1+a)-u^2*a := by
    unfold B
    field_simp
  have he : (s-s*b)*(s*b-s*a)*(s*a-s) - u^2*(s*a)*s*(s*b) =
      -(s^3*(a-1))*(b^2-B a u*b+a) := by
    linear_combination (-s^3*b) * hb
  unfold Level
  rw [← sub_eq_zero, he]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hs) hsub)), fun h => by rw [h, mul_zero]⟩

lemma mo_parametrize (x y z t : ℚ) : Solutions x y z t ↔
    ((x*y*z*(y-z)*(z-x)*(x-y) = 0) ∧ t = 0) ∨
    (∃ s a u d : ℚ, s ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ u ≠ 0 ∧
      d^2 = B a u ^ 2 - 4*a ∧
      x = s*a ∧ y = s ∧ z = s*((B a u + d)/2) ∧ t = x*y*z*u) := by
  constructor
  · intro h
    by_cases ht : t = 0
    · left
      refine ⟨?_, ht⟩
      unfold Solutions at h
      rw [ht] at h
      linear_combination h
    · right
      obtain ⟨hx, hy, hz, _, _, hxy⟩ := mo_nonzero h ht
      have hp : x*y*z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
      let a := x/y
      let b := z/y
      let u := t/(x*y*z)
      have ha0 : a ≠ 0 := div_ne_zero hx hy
      have ha1 : a ≠ 1 := by
        intro he
        have hxy' : x = y := by simpa using (div_eq_iff hy).mp he
        exact hxy (sub_eq_zero.mpr hxy')
      have hu : u ≠ 0 := div_ne_zero ht hp
      have hxa : x = y*a := by dsimp [a]; field_simp
      have hzb : z = y*b := by dsimp [b]; field_simp
      have htu : t = x*y*z*u := by dsimp [u]; field_simp
      have hl : Level u x y z := (mo_solution_level x y z u hp).mp (htu ▸ h)
      have hq : b^2 - B a u*b + a = 0 :=
        (mo_normalized y a b u hy ha1).mp (by rwa [← hxa, ← hzb])
      refine ⟨y, a, u, 2*b-B a u, hy, ha0, ha1, hu, ?_, hxa, rfl, ?_, htu⟩
      · linear_combination 4*hq
      · rw [hzb]
        ring
  · rintro (⟨h, rfl⟩ | ⟨s, a, u, d, hs, ha0, ha1, hu, hd, hxs, hys, hzs, hts⟩)
    · unfold Solutions
      linear_combination h
    · subst x
      subst y
      subst z
      subst t
      let b := (B a u + d)/2
      have hq : b^2 - B a u*b + a = 0 := by
        dsimp [b]
        linear_combination hd/4
      have hb : b ≠ 0 := by
        intro hb
        apply ha0
        simpa [hb] using hq
      exact (mo_solution_level (s*a) s (s*b) u
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hs ha0) hs) (mul_ne_zero hs hb))).mpr
        ((mo_normalized s a b u hs ha1).mpr hq)

lemma mo_exchange (u x y z : ℚ) (h : Level u x y z) (hx : x ≠ 0) :
    Level u (y*z/x) y z := by
  unfold Level at h ⊢
  apply sub_eq_zero.mp
  calc
    _ = (y*z/x^2)*((y-z)*(z-x)*(x-y) - u^2*x*y*z) := by
      field_simp
    _ = 0 := by rw [h, sub_self, mul_zero]

lemma mo_cycle {u x y z : ℚ} (h : Level u x y z) : Level u y z x := by
  unfold Level at *
  linear_combination h

lemma mo_exchanges (u x y z : ℚ) (h : Level u x y z) (hp : x*y*z ≠ 0) :
    Level u (y*z/x) y z ∧ Level u x (z*x/y) z ∧ Level u x y (x*y/z) := by
  rcases mul_ne_zero_iff.mp hp with ⟨hxy, hz⟩
  rcases mul_ne_zero_iff.mp hxy with ⟨hx, hy⟩
  exact ⟨mo_exchange u x y z h hx,
    mo_cycle (mo_cycle (mo_exchange u y z x (mo_cycle h) hy)),
    mo_cycle (mo_exchange u z x y (mo_cycle (mo_cycle h)) hz)⟩

lemma mo_exists (u : ℚ) (hu : u ≠ 0) (h1 : u ≠ 1) (hm : u ≠ -1) :
    ∃ p : Point, p.u = u := by
  let x := 1-u^2
  let y := 1+u^2
  let z : ℚ := 2
  have hx : x ≠ 0 := by
    intro he
    have hf : (u-1)*(u+1) = 0 := by
      dsimp [x] at he
      linear_combination -he
    rcases mul_eq_zero.mp hf with h | h
    · exact h1 (by linarith)
    · exact hm (by linarith)
  have hy : y ≠ 0 := by dsimp [y]; positivity
  have hz : z ≠ 0 := by norm_num [z]
  have hp : x*y*z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
  have hl : Level u x y z := by unfold Level; dsimp [x, y, z]; ring
  refine ⟨⟨x, y, z, x*y*z*u, (mo_solution_level x y z u hp).mpr hl,
    mul_ne_zero hp (mul_ne_zero hp hu)⟩, ?_⟩
  change (x*y*z*u)/(x*y*z) = u
  field_simp

lemma mo_eqv_u {p q : Point} (h : Relation.EqvGen Step p q) : p.u = q.u := by
  induction h with
  | rel _ _ hh => exact hh.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def mo_lattice_u : Lattices → ℚ :=
  Quot.lift Point.u (fun _ _ h => mo_eqv_u h)

lemma mo_lattices : Countable Lattices ∧ Infinite Lattices := by
  classical
  have : Countable Point := by
    let f : Point → ℚ × ℚ × ℚ × ℚ := fun p => (p.x, p.y, p.z, p.t)
    have hf : Function.Injective f := by
      intro p q h
      cases p
      cases q
      simp [f] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    exact hf.countable
  constructor
  · have hs : Function.Surjective (Quot.mk (Relation.EqvGen Step)) := Quot.exists_rep
    exact hs.countable
  · have H (n : ℕ) : ∃ p : Point, p.u = (n : ℚ)+2 := by
      have hn : (0 : ℚ) ≤ n := by positivity
      exact mo_exists _ (by linarith) (by linarith) (by linarith)
    let f : ℕ → Lattices := fun n => Quot.mk _ (Classical.choose (H n))
    apply Infinite.of_injective f
    intro i j h
    have hh : (i : ℚ)+2 = (j : ℚ)+2 :=
      (Classical.choose_spec (H i)).symm.trans
        ((congrArg mo_lattice_u h).trans (Classical.choose_spec (H j)))
    have hh' : (i : ℚ) = (j : ℚ) := add_right_cancel hh
    exact_mod_cast hh'

lemma mo_transform (x y z t : ℚ) (h : Solutions x y z t) (ht : t ≠ 0) :
    let v := t/(x*(y-z))
    let z' := -y*(z-x)/(y-z)
    let t' := x*(y-z')*v
    x*y*z'*t' ≠ 0 ∧ Solutions x y z' t' ∧
      t'/(x*y*z') = (t/(x*y*z)) * ((x-y)*z/((y-z)*(z-x))) := by
  obtain ⟨hx, hy, hz, hyz, hzx, hxy⟩ := mo_nonzero h ht
  let v := t/(x*(y-z))
  let w := -y*(z-x)/(y-z)
  have hv : v ≠ 0 := div_ne_zero ht (mul_ne_zero hx hyz)
  have hw : w ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy) hzx) hyz
  have hyw : y-w = -y*(x-y)/(y-z) := by dsimp [w]; field_simp; ring
  have hwx : w-x = z*(x-y)/(y-z) := by dsimp [w]; field_simp; ring
  have hyw0 : y-w ≠ 0 := by
    rw [hyw]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy) hxy) hyz
  have htv : t = x*(y-z)*v := by dsimp [v]; field_simp
  have hn : y*z*(z-x)*(x-y) = x*(y-z)*v^2 := by
    apply mul_left_cancel₀ (mul_ne_zero hx hyz)
    unfold Solutions at h
    rw [htv] at h
    linear_combination h
  have hn' : y*w*(w-x)*(x-y) = x*(y-w)*v^2 := by
    calc
      _ = ((y-w)/(y-z))*(y*z*(z-x)*(x-y)) := by
        rw [hwx, hyw]
        dsimp [w]
        field_simp
      _ = _ := by rw [hn]; field_simp
  change x*y*w*(x*(y-w)*v) ≠ 0 ∧ Solutions x y w (x*(y-w)*v) ∧ _
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hw)
    (mul_ne_zero (mul_ne_zero hx hyw0) hv), ?_, ?_⟩
  · unfold Solutions
    linear_combination (x*(y-w))*hn'
  · change (x*(y-w)*v)/(x*y*w) = (t/(x*y*z))*((x-y)*z/((y-z)*(z-x)))
    rw [hyw]
    dsimp [v, w]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_103413.main := by
  exact ⟨mo_parametrize, mo_exchanges, mo_exists, mo_lattices, mo_transform⟩
