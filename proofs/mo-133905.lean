import OMAStatements.S_mo_133905
import Mathlib

namespace OMA.MO133905

section zmod

variable {p n : ℕ} [hp : Fact p.Prime]

/-- reduction mod `p` -/
def red (p n : ℕ) (hn : 0 < n) : ZMod (p ^ n) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)

theorem red_natCast (hn : 0 < n) (k : ℕ) : red p n hn (k : ZMod (p ^ n)) = (k : ZMod p) :=
  map_natCast _ _

theorem red_p (hn : 0 < n) : red p n hn (p : ZMod (p ^ n)) = 0 := by
  rw [red_natCast, ZMod.natCast_self]

theorem red_eq_zero_iff (hn : 0 < n) (r : ZMod (p ^ n)) :
    red p n hn r = 0 ↔ ∃ s, r = (p : ZMod (p ^ n)) * s := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod (p ^ n)) = r := ⟨r.val, ZMod.natCast_zmod_val r⟩
  constructor
  · intro h
    rw [red_natCast, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, by rw [hj]; push_cast; ring⟩
  · rintro ⟨s, hs⟩
    rw [hs, map_mul, red_p, zero_mul]

theorem isUnit_iff_red (hn : 0 < n) (r : ZMod (p ^ n)) : IsUnit r ↔ red p n hn r ≠ 0 := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod (p ^ n)) = r := ⟨r.val, ZMod.natCast_zmod_val r⟩
  rw [red_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hn, Ne, ZMod.natCast_eq_zero_iff]

theorem p_pow_eq_zero : (p : ZMod (p ^ n)) ^ n = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem hensel (hn : 0 < n) (α β γ v0 : ZMod (p ^ n))
    (h0 : red p n hn (α * v0 ^ 2 + β * v0 + γ) = 0) (h1 : red p n hn (2 * α * v0 + β) ≠ 0) :
    ∃ v, α * v ^ 2 + β * v + γ = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, (2 * α * v0 + β) * k = 1 :=
    ((isUnit_iff_red hn _).2 h1).exists_right_inv
  have key : ∀ j : ℕ, ∃ v, red p n hn (v - v0) = 0 ∧
      ∃ r, α * v ^ 2 + β * v + γ = (p : ZMod (p ^ n)) ^ (j + 1) * r := by
    intro j
    induction j with
    | zero =>
      obtain ⟨s, hs⟩ := (red_eq_zero_iff hn _).1 h0
      exact ⟨v0, by simp, s, by rw [hs]; ring⟩
    | succ j ih =>
      obtain ⟨v, hv, r, hr⟩ := ih
      obtain ⟨v', hv'd⟩ : ∃ v', v' = v - k * ((p : ZMod (p ^ n)) ^ (j + 1) * r) := ⟨_, rfl⟩
      have hv' : red p n hn (v' - v0) = 0 := by
        have : v' - v0 = (v - v0) - (p : ZMod (p ^ n)) * (k * (p : ZMod (p ^ n)) ^ j * r) := by
          rw [hv'd]; ring
        rw [this, map_sub, hv, map_mul, red_p]; simp
      obtain ⟨s, hs⟩ := (red_eq_zero_iff hn (2 * v0 - v - v')).1 (by
        have : 2 * v0 - v - v' = -(v - v0) - (v' - v0) := by ring
        rw [this, map_sub, map_neg, hv, hv']; simp)
      refine ⟨v', hv', r * k * α * s, ?_⟩
      have e1 : α * v' ^ 2 + β * v' + γ
          = (α * v ^ 2 + β * v + γ) + (v' - v) * (α * (v' + v) + β) := by ring
      rw [e1, hr]
      linear_combination (-((p : ZMod (p ^ n)) ^ (j + 1) * r)) * hk
        + ((p : ZMod (p ^ n)) ^ (j + 1) * r * k * α) * hs
        + (α * (v' + v) + β) * hv'd
  obtain ⟨v, -, r, hr⟩ := key n
  exact ⟨v, by rw [hr, pow_succ, p_pow_eq_zero]; simp⟩

end zmod

/-- `F_p[X]/(X^2 - α1 X - α0)` has a nontrivial idempotent, in coordinates. -/
def Q (p : ℕ) (α0 α1 : ZMod p) : Prop :=
  ∃ g0 g1 : ZMod p, g0 * g0 + g1 * g1 * α0 = g0 ∧ 2 * g0 * g1 + g1 * g1 * α1 = g1 ∧
    ¬(g0 = 0 ∧ g1 = 0) ∧ ¬(g0 = 1 ∧ g1 = 0)

section field

variable {p : ℕ} [hp : Fact p.Prime]

theorem two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')

theorem Q_odd (hp2 : p ≠ 2) (α0 α1 : ZMod p) (hδ : α1 ^ 2 + 4 * α0 ≠ 0) :
    Q p α0 α1 ↔ IsSquare (α1 ^ 2 + 4 * α0) := by
  have h2 := two_ne_zero' hp2
  constructor
  · rintro ⟨g0, g1, e1, e2, n0, n1⟩
    have hg1 : g1 ≠ 0 := by
      intro hg1
      subst hg1
      have : g0 * (g0 - 1) = 0 := by linear_combination e1
      rcases mul_eq_zero.1 this with h | h
      · exact n0 ⟨h, rfl⟩
      · exact n1 ⟨by linear_combination h, rfl⟩
    have e3 : 2 * g0 + g1 * α1 = 1 := by
      have : g1 * (2 * g0 + g1 * α1 - 1) = 0 := by linear_combination e2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hg1
      · linear_combination h
    have e4 : g1 ^ 2 * (α1 ^ 2 + 4 * α0) = 1 := by
      linear_combination 4 * e1 + (g1 * α1 + 1 - 2 * g0) * e3
    refine ⟨g1⁻¹, ?_⟩
    field_simp
    linear_combination e4
  · rintro ⟨β, hβ⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      simp at hβ
      exact hδ hβ
    refine ⟨(1 - α1 / β) / 2, 1 / β, ?_, ?_, ?_, ?_⟩
    · field_simp
      linear_combination hβ
    · field_simp
      ring
    · simp [hβ0]
    · simp [hβ0]

theorem sq_mul (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (h : IsSquare a ↔ IsSquare b) :
    IsSquare (a * b) := by
  rw [ZMod.euler_criterion p (mul_ne_zero ha hb), mul_pow]
  rw [ZMod.euler_criterion p ha, ZMod.euler_criterion p hb] at h
  rcases ZMod.pow_div_two_eq_neg_one_or_one p ha with h1 | h1 <;>
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hb with h2 | h2 <;>
    simp_all

end field


section generic

variable {R A B : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

theorem coord0 (e : Module.Basis (Fin 2) R A) (h0 : e 0 = 1) (c0 c1 : R) :
    e.repr (algebraMap R A c0 + algebraMap R A c1 * e 1) 0 = c0 := by
  have : algebraMap R A c0 + algebraMap R A c1 * e 1 = c0 • e 0 + c1 • e 1 := by
    rw [h0, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [this]; simp [Finsupp.single_apply]

theorem coord1 (e : Module.Basis (Fin 2) R A) (h0 : e 0 = 1) (c0 c1 : R) :
    e.repr (algebraMap R A c0 + algebraMap R A c1 * e 1) 1 = c1 := by
  have : algebraMap R A c0 + algebraMap R A c1 * e 1 = c0 • e 0 + c1 • e 1 := by
    rw [h0, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [this]; simp [Finsupp.single_apply]

theorem expand (e : Module.Basis (Fin 2) R A) (h0 : e 0 = 1) (z : A) :
    z = algebraMap R A (e.repr z 0) + algebraMap R A (e.repr z 1) * e 1 := by
  conv_lhs => rw [← e.sum_repr z]
  rw [Fin.sum_univ_two, h0, Algebra.smul_def, Algebra.smul_def, mul_one]

theorem repl (e : Module.Basis (Fin 2) R A) (w : A) (h : IsUnit (e.repr w 1)) :
    ∃ f : Module.Basis (Fin 2) R A, f 0 = e 0 ∧ f 1 = w := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c0, hw⟩ : ∃ c0 : R, w = c0 • e 0 + (u : R) • e 1 :=
    ⟨e.repr w 0, by conv_lhs => rw [← e.sum_repr w]
                    rw [Fin.sum_univ_two, hu]⟩
  subst hw
  have hli : LinearIndependent R ![e 0, c0 • e 0 + (u : R) • e 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h' : (s + t * c0) • e 0 + (t * (u : R)) • e 1 = 0 := by
      rw [← hst, smul_add, smul_smul, smul_smul, add_smul]; abel
    have k0 := congrArg (fun m => e.repr m 0) h'
    have k1 := congrArg (fun m => e.repr m 1) h'
    have k0' : s + t * c0 = 0 := by simpa using k0
    have k1' : t * (u : R) = 0 := by simpa using k1
    have ht : t = 0 := by
      have := congrArg (· * (↑u⁻¹ : R)) k1'
      simpa [mul_assoc] using this
    subst ht
    exact ⟨by simpa using k0', rfl⟩
  have hsp : ⊤ ≤ Submodule.span R (Set.range ![e 0, c0 • e 0 + (u : R) • e 1]) := by
    have he1 : e 1 = (↑u⁻¹ : R) • (c0 • e 0 + (u : R) • e 1) - ((↑u⁻¹ : R) * c0) • e 0 := by
      rw [smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul]; abel
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · simp only [Fin.mk_one]
      have hm := Submodule.sub_mem (Submodule.span R (Set.range ![e 0, c0 • e 0 + (u : R) • e 1]))
        (Submodule.smul_mem _ (↑u⁻¹ : R) (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ ((↑u⁻¹ : R) * c0) (Submodule.subset_span ⟨0, rfl⟩))
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at hm
      rw [← he1] at hm
      exact hm
  exact ⟨Module.Basis.mk hli hsp, by simp, by simp⟩

theorem discr_NF (e : Module.Basis (Fin 2) R A) (h0 : e 0 = 1) (a0 a1 : R)
    (hx : e 1 * e 1 = algebraMap R A a0 + algebraMap R A a1 * e 1) :
    Algebra.discr R ⇑e = a1 ^ 2 + 4 * a0 := by
  have tr : ∀ z : A, Algebra.trace R A z = e.repr z 0 + e.repr (z * e 1) 1 := by
    intro z
    rw [Algebra.trace_eq_matrix_trace e, Matrix.trace_fin_two, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.leftMulMatrix_eq_repr_mul, h0, mul_one]
  have r1 : (1 : A) = algebraMap R A 1 + algebraMap R A 0 * e 1 := by simp
  have rx : e 1 = algebraMap R A 0 + algebraMap R A 1 * e 1 := by simp
  have rxxx : e 1 * e 1 * e 1 = algebraMap R A (a0 * a1) + algebraMap R A (a0 + a1 ^ 2) * e 1 := by
    rw [hx]; simp only [map_mul, map_add, map_pow]; linear_combination (algebraMap R A a1) * hx
  have t1 : Algebra.trace R A 1 = 2 := by
    rw [tr, one_mul]
    rw [r1, coord0 e h0]
    rw [rx, coord1 e h0]; norm_num
  have t2 : Algebra.trace R A (e 1) = a1 := by
    rw [tr, hx, coord1 e h0]
    rw [rx, coord0 e h0]; simp
  have t3 : Algebra.trace R A (e 1 * e 1) = 2 * a0 + a1 ^ 2 := by
    rw [tr, rxxx, coord1 e h0, hx, coord0 e h0]; ring
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0, mul_one, one_mul]
  rw [t1, t2, t3]; ring

theorem discr_unit_transfer (b e : Module.Basis (Fin 2) R A) (hb : IsUnit (Algebra.discr R ⇑b)) :
    IsUnit (Algebra.discr R ⇑e) := by
  have : ⇑b = Matrix.vecMul (⇑e) ((e.toMatrix b).map (algebraMap R A)) := by
    funext j
    rw [← e.sum_toMatrix_smul_self b j]
    simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]
  rw [this, Algebra.discr_of_matrix_vecMul] at hb
  exact isUnit_of_mul_isUnit_right hb

theorem iso_of (eA : Module.Basis (Fin 2) R A) (eB : Module.Basis (Fin 2) R B) (hA0 : eA 0 = 1)
    (hB0 : eB 0 = 1) (a0 a1 : R)
    (hA : eA 1 * eA 1 = algebraMap R A a0 + algebraMap R A a1 * eA 1)
    (hB : eB 1 * eB 1 = algebraMap R B a0 + algebraMap R B a1 * eB 1) :
    Nonempty (A ≃ₐ[R] B) := by
  let l : A ≃ₗ[R] B := eA.equiv eB (Equiv.refl _)
  have hl : ∀ i, l (eA i) = eB i := fun i => by simp [l, Module.Basis.equiv_apply]
  have h1 : l 1 = 1 := by rw [← hA0, hl, hB0]
  have hl2 : ∀ c0 c1 : R, l (algebraMap R A c0 + algebraMap R A c1 * eA 1)
      = algebraMap R B c0 + algebraMap R B c1 * eB 1 := by
    intro c0 c1
    rw [← Algebra.smul_def, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_add, map_smul, map_smul, h1, hl]
  have hmul : ∀ x y : A, l (x * y) = l x * l y := by
    intro x y
    obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, x = algebraMap R A x0 + algebraMap R A x1 * eA 1 :=
      ⟨_, _, expand eA hA0 x⟩
    obtain ⟨y0, y1, rfl⟩ : ∃ y0 y1, y = algebraMap R A y0 + algebraMap R A y1 * eA 1 :=
      ⟨_, _, expand eA hA0 y⟩
    have hp : (algebraMap R A x0 + algebraMap R A x1 * eA 1)
        * (algebraMap R A y0 + algebraMap R A y1 * eA 1)
        = algebraMap R A (x0 * y0 + x1 * y1 * a0)
          + algebraMap R A (x0 * y1 + x1 * y0 + x1 * y1 * a1) * eA 1 := by
      simp only [map_add, map_mul]
      linear_combination (algebraMap R A x1 * algebraMap R A y1) * hA
    rw [hp, hl2, hl2, hl2]
    simp only [map_add, map_mul]
    linear_combination (-(algebraMap R B x1 * algebraMap R B y1)) * hB
  exact ⟨AlgEquiv.ofLinearEquiv l h1 hmul⟩

end generic

/-- nontrivial idempotent in `A/pA` -/
def P (A : Type) [CommRing A] (p : ℕ) : Prop :=
  ∃ E : A ⧸ Ideal.span {(p : A)}, E * E = E ∧ E ≠ 0 ∧ E ≠ 1

theorem P_iff {A B : Type} [CommRing A] [CommRing B] (p : ℕ)
    (φ : (A ⧸ Ideal.span {(p : A)}) ≃+* (B ⧸ Ideal.span {(p : B)})) : P A p ↔ P B p := by
  constructor
  · rintro ⟨E, h1, h2, h3⟩
    refine ⟨φ E, by rw [← map_mul, h1], ?_, ?_⟩
    · rw [Ne, map_eq_zero_iff φ φ.injective]; exact h2
    · rw [Ne, ← map_one φ, φ.injective.eq_iff]; exact h3
  · rintro ⟨E, h1, h2, h3⟩
    refine ⟨φ.symm E, by rw [← map_mul, h1], ?_, ?_⟩
    · rw [Ne, map_eq_zero_iff φ.symm φ.symm.injective]; exact h2
    · rw [Ne, ← map_one φ.symm, φ.symm.injective.eq_iff]; exact h3


theorem z2a : ∀ t : ZMod 2, t ^ 2 ≠ 0 → t = 1 := by decide

theorem z2b : ∀ s t : ZMod 2, (Q 2 s 1 ↔ Q 2 t 1) → s = t := by unfold Q; decide

theorem z2c : (4 : ZMod 2) = 0 ∧ (2 : ZMod 2) = 0 := by decide

section mainsec

variable {p n : ℕ} [hp : Fact p.Prime]

theorem NF (hn : 0 < n) (A : Type) [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (b : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (hb : IsUnit (Algebra.discr (ZMod (p ^ n)) ⇑b)) :
    ∃ (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (a0 a1 : ZMod (p ^ n)), e 0 = 1 ∧
      e 1 * e 1 = algebraMap _ A a0 + algebraMap _ A a1 * e 1 ∧ IsUnit (a1 ^ 2 + 4 * a0) := by
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' hp.out.one_lt⟩
  obtain ⟨e, he0⟩ : ∃ e : Module.Basis (Fin 2) (ZMod (p ^ n)) A, e 0 = 1 := by
    by_cases hu1 : IsUnit (b.repr 1 1)
    · obtain ⟨f, -, hf1⟩ := repl b 1 hu1
      exact ⟨f.reindex (Equiv.swap 0 1), by simp [hf1]⟩
    by_cases hu0 : IsUnit (b.repr 1 0)
    · have : (b.reindex (Equiv.swap 0 1)).repr 1 1 = b.repr 1 0 := by simp
      obtain ⟨f, -, hf1⟩ := repl (b.reindex (Equiv.swap 0 1)) 1 (this ▸ hu0)
      exact ⟨f.reindex (Equiv.swap 0 1), by simp [hf1]⟩
    exfalso
    rw [isUnit_iff_red hn, not_not] at hu0 hu1
    obtain ⟨s0, hs0⟩ := (red_eq_zero_iff hn _).1 hu0
    obtain ⟨s1, hs1⟩ := (red_eq_zero_iff hn _).1 hu1
    have hpA : ∀ m : A, (p : ZMod (p ^ n)) • m = (p : A) * m := by
      intro m; rw [Algebra.smul_def, map_natCast]
    have h1 : (1 : A) = (p : A) * (s0 • b 0 + s1 • b 1) := by
      conv_lhs => rw [← b.sum_repr 1]
      rw [Fin.sum_univ_two, hs0, hs1, mul_smul, mul_smul, ← smul_add, hpA]
    have hpn : (p : A) ^ n = 0 := by
      rw [← map_natCast (algebraMap (ZMod (p ^ n)) A), ← map_pow, p_pow_eq_zero, map_zero]
    have h10 : (1 : A) = 0 := by
      calc (1 : A) = 1 ^ n := (one_pow n).symm
        _ = (p : A) ^ n * (s0 • b 0 + s1 • b 1) ^ n := by rw [← mul_pow, ← h1]
        _ = 0 := by rw [hpn, zero_mul]
    apply b.ne_zero 0
    rw [← one_mul (b 0), h10, zero_mul]
  refine ⟨e, e.repr (e 1 * e 1) 0, e.repr (e 1 * e 1) 1, he0, expand e he0 _, ?_⟩
  rw [← discr_NF e he0 _ _ (expand e he0 _)]
  exact discr_unit_transfer b e hb

theorem memI (hn : 0 < n) {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (h0 : e 0 = 1) (c0 c1 : ZMod (p ^ n)) :
    algebraMap _ A c0 + algebraMap _ A c1 * e 1 ∈ Ideal.span {(p : A)} ↔
      red p n hn c0 = 0 ∧ red p n hn c1 = 0 := by
  have hpA : (p : A) = algebraMap (ZMod (p ^ n)) A (p : ZMod (p ^ n)) := (map_natCast _ _).symm
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, w = algebraMap _ A w0 + algebraMap _ A w1 * e 1 :=
      ⟨_, _, expand e h0 w⟩
    have hw' : algebraMap _ A ((p : ZMod (p ^ n)) * w0)
        + algebraMap _ A ((p : ZMod (p ^ n)) * w1) * e 1
        = algebraMap _ A c0 + algebraMap _ A c1 * e 1 := by
      rw [← hw, hpA]; simp only [map_mul]; ring
    have k0 := congrArg (fun z => e.repr z 0) hw'
    have k1 := congrArg (fun z => e.repr z 1) hw'
    simp only [coord0 e h0, coord1 e h0] at k0 k1
    rw [← k0, ← k1, map_mul, map_mul, red_p]; simp
  · rintro ⟨h0', h1'⟩
    obtain ⟨s0, rfl⟩ := (red_eq_zero_iff hn _).1 h0'
    obtain ⟨s1, rfl⟩ := (red_eq_zero_iff hn _).1 h1'
    exact ⟨algebraMap _ A s0 + algebraMap _ A s1 * e 1, by rw [hpA]; simp only [map_mul]; ring⟩

theorem PQ (hn : 0 < n) {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (h0 : e 0 = 1) (a0 a1 : ZMod (p ^ n))
    (hx : e 1 * e 1 = algebraMap _ A a0 + algebraMap _ A a1 * e 1) :
    P A p ↔ Q p (red p n hn a0) (red p n hn a1) := by
  have hsq : ∀ c0 c1 : ZMod (p ^ n),
      (algebraMap _ A c0 + algebraMap _ A c1 * e 1) * (algebraMap _ A c0 + algebraMap _ A c1 * e 1)
        - (algebraMap _ A c0 + algebraMap _ A c1 * e 1)
      = algebraMap _ A (c0 * c0 + c1 * c1 * a0 - c0)
        + algebraMap _ A (2 * c0 * c1 + c1 * c1 * a1 - c1) * e 1 := by
    intro c0 c1
    simp only [map_add, map_sub, map_mul, map_ofNat]
    linear_combination (algebraMap _ A c1 * algebraMap _ A c1) * hx
  have hsub1 : ∀ c0 c1 : ZMod (p ^ n),
      (algebraMap _ A c0 + algebraMap _ A c1 * e 1) - 1
      = algebraMap _ A (c0 - 1) + algebraMap _ A c1 * e 1 := by
    intro c0 c1; simp only [map_sub, map_one]; ring
  have kidem : ∀ z : A, Ideal.Quotient.mk (Ideal.span {(p : A)}) z * Ideal.Quotient.mk _ z
      = Ideal.Quotient.mk _ z ↔ z * z - z ∈ Ideal.span {(p : A)} := by
    intro z
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, sub_eq_zero]
  have kzero : ∀ z : A, Ideal.Quotient.mk (Ideal.span {(p : A)}) z = 0 ↔
      z ∈ Ideal.span {(p : A)} :=
    fun z => Ideal.Quotient.eq_zero_iff_mem
  have kone : ∀ z : A, Ideal.Quotient.mk (Ideal.span {(p : A)}) z = 1 ↔
      z - 1 ∈ Ideal.span {(p : A)} := by
    intro z
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  constructor
  · rintro ⟨E, hE, hE0, hE1⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective E
    obtain ⟨c0, c1, rfl⟩ : ∃ c0 c1, z = algebraMap _ A c0 + algebraMap _ A c1 * e 1 :=
      ⟨_, _, expand e h0 z⟩
    rw [kidem, hsq, memI hn e h0] at hE
    rw [Ne, kzero, memI hn e h0] at hE0
    rw [Ne, kone, hsub1, memI hn e h0] at hE1
    refine ⟨red p n hn c0, red p n hn c1, ?_, ?_, hE0, ?_⟩
    · have := hE.1
      simp only [map_sub, map_add, map_mul] at this
      linear_combination this
    · have := hE.2
      simp only [map_sub, map_add, map_mul, map_ofNat] at this
      linear_combination this
    · rintro ⟨k0, k1⟩
      exact hE1 ⟨by rw [map_sub, map_one, k0, sub_self], k1⟩
  · rintro ⟨g0, g1, e1, e2, n0, n1⟩
    obtain ⟨c0, rfl⟩ := ZMod.ringHom_surjective (red p n hn) g0
    obtain ⟨c1, rfl⟩ := ZMod.ringHom_surjective (red p n hn) g1
    refine ⟨Ideal.Quotient.mk _ (algebraMap _ A c0 + algebraMap _ A c1 * e 1), ?_, ?_, ?_⟩
    · rw [kidem, hsq, memI hn e h0]
      simp only [map_sub, map_add, map_mul, map_ofNat]
      exact ⟨by linear_combination e1, by linear_combination e2⟩
    · rw [Ne, kzero, memI hn e h0]; exact n0
    · rw [Ne, kone, hsub1, memI hn e h0]
      rintro ⟨k0, k1⟩
      exact n1 ⟨by rw [map_sub, map_one] at k0; linear_combination k0, k1⟩

theorem classify (hn : 0 < n) (a0 a1 b0 b1 : ZMod (p ^ n)) (hA : IsUnit (a1 ^ 2 + 4 * a0))
    (hB : IsUnit (b1 ^ 2 + 4 * b0))
    (hQ : Q p (red p n hn a0) (red p n hn a1) ↔ Q p (red p n hn b0) (red p n hn b1)) :
    ∃ u v : ZMod (p ^ n), IsUnit u ∧ u * b1 + 2 * v = a1 ∧ u ^ 2 * b0 + v ^ 2 = a0 + a1 * v := by
  rw [isUnit_iff_red hn] at hA hB
  by_cases hp2 : p = 2
  · subst hp2
    have h4 : red 2 n hn 4 = 0 := by rw [map_ofNat]; exact z2c.1
    have h2 : red 2 n hn 2 = 0 := by rw [map_ofNat]; exact z2c.2
    have ha1 : red 2 n hn a1 = 1 := by
      have hA' := hA
      simp only [map_add, map_mul, map_pow, h4, zero_mul, add_zero] at hA'
      exact z2a _ hA'
    have hb1 : red 2 n hn b1 = 1 := by
      have hB' := hB
      simp only [map_add, map_mul, map_pow, h4, zero_mul, add_zero] at hB'
      exact z2a _ hB'
    have hab : red 2 n hn a0 = red 2 n hn b0 := by
      rw [ha1, hb1] at hQ
      exact z2b _ _ hQ
    obtain ⟨v, hv⟩ := hensel hn (b1 ^ 2 + 4 * b0) (-(a1 * (b1 ^ 2 + 4 * b0)))
      (a1 ^ 2 * b0 - a0 * b1 ^ 2) 0 (by simp [ha1, hb1, hab])
      (by rw [mul_zero, zero_add, map_neg, map_mul, ha1, one_mul, neg_ne_zero]; exact hB)
    have hb1u : IsUnit b1 := (isUnit_iff_red hn _).2 (by rw [hb1]; exact one_ne_zero)
    obtain ⟨binv, hbinv⟩ := hb1u.exists_right_inv
    refine ⟨(a1 - 2 * v) * binv, v, ?_, ?_, ?_⟩
    · rw [isUnit_iff_red hn]
      have hbi : red 2 n hn binv = 1 := by
        have := congrArg (red 2 n hn) hbinv
        rw [map_mul, hb1, one_mul, map_one] at this
        exact this
      rw [map_mul, map_sub, map_mul, h2, ha1, hbi]; simp
    · linear_combination (a1 - 2 * v) * hbinv
    · linear_combination binv ^ 2 * hv - (v ^ 2 - a0 - a1 * v) * (b1 * binv + 1) * hbinv
  · have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' hp2
    have eA : red p n hn (a1 ^ 2 + 4 * a0) = red p n hn a1 ^ 2 + 4 * red p n hn a0 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
    have eB : red p n hn (b1 ^ 2 + 4 * b0) = red p n hn b1 ^ 2 + 4 * red p n hn b0 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [eA] at hA
    rw [eB] at hB
    rw [Q_odd hp2 _ _ hA, Q_odd hp2 _ _ hB] at hQ
    obtain ⟨β, hβ⟩ := sq_mul _ _ hA hB hQ
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hβ
      exact mul_ne_zero hA hB hβ
    obtain ⟨w0, hw0⟩ := ZMod.ringHom_surjective (red p n hn)
      (β * (red p n hn b1 ^ 2 + 4 * red p n hn b0)⁻¹)
    obtain ⟨w, hw⟩ := hensel hn (b1 ^ 2 + 4 * b0) 0 (-(a1 ^ 2 + 4 * a0)) w0
      (by
        rw [map_add, map_add, map_mul, map_mul, map_pow, map_neg, eA, eB, hw0, map_zero, zero_mul,
          add_zero]
        generalize red p n hn b1 ^ 2 + 4 * red p n hn b0 = dB at hB hβ ⊢
        generalize red p n hn a1 ^ 2 + 4 * red p n hn a0 = dA at hA hβ ⊢
        field_simp
        linear_combination -hβ)
      (by
        rw [map_add, map_mul, map_mul, map_zero, add_zero, eB, hw0, map_ofNat]
        exact mul_ne_zero (mul_ne_zero h2 hB) (mul_ne_zero hβ0 (inv_ne_zero hB)))
    have hwu : IsUnit w := by
      rw [isUnit_iff_red hn]
      intro hw0'
      have := congrArg (red p n hn) hw
      rw [map_add, map_add, map_mul, map_mul, map_pow, map_neg, eA, hw0', map_zero] at this
      apply hA
      linear_combination -this
    obtain ⟨i2, hi2⟩ : ∃ i2, (2 : ZMod (p ^ n)) * i2 = 1 :=
      ((isUnit_iff_red hn 2).2 (by rw [map_ofNat]; exact h2)).exists_right_inv
    refine ⟨w, (a1 - w * b1) * i2, hwu, by linear_combination (a1 - w * b1) * hi2, ?_⟩
    linear_combination i2 ^ 2 * hw
      + (a1 * (a1 - w * b1) * i2 - (w ^ 2 * b0 - a0) * (2 * i2 + 1)) * hi2

end mainsec

section dichotomy

variable {p n : ℕ} [hp : Fact p.Prime]

theorem Q_of_root (α0 α1 r : ZMod p) (hδ : α1 ^ 2 + 4 * α0 ≠ 0) (hr : r ^ 2 = α0 + α1 * r) :
    Q p α0 α1 := by
  have hd : 2 * r - α1 ≠ 0 := by
    intro h
    apply hδ
    linear_combination (2 * r - α1) * h - 4 * hr
  obtain ⟨i, hi⟩ : ∃ i, i * (2 * r - α1) = 1 := ⟨(2 * r - α1)⁻¹, inv_mul_cancel₀ hd⟩
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  refine ⟨(r - α1) * i, i, ?_, ?_, ?_, ?_⟩
  · linear_combination (-i ^ 2) * hr + (r - α1) * i * hi
  · linear_combination i * hi
  · rintro ⟨-, h⟩; exact hi0 h
  · rintro ⟨-, h⟩; exact hi0 h

theorem roots_of_Q (α0 α1 : ZMod p) (hQ : Q p α0 α1) :
    ∃ r1 r2 : ZMod p, r1 ≠ r2 ∧ r1 ^ 2 = α0 + α1 * r1 ∧ r2 ^ 2 = α0 + α1 * r2 := by
  obtain ⟨g0, g1, e1, e2, n0, n1⟩ := hQ
  have hg1 : g1 ≠ 0 := by
    intro hg1
    subst hg1
    have : g0 * (g0 - 1) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h | h
    · exact n0 ⟨h, rfl⟩
    · exact n1 ⟨by linear_combination h, rfl⟩
  have e3 : 2 * g0 + g1 * α1 = 1 := by
    have : g1 * (2 * g0 + g1 * α1 - 1) = 0 := by linear_combination e2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hg1
    · linear_combination h
  obtain ⟨j, hj⟩ : ∃ j, g1 * j = 1 := ⟨g1⁻¹, mul_inv_cancel₀ hg1⟩
  refine ⟨-g0 * j, (1 - g0) * j, ?_, ?_, ?_⟩
  · intro h
    have : j = 0 := by linear_combination -h
    rw [this, mul_zero] at hj
    exact zero_ne_one hj
  · linear_combination (-j ^ 2) * e1 + (g0 * j ^ 2) * e3 + (α0 * (g1 * j + 1) - α1 * g0 * j) * hj
  · linear_combination (-j ^ 2) * e1 + ((g0 - 1) * j ^ 2) * e3
      + (α0 * (g1 * j + 1) + α1 * (1 - g0) * j) * hj

theorem mul_form {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x a0 a1 : R)
    (X : A) (hx : X * X = algebraMap R A a0 + algebraMap R A a1 * X) (x0 x1 y0 y1 : R) :
    (algebraMap R A x0 + algebraMap R A x1 * X) * (algebraMap R A y0 + algebraMap R A y1 * X)
      = algebraMap R A (x0 * y0 + x1 * y1 * a0)
        + algebraMap R A (x0 * y1 + x1 * y0 + x1 * y1 * a1) * X := by
  simp only [map_add, map_mul]
  linear_combination (algebraMap R A x1 * algebraMap R A y1) * hx

/-- evaluation `x ↦ r` composed with reduction mod `p` -/
noncomputable def psi (hn : 0 < n) {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (r : ZMod p) (z : A) : ZMod p :=
  red p n hn (e.repr z 0) + red p n hn (e.repr z 1) * r

theorem psi_spec (hn : 0 < n) {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (h0 : e 0 = 1) (r : ZMod p) (c0 c1 : ZMod (p ^ n)) :
    psi hn e r (algebraMap _ A c0 + algebraMap _ A c1 * e 1) = red p n hn c0 + red p n hn c1 * r := by
  simp only [psi, coord0 e h0, coord1 e h0]

/-- the ring hom `A → F_p`, `x ↦ r`, for a root `r` mod `p` -/
noncomputable def psiHom (hn : 0 < n) {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (h0 : e 0 = 1) (a0 a1 : ZMod (p ^ n))
    (hx : e 1 * e 1 = algebraMap _ A a0 + algebraMap _ A a1 * e 1) (r : ZMod p)
    (hr : r ^ 2 = red p n hn a0 + red p n hn a1 * r) : A →+* ZMod p where
  toFun := psi hn e r
  map_one' := by
    rw [show (1 : A) = algebraMap (ZMod (p ^ n)) A 1 + algebraMap (ZMod (p ^ n)) A 0 * e 1 by simp, psi_spec hn e h0]
    simp
  map_mul' := by
    intro z w
    obtain ⟨z0, z1, rfl⟩ : ∃ z0 z1, z = algebraMap _ A z0 + algebraMap _ A z1 * e 1 :=
      ⟨_, _, expand e h0 z⟩
    obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, w = algebraMap _ A w0 + algebraMap _ A w1 * e 1 :=
      ⟨_, _, expand e h0 w⟩
    rw [mul_form 0 a0 a1 (e 1) hx, psi_spec hn e h0, psi_spec hn e h0, psi_spec hn e h0]
    simp only [map_add, map_mul]
    linear_combination (-(red p n hn z1 * red p n hn w1)) * hr
  map_zero' := by simp [psi]
  map_add' := by
    intro z w
    simp only [psi, map_add, Finsupp.add_apply]
    ring

theorem psiHom_apply (hn : 0 < n) {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (h0 : e 0 = 1) (a0 a1 : ZMod (p ^ n))
    (hx : e 1 * e 1 = algebraMap _ A a0 + algebraMap _ A a1 * e 1) (r : ZMod p)
    (hr : r ^ 2 = red p n hn a0 + red p n hn a1 * r) (c0 c1 : ZMod (p ^ n)) :
    psiHom hn e h0 a0 a1 hx r hr (algebraMap _ A c0 + algebraMap _ A c1 * e 1)
      = red p n hn c0 + red p n hn c1 * r :=
  psi_spec hn e h0 r c0 c1

theorem split_case (hn : 0 < n) {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (h0 : e 0 = 1) (a0 a1 : ZMod (p ^ n))
    (hx : e 1 * e 1 = algebraMap _ A a0 + algebraMap _ A a1 * e 1)
    (hQ : Q p (red p n hn a0) (red p n hn a1)) :
    Nonempty ((A ⧸ Ideal.span {(p : A)}) ≃+* ZMod p × ZMod p) := by
  obtain ⟨r1, r2, hne, hr1, hr2⟩ := roots_of_Q _ _ hQ
  have hd : r1 - r2 ≠ 0 := sub_ne_zero.2 hne
  let Ψ : A →+* ZMod p × ZMod p :=
    (psiHom hn e h0 a0 a1 hx r1 hr1).prod (psiHom hn e h0 a0 a1 hx r2 hr2)
  have hΨ : ∀ c0 c1 : ZMod (p ^ n), Ψ (algebraMap _ A c0 + algebraMap _ A c1 * e 1)
      = (red p n hn c0 + red p n hn c1 * r1, red p n hn c0 + red p n hn c1 * r2) := by
    intro c0 c1
    simp only [Ψ, RingHom.prod_apply, psiHom_apply]
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨s, t⟩
    obtain ⟨c1, hc1⟩ := ZMod.ringHom_surjective (red p n hn) ((s - t) / (r1 - r2))
    obtain ⟨c0, hc0⟩ := ZMod.ringHom_surjective (red p n hn) (s - (s - t) / (r1 - r2) * r1)
    refine ⟨algebraMap _ A c0 + algebraMap _ A c1 * e 1, ?_⟩
    rw [hΨ, hc0, hc1, Prod.mk.injEq]
    constructor
    · ring
    · field_simp
      ring
  have hker : RingHom.ker Ψ = Ideal.span {(p : A)} := by
    ext z
    obtain ⟨c0, c1, rfl⟩ : ∃ c0 c1, z = algebraMap _ A c0 + algebraMap _ A c1 * e 1 :=
      ⟨_, _, expand e h0 z⟩
    rw [RingHom.mem_ker, memI hn e h0, hΨ, Prod.mk_eq_zero]
    constructor
    · rintro ⟨k1, k2⟩
      have h1 : red p n hn c1 * (r1 - r2) = 0 := by linear_combination k1 - k2
      have h1' : red p n hn c1 = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact h
        · exact absurd h hd
      refine ⟨?_, h1'⟩
      rw [h1', zero_mul, add_zero] at k1
      exact k1
    · rintro ⟨k1, k2⟩
      rw [k1, k2]; simp
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

theorem nonsplit_case (hn : 0 < n) {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (e : Module.Basis (Fin 2) (ZMod (p ^ n)) A) (h0 : e 0 = 1) (a0 a1 : ZMod (p ^ n))
    (hx : e 1 * e 1 = algebraMap _ A a0 + algebraMap _ A a1 * e 1)
    (hD : IsUnit (a1 ^ 2 + 4 * a0)) (hQ : ¬ Q p (red p n hn a0) (red p n hn a1)) :
    Nonempty ((A ⧸ Ideal.span {(p : A)}) ≃+* GaloisField p 2) := by
  have hδ : red p n hn a1 ^ 2 + 4 * red p n hn a0 ≠ 0 := by
    rw [isUnit_iff_red hn] at hD
    simpa only [map_add, map_mul, map_pow, map_ofNat] using hD
  have hN : ∀ c0 c1 : ZMod (p ^ n), ¬(red p n hn c0 = 0 ∧ red p n hn c1 = 0) →
      IsUnit (c0 ^ 2 + a1 * c0 * c1 - a0 * c1 ^ 2) := by
    intro c0 c1 hc
    rw [isUnit_iff_red hn]
    intro hN0
    simp only [map_sub, map_add, map_mul, map_pow] at hN0
    by_cases h1 : red p n hn c1 = 0
    · apply hc
      refine ⟨?_, h1⟩
      rw [h1] at hN0
      simp only [mul_zero, zero_pow two_ne_zero, sub_zero, add_zero] at hN0
      exact pow_eq_zero_iff (two_ne_zero) |>.1 hN0
    · apply hQ
      generalize red p n hn c0 = γ0 at hN0
      generalize red p n hn c1 = γ1 at hN0 h1
      generalize red p n hn a0 = α0 at hN0 hδ ⊢
      generalize red p n hn a1 = α1 at hN0 hδ ⊢
      have hj : γ1 * γ1⁻¹ = 1 := mul_inv_cancel₀ h1
      apply Q_of_root α0 α1 (-γ0 * γ1⁻¹) hδ
      linear_combination (γ1⁻¹ ^ 2) * hN0 + (α0 * (γ1 * γ1⁻¹ + 1) - α1 * γ0 * γ1⁻¹) * hj
  have h1I : (1 : A) ∉ Ideal.span {(p : A)} := by
    rw [show (1 : A) = algebraMap (ZMod (p ^ n)) A 1 + algebraMap (ZMod (p ^ n)) A 0 * e 1 by simp, memI hn e h0]
    simp
  have hmax : (Ideal.span {(p : A)}).IsMaximal := by
    apply Ideal.Quotient.maximal_of_isField
    refine ⟨⟨0, 1, ?_⟩, mul_comm, ?_⟩
    · intro h
      apply h1I
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
      exact h.symm
    · intro a ha
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c0, c1, rfl⟩ : ∃ c0 c1, z = algebraMap _ A c0 + algebraMap _ A c1 * e 1 :=
        ⟨_, _, expand e h0 z⟩
      have hc : ¬(red p n hn c0 = 0 ∧ red p n hn c1 = 0) := by
        rw [← memI hn e h0, ← Ideal.Quotient.eq_zero_iff_mem]; exact ha
      obtain ⟨Ninv, hNinv⟩ := (hN c0 c1 hc).exists_right_inv
      refine ⟨Ideal.Quotient.mk _
        ((algebraMap _ A (c0 + c1 * a1) - algebraMap _ A c1 * e 1) * algebraMap _ A Ninv), ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : A)}))]
      congr 1
      have hz : (algebraMap _ A c0 + algebraMap _ A c1 * e 1)
          * (algebraMap _ A (c0 + c1 * a1) - algebraMap _ A c1 * e 1)
          = algebraMap _ A (c0 ^ 2 + a1 * c0 * c1 - a0 * c1 ^ 2) := by
        simp only [map_add, map_mul, map_sub, map_pow]
        linear_combination (-(algebraMap _ A c1) ^ 2) * hx
      rw [← mul_assoc, hz, ← map_mul, hNinv, map_one]
  letI : Field (A ⧸ Ideal.span {(p : A)}) := Ideal.Quotient.field _
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let g : ZMod p × ZMod p → A ⧸ Ideal.span {(p : A)} := fun st =>
    Ideal.Quotient.mk _ (algebraMap _ A ((st.1.val : ℕ) : ZMod (p ^ n))
      + algebraMap _ A ((st.2.val : ℕ) : ZMod (p ^ n)) * e 1)
  have hlift : ∀ s : ZMod p, red p n hn ((s.val : ℕ) : ZMod (p ^ n)) = s := by
    intro s; rw [red_natCast, ZMod.natCast_zmod_val]
  have hdiff : ∀ c0 c1 d0 d1 : ZMod (p ^ n),
      (algebraMap _ A c0 + algebraMap _ A c1 * e 1) - (algebraMap _ A d0 + algebraMap _ A d1 * e 1)
      = algebraMap _ A (c0 - d0) + algebraMap _ A (c1 - d1) * e 1 := by
    intro c0 c1 d0 d1; simp only [map_sub]; ring
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨s, t⟩ ⟨s', t'⟩ h
      simp only [g] at h
      rw [Ideal.Quotient.eq, hdiff, memI hn e h0, map_sub, map_sub, hlift, hlift, hlift, hlift,
        sub_eq_zero, sub_eq_zero] at h
      rw [h.1, h.2]
    · intro a
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c0, c1, rfl⟩ : ∃ c0 c1, z = algebraMap _ A c0 + algebraMap _ A c1 * e 1 :=
        ⟨_, _, expand e h0 z⟩
      refine ⟨(red p n hn c0, red p n hn c1), ?_⟩
      simp only [g]
      rw [Ideal.Quotient.eq, hdiff, memI hn e h0, map_sub, map_sub, hlift, hlift]
      simp
  letI : Fintype (A ⧸ Ideal.span {(p : A)}) := Fintype.ofBijective g hg
  letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hcard : Fintype.card (A ⧸ Ideal.span {(p : A)}) = Fintype.card (GaloisField p 2) := by
    rw [← (Fintype.card_of_bijective hg), Fintype.card_eq_nat_card (α := GaloisField p 2),
      GaloisField.card p 2 two_ne_zero, Fintype.card_prod, ZMod.card, sq]
  exact ⟨FiniteField.ringEquivOfCardEq hcard⟩

end dichotomy

end OMA.MO133905

theorem OMA.solution : type_of% @OMA.S_mo_133905.main := by
  intro p n _ hn
  have hn' : 0 < n := hn
  refine ⟨?_, ?_⟩
  · intro A _ _ hA
    obtain ⟨bA, hbA⟩ := hA
    obtain ⟨eA, a0, a1, hA0, hAx, hAu⟩ := OMA.MO133905.NF hn' A bA hbA
    by_cases hQ : OMA.MO133905.Q p (OMA.MO133905.red p n hn' a0) (OMA.MO133905.red p n hn' a1)
    · exact Or.inl (OMA.MO133905.split_case hn' eA hA0 a0 a1 hAx hQ)
    · exact Or.inr (OMA.MO133905.nonsplit_case hn' eA hA0 a0 a1 hAx hAu hQ)
  · intro A B _ _ _ _ hA hB
    constructor
    · rintro ⟨f⟩
      refine ⟨Ideal.quotientEquiv _ _ f.toRingEquiv ?_⟩
      rw [Ideal.map_span, Set.image_singleton]
      simp
    · rintro ⟨φ⟩
      obtain ⟨bA, hbA⟩ := hA
      obtain ⟨bB, hbB⟩ := hB
      obtain ⟨eA, a0, a1, hA0, hAx, hAu⟩ := OMA.MO133905.NF hn' A bA hbA
      obtain ⟨eB, b0, b1, hB0, hBx, hBu⟩ := OMA.MO133905.NF hn' B bB hbB
      have hQ := (OMA.MO133905.PQ hn' eA hA0 a0 a1 hAx).symm.trans
        ((OMA.MO133905.P_iff p φ).trans (OMA.MO133905.PQ hn' eB hB0 b0 b1 hBx))
      obtain ⟨u, v, hu, h1, h2⟩ := OMA.MO133905.classify hn' a0 a1 b0 b1 hAu hBu hQ
      have hz : (algebraMap _ B v + algebraMap _ B u * eB 1)
          * (algebraMap _ B v + algebraMap _ B u * eB 1)
          = algebraMap _ B a0 + algebraMap _ B a1 * (algebraMap _ B v + algebraMap _ B u * eB 1) := by
        have h1' := congrArg (algebraMap (ZMod (p ^ n)) B) h1
        have h2' := congrArg (algebraMap (ZMod (p ^ n)) B) h2
        simp only [map_add, map_mul, map_pow, map_ofNat] at h1' h2'
        linear_combination (algebraMap _ B u) ^ 2 * hBx + (algebraMap _ B u * eB 1) * h1' + h2'
      obtain ⟨f, hf0, hf1⟩ := OMA.MO133905.repl eB (algebraMap _ B v + algebraMap _ B u * eB 1)
        (by rw [OMA.MO133905.coord1 eB hB0]; exact hu)
      exact OMA.MO133905.iso_of eA f hA0 (hf0.trans hB0) a0 a1 hAx (by rw [hf1]; exact hz)
