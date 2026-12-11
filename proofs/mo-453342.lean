import OMAStatements.S_mo_453342

-- Problem: Normalizers in linear algebraic groups
-- Upstream: formal-conjectures statements/mo-453342.lean:0 (declaration OMA.S_mo_453342.main)
-- Credit: @meat-daemon-404 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_453342 Set MvPolynomial

namespace MO453342Counterexample

/-- `SL₂(ℂ)` represented by its four matrix entries `a, b, c, d` with `ad - bc = 1`. -/
structure SL2 where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  det_eq : a * d - b * c = 1

lemma SL2.eq_iff {A B : SL2} (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) :
    A = B := by
  cases A; cases B; simp only at ha hb hc hd; subst ha hb hc hd; rfl

/-- Traceless `2 × 2` matrices `sl₂(ℂ)`: `[[x, y], [z, -x]]`. -/
structure sl2 where
  x : ℂ
  y : ℂ
  z : ℂ

lemma sl2.eq_iff {u v : sl2} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp only at hx hy hz; subst hx hy hz; rfl

def sl2.zero : sl2 := ⟨0, 0, 0⟩
def sl2.add (u v : sl2) : sl2 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def sl2.neg (u : sl2) : sl2 := ⟨-u.x, -u.y, -u.z⟩

/-- Conjugation action of `SL₂(ℂ)` on `sl₂(ℂ)`: `A X A⁻¹`. -/
def act (A : SL2) (u : sl2) : sl2 :=
  ⟨(A.a * A.d + A.b * A.c) * u.x - A.a * A.c * u.y + A.b * A.d * u.z,
   -2 * A.a * A.b * u.x + A.a ^ 2 * u.y - A.b ^ 2 * u.z,
   2 * A.c * A.d * u.x - A.c ^ 2 * u.y + A.d ^ 2 * u.z⟩

def SL2.one : SL2 := ⟨1, 0, 0, 1, by ring⟩

def SL2.mul (A B : SL2) : SL2 :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d, by
    have hA := A.det_eq; have hB := B.det_eq
    calc (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) -
          (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c)
        = (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c) := by ring
      _ = 1 * 1 := by rw [hA, hB]
      _ = 1 := one_mul 1⟩

def SL2.inv (A : SL2) : SL2 :=
  ⟨A.d, -A.b, -A.c, A.a, by
    have hA := A.det_eq
    linear_combination hA⟩

lemma act_one (u : sl2) : act SL2.one u = u := by
  apply sl2.eq_iff <;> simp [act, SL2.one]

lemma act_zero (A : SL2) : act A sl2.zero = sl2.zero := by
  apply sl2.eq_iff <;> simp [act, sl2.zero]

lemma act_add (A : SL2) (u v : sl2) : act A (sl2.add u v) = sl2.add (act A u) (act A v) := by
  apply sl2.eq_iff <;> simp [act, sl2.add] <;> ring

lemma act_neg (A : SL2) (u : sl2) : act A (sl2.neg u) = sl2.neg (act A u) := by
  apply sl2.eq_iff <;> simp [act, sl2.neg] <;> ring

lemma act_mul (A B : SL2) (u : sl2) : act (SL2.mul A B) u = act A (act B u) := by
  apply sl2.eq_iff <;> simp [act, SL2.mul] <;> ring

/-- The semidirect product `G = SL₂(ℂ) ⋉ sl₂(ℂ)`. -/
structure G where
  A : SL2
  X : sl2

lemma G.eq_iff {g h : G} (hA : g.A = h.A) (hX : g.X = h.X) : g = h := by
  cases g; cases h; simp only at hA hX; subst hA hX; rfl

def G.mul (g h : G) : G := ⟨SL2.mul g.A h.A, sl2.add g.X (act g.A h.X)⟩
def G.one : G := ⟨SL2.one, sl2.zero⟩
def G.inv (g : G) : G := ⟨SL2.inv g.A, sl2.neg (act (SL2.inv g.A) g.X)⟩

instance : Group G where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc g h k := by
    change G.mul (G.mul g h) k = G.mul g (G.mul h k)
    apply G.eq_iff
    · apply SL2.eq_iff <;> simp [G.mul, SL2.mul] <;> ring
    · apply sl2.eq_iff <;> simp [G.mul, SL2.mul, sl2.add, act] <;> ring
  one_mul g := by
    change G.mul G.one g = g
    apply G.eq_iff
    · apply SL2.eq_iff <;> simp [G.mul, G.one, SL2.mul, SL2.one]
    · apply sl2.eq_iff <;> simp [G.mul, G.one, SL2.one, sl2.add, sl2.zero, act]
  mul_one g := by
    change G.mul g G.one = g
    apply G.eq_iff
    · apply SL2.eq_iff <;> simp [G.mul, G.one, SL2.mul, SL2.one]
    · apply sl2.eq_iff <;> simp [G.mul, G.one, sl2.add, sl2.zero, act]
  inv_mul_cancel g := by
    change G.mul (G.inv g) g = G.one
    have hA := g.A.det_eq
    apply G.eq_iff
    · apply SL2.eq_iff
      · simp [G.mul, G.inv, G.one, SL2.mul, SL2.inv, SL2.one]; linear_combination hA
      · simp [G.mul, G.inv, G.one, SL2.mul, SL2.inv, SL2.one]; ring
      · simp [G.mul, G.inv, G.one, SL2.mul, SL2.inv, SL2.one]; ring
      · simp [G.mul, G.inv, G.one, SL2.mul, SL2.inv, SL2.one]; linear_combination hA
    · apply sl2.eq_iff <;> (simp [G.mul, G.inv, G.one, sl2.add, sl2.neg, sl2.zero, act, SL2.inv]; try ring)

@[simp] lemma G_mul_A (g h : G) : (g * h).A = SL2.mul g.A h.A := rfl
@[simp] lemma G_mul_X (g h : G) : (g * h).X = sl2.add g.X (act g.A h.X) := rfl
@[simp] lemma G_inv_A (g : G) : g⁻¹.A = SL2.inv g.A := rfl
@[simp] lemma G_inv_X (g : G) : g⁻¹.X = sl2.neg (act (SL2.inv g.A) g.X) := rfl

/-- Coordinate embedding `c : G → Fin 7 → ℂ`. -/
def coord (g : G) : Fin 7 → ℂ
  | ⟨0, _⟩ => g.A.a
  | ⟨1, _⟩ => g.A.b
  | ⟨2, _⟩ => g.A.c
  | ⟨3, _⟩ => g.A.d
  | ⟨4, _⟩ => g.X.x
  | ⟨5, _⟩ => g.X.y
  | ⟨6, _⟩ => g.X.z

lemma coord_injective : Function.Injective coord := by
  intro g h hgh
  have h0 := congrFun hgh 0
  have h1 := congrFun hgh 1
  have h2 := congrFun hgh 2
  have h3 := congrFun hgh 3
  have h4 := congrFun hgh 4
  have h5 := congrFun hgh 5
  have h6 := congrFun hgh 6
  exact G.eq_iff (SL2.eq_iff h0 h1 h2 h3) (sl2.eq_iff h4 h5 h6)

lemma range_coord_zclosed : ZClosed (range coord) := by
  intro v hv
  refine ⟨MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    simp [coord, g.A.det_eq]
  · intro hzero
    simp only [map_sub, map_mul, eval_X, map_one, sub_eq_zero] at hzero
    apply hv
    refine ⟨⟨⟨v 0, v 1, v 2, v 3, hzero⟩, ⟨v 4, v 5, v 6⟩⟩, ?_⟩
    funext i
    fin_cases i <;> rfl

lemma eval_aeval_poly (Ps : Fin 7 → Polynomial ℂ) (f : ℂ → Fin 7 → ℂ)
    (hPs : ∀ i : Fin 7, ∀ t : ℂ, f t i = (Ps i).eval t)
    (p : MvPolynomial (Fin 7) ℂ) (t : ℂ) :
    (MvPolynomial.aeval Ps p).eval t = MvPolynomial.eval (f t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [Polynomial.eval_add, ha, hb]
  | mul_X a i ha => simp [Polynomial.eval_mul, ha, hPs]

/-- Helper: a polynomial curve in `ℂ^7` covered by two disjoint `ZClosed` sets lies entirely in one. -/
lemma zconn_curve {u v : Set (Fin 7 → ℂ)} (hu : ZClosed u) (hv : ZClosed v)
    (f : ℂ → Fin 7 → ℂ)
    (hpoly : ∀ i : Fin 7, ∃ P : Polynomial ℂ, ∀ t : ℂ, f t i = P.eval t)
    (hcov : ∀ t : ℂ, f t ∈ u ∪ v) :
    (∀ t : ℂ, f t ∈ u) ∨ (∀ t : ℂ, f t ∈ v) := by
  by_contra h
  push Not at h
  obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := h
  obtain ⟨p, hpu, hpt₁⟩ := hu (f t₁) ht₁
  obtain ⟨q, hqv, hqt₂⟩ := hv (f t₂) ht₂
  choose Ps hPs using hpoly
  let P : Polynomial ℂ := MvPolynomial.aeval Ps p
  let Q : Polynomial ℂ := MvPolynomial.aeval Ps q
  have hP_eval : ∀ t : ℂ, P.eval t = MvPolynomial.eval (f t) p := eval_aeval_poly Ps f hPs p
  have hQ_eval : ∀ t : ℂ, Q.eval t = MvPolynomial.eval (f t) q := eval_aeval_poly Ps f hPs q
  have hP_ne : P ≠ 0 := by
    intro h0; apply hpt₁; rw [← hP_eval, h0, Polynomial.eval_zero]
  have hQ_ne : Q ≠ 0 := by
    intro h0; apply hqt₂; rw [← hQ_eval, h0, Polynomial.eval_zero]
  have hPQ_ne : P * Q ≠ 0 := mul_ne_zero hP_ne hQ_ne
  have hPQ_zero : ∀ t : ℂ, (P * Q).eval t = 0 := by
    intro t
    rw [Polynomial.eval_mul, hP_eval, hQ_eval]
    rcases hcov t with htu | htv
    · rw [hpu _ htu, zero_mul]
    · rw [hqv _ htv, mul_zero]
  have hPQ_eq : P * Q = 0 := Polynomial.funext (fun t => by rw [hPQ_zero, Polynomial.eval_zero])
  exact hPQ_ne hPQ_eq

/-- Elementary shear matrices `E₁₂(t)` and `E₂₁(t)` in `SL₂(ℂ)`. -/
def E12 (t : ℂ) : SL2 := ⟨1, t, 0, 1, by ring⟩
def E21 (t : ℂ) : SL2 := ⟨1, 0, t, 1, by ring⟩

/-- Subgroup `H = SL₂(ℂ) × {0}`. -/
def H : Subgroup G where
  carrier := { g : G | g.X = sl2.zero }
  mul_mem' {g h} hg hh := by
    change sl2.add g.X (act g.A h.X) = sl2.zero
    rw [hg, hh, act_zero]
    apply sl2.eq_iff <;> simp [sl2.add, sl2.zero]
  one_mem' := rfl
  inv_mem' {g} hg := by
    change sl2.neg (act (SL2.inv g.A) g.X) = sl2.zero
    rw [hg, act_zero]
    apply sl2.eq_iff <;> simp [sl2.neg, sl2.zero]

lemma H_zclosed : ZClosed (coord '' (H : Set G)) := by
  intro v hv
  by_cases hdet : v 0 * v 3 - v 1 * v 2 = 1
  · by_cases h4 : v 4 = 0
    · by_cases h5 : v 5 = 0
      · by_cases h6 : v 6 = 0
        · exfalso; apply hv
          refine ⟨⟨⟨v 0, v 1, v 2, v 3, hdet⟩, sl2.zero⟩, rfl, ?_⟩
          funext i; fin_cases i <;> simp [coord, sl2.zero, h4, h5, h6]
        · refine ⟨MvPolynomial.X 6, ?_, by simpa using h6⟩
          rintro _ ⟨g, hg, rfl⟩
          have hg' : g.X = sl2.zero := hg
          simp [coord, hg', sl2.zero]
      · refine ⟨MvPolynomial.X 5, ?_, by simpa using h5⟩
        rintro _ ⟨g, hg, rfl⟩
        have hg' : g.X = sl2.zero := hg
        simp [coord, hg', sl2.zero]
    · refine ⟨MvPolynomial.X 4, ?_, by simpa using h4⟩
      rintro _ ⟨g, hg, rfl⟩
      have hg' : g.X = sl2.zero := hg
      simp [coord, hg', sl2.zero]
  · refine ⟨MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1, ?_, ?_⟩
    · rintro _ ⟨g, _, rfl⟩; simp [coord, g.A.det_eq]
    · simp only [map_sub, map_mul, eval_X, map_one, sub_ne_zero]; exact hdet

lemma poly_curve_E12 (M₁ M₂ : SL2) :
    ∀ i : Fin 7, ∃ P : Polynomial ℂ, ∀ t : ℂ,
      coord ⟨SL2.mul M₁ (SL2.mul (E12 t) M₂), sl2.zero⟩ i = P.eval t := by
  intro i
  fin_cases i
  · exact ⟨Polynomial.C (M₁.a * M₂.a + M₁.b * M₂.c) + Polynomial.C (M₁.a * M₂.c) * Polynomial.X,
      fun t => by simp [coord, SL2.mul, E12]; ring⟩
  · exact ⟨Polynomial.C (M₁.a * M₂.b + M₁.b * M₂.d) + Polynomial.C (M₁.a * M₂.d) * Polynomial.X,
      fun t => by simp [coord, SL2.mul, E12]; ring⟩
  · exact ⟨Polynomial.C (M₁.c * M₂.a + M₁.d * M₂.c) + Polynomial.C (M₁.c * M₂.c) * Polynomial.X,
      fun t => by simp [coord, SL2.mul, E12]; ring⟩
  · exact ⟨Polynomial.C (M₁.c * M₂.b + M₁.d * M₂.d) + Polynomial.C (M₁.c * M₂.d) * Polynomial.X,
      fun t => by simp [coord, SL2.mul, E12]; ring⟩
  · exact ⟨0, fun _ => by simp [coord, sl2.zero]⟩
  · exact ⟨0, fun _ => by simp [coord, sl2.zero]⟩
  · exact ⟨0, fun _ => by simp [coord, sl2.zero]⟩

lemma poly_curve_E21 (M₁ M₂ : SL2) :
    ∀ i : Fin 7, ∃ P : Polynomial ℂ, ∀ t : ℂ,
      coord ⟨SL2.mul M₁ (SL2.mul (E21 t) M₂), sl2.zero⟩ i = P.eval t := by
  intro i
  fin_cases i
  · exact ⟨Polynomial.C (M₁.a * M₂.a + M₁.b * M₂.c) + Polynomial.C (M₁.b * M₂.a) * Polynomial.X,
      fun t => by simp [coord, SL2.mul, E21]; ring⟩
  · exact ⟨Polynomial.C (M₁.a * M₂.b + M₁.b * M₂.d) + Polynomial.C (M₁.b * M₂.b) * Polynomial.X,
      fun t => by simp [coord, SL2.mul, E21]; ring⟩
  · exact ⟨Polynomial.C (M₁.c * M₂.a + M₁.d * M₂.c) + Polynomial.C (M₁.d * M₂.a) * Polynomial.X,
      fun t => by simp [coord, SL2.mul, E21]; ring⟩
  · exact ⟨Polynomial.C (M₁.c * M₂.b + M₁.d * M₂.d) + Polynomial.C (M₁.d * M₂.b) * Polynomial.X,
      fun t => by simp [coord, SL2.mul, E21]; ring⟩
  · exact ⟨0, fun _ => by simp [coord, sl2.zero]⟩
  · exact ⟨0, fun _ => by simp [coord, sl2.zero]⟩
  · exact ⟨0, fun _ => by simp [coord, sl2.zero]⟩

lemma H_in_u_of_one {u v : Set (Fin 7 → ℂ)} (hu : ZClosed u) (hv : ZClosed v)
    (hcov : ∀ A : SL2, coord ⟨A, sl2.zero⟩ ∈ u ∪ v)
    (hdisj : ∀ A : SL2, coord ⟨A, sl2.zero⟩ ∉ u ∩ v)
    (h1 : coord ⟨SL2.one, sl2.zero⟩ ∈ u) :
    ∀ A : SL2, coord ⟨A, sl2.zero⟩ ∈ u := by
  have step12 : ∀ (M₁ M₂ : SL2) (t : ℂ),
      coord ⟨SL2.mul M₁ M₂, sl2.zero⟩ ∈ u →
      coord ⟨SL2.mul M₁ (SL2.mul (E12 t) M₂), sl2.zero⟩ ∈ u := by
    intro M₁ M₂ t h0
    rcases zconn_curve hu hv (fun s => coord ⟨SL2.mul M₁ (SL2.mul (E12 s) M₂), sl2.zero⟩)
        (poly_curve_E12 M₁ M₂) (fun s => hcov _) with hall | hall
    · exact hall t
    · exfalso
      have heq : SL2.mul M₁ (SL2.mul (E12 0) M₂) = SL2.mul M₁ M₂ := by
        apply SL2.eq_iff <;> simp [SL2.mul, E12]
      have hv0 : coord ⟨SL2.mul M₁ M₂, sl2.zero⟩ ∈ v := by rw [← heq]; exact hall 0
      exact hdisj _ ⟨h0, hv0⟩
  have step21 : ∀ (M₁ M₂ : SL2) (t : ℂ),
      coord ⟨SL2.mul M₁ M₂, sl2.zero⟩ ∈ u →
      coord ⟨SL2.mul M₁ (SL2.mul (E21 t) M₂), sl2.zero⟩ ∈ u := by
    intro M₁ M₂ t h0
    rcases zconn_curve hu hv (fun s => coord ⟨SL2.mul M₁ (SL2.mul (E21 s) M₂), sl2.zero⟩)
        (poly_curve_E21 M₁ M₂) (fun s => hcov _) with hall | hall
    · exact hall t
    · exfalso
      have heq : SL2.mul M₁ (SL2.mul (E21 0) M₂) = SL2.mul M₁ M₂ := by
        apply SL2.eq_iff <;> simp [SL2.mul, E21]
      have hv0 : coord ⟨SL2.mul M₁ M₂, sl2.zero⟩ ∈ v := by rw [← heq]; exact hall 0
      exact hdisj _ ⟨h0, hv0⟩
  have hmul1 : ∀ M : SL2, SL2.mul SL2.one M = M :=
    fun M => SL2.eq_iff (by simp [SL2.mul, SL2.one]) (by simp [SL2.mul, SL2.one])
      (by simp [SL2.mul, SL2.one]) (by simp [SL2.mul, SL2.one])
  have hmulr1 : ∀ M : SL2, SL2.mul M SL2.one = M :=
    fun M => SL2.eq_iff (by simp [SL2.mul, SL2.one]) (by simp [SL2.mul, SL2.one])
      (by simp [SL2.mul, SL2.one]) (by simp [SL2.mul, SL2.one])
  have h_c_ne : ∀ A : SL2, A.c ≠ 0 → coord ⟨A, sl2.zero⟩ ∈ u := by
    intro A hc
    have hA_eq : A = SL2.mul (E12 ((A.a - 1) / A.c)) (SL2.mul (E21 A.c) (E12 ((A.d - 1) / A.c))) := by
      have hd := A.det_eq
      apply SL2.eq_iff
      · simp [SL2.mul, E12, E21]; field_simp [hc]; ring
      · simp [SL2.mul, E12, E21]; field_simp [hc]; linear_combination -hd
      · simp [SL2.mul, E12, E21]
      · simp [SL2.mul, E12, E21]; field_simp [hc]; ring
    have s1 : coord ⟨E12 ((A.d - 1) / A.c), sl2.zero⟩ ∈ u := by
      have := step12 SL2.one SL2.one ((A.d - 1) / A.c) (by simpa [hmul1] using h1)
      simpa [hmul1, hmulr1] using this
    have s2 : coord ⟨SL2.mul (E21 A.c) (E12 ((A.d - 1) / A.c)), sl2.zero⟩ ∈ u := by
      have := step21 SL2.one (E12 ((A.d - 1) / A.c)) A.c (by simpa [hmul1] using s1)
      simpa [hmul1] using this
    have s3 := step12 SL2.one (SL2.mul (E21 A.c) (E12 ((A.d - 1) / A.c))) ((A.a - 1) / A.c)
      (by simpa [hmul1] using s2)
    rw [hA_eq]
    simpa [hmul1] using s3
  intro A
  by_cases hc : A.c = 0
  · have ha : A.a ≠ 0 := by
      intro ha0; have hd := A.det_eq; rw [ha0, hc] at hd; norm_num at hd
    let B := SL2.mul (E21 1) A
    have hBc : B.c ≠ 0 := by
      change 1 * A.a + 1 * A.c ≠ 0
      rw [hc]; simpa using ha
    have hBu : coord ⟨B, sl2.zero⟩ ∈ u := h_c_ne B hBc
    have hA_eq : A = SL2.mul SL2.one (SL2.mul (E21 (-1)) B) := by
      apply SL2.eq_iff <;> simp [B, SL2.mul, SL2.one, E21]
    rw [hA_eq]
    exact step21 SL2.one B (-1) (by simpa [hmul1] using hBu)
  · exact h_c_ne A hc

lemma H_zconn : ZConn (coord '' (H : Set G)) := by
  intro u v hu hv hsub hdisj
  have hcov : ∀ A : SL2, coord ⟨A, sl2.zero⟩ ∈ u ∪ v :=
    fun A => hsub ⟨⟨A, sl2.zero⟩, rfl, rfl⟩
  have hdisj' : ∀ A : SL2, coord ⟨A, sl2.zero⟩ ∉ u ∩ v := fun A hmem => by
    have : coord ⟨A, sl2.zero⟩ ∈ (coord '' (H : Set G)) ∩ (u ∩ v) :=
      ⟨⟨⟨A, sl2.zero⟩, rfl, rfl⟩, hmem⟩
    rw [hdisj] at this; exact this
  rcases hcov SL2.one with h1u | h1v
  · left
    rintro _ ⟨g, hg, rfl⟩
    have hgx : g.X = sl2.zero := hg
    have : g = ⟨g.A, sl2.zero⟩ := G.eq_iff rfl hgx
    rw [this]
    exact H_in_u_of_one hu hv hcov hdisj' h1u g.A
  · right
    rintro _ ⟨g, hg, rfl⟩
    have hgx : g.X = sl2.zero := hg
    have : g = ⟨g.A, sl2.zero⟩ := G.eq_iff rfl hgx
    rw [this]
    exact H_in_u_of_one hv hu (fun A => (hcov A).symm)
      (fun A ⟨hvA, huA⟩ => hdisj' A ⟨huA, hvA⟩) h1v g.A

lemma range_coord_zconn : ZConn (range coord) := by
  intro u v hu hv hsub hdisj
  have hcov : ∀ g : G, coord g ∈ u ∪ v := fun g => hsub ⟨g, rfl⟩
  have hdisj' : ∀ g : G, coord g ∉ u ∩ v := fun g hmem => by
    have : coord g ∈ range coord ∩ (u ∩ v) := ⟨⟨g, rfl⟩, hmem⟩
    rw [hdisj] at this; exact this
  have hfib : ∀ (A : SL2) (X : sl2),
      ∀ i : Fin 7, ∃ P : Polynomial ℂ, ∀ t : ℂ,
        coord ⟨A, ⟨t * X.x, t * X.y, t * X.z⟩⟩ i = P.eval t := by
    intro A X i
    fin_cases i
    · exact ⟨Polynomial.C A.a, fun _ => by simp [coord]⟩
    · exact ⟨Polynomial.C A.b, fun _ => by simp [coord]⟩
    · exact ⟨Polynomial.C A.c, fun _ => by simp [coord]⟩
    · exact ⟨Polynomial.C A.d, fun _ => by simp [coord]⟩
    · exact ⟨Polynomial.C X.x * Polynomial.X, fun t => by simp [coord]; ring⟩
    · exact ⟨Polynomial.C X.y * Polynomial.X, fun t => by simp [coord]; ring⟩
    · exact ⟨Polynomial.C X.z * Polynomial.X, fun t => by simp [coord]; ring⟩
  have lift : ∀ {w₁ w₂ : Set (Fin 7 → ℂ)}, ZClosed w₁ → ZClosed w₂ →
      (∀ g : G, coord g ∈ w₁ ∪ w₂) → (∀ g : G, coord g ∉ w₁ ∩ w₂) →
      (∀ A : SL2, coord ⟨A, sl2.zero⟩ ∈ w₁) →
      ∀ g : G, coord g ∈ w₁ := by
    intro w₁ w₂ hw₁ hw₂ hc hd hbase g
    rcases zconn_curve hw₁ hw₂ (fun t => coord ⟨g.A, ⟨t * g.X.x, t * g.X.y, t * g.X.z⟩⟩)
        (hfib g.A g.X) (fun t => hc _) with hall | hall
    · simpa using hall 1
    · exfalso
      have h0 : coord ⟨g.A, sl2.zero⟩ ∈ w₂ := by
        simpa [sl2.zero] using hall 0
      exact hd ⟨g.A, sl2.zero⟩ ⟨hbase g.A, h0⟩
  rcases hcov ⟨SL2.one, sl2.zero⟩ with h1u | h1v
  · left
    rintro _ ⟨g, rfl⟩
    exact lift hu hv hcov hdisj'
      (H_in_u_of_one hu hv (fun A => hcov _) (fun A => hdisj' _) h1u) g
  · right
    rintro _ ⟨g, rfl⟩
    exact lift hv hu (fun g => (hcov g).symm) (fun g ⟨hvg, hug⟩ => hdisj' g ⟨hug, hvg⟩)
      (H_in_u_of_one hv hu (fun A => (hcov _).symm)
        (fun A ⟨hvA, huA⟩ => hdisj' _ ⟨huA, hvA⟩) h1v) g

lemma mul_poly : ∀ i : Fin 7, ∃ p : MvPolynomial (Fin 7 ⊕ Fin 7) ℂ,
    ∀ x y : G, eval (Sum.elim (coord x) (coord y)) p = coord (x * y) i := by
  intro i
  let L : Fin 7 → MvPolynomial (Fin 7 ⊕ Fin 7) ℂ := fun j => MvPolynomial.X (Sum.inl j)
  let R : Fin 7 → MvPolynomial (Fin 7 ⊕ Fin 7) ℂ := fun j => MvPolynomial.X (Sum.inr j)
  fin_cases i
  · exact ⟨L 0 * R 0 + L 1 * R 2, fun x y => by simp [L, R, coord, SL2.mul]⟩
  · exact ⟨L 0 * R 1 + L 1 * R 3, fun x y => by simp [L, R, coord, SL2.mul]⟩
  · exact ⟨L 2 * R 0 + L 3 * R 2, fun x y => by simp [L, R, coord, SL2.mul]⟩
  · exact ⟨L 2 * R 1 + L 3 * R 3, fun x y => by simp [L, R, coord, SL2.mul]⟩
  · exact ⟨L 4 + ((L 0 * L 3 + L 1 * L 2) * R 4 - L 0 * L 2 * R 5 + L 1 * L 3 * R 6),
      fun x y => by simp [L, R, coord, sl2.add, act]⟩
  · exact ⟨L 5 + (-(2 : MvPolynomial _ ℂ) * L 0 * L 1 * R 4 + L 0 ^ 2 * R 5 - L 1 ^ 2 * R 6),
      fun x y => by simp [L, R, coord, sl2.add, act]⟩
  · exact ⟨L 6 + ((2 : MvPolynomial _ ℂ) * L 2 * L 3 * R 4 - L 2 ^ 2 * R 5 + L 3 ^ 2 * R 6),
      fun x y => by simp [L, R, coord, sl2.add, act]⟩

lemma inv_poly : ∀ i : Fin 7, ∃ p : MvPolynomial (Fin 7) ℂ,
    ∀ x : G, eval (coord x) p = coord x⁻¹ i := by
  intro i
  let X : Fin 7 → MvPolynomial (Fin 7) ℂ := MvPolynomial.X
  fin_cases i
  · exact ⟨X 3, fun x => by simp [X, coord, SL2.inv]⟩
  · exact ⟨-X 1, fun x => by simp [X, coord, SL2.inv]⟩
  · exact ⟨-X 2, fun x => by simp [X, coord, SL2.inv]⟩
  · exact ⟨X 0, fun x => by simp [X, coord, SL2.inv]⟩
  · exact ⟨-((X 3 * X 0 + (-X 1) * (-X 2)) * X 4 - X 3 * (-X 2) * X 5 + (-X 1) * X 0 * X 6),
      fun x => by simp [X, coord, SL2.inv, sl2.neg, act]⟩
  · exact ⟨-(-(2 : MvPolynomial _ ℂ) * X 3 * (-X 1) * X 4 + X 3 ^ 2 * X 5 - (-X 1) ^ 2 * X 6),
      fun x => by simp [X, coord, SL2.inv, sl2.neg, act]⟩
  · exact ⟨-((2 : MvPolynomial _ ℂ) * (-X 2) * X 0 * X 4 - (-X 2) ^ 2 * X 5 + X 0 ^ 2 * X 6),
      fun x => by simp [X, coord, SL2.inv, sl2.neg, act]⟩

lemma H_ne_top : H ≠ ⊤ := by
  intro htop
  have hmem : (⟨SL2.one, ⟨1, 0, 0⟩⟩ : G) ∈ H := by rw [htop]; trivial
  have h1 : (1 : ℂ) = 0 := congrArg sl2.x hmem
  exact one_ne_zero h1

lemma conj_X (g : G) (B : SL2) :
    (g * ⟨B, sl2.zero⟩ * g⁻¹).X = sl2.add g.X (sl2.neg (act (SL2.mul g.A (SL2.mul B (SL2.inv g.A))) g.X)) := by
  have h : (g * ⟨B, sl2.zero⟩ * g⁻¹).X =
      sl2.add (sl2.add g.X (act g.A sl2.zero)) (act (SL2.mul g.A B) (sl2.neg (act (SL2.inv g.A) g.X))) := rfl
  rw [h, act_zero, act_neg, ← act_mul]
  apply sl2.eq_iff <;> simp [sl2.add, sl2.zero, sl2.neg, SL2.mul, act] <;> ring

lemma H_normalizer : Subgroup.normalizer (H : Set G) = H := by
  apply le_antisymm
  · intro g hg
    have hmem : ∀ B : SL2, (g * ⟨B, sl2.zero⟩ * g⁻¹).X = sl2.zero := by
      intro B
      have h1 : g * ⟨B, sl2.zero⟩ * g⁻¹ ∈ H := by
        rw [Subgroup.mem_normalizer_iff] at hg
        exact (hg ⟨B, sl2.zero⟩).mp rfl
      exact h1
    have hfix : ∀ C : SL2, act C g.X = g.X := by
      intro C
      let B := SL2.mul (SL2.inv g.A) (SL2.mul C g.A)
      have h0 := hmem B
      rw [conj_X] at h0
      have hCBC : SL2.mul g.A (SL2.mul B (SL2.inv g.A)) = C := by
        have hA := g.A.det_eq
        apply SL2.eq_iff
        · simp [B, SL2.mul, SL2.inv]; linear_combination (C.a * (g.A.a * g.A.d - g.A.b * g.A.c + 1)) * hA
        · simp [B, SL2.mul, SL2.inv]; linear_combination (C.b * (g.A.a * g.A.d - g.A.b * g.A.c + 1)) * hA
        · simp [B, SL2.mul, SL2.inv]; linear_combination (C.c * (g.A.a * g.A.d - g.A.b * g.A.c + 1)) * hA
        · simp [B, SL2.mul, SL2.inv]; linear_combination (C.d * (g.A.a * g.A.d - g.A.b * g.A.c + 1)) * hA
      rw [hCBC] at h0
      have hx : g.X.x + -(act C g.X).x = 0 := congrArg sl2.x h0
      have hy : g.X.y + -(act C g.X).y = 0 := congrArg sl2.y h0
      have hz : g.X.z + -(act C g.X).z = 0 := congrArg sl2.z h0
      apply sl2.eq_iff
      · linear_combination -hx
      · linear_combination -hy
      · linear_combination -hz
    let D : SL2 := ⟨2, 0, 0, 1 / 2, by norm_num⟩
    have hD := hfix D
    have hDy : (act D g.X).y = g.X.y := congrArg sl2.y hD
    have hDz : (act D g.X).z = g.X.z := congrArg sl2.z hD
    simp only [act, D] at hDy hDz
    have hy0 : g.X.y = 0 := by linear_combination hDy / 3
    have hz0 : g.X.z = 0 := by linear_combination -4 * hDz / 3
    have hE := hfix (E12 1)
    have hEy : (act (E12 1) g.X).y = g.X.y := congrArg sl2.y hE
    simp only [act, E12, hy0, hz0] at hEy
    have hx0 : g.X.x = 0 := by linear_combination -hEy / 2
    exact sl2.eq_iff hx0 hy0 hz0
  · exact Subgroup.le_normalizer

lemma exists_nontrivial_fixed (A : SL2) : ∃ X : sl2, X ≠ sl2.zero ∧ act A X = X := by
  by_cases hsc : A.b = 0 ∧ A.c = 0 ∧ A.a = A.d
  · rcases hsc with ⟨hb, hc, had⟩
    refine ⟨⟨1, 0, 0⟩, ?_, ?_⟩
    · intro h0; exact one_ne_zero (congrArg sl2.x h0)
    · have hdet := A.det_eq
      rw [hb, hc, ← had] at hdet
      apply sl2.eq_iff
      · simp [act, hb, hc, ← had]; linear_combination hdet
      · simp [act, hb, hc, ← had]
      · simp [act, hb, hc, ← had]
  · refine ⟨⟨(A.a - A.d) / 2, A.b, A.c⟩, ?_, ?_⟩
    · intro h0
      apply hsc
      have hx : (A.a - A.d) / 2 = 0 := congrArg sl2.x h0
      have hy : A.b = 0 := congrArg sl2.y h0
      have hz : A.c = 0 := congrArg sl2.z h0
      exact ⟨hy, hz, by linear_combination 2 * hx⟩
    · have hdet := A.det_eq
      apply sl2.eq_iff
      · simp [act]; linear_combination ((A.a - A.d) / 2) * hdet
      · simp [act]; linear_combination A.b * hdet
      · simp [act]; linear_combination A.c * hdet

end MO453342Counterexample

open MO453342Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453342.main) := by
  intro hmain
  obtain ⟨h, hh, huniq⟩ := hmain ℂ G 7 coord coord_injective range_coord_zclosed range_coord_zconn
    mul_poly inv_poly H H_ne_top H_zclosed H_zconn H_normalizer
  obtain ⟨X, hXne, hXfix⟩ := exists_nontrivial_fixed h.A
  let g : G := ⟨SL2.one, X⟩
  have hgh : g * h * g⁻¹ ∈ H := by
    have hhx : h.X = sl2.zero := hh
    have hh_eq : h = ⟨h.A, sl2.zero⟩ := G.eq_iff rfl hhx
    rw [hh_eq]
    change (g * ⟨h.A, sl2.zero⟩ * g⁻¹).X = sl2.zero
    rw [conj_X]
    have h1 : SL2.mul SL2.one (SL2.mul h.A (SL2.inv SL2.one)) = h.A := by
      apply SL2.eq_iff <;> simp [SL2.mul, SL2.one, SL2.inv]
    change sl2.add X (sl2.neg (act (SL2.mul SL2.one (SL2.mul h.A (SL2.inv SL2.one))) X)) = sl2.zero
    rw [h1, hXfix]
    apply sl2.eq_iff <;> simp [sl2.add, sl2.neg, sl2.zero]
  have hgH : g ∈ H := huniq g hgh
  exact hXne hgH
