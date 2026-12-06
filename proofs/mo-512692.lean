import OMAStatements.S_mo_512692

namespace OMAProof
open OMA.S_mo_512692

section Basic
variable {K L : Type*} [Field K] [Field L]

lemma eval3 (ι : K →+* L) (f : BinaryForm K 3) (x z : L) :
    evalForm ι f x z = ι (f 0) * z^3 + ι (f 1) * x * z^2 + ι (f 2) * x^2 * z + ι (f 3) * x^3 := by
  simp [evalForm, Fin.sum_univ_succ]; ring

lemma eval6 (ι : K →+* L) (f : BinaryForm K 6) (x z : L) :
    evalForm ι f x z = ι (f 0) * z^6 + ι (f 1) * x * z^5 + ι (f 2) * x^2 * z^4 + ι (f 3) * x^3 * z^3
      + ι (f 4) * x^4 * z^2 + ι (f 5) * x^5 * z + ι (f 6) * x^6 := by
  simp [evalForm, Fin.sum_univ_succ]; ring

lemma dX3 (ι : K →+* L) (f : BinaryForm K 3) (x z : L) :
    derivativeX ι f x z = ι (f 1) * z^2 + 2 * ι (f 2) * x * z + 3 * ι (f 3) * x^2 := by
  simp [derivativeX, Fin.sum_univ_succ]; ring

lemma dX6 (ι : K →+* L) (f : BinaryForm K 6) (x z : L) :
    derivativeX ι f x z = ι (f 1) * z^5 + 2 * ι (f 2) * x * z^4 + 3 * ι (f 3) * x^2 * z^3
      + 4 * ι (f 4) * x^3 * z^2 + 5 * ι (f 5) * x^4 * z + 6 * ι (f 6) * x^5 := by
  simp [derivativeX, Fin.sum_univ_succ]; ring

lemma dZ3 (ι : K →+* L) (f : BinaryForm K 3) (x z : L) :
    derivativeZ ι f x z = 3 * ι (f 0) * z^2 + 2 * ι (f 1) * x * z + ι (f 2) * x^2 := by
  simp [derivativeZ, Fin.sum_univ_succ]; ring

lemma dZ6 (ι : K →+* L) (f : BinaryForm K 6) (x z : L) :
    derivativeZ ι f x z = 6 * ι (f 0) * z^5 + 5 * ι (f 1) * x * z^4 + 4 * ι (f 2) * x^2 * z^3
      + 3 * ι (f 3) * x^3 * z^2 + 2 * ι (f 4) * x^4 * z + ι (f 5) * x^5 := by
  simp [derivativeZ, Fin.sum_univ_succ]; ring

variable (K) in
def pull3 (f : BinaryForm K 3) (a b c d : K) : BinaryForm K 3 :=
  ![(b^3*f 3 + b^2*d*f 2 + b*d^2*f 1 + d^3*f 0),
    (3*a*b^2*f 3 + 3*c*d^2*f 0 + f 1*(a*d^2 + 2*b*c*d) + f 2*(2*a*b*d + b^2*c)),
    (3*a^2*b*f 3 + 3*c^2*d*f 0 + f 1*(2*a*c*d + b*c^2) + f 2*(a^2*d + 2*a*b*c)),
    (a^3*f 3 + a^2*c*f 2 + a*c^2*f 1 + c^3*f 0)]

variable (K) in
def pull6 (f : BinaryForm K 6) (a b c d : K) : BinaryForm K 6 :=
  ![(b^6*f 6 + b^5*d*f 5 + b^4*d^2*f 4 + b^3*d^3*f 3 + b^2*d^4*f 2 + b*d^5*f 1 + d^6*f 0),
    (6*a*b^5*f 6 + 6*c*d^5*f 0 + f 1*(a*d^5 + 5*b*c*d^4) + f 2*(2*a*b*d^4 + 4*b^2*c*d^3) + f 3*(3*a*b^2*d^3 + 3*b^3*c*d^2) + f 4*(4*a*b^3*d^2 + 2*b^4*c*d) + f 5*(5*a*b^4*d + b^5*c)),
    (15*a^2*b^4*f 6 + 15*c^2*d^4*f 0 + f 1*(5*a*c*d^4 + 10*b*c^2*d^3) + f 2*(a^2*d^4 + 8*a*b*c*d^3 + 6*b^2*c^2*d^2) + f 3*(3*a^2*b*d^3 + 9*a*b^2*c*d^2 + 3*b^3*c^2*d) + f 4*(6*a^2*b^2*d^2 + 8*a*b^3*c*d + b^4*c^2) + f 5*(10*a^2*b^3*d + 5*a*b^4*c)),
    (20*a^3*b^3*f 6 + 20*c^3*d^3*f 0 + f 1*(10*a*c^2*d^3 + 10*b*c^3*d^2) + f 2*(4*a^2*c*d^3 + 12*a*b*c^2*d^2 + 4*b^2*c^3*d) + f 3*(a^3*d^3 + 9*a^2*b*c*d^2 + 9*a*b^2*c^2*d + b^3*c^3) + f 4*(4*a^3*b*d^2 + 12*a^2*b^2*c*d + 4*a*b^3*c^2) + f 5*(10*a^3*b^2*d + 10*a^2*b^3*c)),
    (15*a^4*b^2*f 6 + 15*c^4*d^2*f 0 + f 1*(10*a*c^3*d^2 + 5*b*c^4*d) + f 2*(6*a^2*c^2*d^2 + 8*a*b*c^3*d + b^2*c^4) + f 3*(3*a^3*c*d^2 + 9*a^2*b*c^2*d + 3*a*b^2*c^3) + f 4*(a^4*d^2 + 8*a^3*b*c*d + 6*a^2*b^2*c^2) + f 5*(5*a^4*b*d + 10*a^3*b^2*c)),
    (6*a^5*b*f 6 + 6*c^5*d*f 0 + f 1*(5*a*c^4*d + b*c^5) + f 2*(4*a^2*c^3*d + 2*a*b*c^4) + f 3*(3*a^3*c^2*d + 3*a^2*b*c^3) + f 4*(2*a^4*c*d + 4*a^3*b*c^2) + f 5*(a^5*d + 5*a^4*b*c)),
    (a^6*f 6 + a^5*c*f 5 + a^4*c^2*f 4 + a^3*c^3*f 3 + a^2*c^4*f 2 + a*c^5*f 1 + c^6*f 0)]

lemma eval_pull3 (ι : K →+* L) (f : BinaryForm K 3) (a b c d : K) (x z : L) :
    evalForm ι (pull3 K f a b c d) x z = evalForm ι f (ι a * x + ι b * z) (ι c * x + ι d * z) := by
  simp only [eval3, pull3]; simp [map_ofNat]; ring

lemma eval_pull6 (ι : K →+* L) (f : BinaryForm K 6) (a b c d : K) (x z : L) :
    evalForm ι (pull6 K f a b c d) x z = evalForm ι f (ι a * x + ι b * z) (ι c * x + ι d * z) := by
  simp only [eval6, pull6]; simp [map_ofNat]; ring


variable (K) in
def mul33 (h r : BinaryForm K 3) : BinaryForm K 6 :=
  ![h 0 * r 0, h 0 * r 1 + h 1 * r 0, h 0 * r 2 + h 1 * r 1 + h 2 * r 0,
    h 0 * r 3 + h 1 * r 2 + h 2 * r 1 + h 3 * r 0, h 1 * r 3 + h 2 * r 2 + h 3 * r 1,
    h 2 * r 3 + h 3 * r 2, h 3 * r 3]

lemma eval_mul33 (ι : K →+* L) (h r : BinaryForm K 3) (x z : L) :
    evalForm ι (mul33 K h r) x z = evalForm ι h x z * evalForm ι r x z := by
  simp only [eval3, eval6, mul33]; simp; ring

lemma form_eq3 [Infinite L] (ι : K →+* L) (f g : BinaryForm K 3)
    (h : ∀ x z : L, evalForm ι f x z = evalForm ι g x z) : f = g := by
  open Polynomial in
  have hP : (C (ι (f 0)) + C (ι (f 1)) * X + C (ι (f 2)) * X^2 + C (ι (f 3)) * X^3 : L[X]) =
      C (ι (g 0)) + C (ι (g 1)) * X + C (ι (g 2)) * X^2 + C (ι (g 3)) * X^3 := by
    apply Polynomial.funext; intro r
    have := h r 1
    simp only [eval3] at this
    simp; linear_combination this
  have c : ∀ k : ℕ, _ := fun k => congrArg (fun P => Polynomial.coeff P k) hP
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow] at c0 c1 c2 c3
  funext j; fin_cases j
  exacts [ι.injective c0, ι.injective c1, ι.injective c2, ι.injective c3]

lemma form_eq6 [Infinite L] (ι : K →+* L) (f g : BinaryForm K 6)
    (h : ∀ x z : L, evalForm ι f x z = evalForm ι g x z) : f = g := by
  open Polynomial in
  have hP : (C (ι (f 0)) + C (ι (f 1)) * X + C (ι (f 2)) * X^2 + C (ι (f 3)) * X^3
      + C (ι (f 4)) * X^4 + C (ι (f 5)) * X^5 + C (ι (f 6)) * X^6 : L[X]) =
      C (ι (g 0)) + C (ι (g 1)) * X + C (ι (g 2)) * X^2 + C (ι (g 3)) * X^3
      + C (ι (g 4)) * X^4 + C (ι (g 5)) * X^5 + C (ι (g 6)) * X^6 := by
    apply Polynomial.funext; intro r
    have := h r 1
    simp only [eval6] at this
    simp; linear_combination this
  have c : ∀ k : ℕ, _ := fun k => congrArg (fun P => Polynomial.coeff P k) hP
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  have c4 := c 4; have c5 := c 5; have c6 := c 6
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow] at c0 c1 c2 c3 c4 c5 c6
  funext j; fin_cases j
  exacts [ι.injective c0, ι.injective c1, ι.injective c2, ι.injective c3, ι.injective c4,
    ι.injective c5, ι.injective c6]

/-- functional isomorphism over `L`. -/
def FIso (ι : K →+* L) (M N : Model K) : Prop :=
  ∃ a b c d u : L, a * d - b * c ≠ 0 ∧ u ≠ 0 ∧ ∃ s : L → L → L, ∀ x z : L,
    evalForm ι N.h (a * x + b * z) (c * x + d * z) = u * evalForm ι M.h x z - 2 * s x z ∧
    evalForm ι N.f (a * x + b * z) (c * x + d * z) =
      u ^ 2 * evalForm ι M.f x z + s x z ^ 2 + evalForm ι N.h (a * x + b * z) (c * x + d * z) * s x z

lemma FIso_symm (ι : K →+* L) (M N : Model K) (h : FIso ι M N) : FIso ι N M := by
  obtain ⟨a, b, c, d, u, hD, hu, s, hs⟩ := h
  set D := a * d - b * c
  refine ⟨d / D, -b / D, -c / D, a / D, u⁻¹, ?_, inv_ne_zero hu,
    fun x z => -(s (d / D * x + -b / D * z) (-c / D * x + a / D * z)) / u, ?_⟩
  · intro h0; apply hD; field_simp at h0; linear_combination h0
  intro x z
  beta_reduce
  set x0 := d / D * x + -b / D * z
  set z0 := -c / D * x + a / D * z
  have e1 : a * x0 + b * z0 = x := by simp only [x0, z0]; field_simp; ring
  have e2 : c * x0 + d * z0 = z := by simp only [x0, z0]; field_simp; ring
  obtain ⟨h1, h2⟩ := hs x0 z0
  rw [e1, e2] at h1 h2
  clear_value x0 z0
  refine ⟨?_, ?_⟩
  · field_simp; linear_combination (-1) * h1
  · rw [h2]; field_simp; linear_combination (-(s x0 z0)) * h1

lemma iso_FIso (ι : K →+* L) (M N : Model K) (h : Isomorphic M N) : FIso ι M N := by
  obtain ⟨a, b, c, d, u, hD, hu, r, hr⟩ := h
  set ιb := algebraMap K (AlgebraicClosure K)
  have H1 : pull3 K N.h a b c d = fun j => u * M.h j - 2 * r j := by
    apply form_eq3 ιb; intro x z
    rw [eval_pull3, (hr x z).1]; simp only [eval3]; simp [map_ofNat]; ring
  have H2 : pull6 K N.f a b c d = fun j => u ^ 2 * M.f j + mul33 K r r j +
      mul33 K (pull3 K N.h a b c d) r j := by
    apply form_eq6 ιb; intro x z
    have := (hr x z).2
    rw [eval_pull6, this]
    have e3 := eval_mul33 ιb r r x z
    have e4 := eval_mul33 ιb (pull3 K N.h a b c d) r x z
    rw [eval_pull3] at e4
    simp only [eval6] at e3 e4 ⊢; simp [map_ofNat] at e3 e4 ⊢
    linear_combination -e3 - e4
  refine ⟨ι a, ι b, ι c, ι d, ι u, ?_, ?_, fun x z => evalForm ι r x z, fun x z => ?_⟩
  · rw [← map_mul, ← map_mul, ← map_sub]; exact (map_ne_zero ι).2 hD
  · exact (map_ne_zero ι).2 hu
  have k1 := eval_pull3 ι N.h a b c d x z
  have k2 := eval_pull6 ι N.f a b c d x z
  rw [H1] at k1; rw [H2, H1] at k2
  rw [← k1, ← k2]
  have e3 := eval_mul33 ι r r x z
  have e4 := eval_mul33 ι (pull3 K N.h a b c d) r x z
  rw [H1] at e4
  constructor
  · simp only [eval3]; simp [map_ofNat]; ring
  · have e5 : evalForm ι (fun j => u ^ 2 * M.f j + mul33 K r r j + mul33 K (fun j => u * M.h j - 2 * r j) r j) x z
        = ι u ^ 2 * evalForm ι M.f x z + evalForm ι (mul33 K r r) x z
          + evalForm ι (mul33 K (fun j => u * M.h j - 2 * r j) r) x z := by
      simp only [eval6]; simp; ring
    rw [e5, e3, e4]; simp only [eval3]; simp [map_ofNat]; ring


def vx : Option L → L
  | none => 1
  | some x => x

def vz : Option L → L
  | none => 0
  | some _ => 1

lemma v_ne (o : Option L) : ¬ (vx o = 0 ∧ vz o = 0) := by
  cases o <;> simp [vx, vz]

def Pt (ι : K →+* L) (M : Model K) := {q : Option L × L // equation ι M (vx q.1) (vz q.1) q.2 = 0}

instance (ι : K →+* L) (M : Model K) [Finite L] : Finite (Pt ι M) := by
  unfold Pt; infer_instance

lemma pointCount_eq [Fintype L] (ι : K →+* L) (M : Model K) :
    pointCount ι M = Nat.card (Pt ι M) := by
  classical
  unfold pointCount Pt
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.univ_product_univ]
  simp only [Finset.card_filter]
  rw [Finset.sum_product, Fintype.sum_option]
  simp only [vx, vz]
  exact add_comm _ _

open Classical in
noncomputable def nrm (w1 w2 : L) : Option L × L := if w2 = 0 then (none, w1) else (some (w1 / w2), w2)

lemma nrm_spec (w1 w2 : L) (hw : ¬ (w1 = 0 ∧ w2 = 0)) :
    (nrm w1 w2).2 ≠ 0 ∧ w1 = (nrm w1 w2).2 * vx (nrm w1 w2).1 ∧
      w2 = (nrm w1 w2).2 * vz (nrm w1 w2).1 := by
  unfold nrm
  split_ifs with h
  · simp [vx, vz, h]; tauto
  · simp [vx, vz, h]; field_simp

lemma eq_homog (ι : K →+* L) (M : Model K) (l x z y : L) :
    equation ι M (l * x) (l * z) (l ^ 3 * y) = l ^ 6 * equation ι M x z y := by
  simp only [equation, eval3, eval6]; ring

lemma FIso_card_le [Fintype L] (ι : K →+* L) (M N : Model K) (h : FIso ι M N) :
    pointCount ι M ≤ pointCount ι N := by
  obtain ⟨a, b, c, d, u, hD, hu, s, hs⟩ := h
  rw [pointCount_eq, pointCount_eq]
  have hw : ∀ o : Option L, ¬ (a * vx o + b * vz o = 0 ∧ c * vx o + d * vz o = 0) := by
    intro o ⟨h1, h2⟩
    apply v_ne o
    constructor
    · have : (a * d - b * c) * vx o = 0 := by linear_combination d * h1 - b * h2
      exact (mul_eq_zero.1 this).resolve_left hD
    · have : (a * d - b * c) * vz o = 0 := by linear_combination a * h2 - c * h1
      exact (mul_eq_zero.1 this).resolve_left hD
  let F : Pt ι M → Pt ι N := fun q =>
    ⟨((nrm (a * vx q.1.1 + b * vz q.1.1) (c * vx q.1.1 + d * vz q.1.1)).1,
      (u * q.1.2 + s (vx q.1.1) (vz q.1.1)) /
        (nrm (a * vx q.1.1 + b * vz q.1.1) (c * vx q.1.1 + d * vz q.1.1)).2 ^ 3), by
      obtain ⟨⟨o, y⟩, hq⟩ := q
      simp only at hq ⊢
      obtain ⟨hl, e1, e2⟩ := nrm_spec _ _ (hw o)
      set n := nrm (a * vx o + b * vz o) (c * vx o + d * vz o)
      have key : equation ι N (a * vx o + b * vz o) (c * vx o + d * vz o) (u * y + s (vx o) (vz o))
          = u ^ 2 * equation ι M (vx o) (vz o) y := by
        obtain ⟨h1, h2⟩ := hs (vx o) (vz o)
        simp only [equation]
        rw [h2, h1]; ring
      rw [hq, mul_zero] at key
      have e3 : u * y + s (vx o) (vz o) = n.2 ^ 3 * ((u * y + s (vx o) (vz o)) / n.2 ^ 3) := by
        field_simp
      rw [e1, e2, e3, eq_homog] at key
      exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hl)⟩
  apply Nat.card_le_card_of_injective F
  rintro ⟨⟨o1, y1⟩, hq1⟩ ⟨⟨o2, y2⟩, hq2⟩ hF
  have hF' := congrArg Subtype.val hF
  simp only [F] at hF'
  rw [Prod.mk.injEq] at hF'
  obtain ⟨hF1, hF2⟩ := hF'
  obtain ⟨hl1, e11, e12⟩ := nrm_spec _ _ (hw o1)
  obtain ⟨hl2, e21, e22⟩ := nrm_spec _ _ (hw o2)
  set n1 := nrm (a * vx o1 + b * vz o1) (c * vx o1 + d * vz o1)
  set n2 := nrm (a * vx o2 + b * vz o2) (c * vx o2 + d * vz o2)
  rw [hF1] at e11 e12
  -- n2.2 * v(o1) = n1.2 * v(o2)
  have k1 : (a * d - b * c) * (n2.2 * vx o1 - n1.2 * vx o2) = 0 := by
    linear_combination (n2.2 * d) * e11 - (n2.2 * b) * e12 - (n1.2 * d) * e21 + (n1.2 * b) * e22
  have k2 : (a * d - b * c) * (n2.2 * vz o1 - n1.2 * vz o2) = 0 := by
    linear_combination (-(n2.2 * c)) * e11 + (n2.2 * a) * e12 + (n1.2 * c) * e21 - (n1.2 * a) * e22
  have k1' := sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_left hD)
  have k2' := sub_eq_zero.1 ((mul_eq_zero.1 k2).resolve_left hD)
  have ho : o1 = o2 ∧ n1.2 = n2.2 := by
    cases o1 <;> cases o2 <;> simp [vx, vz] at k1' k2' ⊢
    · exact k1'.symm
    · exact hl1 k2'.symm
    · exact hl2 k2'
    · rw [k2'] at k1'; exact ⟨mul_left_cancel₀ hl1 k1', k2'.symm⟩
  obtain ⟨rfl, hn⟩ := ho
  rw [hn] at hF2
  have := (div_left_inj' (pow_ne_zero 3 hl2)).1 hF2
  have : y1 = y2 := mul_left_cancel₀ hu (by linear_combination this)
  subst this; rfl

lemma iso_pointCount [Fintype L] (ι : K →+* L) (M N : Model K) (h : Isomorphic M N) :
    pointCount ι M = pointCount ι N :=
  le_antisymm (FIso_card_le ι M N (iso_FIso ι M N h))
    (FIso_card_le ι N M (FIso_symm ι M N (iso_FIso ι M N h)))


variable (K) in
def phi (M : Model K) : BinaryForm K 6 := fun j => M.f j + mul33 K M.h M.h j / 2 / 2

lemma eval_phi (ι : K →+* L) (M : Model K) (x z : L) :
    evalForm ι (phi K M) x z = evalForm ι M.f x z + evalForm ι M.h x z ^ 2 / 2 / 2 := by
  simp only [eval6, eval3, phi, mul33]; simp [map_ofNat]; ring

lemma dX_phi (ι : K →+* L) (M : Model K) (x z : L) :
    derivativeX ι (phi K M) x z = derivativeX ι M.f x z +
      2 * evalForm ι M.h x z * derivativeX ι M.h x z / 2 / 2 := by
  simp only [dX6, dX3, eval3, phi, mul33]; simp [map_ofNat]; ring

lemma dZ_phi (ι : K →+* L) (M : Model K) (x z : L) :
    derivativeZ ι (phi K M) x z = derivativeZ ι M.f x z +
      2 * evalForm ι M.h x z * derivativeZ ι M.h x z / 2 / 2 := by
  simp only [dZ6, dZ3, eval3, phi, mul33]; simp [map_ofNat]; ring

lemma two_half {a b : L} (h2 : (2 : L) ≠ 0) : 2 * a * b / 2 / 2 = a * b / 2 := by
  field_simp

@[simp] lemma eval_zero3 (ι : K →+* L) (x z : L) : evalForm ι (0 : BinaryForm K 3) x z = 0 := by
  simp [evalForm]

@[simp] lemma dX_zero3 (ι : K →+* L) (x z : L) : derivativeX ι (0 : BinaryForm K 3) x z = 0 := by
  simp [derivativeX]

@[simp] lemma dZ_zero3 (ι : K →+* L) (x z : L) : derivativeZ ι (0 : BinaryForm K 3) x z = 0 := by
  simp [derivativeZ]

lemma smooth_phi (M : Model K) (h2 : (2 : K) ≠ 0) (hM : IsSmooth M) :
    IsSmooth (⟨0, phi K M⟩ : Model K) := by
  set ι := algebraMap K (AlgebraicClosure K)
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := by
    have := (map_ne_zero ι).2 h2; rwa [map_ofNat] at this
  obtain ⟨hM1, hM2⟩ := hM
  constructor
  · intro x y heq
    by_contra hc
    push_neg at hc
    obtain ⟨c1, c2⟩ := hc
    simp only [equation, eval_zero3, dX_zero3] at heq c1 c2
    have hy : y = 0 := by
      have : (2 : AlgebraicClosure K) * y = 0 := by simpa using c1
      exact (mul_eq_zero.1 this).resolve_left h2'
    subst hy
    rw [eval_phi] at heq
    rw [dX_phi] at c2
    rw [two_half h2'] at c2
    rcases hM1 x (-(evalForm ι M.h x 1) / 2) (by
        simp only [equation]
        rw [show (-(evalForm ι M.h x 1) / 2) ^ 2 + evalForm ι M.h x 1 * (-(evalForm ι M.h x 1) / 2)
          - evalForm ι M.f x 1 = -(evalForm ι M.f x 1 + evalForm ι M.h x 1 ^ 2 / 2 / 2) by
            field_simp; ring]
        linear_combination heq) with h | h
    · apply h; rw [mul_div_cancel₀ _ h2']; ring
    · apply h; linear_combination c2
  · intro x y heq
    by_contra hc
    push_neg at hc
    obtain ⟨c1, c2⟩ := hc
    simp only [equation, eval_zero3, dZ_zero3] at heq c1 c2
    have hy : y = 0 := by
      have : (2 : AlgebraicClosure K) * y = 0 := by simpa using c1
      exact (mul_eq_zero.1 this).resolve_left h2'
    subst hy
    rw [eval_phi] at heq
    rw [dZ_phi] at c2
    rw [two_half h2'] at c2
    rcases hM2 x (-(evalForm ι M.h 1 x) / 2) (by
        simp only [equation]
        rw [show (-(evalForm ι M.h 1 x) / 2) ^ 2 + evalForm ι M.h 1 x * (-(evalForm ι M.h 1 x) / 2)
          - evalForm ι M.f 1 x = -(evalForm ι M.f 1 x + evalForm ι M.h 1 x ^ 2 / 2 / 2) by
            field_simp; ring]
        linear_combination heq) with h | h
    · apply h; rw [mul_div_cancel₀ _ h2']; ring
    · apply h; linear_combination c2

lemma iso_phi (M : Model K) (h2 : (2 : K) ≠ 0) : Isomorphic M ⟨0, phi K M⟩ := by
  refine ⟨1, 0, 0, 1, 1, by simp, one_ne_zero, fun j => M.h j / 2, fun x z => ?_⟩
  set ι := algebraMap K (AlgebraicClosure K)
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := by
    have := (map_ne_zero ι).2 h2; rwa [map_ofNat] at this
  have e : evalForm ι (fun j => M.h j / 2) x z = evalForm ι M.h x z / 2 := by
    simp only [eval3]; simp [map_ofNat]; ring
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, eval_zero3, e, eval_phi]
  constructor
  · rw [mul_div_cancel₀ _ h2']; ring
  · field_simp

lemma card_sqrt [Fintype L] (h2 : (2 : L) ≠ 0) (c : L) :
    (Nat.card {y : L // y ^ 2 - c = 0} : ℤ) = 1 + quadraticCharacter L c := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold quadraticCharacter
  split_ifs with h0 hs
  · subst h0
    have : (Finset.univ.filter fun y : L => y ^ 2 - 0 = 0) = {0} := by
      ext y; simp
    rw [this]; simp
  · obtain ⟨s, rfl⟩ := hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at h0
    have : (Finset.univ.filter fun y : L => y ^ 2 - s ^ 2 = 0) = {s, -s} := by
      ext y; simp [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
    rw [this, Finset.card_pair]
    · norm_num
    · intro h; apply hs0
      have : (2 : L) * s = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left h2
  · have : (Finset.univ.filter fun y : L => y ^ 2 - c = 0) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h; exact hs ⟨y, by linear_combination h⟩
    rw [this]; simp

lemma pointCount_zero [Fintype L] (h2 : (2 : L) ≠ 0) (ι : K →+* L) (f : BinaryForm K 6) :
    (pointCount ι (⟨0, f⟩ : Model K) : ℤ) = Fintype.card L + 1 + characterSum ι f := by
  have e : ∀ x z y : L, equation ι (⟨0, f⟩ : Model K) x z y = y ^ 2 - evalForm ι f x z := by
    intro x z y; simp [equation]
  unfold pointCount characterSum
  simp only [e]
  push_cast
  simp only [card_sqrt h2, Finset.sum_add_distrib]
  simp; ring


lemma eval_smul {d : ℕ} (ι : K →+* L) (k : K) (f : BinaryForm K d) (x z : L) :
    evalForm ι (fun j => k * f j) x z = ι k * evalForm ι f x z := by
  simp only [evalForm, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma eval_add {d : ℕ} (ι : K →+* L) (f g : BinaryForm K d) (x z : L) :
    evalForm ι (fun j => f j + g j) x z = evalForm ι f x z + evalForm ι g x z := by
  simp only [evalForm, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma iso_symm (M N : Model K) (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨a, b, c, d, u, hD, hu, r, hr⟩ := h
  set D := a * d - b * c with hDdef
  refine ⟨d / D, -b / D, -c / D, a / D, u⁻¹, ?_, inv_ne_zero hu,
    fun j => (-u⁻¹) * pull3 K r (d / D) (-b / D) (-c / D) (a / D) j, ?_⟩
  · intro h0; apply hD; field_simp at h0; linear_combination h0
  intro x z
  set ι := algebraMap K (AlgebraicClosure K)
  dsimp only
  rw [eval_smul, eval_pull3]
  set x0 := ι (d / D) * x + ι (-b / D) * z
  set z0 := ι (-c / D) * x + ι (a / D) * z
  have hD' : ι D ≠ 0 := (map_ne_zero ι).2 hD
  have hu' : ι u ≠ 0 := (map_ne_zero ι).2 hu
  have hDι : ι D = ι a * ι d - ι b * ι c := by simp [hDdef]
  have e1 : ι a * x0 + ι b * z0 = x := by
    simp only [x0, z0, map_div₀, map_neg]; field_simp; rw [hDι]; ring
  have e2 : ι c * x0 + ι d * z0 = z := by
    simp only [x0, z0, map_div₀, map_neg]; field_simp; rw [hDι]; ring
  obtain ⟨h1, h2⟩ := hr x0 z0
  try dsimp only at h1 h2
  rw [e1, e2] at h1 h2
  clear_value x0 z0
  simp only [map_inv₀, map_neg]
  refine ⟨?_, ?_⟩
  · field_simp; linear_combination (-1) * h1
  · rw [h2, h1]; field_simp; ring

lemma iso_trans (M N P : Model K) (h1 : Isomorphic M N) (h2 : Isomorphic N P) :
    Isomorphic M P := by
  obtain ⟨a1, b1, c1, d1, u1, hD1, hu1, r1, hr1⟩ := h1
  obtain ⟨a2, b2, c2, d2, u2, hD2, hu2, r2, hr2⟩ := h2
  refine ⟨a2 * a1 + b2 * c1, a2 * b1 + b2 * d1, c2 * a1 + d2 * c1, c2 * b1 + d2 * d1, u2 * u1,
    ?_, mul_ne_zero hu2 hu1, fun j => u2 * r1 j + pull3 K r2 a1 b1 c1 d1 j, ?_⟩
  · have : (a2 * a1 + b2 * c1) * (c2 * b1 + d2 * d1) - (a2 * b1 + b2 * d1) * (c2 * a1 + d2 * c1)
        = (a2 * d2 - b2 * c2) * (a1 * d1 - b1 * c1) := by ring
    rw [this]; exact mul_ne_zero hD2 hD1
  intro x z
  set ι := algebraMap K (AlgebraicClosure K)
  dsimp only
  rw [eval_add, eval_smul, eval_pull3]
  obtain ⟨k1, k2⟩ := hr1 x z
  set x1 := ι a1 * x + ι b1 * z
  set z1 := ι c1 * x + ι d1 * z
  obtain ⟨k3, k4⟩ := hr2 x1 z1
  try dsimp only at k1 k2 k3 k4
  have ex : ι (a2 * a1 + b2 * c1) * x + ι (a2 * b1 + b2 * d1) * z = ι a2 * x1 + ι b2 * z1 := by
    simp only [x1, z1, map_add, map_mul]; ring
  have ez : ι (c2 * a1 + d2 * c1) * x + ι (c2 * b1 + d2 * d1) * z = ι c2 * x1 + ι d2 * z1 := by
    simp only [x1, z1, map_add, map_mul]; ring
  rw [ex, ez]
  clear_value x1 z1
  simp only [map_mul]
  refine ⟨?_, ?_⟩
  · rw [k3, k1]; ring
  · rw [k4, k2, k3, k1]; ring

end Basic

theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have h1 := Nat.le_of_dvd (by norm_num) this
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem part1 {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Fintype L]
    (ι : ZMod p →+* L) (hL : Fintype.card L = p ^ 2) (hp : p ≠ 2) (t : ℤ)
    (M : Model (ZMod p)) (hM : IsSmooth M) :
    (HasWeilCoefficients ι 0 (2 * (p : ℤ) - t ^ 2) M ↔
        ∃ f : BinaryForm (ZMod p) 6, IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧
          Isomorphic M ⟨0, f⟩ ∧ characterSum (RingHom.id (ZMod p)) f = 0 ∧
          characterSum ι f = 4 * (p : ℤ) - 2 * t ^ 2) := by
  have h2K := two_ne_zero_zmod hp
  have h2L : (2 : L) ≠ 0 := by
    have := (map_ne_zero ι).2 h2K; rwa [map_ofNat] at this
  unfold HasWeilCoefficients
  simp only [ZMod.card]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨phi _ M, smooth_phi M h2K hM, iso_phi M h2K, ?_, ?_⟩
    · have e1 := pointCount_zero h2K (RingHom.id _) (phi _ M)
      have i1 := iso_pointCount (RingHom.id _) M _ (iso_phi M h2K)
      rw [ZMod.card] at e1
      have : (pointCount (RingHom.id (ZMod p)) M : ℤ) =
          pointCount (RingHom.id (ZMod p)) (⟨0, phi _ M⟩ : Model (ZMod p)) := by exact_mod_cast i1
      linarith
    · have e2 := pointCount_zero h2L ι (phi _ M)
      have i2 := iso_pointCount ι M _ (iso_phi M h2K)
      rw [hL] at e2
      have : (pointCount ι M : ℤ) = pointCount ι (⟨0, phi _ M⟩ : Model (ZMod p)) := by
        exact_mod_cast i2
      push_cast at e2
      linarith
  · rintro ⟨f, hf, hiso, s1, s2⟩
    have e1 := pointCount_zero h2K (RingHom.id _) f
    have i1 := iso_pointCount (RingHom.id _) M _ hiso
    rw [ZMod.card] at e1
    have e2 := pointCount_zero h2L ι f
    have i2 := iso_pointCount ι M _ hiso
    rw [hL] at e2
    push_cast at e2
    have c1 : (pointCount (RingHom.id (ZMod p)) M : ℤ) =
        pointCount (RingHom.id (ZMod p)) (⟨0, f⟩ : Model (ZMod p)) := by exact_mod_cast i1
    have c2 : (pointCount ι M : ℤ) = pointCount ι (⟨0, f⟩ : Model (ZMod p)) := by
      exact_mod_cast i2
    constructor <;> linarith


section Roots
open Polynomial
variable {K : Type*} [Field K]

noncomputable def P6 (f : BinaryForm K 6) : (AlgebraicClosure K)[X] :=
  C (algebraMap K (AlgebraicClosure K) (f 0)) + C (algebraMap K (AlgebraicClosure K) (f 1)) * X
  + C (algebraMap K (AlgebraicClosure K) (f 2)) * X ^ 2
  + C (algebraMap K (AlgebraicClosure K) (f 3)) * X ^ 3
  + C (algebraMap K (AlgebraicClosure K) (f 4)) * X ^ 4
  + C (algebraMap K (AlgebraicClosure K) (f 5)) * X ^ 5
  + C (algebraMap K (AlgebraicClosure K) (f 6)) * X ^ 6

lemma eval_P6 (f : BinaryForm K 6) (x : AlgebraicClosure K) :
    (P6 f).eval x = evalForm (algebraMap K (AlgebraicClosure K)) f x 1 := by
  simp [P6, eval6]

lemma deriv_P6 (f : BinaryForm K 6) (x : AlgebraicClosure K) :
    (derivative (P6 f)).eval x = derivativeX (algebraMap K (AlgebraicClosure K)) f x 1 := by
  simp [P6, dX6, derivative_X_pow]; ring

lemma coeff6_P6 (f : BinaryForm K 6) : (P6 f).coeff 6 = algebraMap K _ (f 6) := by
  simp [P6, coeff_X, coeff_X_pow, coeff_C]

lemma coeff5_P6 (f : BinaryForm K 6) : (P6 f).coeff 5 = algebraMap K _ (f 5) := by
  simp [P6, coeff_X, coeff_X_pow, coeff_C]

lemma natDeg_P6 (f : BinaryForm K 6) : (P6 f).natDegree ≤ 6 := by
  unfold P6; compute_degree

lemma natDeg_P6' (f : BinaryForm K 6) (h : f 6 = 0) : (P6 f).natDegree ≤ 5 := by
  unfold P6; rw [h]; simp only [map_zero, C_0, zero_mul, add_zero]; compute_degree

lemma smooth_three (f : BinaryForm K 6) (hs : IsSmooth (⟨0, f⟩ : Model K)) :
    (f 6 ≠ 0 ∨ f 5 ≠ 0) ∧ ∃ x1 x2 x3 : AlgebraicClosure K, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      evalForm (algebraMap K (AlgebraicClosure K)) f x1 1 = 0 ∧
      evalForm (algebraMap K (AlgebraicClosure K)) f x2 1 = 0 ∧
      evalForm (algebraMap K (AlgebraicClosure K)) f x3 1 = 0 := by
  classical
  set ι := algebraMap K (AlgebraicClosure K)
  have h56 : f 6 ≠ 0 ∨ f 5 ≠ 0 := by
    by_contra hc
    push_neg at hc
    rcases hs.2 0 0 (by simp [equation, eval6, hc.1]) with h | h
    · simp at h
    · apply h; simp [dZ6, hc.2]
  refine ⟨h56, ?_⟩
  have hdeg : 5 ≤ (P6 f).natDegree := by
    rcases h56 with h | h
    · have := le_natDegree_of_ne_zero (p := P6 f) (n := 6)
        (by rw [coeff6_P6]; exact (map_ne_zero ι).2 h)
      omega
    · exact le_natDegree_of_ne_zero (by rw [coeff5_P6]; exact (map_ne_zero ι).2 h)
  have hP : P6 f ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  have hnd : (P6 f).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra hc
    push_neg at hc
    obtain ⟨r1, r2⟩ := (one_lt_rootMultiplicity_iff_isRoot hP).1 hc
    rw [IsRoot, eval_P6] at r1
    rw [IsRoot, deriv_P6] at r2
    rcases hs.1 x 0 (by simp [equation, r1]) with h | h
    · simp at h
    · apply h; simp [r2]
  have hcard : 2 < (P6 f).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]; omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hcard
  simp only [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_P6] at ha hb hc
  exact ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩

end Roots


section Orbit
variable {K : Type*} [Field K]

def act (f : BinaryForm K 6) (g : K × K × K × K × K) : BinaryForm K 6 :=
  fun j => g.2.2.2.2 ^ 2 * pull6 K f g.1 g.2.1 g.2.2.1 g.2.2.2.1 j

lemma eval_act {L : Type*} [Field L] (ι : K →+* L) (f : BinaryForm K 6)
    (g : K × K × K × K × K) (x z : L) :
    evalForm ι (act f g) x z = ι g.2.2.2.2 ^ 2 *
      evalForm ι f (ι g.1 * x + ι g.2.1 * z) (ι g.2.2.1 * x + ι g.2.2.2.1 * z) := by
  unfold act; rw [eval_smul, eval_pull6, map_pow]

lemma hom6 {L : Type*} [Field L] (ι : K →+* L) (f : BinaryForm K 6) (l x z : L) :
    evalForm ι f (l * x) (l * z) = l ^ 6 * evalForm ι f x z := by
  simp only [eval6]; ring

lemma act_iso (f : BinaryForm K 6) (g : K × K × K × K × K)
    (hD : g.1 * g.2.2.2.1 - g.2.1 * g.2.2.1 ≠ 0) (hu : g.2.2.2.2 ≠ 0) :
    Isomorphic (⟨0, act f g⟩ : Model K) ⟨0, f⟩ := by
  obtain ⟨a, b, c, d, u⟩ := g
  refine ⟨a, b, c, d, u⁻¹, hD, inv_ne_zero hu, 0, fun x z => ?_⟩
  set ι := algebraMap K (AlgebraicClosure K)
  have hu' : ι u ≠ 0 := (map_ne_zero ι).2 hu
  dsimp only
  simp only [eval_zero3, eval_act, map_inv₀]
  constructor
  · ring
  · field_simp; ring

/-- adjugate evaluation -/
lemma eval_adj {L : Type*} [Field L] (ι : K →+* L) (f : BinaryForm K 6)
    (g : K × K × K × K × K) (x : L) :
    evalForm ι (act f g) (ι g.2.2.2.1 * x - ι g.2.1) (-(ι g.2.2.1) * x + ι g.1) =
      ι g.2.2.2.2 ^ 2 * ι (g.1 * g.2.2.2.1 - g.2.1 * g.2.2.1) ^ 6 * evalForm ι f x 1 := by
  obtain ⟨a, b, c, d, u⟩ := g
  rw [eval_act]
  dsimp only
  have e1 : ι a * (ι d * x - ι b) + ι b * (-ι c * x + ι a) = ι (a * d - b * c) * x := by
    simp only [map_sub, map_mul]; ring
  have e2 : ι c * (ι d * x - ι b) + ι d * (-ι c * x + ι a) = ι (a * d - b * c) * 1 := by
    simp only [map_sub, map_mul]; ring
  rw [e1, e2, hom6]; ring

lemma adj_ne {L : Type*} [Field L] (ι : K →+* L) (a b c d : K) (hD : a * d - b * c ≠ 0) (x : L) :
    ¬ (ι d * x - ι b = 0 ∧ -(ι c) * x + ι a = 0) := by
  rintro ⟨h1, h2⟩
  apply (map_ne_zero ι).2 hD
  simp only [map_sub, map_mul]
  linear_combination ι c * h1 + ι d * h2

lemma cross_of_nrm {L : Type*} [Field L] (v1 v2 w1 w2 : L) (hv : ¬ (v1 = 0 ∧ v2 = 0))
    (hw : ¬ (w1 = 0 ∧ w2 = 0)) (h : (nrm v1 v2).1 = (nrm w1 w2).1) : v1 * w2 = w1 * v2 := by
  obtain ⟨_, a1, a2⟩ := nrm_spec v1 v2 hv
  obtain ⟨_, b1, b2⟩ := nrm_spec w1 w2 hw
  rw [h] at a1 a2
  generalize (nrm w1 w2).1 = o at a1 a2 b1 b2
  generalize (nrm v1 v2).2 = s at a1 a2
  generalize (nrm w1 w2).2 = t at b1 b2
  rw [a1, a2, b1, b2]; ring

lemma nrm_ne_of_cross {L : Type*} [Field L] (v1 v2 w1 w2 : L) (hv : ¬ (v1 = 0 ∧ v2 = 0))
    (hw : ¬ (w1 = 0 ∧ w2 = 0)) (h : v1 * w2 ≠ w1 * v2) : (nrm v1 v2).1 ≠ (nrm w1 w2).1 :=
  fun h' => h (cross_of_nrm v1 v2 w1 w2 hv hw h')

lemma quad3 {L : Type*} [Field L] (A B C x1 x2 x3 : L) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    (h23 : x2 ≠ x3) (e1 : A * x1 ^ 2 + B * x1 + C = 0) (e2 : A * x2 ^ 2 + B * x2 + C = 0)
    (e3 : A * x3 ^ 2 + B * x3 + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have u12 : A * (x1 + x2) + B = 0 := by
    have : (x1 - x2) * (A * (x1 + x2) + B) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h12)
  have u13 : A * (x1 + x3) + B = 0 := by
    have : (x1 - x3) * (A * (x1 + x3) + B) = 0 := by linear_combination e1 - e3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h13)
  have hA : A = 0 := by
    have : (x2 - x3) * A = 0 := by linear_combination u12 - u13
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h23)
  have hB : B = 0 := by rw [hA] at u12; simpa using u12
  refine ⟨hA, hB, ?_⟩
  rw [hA, hB] at e1; simpa using e1

lemma prop_of_cross {L : Type*} [Field L] (ι : K →+* L) (x1 x2 x3 : L) (h12 : x1 ≠ x2)
    (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) (a b c d a1 b1 c1 d1 : K) (hD1 : a1 * d1 - b1 * c1 ≠ 0)
    (hD : a * d - b * c ≠ 0) (h : ∀ x ∈ ({x1, x2, x3} : Set L),
      (ι d * x - ι b) * (-(ι c1) * x + ι a1) = (ι d1 * x - ι b1) * (-(ι c) * x + ι a)) :
    ∃ l : K, l ≠ 0 ∧ a = l * a1 ∧ b = l * b1 ∧ c = l * c1 ∧ d = l * d1 := by
  have key : ∀ x ∈ ({x1, x2, x3} : Set L), ι (d1 * c - d * c1) * x ^ 2 +
      ι (d * a1 + b * c1 - d1 * a - b1 * c) * x + ι (b1 * a - b * a1) = 0 := by
    intro x hx
    have := h x hx
    simp only [map_sub, map_mul, map_add]
    linear_combination this
  obtain ⟨E1, E2, E3⟩ := quad3 _ _ _ x1 x2 x3 h12 h13 h23 (key x1 (by simp))
    (key x2 (by simp)) (key x3 (by simp))
  rw [map_eq_zero] at E1 E2 E3
  set l := (a * d1 - b * c1) / (a1 * d1 - b1 * c1) with hl
  have ha : a = l * a1 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hD1]; linear_combination (-c1) * E3
  have hb : b = l * b1 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hD1]; linear_combination (-d1) * E3
  have hc : c = l * c1 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hD1]; linear_combination a1 * E1 + c1 * E2
  have hd : d = l * d1 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hD1]; linear_combination b1 * E1 + d1 * E2
  refine ⟨l, ?_, ha, hb, hc, hd⟩
  intro h0
  apply hD
  rw [ha, hb, hc, hd, h0]; ring


lemma u_rel (f : BinaryForm K 6) (x0 : AlgebraicClosure K)
    (hx0 : evalForm (algebraMap K (AlgebraicClosure K)) f x0 1 ≠ 0) (a1 b1 c1 d1 u u1 l : K)
    (hD1 : a1 * d1 - b1 * c1 ≠ 0)
    (h : act f (l * a1, l * b1, l * c1, l * d1, u) = act f (a1, b1, c1, d1, u1)) :
    u ^ 2 * l ^ 6 = u1 ^ 2 := by
  set ι := algebraMap K (AlgebraicClosure K)
  have h1 := congrArg (fun F => evalForm ι F (ι d1 * x0 - ι b1) (-(ι c1) * x0 + ι a1)) h
  have h2 := eval_adj ι f (a1, b1, c1, d1, u1) x0
  rw [h2, eval_act] at h1
  simp only at h1
  have e1 : ι (l * a1) * (ι d1 * x0 - ι b1) + ι (l * b1) * (-ι c1 * x0 + ι a1)
      = (ι l * ι (a1 * d1 - b1 * c1)) * x0 := by simp only [map_mul, map_sub]; ring
  have e2 : ι (l * c1) * (ι d1 * x0 - ι b1) + ι (l * d1) * (-ι c1 * x0 + ι a1)
      = (ι l * ι (a1 * d1 - b1 * c1)) * 1 := by simp only [map_mul, map_sub]; ring
  rw [e1, e2, hom6] at h1
  have hD' : ι (a1 * d1 - b1 * c1) ≠ 0 := (map_ne_zero ι).2 hD1
  have : ι (u ^ 2 * l ^ 6) = ι (u1 ^ 2) := by
    have h3 : (ι (u ^ 2 * l ^ 6) - ι (u1 ^ 2)) * (ι (a1 * d1 - b1 * c1) ^ 6 * evalForm ι f x0 1) = 0 := by
      simp only [map_mul, map_pow] at h1 ⊢; linear_combination h1
    have := (mul_eq_zero.1 h3).resolve_right (mul_ne_zero (pow_ne_zero _ hD') hx0)
    exact sub_eq_zero.1 this
  exact ι.injective this

variable [Fintype K] [DecidableEq K]

variable (K) in
def Gs : Finset (K × K × K × K × K) :=
  Finset.univ.filter fun g => g.1 * g.2.2.2.1 - g.2.1 * g.2.2.1 ≠ 0 ∧ g.2.2.2.2 ≠ 0

lemma fiber_bound (f : BinaryForm K 6) (x1 x2 x3 : AlgebraicClosure K) (h12 : x1 ≠ x2)
    (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (r1 : evalForm (algebraMap K (AlgebraicClosure K)) f x1 1 = 0)
    (r2 : evalForm (algebraMap K (AlgebraicClosure K)) f x2 1 = 0)
    (r3 : evalForm (algebraMap K (AlgebraicClosure K)) f x3 1 = 0)
    (x0 : AlgebraicClosure K) (hx0 : evalForm (algebraMap K (AlgebraicClosure K)) f x0 1 ≠ 0)
    (F : BinaryForm K 6) :
    ((Gs K).filter (fun g => act f g = F)).card ≤ 240 * (Fintype.card K - 1) := by
  classical
  set ι := algebraMap K (AlgebraicClosure K)
  set S := (Gs K).filter (fun g => act f g = F) with hSdef
  rcases S.eq_empty_or_nonempty with hS | ⟨g0, hg0⟩
  · simp [hS]
  set xs : Fin 3 → AlgebraicClosure K := ![x1, x2, x3] with hxsdef
  have hxs : Function.Injective xs := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [xs, eq_comm]
  have hroot : ∀ i, evalForm ι f (xs i) 1 = 0 := by
    intro i; fin_cases i <;> simpa [xs]
  have hG : ∀ g ∈ Gs K, g.1 * g.2.2.2.1 - g.2.1 * g.2.2.1 ≠ 0 ∧ g.2.2.2.2 ≠ 0 := by
    intro g hg; simpa [Gs] using hg
  obtain ⟨hg0G, hF0⟩ := Finset.mem_filter.1 hg0
  have hP : P6 F ≠ 0 := by
    intro hP
    have h1 := eval_adj ι f g0 x0
    rw [hF0] at h1
    have h6 : F 6 = 0 := by
      have := coeff6_P6 F; rw [hP, Polynomial.coeff_zero] at this
      exact (map_eq_zero ι).1 this.symm
    have hall : ∀ x z : AlgebraicClosure K, evalForm ι F x z = 0 := by
      intro x z
      by_cases hz : z = 0
      · subst hz; simp [eval6, h6]
      · have h7 := eval_P6 F (x / z); rw [hP, Polynomial.eval_zero] at h7
        have e := hom6 ι F z (x / z) 1
        rw [show z * (x / z) = x by field_simp, mul_one] at e
        rw [e, ← h7, mul_zero]
    rw [hall] at h1
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((map_ne_zero ι).2 (hG g0 hg0G).2))
      (pow_ne_zero _ ((map_ne_zero ι).2 (hG g0 hg0G).1))) hx0) h1.symm
  set R : Finset (Option (AlgebraicClosure K)) :=
    (P6 F).roots.toFinset.image some ∪ (if F 6 = 0 then {none} else ∅) with hRdef
  have hR : R.card ≤ 6 := by
    refine (Finset.card_union_le _ _).trans ?_
    by_cases h6 : F 6 = 0
    · simp only [h6, if_true, Finset.card_singleton]
      have := (Finset.card_image_le (s := (P6 F).roots.toFinset) (f := some)).trans
        ((Multiset.toFinset_card_le (P6 F).roots).trans
        ((Polynomial.card_roots' _).trans (natDeg_P6' F h6)))
      omega
    · simp only [h6, if_false, Finset.card_empty, add_zero]
      exact (Finset.card_image_le (s := (P6 F).roots.toFinset) (f := some)).trans
        ((Multiset.toFinset_card_le (P6 F).roots).trans
        ((Polynomial.card_roots' _).trans (natDeg_P6 F)))
  have hmem : ∀ o : Option (AlgebraicClosure K), evalForm ι F (vx o) (vz o) = 0 → o ∈ R := by
    intro o ho
    cases o with
    | none =>
      simp [vx, vz, eval6] at ho
      simp [R, ho]
    | some x =>
      simp only [vx, vz] at ho
      simp only [R, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset,
        Polynomial.mem_roots hP, Polynomial.IsRoot, eval_P6]
      exact Or.inl ⟨x, ho, rfl⟩
  set τ := fun g : K × K × K × K × K => fun i : Fin 3 =>
    (nrm (ι g.2.2.2.1 * xs i - ι g.2.1) (-(ι g.2.2.1) * xs i + ι g.1)).1 with hτdef
  have hτR : ∀ g ∈ S, ∀ i, τ g i ∈ R := by
    intro g hg i
    obtain ⟨hgG, hgF⟩ := Finset.mem_filter.1 hg
    apply hmem
    have hne := adj_ne ι _ _ _ _ (hG g hgG).1 (xs i)
    obtain ⟨hn, e1, e2⟩ := nrm_spec _ _ hne
    have h1 := eval_adj ι f g (xs i)
    rw [hroot i, mul_zero, hgF] at h1
    show evalForm ι F (vx (nrm _ _).1) (vz (nrm _ _).1) = 0
    generalize nrm (ι g.2.2.2.1 * xs i - ι g.2.1) (-(ι g.2.2.1) * xs i + ι g.1) = n at hn e1 e2 ⊢
    rw [e1, e2, hom6] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hn)
  have hτinj : ∀ g ∈ S, Function.Injective (τ g) := by
    intro g hg i j hij
    by_contra hne
    obtain ⟨hgG, _⟩ := Finset.mem_filter.1 hg
    have hD := (hG g hgG).1
    refine nrm_ne_of_cross _ _ _ _ (adj_ne ι _ _ _ _ hD (xs i)) (adj_ne ι _ _ _ _ hD (xs j)) ?_ hij
    intro h
    have : ι (g.1 * g.2.2.2.1 - g.2.1 * g.2.2.1) * (xs i - xs j) = 0 := by
      simp only [map_sub, map_mul]; linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact (map_ne_zero ι).2 hD h
    · exact hne (hxs (sub_eq_zero.1 h))
  set T : Finset (Fin 3 → Option (AlgebraicClosure K)) :=
    (Finset.univ : Finset (Fin 3 ↪ R)).image (fun e i => (e i).1) with hTdef
  have hT : T.card ≤ 120 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
    exact (Nat.descFactorial_le 3 hR).trans (by decide)
  have hmaps : ∀ g ∈ S, τ g ∈ T := by
    intro g hg
    rw [Finset.mem_image]
    exact ⟨⟨fun i => ⟨τ g i, hτR g hg i⟩, fun i j h => hτinj g hg (congrArg Subtype.val h)⟩,
      Finset.mem_univ _, rfl⟩
  have hfib : ∀ t ∈ T, (S.filter (fun g => τ g = t)).card ≤ 2 * (Fintype.card K - 1) := by
    intro t _
    rcases (S.filter (fun g => τ g = t)).eq_empty_or_nonempty with h | ⟨g1, hg1⟩
    · simp [h]
    obtain ⟨hg1S, hg1t⟩ := Finset.mem_filter.1 hg1
    obtain ⟨hg1G, hg1F⟩ := Finset.mem_filter.1 hg1S
    have hD1 := (hG _ hg1G).1
    obtain ⟨a1, b1, c1, d1, u1⟩ := g1
    simp only at hD1
    let φ := fun le : K × K => (le.1 * a1, le.1 * b1, le.1 * c1, le.1 * d1, le.2 * u1 / le.1 ^ 3)
    calc (S.filter (fun g => τ g = t)).card
        ≤ (((Finset.univ : Finset K).filter (· ≠ 0)) ×ˢ ({1, -1} : Finset K)).card := by
          refine le_trans (Finset.card_le_card (t := Finset.image φ
            (((Finset.univ : Finset K).filter (· ≠ 0)) ×ˢ ({1, -1} : Finset K))) ?_)
            Finset.card_image_le
          intro g hg
          obtain ⟨hgS, hgt⟩ := Finset.mem_filter.1 hg
          obtain ⟨hgG, hgF⟩ := Finset.mem_filter.1 hgS
          have hD := (hG _ hgG).1
          obtain ⟨a, b, c, d, u⟩ := g
          simp only at hD
          have hcross : ∀ x ∈ ({x1, x2, x3} : Set (AlgebraicClosure K)),
              (ι d * x - ι b) * (-(ι c1) * x + ι a1) = (ι d1 * x - ι b1) * (-(ι c) * x + ι a) := by
            intro x hx
            have : ∃ i, xs i = x := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl | rfl
              exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
            obtain ⟨i, rfl⟩ := this
            have := congrFun (hgt.trans hg1t.symm) i
            exact cross_of_nrm _ _ _ _ (adj_ne ι _ _ _ _ hD _) (adj_ne ι _ _ _ _ hD1 _) this
          obtain ⟨l, hl, rfl, rfl, rfl, rfl⟩ :=
            prop_of_cross ι x1 x2 x3 h12 h13 h23 a b c d a1 b1 c1 d1 hD1 hD hcross
          have hu := u_rel f x0 hx0 a1 b1 c1 d1 u u1 l hD1 (hgF.trans hg1F.symm)
          rw [Finset.mem_image]
          have hl3 : l ^ 3 ≠ 0 := pow_ne_zero _ hl
          have : (u * l ^ 3 - u1) * (u * l ^ 3 + u1) = 0 := by linear_combination hu
          rcases mul_eq_zero.1 this with h | h
          · refine ⟨(l, 1), by simp [hl], ?_⟩
            show (l * a1, l * b1, l * c1, l * d1, 1 * u1 / l ^ 3) = _
            simp only [Prod.mk.injEq, true_and]
            field_simp; linear_combination -h
          · refine ⟨(l, -1), by simp [hl], ?_⟩
            show (l * a1, l * b1, l * c1, l * d1, -1 * u1 / l ^ 3) = _
            simp only [Prod.mk.injEq, true_and]
            field_simp; linear_combination -h
      _ ≤ (Fintype.card K - 1) * 2 := by
          rw [Finset.card_product, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ]
          exact Nat.mul_le_mul_left _ (Finset.card_insert_le _ _)
      _ = 2 * (Fintype.card K - 1) := by ring
  have := Finset.card_le_mul_card_image_of_maps_to hmaps (2 * (Fintype.card K - 1)) hfib
  calc S.card ≤ 2 * (Fintype.card K - 1) * T.card := this
    _ ≤ 2 * (Fintype.card K - 1) * 120 := Nat.mul_le_mul_left _ hT
    _ = 240 * (Fintype.card K - 1) := by ring


lemma card_Gs : (Gs K).card = Nat.card (GL (Fin 2) K) * (Fintype.card K - 1) := by
  classical
  have e : {g : K × K × K × K × K // g.1 * g.2.2.2.1 - g.2.1 * g.2.2.1 ≠ 0 ∧ g.2.2.2.2 ≠ 0} ≃
      GL (Fin 2) K × {u : K // u ≠ 0} :=
    { toFun := fun g => (Matrix.GeneralLinearGroup.mkOfDetNeZero
          !![g.1.1, g.1.2.1; g.1.2.2.1, g.1.2.2.2.1] (by rw [Matrix.det_fin_two_of]; exact g.2.1),
          ⟨g.1.2.2.2.2, g.2.2⟩)
      invFun := fun Mu => ⟨((Mu.1 : Matrix (Fin 2) (Fin 2) K) 0 0, (Mu.1 : Matrix (Fin 2) (Fin 2) K) 0 1,
          (Mu.1 : Matrix (Fin 2) (Fin 2) K) 1 0, (Mu.1 : Matrix (Fin 2) (Fin 2) K) 1 1, Mu.2.1),
          by rw [← Matrix.det_fin_two]; exact Matrix.GeneralLinearGroup.det_ne_zero Mu.1, Mu.2.2⟩
      left_inv := fun g => by
        obtain ⟨⟨a, b, c, d, u⟩, h⟩ := g
        rfl
      right_inv := fun Mu => by
        obtain ⟨M, u⟩ := Mu
        refine Prod.ext ?_ rfl
        ext i j
        fin_cases i <;> fin_cases j <;> rfl }
  have h1 := Fintype.card_congr e
  have h2 : Fintype.card {u : K // u ≠ 0} = Fintype.card K - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Fintype.card_prod, h2] at h1
  rw [Gs, ← Fintype.card_subtype, Nat.card_eq_fintype_card (α := GL (Fin 2) K), ← h1]


lemma exists_nonroot (f : BinaryForm K 6) (hs : IsSmooth (⟨0, f⟩ : Model K)) :
    ∃ x0 : AlgebraicClosure K, evalForm (algebraMap K (AlgebraicClosure K)) f x0 1 ≠ 0 := by
  classical
  have hP : P6 f ≠ 0 := by
    intro hP
    rcases (smooth_three f hs).1 with h | h
    · have := coeff6_P6 f; rw [hP, Polynomial.coeff_zero] at this
      exact h ((map_eq_zero _).1 this.symm)
    · have := coeff5_P6 f; rw [hP, Polynomial.coeff_zero] at this
      exact h ((map_eq_zero _).1 this.symm)
  have : Infinite (AlgebraicClosure K) := inferInstance
  obtain ⟨x0, hx0⟩ := Infinite.exists_notMem_finset (P6 f).roots.toFinset
  refine ⟨x0, ?_⟩
  rw [← eval_P6]
  intro h
  apply hx0
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact h

lemma orbit_bound (f : BinaryForm K 6) (hs : IsSmooth (⟨0, f⟩ : Model K)) :
    (Gs K).card ≤ 240 * (Fintype.card K - 1) * ((Gs K).image (act f)).card := by
  obtain ⟨_, x1, x2, x3, h12, h13, h23, r1, r2, r3⟩ := smooth_three f hs
  obtain ⟨x0, hx0⟩ := exists_nonroot f hs
  exact Finset.card_le_mul_card_image _ _
    (fun F _ => fiber_bound f x1 x2 x3 h12 h13 h23 r1 r2 r3 x0 hx0 F)

lemma class_bound {C : Type*} [Fintype C] (rep : C → BinaryForm K 6)
    (hs : ∀ c, IsSmooth (⟨0, rep c⟩ : Model K))
    (hinj : ∀ c c', Isomorphic (⟨0, rep c⟩ : Model K) ⟨0, rep c'⟩ → c = c') :
    Fintype.card C * (Gs K).card ≤ 240 * (Fintype.card K - 1) * Fintype.card K ^ 7 := by
  classical
  set O := fun c => (Gs K).image (act (rep c)) with hO
  have hdisj : ((Finset.univ : Finset C) : Set C).PairwiseDisjoint O := by
    intro c _ c' _ hne
    refine Finset.disjoint_left.2 fun F hF hF' => hne ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hF
    obtain ⟨g', hg', heq⟩ := Finset.mem_image.1 hF'
    have hg1 : g.1 * g.2.2.2.1 - g.2.1 * g.2.2.1 ≠ 0 ∧ g.2.2.2.2 ≠ 0 := by simpa [Gs] using hg
    have hg2 : g'.1 * g'.2.2.2.1 - g'.2.1 * g'.2.2.1 ≠ 0 ∧ g'.2.2.2.2 ≠ 0 := by simpa [Gs] using hg'
    apply hinj
    have i1 := act_iso (rep c) g hg1.1 hg1.2
    have i2 := act_iso (rep c') g' hg2.1 hg2.2
    rw [heq] at i2
    exact iso_trans _ _ _ (iso_symm _ _ i1) i2
  have hsum : ∑ c, (O c).card ≤ Fintype.card K ^ 7 := by
    rw [← Finset.card_biUnion hdisj]
    refine (Finset.card_le_univ _).trans ?_
    simp [BinaryForm]
  calc Fintype.card C * (Gs K).card = ∑ _c : C, (Gs K).card := by simp
    _ ≤ ∑ c : C, 240 * (Fintype.card K - 1) * (O c).card :=
        Finset.sum_le_sum fun c _ => orbit_bound (rep c) (hs c)
    _ = 240 * (Fintype.card K - 1) * ∑ c, (O c).card := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

end Orbit


def modelEquiv (K : Type*) : Model K ≃ BinaryForm K 3 × BinaryForm K 6 where
  toFun M := (M.h, M.f)
  invFun x := ⟨x.1, x.2⟩
  left_inv M := rfl
  right_inv x := rfl

instance (K : Type*) [Finite K] : Finite (Model K) := Finite.of_equiv _ (modelEquiv K).symm

theorem part2 {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Fintype L]
    (ι : ZMod p →+* L) (a₁ a₂ : ℤ) :
    classCount ι a₁ a₂ ≤ p ^ 11 ∧
      (p ≠ 2 → classCount ι a₁ a₂ * ((p ^ 2 - 1) * (p ^ 2 - p)) ≤ 240 * p ^ 7) := by
  classical
  constructor
  · unfold classCount
    have : Finite (WeilModels ι a₁ a₂) := by unfold WeilModels; infer_instance
    refine (Nat.card_le_card_of_surjective _ (Quot.mk_surjective (r := _))).trans ?_
    refine (Finite.card_subtype_le _).trans (le_of_eq ?_)
    rw [Nat.card_congr (modelEquiv _), Nat.card_prod]
    simp [Nat.card_eq_fintype_card, BinaryForm]
    ring
  · intro hp
    have h2 := two_ne_zero_zmod hp
    unfold classCount
    set C := Quot fun (M N : WeilModels ι a₁ a₂) => Isomorphic M.val N.val
    have : Finite (WeilModels ι a₁ a₂) := by unfold WeilModels; infer_instance
    have : Finite C := Quot.finite _
    have : Fintype C := Fintype.ofFinite C
    have hb := class_bound (K := ZMod p) (C := C) (fun c => phi _ (Quot.out c).val)
      (fun c => smooth_phi _ h2 (Quot.out c).2.1) (by
        intro c c' h
        have hM : Isomorphic (Quot.out c).val (Quot.out c').val :=
          iso_trans _ _ _ (iso_phi _ h2) (iso_trans _ _ _ h (iso_symm _ _ (iso_phi _ h2)))
        rw [← Quot.out_eq c, ← Quot.out_eq c']
        exact Quot.sound hM)
    rw [card_Gs, Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card] at hb
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at hb
    rw [Nat.card_eq_fintype_card]
    have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
    have : Fintype.card C * ((p ^ 2 - 1) * (p ^ 2 - p)) * (p - 1) ≤ 240 * p ^ 7 * (p - 1) := by
      calc _ = Fintype.card C * ((p ^ 2 - 1) * (p ^ 2 - p) * (p - 1)) := by ring
        _ ≤ 240 * (p - 1) * p ^ 7 := hb
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hp1

end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_512692.main := by
  intro p _ L _ _ ι hL
  exact ⟨fun hp t M hM => OMAProof.part1 ι hL hp t M hM,
    fun a₁ a₂ _ => OMAProof.part2 ι a₁ a₂⟩
