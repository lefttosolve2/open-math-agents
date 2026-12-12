import OMAReductions.R_mo_338437_R2

/-!
# A nonconstant planar coloring cannot recover a point from two satellites

We classify the sixteen Boolean functions. A unary rule or a parity rule forces
the same nonzero period in every orientation (the antipodal parity case uses
three steps). An exceptional-input rule either propagates one color to a whole
circle or says a point has that color exactly when both satellites lack it.
In the latter case a 60-degree rotation forces each equilateral triangle of
the first satellite radius to contain exactly one point of that color. The two
triangles sharing an edge then give a period between their opposite vertices.
-/

namespace PlanarRecovery
open Complex
noncomputable section

private theorem pair_units {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u + v = z := by
  by_cases zero : z = 0
  · exact ⟨1,-1,by simp,by simp,by simp [zero]⟩
  let t : ℝ := ‖z‖ / 2
  let s : ℝ := Real.sqrt (1 - t^2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hs : s^2 = 1 - t^2 := Real.sq_sqrt (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)])
  let u : ℂ := ⟨t,s⟩
  let v : ℂ := ⟨t,-s⟩
  have un : ‖u‖ = 1 := by
    have e := Complex.sq_norm_sub_sq_re u
    change ‖u‖^2 - t^2 = s^2 at e
    nlinarith [norm_nonneg u]
  have vn : ‖v‖ = 1 := by
    have e := Complex.sq_norm_sub_sq_re v
    change ‖v‖^2 - t^2 = (-s)^2 at e
    nlinarith [norm_nonneg v]
  have uv : u + v = (‖z‖ : ℂ) := by
    apply Complex.ext <;> simp [u,v,t]
  have zn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr zero)
  let d : ℂ := z / ‖z‖
  have dn : ‖d‖ = 1 := by simp [d,zero]
  refine ⟨d*u,d*v,by rw [norm_mul,dn,un,one_mul],by rw [norm_mul,dn,vn,one_mul],?_⟩
  rw [← mul_add, uv]
  exact div_mul_cancel₀ z zn

/-- A nonempty color class closed under all moves of a fixed nonzero length fills the plane. -/
private theorem spread {P : ℂ → Prop} {a : ℂ} (ha : a ≠ 0)
    (step : ∀ x u : ℂ, ‖u‖ = 1 → P x → P (x+u*a)) {x : ℂ} (hx : P x) (y : ℂ) : P y := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖(y-x)/a‖
  have np : 0 < (n : ℝ) := (norm_nonneg _).trans_lt hn
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast np.ne'
  let z : ℂ := ((y-x)/a) / n
  have small : ‖z‖ ≤ 1 := by
    rw [show z = ((y-x)/a) / n from rfl,norm_div,Complex.norm_natCast]
    exact (div_le_one np).mpr hn.le
  obtain ⟨u,v,hu,hv,uv⟩ := pair_units small
  have advance (t : ℂ) (h : P t) : P (t+z*a) := by
    have h' := step (t+u*a) v hv (step t u hu h)
    rwa [← uv,add_mul,← add_assoc]
  have walk (k : ℕ) : P (x + (k:ℂ)*(z*a)) := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      convert advance _ ih using 1; push_cast; ring
  have finish : x + (n:ℂ)*(z*a) = y := by dsimp [z]; field_simp; ring
  simpa only [finish] using walk n

private theorem constant_of_period {c : ℂ → Bool} {a : ℂ} (ha : a ≠ 0)
    (period : ∀ x u : ℂ, ‖u‖ = 1 → c x = c (x+u*a)) (x y : ℂ) : c x = c y :=
  spread (P := fun p => c x = c p) ha (fun p u hu hp => hp.trans (period p u hu)) rfl y

private theorem unary {c : ℂ → Bool} {a : ℂ} (ha : a ≠ 0) (f : Bool → Bool)
    (rule : ∀ x u : ℂ, ‖u‖ = 1 → c x = f (c (x+u*a))) (x y : ℂ) : c x = c y := by
  apply constant_of_period (a := 2*a) (mul_ne_zero (by norm_num) ha) _ x y
  intro z u hu
  have h := rule (z+u*(2*a)) (-u) (by simpa using hu)
  rw [show z+u*(2*a)+ -u*a = z+u*a by ring] at h
  exact (rule z u hu).trans h.symm

private theorem parity {c : ℂ → Bool} {a b : ℂ} (ha : a ≠ 0) (t : Bool)
    (rule : ∀ x u : ℂ, ‖u‖ = 1 → c x = ((c (x+u*a) ^^ c (x+u*b)) ^^ t))
    (x y : ℂ) : c x = c y := by
  have diagonal (z u : ℂ) (hu : ‖u‖ = 1) : c z = c (z+u*(a+b)) := by
    have h := rule (z+u*(a+b)) (-u) (by simpa using hu)
    rw [show z+u*(a+b)+ -u*a = z+u*b by ring, show z+u*(a+b)+ -u*b = z+u*a by ring] at h
    rw [rule z u hu,h,Bool.xor_comm (c (z+u*a)) (c (z+u*b))]
  by_cases sum : a+b = 0
  · apply constant_of_period (a := 3*a) (mul_ne_zero (by norm_num) ha) _ x y
    intro z u hu
    have f := rule (z+u*a) u hu
    have g := rule (z+u*a+u*a) u hu
    have sb : b = -a := by linear_combination sum
    rw [sb, show z+u*a+u*(-a) = z by ring] at f
    rw [sb, show z+u*a+u*a+u*(-a) = z+u*a by ring,
      show z+u*a+u*a+u*a = z+u*(3*a) by ring] at g
    revert f g
    generalize c (z+u*a) = i, c (z+u*a+u*a) = j, c z = k, c (z+u*(3*a)) = l
    cases i <;> cases j <;> cases k <;> cases l <;> cases t <;> decide
  · exact constant_of_period sum diagonal x y

private theorem constant_of_closed {c : ℂ → Bool} (t : Bool) {a : ℂ} (ha : a ≠ 0)
    (rule : ∀ x u : ℂ, ‖u‖ = 1 → c x = t → c (x+u*a) = t) (x y : ℂ) : c x = c y := by
  by_cases h : ∃ p, c p = t
  · obtain ⟨p,hp⟩ := h
    exact (spread ha rule hp x).trans (spread ha rule hp y).symm
  · have hx : c x ≠ t := fun eq => h ⟨x,eq⟩
    have hy : c y ≠ t := fun eq => h ⟨y,eq⟩
    revert hx hy
    generalize c x = i, c y = j
    cases i <;> cases j <;> cases t <;> decide

private theorem sixty : ∃ r : ℂ, ‖r‖ = 1 ∧ ‖r-1‖ = 1 ∧ 1-2*r ≠ 0 := by
  let r : ℂ := ⟨1/2,Real.sqrt 3/2⟩
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨r,?_,?_,?_⟩
  · have e := Complex.sq_norm_sub_sq_re r
    change ‖r‖^2 - (1/2:ℝ)^2 = (Real.sqrt 3/2)^2 at e
    nlinarith [norm_nonneg r]
  · have e := Complex.sq_norm_sub_sq_re (r-1)
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at e
    change ‖r-1‖^2 - (1/2-1:ℝ)^2 = (Real.sqrt 3/2)^2 at e
    nlinarith [norm_nonneg (r-1)]
  · intro h
    have h' := congrArg Complex.im h
    simp [r,Complex.mul_im] at h'

private theorem exceptional {c : ℂ → Bool} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (t i j : Bool)
    (rule : ∀ x u : ℂ, ‖u‖ = 1 → (c x = t ↔ c (x+u*a) = i ∧ c (x+u*b) = j))
    (x y : ℂ) : c x = c y := by
  by_cases it : i = t
  · exact constant_of_closed t ha (fun z u hu h => ((rule z u hu).mp h).1.trans it) x y
  by_cases jt : j = t
  · exact constant_of_closed t hb (fun z u hu h => ((rule z u hu).mp h).2.trans jt) x y
  have bit (v k t : Bool) (h : k ≠ t) : v = k ↔ v ≠ t := by
    cases v <;> cases k <;> cases t <;> simp_all
  let P (z : ℂ) := c z = t
  have nor (z u : ℂ) (hu : ‖u‖ = 1) : P z ↔ ¬ P (z+u*a) ∧ ¬ P (z+u*b) :=
    (rule z u hu).trans (and_congr (bit _ _ _ it) (bit _ _ _ jt))
  obtain ⟨r,hr,hr',ne⟩ := sixty
  have tri (z u : ℂ) (hu : ‖u‖ = 1) : P (z+(u*r)*a) ↔ ¬ P z ∧ ¬ P (z+u*a) := by
    have h := nor z u hu
    have rot := nor z (u*r) (by rw [norm_mul,hu,hr,one_mul])
    have un : ‖u*(r-1)‖ = 1 := by rw [norm_mul,hu,hr',one_mul]
    have left := nor (z+u*a) (u*(r-1)) un
    have right := nor (z+u*b) (u*(r-1)) un
    rw [show z+u*a+u*(r-1)*a = z+u*r*a by ring] at left
    rw [show z+u*b+u*(r-1)*b = z+u*r*b by ring] at right
    tauto
  apply constant_of_closed t (mul_ne_zero ne ha) _ x y
  intro z u hu hz
  let w := z - u*r*a
  have h₁ := tri w u hu
  have h₂ := tri (w+u*a) (-u) (by simpa using hu)
  rw [show w+u*r*a = z by dsimp [w]; ring] at h₁
  rw [show w+u*a+-u*a = w by ring, show w+u*a+-u*r*a = z+u*((1-2*r)*a) by dsimp [w]; ring] at h₂
  exact h₂.mpr (h₁.mp hz).symm

private theorem classify (F : Bool → Bool → Bool) :
    (∃ g : Bool → Bool, ∀ i j, F i j = g i) ∨
    (∃ g : Bool → Bool, ∀ i j, F i j = g j) ∨
    (∃ t : Bool, ∀ i j, F i j = ((i ^^ j) ^^ t)) ∨
    (∃ t i j : Bool, ∀ p q, F p q = t ↔ p = i ∧ q = j) := by
  decide +revert

/-- No genuinely two-colored complex plane has a rigid-motion recovery rule
with two satellites at specified nonzero displacements. -/
theorem two_input_constant {c : ℂ → Bool} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (F : Bool → Bool → Bool)
    (rule : ∀ z u : ℂ, ‖u‖ = 1 → c z = F (c (z+u*a)) (c (z+u*b)))
    (x y : ℂ) : c x = c y := by
  rcases classify F with ⟨g,h⟩ | ⟨g,h⟩ | ⟨t,h⟩ | ⟨t,i,j,h⟩
  · exact unary ha g (fun z u hu => (rule z u hu).trans (h _ _)) x y
  · exact unary hb g (fun z u hu => (rule z u hu).trans (h _ _)) x y
  · exact parity ha t (fun z u hu => (rule z u hu).trans (h _ _)) x y
  · exact exceptional ha hb t i j (fun z u hu => by rw [rule z u hu]; exact h _ _) x y


open OMA.S_mo_338437

-- Plane coordinates and rigid copies follow Dmitry Golubev's proof of R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21653f2f1590315550ff67fe0644a255996734e4/proofs/mo-338437.R1.H1.lean#L779-L800
private def C : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

private def category_rot (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ᵢ ℂ := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  refine ⟨⟨(u * ·),(u⁻¹ * ·),?_,?_⟩,?_⟩
  · intro z; simp [hn]
  · intro z; simp [hn]
  · apply Isometry.of_dist_eq
    intro a b
    change dist (u*a) (u*b) = dist a b
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,hu,one_mul]

private def category_copy (s : Plane) (x u : ℂ) (hu : ‖u‖ = 1) : Plane ≃ᵢ Plane :=
  (C.symm.toIsometryEquiv.trans (IsometryEquiv.addRight (-C.symm s))).trans
    ((category_rot u hu).trans ((IsometryEquiv.addRight x).trans C.toIsometryEquiv))

private theorem category_copy_eval (s p : Plane) (x u : ℂ) (hu : ‖u‖ = 1) :
    category_copy s x u hu p = C (x + u * (C.symm p - C.symm s)) := by
  change C (u * (C.symm p + -C.symm s) + x) = _
  rw [sub_eq_add_neg,add_comm x]

private theorem triples (s p q : Plane) (hp : p ≠ s) (hq : q ≠ s)
    (A : Set Plane) (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    ∃ e f : Plane ≃ᵢ Plane, (e s ∈ A ↔ f s ∉ A) ∧
      (e p ∈ A ↔ f p ∈ A) ∧ (e q ∈ A ↔ f q ∈ A) := by
  classical
  by_contra no
  let col (v : Plane) := decide (v ∈ A)
  let F (i j : Bool) := decide (∃ e : Plane ≃ᵢ Plane, col (e p) = i ∧ col (e q) = j ∧ e s ∈ A)
  have predicts (e : Plane ≃ᵢ Plane) : col (e s) = F (col (e p)) (col (e q)) := by
    simp only [col, F, decide_eq_decide]
    constructor
    · intro h
      exact ⟨e,Iff.rfl,Iff.rfl,h⟩
    · rintro ⟨g,pg,qg,sg⟩
      by_contra se
      exact no ⟨g,e,iff_of_true sg se,pg,qg⟩
  let c (z : ℂ) := col (C z)
  let a := C.symm p - C.symm s
  let b := C.symm q - C.symm s
  have an : a ≠ 0 := fun h => hp (C.symm.injective (sub_eq_zero.mp h))
  have bn : b ≠ 0 := fun h => hq (C.symm.injective (sub_eq_zero.mp h))
  have rule (z u : ℂ) (hu : ‖u‖ = 1) : c z = F (c (z+u*a)) (c (z+u*b)) := by
    simpa only [category_copy_eval, sub_self, mul_zero, add_zero, c, a, b] using predicts (category_copy s z u hu)
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have same := two_input_constant an bn F rule (C.symm x) (C.symm y)
  simpa [c,col,hx,show y ∉ A from hy] using same

end
end PlanarRecovery

theorem OMA.solution : OMA.R_mo_338437_R2.H1 := PlanarRecovery.triples
