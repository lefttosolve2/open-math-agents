import OMAStatements.S_arxiv_2603_22694

-- Credit: @pmaster, with OpenAI GPT-6.2 Astra (Ultra) in Codex.

/-!
# Acyclicity of the presented associative Drinfeld–Kohno 2-algebra

An adjacent pair of edge generators is out of order when its upper endpoints
increase. Replacing such a pair produces shorter terms in the shortlex order
with reversed upper endpoints, together with a triangle label. The function
on words constructed below accumulates those labels in the quotient by N.

Disjoint replacements commute by the Peiffer relation. For overlapping
replacements, the three upper endpoints increase and there are at most six
vertices. The local calculations below check the six four-vertex, twenty
five-vertex and fifteen six-vertex order types against the given relations.
Each calculation expands the two paths on smaller words. The resulting signed
combination of relation (1.15) or (1.17) identifies their labels.

The word function extends linearly to the free edge algebra. It sends the
boundary of a contextual triangle to the class of that triangle and vanishes
on the ideal J. This proves injectivity for the quotient presentation in
Cameron Kemp, Conjecture 1.6. The registered Lean presentation is by @myonlinecode1988.
-/

open OMA.S_arxiv_2603_22694

namespace Kemp

variable {n : ℕ}

theorem bdry_incl (p : FA n) : bdry n (incl n p) = p := by
  have he : (bdry n).comp (incl n) = AlgHom.id ℂ (FA n) := by
    apply FreeAlgebra.hom_ext
    funext g
    simp [incl, bdry, bdryGen]
  exact DFunLike.congr_fun he p

theorem ctx_mem_N (p q : FA n) {y : F n} (hy : y ∈ NGen n) :
    incl n p * y * incl n q ∈ N n :=
  Submodule.subset_span ⟨p, q, y, hy, rfl⟩

theorem gen_mem_M (v : Gen3 n ⊕ Gen3 n) :
    FreeAlgebra.ι ℂ (Sum.inr v : Letter n) ∈ M1 n := by
  apply Submodule.subset_span
  exact ⟨1, 1, v, by simp⟩

theorem ctx_mem_M (p q : FA n) {x : F n} (hx : x ∈ M1 n) :
    incl n p * x * incl n q ∈ M1 n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, v, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨p * a, b * q, v, by simp only [map_mul, mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul, mul_add] using (M1 n).add_mem hx hy
  | smul c x _ hx => simpa [mul_smul_comm, smul_mul_assoc] using (M1 n).smul_mem c hx

theorem left_mem_M (i j k : Fin (n+1)) : lF i j k ∈ M1 n := by
  unfold lF
  split
  · exact gen_mem_M _
  · exact (M1 n).zero_mem

theorem right_mem_M (i j k : Fin (n+1)) : rF i j k ∈ M1 n := by
  unfold rF
  split
  · exact gen_mem_M _
  · exact (M1 n).zero_mem

theorem comm_mem_M (a : FA n) {x : F n} (hx : x ∈ M1 n) :
    comm (incl n a) x ∈ M1 n := by
  exact (M1 n).sub_mem (by simpa using ctx_mem_M a 1 hx)
    (by simpa using ctx_mem_M 1 a hx)

theorem RB_mem_M {x : F n} (hx : x ∈ RB n) : x ∈ M1 n := by
  rcases hx with ⟨i,j,k,l,_,_,_,h⟩ | ⟨i,j,k,l,m,_,_,_,_,_,_,_,_,_,h⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [aF, ← map_add] <;>
      repeat' first | apply comm_mem_M | apply Submodule.sub_mem | apply Submodule.add_mem |
                      apply left_mem_M | apply right_mem_M
  · rcases h with rfl | rfl <;>
      apply comm_mem_M <;> first | apply left_mem_M | apply right_mem_M

abbrev Q (n : ℕ) := (F n) ⧸ (N n)
noncomputable abbrev proj (n : ℕ) := (N n).mkQ

/-- Those cells on which a prospective homotopy recovers every contextual copy. -/
def good (h : FA n →ₗ[ℂ] Q n) : Submodule ℂ (F n) where
  carrier := {x | ∀ p q : FA n, h (p * bdry n x * q) = proj n (incl n p * x * incl n q)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy p q
    simp only [map_add, mul_add, add_mul, hx p q, hy p q]
  smul_mem' := by
    intro c x hx p q
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx p q]

theorem good_ctx (h : FA n →ₗ[ℂ] Q n) {x : F n} (hx : x ∈ good h) (a b : FA n) :
    incl n a * x * incl n b ∈ good h := by
  intro p q
  simpa only [map_mul, bdry_incl, mul_assoc] using hx (p*a) (b*q)

theorem concludes (h : FA n →ₗ[ℂ] Q n)
    (htri : ∀ v : Gen3 n ⊕ Gen3 n, FreeAlgebra.ι ℂ (.inr v : Letter n) ∈ good h)
    (hdis : ∀ p q : FA n, ∀ r ∈ RA n, h (p*r*q) = 0)
    (x : F n) (hx : x ∈ M1 n) (hd : bdry n x ∈ J n) : x ∈ N n := by
  have hall : M1 n ≤ good h := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,q,v,rfl⟩
    exact good_ctx h (htri v) p q
  have hJ : J n ≤ LinearMap.ker h := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,q,r,hr,rfl⟩
    rcases hr with hr | ⟨y, hy, rfl⟩
    · exact hdis p q r hr
    · change h (p * bdry n y * q) = 0
      rw [hall (RB_mem_M hy) p q]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (ctx_mem_N p q (Or.inl (Or.inr hy)))
  have eqn := hall hx 1 1
  have hz : h (bdry n x) = 0 := hJ hd
  apply (Submodule.Quotient.mk_eq_zero _).mp
  simpa [hz] using eqn.symm

abbrev E (n : ℕ) := Gen2 n
abbrev W (n : ℕ) := List (E n)
abbrev lo (x : E n) := x.val.1
abbrev hi (x : E n) := x.val.2
def edge (i j : Fin (n+1)) (h : i < j) : E n := ⟨(i,j),h⟩
def edgeRel (x y : E n) := n - (hi x).val < n - (hi y).val
def smaller := List.Shortlex (@edgeRel n)
theorem wf_smaller (n : ℕ) : WellFounded (@smaller n) :=
  List.Shortlex.wf (measure (fun x : E n => n - (hi x).val)).wf

theorem lowers {x y a b : E n} (p q : W n) (h : hi x < hi a) :
    smaller (p ++ a :: b :: q) (p ++ x :: y :: q) := by
  apply List.Shortlex.append_left
  apply List.Shortlex.of_lex (by simp)
  apply List.Lex.rel
  change n - (hi a).val < n - (hi x).val
  have ha := (hi a).isLt
  have hx : (hi x).val < (hi a).val := h
  omega

noncomputable def mon (p : W n) : FA n := (p.map (FreeAlgebra.ι ℂ)).prod

theorem mon_append (p q : W n) : mon (p ++ q) = mon p * mon q := by
  simp [mon]

def firstUpper (x y : E n) (h : hi x < hi y) : E n :=
  edge (lo x) (hi y) (x.property.trans h)

def secondUpper (x y : E n) (h : hi x < hi y) : E n :=
  edge (hi x) (hi y) h

def orient (x y : E n) : ℤ :=
  if lo y = lo x then 1 else if lo y = hi x then -1 else 0

noncomputable def cell (x y : E n) : F n :=
  if lo y = lo x then lF (lo x) (hi x) (hi y) + rF (lo x) (hi x) (hi y)
  else if lo y = hi x then -rF (lo x) (hi x) (hi y) else 0

def rhs {G : Type*} [AddCommGroup G] (x y : E n) (h : hi x < hi y)
    (f : E n → E n → G) : G :=
  f y x + orient x y • (f (firstUpper x y h) (secondUpper x y h) -
    f (secondUpper x y h) (firstUpper x y h))

structure Occ (w : W n) where
  pre : W n
  x : E n
  y : E n
  post : W n
  up : hi x < hi y
  eqn : w = pre ++ x :: y :: post

noncomputable def branch {w : W n} (o : Occ w) (f : W n → Q n) : Q n :=
  proj n (incl n (mon o.pre) * cell o.x o.y * incl n (mon o.post)) +
    rhs o.x o.y o.up (fun a b => f (o.pre ++ a :: b :: o.post))

theorem branch_congr {w : W n} (o : Occ w) {f g : W n → Q n}
    (h : ∀ v, smaller v w → f v = g v) : branch o f = branch o g := by
  rcases o with ⟨p,x,y,q,hu,rfl⟩
  simp only [branch, rhs]
  rw [h _ (lowers p q hu), h _ (lowers p q (a := firstUpper x y hu) hu),
    h _ (lowers p q (a := secondUpper x y hu) hu)]

/-- Agreement of critical branches gives a simultaneous solution of every permitted rewrite. -/
theorem integrate (diamond : ∀ (w : W n) (r s : Occ w) (g : W n → Q n),
    (∀ v, smaller v w → ∀ t : Occ v, g v = branch t g) → branch r g = branch s g) :
    ∃ f : W n → Q n, ∀ w (o : Occ w), f w = branch o f := by
  classical
  let step (w : W n) (rec : ∀ v, smaller v w → Q n) : Q n :=
    if hr : Nonempty (Occ w) then
      branch (Classical.choice hr) (fun v => if hv : smaller v w then rec v hv else 0)
    else 0
  let f : W n → Q n := (wf_smaller n).fix step
  refine ⟨f, fun w => (wf_smaller n).induction (C := fun v => ∀ o : Occ v, f v = branch o f) w ?_⟩
  intro w ih o
  have hocc : Nonempty (Occ w) := ⟨o⟩
  have hfix := (wf_smaller n).fix_eq step w
  change f w = step w (fun v _ => f v) at hfix
  rw [hfix]
  simp only [step, dif_pos hocc]
  calc
    _ = branch (Classical.choice hocc) f := branch_congr _ fun v hv => dif_pos hv
    _ = _ := diamond _ _ _ _ ih

noncomputable def L3 (c : F n →ₗ[ℂ] Q n) (f : E n → E n → E n → Q n)
    (x y z : E n) (h : hi x < hi y) : Q n :=
  c (cell x y * aF (lo z) (hi z)) + rhs x y h (fun a b => f a b z)

noncomputable def R3 (c : F n →ₗ[ℂ] Q n) (f : E n → E n → E n → Q n)
    (x y z : E n) (h : hi y < hi z) : Q n :=
  c (aF (lo x) (hi x) * cell y z) + rhs y z h (fun a b => f x a b)

def early (x y a b : E n) : Prop := hi x < hi a ∨ (a = x ∧ hi y < hi b)

def threeDiamond (x y z : E n) (hxy : hi x < hi y) (hyz : hi y < hi z) : Prop :=
  ∀ (c : F n →ₗ[ℂ] Q n) (f : E n → E n → E n → Q n),
    (∀ r ∈ RB n, c r = 0) →
    (∀ a b d (h : hi a < hi b), early x y a b → f a b d = L3 c f a b d h) →
    (∀ a b d (h : hi b < hi d), early x y a b → f a b d = R3 c f a b d h) →
    L3 c f x y z hxy = R3 c f x y z hyz

noncomputable def four1 (i j k l : Fin (n+1)) : F n :=
  comm (aF i l + aF j l + aF k l) (rF i j k) - comm (aF i j + aF i k) (lF j k l)
          + comm (aF j k) (lF i j l + lF i k l)
theorem four1_mem (i j k l : Fin (n+1)) (h : i < j) (h' : j < k) (h'' : k < l) : four1 i j k l ∈ RB n :=
  Or.inl ⟨i,j,k,l,h,h',h'',Or.inl rfl⟩

noncomputable def four2 (i j k l : Fin (n+1)) : F n :=
  comm (aF i j + aF i k + aF i l) (rF j k l) + comm (aF k l) (rF i j k + rF i j l)
          - comm (aF j k + aF j l) (rF i k l)
theorem four2_mem (i j k l : Fin (n+1)) (h : i < j) (h' : j < k) (h'' : k < l) : four2 i j k l ∈ RB n :=
  Or.inl ⟨i,j,k,l,h,h',h'',Or.inr (Or.inl rfl)⟩

noncomputable def four3 (i j k l : Fin (n+1)) : F n :=
  comm (aF i l + aF j l + aF k l) (lF i j k) + comm (aF i j) (lF i k l + lF j k l)
          - comm (aF i k + aF j k) (lF i j l)
theorem four3_mem (i j k l : Fin (n+1)) (h : i < j) (h' : j < k) (h'' : k < l) : four3 i j k l ∈ RB n :=
  Or.inl ⟨i,j,k,l,h,h',h'',Or.inr (Or.inr (Or.inl rfl))⟩

noncomputable def four4 (i j k l : Fin (n+1)) : F n :=
  comm (aF i j + aF i k + aF i l) (lF j k l) + comm (aF j k) (rF i j l + rF i k l)
          - comm (aF j l + aF k l) (rF i j k)
theorem four4_mem (i j k l : Fin (n+1)) (h : i < j) (h' : j < k) (h'' : k < l) : four4 i j k l ∈ RB n :=
  Or.inl ⟨i,j,k,l,h,h',h'',Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

noncomputable def four5 (i j k l : Fin (n+1)) : F n :=
  comm (aF i j) (rF i k l + rF j k l) - comm (aF k l) (lF i j k + lF i j l)
theorem four5_mem (i j k l : Fin (n+1)) (h : i < j) (h' : j < k) (h'' : k < l) : four5 i j k l ∈ RB n :=
  Or.inl ⟨i,j,k,l,h,h',h'',Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

noncomputable def four6 (i j k l : Fin (n+1)) : F n :=
  comm (aF i k) (rF i j l - lF j k l - rF j k l)
          + comm (aF j l) (lF i j k + rF i j k - lF i k l)
theorem four6_mem (i j k l : Fin (n+1)) (h : i < j) (h' : j < k) (h'' : k < l) : four6 i j k l ∈ RB n :=
  Or.inl ⟨i,j,k,l,h,h',h'',Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))⟩

theorem disjlF (i j k l m : Fin (n+1)) (a : i < j) (b : k < l) (d : l < m) (e : i ≠ k) (f : i ≠ l) (g : i ≠ m) (h : j ≠ k) (s : j ≠ l) (t : j ≠ m) : comm (aF i j) (lF k l m) ∈ RB n :=
  Or.inr ⟨i,j,k,l,m,a,b,d,e,f,g,h,s,t,Or.inl rfl⟩

theorem disjrF (i j k l m : Fin (n+1)) (a : i < j) (b : k < l) (d : l < m) (e : i ≠ k) (f : i ≠ l) (g : i ≠ m) (h : j ≠ k) (s : j ≠ l) (t : j ≠ m) : comm (aF i j) (rF k l m) ∈ RB n :=
  Or.inr ⟨i,j,k,l,m,a,b,d,e,f,g,h,s,t,Or.inr rfl⟩

/-- The first of the six overlap types using four vertices. -/
theorem shape4_0 (v0 v1 v2 v3 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) :
    threeDiamond (edge v0 v1 (by omega)) (edge v0 v2 (by omega)) (edge v0 v3 (by omega)) (by change v1 < v2; omega) (by change v2 < v3; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e02 := (edge v0 v2 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e01 e02 e03 _ _
  intro c f kill hl hr
  have step0 := hr e02 e01 e03 (by change v1 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step1 := hl e02 e03 e01 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step2 := hl e02 e03 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step3 := hr e03 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step4 := hl e02 e13 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step5 := hr e13 e02 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step6 := hr e02 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step7 := hl e02 e03 e12 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step8 := hr e12 e02 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step9 := hl e12 e03 e02 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step10 := hl e12 e03 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step11 := hr e03 e12 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step12 := hl e12 e23 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step13 := hr e23 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step14 := hl e01 e03 e02 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step15 := hr e03 e01 e02 (by change v1 < v2; omega) (Or.inl (by change v1 < v3; omega))
  have step16 := hl e01 e03 e23 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step17 := hr e03 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step18 := hl e01 e23 e03 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step19 := hr e23 e01 e03 (by change v1 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have hrel1 := kill _ (four1_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  have hrel2 := kill _ (four2_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  have hrel3 := kill _ (four3_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  have hrel5 := kill _ (four5_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  have hrel6 := kill _ (four6_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e02, e03, e12, e13, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne23, Ne.symm hne23, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11 step12 step13 step14 step15 step16 step17 step18 step19 hrel1 hrel2 hrel3 hrel5 hrel6 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19]
  linear_combination (norm := abel) - hrel1 + hrel2 - hrel3 - hrel5 + hrel6

theorem shape4_1 (v0 v1 v2 v3 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) :
    threeDiamond (edge v0 v1 (by omega)) (edge v0 v2 (by omega)) (edge v1 v3 (by omega)) (by change v1 < v2; omega) (by change v2 < v3; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e02 := (edge v0 v2 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e01 e02 e13 _ _
  intro c f kill hl hr
  have step0 := hr e02 e01 e13 (by change v1 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step1 := hl e02 e13 e01 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step2 := hl e02 e03 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step3 := hr e03 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step4 := hl e02 e13 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step5 := hr e13 e02 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step6 := hr e02 e12 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step7 := hl e02 e13 e12 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step8 := hl e02 e13 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step9 := hr e13 e02 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step10 := hl e02 e23 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step11 := hr e23 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step12 := hr e12 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step13 := hl e12 e13 e02 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step14 := hl e01 e13 e02 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step15 := hr e13 e01 e02 (by change v1 < v2; omega) (Or.inl (by change v1 < v3; omega))
  have hrel6 := kill _ (four6_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e02, e03, e12, e13, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne23, Ne.symm hne23, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11 step12 step13 step14 step15 hrel6 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15]
  linear_combination (norm := abel) - hrel6

theorem shape4_2 (v0 v1 v2 v3 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) :
    threeDiamond (edge v0 v1 (by omega)) (edge v0 v2 (by omega)) (edge v2 v3 (by omega)) (by change v1 < v2; omega) (by change v2 < v3; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e02 := (edge v0 v2 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e01 e02 e23 _ _
  intro c f kill hl hr
  have step0 := hr e02 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step1 := hl e02 e23 e01 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step2 := hr e02 e12 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step3 := hl e02 e23 e12 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step4 := hl e02 e13 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step5 := hr e13 e02 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step6 := hl e02 e23 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step7 := hr e23 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step8 := hr e12 e02 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step9 := hl e12 e23 e02 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step10 := hl e12 e03 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step11 := hr e03 e12 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step12 := hl e12 e23 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step13 := hr e23 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step14 := hl e01 e23 e02 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step15 := hr e23 e01 e02 (by change v1 < v2; omega) (Or.inl (by change v1 < v3; omega))
  have step16 := hl e01 e03 e23 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step17 := hr e03 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step18 := hl e01 e23 e03 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step19 := hr e23 e01 e03 (by change v1 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have hrel2 := kill _ (four2_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  have hrel5 := kill _ (four5_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e02, e03, e12, e13, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne23, Ne.symm hne23, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11 step12 step13 step14 step15 step16 step17 step18 step19 hrel2 hrel5 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19]
  linear_combination (norm := abel) - hrel2 + hrel5

theorem shape4_3 (v0 v1 v2 v3 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) :
    threeDiamond (edge v0 v1 (by omega)) (edge v1 v2 (by omega)) (edge v0 v3 (by omega)) (by change v1 < v2; omega) (by change v2 < v3; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e02 := (edge v0 v2 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e01 e12 e03 _ _
  intro c f kill hl hr
  have step0 := hr e12 e01 e03 (by change v1 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step1 := hl e12 e03 e01 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step2 := hl e12 e03 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step3 := hr e03 e12 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step4 := hl e12 e13 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step5 := hr e13 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step6 := hr e02 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step7 := hl e02 e03 e12 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step8 := hr e12 e02 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step9 := hl e12 e03 e02 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step10 := hl e12 e03 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step11 := hr e03 e12 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step12 := hl e12 e23 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step13 := hr e23 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step14 := hl e01 e03 e12 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step15 := hr e03 e01 e12 (by change v1 < v2; omega) (Or.inl (by change v1 < v3; omega))
  have hrel1 := kill _ (four1_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  have hrel4 := kill _ (four4_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e02, e03, e12, e13, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne23, Ne.symm hne23, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11 step12 step13 step14 step15 hrel1 hrel4 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15]
  linear_combination (norm := abel) hrel1 + hrel4

theorem shape4_4 (v0 v1 v2 v3 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) :
    threeDiamond (edge v0 v1 (by omega)) (edge v1 v2 (by omega)) (edge v1 v3 (by omega)) (by change v1 < v2; omega) (by change v2 < v3; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e02 := (edge v0 v2 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e01 e12 e13 _ _
  intro c f kill hl hr
  have step0 := hr e12 e01 e13 (by change v1 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step1 := hl e12 e13 e01 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step2 := hl e12 e03 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step3 := hr e03 e12 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step4 := hl e12 e13 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step5 := hr e13 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step6 := hr e02 e12 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step7 := hl e02 e13 e12 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step8 := hl e02 e13 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step9 := hr e13 e02 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step10 := hl e02 e23 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step11 := hr e23 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step12 := hr e12 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step13 := hl e12 e13 e02 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step14 := hl e01 e13 e12 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step15 := hr e13 e01 e12 (by change v1 < v2; omega) (Or.inl (by change v1 < v3; omega))
  have step16 := hl e01 e13 e23 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step17 := hr e13 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step18 := hl e01 e23 e13 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step19 := hr e23 e01 e13 (by change v1 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have hrel2 := kill _ (four2_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  have hrel4 := kill _ (four4_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e02, e03, e12, e13, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne23, Ne.symm hne23, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11 step12 step13 step14 step15 step16 step17 step18 step19 hrel2 hrel4 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19]
  linear_combination (norm := abel) - hrel2 - hrel4

theorem shape4_5 (v0 v1 v2 v3 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) :
    threeDiamond (edge v0 v1 (by omega)) (edge v1 v2 (by omega)) (edge v2 v3 (by omega)) (by change v1 < v2; omega) (by change v2 < v3; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e02 := (edge v0 v2 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e01 e12 e23 _ _
  intro c f kill hl hr
  have step0 := hr e12 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step1 := hl e12 e23 e01 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step2 := hr e02 e12 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step3 := hl e02 e23 e12 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step4 := hl e02 e13 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step5 := hr e13 e02 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step6 := hl e02 e23 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step7 := hr e23 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step8 := hr e12 e02 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step9 := hl e12 e23 e02 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step10 := hl e12 e03 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step11 := hr e03 e12 e23 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step12 := hl e12 e23 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v2; omega))
  have step13 := hr e23 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step14 := hl e01 e23 e12 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step15 := hr e23 e01 e12 (by change v1 < v2; omega) (Or.inl (by change v1 < v3; omega))
  have step16 := hl e01 e13 e23 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step17 := hr e13 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have step18 := hl e01 e23 e13 (by change v1 < v3; omega) (Or.inr ⟨rfl, by change v2 < v3; omega⟩)
  have step19 := hr e23 e01 e13 (by change v1 < v3; omega) (Or.inl (by change v1 < v3; omega))
  have hrel2 := kill _ (four2_mem v0 v1 v2 v3 (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e02, e03, e12, e13, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne23, Ne.symm hne23, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11 step12 step13 step14 step15 step16 step17 step18 step19 hrel2 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19]
  linear_combination (norm := abel) hrel2

theorem shape5_0 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v1 (by omega)) (edge v0 v2 (by omega)) (edge v3 v4 (by omega)) (by change v1 < v2; omega) (by change v2 < v4; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e02 := (edge v0 v2 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e01 e02 e34 _ _
  intro c f kill hl hr
  have step0 := hr e02 e01 e34 (by change v1 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step1 := hl e02 e34 e01 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step2 := hr e02 e12 e34 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step3 := hl e02 e34 e12 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step4 := hr e12 e02 e34 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step5 := hl e12 e34 e02 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step6 := hl e01 e34 e02 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v2 < v4; omega⟩)
  have step7 := hr e34 e01 e02 (by change v1 < v2; omega) (Or.inl (by change v1 < v4; omega))
  have hrel49 := kill _ (disjlF v3 v4 v0 v1 v2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel50 := kill _ (disjrF v3 v4 v0 v1 v2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e02, e12, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel49 hrel50 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel49 - hrel50

theorem shape5_1 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v1 (by omega)) (edge v0 v3 (by omega)) (edge v2 v4 (by omega)) (by change v1 < v3; omega) (by change v3 < v4; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e24 := (edge v2 v4 (by omega))
  change threeDiamond e01 e03 e24 _ _
  intro c f kill hl hr
  have step0 := hr e03 e01 e24 (by change v1 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step1 := hl e03 e24 e01 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step2 := hr e03 e13 e24 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step3 := hl e03 e24 e13 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step4 := hr e13 e03 e24 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step5 := hl e13 e24 e03 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step6 := hl e01 e24 e03 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e24 e01 e03 (by change v1 < v3; omega) (Or.inl (by change v1 < v4; omega))
  have hrel47 := kill _ (disjlF v2 v4 v0 v1 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel48 := kill _ (disjrF v2 v4 v0 v1 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e03, e13, e24, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel47 hrel48 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel47 - hrel48

theorem shape5_2 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v1 (by omega)) (edge v1 v2 (by omega)) (edge v3 v4 (by omega)) (by change v1 < v2; omega) (by change v2 < v4; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e02 := (edge v0 v2 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e01 e12 e34 _ _
  intro c f kill hl hr
  have step0 := hr e12 e01 e34 (by change v1 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step1 := hl e12 e34 e01 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step2 := hr e02 e12 e34 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step3 := hl e02 e34 e12 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step4 := hr e12 e02 e34 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step5 := hl e12 e34 e02 (by change v2 < v4; omega) (Or.inl (by change v1 < v2; omega))
  have step6 := hl e01 e34 e12 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v2 < v4; omega⟩)
  have step7 := hr e34 e01 e12 (by change v1 < v2; omega) (Or.inl (by change v1 < v4; omega))
  have hrel50 := kill _ (disjrF v3 v4 v0 v1 v2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e02, e12, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel50 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel50

theorem shape5_3 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v1 (by omega)) (edge v1 v3 (by omega)) (edge v2 v4 (by omega)) (by change v1 < v3; omega) (by change v3 < v4; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e24 := (edge v2 v4 (by omega))
  change threeDiamond e01 e13 e24 _ _
  intro c f kill hl hr
  have step0 := hr e13 e01 e24 (by change v1 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step1 := hl e13 e24 e01 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step2 := hr e03 e13 e24 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step3 := hl e03 e24 e13 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step4 := hr e13 e03 e24 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step5 := hl e13 e24 e03 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step6 := hl e01 e24 e13 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e24 e01 e13 (by change v1 < v3; omega) (Or.inl (by change v1 < v4; omega))
  have hrel48 := kill _ (disjrF v2 v4 v0 v1 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e03, e13, e24, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel48 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel48

theorem shape5_4 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v1 (by omega)) (edge v2 v3 (by omega)) (edge v0 v4 (by omega)) (by change v1 < v3; omega) (by change v3 < v4; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e04 := (edge v0 v4 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e01 e23 e04 _ _
  intro c f kill hl hr
  have step0 := hr e23 e01 e04 (by change v1 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step1 := hl e23 e04 e01 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step2 := hl e23 e04 e14 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step3 := hr e04 e23 e14 (by change v3 < v4; omega) (Or.inl (by change v1 < v4; omega))
  have step4 := hl e23 e14 e04 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step5 := hr e14 e23 e04 (by change v3 < v4; omega) (Or.inl (by change v1 < v4; omega))
  have step6 := hl e01 e04 e23 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e04 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v4; omega))
  have hrel45 := kill _ (disjlF v2 v3 v0 v1 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel46 := kill _ (disjrF v2 v3 v0 v1 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e04, e14, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel45 hrel46 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel45 + hrel46

theorem shape5_5 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v1 (by omega)) (edge v2 v3 (by omega)) (edge v1 v4 (by omega)) (by change v1 < v3; omega) (by change v3 < v4; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e04 := (edge v0 v4 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e01 e23 e14 _ _
  intro c f kill hl hr
  have step0 := hr e23 e01 e14 (by change v1 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step1 := hl e23 e14 e01 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step2 := hl e23 e04 e14 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step3 := hr e04 e23 e14 (by change v3 < v4; omega) (Or.inl (by change v1 < v4; omega))
  have step4 := hl e23 e14 e04 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step5 := hr e14 e23 e04 (by change v3 < v4; omega) (Or.inl (by change v1 < v4; omega))
  have step6 := hl e01 e14 e23 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e14 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v4; omega))
  have hrel46 := kill _ (disjrF v2 v3 v0 v1 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e04, e14, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel46 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel46

theorem shape5_6 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v1 (by omega)) (edge v2 v3 (by omega)) (edge v2 v4 (by omega)) (by change v1 < v3; omega) (by change v3 < v4; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e23 := (edge v2 v3 (by omega))
  let e24 := (edge v2 v4 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e01 e23 e24 _ _
  intro c f kill hl hr
  have step0 := hr e23 e01 e24 (by change v1 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step1 := hl e23 e24 e01 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step2 := hl e01 e24 e23 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step3 := hr e24 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v4; omega))
  have step4 := hl e01 e24 e34 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step5 := hr e24 e01 e34 (by change v1 < v4; omega) (Or.inl (by change v1 < v4; omega))
  have step6 := hl e01 e34 e24 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e34 e01 e24 (by change v1 < v4; omega) (Or.inl (by change v1 < v4; omega))
  have hrel31 := kill _ (disjlF v0 v1 v2 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel32 := kill _ (disjrF v0 v1 v2 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e23, e24, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel31 hrel32 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel31 - hrel32

theorem shape5_7 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v1 (by omega)) (edge v2 v3 (by omega)) (edge v3 v4 (by omega)) (by change v1 < v3; omega) (by change v3 < v4; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e23 := (edge v2 v3 (by omega))
  let e24 := (edge v2 v4 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e01 e23 e34 _ _
  intro c f kill hl hr
  have step0 := hr e23 e01 e34 (by change v1 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step1 := hl e23 e34 e01 (by change v3 < v4; omega) (Or.inl (by change v1 < v3; omega))
  have step2 := hl e01 e34 e23 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step3 := hr e34 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v4; omega))
  have step4 := hl e01 e24 e34 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step5 := hr e24 e01 e34 (by change v1 < v4; omega) (Or.inl (by change v1 < v4; omega))
  have step6 := hl e01 e34 e24 (by change v1 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e34 e01 e24 (by change v1 < v4; omega) (Or.inl (by change v1 < v4; omega))
  have hrel32 := kill _ (disjrF v0 v1 v2 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e23, e24, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel32 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel32

theorem shape5_8 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v2 (by omega)) (edge v0 v3 (by omega)) (edge v1 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e02 e03 e14 _ _
  intro c f kill hl hr
  have step0 := hr e03 e02 e14 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e03 e14 e02 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hr e03 e23 e14 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step3 := hl e03 e14 e23 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step4 := hr e23 e03 e14 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step5 := hl e23 e14 e03 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step6 := hl e02 e14 e03 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e14 e02 e03 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have hrel43 := kill _ (disjlF v1 v4 v0 v2 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel44 := kill _ (disjrF v1 v4 v0 v2 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e03, e14, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel43 hrel44 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel43 - hrel44

theorem shape5_9 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v2 (by omega)) (edge v1 v3 (by omega)) (edge v0 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e04 := (edge v0 v4 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e24 := (edge v2 v4 (by omega))
  change threeDiamond e02 e13 e04 _ _
  intro c f kill hl hr
  have step0 := hr e13 e02 e04 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e13 e04 e02 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e13 e04 e24 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step3 := hr e04 e13 e24 (by change v3 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step4 := hl e13 e24 e04 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step5 := hr e24 e13 e04 (by change v3 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step6 := hl e02 e04 e13 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e04 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have hrel41 := kill _ (disjlF v1 v3 v0 v2 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel42 := kill _ (disjrF v1 v3 v0 v2 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e04, e13, e24, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel41 hrel42 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel41 + hrel42

theorem shape5_10 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v2 (by omega)) (edge v1 v3 (by omega)) (edge v1 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e02 e13 e14 _ _
  intro c f kill hl hr
  have step0 := hr e13 e02 e14 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e13 e14 e02 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e02 e14 e13 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step3 := hr e14 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have step4 := hl e02 e14 e34 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step5 := hr e14 e02 e34 (by change v2 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step6 := hl e02 e34 e14 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e34 e02 e14 (by change v2 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have hrel33 := kill _ (disjlF v0 v2 v1 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel34 := kill _ (disjrF v0 v2 v1 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e13, e14, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel33 hrel34 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel33 - hrel34

theorem shape5_11 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v2 (by omega)) (edge v1 v3 (by omega)) (edge v2 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e04 := (edge v0 v4 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e24 := (edge v2 v4 (by omega))
  change threeDiamond e02 e13 e24 _ _
  intro c f kill hl hr
  have step0 := hr e13 e02 e24 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e13 e24 e02 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e13 e04 e24 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step3 := hr e04 e13 e24 (by change v3 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step4 := hl e13 e24 e04 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step5 := hr e24 e13 e04 (by change v3 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step6 := hl e02 e24 e13 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e24 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have hrel42 := kill _ (disjrF v1 v3 v0 v2 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e04, e13, e24, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel42 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel42

theorem shape5_12 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v2 (by omega)) (edge v1 v3 (by omega)) (edge v3 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e02 e13 e34 _ _
  intro c f kill hl hr
  have step0 := hr e13 e02 e34 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e13 e34 e02 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e02 e34 e13 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step3 := hr e34 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have step4 := hl e02 e14 e34 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step5 := hr e14 e02 e34 (by change v2 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step6 := hl e02 e34 e14 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e34 e02 e14 (by change v2 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have hrel34 := kill _ (disjrF v0 v2 v1 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e13, e14, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel34 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel34

theorem shape5_13 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v0 v2 (by omega)) (edge v2 v3 (by omega)) (edge v1 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e03 := (edge v0 v3 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e02 e23 e14 _ _
  intro c f kill hl hr
  have step0 := hr e23 e02 e14 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e23 e14 e02 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hr e03 e23 e14 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step3 := hl e03 e14 e23 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step4 := hr e23 e03 e14 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step5 := hl e23 e14 e03 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step6 := hl e02 e14 e23 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e14 e02 e23 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have hrel44 := kill _ (disjrF v1 v4 v0 v2 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e03, e14, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel44 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel44

theorem shape5_14 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v1 v2 (by omega)) (edge v0 v3 (by omega)) (edge v0 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e03 := (edge v0 v3 (by omega))
  let e04 := (edge v0 v4 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e12 e03 e04 _ _
  intro c f kill hl hr
  have step0 := hr e03 e12 e04 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e03 e04 e12 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e12 e04 e03 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step3 := hr e04 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have step4 := hl e12 e04 e34 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step5 := hr e04 e12 e34 (by change v2 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step6 := hl e12 e34 e04 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e34 e12 e04 (by change v2 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have hrel39 := kill _ (disjlF v1 v2 v0 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel40 := kill _ (disjrF v1 v2 v0 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e03, e04, e12, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel39 hrel40 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel39 - hrel40

theorem shape5_15 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v1 v2 (by omega)) (edge v0 v3 (by omega)) (edge v1 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e24 := (edge v2 v4 (by omega))
  change threeDiamond e12 e03 e14 _ _
  intro c f kill hl hr
  have step0 := hr e03 e12 e14 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e03 e14 e12 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e03 e14 e24 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step3 := hr e14 e03 e24 (by change v3 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step4 := hl e03 e24 e14 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step5 := hr e24 e03 e14 (by change v3 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step6 := hl e12 e14 e03 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e14 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have hrel35 := kill _ (disjlF v0 v3 v1 v2 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel36 := kill _ (disjrF v0 v3 v1 v2 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e03, e12, e14, e24, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel35 hrel36 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel35 + hrel36

theorem shape5_16 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v1 v2 (by omega)) (edge v0 v3 (by omega)) (edge v2 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e24 := (edge v2 v4 (by omega))
  change threeDiamond e12 e03 e24 _ _
  intro c f kill hl hr
  have step0 := hr e03 e12 e24 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e03 e24 e12 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e03 e14 e24 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step3 := hr e14 e03 e24 (by change v3 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step4 := hl e03 e24 e14 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step5 := hr e24 e03 e14 (by change v3 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step6 := hl e12 e24 e03 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e24 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have hrel36 := kill _ (disjrF v0 v3 v1 v2 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e03, e12, e14, e24, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel36 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel36

theorem shape5_17 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v1 v2 (by omega)) (edge v0 v3 (by omega)) (edge v3 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e03 := (edge v0 v3 (by omega))
  let e04 := (edge v0 v4 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e12 e03 e34 _ _
  intro c f kill hl hr
  have step0 := hr e03 e12 e34 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e03 e34 e12 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e12 e34 e03 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step3 := hr e34 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have step4 := hl e12 e04 e34 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step5 := hr e04 e12 e34 (by change v2 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have step6 := hl e12 e34 e04 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e34 e12 e04 (by change v2 < v4; omega) (Or.inl (by change v2 < v4; omega))
  have hrel40 := kill _ (disjrF v1 v2 v0 v3 v4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e03, e04, e12, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel40 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel40

theorem shape5_18 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v1 v2 (by omega)) (edge v1 v3 (by omega)) (edge v0 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e04 := (edge v0 v4 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e12 e13 e04 _ _
  intro c f kill hl hr
  have step0 := hr e13 e12 e04 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e13 e04 e12 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hr e13 e23 e04 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step3 := hl e13 e04 e23 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step4 := hr e23 e13 e04 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step5 := hl e23 e04 e13 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step6 := hl e12 e04 e13 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e04 e12 e13 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have hrel37 := kill _ (disjlF v0 v4 v1 v2 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrel38 := kill _ (disjrF v0 v4 v1 v2 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e04, e12, e13, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel37 hrel38 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) - hrel37 - hrel38

theorem shape5_19 (v0 v1 v2 v3 v4 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) :
    threeDiamond (edge v1 v2 (by omega)) (edge v2 v3 (by omega)) (edge v0 v4 (by omega)) (by change v2 < v3; omega) (by change v3 < v4; omega) := by
  let e04 := (edge v0 v4 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e12 e23 e04 _ _
  intro c f kill hl hr
  have step0 := hr e23 e12 e04 (by change v2 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e23 e04 e12 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hr e13 e23 e04 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step3 := hl e13 e04 e23 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step4 := hr e23 e13 e04 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step5 := hl e23 e04 e13 (by change v3 < v4; omega) (Or.inl (by change v2 < v3; omega))
  have step6 := hl e12 e04 e23 (by change v2 < v4; omega) (Or.inr ⟨rfl, by change v3 < v4; omega⟩)
  have step7 := hr e04 e12 e23 (by change v2 < v3; omega) (Or.inl (by change v2 < v4; omega))
  have hrel38 := kill _ (disjrF v0 v4 v1 v2 v3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e04, e12, e13, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne34, Ne.symm hne34, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3 step4 step5 step6 step7 hrel38 ⊢
  all_goals simp only [step0, step1, step2, step3, step4, step5, step6, step7]
  linear_combination (norm := abel) hrel38

theorem shape6_0 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v0 v1 (by omega)) (edge v2 v3 (by omega)) (edge v4 v5 (by omega)) (by change v1 < v3; omega) (by change v3 < v5; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e23 := (edge v2 v3 (by omega))
  let e45 := (edge v4 v5 (by omega))
  change threeDiamond e01 e23 e45 _ _
  intro c f kill hl hr
  have step0 := hr e23 e01 e45 (by change v1 < v5; omega) (Or.inl (by change v1 < v3; omega))
  have step1 := hl e23 e45 e01 (by change v3 < v5; omega) (Or.inl (by change v1 < v3; omega))
  have step2 := hl e01 e45 e23 (by change v1 < v5; omega) (Or.inr ⟨rfl, by change v3 < v5; omega⟩)
  have step3 := hr e45 e01 e23 (by change v1 < v3; omega) (Or.inl (by change v1 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e23, e45, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_1 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v0 v1 (by omega)) (edge v2 v4 (by omega)) (edge v3 v5 (by omega)) (by change v1 < v4; omega) (by change v4 < v5; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e24 := (edge v2 v4 (by omega))
  let e35 := (edge v3 v5 (by omega))
  change threeDiamond e01 e24 e35 _ _
  intro c f kill hl hr
  have step0 := hr e24 e01 e35 (by change v1 < v5; omega) (Or.inl (by change v1 < v4; omega))
  have step1 := hl e24 e35 e01 (by change v4 < v5; omega) (Or.inl (by change v1 < v4; omega))
  have step2 := hl e01 e35 e24 (by change v1 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e35 e01 e24 (by change v1 < v4; omega) (Or.inl (by change v1 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e24, e35, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_2 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v0 v1 (by omega)) (edge v3 v4 (by omega)) (edge v2 v5 (by omega)) (by change v1 < v4; omega) (by change v4 < v5; omega) := by
  let e01 := (edge v0 v1 (by omega))
  let e25 := (edge v2 v5 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e01 e34 e25 _ _
  intro c f kill hl hr
  have step0 := hr e34 e01 e25 (by change v1 < v5; omega) (Or.inl (by change v1 < v4; omega))
  have step1 := hl e34 e25 e01 (by change v4 < v5; omega) (Or.inl (by change v1 < v4; omega))
  have step2 := hl e01 e25 e34 (by change v1 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e25 e01 e34 (by change v1 < v4; omega) (Or.inl (by change v1 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e01, e25, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_3 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v0 v2 (by omega)) (edge v1 v3 (by omega)) (edge v4 v5 (by omega)) (by change v2 < v3; omega) (by change v3 < v5; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e45 := (edge v4 v5 (by omega))
  change threeDiamond e02 e13 e45 _ _
  intro c f kill hl hr
  have step0 := hr e13 e02 e45 (by change v2 < v5; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e13 e45 e02 (by change v3 < v5; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e02 e45 e13 (by change v2 < v5; omega) (Or.inr ⟨rfl, by change v3 < v5; omega⟩)
  have step3 := hr e45 e02 e13 (by change v2 < v3; omega) (Or.inl (by change v2 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e13, e45, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_4 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v0 v2 (by omega)) (edge v1 v4 (by omega)) (edge v3 v5 (by omega)) (by change v2 < v4; omega) (by change v4 < v5; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e35 := (edge v3 v5 (by omega))
  change threeDiamond e02 e14 e35 _ _
  intro c f kill hl hr
  have step0 := hr e14 e02 e35 (by change v2 < v5; omega) (Or.inl (by change v2 < v4; omega))
  have step1 := hl e14 e35 e02 (by change v4 < v5; omega) (Or.inl (by change v2 < v4; omega))
  have step2 := hl e02 e35 e14 (by change v2 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e35 e02 e14 (by change v2 < v4; omega) (Or.inl (by change v2 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e14, e35, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_5 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v0 v2 (by omega)) (edge v3 v4 (by omega)) (edge v1 v5 (by omega)) (by change v2 < v4; omega) (by change v4 < v5; omega) := by
  let e02 := (edge v0 v2 (by omega))
  let e15 := (edge v1 v5 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e02 e34 e15 _ _
  intro c f kill hl hr
  have step0 := hr e34 e02 e15 (by change v2 < v5; omega) (Or.inl (by change v2 < v4; omega))
  have step1 := hl e34 e15 e02 (by change v4 < v5; omega) (Or.inl (by change v2 < v4; omega))
  have step2 := hl e02 e15 e34 (by change v2 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e15 e02 e34 (by change v2 < v4; omega) (Or.inl (by change v2 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e02, e15, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_6 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v0 v3 (by omega)) (edge v1 v4 (by omega)) (edge v2 v5 (by omega)) (by change v3 < v4; omega) (by change v4 < v5; omega) := by
  let e03 := (edge v0 v3 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e25 := (edge v2 v5 (by omega))
  change threeDiamond e03 e14 e25 _ _
  intro c f kill hl hr
  have step0 := hr e14 e03 e25 (by change v3 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step1 := hl e14 e25 e03 (by change v4 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step2 := hl e03 e25 e14 (by change v3 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e25 e03 e14 (by change v3 < v4; omega) (Or.inl (by change v3 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e03, e14, e25, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_7 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v0 v3 (by omega)) (edge v2 v4 (by omega)) (edge v1 v5 (by omega)) (by change v3 < v4; omega) (by change v4 < v5; omega) := by
  let e03 := (edge v0 v3 (by omega))
  let e15 := (edge v1 v5 (by omega))
  let e24 := (edge v2 v4 (by omega))
  change threeDiamond e03 e24 e15 _ _
  intro c f kill hl hr
  have step0 := hr e24 e03 e15 (by change v3 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step1 := hl e24 e15 e03 (by change v4 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step2 := hl e03 e15 e24 (by change v3 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e15 e03 e24 (by change v3 < v4; omega) (Or.inl (by change v3 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e03, e15, e24, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_8 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v1 v2 (by omega)) (edge v0 v3 (by omega)) (edge v4 v5 (by omega)) (by change v2 < v3; omega) (by change v3 < v5; omega) := by
  let e03 := (edge v0 v3 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e45 := (edge v4 v5 (by omega))
  change threeDiamond e12 e03 e45 _ _
  intro c f kill hl hr
  have step0 := hr e03 e12 e45 (by change v2 < v5; omega) (Or.inl (by change v2 < v3; omega))
  have step1 := hl e03 e45 e12 (by change v3 < v5; omega) (Or.inl (by change v2 < v3; omega))
  have step2 := hl e12 e45 e03 (by change v2 < v5; omega) (Or.inr ⟨rfl, by change v3 < v5; omega⟩)
  have step3 := hr e45 e12 e03 (by change v2 < v3; omega) (Or.inl (by change v2 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e03, e12, e45, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_9 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v1 v2 (by omega)) (edge v0 v4 (by omega)) (edge v3 v5 (by omega)) (by change v2 < v4; omega) (by change v4 < v5; omega) := by
  let e04 := (edge v0 v4 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e35 := (edge v3 v5 (by omega))
  change threeDiamond e12 e04 e35 _ _
  intro c f kill hl hr
  have step0 := hr e04 e12 e35 (by change v2 < v5; omega) (Or.inl (by change v2 < v4; omega))
  have step1 := hl e04 e35 e12 (by change v4 < v5; omega) (Or.inl (by change v2 < v4; omega))
  have step2 := hl e12 e35 e04 (by change v2 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e35 e12 e04 (by change v2 < v4; omega) (Or.inl (by change v2 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e04, e12, e35, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_10 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v1 v2 (by omega)) (edge v3 v4 (by omega)) (edge v0 v5 (by omega)) (by change v2 < v4; omega) (by change v4 < v5; omega) := by
  let e05 := (edge v0 v5 (by omega))
  let e12 := (edge v1 v2 (by omega))
  let e34 := (edge v3 v4 (by omega))
  change threeDiamond e12 e34 e05 _ _
  intro c f kill hl hr
  have step0 := hr e34 e12 e05 (by change v2 < v5; omega) (Or.inl (by change v2 < v4; omega))
  have step1 := hl e34 e05 e12 (by change v4 < v5; omega) (Or.inl (by change v2 < v4; omega))
  have step2 := hl e12 e05 e34 (by change v2 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e05 e12 e34 (by change v2 < v4; omega) (Or.inl (by change v2 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e05, e12, e34, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_11 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v1 v3 (by omega)) (edge v0 v4 (by omega)) (edge v2 v5 (by omega)) (by change v3 < v4; omega) (by change v4 < v5; omega) := by
  let e04 := (edge v0 v4 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e25 := (edge v2 v5 (by omega))
  change threeDiamond e13 e04 e25 _ _
  intro c f kill hl hr
  have step0 := hr e04 e13 e25 (by change v3 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step1 := hl e04 e25 e13 (by change v4 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step2 := hl e13 e25 e04 (by change v3 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e25 e13 e04 (by change v3 < v4; omega) (Or.inl (by change v3 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e04, e13, e25, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_12 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v1 v3 (by omega)) (edge v2 v4 (by omega)) (edge v0 v5 (by omega)) (by change v3 < v4; omega) (by change v4 < v5; omega) := by
  let e05 := (edge v0 v5 (by omega))
  let e13 := (edge v1 v3 (by omega))
  let e24 := (edge v2 v4 (by omega))
  change threeDiamond e13 e24 e05 _ _
  intro c f kill hl hr
  have step0 := hr e24 e13 e05 (by change v3 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step1 := hl e24 e05 e13 (by change v4 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step2 := hl e13 e05 e24 (by change v3 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e05 e13 e24 (by change v3 < v4; omega) (Or.inl (by change v3 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e05, e13, e24, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_13 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v2 v3 (by omega)) (edge v0 v4 (by omega)) (edge v1 v5 (by omega)) (by change v3 < v4; omega) (by change v4 < v5; omega) := by
  let e04 := (edge v0 v4 (by omega))
  let e15 := (edge v1 v5 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e23 e04 e15 _ _
  intro c f kill hl hr
  have step0 := hr e04 e23 e15 (by change v3 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step1 := hl e04 e15 e23 (by change v4 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step2 := hl e23 e15 e04 (by change v3 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e15 e23 e04 (by change v3 < v4; omega) (Or.inl (by change v3 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e04, e15, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

theorem shape6_14 (v0 v1 v2 v3 v4 v5 : Fin (n+1)) (h0 : v0 < v1) (h1 : v1 < v2) (h2 : v2 < v3) (h3 : v3 < v4) (h4 : v4 < v5) :
    threeDiamond (edge v2 v3 (by omega)) (edge v1 v4 (by omega)) (edge v0 v5 (by omega)) (by change v3 < v4; omega) (by change v4 < v5; omega) := by
  let e05 := (edge v0 v5 (by omega))
  let e14 := (edge v1 v4 (by omega))
  let e23 := (edge v2 v3 (by omega))
  change threeDiamond e23 e14 e05 _ _
  intro c f kill hl hr
  have step0 := hr e14 e23 e05 (by change v3 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step1 := hl e14 e05 e23 (by change v4 < v5; omega) (Or.inl (by change v3 < v4; omega))
  have step2 := hl e23 e05 e14 (by change v3 < v5; omega) (Or.inr ⟨rfl, by change v4 < v5; omega⟩)
  have step3 := hr e05 e23 e14 (by change v3 < v4; omega) (Or.inl (by change v3 < v5; omega))
  obtain ⟨hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45⟩ :
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    repeat' constructor <;> omega
  simp [L3, R3, rhs, cell, orient, firstUpper, secondUpper, e05, e14, e23, lo, hi, edge, hne01, Ne.symm hne01, hne02, Ne.symm hne02, hne03, Ne.symm hne03, hne04, Ne.symm hne04, hne05, Ne.symm hne05, hne12, Ne.symm hne12, hne13, Ne.symm hne13, hne14, Ne.symm hne14, hne15, Ne.symm hne15, hne23, Ne.symm hne23, hne24, Ne.symm hne24, hne25, Ne.symm hne25, hne34, Ne.symm hne34, hne35, Ne.symm hne35, hne45, Ne.symm hne45, four1, four2, four3, four4, four5, four6, OMA.S_arxiv_2603_22694.comm, mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, map_add, map_sub, map_neg, map_zero] at step0 step1 step2 step3  ⊢
  all_goals simp only [step0, step1, step2, step3]

/-- Classify three-edge overlaps by the weak order of their six endpoints. -/
theorem all_three (x y z : E n) (hxy : hi x < hi y) (hyz : hi y < hi z) : threeDiamond x y z hxy hyz := by
  rcases x with ⟨⟨a,b⟩,hab⟩
  rcases y with ⟨⟨c,d⟩,hcd⟩
  rcases z with ⟨⟨e,g⟩,heg⟩
  change b < d at hxy
  change d < g at hyz
  rcases lt_trichotomy b e with h1 | h1 | h1
  · rcases lt_trichotomy d e with h2 | h2 | h2
    · rcases lt_trichotomy a c with h3 | h3 | h3
      · rcases lt_trichotomy b c with h4 | h4 | h4
        · exact shape6_0 a b c d e g (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq0 : c = b := by omega
          subst c
          exact shape5_2 a b d e g (by omega) (by omega) (by omega) (by omega)
        · exact shape6_3 a c b d e g (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq0 : c = a := by omega
        subst c
        exact shape5_0 a b d e g (by omega) (by omega) (by omega) (by omega)
      · exact shape6_8 c a b d e g (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases lt_trichotomy a c with h3 | h3 | h3
      · rcases lt_trichotomy b c with h4 | h4 | h4
        · have eq0 : e = d := by omega
          subst e
          exact shape5_7 a b c d g (by omega) (by omega) (by omega) (by omega)
        · have eq0 : c = b := by omega
          subst c
          have eq1 : e = d := by omega
          subst e
          exact shape4_5 a b d g (by omega) (by omega) (by omega)
        · have eq0 : e = d := by omega
          subst e
          exact shape5_12 a c b d g (by omega) (by omega) (by omega) (by omega)
      · have eq0 : c = a := by omega
        subst c
        have eq1 : e = d := by omega
        subst e
        exact shape4_2 a b d g (by omega) (by omega) (by omega)
      · have eq0 : e = d := by omega
        subst e
        exact shape5_17 c a b d g (by omega) (by omega) (by omega) (by omega)
    · rcases lt_trichotomy b c with h3 | h3 | h3
      · rcases lt_trichotomy c e with h4 | h4 | h4
        · exact shape6_1 a b c e d g (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq0 : e = c := by omega
          subst e
          exact shape5_6 a b c d g (by omega) (by omega) (by omega) (by omega)
        · exact shape6_2 a b e c d g (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq0 : c = b := by omega
        subst c
        exact shape5_3 a b e d g (by omega) (by omega) (by omega) (by omega)
      · rcases lt_trichotomy a c with h4 | h4 | h4
        · exact shape6_4 a c b e d g (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq0 : c = a := by omega
          subst c
          exact shape5_1 a b e d g (by omega) (by omega) (by omega) (by omega)
        · exact shape6_9 c a b e d g (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases lt_trichotomy a c with h2 | h2 | h2
    · rcases lt_trichotomy b c with h3 | h3 | h3
      · have eq0 : e = b := by omega
        subst e
        exact shape5_5 a b c d g (by omega) (by omega) (by omega) (by omega)
      · have eq0 : c = b := by omega
        subst c
        have eq1 : e = b := by omega
        subst e
        exact shape4_4 a b d g (by omega) (by omega) (by omega)
      · have eq0 : e = b := by omega
        subst e
        exact shape5_11 a c b d g (by omega) (by omega) (by omega) (by omega)
    · have eq0 : c = a := by omega
      subst c
      have eq1 : e = b := by omega
      subst e
      exact shape4_1 a b d g (by omega) (by omega) (by omega)
    · have eq0 : e = b := by omega
      subst e
      exact shape5_16 c a b d g (by omega) (by omega) (by omega) (by omega)
  · rcases lt_trichotomy a e with h2 | h2 | h2
    · rcases lt_trichotomy c e with h3 | h3 | h3
      · rcases lt_trichotomy a c with h4 | h4 | h4
        · exact shape6_6 a c e b d g (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq0 : c = a := by omega
          subst c
          exact shape5_8 a e b d g (by omega) (by omega) (by omega) (by omega)
        · exact shape6_11 c a e b d g (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq0 : e = c := by omega
        subst e
        exact shape5_10 a c b d g (by omega) (by omega) (by omega) (by omega)
      · rcases lt_trichotomy b c with h4 | h4 | h4
        · exact shape6_5 a e b c d g (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq0 : c = b := by omega
          subst c
          exact shape5_13 a e b d g (by omega) (by omega) (by omega) (by omega)
        · exact shape6_7 a e c b d g (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases lt_trichotomy a c with h3 | h3 | h3
      · rcases lt_trichotomy b c with h4 | h4 | h4
        · have eq0 : e = a := by omega
          subst e
          exact shape5_4 a b c d g (by omega) (by omega) (by omega) (by omega)
        · have eq0 : c = b := by omega
          subst c
          have eq1 : e = a := by omega
          subst e
          exact shape4_3 a b d g (by omega) (by omega) (by omega)
        · have eq0 : e = a := by omega
          subst e
          exact shape5_9 a c b d g (by omega) (by omega) (by omega) (by omega)
      · have eq0 : c = a := by omega
        subst c
        have eq1 : e = a := by omega
        subst e
        exact shape4_0 a b d g (by omega) (by omega) (by omega)
      · have eq0 : e = a := by omega
        subst e
        exact shape5_15 c a b d g (by omega) (by omega) (by omega) (by omega)
    · rcases lt_trichotomy a c with h3 | h3 | h3
      · rcases lt_trichotomy b c with h4 | h4 | h4
        · exact shape6_10 e a b c d g (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq0 : c = b := by omega
          subst c
          exact shape5_19 e a b d g (by omega) (by omega) (by omega) (by omega)
        · exact shape6_12 e a c b d g (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq0 : c = a := by omega
        subst c
        exact shape5_18 e a b d g (by omega) (by omega) (by omega) (by omega)
      · rcases lt_trichotomy c e with h4 | h4 | h4
        · exact shape6_13 c e a b d g (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq0 : e = c := by omega
          subst e
          exact shape5_14 c a b d g (by omega) (by omega) (by omega) (by omega)
        · exact shape6_14 e c a b d g (by omega) (by omega) (by omega) (by omega) (by omega)

noncomputable abbrev gen (e : E n) : FA n := FreeAlgebra.ι ℂ e
theorem aA_gen (e : E n) : aA (lo e) (hi e) = gen e := by
  rcases e with ⟨⟨a,b⟩,h⟩
  simp [aA, lo, hi, h, gen]

theorem mon_cons (x : E n) (p : W n) : mon (x::p) = gen x * mon p := by simp [mon, gen]

noncomputable def ctx (p q : FA n) : F n →ₗ[ℂ] Q n :=
  (proj n).comp
    ({ toFun := fun x => incl n p * x * incl n q
       map_add' := by intro x y; simp [add_mul,mul_add]
       map_smul' := by intro c x; simp [mul_smul_comm,smul_mul_assoc] } : F n →ₗ[ℂ] F n)

theorem ctx_def (p q : FA n) (u : F n) :
    ctx p q u = proj n (incl n p * u * incl n q) := rfl

theorem ctx_kills (p q : FA n) (u : F n) (hu : u ∈ RB n) : ctx p q u = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (ctx_mem_N p q (Or.inl (Or.inr hu)))

theorem bdry_lF (a b c : Fin (n+1)) (h : a < b) (h' : b < c) :
    bdry n (lF a b c) = comm (aA a b) (aA a c + aA b c) := by
  simp [lF,h,h',bdry,bdryGen]

theorem bdry_rF (a b c : Fin (n+1)) (h : a < b) (h' : b < c) :
    bdry n (rF a b c) = comm (aA b c) (aA a b + aA a c) := by
  simp [rF,h,h',bdry,bdryGen]

noncomputable def gap (x y : E n) (h : hi x < hi y) : FA n :=
  gen x * gen y - rhs x y h (fun a b => gen a * gen b)

theorem gap_error (x y : E n) (h : hi x < hi y) : gap x y h - bdry n (cell x y) ∈ J n := by
  rcases x with ⟨⟨i,j⟩,hij⟩
  rcases y with ⟨⟨k,l⟩,hkl⟩
  change j < l at h
  have hil := hij.trans h
  by_cases hki : k = i
  · subst k
    convert (J n).zero_mem using 1
    simp [gap, rhs, orient, cell, firstUpper, secondUpper, gen, lo, hi, edge, bdry_lF _ _ _ hij h,
      bdry_rF _ _ _ hij h, OMA.S_arxiv_2603_22694.comm, aA, hij, hil, h]
    noncomm_ring
  by_cases hkj : k = j
  · subst k
    convert (J n).zero_mem using 1
    simp [gap, rhs, orient, cell, firstUpper, secondUpper, gen, lo, hi, edge, hki,
      bdry_rF _ _ _ hij h, OMA.S_arxiv_2603_22694.comm, aA, hij, hil, h]
    noncomm_ring
  let r := comm (aA i j) (aA k l)
  have hr : r ∈ RA n := ⟨i,j,k,l,hij,hkl,Ne.symm hki,hil.ne,Ne.symm hkj,h.ne,rfl⟩
  apply Submodule.subset_span
  exact ⟨1,1,r,Or.inl hr,by simp [r, gap, rhs, orient, cell, lo, hi, hki, hkj, OMA.S_arxiv_2603_22694.comm, gen, aA, hij,hkl]⟩

theorem cell_mem (x y : E n) : cell x y ∈ M1 n := by
  unfold cell
  split
  · exact (M1 n).add_mem (left_mem_M _ _ _) (right_mem_M _ _ _)
  split
  · exact (M1 n).neg_mem (right_mem_M _ _ _)
  · exact (M1 n).zero_mem

/-- The Peiffer square with a word between its two rules, and arbitrary exterior contexts. -/
theorem peiffer_square (p q a u v : FA n) (b c : F n) (hb : b ∈ M1 n) (hc : c ∈ M1 n)
    (hu : u - bdry n b ∈ J n) (hv : v - bdry n c ∈ J n) :
    ctx p q (b * incl n a * incl n v - incl n u * (incl n a * c)) = 0 := by
  have hba : b * incl n a ∈ M1 n := by simpa using ctx_mem_M 1 a hb
  have hac : incl n a * c ∈ M1 n := by simpa using ctx_mem_M a 1 hc
  have h1 := ctx_mem_N p q (Or.inr ⟨_,hv,_,hba,Or.inr rfl⟩)
  have h2 := ctx_mem_N p q (Or.inr ⟨_,hu,_,hac,Or.inl rfl⟩)
  have h3 := ctx_mem_N p q (Or.inl (Or.inl ⟨_,hba,_,hc,rfl⟩))
  rw [ctx_def]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  convert (N n).sub_mem ((N n).sub_mem h1 h2) h3 using 1
  simp only [map_sub,map_mul,bdry_incl]
  noncomm_ring

noncomputable def act (f : W n → Q n) (p : W n) (x y : E n) (q : W n) (h : hi x < hi y) : Q n :=
  branch (w := p ++ x::y::q) ⟨p,x,y,q,h,rfl⟩ f

def Ind (f : W n → Q n) (w : W n) := ∀ v, smaller v w → ∀ r : Occ v, f v = branch r f

theorem earlier {x y z a b d : E n} (p q : W n) (he : early x y a b) :
    smaller (p ++ a::b::d::q) (p ++ x::y::z::q) := by
  apply List.Shortlex.append_left
  apply List.Shortlex.of_lex (by simp)
  rcases he with he | ⟨rfl,he⟩
  · apply List.Lex.rel
    change n-(hi a).val < n-(hi x).val
    have := (hi a).isLt
    change (hi x).val < (hi a).val at he
    omega
  · apply List.Lex.cons
    apply List.Lex.rel
    change n-(hi b).val < n-(hi y).val
    have := (hi b).isLt
    change (hi y).val < (hi b).val at he
    omega

theorem overlap (f : W n → Q n) (p q : W n) (x y z : E n) (h : hi x < hi y) (h' : hi y < hi z)
    (ih : Ind f (p ++ x::y::z::q)) :
    act f p x y (z::q) h = act f (p++[x]) y z q h' := by
  let c := ctx (mon p) (mon q)
  let ff := fun a b d => f (p ++ a::b::d::q)
  have hl (a b d : E n) (hab : hi a < hi b) :
      L3 c ff a b d hab = act f p a b (d::q) hab := by
    simp [L3,c,ff,act,branch,ctx_def, aF, aA_gen, mon_cons,mul_assoc]
  have hr (a b d : E n) (hbd : hi b < hi d) :
      R3 c ff a b d hbd = act f (p++[a]) b d q hbd := by
    simp [R3,c,ff,act,branch,rhs,ctx_def,aF,aA_gen,mon_append,mon,mul_assoc,List.append_assoc,gen]
  rw [← hl, ← hr]
  apply all_three x y z h h' c ff (ctx_kills _ _)
  · intro a b d hab he
    rw [hl]
    exact ih _ (earlier p q he) ⟨p,a,b,d::q,hab,rfl⟩
  · intro a b d hbd he
    rw [hr]
    exact ih _ (earlier p q he) ⟨p++[a],b,d,q,hbd,by simp [List.append_assoc]⟩

theorem rhs_congr_hi {G : Type*} [AddCommGroup G] (x y : E n) (h : hi x < hi y)
    (f g : E n → E n → G) (hg : ∀ a b, hi a = hi y → f a b = g a b) :
    rhs x y h f = rhs x y h g := by
  rw [rhs, rhs, hg y x rfl, hg (firstUpper x y h) (secondUpper x y h) rfl, hg (secondUpper x y h) (firstUpper x y h) rfl]

theorem orient_cases (x y : E n) : orient x y = 0 ∨ orient x y = 1 ∨ orient x y = -1 := by
  unfold orient
  split_ifs <;> simp

theorem separated (f : W n → Q n) (p t q : W n) (x y u v : E n)
    (hxy : hi x < hi y) (huv : hi u < hi v) (ih : Ind f (p ++ x::y::(t ++ u::v::q))) :
    act f p x y (t ++ u::v::q) hxy = act f (p++x::y::t) u v q huv := by
  have ab (a b : E n) (ha : hi a = hi y) :
      f (p ++ a::b::(t ++ u::v::q)) = act f (p++a::b::t) u v q huv := by
    exact ih _ (lowers p _ (ha.symm ▸ hxy)) ⟨_,u,v,q,huv,by simp [List.append_assoc]⟩
  have cd (c d : E n) (hc : hi c = hi v) :
      f ((p ++ x::y::t) ++ c::d::q) = act f p x y (t++c::d::q) hxy := by
    apply ih _ _ ⟨p,x,y,t++c::d::q,hxy,by simp [List.append_assoc]⟩
    simpa [List.append_assoc] using lowers (x := u) (y := v) (a := c) (b := d)
      (p++x::y::t) q (hc.symm ▸ huv)
  have he := peiffer_square (mon p) (mon q) (mon t) (gap x y hxy) (gap u v huv) (cell x y) (cell u v)
    (cell_mem _ _) (cell_mem _ _) (gap_error x y hxy) (gap_error u v huv)
  change _ + rhs x y hxy _ = _ + rhs u v huv _
  rw [rhs_congr_hi x y hxy _ _ ab, rhs_congr_hi u v huv _ _ cd]
  rcases orient_cases x y with ex | ex | ex <;> rcases orient_cases u v with eu | eu | eu <;>
    simp [act,branch,ctx_def,gap,rhs,ex,eu,List.append_assoc,mon_append,mon_cons,
      mul_add,add_mul,mul_sub,sub_mul,mul_assoc] at he ⊢ <;>
    linear_combination (norm := abel) he

noncomputable abbrev basis (n : ℕ) := FreeAlgebra.basisFreeMonoid ℂ (E n)

theorem basis_word (w : FreeMonoid (E n)) : basis n w = mon w := by
  change MonoidAlgebra.lift ℂ (FA n) (FreeMonoid (E n)) (FreeMonoid.lift (gen (n := n)))
    (MonoidAlgebra.single (w : FreeMonoid (E n)) 1) = mon w
  rw [MonoidAlgebra.lift_single, one_smul]
  exact FreeMonoid.lift_apply _ _

noncomputable def extWord (f : W n → Q n) : FA n →ₗ[ℂ] Q n :=
  (basis n).constr ℂ f

theorem ext_word (f : W n → Q n) (w : W n) : extWord f (mon w) = f w := by
  exact (congrArg (extWord f) (basis_word (FreeMonoid.ofList w)).symm).trans ((basis n).constr_basis ℂ _ _)

theorem allwords (p : FA n) : p ∈ Submodule.span ℂ (Set.range (@mon n)) := by
  have hs : Set.range ⇑(basis n) ⊆ Set.range (@mon n) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w,(basis_word w).symm⟩
  apply Submodule.span_mono hs
  rw [(basis n).span_eq]
  trivial

theorem extend_context (h : FA n →ₗ[ℂ] Q n) (r : FA n) (b : F n)
    (hw : ∀ p q : W n, h (mon p * r * mon q) = ctx (mon p) (mon q) b)
    (p q : FA n) : h (p*r*q) = ctx p q b := by
  apply Submodule.span_induction₂ (p := fun p q _ _ => h (p*r*q) = ctx p q b)
      _ _ _ _ _ _ _ (allwords p) (allwords q)
  · rintro p q ⟨a,rfl⟩ ⟨b,rfl⟩
    exact hw a b
  · intro; simp [ctx_def]
  · intro; simp [ctx_def]
  · intro a b d _ _ _ ha hb; simpa [ctx_def,add_mul,mul_add] using congrArg₂ (·+·) ha hb
  · intro a b d _ _ _ ha hb; simpa [ctx_def,add_mul,mul_add] using congrArg₂ (·+·) ha hb
  · intro t a d _ _ ha; simpa [ctx_def,smul_mul_assoc,mul_smul_comm] using congrArg (t • ·) ha
  · intro t a d _ _ ha; simpa [ctx_def,smul_mul_assoc,mul_smul_comm] using congrArg (t • ·) ha

theorem word_gap (f : W n → Q n) (hf : ∀ w (o : Occ w), f w = branch o f)
    (x y : E n) (hu : hi x < hi y) (p q : FA n) :
    extWord f (p * gap x y hu * q) = ctx p q (cell x y) := by
  apply extend_context
  intro a b
  have hh := hf _ ⟨a,x,y,b,hu,rfl⟩
  simp only [branch,rhs,← ext_word f,mon_append,mon_cons,mul_assoc] at hh
  simp only [ctx_def,gap,rhs,mul_add,mul_sub,sub_mul,add_mul,mul_smul_comm,smul_mul_assoc,
    map_add,map_sub,map_zsmul,mul_assoc]
  linear_combination (norm := abel) hh

theorem triangles (f : W n → Q n) (hf : ∀ w (o : Occ w), f w = branch o f)
    (i j k : Fin (n+1)) (h : i < j) (h' : j < k) (p q : FA n) :
    extWord f (p * bdry n (lF i j k) * q) = ctx p q (lF i j k) ∧
    extWord f (p * bdry n (rF i j k) * q) = ctx p q (rF i j k) := by
  let x := edge i j h
  let y := edge i k (h.trans h')
  let z := edge j k h'
  have d1 : gap x y h' = bdry n (lF i j k + rF i j k) := by
    simp [gap, x,y, rhs, orient,firstUpper,secondUpper,lo,hi,edge,gen,
      bdry_lF _ _ _ h h',bdry_rF _ _ _ h h',OMA.S_arxiv_2603_22694.comm,aA,h,h',h.trans h']
    noncomm_ring
  have d2 : gap x z h' = bdry n (-rF i j k) := by
    simp [gap,x,z,rhs,orient,firstUpper,secondUpper,lo,hi,edge,gen,h.ne',
      bdry_rF _ _ _ h h',OMA.S_arxiv_2603_22694.comm,aA,h,h',h.trans h']
    noncomm_ring
  have a := word_gap f hf x y h' p q
  have b := word_gap f hf x z h' p q
  rw [d1] at a
  rw [d2] at b
  simp [cell,x,y,z,lo,hi,edge,h.ne',mul_add,add_mul] at a b
  exact ⟨by linear_combination (norm := abel) a - b, b⟩

theorem ordered_disj (f : W n → Q n) (hf : ∀ w (o : Occ w), f w = branch o f)
    (i j k l : Fin (n+1)) (h : i<j) (h' : k<l) (up : j<l) (hki : k≠i) (hkj : k≠j)
    (p q : FA n) : extWord f (p * comm (aA i j) (aA k l) * q) = 0 := by
  have he := word_gap f hf (edge i j h) (edge k l h') up p q
  simpa [gap,cell,rhs,orient,edge,lo,hi,hki,hkj,ctx_def,OMA.S_arxiv_2603_22694.comm,
    aA,h,h',gen] using he

theorem solve_words (f : W n → Q n) (hf : ∀ w (o : Occ w), f w = branch o f)
    (x : F n) (hx : x ∈ M1 n) (hd : bdry n x ∈ J n) : x ∈ N n := by
  apply concludes (extWord f) _ _ x hx hd
  · intro v
    rcases v with ⟨⟨i,j,k⟩,h,h'⟩ | ⟨⟨i,j,k⟩,h,h'⟩ <;> intro p q
    · simpa [lF,h,h',ctx_def] using (triangles f hf i j k h h' p q).1
    · simpa [rF,h,h',ctx_def] using (triangles f hf i j k h h' p q).2
  · rintro p q r ⟨i,j,k,l,hi,hk,hik,hil,hjk,hjl,rfl⟩
    rcases lt_or_gt_of_ne hjl with hu | hu
    · exact ordered_disj f hf i j k l hi hk hu hik.symm hjk.symm p q
    · have he := ordered_disj f hf k l i j hk hi hu hik hil p q
      have ha : comm (aA i j) (aA k l) = -comm (aA k l) (aA i j) := by
        unfold OMA.S_arxiv_2603_22694.comm
        abel
      simp [ha,he]

theorem ordered_pair (f : W n → Q n) (p t : W n) (x y u v : E n) (q s : W n)
    (hu : hi x < hi y) (hv : hi u < hi v) (eqn : x::y::q = t++u::v::s)
    (ih : Ind f (p++x::y::q)) : act f p x y q hu = act f (p++t) u v s hv := by
  cases t with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at eqn
    rcases eqn with ⟨rfl,rfl,rfl⟩
    simp
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at eqn
      rcases eqn with ⟨rfl,rfl,rfl⟩
      exact overlap f p s x y v hu hv ih
    | cons b t =>
      simp only [List.cons_append,List.cons.injEq] at eqn
      rcases eqn with ⟨rfl,rfl,rfl⟩
      exact separated f p t s x y u v hu hv ih

theorem all_branches (w : W n) (r s : Occ w) (g : W n → Q n)
    (ih : Ind g w) : branch r g = branch s g := by
  rcases r with ⟨p,x,y,q,hu,rfl⟩
  rcases s with ⟨p',u,v,q',hv,eqn⟩
  change act g p x y q hu = act g p' u v q' hv
  rcases List.append_eq_append_iff.mp eqn with ⟨t,rfl,ht⟩ | ⟨t,rfl,ht⟩
  · exact ordered_pair g p t x y u v q q' hu hv ht ih
  · exact (ordered_pair g p' t u v x y q' q hv hu ht (eqn ▸ ih)).symm

end Kemp

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_22694.main := by
  intro n x hx hd
  obtain ⟨f,hf⟩ := Kemp.integrate (n := n) Kemp.all_branches
  exact Kemp.solve_words f hf x hx hd
