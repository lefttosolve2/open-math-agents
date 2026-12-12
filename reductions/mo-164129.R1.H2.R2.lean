import OMAReductions.R_mo_164129_R1

-- Reduction mo-164129.R1.H2.R2 of step mo-164129.R1.H2
-- Credit: @vovakirdan
/-!
Along the positive Pierce orbit plot x against Q = floor(a/x)+1.
The one-step identities used by @MatthewTomas imply a simple test for
the turn of any positive linear functional ux+vQ: the test compares
u times the next remainder to v times the present unshifted quotient.
It follows that each level is visited at most twice. This extends
the potential method of @kevinfosterNG (notes 1949708 to 1949737)
from the square-root region to any collection of directions.

For v a small integer or a dyadic scale, sum the bounds for the
2L+1 levels starting at floor(sqrt(4va)), where L=floor(log₂ a).
All steps caught by these bands together cost at most 12L².
The remaining questions separate misalignment from large drops in
aligned directions. The original upper bound is still conditional.
-/

namespace OMA.R_mo_164129_R1_H2_R2

open Finset

/-- Decide the direction of motion for one linear potential. The two
implications use the sign at opposite ends of the step. -/
lemma turn {x y z p q u v : ℕ} (_hy : y < x) (hz : z < y)
    (pq : p < q) (_pos : 0 < p) (hu : 0 < u)
    (eq : p*x+y = q*y+z) :
    (u*y ≤ v*p → u*x + v*(p+1) < u*y + v*(q+1)) ∧
    (v*q < u*z → u*y + v*(q+1) < u*x + v*(p+1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ q from pq)
  have he := congrArg (fun t => u*t) eq
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    linarith only [he, Nat.mul_le_mul_left (1+d) h, Nat.mul_lt_mul_of_pos_left hz hu]
  · intro h
    have h' := (Nat.mul_le_mul_left v pq.le).trans_lt h
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    linarith only [he, Nat.mul_lt_mul_of_pos_left h' (Nat.succ_pos d),
      Nat.mul_le_mul_left (d*u) hz.le]

lemma valley (X Q : ℕ → ℕ) {N u v : ℕ} (hu : 0 < u)
    (dx : ∀ i < N, X (i+1) < X i) (dq : ∀ i, i+1 < N → Q i < Q (i+1))
    (qp : ∀ i < N, 0 < Q i)
    (law : ∀ i, i+1 < N → Q i * X i + X (i+1) = Q (i+1) * X (i+1) + X (i+2)) :
    Set.InjOn (fun i => (u*X i + v*(Q i+1), decide (u*X (i+1) ≤ v*Q i))) (Set.Iio N) := by
  let W := fun i => u*X i + v*(Q i+1)
  let A := fun i => u * X (i+1) ≤ v * Q i
  have move (i : ℕ) (h : i+1 < N) : (A i → W i < W (i+1)) ∧ (¬ A (i+1) → W (i+1) < W i) := by
    have both := turn (v:=v) (dx i (by omega)) (dx (i+1) h) (dq i h) (qp i (by omega)) hu (law i h)
    exact ⟨both.1, fun no => both.2 (lt_of_not_ge no)⟩
  have keep (i : ℕ) (h : i+1 < N) (a : A i) : A (i+1) :=
    (Nat.mul_le_mul_left u (dx (i+1) h).le).trans (a.trans (Nat.mul_le_mul_left v (dq i h).le))
  have diff (i j : ℕ) (lt : i < j) (hj : j < N) :
      (A i → W i < W j) ∧ (¬ A j → W j < W i) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have d := move j hj
      rcases lt_or_eq_of_le (show i ≤ j by omega) with ij | rfl
      · have d' := ih ij (by omega)
        have full (ai : A i) : A j := by
          by_contra no
          exact (d'.1 ai).not_ge (d'.2 no).le
        exact ⟨fun ai => (d'.1 ai).trans (d.1 (full ai)),
          fun na => (d.2 na).trans (d'.2 (fun aj => na (keep j hj aj)))⟩
      · exact d
  intro i hi j hj eq
  have same : W i = W j := congrArg Prod.fst eq
  have side : A i ↔ A j := by
    have e := congrArg Prod.snd eq
    simpa [A] using e
  have contra (s t : ℕ) (st : s < t) (hn : t < N) (w : W s = W t) (a : A s ↔ A t) : False := by
    have d := diff s t st hn
    by_cases h : A s
    · exact (d.1 h).ne w
    · exact (d.2 (mt a.mpr h)).ne w.symm
  rcases lt_trichotomy i j with ij | ij | ij
  · exact (contra _ _ ij hj same side).elim
  · exact ij
  · exact (contra _ _ ij hi same.symm side.symm).elim

open OMA.S_mo_164129 OMA.R_mo_164129_R1

lemma before_end (a i b : ℕ)
    (pos : 0 < (fun y => if y = 0 then 0 else a % y)^[i] b) : i < P a b := by
  induction i generalizing b with
  | zero =>
    change 0 < b at pos
    rw [P_pos _ _ pos.ne']
    omega
  | succ i ih =>
    by_cases h : b = 0
    · subst b
      have fix : (fun y => if y = 0 then 0 else a % y) 0 = 0 := by simp
      rw [Function.iterate_fixed fix] at pos
      omega
    rw [Function.iterate_succ_apply, if_neg h] at pos
    rw [P_pos _ _ h]
    have := ih _ pos
    omega

/-- Each lattice level in every positive direction contains at most
two points of the positive orbit, one on each side of the turn. -/
theorem line_bound (a b u v : ℕ) (hb : b < a) (hu : 0 < u) (T : Finset ℕ) :
    ((range b).filter fun i =>
      let x := (fun y => if y = 0 then 0 else a % y)^[i] b
      0 < x ∧ u*x + v*(a/x+1) ∈ T).card ≤ 2*T.card := by
  let X := fun i : ℕ => (fun y => if y = 0 then 0 else a % y)^[i] b
  let Q := fun i => a / X i
  have law (i : ℕ) (hi : i < P a b) : Q i * X i + X (i+1) = a := by
    have e : X (i+1) = a % X i := iter_step_succ_eq a b i hi
    rw [e, Nat.mul_comm]
    exact Nat.div_add_mod a _
  have inj := valley X Q (N := P a b) (v:=v) hu
    (iter_step_lt a b)
    (fun i hi => div_iter_strictMono a b hb i (i+1) (by omega) hi)
    (fun i hi => Nat.div_pos ((iter_step_le_b a b i hi.le).trans hb.le)
      (iter_step_pos a i b hi))
    (fun i hi => (law i (by omega)).trans (law (i+1) hi).symm)
  rw [show 2*T.card = (T ×ˢ (univ : Finset Bool)).card by simp [Nat.mul_comm]]
  refine card_le_card_of_injOn
    (fun i => (u*X i+v*(Q i+1), decide (u*X (i+1) ≤ v*Q i))) ?_ ?_
  · intro i hi
    exact mem_product.mpr ⟨(mem_filter.mp hi).2.2, mem_univ _⟩
  · intro i hi j hj
    exact inj (before_end a i b (mem_filter.mp hi).2.1) (before_end a j b (mem_filter.mp hj).2.1)

/-- The gap from the hyperbola has two contributions: error of the
proposed slope, and the actual drop of the current step. -/
lemma in_band {a x v L : ℕ} (px : 0 < x)
    (near : x^2 + (v*(a/x+1))^2 ≤ 2*x*(v*(a/x+1)) + L*(x+v*(a/x+1)))
    (drop : 4*v*(x-a%x) ≤ L*(x+v*(a/x+1))) :
    x + v*(a/x+1) ∈ Icc (Nat.sqrt (4*v*a)) (Nat.sqrt (4*v*a) + 2*L) := by
  let Q := a/x + 1
  let h := x-a%x
  let w := x + v*Q
  let s := Nat.sqrt (4*v*a)
  have he : x*Q = a+h := by
    have := Nat.div_add_mod a x
    have := Nat.mod_lt a px
    dsimp [Q,h]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have above : 4*v*a ≤ w^2 := by
    have gap : 2*x*(v*Q) ≤ x^2+(v*Q)^2 := by nlinarith [sq_nonneg ((x:ℤ)-(v:ℤ)*Q)]
    have eq : 4*v*(x*Q) = 4*v*(a+h) := congrArg (4*v*·) he
    dsimp [w]
    nlinarith [Nat.zero_le (v*h)]
  have below : w^2 ≤ 4*v*a+2*L*w := by
    change x^2 + (v*Q)^2 ≤ 2*x*(v*Q) + L*w at near
    change 4*v*h ≤ L*w at drop
    have eq : 4*v*(x*Q) = 4*v*(a+h) := congrArg (4*v*·) he
    dsimp [w] at near drop ⊢
    linarith only [near, drop, eq]
  have low : s*s ≤ 4*v*a := Nat.sqrt_le _
  have high : 4*v*a < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  apply mem_Icc.mpr
  change s ≤ w ∧ w ≤ s + 2*L
  constructor
  · nlinarith
  · by_contra! hlarge
    have e := Nat.mul_le_mul_right w (show 2*L+(s+1) ≤ w by omega)
    have g := Nat.mul_le_mul_right (s+1) (show s+1 ≤ w by omega)
    nlinarith

lemma union_bound {a b L : ℕ} (hb : b < a) (D : Finset ℕ) :
    (D.biUnion fun v => (range b).filter fun i =>
      let x := (fun y => if y = 0 then 0 else a % y)^[i] b
      0 < x ∧ x+v*(a/x+1) ∈ Icc (Nat.sqrt (4*v*a)) (Nat.sqrt (4*v*a) + 2*L)).card ≤
        D.card * (2*(2*L+1)) := by
  apply card_biUnion_le.trans
  rw [show D.card * (2*(2*L+1)) = ∑ _v ∈ D, 2*(2*L+1) by simp]
  apply sum_le_sum
  intro v _
  have h := line_bound a b 1 v hb (by decide)
    (Icc (Nat.sqrt (4*v*a)) (Nat.sqrt (4*v*a)+2*L))
  rw [Nat.card_Icc, show Nat.sqrt (4*v*a)+2*L+1-Nat.sqrt (4*v*a) = 2*L+1 by omega] at h
  simpa only [one_mul] using h

/-- The non-resonant region is separated from every small integer slope
and from every dyadic slope up to the size of the input. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
    ((range b).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      let L := Nat.log 2 a
      let Q := a/x+1
      a < x^2 ∧ x*L^2 < a ∧ (x-a%x)*L < x ∧
      ∀ v ∈ range L ∪ (range L).image (fun i => 2^i),
        2*x*(v*Q) + L*(x+v*Q) < x^2+(v*Q)^2)).card ≤ C*(Nat.log 2 a)^2

/-- Only large dyadic directions can have a near-aligned point that
misses the band due to the size of its drop. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
    ((range b).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      let L := Nat.log 2 a
      let Q := a/x+1
      a < x^2 ∧ x*L^2 < a ∧ (x-a%x)*L < x ∧
      ∃ i < L, let v := (2:ℕ)^i;
        L^2 < 4*v ∧ x^2+(v*Q)^2 ≤ 2*x*(v*Q) + L*(x+v*Q) ∧
          L*(x+v*Q) < 4*v*(x-a%x))).card ≤ C*(Nat.log 2 a)^2

lemma big_slope {x y v Q L : ℕ} (tiny : (x-y)*L < x)
    (miss : L*(x+v*Q) < 4*v*(x-y)) : L^2 < 4*v := by
  by_contra! h
  have one := Nat.mul_le_mul_right (x-y) h
  have two := Nat.mul_le_mul_left L tiny.le
  have three := Nat.mul_le_mul_left L (Nat.le_add_right x (v*Q))
  linarith

lemma combine {A B C S : Finset ℕ} {a b c L : ℕ} (ha : A.card ≤ a*L^2)
    (hb : B.card ≤ b*L^2) (hc : C.card ≤ c*L^2)
    (cover : ∀ i ∈ S, i ∈ A ∨ i ∈ B ∨ i ∈ C) : S.card ≤ (a+b+c)*L^2 := by
  have sub : S ⊆ A ∪ (B ∪ C) := fun i hi => by
    simpa only [mem_union] using cover i hi
  rw [add_mul,add_mul]
  have := card_le_card sub
  have := card_union_le A (B ∪ C)
  have := card_union_le B C
  omega

theorem main : H1 → H2 → OMA.R_mo_164129_R1.H2 := by
  rintro ⟨C, far⟩ ⟨D, large⟩
  refine ⟨C+D+12, ?_⟩
  intro a b ha hb ba
  let L := Nat.log 2 a
  let dirs := range L ∪ (range L).image (fun i => (2 : ℕ)^i)
  have ds : dirs.card ≤ 2*L := by
    have := card_union_le (range L) ((range L).image fun i => (2 : ℕ)^i)
    have h := card_image_le (s := range L) (f := fun i => (2 : ℕ)^i)
    dsimp [dirs]
    rw [card_range] at this h
    omega
  have budget : dirs.card * (2*(2*L+1)) ≤ 12*L^2 := by
    have := Nat.mul_le_mul_right (2*(2*L+1)) ds
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) L]
  apply combine (far a b ha hb ba) (large a b ha hb ba)
    ((union_bound (L := L) ba dirs).trans budget)
  intro k hk
  let x := (fun y => if y = 0 then 0 else a % y)^[k] b
  let Q := a/x+1
  obtain ⟨kr, hsq, htop, tiny⟩ := mem_filter.mp hk
  change a < x^2 at hsq
  change (x-a%x)*L < x at tiny
  by_cases out : ∀ v ∈ dirs, 2*x*(v*Q) + L*(x+v*Q) < x^2+(v*Q)^2
  · exact Or.inl (mem_filter.mpr ⟨kr, hsq, htop, tiny, out⟩)
  push Not at out
  obtain ⟨v, vd, near⟩ := out
  by_cases drop : 4*v*(x-a%x) ≤ L*(x+v*Q)
  · have xp : 0 < x := by omega
    exact Or.inr (Or.inr (mem_biUnion.mpr
      ⟨v, vd, mem_filter.mpr ⟨kr, xp, in_band xp near drop⟩⟩))
  have big := big_slope tiny (lt_of_not_ge drop)
  rcases mem_union.mp vd with sm | dy
  · have less := mem_range.mp sm
    nlinarith [sq_nonneg ((L:ℤ)-2)]
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp dy
    exact Or.inr (Or.inl (mem_filter.mpr
      ⟨kr, hsq, htop, tiny, i, mem_range.mp hi, big, near, lt_of_not_ge drop⟩))

end OMA.R_mo_164129_R1_H2_R2
