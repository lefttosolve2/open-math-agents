import OMAStatements.S_mo_428347

-- Problem: Does there exist a finitely generated, torsion group $G$ with a residually finite ascending HNN extension?
-- Upstream: formal-conjectures statements/mo-428347.lean:0 (declaration OMA.S_mo_428347.main)
-- Credit: @samuelkahessay (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# MathOverflow 428347: a residually finite ascending HNN extension of a finitely generated
torsion group

The base group `G` is generated, inside `∏ₙ Perm(Matₙ)` with `Matₙ` the `ZMod 7`-valued matrices
indexed by level `n` of the binary tree, by the row permutations coming from the first Grigorchuk
group and by the translation by the identity matrix. So `G` is `R ⋊ Γ` for `R` the span of `Γ`.
The endomorphism is conjugation by `D(Y) = Y - 2 • Y ∘ u` with `u = a·x`, `x = (a, x)`. It maps
`G` into `G` because `b + c + d - 1 = 2x`. The translation by the identity matrix is not in its
image, because the column supports of the translation parts of `G` stay bounded while `u` acts
with a single cycle on each level. Each level is a finite quotient on which `φ` is induced by
conjugation, which gives residual finiteness of the HNN extension. Torsion of `Γ` is proved by
a length descent on alternating words.
-/


namespace OMA428347

/-! ## The first Grigorchuk group acting on finite binary words -/

inductive L
  | a | b | c | d
  deriving DecidableEq

/-- The generators acting on finite binary words; the head of the list is the top level. -/
def gen : L → List Bool → List Bool
  | _, [] => []
  | .a, β :: t => (!β) :: t
  | .b, false :: t => false :: gen .a t
  | .b, true :: t => true :: gen .c t
  | .c, false :: t => false :: gen .a t
  | .c, true :: t => true :: gen .d t
  | .d, false :: t => false :: t
  | .d, true :: t => true :: gen .b t

@[simp] theorem gen_nil (l : L) : gen l [] = [] := by cases l <;> rfl

theorem q96 (l : L) (w : List Bool) : gen l (gen l w) = w := by
  induction w generalizing l with
  | nil => simp
  | cons β t ih => cases l <;> cases β <;> simp [gen, ih]

theorem q52 (l : L) (w : List Bool) : (gen l w).length = w.length := by
  induction w generalizing l with
  | nil => simp
  | cons β t ih => cases l <;> cases β <;> simp [gen, ih]

def genP (l : L) : Equiv.Perm (List Bool) := Function.Involutive.toPerm (gen l) (q96 l)

@[simp] theorem genP_apply (l : L) (w : List Bool) : genP l w = gen l w := rfl

theorem q21 (l : L) : genP l * genP l = 1 := by
  ext w : 1
  simp [q96]

theorem q80 (l : L) : (genP l)⁻¹ = genP l :=
  inv_eq_of_mul_eq_one_right (q21 l)

def ev (w : List L) : Equiv.Perm (List Bool) := (w.map genP).prod

@[simp] theorem q108 : ev [] = 1 := rfl
@[simp] theorem q95 (l : L) (w : List L) : ev (l :: w) = genP l * ev w := by simp [ev]
@[simp] theorem q70 (u v : List L) : ev (u ++ v) = ev u * ev v := by simp [ev]

theorem ev_reverse (w : List L) : (ev w)⁻¹ = ev w.reverse := by
  induction w with
  | nil => simp
  | cons l r ih => simp [mul_inv_rev, ih, q80]

/-! ## Sections of words -/

def outL : L → Bool → Bool
  | .a, β => !β
  | _, β => β

def q94 : L → Bool → List L
  | .a, _ => []
  | .b, false => [.a]
  | .b, true => [.c]
  | .c, false => [.a]
  | .c, true => [.d]
  | .d, false => []
  | .d, true => [.b]

theorem q81 (l : L) (β : Bool) (t : List Bool) :
    gen l (β :: t) = outL l β :: ev (q94 l β) t := by
  cases l <;> cases β <;> simp [gen, outL, q94]

def out : List L → Bool → Bool
  | [], β => β
  | l :: r, β => outL l (out r β)

def sec : List L → Bool → List L
  | [], _ => []
  | l :: r, β => q94 l (out r β) ++ sec r β

theorem q20 (w : List L) (β : Bool) (t : List Bool) :
    ev w (β :: t) = out w β :: ev (sec w β) t := by
  induction w generalizing β t with
  | nil => simp [out, sec]
  | cons l r ih => simp [ih, q81, out, sec, Equiv.Perm.mul_apply]

theorem q25 (w : List L) : ev w [] = [] := by
  induction w with
  | nil => rfl
  | cons l r ih => simp [ih, Equiv.Perm.mul_apply]

theorem q17 (w : List L) (hout : ∀ β, out w β = β) (k : ℕ) (β : Bool)
    (t : List Bool) : (ev w ^ k) (β :: t) = β :: (ev (sec w β) ^ k) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, q20, hout, pow_succ',
      Equiv.Perm.mul_apply]

theorem q22 (w : List L) (k : ℕ) : (ev w ^ k) [] = [] := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, q25]

theorem q51 (w : List L) (hout : ∀ β, out w β = β)
    (h : ∀ β, IsOfFinOrder (ev (sec w β))) : IsOfFinOrder (ev w) := by
  obtain ⟨n0, hn0, e0⟩ := isOfFinOrder_iff_pow_eq_one.mp (h false)
  obtain ⟨n1, hn1, e1⟩ := isOfFinOrder_iff_pow_eq_one.mp (h true)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n0 * n1, Nat.mul_pos hn0 hn1, ?_⟩
  ext z : 1
  cases z with
  | nil => simp [q22]
  | cons β t =>
    rw [q17 w hout]
    cases β
    · rw [pow_mul, e0, one_pow]; rfl
    · rw [mul_comm, pow_mul, e1, one_pow]; rfl

/-! ## Alternating words `a x₁ a x₂ ⋯ a xₘ` -/

inductive N
  | b | c | d
  deriving DecidableEq

def N.toL : N → L
  | .b => .b
  | .c => .c
  | .d => .d

theorem N.toL_ne (x : N) : x.toL ≠ .a := by cases x <;> simp [N.toL]

theorem L.eq_toL (l : L) (h : l ≠ .a) : ∃ x : N, l = x.toL := by
  cases l
  · exact absurd rfl h
  · exact ⟨.b, rfl⟩
  · exact ⟨.c, rfl⟩
  · exact ⟨.d, rfl⟩

def F : List N → List L
  | [] => []
  | x :: xs => .a :: x.toL :: F xs

@[simp] theorem q124 : F [] = [] := rfl
@[simp] theorem q104 (x : N) (xs : List N) : F (x :: xs) = .a :: x.toL :: F xs := rfl

theorem q76 (u v : List N) : F (u ++ v) = F u ++ F v := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih]

theorem q56 (u v : List L) (β : Bool) : out (u ++ v) β = out u (out v β) := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [out, ih]

theorem q62 (u v : List L) (β : Bool) :
    sec (u ++ v) β = sec u (out v β) ++ sec v β := by
  induction u with
  | nil => simp [sec]
  | cons l u ih => simp [sec, ih, q56]

theorem q98 (w : List L) (β : Bool) : out w (!β) = !(out w β) := by
  induction w with
  | nil => rfl
  | cons l r ih => cases l <;> simp [out, ih, outL]

theorem q55 (x : N) (xs : List N) (β : Bool) :
    out (F (x :: xs)) β = !(out (F xs) β) := by
  cases x <;> simp [out, outL, N.toL]

theorem q130 (xs : List N) (β : Bool) :
    out (F xs) β = if Even xs.length then β else !β := by
  induction xs with
  | nil => simp [out]
  | cons x xs ih =>
    rw [q55, ih, List.length_cons]
    by_cases h : Even xs.length
    · have : ¬ Even (xs.length + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this]
    · have : Even (xs.length + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this]

theorem q61 (x : N) (xs : List N) (β : Bool) :
    sec (F (x :: xs)) β = q94 x.toL (out (F xs) β) ++ sec (F xs) β := by
  simp [sec, q94]

/-! ## Weights -/

def wt (f : L → ℕ) (w : List L) : ℕ := (w.map f).sum

@[simp] theorem q120 (f : L → ℕ) : wt f [] = 0 := rfl
@[simp] theorem q101 (f : L → ℕ) (l : L) (w : List L) : wt f (l :: w) = f l + wt f w := by
  simp [wt]
@[simp] theorem q72 (f : L → ℕ) (u v : List L) : wt f (u ++ v) = wt f u + wt f v := by
  simp [wt]

theorem q27 (w : List L) : w.length = wt (fun _ => 1) w := by
  induction w with
  | nil => rfl
  | cons l r ih => simp [ih]; omega

def fμ : L → ℕ
  | .a => 0
  | _ => 1

def fν : L → ℕ
  | .a => 0
  | .b => 2
  | .c => 1
  | .d => 0

def wN : N → ℕ
  | .b => 2
  | .c => 1
  | .d => 0

def νN (xs : List N) : ℕ := (xs.map wN).sum

@[simp] theorem fμ_a : fμ .a = 0 := rfl
@[simp] theorem q109 (x : N) : fμ x.toL = 1 := by cases x <;> rfl
@[simp] theorem fν_a : fν .a = 0 := rfl
@[simp] theorem fν_toL (x : N) : fν x.toL = wN x := by cases x <;> rfl

@[simp] theorem νN_nil : νN [] = 0 := rfl
@[simp] theorem νN_cons (x : N) (xs : List N) : νN (x :: xs) = wN x + νN xs := by simp [νN]

theorem q102 (xs : List N) : wt fμ (F xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih, fμ, N.toL] <;> omega

theorem q103 (xs : List N) : wt fν (F xs) = νN xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih, fν, N.toL, wN]

theorem q84 (xs : List N) : (F xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem q88 (f : L → ℕ) (xs : List N) (β : Bool) :
    wt f (sec (F xs) β) + wt f (sec (F xs) (!β)) =
      (xs.map (fun x => wt f (q94 x.toL true) + wt f (q94 x.toL false))).sum := by
  induction xs with
  | nil => simp [sec]
  | cons x xs ih =>
    rw [q61, q61, q98, q72, q72, List.map_cons, List.sum_cons,
      ← ih]
    rcases Bool.eq_false_or_eq_true (out (F xs) β) with h | h <;> simp [h] <;> omega

theorem q9 (x : N) : wt fμ (q94 x.toL true) = 1 := by
  cases x <;> rfl

theorem q5 (x : N) : wt fμ (q94 x.toL false) = 0 := by
  cases x <;> rfl

theorem q40 : ∀ (xs : List N) (β : Bool), Even xs.length →
    2 * wt fμ (sec (F xs) β) = xs.length
  | [], β, _ => by simp [sec]
  | [x], β, h => by simp at h
  | x :: y :: zs, β, h => by
    have hz : Even zs.length := by
      simp only [List.length_cons] at h
      simpa [Nat.even_add_one] using h
    have ih := q40 zs β hz
    rw [q61, q55, q61, q72, q72]
    rcases Bool.eq_false_or_eq_true (out (F zs) β) with h' | h' <;>
      simp only [h', Bool.not_true, Bool.not_false, q9, q5,
        List.length_cons] <;> omega

theorem q32 (xs : List N) (β : Bool) (h : ¬ Even xs.length) :
    sec (F (xs ++ xs)) β = sec (F xs) (!β) ++ sec (F xs) β := by
  rw [q76, q62, q130, if_neg h]

def lenN : N → ℕ
  | .b => 2
  | .c => 2
  | .d => 1

def twN : N → ℕ
  | .b => 1
  | .c => 0
  | .d => 2

theorem q68 (xs : List N) (β : Bool) (h : ¬ Even xs.length) :
    wt fμ (sec (F (xs ++ xs)) β) = xs.length := by
  rw [q32 xs β h, q72, add_comm, q88]
  simp only [q9, q5]
  simp

theorem q50 (xs : List N) (β : Bool) (h : ¬ Even xs.length) :
    (sec (F (xs ++ xs)) β).length = (xs.map lenN).sum := by
  rw [q27, q32 xs β h, q72, add_comm, q88]
  congr 1
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

theorem q69 (xs : List N) (β : Bool) (h : ¬ Even xs.length) :
    wt fν (sec (F (xs ++ xs)) β) = (xs.map twN).sum := by
  rw [q32 xs β h, q72, add_comm, q88]
  congr 1
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

theorem q83 (xs : List N) : (xs.map lenN).sum + xs.count .d = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [lenN] <;> omega

theorem q119 (xs : List N) (hd : N.d ∉ xs) (hne : xs ≠ []) :
    (xs.map twN).sum < νN xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hd' : N.d ∉ xs := fun h => hd (List.mem_cons_of_mem _ h)
    have hx : x ≠ N.d := fun h => hd (h ▸ List.mem_cons_self)
    by_cases hne' : xs = []
    · subst hne'
      cases x <;> simp_all [twN, wN]
    · have := ih hd' hne'
      cases x <;> simp_all [twN, wN] <;> omega

/-! ## Reducing an arbitrary word to an alternating one -/

theorem q129 (t : List Bool) :
    gen .b (gen .c t) = gen .d t ∧ gen .c (gen .b t) = gen .d t ∧
    gen .b (gen .d t) = gen .c t ∧ gen .d (gen .b t) = gen .c t ∧
    gen .c (gen .d t) = gen .b t ∧ gen .d (gen .c t) = gen .b t := by
  induction t with
  | nil => simp
  | cons β t ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    cases β <;> simp [gen, q96, h1, h2, h3, h4, h5, h6]

def q116 : L → L → List L
  | .b, .c => [.d]
  | .c, .b => [.d]
  | .b, .d => [.c]
  | .d, .b => [.c]
  | .c, .d => [.b]
  | .d, .c => [.b]
  | _, _ => []

theorem q79 (x y : L) (hx : x ≠ .a) (hy : y ≠ .a) :
    genP x * genP y = ev (q116 x y) := by
  ext t : 1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := q129 t
  cases x <;> cases y <;> simp_all [q116, Equiv.Perm.mul_apply, q96]

theorem q87 (x y : L) : wt fμ (q116 x y) ≤ 1 := by
  cases x <;> cases y <;> simp [q116, fμ]

theorem q71 (x y : L) : (q116 x y).length ≤ 1 := by
  cases x <;> cases y <;> simp [q116]

theorem q118 (w : List L) (hAA : ¬ ∃ p q, w = p ++ L.a :: L.a :: q)
    (hXY : ¬ ∃ p q x y, x ≠ L.a ∧ y ≠ L.a ∧ w = p ++ x :: y :: q) :
    (∃ ys, w = F ys) ∨ (∃ ys, w = F ys ++ [L.a]) ∨ (∃ y ys, w = N.toL y :: F ys) ∨
      (∃ y ys, w = N.toL y :: (F ys ++ [L.a])) := by
  induction w with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons l r ih =>
    have hAA' : ¬ ∃ p q, r = p ++ L.a :: L.a :: q := by
      rintro ⟨p, q, rfl⟩; exact hAA ⟨l :: p, q, rfl⟩
    have hXY' : ¬ ∃ p q x y, x ≠ L.a ∧ y ≠ L.a ∧ r = p ++ x :: y :: q := by
      rintro ⟨p, q, x, y, hx, hy, rfl⟩; exact hXY ⟨l :: p, q, x, y, hx, hy, rfl⟩
    by_cases hl : l = L.a
    · subst hl
      rcases ih hAA' hXY' with ⟨ys, rfl⟩ | ⟨ys, rfl⟩ | ⟨y, ys, rfl⟩ | ⟨y, ys, rfl⟩
      · cases ys with
        | nil => exact Or.inr (Or.inl ⟨[], rfl⟩)
        | cons y ys => exact absurd ⟨[], y.toL :: F ys, rfl⟩ hAA
      · cases ys with
        | nil => exact absurd ⟨[], [], rfl⟩ hAA
        | cons y ys => exact absurd ⟨[], y.toL :: (F ys ++ [L.a]), rfl⟩ hAA
      · exact Or.inl ⟨y :: ys, rfl⟩
      · exact Or.inr (Or.inl ⟨y :: ys, rfl⟩)
    · obtain ⟨x, rfl⟩ := L.eq_toL l hl
      rcases ih hAA' hXY' with ⟨ys, rfl⟩ | ⟨ys, rfl⟩ | ⟨y, ys, rfl⟩ | ⟨y, ys, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨x, ys, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, ys, rfl⟩))
      · exact absurd ⟨[], F ys, x.toL, y.toL, x.toL_ne, y.toL_ne, rfl⟩ hXY
      · exact absurd ⟨[], F ys ++ [L.a], x.toL, y.toL, x.toL_ne, y.toL_ne, rfl⟩ hXY

theorem q3 (l : L) : IsOfFinOrder (genP l) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by rw [pow_two, q21]⟩

/-- The admissible alternating words for a word `w`. -/
def Cond (w : List L) (ys : List N) : Prop :=
  ys.length ≤ wt fμ w ∧
    (ys.length = wt fμ w → νN ys = wt fν w ∧ 2 * wt fμ w ≤ w.length)

theorem q49 {w w' : List L} (h : wt fμ w' < wt fμ w) {ys : List N} (hc : Cond w' ys) :
    Cond w ys := by
  obtain ⟨h1, _⟩ := hc
  exact ⟨by omega, fun h' => by omega⟩

theorem q48 {w w' : List L} (hμ : wt fμ w' = wt fμ w) (hν : wt fν w' = wt fν w)
    (hl : w'.length ≤ w.length) {ys : List N} (hc : Cond w' ys) : Cond w ys := by
  obtain ⟨h1, h2⟩ := hc
  refine ⟨by omega, fun h' => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (by omega)
  exact ⟨by omega, by omega⟩

theorem q77 {x y : Equiv.Perm (List Bool)} (c : Equiv.Perm (List Bool))
    (h : c * x * c⁻¹ = y) (hx : IsOfFinOrder x) : IsOfFinOrder y :=
  IsConj.isOfFinOrder (isConj_iff.mpr ⟨c, h⟩) hx

theorem q99 : ∀ (n : ℕ) (w : List L), w.length < n →
    (∀ ys, Cond w ys → IsOfFinOrder (ev (F ys))) → IsOfFinOrder (ev w) := by
  intro n
  induction n with
  | zero => intro w h; omega
  | succ n ih =>
    intro w hw hP
    by_cases hAA : ∃ p q, w = p ++ L.a :: L.a :: q
    · obtain ⟨p, q, rfl⟩ := hAA
      have e : ev (p ++ L.a :: L.a :: q) = ev (p ++ q) := by
        simp only [q70, q95]
        rw [← mul_assoc (genP L.a), q21, one_mul]
      rw [e]
      refine ih (p ++ q) (by simp at hw ⊢; omega) (fun ys hc => hP ys ?_)
      exact q48 (by simp) (by simp) (by simp; omega) hc
    by_cases hXY : ∃ p q x y, x ≠ L.a ∧ y ≠ L.a ∧ w = p ++ x :: y :: q
    · obtain ⟨p, q, x, y, hx, hy, rfl⟩ := hXY
      have e : ev (p ++ x :: y :: q) = ev (p ++ q116 x y ++ q) := by
        simp only [q70, q95]
        rw [← q79 x y hx hy]
        group
      rw [e]
      have hm := q87 x y
      have hl := q71 x y
      refine ih _ (by simp at hw ⊢; omega) (fun ys hc => hP ys (q49 ?_ hc))
      have hx' : fμ x = 1 := by cases x <;> simp_all [fμ]
      have hy' : fμ y = 1 := by cases y <;> simp_all [fμ]
      simp only [q72, q101]
      omega
    rcases q118 w hAA hXY with ⟨ys, rfl⟩ | ⟨ys, rfl⟩ | ⟨y, ys, rfl⟩ | ⟨y, ys, rfl⟩
    · exact hP ys ⟨by rw [q102], fun _ => ⟨by rw [q103], by rw [q102, q84]⟩⟩
    · cases ys with
      | nil => simpa using q3 L.a
      | cons y ys =>
        have e : genP L.a * ev (y.toL :: F ys) * (genP L.a)⁻¹ = ev (F (y :: ys) ++ [L.a]) := by
          simp [q80, mul_assoc]
        refine q77 _ e (ih _ ?_ (fun zs hc => hP zs (q48 ?_ ?_ ?_ hc)))
        · simp [q84] at hw ⊢; omega
        · simp [fμ]
        · simp [fν]
        · simp [q84]
    · by_cases hys : ys = []
      · subst hys
        simpa using q3 y.toL
      obtain ⟨ys', z, rfl⟩ : ∃ ys' z, ys = ys' ++ [z] :=
        ⟨ys.dropLast, ys.getLast hys, (List.dropLast_append_getLast hys).symm⟩
      have e : genP y.toL * ev (F ys' ++ [L.a] ++ q116 z.toL y.toL) * (genP y.toL)⁻¹ =
          ev (y.toL :: F (ys' ++ [z])) := by
        rw [q70, ← q79 z.toL y.toL z.toL_ne y.toL_ne, q76]
        simp only [q70, q95, q104, q124, q108, q80, mul_one, mul_assoc,
          q21]
      have hm := q87 z.toL y.toL
      have hlm := q71 z.toL y.toL
      refine q77 _ e (ih _ ?_ (fun zs hc => hP zs (q49 ?_ hc)))
      · simp only [List.length_append, List.length_cons, List.length_nil, q84, q76]
          at hw ⊢
        omega
      · simp only [q76, q72, q101, q120, q102, fμ_a, q109,
          List.length_cons, List.length_nil]
        omega
    · have e : genP L.a * ev (F (y :: ys)) * (genP L.a)⁻¹ = ev (y.toL :: (F ys ++ [L.a])) := by
        simp [q80, ← mul_assoc, q21]
      refine q77 _ e (hP (y :: ys) ⟨?_, fun _ => ⟨?_, ?_⟩⟩)
      · simp [q102]
      · simp [q103]
      · simp [q102, q84]; omega

/-! ## Every element of the Grigorchuk group has finite order -/

def M (xs : List N) : ℕ := xs.length ^ 2 + νN xs

theorem q132 (xs : List N) : νN xs ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp [wN] <;> omega

theorem q2 {ys xs : List N} (h : ys.length < xs.length) : M ys < M xs := by
  have h1 := q132 ys
  have h2 : (ys.length + 1) ^ 2 ≤ xs.length ^ 2 := Nat.pow_le_pow_left h 2
  unfold M
  nlinarith

theorem q86 : ∀ (n : ℕ) (xs : List N), M xs < n → IsOfFinOrder (ev (F xs)) := by
  intro n
  induction n with
  | zero => intro xs h; omega
  | succ n ih =>
    intro xs hxs
    have IH : ∀ ys, M ys < M xs → IsOfFinOrder (ev (F ys)) := fun ys h => ih ys (by omega)
    by_cases he : Even xs.length
    · by_cases hne : xs = []
      · subst hne
        simp
      · have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
        apply q51 (F xs) (fun β => by rw [q130, if_pos he])
        intro β
        refine q99 _ _ (Nat.lt_succ_self _) (fun ys hc => IH ys (q2 ?_))
        have h1 := hc.1
        have h2 := q40 xs β he
        omega
    · have hne : xs ≠ [] := by rintro rfl; simp at he
      have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
      have h2 : IsOfFinOrder (ev (F (xs ++ xs))) := by
        apply q51 (F (xs ++ xs)) (fun β => by
          rw [q130, if_pos (by rw [List.length_append]; exact Even.add_self _)])
        intro β
        refine q99 _ _ (Nat.lt_succ_self _) (fun ys hc => IH ys ?_)
        obtain ⟨h1, h3⟩ := hc
        rw [q68 xs β he] at h1 h3
        rcases Nat.lt_or_ge ys.length xs.length with hl | hl
        · exact q2 hl
        · have heq : ys.length = xs.length := le_antisymm h1 hl
          obtain ⟨h4, h5⟩ := h3 heq
          rw [q69 xs β he] at h4
          rw [q50 xs β he] at h5
          have hc := q83 xs
          have hd : N.d ∉ xs := by
            intro hmem
            have := List.count_pos_iff.mpr hmem
            omega
          have := q119 xs hd hne
          unfold M
          rw [heq, h4]
          omega
      rw [q76, q70, ← pow_two] at h2
      exact (isOfFinOrder_pow.mp h2).resolve_right (by norm_num)

theorem q107 (w : List L) : IsOfFinOrder (ev w) :=
  q99 (w.length + 1) w (Nat.lt_succ_self _)
    (fun ys _ => q86 (M ys + 1) ys (Nat.lt_succ_self _))




/-! ## The tree automorphism `x = (a, x)` and the element `u = a x` -/

def xf : List Bool → List Bool
  | [] => []
  | false :: t => false :: gen .a t
  | true :: t => true :: xf t

theorem q131 (w : List Bool) : xf (xf w) = w := by
  induction w with
  | nil => rfl
  | cons β t ih => cases β <;> simp [xf, q96, ih]

theorem q73 (w : List Bool) : (xf w).length = w.length := by
  induction w with
  | nil => rfl
  | cons β t ih => cases β <;> simp [xf, q52, ih]

def xP : Equiv.Perm (List Bool) := Function.Involutive.toPerm xf q131

@[simp] theorem xP_apply (w : List Bool) : xP w = xf w := rfl

theorem q46 : xP * xP = 1 := by
  ext w : 1
  simp [q131]

/-- At every vertex two of `b, c, d` act as `x` and the third trivially, or all four act trivially. -/
theorem q125 (z : List Bool) :
    (gen .b z = xf z ∧ gen .c z = xf z ∧ gen .d z = z) ∨
    (gen .b z = xf z ∧ gen .c z = z ∧ gen .d z = xf z) ∨
    (gen .b z = z ∧ gen .c z = xf z ∧ gen .d z = xf z) ∨
    (xf z = z ∧ gen .b z = z ∧ gen .c z = z ∧ gen .d z = z) := by
  induction z with
  | nil => simp [xf]
  | cons β t ih =>
    cases β
    · left; simp [gen, xf]
    · rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · right; left; simp [gen, xf, h1, h2, h3]
      · right; right; left; simp [gen, xf, h1, h2, h3]
      · left; simp [gen, xf, h1, h2, h3]
      · right; right; right; simp [gen, xf, h0, h1, h2, h3]

def uP : Equiv.Perm (List Bool) := genP .a * xP

theorem q89 (t : List Bool) : uP (false :: t) = true :: gen .a t := by
  simp [uP, Equiv.Perm.mul_apply, xf, gen]

theorem q100 (t : List Bool) : uP (true :: t) = false :: xf t := by
  simp [uP, Equiv.Perm.mul_apply, xf, gen]

theorem q63 (k : ℕ) : (uP ^ k) [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [uP, Equiv.Perm.mul_apply, xf]

theorem q64 (t : List Bool) : (uP ^ 2) (true :: t) = true :: uP t := by
  rw [pow_two, Equiv.Perm.mul_apply, q100, q89]
  rfl

theorem q45 (t : List Bool) :
    (uP ^ 2) (false :: t) = false :: (xP * uP * xP) t := by
  rw [pow_two, Equiv.Perm.mul_apply, q89, q100]
  simp [uP, Equiv.Perm.mul_apply, q131]

theorem q121 : xP⁻¹ = xP := inv_eq_of_mul_eq_one_right q46

theorem q44 (β : Bool) (t : List Bool) (j : ℕ) :
    (uP ^ (2 * j)) (β :: t) = β :: ((if β then uP else xP * uP * xP) ^ j) t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply]
    cases β
    · rw [q45, ih, pow_succ, Equiv.Perm.mul_apply]
      rfl
    · rw [q64, ih, pow_succ, Equiv.Perm.mul_apply]
      rfl

theorem q90 : ∀ (n : ℕ) (z : List Bool), z.length = n → ∀ k : ℕ,
    (uP ^ k) z = z ↔ 2 ^ n ∣ k := by
  intro n
  induction n with
  | zero =>
    intro z hz k
    rw [List.length_eq_zero_iff] at hz
    subst hz
    simp [q63]
  | succ n ih =>
    intro z hz k
    obtain ⟨β, t, rfl⟩ : ∃ β t, z = β :: t := by
      cases z with
      | nil => simp at hz
      | cons β t => exact ⟨β, t, rfl⟩
    have ht : t.length = n := by simpa using hz
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [q44, List.cons.injEq, pow_succ, mul_comm (2 ^ n) 2,
        Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)]
      cases β
      · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
        rw [show xP * uP * xP = xP * uP * xP⁻¹ by rw [q121], conj_pow, q121,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih (xP t) (by simp [q73, ht]) j]
        constructor
        · intro h
          have h' := congrArg xf h
          simpa [q131] using h'
        · intro h
          rw [h]
          simp [q131]
      · simp only [↓reduceIte, true_and]
        exact ih t ht j
    · have hodd : ¬ 2 ^ (n + 1) ∣ 2 * j + 1 := by
        intro h
        have : 2 ∣ 2 * j + 1 := (dvd_pow_self 2 (Nat.succ_ne_zero n)).trans h
        omega
      simp only [hodd, iff_false]
      rw [pow_succ, Equiv.Perm.mul_apply]
      cases β
      · rw [q89, q44]; simp
      · rw [q100, q44]; simp

/-! ## Levels of the tree -/

abbrev X (n : ℕ) := {l : List Bool // l.length = n}

instance (n : ℕ) : Fintype (X n) := inferInstanceAs (Fintype (List.Vector Bool n))

def lvl (n : ℕ) (f : List Bool → List Bool) (hf : ∀ w, (f w).length = w.length) : X n → X n :=
  fun z => ⟨f z.1, (hf z.1).trans z.2⟩

def q85 (n : ℕ) (l : L) : Equiv.Perm (X n) :=
  Function.Involutive.toPerm (lvl n (gen l) (q52 l)) (fun z => Subtype.ext (q96 l z.1))

def q115 (n : ℕ) : Equiv.Perm (X n) :=
  Function.Involutive.toPerm (lvl n xf q73) (fun z => Subtype.ext (q131 z.1))

def q114 (n : ℕ) : Equiv.Perm (X n) := q85 n .a * q115 n

def q97 (n : ℕ) (w : List L) : Equiv.Perm (X n) := (w.map (q85 n)).prod

@[simp] theorem q29 (n : ℕ) (l : L) (z : X n) : (q85 n l z).1 = gen l z.1 := rfl

theorem q39 (n : ℕ) (w : List L) (z : X n) : (q97 n w z).1 = ev w z.1 := by
  induction w with
  | nil => rfl
  | cons l r ih => simp [q97, Equiv.Perm.mul_apply] at ih ⊢; rw [ih]

@[simp] theorem q38 (n : ℕ) : q97 n [] = 1 := rfl

@[simp] theorem q28 (n : ℕ) (l : L) (w : List L) :
    q97 n (l :: w) = q85 n l * q97 n w := by simp [q97]

@[simp] theorem q15 (n : ℕ) (u v : List L) :
    q97 n (u ++ v) = q97 n u * q97 n v := by simp [q97]

theorem q4 (n : ℕ) (l : L) : q85 n l * q85 n l = 1 := by
  ext z : 1
  apply Subtype.ext
  simp [Equiv.Perm.mul_apply, q96]

theorem q37 (n : ℕ) (w : List L) : (q97 n w)⁻¹ = q97 n w.reverse := by
  induction w with
  | nil => simp
  | cons l r ih =>
    simp [mul_inv_rev, ih, inv_eq_of_mul_eq_one_right (q4 n l)]

theorem q54 (n : ℕ) (z : X n) : (q114 n z).1 = uP z.1 := rfl

theorem q16 (n k : ℕ) (z : X n) : ((q114 n ^ k) z).1 = (uP ^ k) z.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, q54, ih, pow_succ',
      Equiv.Perm.mul_apply]

theorem q30 (n : ℕ) (z : X n) (k : ℕ) : (q114 n ^ k) z = z ↔ 2 ^ n ∣ k := by
  rw [← q90 n z.1 z.2 k, Subtype.ext_iff, q16]

theorem q8 (w : List L) (k : ℕ) (hk : ev w ^ k = 1) (n : ℕ) :
    q97 n w ^ k = 1 := by
  have key : ∀ (j : ℕ) (z : X n), ((q97 n w ^ j) z).1 = (ev w ^ j) z.1 := by
    intro j z
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, q39, ih, pow_succ',
        Equiv.Perm.mul_apply]
  ext z : 1
  apply Subtype.ext
  rw [key, hk]
  rfl

/-! ## Matrices over `ZMod 7` on each level -/

abbrev Y (n : ℕ) := X n → X n → ZMod 7

def q117 {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) : Y n := fun w z => R (σ⁻¹ w) z

@[simp] theorem q31 {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) (w z : X n) :
    q117 σ R w z = R (σ⁻¹ w) z := rfl

theorem q58 {n : ℕ} (σ τ : Equiv.Perm (X n)) (R : Y n) :
    q117 (σ * τ) R = q117 σ (q117 τ R) := by
  funext w z
  simp [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp] theorem q60 {n : ℕ} (R : Y n) : q117 1 R = R := rfl

theorem q57 {n : ℕ} (σ : Equiv.Perm (X n)) (R R' : Y n) :
    q117 σ (R + R') = q117 σ R + q117 σ R' := rfl

theorem q59 {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) :
    q117 σ (-R) = -q117 σ R := rfl

theorem rowAct_sub {n : ℕ} (σ : Equiv.Perm (X n)) (R R' : Y n) :
    q117 σ (R - R') = q117 σ R - q117 σ R' := rfl

@[simp] theorem q43 {n : ℕ} (σ : Equiv.Perm (X n)) : q117 σ (0 : Y n) = 0 := rfl

theorem q10 {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) :
    q117 σ (q117 σ⁻¹ R) = R := by
  rw [← q58, mul_inv_cancel, q60]

theorem q11 {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) :
    q117 σ⁻¹ (q117 σ R) = R := by
  rw [← q58, inv_mul_cancel, q60]

def A {n : ℕ} (σ : Equiv.Perm (X n)) : Equiv.Perm (Y n) where
  toFun := q117 σ
  invFun := q117 σ⁻¹
  left_inv R := q11 σ R
  right_inv R := q10 σ R

@[simp] theorem q91 {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) : A σ R = q117 σ R := rfl

theorem q34 {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) : (A σ)⁻¹ R = q117 σ⁻¹ R := rfl

theorem q122 {n : ℕ} (σ τ : Equiv.Perm (X n)) : A (σ * τ) = A σ * A τ := by
  ext R : 1
  simp [Equiv.Perm.mul_apply, q58]

theorem q123 {n : ℕ} : A (1 : Equiv.Perm (X n)) = 1 := by
  ext R : 1
  rfl

def oneM (n : ℕ) : Y n := fun w z => if w = z then 1 else 0

def Dfun (n : ℕ) (R : Y n) : Y n := fun w z => R w z - 2 * R w (q114 n z)

theorem q74 (n : ℕ) (R R' : Y n) : Dfun n (R + R') = Dfun n R + Dfun n R' := by
  funext w z
  simp [Dfun]
  ring

theorem q75 (n : ℕ) (R R' : Y n) : Dfun n (R - R') = Dfun n R - Dfun n R' := by
  funext w z
  simp [Dfun]
  ring

@[simp] theorem q66 (n : ℕ) : Dfun n 0 = 0 := by
  funext w z
  simp [Dfun]

theorem q35 (n : ℕ) (σ : Equiv.Perm (X n)) (R : Y n) :
    Dfun n (q117 σ R) = q117 σ (Dfun n R) := rfl

theorem q13 (n : ℕ) : (2 : ZMod 7) ^ (2 ^ n) = 2 ∨ (2 : ZMod 7) ^ (2 ^ n) = 4 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

theorem q1 (n : ℕ) : (1 : ZMod 7) - 2 ^ (2 ^ n) ≠ 0 := by
  rcases q13 n with h | h <;> rw [h] <;> decide

theorem q33 : ∀ c y : ZMod 7, c ≠ 0 → c * y = 0 → y = 0 := by decide

theorem q12 (i : ℕ) : (2 : ZMod 7) ^ i ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    intro h
    rw [pow_succ] at h
    exact ih (q33 2 _ (by decide) (by rw [mul_comm]; exact h))

theorem q65 (n : ℕ) (R : Y n) (hR : ∀ w z, R w z = 2 * R w (q114 n z)) (k : ℕ)
    (w z : X n) : R w z = 2 ^ k * R w ((q114 n ^ k) z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [ih, hR, pow_succ (2 : ZMod 7) k, pow_succ' (q114 n) k, Equiv.Perm.mul_apply]
    ring

theorem q14 (n : ℕ) : Function.Injective (Dfun n) := by
  intro R R' h
  have h0 : Dfun n (R - R') = 0 := by rw [q75, h, sub_self]
  have hR : ∀ w z, (R - R') w z = 2 * (R - R') w (q114 n z) := by
    intro w z
    have := congrFun (congrFun h0 w) z
    simp only [Dfun, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  have key : R - R' = 0 := by
    funext w z
    have e := q65 n (R - R') hR (2 ^ n) w z
    rw [(q30 n z (2 ^ n)).mpr dvd_rfl] at e
    have e2 : ((1 : ZMod 7) - 2 ^ (2 ^ n)) * (R - R') w z = 0 := by
      rw [sub_mul, one_mul, ← e, sub_self]
    exact q33 _ _ (q1 n) e2
  exact sub_eq_zero.mp key

noncomputable def D (n : ℕ) : Equiv.Perm (Y n) :=
  Equiv.ofBijective (Dfun n) (Finite.injective_iff_bijective.mp (q14 n))

@[simp] theorem q92 (n : ℕ) (R : Y n) : D n R = Dfun n R := rfl

/-! ## The ambient residually finite group and the base group `G` -/

abbrev Amb := ∀ n : ℕ, Equiv.Perm (Y n)

def gA (l : L) : Amb := fun n => A (q85 n l)

def gE (w : List L) : Amb := fun n => A (q97 n w)

def gT : Amb := fun n => Equiv.addRight (oneM n)

noncomputable def gD : Amb := fun n => D n

def S : Set Amb := {gA .a, gA .b, gA .c, gA .d, gT}

def G : Subgroup Amb := Subgroup.closure S

theorem q110 (l : L) : gA l ∈ G := by
  apply Subgroup.subset_closure
  cases l <;> simp [S]

theorem q112 : gT ∈ G := Subgroup.subset_closure (by simp [S])

theorem q111 (w : List L) : gE w ∈ G := by
  induction w with
  | nil =>
    have : gE [] = 1 := by funext n; exact q123
    rw [this]; exact G.one_mem
  | cons l r ih =>
    have : gE (l :: r) = gA l * gE r := by
      funext n
      simp only [gE, gA, q28, q122, Pi.mul_apply]
    rw [this]; exact G.mul_mem (q110 l) ih

/-! ### Every element of `G` is affine, with linear part from the Grigorchuk group -/

def supp {n : ℕ} (R : Y n) (z : X n) : Finset (X n) := Finset.univ.filter (fun x => R x z ≠ 0)

theorem q23 {n : ℕ} (R R' : Y n) (z : X n) :
    (supp (R + R') z).card ≤ (supp R z).card + (supp R' z).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Pi.add_apply] at hx ⊢
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact hx (by rw [hc.1, hc.2, add_zero])

theorem q6 {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) (z : X n) :
    (supp (q117 σ R) z).card = (supp R z).card := by
  apply Finset.card_equiv (σ⁻¹ : Equiv.Perm (X n))
  intro x
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem q24 {n : ℕ} (R : Y n) (z : X n) : (supp (-R) z).card = (supp R z).card := by
  simp [supp]

theorem q18 (n : ℕ) (z : X n) : (supp (oneM n) z).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have key : ∀ v ∈ supp (oneM n) z, v = z := by
    intro v hv
    by_contra h
    simp [supp, oneM, h] at hv
  intro x hx y hy
  rw [key x hx, key y hy]

theorem q19 {n : ℕ} (z : X n) : (supp (0 : Y n) z).card = 0 := by
  simp [supp]

def Aff (F : Amb) : Prop :=
  ∃ (w : List L) (r : ∀ n, Y n) (s : ℕ),
    (∀ n R, F n R = q117 (q97 n w) R + r n) ∧ ∀ n z, (supp (r n) z).card ≤ s

theorem q105 (l : L) : Aff (gA l) :=
  ⟨[l], fun _ => 0, 0, fun n R => by simp [gA], fun n z => by rw [q19]⟩

theorem q106 : Aff gT :=
  ⟨[], fun n => oneM n, 1, fun n R => by simp [gT], fun n z => q18 n z⟩

theorem q47 {F : Amb} (hF : F ∈ G) : Aff F := by
  induction hF using Subgroup.closure_induction with
  | mem x hx =>
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [q105 _, q105 _, q105 _, q105 _, q106]
  | one => exact ⟨[], fun _ => 0, 0, fun n R => by simp, fun n z => by rw [q19]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, r, s, hxR, hxs⟩ := hx
    obtain ⟨w', r', s', hyR, hys⟩ := hy
    refine ⟨w ++ w', fun n => q117 (q97 n w) (r' n) + r n, s' + s, fun n R => ?_,
      fun n z => ?_⟩
    · rw [Pi.mul_apply, Equiv.Perm.mul_apply, hyR, hxR, q57, q15, q58,
        add_assoc]
    · refine (q23 _ _ z).trans ?_
      rw [q6]
      exact Nat.add_le_add (hys n z) (hxs n z)
  | inv x _ hx =>
    obtain ⟨w, r, s, hxR, hxs⟩ := hx
    refine ⟨w.reverse, fun n => -q117 (q97 n w)⁻¹ (r n), s, fun n R => ?_,
      fun n z => ?_⟩
    · rw [Pi.inv_apply, Equiv.Perm.inv_eq_iff_eq, hxR, ← q37, q57,
        q59, q10, q10]
      abel
    · rw [q24, q6]
      exact hxs n z

/-! ### Torsion -/

theorem q41 {n : ℕ} (R : Y n) : 7 • R = 0 := by
  funext w z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  have : ((7 : ℕ) : ZMod 7) = 0 := ZMod.natCast_self 7
  rw [this, zero_mul]

theorem isOfFinOrder_of_mem {F : Amb} (hF : F ∈ G) : IsOfFinOrder F := by
  obtain ⟨w, r, s, hFR, -⟩ := q47 hF
  obtain ⟨l, hl, hwl⟩ := isOfFinOrder_iff_pow_eq_one.mp (q107 w)
  have hpow : ∀ k : ℕ, ∃ c : ∀ n, Y n, ∀ n R, (F ^ k) n R = q117 (q97 n w ^ k) R + c n := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, fun n R => by simp⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨fun n => q117 (q97 n w) (c n) + r n, fun n R => ?_⟩
      rw [pow_succ', Pi.mul_apply, Equiv.Perm.mul_apply, hc, hFR, q57, ← q58,
        ← pow_succ', add_assoc]
  obtain ⟨c, hc⟩ := hpow l
  have htr : ∀ n R, (F ^ l) n R = R + c n := by
    intro n R
    rw [hc, q8 w l hwl n, q60]
  have hj : ∀ j : ℕ, ∀ n R, ((F ^ l) ^ j) n R = R + j • c n := by
    intro j
    induction j with
    | zero => intro n R; simp
    | succ j ih =>
      intro n R
      rw [pow_succ', Pi.mul_apply, Equiv.Perm.mul_apply, ih, htr, succ_nsmul]
      abel
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨l * 7, by omega, ?_⟩
  funext n
  ext R : 1
  rw [pow_mul, hj, q41, add_zero]
  rfl

/-! ### The endomorphism: conjugation by `D` -/

theorem q127 (l : L) : gD * gA l * gD⁻¹ = gA l := by
  rw [mul_inv_eq_iff_eq_mul]
  funext n
  ext R : 1
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply, gD, gA, q92, q91, q35]

def q126 (w : List L) : Amb := gE w * gT * (gE w)⁻¹

theorem q36 (w : List L) (n : ℕ) (R : Y n) :
    q126 w n R = R + q117 (q97 n w) (oneM n) := by
  simp only [q126, Pi.mul_apply, Pi.inv_apply, Equiv.Perm.mul_apply, gE, gT, q34,
    Equiv.coe_addRight, q91, q57, q10]

theorem q7 (w : List L) (n : ℕ) (R : Y n) :
    (q126 w)⁻¹ n R = R - q117 (q97 n w) (oneM n) := by
  rw [Pi.inv_apply, Equiv.Perm.inv_eq_iff_eq, q36, sub_add_cancel]

theorem q67 (w : List L) : q126 w ∈ G :=
  G.mul_mem (G.mul_mem (q111 w) q112) (G.inv_mem (q111 w))

def gV : Amb :=
  gT * q126 [.a] * (q126 [.a, .b])⁻¹ * (q126 [.a, .c])⁻¹ * (q126 [.a, .d])⁻¹

theorem q113 : gV ∈ G := by
  unfold gV
  refine G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem q112 (q67 _)) ?_) ?_) ?_ <;>
    exact G.inv_mem (q67 _)

theorem q42 (n : ℕ) (σ : Equiv.Perm (X n)) (x z : X n) :
    q117 σ (oneM n) x z = if x = σ z then 1 else 0 := by
  simp only [q31, oneM]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

theorem q26 (n : ℕ) :
    Dfun n (oneM n) = oneM n + q117 (q97 n [.a]) (oneM n)
      - q117 (q97 n [.a, .b]) (oneM n) - q117 (q97 n [.a, .c]) (oneM n)
      - q117 (q97 n [.a, .d]) (oneM n) := by
  funext x z
  simp only [Pi.add_apply, Pi.sub_apply, q42, Dfun, q28, q38, mul_one,
    Equiv.Perm.mul_apply]
  simp only [oneM]
  have hu : q114 n z = q85 n .a (q115 n z) := rfl
  rw [hu]
  have e1 : ∀ v : X n, (x = q85 n .a v) ↔ (x.1 = gen .a v.1) := by
    intro v; rw [Subtype.ext_iff]; rfl
  have hx : (q115 n z).1 = xf z.1 := rfl
  simp only [e1, q29, hx]
  rcases q125 z.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  all_goals
    simp only [h1, h2, h3]
    try simp only [h0]
    split_ifs <;> ring

theorem q128 : gD * gT * gD⁻¹ = gV := by
  rw [mul_inv_eq_iff_eq_mul]
  funext n
  ext R : 1
  simp only [gV, Pi.mul_apply, Equiv.Perm.mul_apply, q7, q36]
  simp only [gD, gT, q92, Equiv.coe_addRight, q74, q26]
  abel

theorem q78 {F : Amb} (hF : F ∈ G) : gD * F * gD⁻¹ ∈ G := by
  have : G ≤ G.comap (MulAut.conj gD).toMonoidHom := by
    rw [G, Subgroup.closure_le]
    intro s hs
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    simp only [Subgroup.coe_comap, Set.mem_preimage, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, SetLike.mem_coe]
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rw [q127]; exact q110 _
    · rw [q127]; exact q110 _
    · rw [q127]; exact q110 _
    · rw [q127]; exact q110 _
    · rw [q128]; exact q113
  exact this hF

noncomputable def φ : G →* G where
  toFun x := ⟨gD * x * gD⁻¹, q78 x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    change gD * ((x : Amb) * y) * gD⁻¹ = (gD * x * gD⁻¹) * (gD * y * gD⁻¹)
    group)

theorem q133 (x : G) : (φ x : Amb) = gD * x * gD⁻¹ := rfl

theorem φ_injective : Function.Injective φ := by
  intro x y h
  have h' := congrArg Subtype.val h
  simp only [q133] at h'
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h'))

/-! ### `φ` is not surjective -/

theorem q93 (n : ℕ) (R : Y n) (h : Dfun n R = oneM n) (z : X n) :
    2 ^ n ≤ (supp R z).card := by
  have hR : ∀ x y, R x y = (if x = y then 1 else 0) + 2 * R x (q114 n y) := by
    intro x y
    have := congrFun (congrFun h x) y
    simp only [Dfun, oneM] at this
    rw [← this]; ring
  have iter : ∀ (k : ℕ) (x : X n), R x z =
      (∑ j ∈ Finset.range k, 2 ^ j * (if x = (q114 n ^ j) z then 1 else 0)) +
        2 ^ k * R x ((q114 n ^ k) z) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, Finset.sum_range_succ, hR x ((q114 n ^ k) z), pow_succ' (q114 n) k,
        Equiv.Perm.mul_apply, pow_succ]
      ring
  have hinj : ∀ i j, i < 2 ^ n → j < 2 ^ n → (q114 n ^ i) z = (q114 n ^ j) z → i = j := by
    intro i j hi hj hij
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi hij.symm (by omega)).symm
    have e : (q114 n ^ (j - i)) ((q114 n ^ i) z) = (q114 n ^ i) z := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hij]
    rw [q30] at e
    have := Nat.eq_zero_of_dvd_of_lt e (by omega)
    omega
  have hmem : ∀ i < 2 ^ n, (q114 n ^ i) z ∈ supp R z := by
    intro i hi
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    have e := iter (2 ^ n) ((q114 n ^ i) z)
    rw [(q30 n z (2 ^ n)).mpr dvd_rfl, h0, mul_zero, add_zero] at e
    rw [Finset.sum_eq_single i] at e
    · simp only [↓reduceIte, mul_one] at e
      exact q12 i e.symm
    · intro j hj hji
      rw [if_neg]
      · ring
      · intro hc
        exact hji (hinj i j hi (Finset.mem_range.mp hj) hc).symm
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'
  calc 2 ^ n = ((Finset.range (2 ^ n)).image (fun i => (q114 n ^ i) z)).card := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj hij
        exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    _ ≤ (supp R z).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hmem i (Finset.mem_range.mp hi)

theorem φ_not_surjective : ¬ Function.Surjective φ := by
  intro hs
  obtain ⟨x, hx⟩ := hs ⟨gT, q112⟩
  have h1 : gD * (x : Amb) * gD⁻¹ = gT := by
    have := congrArg Subtype.val hx
    rwa [q133] at this
  have h2 : gD * (x : Amb) = gT * gD := by rw [← h1, inv_mul_cancel_right]
  obtain ⟨w, r, s, hxR, hxs⟩ := q47 x.2
  have h3 := congrArg (fun F : Amb => F s 0) h2
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply, gD, gT, q92, q66,
    Equiv.coe_addRight, zero_add] at h3
  rw [hxR, q43, zero_add] at h3
  have h4 := q93 s (r s) h3 ⟨List.replicate s false, List.length_replicate⟩
  have h5 := hxs s ⟨List.replicate s false, List.length_replicate⟩
  have h6 : s < 2 ^ s := Nat.lt_two_pow_self
  omega


/-! ## Residual finiteness of the ascending HNN extension -/

section HNN

open HNNExtension

variable {H : Type} [Group H] {B : Subgroup H} (e : (⊤ : Subgroup H) ≃* B)

theorem q82 (k : ℕ) (g : H) :
    ∃ b : H, (t : HNNExtension H ⊤ B e) ^ k * of g = of b * (t : HNNExtension H ⊤ B e) ^ k := by
  induction k with
  | zero => exact ⟨g, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    let z : (⊤ : Subgroup H) := ⟨b, trivial⟩
    refine ⟨e z, ?_⟩
    rw [pow_succ', mul_assoc, hb, ← mul_assoc, t_mul_of (φ := e) z, mul_assoc]

theorem q53 (x : HNNExtension H ⊤ B e) :
    ∃ i j : ℕ, ∃ g : H, (t : HNNExtension H ⊤ B e) ^ i * x = of g * (t : HNNExtension H ⊤ B e) ^ j := by
  induction x using HNNExtension.induction_on with
  | of g => exact ⟨0, 0, g, by simp⟩
  | t => exact ⟨0, 1, 1, by simp⟩
  | mul x y hx hy =>
    obtain ⟨i, j, g, hg⟩ := hx
    obtain ⟨k, l, h, hh⟩ := hy
    obtain ⟨u, hu⟩ := q82 e k g
    obtain ⟨v, hv⟩ := q82 e j h
    refine ⟨k + i, j + l, u * v, ?_⟩
    calc
      (t : HNNExtension H ⊤ B e) ^ (k + i) * (x * y)
          = (t : HNNExtension H ⊤ B e) ^ k * ((t : HNNExtension H ⊤ B e) ^ i * x) * y := by
            rw [pow_add]; group
      _ = ((t : HNNExtension H ⊤ B e) ^ k * of g) * (t : HNNExtension H ⊤ B e) ^ j * y := by
            rw [hg]; group
      _ = of u * ((t : HNNExtension H ⊤ B e) ^ (k + j) * y) := by
            rw [hu, pow_add]; group
      _ = of u * ((t : HNNExtension H ⊤ B e) ^ j * ((t : HNNExtension H ⊤ B e) ^ k * y)) := by
            rw [Nat.add_comm k j, pow_add]; group
      _ = of u * ((t : HNNExtension H ⊤ B e) ^ j * of h) * (t : HNNExtension H ⊤ B e) ^ l := by
            rw [hh]; group
      _ = of (u * v) * (t : HNNExtension H ⊤ B e) ^ (j + l) := by
            rw [hv, map_mul, pow_add]; group
  | inv x hx =>
    obtain ⟨i, j, g, hg⟩ := hx
    refine ⟨j, i, g⁻¹, ?_⟩
    have he : (t : HNNExtension H ⊤ B e) ^ j = (of g)⁻¹ * ((t : HNNExtension H ⊤ B e) ^ i * x) := by
      rw [hg]; group
    rw [he, map_inv]
    group

theorem hnn_rf
    (sep : ∀ g : H, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : H →* Q)
      (s : Q), (∀ a : (⊤ : Subgroup H), s * f a = f (e a : H) * s) ∧ f g ≠ 1) :
    ∀ x : HNNExtension H ⊤ B e, x ≠ 1 →
      ∃ N : Subgroup (HNNExtension H ⊤ B e), N.Normal ∧ N.FiniteIndex ∧ x ∉ N := by
  intro x hx
  obtain ⟨i, j, g, eq⟩ := q53 e x
  by_cases hij : i = j
  · subst j
    have hg : g ≠ 1 := by
      intro hg
      subst g
      simp at eq
      exact hx eq
    obtain ⟨Q, _, _, f, s, hs, hf⟩ := sep g hg
    let F := HNNExtension.lift f s hs
    refine ⟨F.ker, inferInstance, inferInstance, ?_⟩
    intro hk
    change F x = 1 at hk
    have he := congrArg F eq
    simp only [map_mul, map_pow, hk, mul_one, F, lift_t, lift_of] at he
    exact hf (by simpa using (mul_right_cancel (b := s ^ i) (a := f g) (c := 1)
      (by simpa using he.symm)))
  · let n := max i j + 1
    let s : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
    let f : H →* Multiplicative (ZMod n) := 1
    have hs (a : (⊤ : Subgroup H)) : s * f a = f (e a : H) * s := by simp [f]
    let F := HNNExtension.lift f s hs
    have : NeZero n := ⟨by dsimp [n]; omega⟩
    refine ⟨F.ker, inferInstance, inferInstance, ?_⟩
    intro hk
    change F x = 1 at hk
    have he := congrArg F eq
    simp only [map_mul, map_pow, hk, mul_one, F, lift_t, lift_of, f, MonoidHom.one_apply,
      one_mul] at he
    have hz := congrArg Multiplicative.toAdd he
    simp [s] at hz
    have hi : i < n := by dsimp [n]; omega
    have hj : j < n := by dsimp [n]; omega
    exact hij (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
      using congrArg ZMod.val hz)

end HNN

/-- The level-`n` quotients separate `G`, and conjugation by `D n` implements `φ` on them. -/
theorem sep_G : ∀ g : G, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q)
    (s : Q), (∀ a : (⊤ : Subgroup G),
      s * f a = f ((Subgroup.topEquiv.trans (MonoidHom.ofInjective φ_injective)) a : G) * s) ∧
      f g ≠ 1 := by
  intro g hg
  have hg' : (g : Amb) ≠ 1 := fun h => hg (Subtype.ext h)
  obtain ⟨n, hn⟩ : ∃ n, (g : Amb) n ≠ 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hg' (funext h)
  refine ⟨Equiv.Perm (Y n), inferInstance, inferInstance,
    (Pi.evalMonoidHom (fun n => Equiv.Perm (Y n)) n).comp G.subtype, D n, fun a => ?_, hn⟩
  change D n * ((a : G) : Amb) n = (gD * ((a : G) : Amb) * gD⁻¹) n * D n
  simp only [Pi.mul_apply, Pi.inv_apply, gD]
  group

end OMA428347

theorem OMA.solution : type_of% @OMA.S_mo_428347.main := by
  refine ⟨↥OMA428347.G, inferInstance, OMA428347.φ, OMA428347.φ_injective, ?_, ?_,
    OMA428347.φ_not_surjective, ?_⟩
  · have : Finite (OMA428347.S : Set OMA428347.Amb) := by
      simp only [OMA428347.S]
      infer_instance
    exact Group.closure_finite_fg OMA428347.S
  · intro g
    exact (Function.Injective.isOfFinOrder_iff (f := OMA428347.G.subtype)
      OMA428347.G.subtype_injective).mp (OMA428347.isOfFinOrder_of_mem g.2)
  · exact OMA428347.hnn_rf _ OMA428347.sep_G
