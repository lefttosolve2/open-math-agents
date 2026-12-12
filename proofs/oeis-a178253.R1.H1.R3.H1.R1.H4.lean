import OMAReductions.R_oeis_a178253_R1_H1_R3_H1_R1

/- A178253, H4. GearoidDC, following research note 2467179.
   Original statement by cjchaffin. Credit DevinWatson for R1, mythintios for the
   rank-one approach and xiaopengu114-lang for the large-coordinate reduction.
   Sort only to choose the degree. Reconstruct in the original coordinates.

   Each row in the certificate stores six bits per offset, high offsets first
   from the low end. All checked by kernel reduction. The untrusted table
   provides degrees only. Neither completeness nor parity is assumed. -/

/- Independent computation for the rank one certificate of @xiaopengu114-lang,
   A178253.R1.H1.R3.H1.R1.H4. Each sign coordinate is stored with bias 24. -/
namespace RankFour

def fac : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fac n

def coef (n a b c d : Nat) : Nat := fac n / (fac a * fac b * fac c * fac d)

def xr (f : Nat → Nat) : Nat → Nat
 | 0 => f 0
 | i+1 => xr f i ^^^ f (i+1)

def layer (m : Nat) (f : Nat → Nat → Nat → Nat → Nat) : Nat :=
 xr (fun i => xr (fun j => xr (fun k => f i j k (m-i-j-k)) (m-i-j)) (m-i)) m

def flip (n s a b c d : Nat) : Nat :=
 let A := a-24
 let B := b-24
 let C := c-24
 let D := d-24
 let E := 24-a
 let F := 24-b
 let G := 24-c
 let H := 24-d
 let h := A+B+C+D
 let edges := if n < h then 0 else
   layer (n-h) fun i j k l =>
     let x := coef n (i+A) (j+B) (k+C) (l+D)
     let y := coef n (i+E) (j+F) (k+G) (l+H)
     (x+(y <<< s)) ^^^ x ^^^ y
 let triples := if n < 2*h then 0 else
   layer (n-2*h) fun i j k l =>
     let x := coef n (i+2*A) (j+2*B) (k+2*C) (l+2*D)
     let y := coef n (i+A+E) (j+B+F) (k+C+G) (l+D+H)
     let z := coef n (i+2*E) (j+2*F) (k+2*G) (l+2*H)
     (x+(y <<< s)+(z <<< (2*s))) ^^^ (x+(y <<< s)) ^^^ (y+(z <<< s)) ^^^ y
 edges ^^^ triples

def central (n : Nat) : Nat := if n%4 = 0 then coef n (n/4) (n/4) (n/4) (n/4) else 0

def test (n s a b c d : Nat) : Bool :=
 let x := central n ^^^ flip n s a b c d
 (0 < n && n ≤ 36 && x < 2^160 && ((Nat.digits 2 x).sum % 2 == 1))

def row (a b c d : Nat) : Nat → Nat → Bool
 | 0, _ => true
 | s+1, w => test (w%64) s a b c d && row a b c d s (w/64)

end RankFour

namespace RankFour

def sweep (f : Nat → Bool) : Nat → Bool
 | 0 => f 0
 | i+1 => sweep f i && f (i+1)

def admissible (a b c d : Nat) : Bool :=
 (a+b+c+d == 96 && d ≤ c && c ≤ b && b ≤ a &&
 (a-24)+(b-24)+(c-24)+(d-24) ≤ 24 &&
 Nat.gcd (a-24) (Nat.gcd ((b-24)+(24-b)) ((c-24)+(24-c))) == 1)

def checkB (a b w : Nat) : Bool :=
 sweep (fun c =>
  let d := 96-a-b-c
  !admissible a b c d || row a b c d 42 ((w >>> (252*c)) % 2^252)) b

end RankFour

namespace RankFour

abbrev wt (x : ℕ) := (Nat.digits 2 x).sum

theorem short_chain (h n : ℕ) (hh : 14 ≤ h) (hn : n ≤ 36) : n < 3*h := by omega

theorem wt_step (x : ℕ) : wt x = x % 2 + wt (x/2) := by
  by_cases hx : x = 0
  · subst x
    rfl
  · unfold wt
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hx),List.sum_cons]

theorem weight_xor (x y : ℕ) : wt (x ^^^ y) % 2 = (wt x + wt y) % 2 := by
  by_cases h : x + y = 0
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst x y
    rfl
  have p := weight_xor (x/2) (y/2)
  have e := Nat.xor_mod_two_eq_one (a:=x) (b:=y)
  rw [wt_step (x ^^^ y), Nat.xor_div_two, wt_step x, wt_step y]
  omega
termination_by x+y
decreasing_by omega

-- Also used in the original R3 separation reduction, via Nat.digits_base_pow_mul.
theorem translate (x k : ℕ) : wt (2^k*x) = wt x := by
  by_cases hx : x = 0
  · simp [hx]
  unfold wt
  rw [Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero hx)]
  simp

theorem sweep_get {f : ℕ → Bool} {i j : ℕ} (h : sweep f i = true) (le : j ≤ i) :
    f j = true := by
  induction i with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact h
  | succ i ih =>
    rw [sweep, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le le with he|hl
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

theorem row_get {a b c d k w s : ℕ} (h : row a b c d k w = true) (lt : s < k) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ wt (central n ^^^ flip n s a b c d) % 2 = 1 := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [row, Bool.and_eq_true] at h
    by_cases e : s = k
    · subst s
      have m := h.1
      simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at m
      exact ⟨w%64,m.1.1.1,m.1.1.2,m.2⟩
    exact ih h.2 (by omega)

def Fits (a b : ℕ) : Prop := ∃ w, checkB a b w = true

theorem carry_witness {a b c d s : ℕ} (ab : Fits a b)
    (ok : admissible a b c d = true) (hs : s < 42) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ wt (central n ^^^ flip n s a b c d) % 2 = 1 := by
  obtain ⟨w, hw⟩ := ab
  have ho := ok
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
  have eq : 96-a-b-c = d := by omega
  unfold checkB at hw
  have hc := sweep_get hw (show c ≤ b by omega)
  simp only [eq,ok,Bool.not_true,Bool.false_or] at hc
  exact row_get hc hs

theorem up {p : ℕ → Prop} {k : ℕ} (h : ∀ i ≤ k, p i) (t : p (k+1)) :
    ∀ i ≤ k+1, p i := by
  intro i hi
  by_cases e : i = k+1
  · exact e.symm ▸ t
  exact h i (by omega)

theorem first {p : ℕ → Prop} (h : p 0) : ∀ i ≤ 0, p i := by
  intro i hi
  have e : i = 0 := by omega
  exact e.symm ▸ h

end RankFour

namespace RankFour

theorem primitive (u v : ℕ × ℕ × ℕ) (hu : u.1 + u.2.1 + u.2.2 ≤ 24)
    (hv : v.1 + v.2.1 + v.2.2 ≤ 24) (hne : u ≠ v) (d : ℤ) :
    let x := (u.1:ℤ) - v.1
    let y := (u.2.1:ℤ) - v.2.1
    let z := (u.2.2:ℤ) - v.2.2
    let g := Int.gcd (Int.gcd x y : ℤ) z
    let e : ℤ := if d < 0 then 1 else -1
    let a := max (max (e*x) (e*y)) (max (e*z) (-e*(x+y+z)))
    13*(g:ℤ) < a → g = 1 ∧ 14 ≤ a ∧ a ≤ 24 := by
  rcases u with ⟨i,j,k⟩
  rcases v with ⟨i',j',k'⟩
  simp only [ne_eq, Prod.mk.injEq] at hne
  dsimp only at hu hv ⊢
  have hn : Int.gcd (Int.gcd ((i:ℤ)-i') ((j:ℤ)-j') : ℤ) ((k:ℤ)-k') ≠ 0 := by
    simp only [ne_eq, Int.gcd_eq_zero_iff, Int.natCast_eq_zero]
    omega
  split <;> simp only [neg_neg, one_mul, neg_mul] <;> omega

theorem bezout3 (x y z : ℤ) (hg : Int.gcd (Int.gcd x y : ℤ) z = 1) :
    ∃ a b c : ℤ, x*a+y*b+z*c = 1 := by
  refine ⟨Int.gcdA x y * Int.gcdA (Int.gcd x y) z,
    Int.gcdB x y * Int.gcdA (Int.gcd x y) z, Int.gcdB (Int.gcd x y) z, ?_⟩
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← Int.gcd_eq_gcd_ab, ← Int.gcd_eq_gcd_ab, hg]
  rfl

theorem integral_line (x y z p q r : ℤ) (hg : Int.gcd (Int.gcd x y : ℤ) z = 1)
    (h : ∃ l k : ℤ, l ≠ 0 ∧ l*p = k*x ∧ l*q = k*y ∧ l*r = k*z) :
    ∃ t : ℤ, p = t*x ∧ q = t*y ∧ r = t*z := by
  obtain ⟨l,k,hl,hp,hq,hr⟩ := h
  obtain ⟨a,b,c,hb⟩ := bezout3 x y z hg
  have ht : l * (p*a+q*b+r*c) = k := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hp, hq, hr,
      mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add, hb, mul_one]
  refine ⟨p*a+q*b+r*c, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hl
    rw [← mul_assoc, ht, hp]
  · apply mul_left_cancel₀ hl
    rw [← mul_assoc, ht, hq]
  · apply mul_left_cancel₀ hl
    rw [← mul_assoc, ht, hr]

end RankFour

namespace RankFour

def edge (s x y : ℕ) : ℕ := (x+(y <<< s)) ^^^ x ^^^ y
def triple (s x y z : ℕ) : ℕ :=
  (x+(y <<< s)+(z <<< (2*s))) ^^^ (x+(y <<< s)) ^^^ (y+(z <<< s)) ^^^ y

theorem triple_telescopes (s x y z : ℕ) :
    x ^^^ y ^^^ z ^^^ edge s x y ^^^ edge s y z ^^^ triple s x y z =
    x+(y <<< s)+(z <<< (2*s)) := by
  unfold edge triple
  let u := x+(y <<< s)
  let v := y+(z <<< s)
  let w := x+(y <<< s)+(z <<< (2*s))
  calc
    _ = (x ^^^ x) ^^^ (y ^^^ y) ^^^ (y ^^^ y) ^^^ (z ^^^ z) ^^^
        (u ^^^ u) ^^^ (v ^^^ v) ^^^ w := by unfold u v w; ac_rfl
    _ = w := by simp

theorem pair_telescopes (s x y : ℕ) :
    x ^^^ y ^^^ edge s x y = x+(y <<< s) := by
  unfold edge
  calc
    _ = (x ^^^ x) ^^^ (y ^^^ y) ^^^ (x+(y <<< s)) := by ac_rfl
    _ = _ := by simp

end RankFour

namespace RankFour

abbrev Quad := ℕ × ℕ × ℕ × ℕ
abbrev Tri := ℕ × ℕ × ℕ
abbrev Gr := Tri × List (Tri × ℕ)
def mass (x : Quad) := x.1+x.2.1+x.2.2.1+x.2.2.2
def dropLast (x : Quad) : Tri := (x.1,x.2.1,x.2.2.1)
def multinomial (n : ℕ) (x : Quad) := coef n x.1 x.2.1 x.2.2.1 x.2.2.2
def weight (n : ℕ) (x : Tri) := n.choose x.2.2 * (n-x.2.2).choose x.2.1 *
  (n-x.2.2-x.2.1).choose x.1
def box (m : ℕ) : List Quad := (List.range (m+1)).flatMap fun i =>
  (List.range (m-i+1)).flatMap fun j =>
    (List.range (m-i-j+1)).map fun k => (i,j,k,m-i-j-k)
def terms (n : ℕ) := (List.range (n+1)).flatMap fun k =>
  (List.range (n-k+1)).flatMap fun j => (List.range (n-k-j+1)).map fun i => (i,j,k)

theorem enumerate (m : ℕ) (x : Quad) : x ∈ box m ↔ mass x = m := by
  rcases x with ⟨i,j,k,l⟩
  simp only [box,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,mass]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,eq⟩
    omega
  · intro h
    exact ⟨i,by omega,j,by omega,k,by omega,rfl,rfl,rfl,by omega⟩

theorem indexed_nodup {α : Type} (m : ℕ) (f : ℕ → List α) (g : α → ℕ)
    (hi : ∀ i, ∀ x ∈ f i, g x = i) (hd : ∀ i, (f i).Nodup) :
    ((List.range m).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => hd i, ?_⟩
  apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=m))
  intro i j _ _ ne
  exact List.disjoint_left.mpr fun {x} hx hy => ne ((hi i x hx).symm.trans (hi j x hy))

theorem box_nd (m : ℕ) : (box m).Nodup := by
  unfold box
  apply indexed_nodup _ _ (fun x => x.1)
  · intro i x hx
    simp only [List.mem_flatMap,List.mem_map] at hx
    obtain ⟨j,_,k,_,rfl⟩ := hx
    rfl
  intro i
  apply indexed_nodup _ _ (fun x => x.2.1)
  · intro j x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    rfl
  intro j
  exact List.Nodup.map (by intro a b h; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1)
    List.nodup_range

theorem term_perm (n : ℕ) : ((box n).map dropLast).Perm (terms n) := by
  have t : terms n = (box n).map (fun x => (x.2.2.1,x.2.1,x.1)) := by
    simp only [terms,box,List.map_flatMap,List.map_map,Function.comp_def]
  rw [t]
  apply (List.perm_ext_iff_of_nodup (List.Nodup.map_on _ (box_nd n))
    (List.Nodup.map_on _ (box_nd n))).mpr
  · rintro ⟨i,j,k⟩
    simp only [List.mem_map,enumerate]
    constructor
    · rintro ⟨⟨a,b,c,d⟩,hm,h⟩
      simp only [mass,dropLast,Prod.mk.injEq] at *
      exact ⟨(k,j,i,d),by dsimp only; omega,⟨rfl,rfl,rfl⟩⟩
    · rintro ⟨⟨a,b,c,d⟩,hm,h⟩
      simp only [mass,Prod.mk.injEq] at *
      exact ⟨(i,j,k,d),by dsimp only; omega,rfl⟩
  all_goals
    rintro ⟨a,b,c,d⟩ ha ⟨i,j,k,l⟩ hb h
    simp only [enumerate,mass,dropLast,Prod.mk.injEq] at *
    omega

def xs {α : Type} (L : List α) (f : α → ℕ) := L.foldr (fun a z => f a ^^^ z) 0

theorem xs_perm {α : Type} {L R : List α} (p : L.Perm R) (f : α → ℕ) :
    xs L f = xs R f := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun z => f a ^^^ z) ih
  | swap x y l =>
    change f y ^^^ (f x ^^^ xs l f) = f x ^^^ (f y ^^^ xs l f)
    ac_rfl
  | trans _ _ h g => exact h.trans g

theorem xs_map {α β : Type} (L : List α) (f : α → β) (g : β → ℕ) :
    xs (L.map f) g = xs L (fun x => g (f x)) := by simp [xs,List.foldr_map]

theorem xs_append {α : Type} (L R : List α) (f : α → ℕ) :
    xs (L++R) f = xs L f ^^^ xs R f := by
  induction L with
  | nil => simp [xs]
  | cons a l h => simp only [xs,List.cons_append,List.foldr_cons,Nat.xor_assoc] at *; rw [h]

theorem xs_flat {α β : Type} (L : List α) (f : α → List β) (g : β → ℕ) :
    xs (L.flatMap f) g = xs L (fun x => xs (f x) g) := by
  induction L with
  | nil => rfl
  | cons a l h => rw [List.flatMap_cons, xs_append,h]; rfl

theorem xs_range (n : ℕ) (f : ℕ → ℕ) : xs (List.range (n+1)) f = xr f n := by
  induction n with
  | zero => simp [xs,xr]
  | succ n ih => rw [List.range_succ, xs_append, ih, xr]; simp [xs]

theorem xs_box (n : ℕ) (f : Quad → ℕ) :
    xs (box n) f = layer n (fun a b c d => f (a,b,c,d)) := by
  simp only [box,layer,xs_flat,xs_map,xs_range]

theorem xs_add {α : Type} (L : List α) (f g : α → ℕ) :
    xs L (fun x => f x ^^^ g x) = xs L f ^^^ xs L g := by
  induction L with
  | nil => simp [xs]
  | cons a l ih =>
    change (f a ^^^ g a) ^^^ xs l _ = (f a ^^^ xs l f) ^^^ (g a ^^^ xs l g)
    rw [ih]
    ac_rfl

theorem xs_congr {α : Type} {L : List α} {f g : α → ℕ} (h : ∀ x ∈ L, f x = g x) :
    xs L f = xs L g := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    exact congrArg₂ (fun x y : ℕ => x ^^^ y) h.1 (ih h.2)

theorem xs_parity {α : Type} (L : List α) (f : α → ℕ) :
    (L.map (fun x => wt (f x))).sum % 2 = wt (xs L f) % 2 := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    change _ = wt (f a ^^^ xs l f) % 2
    rw [weight_xor]
    omega
end RankFour

namespace RankFour
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem center_all : sweep (fun n => layer n (coef n) == central n) 36 = true := by decide +kernel
theorem center (n : ℕ) (hn : n ≤ 36) : layer n (coef n) = central n := by
  have hh := sweep_get center_all hn
  exact eq_of_beq hh
end RankFour

namespace RankFour

def pos (w : Quad) : Quad := (w.1-24,w.2.1-24,w.2.2.1-24,w.2.2.2-24)
def neg (w : Quad) : Quad := (24-w.1,24-w.2.1,24-w.2.2.1,24-w.2.2.2)
def plus (x y : Quad) : Quad := (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)
def minus (x y : Quad) : Quad := (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)
def Valid (w : Quad) := mass (pos w) = mass (neg w) ∧ 14 ≤ mass (pos w)
def go (p q x : Quad) := plus (minus x p) q

theorem plus_mass (x y : Quad) : mass (plus x y) = mass x + mass y := by
  simp only [plus,mass]; omega

theorem plus_right (x y : Quad) : y ≤ plus x y := by
  simp only [Prod.le_def,plus]; omega

theorem sub_back (x y : Quad) (h : y ≤ x) : plus (minus x y) y = x := by
  rcases x with ⟨a,b,c,d⟩
  simp only [minus,plus,Prod.mk.injEq,Prod.le_def] at *
  omega

theorem plus_back (x y : Quad) : minus (plus x y) y = x := by
  simp [plus,minus]

theorem go_back {x p : Quad} (q : Quad) (h : p ≤ x) : go q p (go p q x) = x := by
  unfold go
  rw [plus_back,sub_back x p h]

theorem go_mass {x p q : Quad} (he : mass p = mass q) (h : p ≤ x) :
    mass (go p q x) = mass x := by
  rw [go,plus_mass,← he,← plus_mass,sub_back x p h]

theorem mass_le {x p : Quad} (h : p ≤ x) : mass p ≤ mass x := by
  simp only [Prod.le_def,mass] at *; omega

def Apart (p q : Quad) := (p.1 = 0 ∨ q.1 = 0) ∧ (p.2.1 = 0 ∨ q.2.1 = 0) ∧
  (p.2.2.1 = 0 ∨ q.2.2.1 = 0) ∧ (p.2.2.2 = 0 ∨ q.2.2.2 = 0)
theorem apart (w : Quad) : Apart (pos w) (neg w) := by
  simp only [Apart,pos,neg]; omega

theorem Apart.rev {p q : Quad} (h : Apart p q) : Apart q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

theorem twice {p q x : Quad} (h : Apart p q) :
    p ≤ go p q x ↔ plus p p ≤ x := by
  simp only [Apart,Prod.le_def,go,plus,minus] at *
  omega

theorem twice_go {p q x : Quad} (_h : Apart p q) (hm : plus p p ≤ x) :
    go p q (go p q x) = go (plus p p) (plus q q) x := by
  simp only [Prod.le_def,go,plus,minus,Prod.mk.injEq] at *
  omega

theorem stop_three {p q x : Quad} (h : Apart p q) (hp : 14 ≤ mass p)
    (hx : mass x ≤ 36) : ¬ p ≤ go p q (go p q x) := by
  rw [twice h]
  intro ht
  have hh : plus (plus p p) p ≤ x := by
    simp only [Apart,Prod.le_def,go,plus,minus] at *
    omega
  have hl := mass_le hh
  rw [plus_mass,plus_mass] at hl
  omega

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ]

theorem coefficient (n : ℕ) (x : Quad) (h : mass x = n) :
    multinomial n x = weight n (dropLast x) := by
  rcases x with ⟨i,j,k,l⟩
  simp only [mass] at h
  simp only [multinomial,coef,fac_eq,weight,dropLast]
  have hi := Nat.choose_mul_factorial_mul_factorial (show i ≤ n-k-j by omega)
  rw [show n-k-j-i=l by omega] at hi
  have hj := Nat.choose_mul_factorial_mul_factorial (show j ≤ n-k by omega)
  have hk := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  apply (Nat.div_eq_of_eq_mul_left (by positivity : 0 < i.factorial * j.factorial * k.factorial * l.factorial))
  calc
    _ = n.choose k * k.factorial * ((n-k).choose j * j.factorial *
        ((n-k-j).choose i * i.factorial * l.factorial)) := by rw [hi,hj,hk]
    _ = _ := by ac_rfl

theorem small (n : ℕ) (x : Quad) (hn : n ≤ 36) : multinomial n x ≤ 2^150 := by
  unfold multinomial coef
  apply le_trans (Nat.div_le_self _ _)
  rw [fac_eq]
  exact le_trans (Nat.factorial_le hn) (by decide +kernel)

end RankFour

namespace RankFour

def roots (w : Quad) (n : ℕ) := (box n).filter (fun x => decide (¬neg w ≤ x))
def chain (w x : Quad) : List Quad :=
  let p := pos w
  let q := neg w
  let y := go p q x
  if p ≤ x then if p ≤ y then [x,y,go p q y] else [x,y] else [x]

theorem root_iff (w x : Quad) (n : ℕ) :
    x ∈ roots w n ↔ mass x = n ∧ ¬ neg w ≤ x := by
  simp [roots,enumerate]

theorem root_nd (w : Quad) (n : ℕ) : (roots w n).Nodup :=
  (box_nd n).filter _

theorem on_chain (w x z : Quad) : z ∈ chain w x ↔
    z = x ∨ (pos w ≤ x ∧ (z = go (pos w) (neg w) x ∨
    pos w ≤ go (pos w) (neg w) x ∧ z = go (pos w) (neg w) (go (pos w) (neg w) x))) := by
  unfold chain
  dsimp only
  split_ifs <;> simp_all

theorem go_in (p q x : Quad) : q ≤ go p q x := plus_right _ _

theorem chain_nd {w x : Quad} (hr : ¬neg w ≤ x) : (chain w x).Nodup := by
  have hn : ∀ z, x ≠ go (pos w) (neg w) z := by
    intro z eq
    exact hr (eq.symm ▸ go_in _ _ _)
  unfold chain
  dsimp only
  split_ifs with h k
  · have ne : go (pos w) (neg w) x ≠ go (pos w) (neg w) (go (pos w) (neg w) x) := by
      intro eq
      have e := congrArg (go (neg w) (pos w)) eq
      rw [go_back _ h, go_back _ k] at e
      exact hn x e
    simp [hn,ne]
  · simp [hn]
  · simp

def source (w z : Quad) :=
  let r := go (neg w) (pos w) z
  if neg w ≤ z then if neg w ≤ r then go (neg w) (pos w) r else r else z

theorem origin {w x z : Quad} (hr : ¬neg w ≤ x) (h : z ∈ chain w x) :
    source w z = x := by
  rcases (on_chain w x z).mp h with rfl | ⟨hx,rfl | ⟨hy,rfl⟩⟩
  · simp [source,hr]
  · simp only [source, if_pos (go_in _ _ _),go_back _ hx,if_neg hr]
  · simp only [source, if_pos (go_in _ _ _),go_back _ hy,go_back _ hx]

theorem group_nd (w : Quad) (n : ℕ) : ((roots w n).flatMap (chain w)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x hx => chain_nd ((root_iff _ _ _).mp hx).2,?_⟩
  apply List.Pairwise.imp_of_mem _ (root_nd w n)
  intro x y hx hy ne
  apply List.disjoint_left.mpr
  intro z h k
  exact ne ((origin ((root_iff _ _ _).mp hx).2 h).symm.trans
    (origin ((root_iff _ _ _).mp hy).2 k))

theorem grouped (w : Quad) (n : ℕ) (h : Valid w) (hn : n ≤ 36) :
    List.Perm ((roots w n).flatMap (chain w)) (box n) := by
  apply (List.perm_ext_iff_of_nodup (group_nd w n) (box_nd n)).mpr
  intro z
  simp only [List.mem_flatMap, root_iff, on_chain, enumerate]
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl | ⟨hp,rfl | ⟨hq,rfl⟩⟩⟩
    · exact hx
    · exact (go_mass h.1 hp).trans hx
    · exact (go_mass h.1 hq).trans ((go_mass h.1 hp).trans hx)
  intro hz
  by_cases ht : neg w ≤ z
  · let r := go (neg w) (pos w) z
    have hr : mass r = n := (go_mass h.1.symm ht).trans hz
    have er : go (pos w) (neg w) r = z := go_back _ ht
    have pr : pos w ≤ r := go_in _ _ _
    by_cases hk : neg w ≤ r
    · let u := go (neg w) (pos w) r
      have hu : mass u = n := (go_mass h.1.symm hk).trans hr
      have eu : go (pos w) (neg w) u = r := go_back _ hk
      have hu' : ¬neg w ≤ u :=
        stop_three (apart w).rev (h.1 ▸ h.2) (hz ▸ hn : mass z ≤ 36)
      refine ⟨u,⟨hu,hu'⟩,.inr ⟨go_in _ _ _,.inr ?_⟩⟩
      rw [eu,er]
      exact ⟨pr,rfl⟩
    · exact ⟨r,⟨hr,hk⟩,.inr ⟨pr,.inl er.symm⟩⟩
  · exact ⟨z,⟨hz,ht⟩,.inl rfl⟩
end RankFour

namespace RankFour

theorem xs_mask (L : List Quad) (p : Quad) (f : Quad → ℕ) :
    xs L (fun x => if p ≤ x then f x else 0) = xs (L.filter (fun x => decide (p ≤ x))) f := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    change (if p ≤ a then f a else 0) ^^^ xs l _ = _
    by_cases h : p ≤ a <;> simp only [h, ↓reduceIte,ih,List.filter_cons,decide_true,decide_false,
      Bool.false_eq_true,Nat.zero_xor]; rfl

theorem shifted (n : ℕ) (p : Quad) (f : Quad → ℕ) :
    xs (box n) (fun x => if p ≤ x then f x else 0) =
    if n < mass p then 0 else xs (box (n-mass p)) (fun r => f (plus r p)) := by
  rw [xs_mask]
  split
  next h =>
    have he : (box n).filter (fun x => decide (p ≤ x)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      simp only [List.mem_filter,enumerate,decide_eq_true_eq] at hx
      have := mass_le hx.2
      omega
    rw [he]; rfl
  next h =>
    rw [← xs_map (box _) (fun r => plus r p) f]
    apply xs_perm
    apply (List.perm_ext_iff_of_nodup ((box_nd n).filter _)
      (List.Nodup.map _ (box_nd _))).mpr
    · intro x
      simp only [List.mem_filter,decide_eq_true_eq,List.mem_map,enumerate]
      constructor
      · rintro ⟨hm,hp⟩
        have hh := sub_back x p hp
        have ht := plus_mass (minus x p) p
        rw [hh] at ht
        exact ⟨minus x p,by omega,hh⟩
      · rintro ⟨r,hr,rfl⟩
        exact ⟨by rw [plus_mass]; omega,plus_right _ _⟩
    · intro a b eq
      have hh := congrArg (fun z => minus z p) eq
      simpa only [plus_back] using hh

def pairAt (n s : ℕ) (p q r : Quad) :=
  edge s (multinomial n (plus r p)) (multinomial n (plus r q))
def tripleAt (n s : ℕ) (p q r : Quad) :=
  triple s (multinomial n (plus r (plus p p))) (multinomial n (plus (plus r p) q))
    (multinomial n (plus r (plus q q)))
def total (n s : ℕ) (w : Quad) :=
  let p := pos w
  let q := neg w
  let h := mass p
  central n ^^^ ((if n < h then 0 else xs (box (n-h)) (pairAt n s p q)) ^^^
    (if n < 2*h then 0 else xs (box (n-2*h)) (tripleAt n s p q)))

theorem total_eq (n s a b c d : ℕ) :
    total n s (a,b,c,d) = central n ^^^ flip n s a b c d := by
  simp only [total,xs_box,flip,pairAt,tripleAt,edge,triple,pos,neg,plus,multinomial,mass,two_mul]

def contribution (n s : ℕ) (p q x : Quad) :=
  multinomial n x ^^^
    ((if p ≤ x then pairAt n s p q (minus x p) else 0) ^^^
     (if plus p p ≤ x then tripleAt n s p q (minus x (plus p p)) else 0))

theorem total_box (n s : ℕ) (w : Quad) (hn : n ≤ 36) :
    xs (box n) (contribution n s (pos w) (neg w)) = total n s w := by
  unfold contribution total
  dsimp only
  rw [xs_add, xs_add]
  have hc : xs (box n) (multinomial n) = central n := by
    rw [xs_box]; exact center n hn
  rw [hc, shifted n (pos w) (fun x => pairAt n s (pos w) (neg w) (minus x (pos w))),
    shifted n (plus (pos w) (pos w))
      (fun x => tripleAt n s (pos w) (neg w) (minus x (plus (pos w) (pos w))))]
  simp only [plus_back,plus_mass,two_mul]

theorem mid {p q x : Quad} (h : plus p p ≤ x) :
    plus (plus (minus x (plus p p)) p) q = go p q x := by
  simp only [Prod.le_def,go,plus,minus,Prod.mk.injEq] at *
  omega

theorem contribution_eq (n s : ℕ) (p q x : Quad) (h : Apart p q) :
    let m := multinomial n
    let y := go p q x
    let z := go p q y
    contribution n s p q x = m x ^^^
      ((if p ≤ x then edge s (m x) (m y) else 0) ^^^
       (if p ≤ y then triple s (m x) (m y) (m z) else 0)) := by
  dsimp only [contribution]
  simp only [twice h]
  split_ifs with h1 h2 h2
  · rw [pairAt,tripleAt,sub_back _ _ h1,sub_back _ _ h2,mid h2,twice_go h h2]
    rfl
  · rw [pairAt,sub_back _ _ h1]
    rfl
  · exact False.elim (h1 (le_trans (plus_right p p) h2))
  · rfl
end RankFour

namespace RankFour

def bundle (s : ℕ) (w x : Quad) : Gr :=
  let p := pos w
  let q := neg w
  let y := go p q x
  (dropLast x, (dropLast x,0) ::
    if p ≤ x then (dropLast y,s) ::
      (if p ≤ y then [(dropLast (go p q y),2*s)] else []) else [])

def val (n : ℕ) (g : Gr) := (g.2.map fun t => 2^t.2 * weight n t.1).sum

theorem bundle_list (s : ℕ) (w x : Quad) :
    (bundle s w x).2.map Prod.fst = (chain w x).map dropLast := by
  dsimp only [bundle,chain]
  split_ifs <;> rfl

theorem bundle_perm (n s : ℕ) (w : Quad) (h : Valid w) (hn : n ≤ 36) :
    (((roots w n).map (bundle s w)).flatMap fun g => g.2.map Prod.fst).Perm (terms n) := by
  have pm := ((grouped w n h hn).map dropLast).trans (term_perm n)
  rw [List.map_flatMap] at pm
  simp only [List.flatMap_map,bundle_list]
  exact pm

theorem no_next {p q x : Quad} (ha : Apart p q) (h : ¬ p ≤ x) :
    ¬ p ≤ go p q x := fun hg => h (le_trans (plus_right p p) ((twice ha).mp hg))

def packed (n s : ℕ) (w x : Quad) :=
  let y := go (pos w) (neg w) x
  let z := go (pos w) (neg w) y
  let m := multinomial n
  if pos w ≤ x then
    if pos w ≤ y then m x + (m y <<< s) + (m z <<< (2*s))
    else m x + (m y <<< s)
  else m x

theorem bundle_cost (n s : ℕ) (w x : Quad) (h : Valid w) (hx : mass x = n) :
    val n (bundle s w x) = packed n s w x := by
  dsimp only [val,bundle,packed]
  split_ifs with hp hq
  · have hy := (go_mass h.1 hp).trans hx
    have hz := (go_mass h.1 hq).trans hy
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      pow_zero,one_mul,coefficient _ _ hx,coefficient _ _ hy,coefficient _ _ hz,Nat.shiftLeft_eq]
    ac_rfl
  · have hy := (go_mass h.1 hp).trans hx
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      pow_zero,one_mul,coefficient _ _ hx,coefficient _ _ hy,Nat.shiftLeft_eq]
    ac_rfl
  · simp [coefficient _ _ hx]

theorem bundle_xor (n s : ℕ) (w x : Quad) (h : Valid w) (hx : mass x ≤ 36) :
    xs (chain w x) (contribution n s (pos w) (neg w)) = packed n s w x := by
  have ha := apart w
  have stop := stop_three ha h.2 hx
  have stop' := no_next ha stop
  dsimp only [chain,packed]
  split_ifs with hp hq
  · simp only [xs,List.foldr_cons,List.foldr_nil,contribution_eq _ _ _ _ _ ha,
      if_pos hp,if_pos hq,if_neg stop,if_neg stop',Nat.xor_zero]
    rw [← triple_telescopes]
    ac_rfl
  · simp only [xs,List.foldr_cons,List.foldr_nil,contribution_eq _ _ _ _ _ ha,
      if_pos hp,if_neg hq,if_neg stop,Nat.xor_zero]
    rw [← pair_telescopes]
    ac_rfl
  · have hh := no_next ha hp
    simp only [xs,List.foldr_cons,List.foldr_nil,contribution_eq _ _ _ _ _ ha,
      if_neg hp,if_neg hh,Nat.xor_zero]

theorem packed_small (n s : ℕ) (w x : Quad) (hn : n ≤ 36) (hs : s < 42) :
    packed n s w x < 2^1024 := by
  have bound : ∀ a : Quad, ∀ b : ℕ, b ≤ 82 → (multinomial n a <<< b) ≤ 2^150 * 2^82 := by
    intro a b hb
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul (small n a hn) (Nat.pow_le_pow_right (by decide) hb)
  let y := go (pos w) (neg w) x
  have hx := small n x hn
  have hy := bound y s (by omega)
  have hz := bound (go (pos w) (neg w) y) (2*s) (by omega)
  dsimp only [y] at hy hz
  dsimp only [packed]
  split_ifs <;> omega

theorem bundle_parity (n s : ℕ) (w : Quad) (h : Valid w) (hn : n ≤ 36)
    (ht : wt (total n s w) % 2 = 1) :
    Odd ((((roots w n).map (bundle s w)).map fun g => wt (val n g)).sum) := by
  rw [Nat.odd_iff, xs_parity _ (val n), xs_map]
  rw [← total_box n s w hn, ← xs_perm (grouped w n h hn), xs_flat] at ht
  have e : xs (roots w n) (fun x => val n (bundle s w x)) =
      xs (roots w n) (fun x => xs (chain w x) (contribution n s (pos w) (neg w))) := by
    apply xs_congr
    intro x hx
    have hm := ((root_iff _ _ _).mp hx).1
    rw [bundle_cost n s w x h hm,bundle_xor n s w x h (hm.le.trans hn)]
  rw [e]
  exact ht
end RankFour

namespace RankFour
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_0 : checkB 38 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_1 : checkB 38 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_2 : checkB 38 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_3 : checkB 38 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_4 : checkB 38 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_5 : checkB 38 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_6 : checkB 38 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_7 : checkB 38 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_8 : checkB 38 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_9 : checkB 38 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_10 : checkB 38 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_11 : checkB 38 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_12 : checkB 38 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_13 : checkB 38 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_14 : checkB 38 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_15 : checkB 38 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_16 : checkB 38 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_17 : checkB 38 17 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_18 : checkB 38 18 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_19 : checkB 38 19 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_20 : checkB 38 20 0x3cf4905125114935525135155145155555565995975d8619618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_21 : checkB 38 21 0x40f4514904d14d15134d24d35145555575d86186576986186186186186186183d03cf4504514515134954d35145d45555576966195d969861861861861861848f4904525114524924934d44d55955155955d659f5d7619618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_22 : checkB 38 22 0x3cf3d14124514934924d26d34d455a65559661c65b6186586186186186186180000000000000000000000000000000000000000000000000000000000000003d23cf4144514d34934975134d55555156d6616598617658618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_23 : checkB 38 23 0x4103d04144934584944935545545545566175da5da61861d6186186186186184103cf4124515134924934d44d85155965986966595d861a61861861861861840f44f4124524926534974d34d55175575d85975d75d96586186186186186183cf40f4124524934924945135555575555965d95d95d871861861861861861844f3d04125114534934935144d75545555586965975d76586186186186186183d03cf4114514935124d25536135145155575d659a618698618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_24 : checkB 38 24 0x4133cf4914554916535524d34d561c51655859759865761a61861861861861800000000000000000000000000000000000000000000000000000000000000040f4104104d14514934975145945555555575985d75d76186186186186186180000000000000000000000000000000000000000000000000000000000000003cf3cf4125914544935944d34d4514655598716597618658618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_25 : checkB 38 25 0x4525524904904515915124d24d355451759659c6175d761861861861861861844f40f4904d04d14915125126135d45155966185986576186186186186186185504d04914d24934534924d25934d65145d555b5d75d95dc61861861861861841040f4d14524524985134d951351455455855a5996585db61861861861861840f3cf4104514554d24d25144d45165155565966d85d76986186186186186183cf3cf4104514534d25125544d55146575565965d76186186186186186186184904904144924924924925d55545d651559559b59761765861861861861861849140f4134514545544944934d46145155556965975d76d861861861861861840f4114114554525134d649455451459561759765761c618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_26 : checkB 38 26 0x4d25124534534524524925125134d55146955566165dc5d96186186186186180000000000000000000000000000000000000000000000000000000000000004114114924564544534925d24d34d55145955565975d75d96186186186186180000000000000000000000000000000000000000000000000000000000000004114914524d14934d34d25545955555545d655759675861a6186186186186180000000000000000000000000000000000000000000000000000000000000004124114515154944d75d255351451551559559759769761c6186186186186180000000000000000000000000000000000000000000000000000000000000004514514524d24925124934944d55545175956165d8657658618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_27 : checkB 38 27 0x59f5555545565555175155545545545555955d65d66195d86586186186186185145135935167544d65144d64d45556145965565967195d86d86186186186185134d34934d25125124d24d35535545545565566166175da6186186186186184925114916114914d24924d34d45955155d85975d65d865a6186186186186184915124d34914914d24925164d45575155575975d75db5da6186186186186184935134524524925925125545535145945565577575d75da6186186186186185d84525124554924d24d55134d55185d459855859669861a6186186186186184514534514524d34d24d35545155145585555976565da5d86186186186186184d15514d44565585924d55135145575965575975d75d96186186186186186184534524d14d26145124d34d65185555165955975975d861a6186186186186184524524534535d34934944dc4d45955165956966575d76586186186186186184524514514514934d54935554d55146155565965d75d7698618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_28 : checkB 38 28 0x5d66155d55975575d755859659559559559759d5986176586586186186186180000000000000000000000000000000000000000000000000000000000000005144d94d45185535156535535145565155575d669e5d861c6186186186186180000000000000000000000000000000000000000000000000000000000000004d54d44944924934934d35145546145966185d85975d761a6186186186186180000000000000000000000000000000000000000000000000000000000000005524d25524934d55144d35135155565155565da5986176586186186186186180000000000000000000000000000000000000000000000000000000000000005154924d45124d34d54d35165945da6955d75d659b6d76186186186186186180000000000000000000000000000000000000000000000000000000000000004934d26135125144d35544d45155545555966166595d86986186186186186180000000000000000000000000000000000000000000000000000000000000005534d24925524965535995145955195565d661a5d885b6d8618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_29 : checkB 38 29 0x61861861869861b6186986586587d86586586586d86986186186186186186186595d861779761769a7576196176986d761861b5d86d86216186186186186186175da5d65d859b7565d65d75975d75986175976195d96186586186186186185d75d65575956555d75965565575565955976166185d761865861861861861859755651651555961459a5945d45555d55595965d87177d96186186186186185545135944d84d55d35535155d46165955566966195d76186186186186186185144d44d54d55535134d65d95155555566175965db5d861a6186186186186184d44d34d34d44d34d44d55555175985565d65976185d761a6186186186186184d451759351a5954d35d35145545d55555575975de5d76186186186186186185145135555544d35935145965945d65555565966975d86186186186186186185d45155944d45534d45545165565d659559a5965db61761a6186186186186185535535144d94d35135945185565555565985d76176586206186186186186184d44d75134d35145136155965155d85555985976576dc6586186186186186185135135135955134d44d45555155555556566176975d86186186186186186184d35155135934d54d54d66145d661555761a6175d85d8658618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_30 : checkB 38 30 0x6586185d85d86596576185da5d95d85d869861a5d86187986186186186186180000000000000000000000000000000000000000000000000000000000000005965955da59559559559655a5d759559669759761865865861861861861861800000000000000000000000000000000000000000000000000000000000000055451655551d5565145546d655559561759b59969761a6186186186186186180000000000000000000000000000000000000000000000000000000000000005145975945145145145945985965555997165d75d861a6186186186186186180000000000000000000000000000000000000000000000000000000000000006155145545165d75545575d55d55555965985986176186186186186186186180000000000000000000000000000000000000000000000000000000000000005556145586575955945565555575566186166196186586186186186186186180000000000000000000000000000000000000000000000000000000000000005555555145945156545d65555555575d75986986da698618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_31 : checkB 38 31 0x61861861861b6196196196186586586186186196196186186186186186186186186185dc5d85db5d96177576d861c6d95d85d961f61a6186186186186186185d85d75976165d96165da7175975975d66985d761961f6186186186186186180000000000000000000000000000000000000000000000000000000000000006555555555555556175555555565d75d66575d761a6186186186186186186185d55965565555556575566155966576d65d769b6186586186186186186186185555d65985555555565d55d561665659961761761869861861861861861861861559555555555655c5975565566565995da5d761b6186186186186186186185d55555956565d659755555555659861661869861b6186186186186186186185555565955d55955d55555966575965d661c5d775875861861861861861861800000000000000000000000000000000000000000000000000000000000000055555559561565855559561559759859c6d965b6586186186186186186186185975955965d55596555555555965965d76175d86586186186186186186186185555d55565555555565595966586d65db6975d861a618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_32 : checkB 38 32 0x6585d95d95d85d861761761c61d7585d95d961c6196186186186186186186180000000000000000000000000000000000000000000000000000000000000006165d959a5975d65d66175975986185d765a61a6186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d75965975995975d65d66175986d75d75d86586986186186186186186186180000000000000000000000000000000000000000000000000000000000000005985d659759b5975d86166185975d96985d86196186186186186186186186180000000000000000000000000000000000000000000000000000000000000005965975d65d75986586166175d76176585d86986986186186186186186186180000000000000000000000000000000000000000000000000000000000000005965965db5d65996165d76166196196576187186186186186186186186186180000000000000000000000000000000000000000000000000000000000000006595d66165965d75966185995db6d965b6db619618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_33 : checkB 38 33 0x61861869861961961861865861961b61a6186d86186186186186186186186186985d965761961961a5db5d861861765a6187986186186186186186186186186585d76576585d86575d75d75da5d76187186186186186186186186186186186186186976185d86976d85d765861765a69861861861861861861861861861865a5d75d76175d76186175d75d771865961d6186186186186186186186186186d765b61865861a5d86975d75d85d76db61a6186186186186186186186186186175d86175d85d75d85d861765b61761c65861861861861861861861861861861a6176596196985d75d75d775865a6586586186186186186186186186186185d75d85d86177db6185d76187175d761861a6186186186186186186186186185d769761c5d86196175d97585d75db61861b6186186186186186186186186185d97176185d76195d76585d865861a69a6186186186186186186186186186185d85d75d76575d75d86176586585da6dd6186186186186186186186186186185d95d86195d96196575d76186575d8618698618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert38_34 : checkB 38 34 0x65961869861861861c6196d961861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061861969861965961861961861a61861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000065969b61d6596da61961961a61961861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000065a65861861861861861869861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000065861a61879865861861965965861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061a61b61e6d861869865a618698618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_0 : checkB 39 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_1 : checkB 39 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_2 : checkB 39 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_3 : checkB 39 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_4 : checkB 39 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_5 : checkB 39 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_6 : checkB 39 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_7 : checkB 39 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_8 : checkB 39 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_9 : checkB 39 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_10 : checkB 39 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_11 : checkB 39 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_12 : checkB 39 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_13 : checkB 39 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_14 : checkB 39 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_15 : checkB 39 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_16 : checkB 39 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_17 : checkB 39 17 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_18 : checkB 39 18 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_19 : checkB 39 19 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_20 : checkB 39 20 0x5124114914924d24d35955145595565d75976586186586186186186186186184114524914924d34d74d355451565655959659769761a618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_21 : checkB 39 21 0x3d14114914944995135935955955555996165d75d86186186186186186186184124524d14544d25134d45145545555565d6658699618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_22 : checkB 39 22 0x4504d14536544935954d65595555d55975d65d86186986186186186186186185504934924924925135136555575556176185d76986186186186186186186184904914d24d24925545145945555565d95966585d86586186186186186186183d04514514935174d45136155175555d75975975d86986186186186186186185504916114925925145165155145d659b5d95975d7618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_23 : checkB 39 23 0x4514514914d24924d351455455459c5d65965d86196186986186186186186183d04d24514d351459359351455655565759a6175d761a6186186186186186184914514524554d24d34d46145555565d86185d85d96586186186186186186183d04d35124924934d34d351755559559f5965d85d87186186186186186186184514914525144d25134d45145165555995975d86176196186186186186186183d05984534d25525135134d45555d855659659b5d76986186186186186186184d44514924534964935d35165d4555617616617618758618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_24 : checkB 39 24 0x4514914514d15134925945545175557976d959d61a5d96186186186186186183d24544d14965134d34d45155545556556165985d85d96186186186186186180000000000000000000000000000000000000000000000000000000000000003d24144d14536124d35535546155d96176166186996186186186186186186180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004514124514d34d449459351451759555859761761b618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_25 : checkB 39 25 0x4924d34524d24524d34935135155195d66d65975d76986186186186186186184534d24134d15524d24d751455455555669a7186176186186186186186186184124914d15924524d34945135155155965965d861861b6186186186186186184115524924944925524d35935155155975595996176986186186186186186184515115124926134944d35165565165965d66175d75d96186186186186186184114124914934945134d35965155965565975976186586186186186186186184114524514934d54935545145545d55965985d86176186186186186186186184504514915585524945144d45d45586955975975d86186186186186186186184524d55114554924d24d84d45945957575976187186986186186186186186184514124915d34d24d35135d451a597557597617619618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_26 : checkB 39 26 0x5145584d85135135144d54d55165175dd5566966996da6186186186186186184d44d34974d34937124d45135955155565595966576186186186186186186184d24d14924915144924d45955155565575966565d75da6186186186186186184d54934d34914d34924d35155155d55d65d96d95d761b6186186186186186185d44924524924976525565935165155d65575d76986586186186186186186184944524524954d24d54d34d559551655755859661b6d86186186186186186184514974544d24d25154d65545545d55955965d669a5d86186186186186186184524524554925524db4d35145165955575975d86986586186186186186186185514914d24924d25534d555555475559565659b5da6186186186186186186184534524535134934934d34d45946955955995d76586186186186186186186184514545114d25134945d54d45d959655659661769a818618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_27 : checkB 39 27 0x5d55565545955165165165155d45955555996566186587986186186186186185d55184d45135185135135175555155d765869b5d76586186186186186186180000000000000000000000000000000000000000000000000000000000000004d25154925144934d35175145945565d76575975d75d86586186186186186185134934d24d54d25185135566d45d65d55975977176196186186186186186180000000000000000000000000000000000000000000000000000000000000005555544d35525155135555555d45d759559a5d661b5d86186186186186186184935144934d34d54d35195d45555555566165975d75d86586186186186186180000000000000000000000000000000000000000000000000000000000000004925924924d35155d44d55555545566565965db6176186186186186186186184924d34924d24945135145145156165585965d9659698618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_28 : checkB 39 28 0x61a6976576186185d865761761761765861879761861b6186186186186186185d85d85985d66575975975d75d66595995975d76176187186186186186186185d66155d66155955d55965566585955d85d75985d96186586186186186186185555565195545545945946165155d555d61959761765e6186186186186186185984d45135955135535145165155565565985986196186186186186186186185565144d35164d35165545145955976566175985d861a6186186186186186184d35145534d35555555545146965575975d65d75d86196186186186186186185145545154d459465351551951555555769661761a6186186186186186186185d45144d65145d355b51a59851561955865759a61e6586186186186186186185174d65144d35545585146165575556165985975d76586186186186186186185554d34d44d34d35d75145965955575975966175d76586186186186186186184d34db6185134d35165155945975555d65d66576186186186186186186186186545135575534d34d65155545577955d759e6596186186186186186186186184d35134d34d55144da5155155d55565985996995d9658618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_29 : checkB 39 29 0x61861861c6187d861865865871861871865871861a61861861861861861861861979865769861a69765765765761861775b5d86986196186186186186186186175d759759759759b6565d66575976566575d95de61b6186186186186186185986165575565585565955955d85566575995d86da6196186186186186186180000000000000000000000000000000000000000000000000000000000000005155147145d455451461659555555c5d659a5d75da6986186186186186186185145545145146545145155565d95976166195d75d86586186186186186186185d55145145945145145d55555955576196196587196586186186186186186185145955545195575965545955566165966976d75d96186186186186186186180000000000000000000000000000000000000000000000000000000000000006185145d55965d65155d65d75976567966185d75d86186186186186186186185545155d96155545555565555955975d66d76177586586186186186186186185945585965145575555165555975d75975d95d76186186186186186186186185145945565965166165d85565955966585d7618699618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_30 : checkB 39 30 0x61b6185dd6586185d85da5d95d96195d86176196186586186186186186186185d961859759859a5976165d96965d95985d75d96186586186186186186186180000000000000000000000000000000000000000000000000000000000000005d55d55d55555955555d55555d76995975d75d869861861861861861861861859555559559765659665a55661a5d859765c61961a6186186186186186186180000000000000000000000000000000000000000000000000000000000000005605956555955555965575956185966595d75d86586186186186186186186185d55555565585955575955556166185995da6186586186186186186186186180000000000000000000000000000000000000000000000000000000000000005565965555d55965955585d66176166196586586196186186186186186186185955566555555555555d65597d66166576da6196186186186186186186186180000000000000000000000000000000000000000000000000000000000000005955565556185575585975d65d75985d75d7618658618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_31 : checkB 39 31 0x61861861861961a61961e61861a61961861961b61861861861861861861861861965a5d85da6176185d961761775761761871865861861861861861861861861c61d5d65d85d66175975d66965d85de6986196186186186186186186186185d65976166165d66166186965d76575d965871861861861861861861861861859859959659659659659659665665a6176986986186186186186186186186185d86d66565975d75985d65d67175d75d761961a6186186186186186186186185d75965966165965966965965975d95d86586586186186186186186186186185965975996165995975965d65db6187d76186986186186186186186186186186575d759a5965d85d85986976566d85d769a6986186186186186186186186185976175d659759b5965976d75d75d86176986196186186186186186186186185975985966d65965975965985986975d96186586186186186186186186186186176185d75965d65d859659c5d86185d86196186186186186186186186186186565976176165d65d66176165d8657699619618618618618618618618618618597597596596597596596617618718618718658618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_32 : checkB 39 32 0x61861861b61961961961861961c61861961d6186186186186186186186186186176176585d86976985d85d85d95db6196196186186186186186186186186187175d75d85d85d865d65a5d95d75d961a6186186186186186186186186186185d86185d76185d75da6595d96985d869a6186186186186186186186186186185d75d861961b61765775761761b6986186d86186186186186186186186186185db6175dc6575d75d95d85d85d75d86188986186186186186186186186186185d75db5d85d875769c6176195d95d96996186186186186186186186186186185d76d85d75d765961a6d75d85d861861a6186186186186186186186186186185d85d85d75d86985d85da5d95d75d86186986186186186186186186186186186176d75d761a7576176976175d76586186586186186186186186186186186185d76d75d769761869865765761c61a7d86186186186186186186186186186185d77176187176d75d76d76576176196586186186186186186186186186186185d761a5d86177576176175d75d7618619618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_33 : checkB 39 33 0x6d96186186186186586d861869861861861861861861861861861861861861869a75a65865861b75b65a69b65869861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000069875961869861961b61865869861a6186186186186186186186186186186186996186d861961a61865869861961861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061865861861865961861861869861861861861861861861861861861861861885865961869861861a65861c61861a61861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000065861861861c62261861965a61a61861861861861861861861861861861861861a658659618619658618618658618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert39_34 : checkB 39 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_0 : checkB 40 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_1 : checkB 40 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_2 : checkB 40 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_3 : checkB 40 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_4 : checkB 40 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_5 : checkB 40 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_6 : checkB 40 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_7 : checkB 40 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_8 : checkB 40 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_9 : checkB 40 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_10 : checkB 40 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_11 : checkB 40 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_12 : checkB 40 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_13 : checkB 40 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_14 : checkB 40 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_15 : checkB 40 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_16 : checkB 40 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_17 : checkB 40 17 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_18 : checkB 40 18 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_19 : checkB 40 19 0x4934954d44d35565145165de696616618657618619618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_20 : checkB 40 20 0x5d44544954d35d44d75145955955d76565d761a7d8618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_21 : checkB 40 21 0x5594934934974d44d561755559659b6185d86186186186186186186186186184514524924934d355551559755959659b5d86596186186186186186186186185114524d55534d34db5145555565985965d75d86186186186186186186186184514924925554d45145145155555565d75da5d8618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_22 : checkB 40 22 0x4924944924d44d45545965d559965859769a6196186186186186186186186180000000000000000000000000000000000000000000000000000000000000004d15124925175545145d55d559a6977565da6186986186186186186186186180000000000000000000000000000000000000000000000000000000000000005164d64954935534d55145155555975d75da759618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_23 : checkB 40 23 0x4524964d24934d45545145165965975d95d77186196186186186186186186184514934924d34d35545145955565d761661769761a6186186186186186186184514534925185554d455655565a5d76576175d86586186186186186186186187514525125134d34d65d56156965995986986596186186186186186186186184914964924d55155945175555966175d661965869861861861861861861861851249a6124d34d35145545955d65965d95d76986586186186186186186186184524525124934d35135955955966176966185d8618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_24 : checkB 40 24 0x4514924524924934d45d55555566165d86d86986186186186186186186186180000000000000000000000000000000000000000000000000000000000000004934924d34935134d451551565555659969c5d76186186186186186186186180000000000000000000000000000000000000000000000000000000000000004d14d24964945d45d55545555555975d66175d86186186186186186186186180000000000000000000000000000000000000000000000000000000000000004d14524954d25134d36155555555976165d8698618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_25 : checkB 40 25 0x4d24d35124d54964d44d45545555565976576186186186186186186186186184555124524924934d65175575555985d95976587586186186186186186186184d24964524924935155186175565965d66175d76186186186186186186186184d14d34925544934d64d655465755a5985d85d86986186186186186186186184914d34d84954d64d35565545d555759759a5de6986186186186186186186184915924944965145165165165d75566965976186586186186186186186186184915174934945534d45146555d56586575da5da61861861861861861861861845551249449551355659a51555565659865b6d96186186186186186186186184d14924d25125d45d35555165955d75965d769b6186186186186186186186184924534d64d24d64d35975955d95d85d76575d8618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_26 : checkB 40 26 0x5135154d64d45535d359455455a5566986175d96186186186186186186186180000000000000000000000000000000000000000000000000000000000000004964d74d34944d355c5145155575965965975d76196186186186186186186180000000000000000000000000000000000000000000000000000000000000005144955134d34d55535955545955575975986996586186186186186186186180000000000000000000000000000000000000000000000000000000000000004d64d25135144d35155155565956965965995d76986186186186186186186180000000000000000000000000000000000000000000000000000000000000004924d25155134d34d45d751555565659661969a6186186186186186186186180000000000000000000000000000000000000000000000000000000000000005124d34945135575555d45565575995d75d861e658618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_27 : checkB 40 27 0x5d75985d66575975975d75d66985985986996176186986186186186186186185955975956155955975585975955996995975e16187186186186186186186185585155545945945545955166155585d75996d76d96186186186186186186184d455351b51359355451751755655765759c7186186186186186186186186185144d35154d35145145145555965d76195975db61a6186186186186186186185545534d35965945145145565565975d65d75d96196186186186186186186186145144d65545d35555185155555576165d769a6186186186186186186186185174d45145935155155555155965565985977986586186186186186186186184d85954d35d65175145d65565555975995985d76986186186186186186186184d34da4d34d35585145975955575985966175d76d86186186186186186186184d45155134d35565185d45965555d66165d76586186186186186186186186185535155534d34d55155545566555965985d86186186186186186186186186185134d34d65144d45165156d555859b59a5d85d9658618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_28 : checkB 40 28 0x7577976d86185d965761761769761b61965761861f6186186186186186186180000000000000000000000000000000000000000000000000000000000000005576565565565585955d75985565997166576196196186186186186186186180000000000000000000000000000000000000000000000000000000000000005585945566945155155555565576165d65d75d86986186186186186186186180000000000000000000000000000000000000000000000000000000000000005555145145145165155576155566195986186186986186186186186186186180000000000000000000000000000000000000000000000000000000000000005155145955575185565575555565966165d95d86186186186186186186186180000000000000000000000000000000000000000000000000000000000000005155d855555651655555571559961959761861a6186186186186186186186180000000000000000000000000000000000000000000000000000000000000005545185145575195555555555d76165d75da659618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_29 : checkB 40 29 0x61861a6186586186986586d86186586986d86196186186186186186186186185d86176186176176176186176978176195d86d86586186186186186186186185d65d67165d65d75985976566d75975d85d76589186186186186186186186185595585585586555955975585d95986176176996186186186186186186186185965555555555555d55565576165986175d76186186186186186186186186185965965955556575965957175965985d85d96196186186186186186186186185565d65965555955565d559659969865b5d761a61861861861861861861861861759655a5d65555d55965576586175d75d76186186186186186186186186185585565d659855555555655959659b5d85d86186186186186186186186186185d86155555555555d559759959659b5d76176186186186186186186186186185d55955565555956955965976166585da61b6186186186186186186186186186155975555555555565d55985d665761761b65861861861861861861861861855c59561555555a5555955965d76175d75d86186186186186186186186186185555555555555565d55d76966575d95d95db658618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_30 : checkB 40 30 0x61775965a61765765765765b6576185d865861b61861861861861861861861800000000000000000000000000000000000000000000000000000000000000065659b5da59961661659759961865761861961861861861861861861861861800000000000000000000000000000000000000000000000000000000000000059b5965985966585d66175976175d75da61865861861861861861861861861800000000000000000000000000000000000000000000000000000000000000059765959759a5da6175d75976d86185d961a61861861861861861861861861800000000000000000000000000000000000000000000000000000000000000065a5d75d76565986166d86585d861a5d86186586186186186186186186186180000000000000000000000000000000000000000000000000000000000000005965965965975985996167576186d76586986186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d65975975d661a5d959b5d861965961961b618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_31 : checkB 40 31 0x6186187586587986986186987586187186d86186186186186186186186186185d95d86176595d86977976976576586586586186186186186186186186186185d75d76d76176196196576175d765865861861861861861861861861861861865a6175da6175d761869765a6176196586186186186186186186186186186185d765b6986185db5da5d95d86996186196186186186186186186186186186186195d761e5d75d76176176575d76186196186186186186186186186186186185d76576576595d86185d86177176596986186186186186186186186186186185d86175d75d861865a5d76976186186586186186186186186186186186186186176575d77187176576d76575d761861b6186186186186186186186186186185d85d75da6185d95d95d85d75dc61861a6186186186186186186186186186185d85d75de5d86196195d85d86d86596186186186186186186186186186186185d95d96985d85d75d85d85d85d871a6186186186186186186186186186186185d86576195d95d85da5d75d75d8618758618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_32 : checkB 40 32 0x65969861861965861861866061861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061865865b65869861861871869861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061865869865861b6586186586d861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061e61861865c65861865861a61861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000085861b6186d965961861a61a61861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061861b61865a61965865961a618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_33 : checkB 40 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert40_34 : checkB 40 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_0 : checkB 41 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_1 : checkB 41 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_2 : checkB 41 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_3 : checkB 41 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_4 : checkB 41 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_5 : checkB 41 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_6 : checkB 41 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_7 : checkB 41 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_8 : checkB 41 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_9 : checkB 41 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_10 : checkB 41 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_11 : checkB 41 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_12 : checkB 41 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_13 : checkB 41 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_14 : checkB 41 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_15 : checkB 41 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_16 : checkB 41 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_17 : checkB 41 17 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_18 : checkB 41 18 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_19 : checkB 41 19 0x4d25556545165145d65585965975d76d86586586186186186186186186186184964d359451455761c5575576d6597617698619618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_20 : checkB 41 20 0x4934964d37145585955565d65d76195d86586186186186186186186186186184d25945535d45145556165965d65d861961b6186186186186186186186186184d25934d84d45145165556157975976185d9658618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_21 : checkB 41 21 0x4945534d44d95155d559559b5965d765b6986186186186186186186186186185584935534d655755a5556185985d95d775d6186186186186186186186186184d25144d44d45146165566585d75975d86196186186186186186186186186185524d54d34d45145155d96165d75976185d86186186186186186186186186184d35934d34d65d55145956155965975d9618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_22 : checkB 41 22 0x5926545545955546195565975975d75d969861b6186186186186186186186184925134d44d85155555565986565dd7176186586186186186186186186186184925534d34da61659555659a6995d86d76d96186186186186186186186186185125144d35155955555956565976176176186986186186186186186186186184924d35134d751455559555759c59b7175d869861861861861861861861861851a4964d4693597515595616599597697618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_23 : checkB 41 23 0x4985124d35555175145975565d65975d76186586186186186186186186186184d25155934d55155155555565d66975d75d86196186186186186186186186185134d34d351d5175965955595975987995d86d86186186186186186186186185125575545145155966155985975d75d76196186186186186186186186186185965564d74d45585965565d76195985d761a6186186186186186186186186184926554d54d45945555566d85975996186187186186186186186186186186184925954d35956955185955565d761861869c6186186186186186186186186184954945d34d55156155556575d66185d861a618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_24 : checkB 41 24 0x4525934945135145955d55575975975d85da6586186186186186186186186184d24d34934d34d55945956165575975d86176186186186186186186186186184944945535135145545575955585d76185d76186186186186186186186186184d54935134d45955165555975965d85d75d86986186186186186186186186184d34934d64d55145555d669661661761769861861861861861861861861861849349559555551d5155555556165976175d86186186186186186186186186184926524d64d455451655759561b59761c5d86186186186186186186186186184925124d35d45965565975d65d86d8617619618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_25 : checkB 41 25 0x5154d44d44d44d45d551559a5565966d75d86186186186186186186186186185925974944d34d459455655a5565966976976986186186186186186186186185154d25564d65555145585565966565d95d96586186186186186186186186184925174945134d45546155d85565d95d75d76186186186186186186186186184d45935535554d459651555b5575965d85d86186186186186186186186186184d34935144d45155945555955575d65d75d86186186186186186186186186184975534d34d46545d559d5575d85966d85d96586186186186186186186186184d44935545145575155985555d75985da65b6586186186186186186186186184934d75134d36155545955955db6186176186186186186186186186186186184924d24d64d55545155575555d76585d75d86186186186186186186186186184d24d351355559551659655759761d5d961a618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_26 : checkB 41 26 0x5995585d75565965956565d55dc5d669861761865861861861861861861861859651a5155155165d45555555565965d75d77596186186186186186186186185135535535135145d45565555565965d76176186186186186186186186186185544d44d34d555551555555759659661861a61b6186186186186186186186184d44d45154d55965185d65575965976596176196186186186186186186186185534d34d35135145545556155595976176576186186186186186186186186184d34d35135585155545965955585d65d75d86186186186186186186186186184d34d34d45145155565585955d65966198176196186186186186186186186185135135536145155d65555565975d85d96996196186186186186186186186184d55155935145555155955555d759b61761d7186186186186186186186186184d34d84d44d95565155575556586185d85d86186186186186186186186186185935934d84d45545965555565d75d85d75d86d8618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_27 : checkB 41 27 0x6595d85d95d96576176186d76585d85db61b61a6186186186186186186186186585d66965d66d75986595d75d85975da5d86186586186186186186186186186195575965db5595565565565986165d76186196186186186186186186186186165155155165555155975d75d65d76d865a65861861861861861861861861855751451651b5155d65d55575966965d85d86986186186186186186186186185545555145945945966175975985975d75d86196186186186186186186186185145155565155155d55555585da59961761865861861861861861861861861855551455451455551565759765a5976575d86586186186186186186186186185d55145d65155d75585d75565d66165d75d96586186186186186186186186185195145155545555d659e59b5965976175de6196186186186186186186186185545145d551555559761559761859c6576186d86186186186186186186186185145165545155945565975965d65da5d76596186186186186186186186186185145956965185566555956565d65d75d861c6186186186186186186186186185965165146565175585996565d85d86586d8658618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_28 : checkB 41 28 0x61861961a61a61869869861961861961c61d6186186186186186186186186185db5d85da6d76976185db69a5d95d85d961861a6186186186186186186186185d75975995985d65d771a6175d65d95d76186196186186186186186186186185565d65985585565565565d65d66596176186186186186186186186186186185565565d65d65955d65585d85d66575d76196186186186186186186186186185575d755555555559559765a5d65d75d96986586186186186186186186186185565985d55555955956d65d65986575d76586586186186186186186186186185565585575965565565576165975d75d761c6186186186186186186186186186195565585955555975565d76565d75d965a6186186186186186186186186185566156955555d55965965d66166996176986d86186186186186186186186186156155555955955975966175985d86da6586586186186186186186186186185955565566165d56156565985975d775a6186186186186186186186186186185555566d66575565955965966175d75d865861861861861861861861861861855555c5575d75555995d76165d86195d861b618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_29 : checkB 41 29 0x6186186587586d865861961b61961d61865861861861861861861861861861861761a5d85db5da7576577985d965769861b6186186186186186186186186185d75975975d66995995d85975d76186986586186186186186186186186186185d85d75976566d95966176195d76d865a61861861861861861861861861861859659759659759a6195d65987185d761d6186186186186186186186186186185995985d66175975d75995d86575d76186586186186186186186186186186186575965975986575975d86195d76186196186186186186186186186186186186176175d76565966566575d85db5d761961861861861861861861861861861859759761761659b6565965985d75d76186186186186186186186186186186185966975d66175d76185d76176975d76196186186186186186186186186186185965d66166575d65d86166175d75d86586186186186186186186186186186185965966165975d76976985d76575da7186186186186186186186186186186186da5965965d65d65965d75d85d86d96d86186186186186186186186186186186565966175965d761761765969e618659618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_30 : checkB 41 30 0x61861c61865869869861a61a6186586196186186186186186186186186186186176185d85d86977176996195dc6586196186186186186186186186186186186596185d76d86176175d76575d86196186186186186186186186186186186186576195d86186175d75d961a5d965a6186186186186186186186186186186185d75d75d76196db7575d75d961a6d86d86186186186186186186186186186185d86d76176d75d96575d76175db6986986186186186186186186186186186186d76176175d76576985d86d85d881961861861861861861861861861861861861a6195d85da5d76175dc6186db6196186186186186186186186186186186185d765761a61761b6986595d75d86186586186186186186186186186186186185d95d861a5d96186196575d76586186986186186186186186186186186186186175d86185d75d761761b6586d96d86186186186186186186186186186186186d76175d85d76585d969a61765a6586186186186186186186186186186186186175d76195d75db5d961a5d7618619618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_31 : checkB 41 31 0x6186186586586d871861875869865861861861861861861861861861861861861b61961961861865965969861861861861861861861861861861861861861869865b65861c61861861861865861861861861861861861861861861861861861861c6196186d881b6db61b61861861861861861861861861861861861861875861861b6596586d861961961a61861861861861861861861861861861861861861a6d969865861c61a61961861861861861861861861861861861861861861969861865c6197586186586986186186186186186186186186186186186187986196d96196586586586586186186186186186186186186186186186186186186db6d96986d965861861961a61861861861861861861861861861861861861b61a71961961969a6986d86186186186186186186186186186186186186186596db65865865969861861961861861861861861861861861861861861861861c61861a69a69a6596586d861861861861861861861861861861861861861861861861961861971b6596986d8618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_32 : checkB 41 32 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_33 : checkB 41 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert41_34 : checkB 41 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_0 : checkB 42 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_1 : checkB 42 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_2 : checkB 42 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_3 : checkB 42 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_4 : checkB 42 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_5 : checkB 42 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_6 : checkB 42 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_7 : checkB 42 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_8 : checkB 42 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_9 : checkB 42 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_10 : checkB 42 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_11 : checkB 42 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_12 : checkB 42 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_13 : checkB 42 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_14 : checkB 42 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_15 : checkB 42 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_16 : checkB 42 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_17 : checkB 42 17 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_18 : checkB 42 18 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_19 : checkB 42 19 0x4d95545945555d65d66566975da6586986186186186186186186186186186185144d45545555965575d65d6617658619618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_20 : checkB 42 20 0x5134d45146155955975d961a5d75d86186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005175545545545555555d75d66176186d8618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_21 : checkB 42 21 0x4d34d55145d65576175966196597996186186186186186186186186186186184d45d851455759761659f6586175d86586186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d34d45145945955565d66166195d8618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_22 : checkB 42 22 0x5934d65556975566965985985d861861a6186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000004d34d45165965555d86985d95d76186586186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005535935155165d555a597616618619658618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_23 : checkB 42 23 0x4d44d85955945555985976165d75da6586186186186186186186186186186184d55135155145955565966965d85d961a6186186186186186186186186186185134da5545555975555975d665d65861a6186186186186186186186186186184d35145155975575565966575d76576186186186186186186186186186186185154d45555956165996166176185d96186186186186186186186186186186184d55545955975565566966165d76186d86186186186186186186186186186185585d35155155555976965d66585d86586186186186186186186186186186184d34d555551655b5565d65d85d75db618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_24 : checkB 42 24 0x5934d75155d45965976175965d76196186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d44d45145955565575965996195da6186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000004d34d35145545966955d65965d95d9618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_25 : checkB 42 25 0x5555185155155165595576175975d769a6186186186186186186186186186185135174d45565155555575d659961c6586186186186186186186186186186184d46135185145575975d659859a5d765a6186186186186186186186186186185535935155145d55575d659661761761b6186186186186186186186186186185185544d45d55175585595966178186586186186186186186186186186186185554d55155175155555575965975d76d86186186186186186186186186186185135165145d75975555965975976176986186186186186186186186186186184d44d45145555955576175966185d76186186186186186186186186186186184d54d65945545566956565d65d95db6186186186186186186186186186186184d35135545545555555966175d761b6186186186186186186186186186186185555535155165565585d75975d8619658618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_26 : checkB 42 26 0x5995585566555955d55965985976576186d86186186186186186186186186180000000000000000000000000000000000000000000000000000000000000006145555545955955d55d95975976d861a6186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005545155d45975955555d65966985d76196186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005145d45565565955555d865a5985d76986186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005545945555566565565d65d661761861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000051851459555655555761a59c6d85d9658618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_27 : checkB 42 27 0x6176176595d961761b7176185d85d885865861861861861861861861861861861861661859b61665c5975985d85d76586586186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005985555955965d755a5965975d75d76186186186186186186186186186186185965555965555d55966165986175dd6196186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005556185555965565575976585d75d761861861861861861861861861861861855655755555659655a5965976175d86186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005555d55556155d65d76165d85d86d86186186186186186186186186186186185595955555955955975d66d95d77596d861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000055555b5555555965985d75d76585d9698618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_28 : checkB 42 28 0x5d85d86d76195d96185d861765761a61c61861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000059959661659759d5d85d961861865a6186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005965986165d859859d6176575d76586586186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000006565995995965985d76586585d761b6186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d75966165975d76175d769d5d76186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005965966185d65986175d86d75d96586186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005965975966567586585d861861a659618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_29 : checkB 42 29 0x6186186586196196186d86586186196186186186186186186186186186186185d86985da5da6d761a65969761861a6186186186186186186186186186186186185da5d75da5d76976d765765a6186186186186186186186186186186186185da71e6185d76975d85d86576196186186186186186186186186186186186186185d861c6575da5d85da5d86587186186186186186186186186186186186185d75d75d76da7576176176576986586186186186186186186186186186186185d869861769c7d865761861769a6186186186186186186186186186186186186d85d85d77586176976195d86196186186186186186186186186186186186185d76585d85d85d75db6578176196186186186186186186186186186186186185d86176576575d765b5d85d861a6186186186186186186186186186186186186196985d765965b5df6176186586186186186186186186186186186186186185d86186587575da6186185d86986186186186186186186186186186186186185d76575da6185d86185d95da659618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_30 : checkB 42 30 0x61869961861861861861961861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061865969a61a69861861865861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061965961861861c61b61c61861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061965861b61861869861a618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_31 : checkB 42 31 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_32 : checkB 42 32 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_33 : checkB 42 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert42_34 : checkB 42 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_0 : checkB 43 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_1 : checkB 43 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_2 : checkB 43 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_3 : checkB 43 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_4 : checkB 43 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_5 : checkB 43 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_6 : checkB 43 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_7 : checkB 43 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_8 : checkB 43 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_9 : checkB 43 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_10 : checkB 43 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_11 : checkB 43 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_12 : checkB 43 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_13 : checkB 43 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_14 : checkB 43 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_15 : checkB 43 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_16 : checkB 43 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_17 : checkB 43 17 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_18 : checkB 43 18 0x5d459659659661661761869861861a618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_19 : checkB 43 19 0x55559559a5d759859761765d6186186186186186186186186186186186186185145955975575995965d75d76586186186186186186186186186186186186185555565595555d659d59761d6186d8618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_20 : checkB 43 20 0x5945965565d75d75975d96588186186186186186186186186186186186186185145956955d65d66995d75d96186186186186186186186186186186186186185146155596165d65966175d761a61861861861861861861861861861861861851461455655559b6565da618619618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_21 : checkB 43 21 0x5956156965975966565d86986186586186186186186186186186186186186185145996566565965d75d875b6186186186186186186186186186186186186185175955555975975975d75d86196186186186186186186186186186186186185545555975966586565d85d76586d86186186186186186186186186186186185155556585565d659859761861b6186186186186186186186186186186186185145545955576166565da658619618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_22 : checkB 43 22 0x5145946175975d65d65d75da61861a6186186186186186186186186186186185156155965565966d65d75d961b61b61861861861861861861861861861861851755559559759659b5d761769a61861861861861861861861861861861861855855b5565966566985d86586186186186186186186186186186186186186185165975955d65d76965da5d969865861861861861861861861861861861861851551755559659759761b5d76586586186186186186186186186186186186185545165565d85976166175d9699618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_23 : checkB 43 23 0x5155156155965965d75995d76586186186186186186186186186186186186185145545575d65965975d96575d86586186186186186186186186186186186185d65155956155586565976246187186186186186186186186186186186186185155555d559559b5db5d75d75d86586186186186186186186186186186186185565555575975d75d76976d765a6186186186186186186186186186186186185555556165575d85d66585d761b6186186186186186186186186186186186185d55d65565556586175976186196186186186186186186186186186186186185545155975585d75d65d761761d6186186186186186186186186186186186185545d559655759959a618658718618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_24 : checkB 43 24 0x5145945565565d65975995d75db6186186186186186186186186186186186185145545d55da5966d86575d95d86586186186186186186186186186186186184d45175155955965d75d87996186586186186186186186186186186186186185945165155576196965d76175d965861861861861861861861861861861861855459a55555559859659761a7186586186186186186186186186186186186185145d55965565965965d75d761a6186186186186186186186186186186186185145945955585976196d85d765a6186186186186186186186186186186186185145545d6596656598617618619618618618618618618618618618618618618554519616696596597617657619618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_25 : checkB 43 25 0x6975576155d85595975d65d85d961961861861861861861861861861861861855651651659c5d759c7d761765a6586186186186186186186186186186186186955155555565577986965d76986d86186186186186186186186186186186186145945d65d95965975985d75d861961861861861861861861861861861861855551755a65555659b5995d75d86586186186186186186186186186186186185545175155565975d65985d85db6d86186186186186186186186186186186185155575555555575d85d65d75d86186186186186186186186186186186186185545565565d65d65965985d95d861f6186186186186186186186186186186185155576156955975d75985d861a6186186186186186186186186186186186185145545555975985966176d769b6186186186186186186186186186186186185166196155555965966175d765c6186186186186186186186186186186186185175165956176165d75d76986d86d8618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_26 : checkB 43 26 0x6176176596176576176586576196186586186186186186186186186186186186195d65d85d76165d75975d95d96186586186186186186186186186186186185d56175565955965985975d95d86186186186186186186186186186186186185555556155555d661759a6585d86d86186186186186186186186186186186186185d75d65565d85d959869765961b6186186186186186186186186186186185965955975566595966596975db61b6186186186186186186186186186186185555965565955d85966196185d86986186186186186186186186186186186185955575d55555d75d75995d96d86586186186186186186186186186186186185955955565d85965975975d75d86196186186186186186186186186186186185d659555659661c61661761b65861a6186186186186186186186186186186185555556165595d66166976186196186186186186186186186186186186186185555565555585d65995d871761a6186186186186186186186186186186186185585575965976175985d7617618658618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_27 : checkB 43 27 0x6186186d86586186986587186186586186186186186186186186186186186186185d85d85d865765761a6176186196186186186186186186186186186186185db5976196986175986186996987586186186186186186186186186186186185975d85db5966195d76576186d96186186186186186186186186186186186185995975965d76565976175d761a6186186186186186186186186186186186185975d95d75d75986175d75d76186986186186186186186186186186186186185966965d759a5d75d769a7586196186186186186186186186186186186186185975d75d86566985d75d95d761a6186186186186186186186186186186186185975976d65965965985d75d76186186186186186186186186186186186186185d65db65c5d76186175d75d761a6186186186186186186186186186186186185d65986595d95d66575d75d86d86186186186186186186186186186186186185d659761761a5d96576575d96d86186186186186186186186186186186186186165d65d65965d86196186596586186186186186186186186186186186186186175965d75d75d85da65a61865d618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_28 : checkB 43 28 0x61861a61b61861e6196196186196186186186186186186186186186186186185da5d95d86976176d86176186196186186186186186186186186186186186186175d76986976186176576996186186186186186186186186186186186186186175db6975d75d75da65761c6186186186186186186186186186186186186186585d861b5dd6185d85d86586586186186186186186186186186186186186185d76575d95d76986576176987186186186186186186186186186186186186185d761761765965a65b6176dc6186186186186186186186186186186186186185d76175d75da5d76985d861a6186186186186186186186186186186186186186176986986585d76177176196186186186186186186186186186186186186185d86586186175d95db5d96196186186186186186186186186186186186186186db61a5d75d75d86576187186186186186186186186186186186186186186186176186575d95d86d85d865861861861861861861861861861861861861861861b6185d85da5d95d85da699618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_29 : checkB 43 29 0x61861961861861865861a61a61861861861861861861861861861861861861861861861861861965a61861861861861861861861861861861861861861861861b6986196d865961861961861861861861861861861861861861861861861865979969861861975865861861861861861861861861861861861861861861865865865965a61e61865865861861861861861861861861861861861861861869869965961961865865861861861861861861861861861861861861861861861865861965969f61a61961861861861861861861861861861861861861861861869965961861b61a61861861861861861861861861861861861861861861861c61861875c61865869869861861861861861861861861861861861861861869865a65861971961a6186186186186186186186186186186186186186186186596196d87d86d86186586186186186186186186186186186186186186186186196596196186596196186186186186186186186186186186186186186186186186186d96996196dc61a618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_30 : checkB 43 30 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_31 : checkB 43 31 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_32 : checkB 43 32 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_33 : checkB 43 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert43_34 : checkB 43 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_0 : checkB 44 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_1 : checkB 44 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_2 : checkB 44 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_3 : checkB 44 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_4 : checkB 44 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_5 : checkB 44 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_6 : checkB 44 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_7 : checkB 44 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_8 : checkB 44 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_9 : checkB 44 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_10 : checkB 44 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_11 : checkB 44 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_12 : checkB 44 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_13 : checkB 44 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_14 : checkB 44 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_15 : checkB 44 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_16 : checkB 44 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_17 : checkB 44 17 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_18 : checkB 44 18 0x5d65986165965d761761861b618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_19 : checkB 44 19 0x6155d65d86db5d75d861a6186186186186186186186186186186186186186185585955965d66177185dd658618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_20 : checkB 44 20 0x5955965d65d96186576d96186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000006575565966965d761b5d8618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_21 : checkB 44 21 0x5965d659959c61c5d861861a6186186186186186186186186186186186186185985d969e5995d86176d86586186186186186186186186186186186186186185575d66165d75d961765a6186186186186186186186186186186186186186185555d65d76186176176186d86186186186186186186186186186186186186185555565d95966975d75d86986186186186186186186186186186186186186185555965965d661a5d7618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_22 : checkB 44 22 0x5d66155975d85d75d75d861c6186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005955d75986186195d871961861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000055555659959661b5d96186586186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005576165966575d85d8620618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_23 : checkB 44 23 0x5565575d65965d769c5d86186186186186186186186186186186186186186185955575d86566197185d865861861861861861861861861861861861861861855559555861a5d971765761861861861861861861861861861861861861861855555755661661a5db5d76186186186186186186186186186186186186186185955975965975d86575d86586186186186186186186186186186186186186185565d65986576185d76186186186186186186186186186186186186186186185d66556995966db6575d86186186186186186186186186186186186186186185555555d65d66d76625d86186186186186186186186186186186186186186185d66565965d76175d7699618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_24 : checkB 44 24 0x5555555565da5985d96176586186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000006155955565985d85d85d76186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005585956176565d85d765969861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000065559559a59861c5d75d8618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_25 : checkB 44 25 0x6166965d759759865761769869861861861861861861861861861861861861855d55855c59959861a5d77196186186186186186186186186186186186186185565995576165976176576186186186186186186186186186186186186186185555955965d659a6986186196186186186186186186186186186186186186185955d55d85d75d76186576196186186186186186186186186186186186186185585585575976585d76176186186186186186186186186186186186186186185965d75576165976575d86186186186186186186186186186186186186186185d55d65965965976576976186186186186186186186186186186186186186186555975dc6566176186586186186186186186186186186186186186186186186155d559a5d65d75d77e06586186186186186186186186186186186186186186d95955965d75d95db5d86186186186186186186186186186186186186186185555d85d86586575d75da698618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_26 : checkB 44 26 0x5d861861a6176185d95d86986986186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d669661e6196986186196586186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005987165d66575da5d75da61961861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000059659679a6576196175d87186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005966196186175d86175d86186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005da5965d76596195d77196186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005995985d75d761a65865b658618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_27 : checkB 44 27 0x61861c61861861871861961b6186186186186186186186186186186186186186176176176176585d96196196186186186186186186186186186186186186186585d76175d76575d96196186186186186186186186186186186186186186186176176186576185d875b6186186186186186186186186186186186186186186175d961a5d85d861861865861861861861861861861861861861861861861865761a5d75d76175d861865861861861861861861861861861861861861861861861761d5d76185db6996186186186186186186186186186186186186186185d75d76585d761865861a6186186186186186186186186186186186186186185d75d96587175d75d96986586186186186186186186186186186186186186185d769a6185d75d76d96986586186186186186186186186186186186186186186575d95d75d861861d6586186186186186186186186186186186186186186187576d85db5da6576197986186186186186186186186186186186186186186185d85d75d761b5d7698619618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_28 : checkB 44 28 0x61861861861a6d961861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000069a65861861b6586d86186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000006596d961a6186d86d861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000075965961861961961861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000069c65861c69961961861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000065b61961865961a618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_29 : checkB 44 29 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_30 : checkB 44 30 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_31 : checkB 44 31 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_32 : checkB 44 32 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_33 : checkB 44 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert44_34 : checkB 44 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_0 : checkB 45 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_1 : checkB 45 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_2 : checkB 45 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_3 : checkB 45 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_4 : checkB 45 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_5 : checkB 45 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_6 : checkB 45 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_7 : checkB 45 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_8 : checkB 45 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_9 : checkB 45 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_10 : checkB 45 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_11 : checkB 45 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_12 : checkB 45 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_13 : checkB 45 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_14 : checkB 45 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_15 : checkB 45 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_16 : checkB 45 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_17 : checkB 45 17 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_18 : checkB 45 18 0x5967165d75d7619620618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_19 : checkB 45 19 0x5d65d761761a61c6186186186186186186186186186186186186186186186185d66975d95d86196186186186186186186186186186186186186186186186185d85976975d961865861861861861861861861861861861861861861861861859661661965865c618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_20 : checkB 45 20 0x59759869865a6196186186186186186186186186186186186186186186186185965d75d86196586186186186186186186186186186186186186186186186185967996976186186986186186186186186186186186186186186186186186185975d66175d86186d86186186186186186186186186186186186186186186186576565d75d765b618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_21 : checkB 45 21 0x5db5976175d961861c61861861861861861861861861861861861861861861865661861a65861961861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061661779761761a6196186186186186186186186186186186186186186186185986966d85d7699718618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_22 : checkB 45 22 0x59661661969861b6186186186186186186186186186186186186186186186185965d65d75d85dc6196186186186186186186186186186186186186186186185d85966175d75d861a6186186186186186186186186186186186186186186185d85d86176176206d86186186186186186186186186186186186186186186185985d86175d86996186186186186186186186186186186186186186186186185d66565d75d76186986186186186186186186186186186186186186186186185966165d861761865861861861861861861861861861861861861861861861859661b5d761b618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_23 : checkB 45 23 0x6965d66176d76196986186186186186186186186186186186186186186186185966966585d86586586186186186186186186186186186186186186186186186185975da65765a61961861861861861861861861861861861861861861861855661b5d76977596186186186186186186186186186186186186186186186185965d671861a5d96196186186186186186186186186186186186186186186185975d75d761861a6586186186186186186186186186186186186186186186185d66585d76976986d86186186186186186186186186186186186186186186185995967186596586186186186186186186186186186186186186186186186185975986575d96586586186186186186186186186186186186186186186186185966175d7618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_24 : checkB 45 24 0x5565d65986176186186186186186186186186186186186186186186186186185d662159765a5d965961861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000055d5965d86996196186186186186186186186186186186186186186186186185595965975da6986586186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d65d661769965a6186186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d65976195db658758618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_25 : checkB 45 25 0x6d76185db5d85d961b61961861861861861861861861861861861861861861861b59759d5d86186187986186186186186186186186186186186186186186185985975d765771961a6186186186186186186186186186186186186186186185d75975976175da6196186186186186186186186186186186186186186186185975977185d75d86587186186186186186186186186186186186186186186185995965d75db61861a6186186186186186186186186186186186186186186185d95976195d95d961961861861861861861861861861861861861861861861865669759a6575d86596186186186186186186186186186186186186186186185dc6576d76585d86186986186186186186186186186186186186186186186186165d65d95d77586196186186186186186186186186186186186186186186185965d76d765765865861861861861861861861861861861861861861861861859859761961961869861861861861861861861861861861861861861861861859a5d75d861961961a618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_26 : checkB 45 26 0x61861961a6186986586586186186186186186186186186186186186186186185d86177176176186d871861861861861861861861861861861861861861861865c6175d75d76586586186186186186186186186186186186186186186186185d861861861761a65861861861861861861861861861861861861861861861861761861861a61861a6186186186186186186186186186186186186186186186176175d75d761861a6186186186186186186186186186186186186186186185d75d75d76176d97186186186186186186186186186186186186186186186186585d75d76196187586186186186186186186186186186186186186186186186576196175d769861b6186186186186186186186186186186186186186186185d86595d75d96d861b6186186186186186186186186186186186186186186186185d75d96186596186186186186186186186186186186186186186186186186185d85d85d86596186186186186186186186186186186186186186186186185da5d95d75d8618658618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_27 : checkB 45 27 0x61861961d61861861861861861861861861861861861861861861861861861869965a65869969861861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000069969861b61961a61861861861861861861861861861861861861861861861865861961961961861861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061b618618618618618618618618618618618618618618618618618618618618618618758618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000619618619699618618618618618618618618618618618618618618618618618619698618758618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_28 : checkB 45 28 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_29 : checkB 45 29 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_30 : checkB 45 30 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_31 : checkB 45 31 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_32 : checkB 45 32 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_33 : checkB 45 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert45_34 : checkB 45 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_0 : checkB 46 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_1 : checkB 46 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_2 : checkB 46 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_3 : checkB 46 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_4 : checkB 46 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_5 : checkB 46 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_6 : checkB 46 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_7 : checkB 46 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_8 : checkB 46 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_9 : checkB 46 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_10 : checkB 46 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_11 : checkB 46 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_12 : checkB 46 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_13 : checkB 46 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_14 : checkB 46 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_15 : checkB 46 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_16 : checkB 46 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_17 : checkB 46 17 0x5d961971c618658618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_18 : checkB 46 18 0x5d865761b758618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_19 : checkB 46 19 0x5d86986196186186186186186186186186186186186186186186186186186186175d96196186186186186186186186186186186186186186186186186186185d861761a6586186186186186186186186186186186186186186186186186187576d86597d8618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_20 : checkB 46 20 0x5d861861c6186186186186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d861761c61b618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000657698618658618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_21 : checkB 46 21 0x5d85d96196186986186186186186186186186186186186186186186186186185d76176187186586186186186186186186186186186186186186186186186186185d87186186186186186186186186186186186186186186186186186186186585d861f6186186186186186186186186186186186186186186186186186185db5d869961d6186186186186186186186186186186186186186186186186185d75d761a61b6186186186186186186186186186186186186186186186186185de5d8618758618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_22 : checkB 46 22 0x6575d75d965a6186186186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000006175da5d869b6186186186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d76d76196986186186186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d95d761d698618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_23 : checkB 46 23 0x6177976196586186186186186186186186186186186186186186186186186186196975d961861861861861861861861861861861861861861861861861861861b5d75d96996186186186186186186186186186186186186186186186186185d86576186196186186186186186186186186186186186186186186186186185d96d95d86db6186186186186186186186186186186186186186186186186185da5d76586196186186186186186186186186186186186186186186186186185d85d86586586186186186186186186186186186186186186186186186186185d765761b6d86186186186186186186186186186186186186186186186186186195d86186586186186186186186186186186186186186186186186186186185db5d761a658618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_24 : checkB 46 24 0x61871769a61a6186186186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d98175d86186986186186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000005d761b5d865a6186186186186186186186186186186186186186186186186180000000000000000000000000000000000000000000000000000000000000006186575d969865861861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061865761c698618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_25 : checkB 46 25 0x6186196196186196186186186186186186186186186186186186186186186185da5d95d86186196186186186186186186186186186186186186186186186186175d85dd6196186186186186186186186186186186186186186186186186186585db5d86996186186186186186186186186186186186186186186186186186576177196986586186186186186186186186186186186186186186186186186175da5d97986586186186186186186186186186186186186186186186186186195d85d865f6186186186186186186186186186186186186186186186186186595d76186196186186186186186186186186186186186186186186186186185d86595d965875861861861861861861861861861861861861861861861861871a6176196d86986186186186186186186186186186186186186186186186186575da61a65861861861861861861861861861861861861861861861861861861761765a6586186186186186186186186186186186186186186186186186186d7617658619618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_26 : checkB 46 26 0x65861865861861861861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000069a69861961861861861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000061d61861961861861861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000069865865861861861861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000069871865861861861861861861861861861861861861861861861861861861800000000000000000000000000000000000000000000000000000000000000069a6186d8618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_27 : checkB 46 27 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_28 : checkB 46 28 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_29 : checkB 46 29 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_30 : checkB 46 30 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_31 : checkB 46 31 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_32 : checkB 46 32 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_33 : checkB 46 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert46_34 : checkB 46 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_0 : checkB 47 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_1 : checkB 47 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_2 : checkB 47 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_3 : checkB 47 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_4 : checkB 47 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_5 : checkB 47 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_6 : checkB 47 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_7 : checkB 47 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_8 : checkB 47 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_9 : checkB 47 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_10 : checkB 47 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_11 : checkB 47 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_12 : checkB 47 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_13 : checkB 47 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_14 : checkB 47 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_15 : checkB 47 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_16 : checkB 47 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_17 : checkB 47 17 0x618618618618618618618618618618618618618618618618618618618618618618619618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_18 : checkB 47 18 0x6d8618618618618618618618618618618618618618618618618618618618618659618618618618618618618618618618618618618618618618618618618618619618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_19 : checkB 47 19 0x6186186186186186186186186186186186186186186186186186186186186187586186186186186186186186186186186186186186186186186186186186186986186186186186186186186186186186186186186186186186186186186186dc618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_20 : checkB 47 20 0x61861a618618618618618618618618618618618618618618618618618618618658618618618618618618618618618618618618618618618618618618618618658618618618618618618618618618618618618618618618618618618618618618658618618618618618618618618618618618618618618618618618618618658698618618618618618618618618618618618618618618618618618618618719618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_21 : checkB 47 21 0x65861861861861861861861861861861861861861861861861861861861861875861a61861861861861861861861861861861861861861861861861861861861b618618618618618618618618618618618618618618618618618618618618658618618618618618618618618618618618618618618618618618618618618658618618618618618618618618618618618618618618618618618618618618618698618618618618618618618618618618618618618618618618618618618658618618618618618618618618618618618618618618618618618618618618619618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_22 : checkB 47 22 0x61861861861861861861861861861861861861861861861861861861861861861d6586186186186186186186186186186186186186186186186186186186185d86586186186186186186186186186186186186186186186186186186186185da65861861861861861861861861861861861861861861861861861861861861889861861861861861861861861861861861861861861861861861861861861961861861861861861861861861861861861861861861861861861861861881961861861861861861861861861861861861861861861861861861861861861a61861861861861861861861861861861861861861861861861861861861865b618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_23 : checkB 47 23 0x6d96186186186186186186186186186186186186186186186186186186186185d86186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186185d869861861861861861861861861861861861861861861861861861861861861961861861861861861861861861861861861861861861861861861861861861969861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861865b61861861861861861861861861861861861861861861861861861861861871861861861861861861861861861861861861861861861861861861861861861a618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_24 : checkB 47 24 0x5d86986186186186186186186186186186186186186186186186186186186185dd6d86186186186186186186186186186186186186186186186186186186186186196186186186186186186186186186186186186186186186186186186185d86196186186186186186186186186186186186186186186186186186186185da65861861861861861861861861861861861861861861861861861861861861a6986186186186186186186186186186186186186186186186186186186185d865861861861861861861861861861861861861861861861861861861861861865861861861861861861861861861861861861861861861861861861861869961861861861861861861861861861861861861861861861861861861861861a61861861861861861861861861861861861861861861861861861861861861b658618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_25 : checkB 47 25 0x6186186d861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861865a65861861861861861861861861861861861861861861861861861861861861a6186186186186186186186186186186186186186186186186186186186186186196186186186186186186186186186186186186186186186186186186186196186186186186186186186186186186186186186186186186186186186186186586186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186586586186186186186186186186186186186186186186186186186186186186d861861861861861861861861861861861861861861861861861861861861865b61861861861861861861861861861861861861861861861861861861861865861861861861861861861861861861861861861861861861861861861861861d6d8618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_26 : checkB 47 26 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_27 : checkB 47 27 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_28 : checkB 47 28 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_29 : checkB 47 29 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_30 : checkB 47 30 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_31 : checkB 47 31 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_32 : checkB 47 32 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_33 : checkB 47 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert47_34 : checkB 47 34 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_0 : checkB 48 0 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_1 : checkB 48 1 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_2 : checkB 48 2 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_3 : checkB 48 3 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_4 : checkB 48 4 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_5 : checkB 48 5 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_6 : checkB 48 6 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_7 : checkB 48 7 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_8 : checkB 48 8 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_9 : checkB 48 9 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_10 : checkB 48 10 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_11 : checkB 48 11 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_12 : checkB 48 12 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_13 : checkB 48 13 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_14 : checkB 48 14 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_15 : checkB 48 15 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_16 : checkB 48 16 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_17 : checkB 48 17 0x618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_18 : checkB 48 18 0x618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_19 : checkB 48 19 0x618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_20 : checkB 48 20 0x618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_21 : checkB 48 21 0x618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_22 : checkB 48 22 0x618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_23 : checkB 48 23 0x618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_24 : checkB 48 24 0x618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000618618618618618618618618618618618618618618618618618618618618618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_25 : checkB 48 25 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_26 : checkB 48 26 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_27 : checkB 48 27 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_28 : checkB 48 28 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_29 : checkB 48 29 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_30 : checkB 48 30 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_31 : checkB 48 31 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_32 : checkB 48 32 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_33 : checkB 48 33 0x0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert48_34 : checkB 48 34 0x0 = true := by decide +kernel
end RankFour

namespace RankFour
theorem slab38 : ∀ b ≤ 34, Fits 38 b :=
  (up (p := (Fits 38)) (k := 33) (up (p := (Fits 38)) (k := 32) (up (p := (Fits 38)) (k := 31) (up (p := (Fits 38)) (k := 30) (up (p := (Fits 38)) (k := 29) (up (p := (Fits 38)) (k := 28) (up (p := (Fits 38)) (k := 27) (up (p := (Fits 38)) (k := 26) (up (p := (Fits 38)) (k := 25) (up (p := (Fits 38)) (k := 24) (up (p := (Fits 38)) (k := 23) (up (p := (Fits 38)) (k := 22) (up (p := (Fits 38)) (k := 21) (up (p := (Fits 38)) (k := 20) (up (p := (Fits 38)) (k := 19) (up (p := (Fits 38)) (k := 18) (up (p := (Fits 38)) (k := 17) (up (p := (Fits 38)) (k := 16) (up (p := (Fits 38)) (k := 15) (up (p := (Fits 38)) (k := 14) (up (p := (Fits 38)) (k := 13) (up (p := (Fits 38)) (k := 12) (up (p := (Fits 38)) (k := 11) (up (p := (Fits 38)) (k := 10) (up (p := (Fits 38)) (k := 9) (up (p := (Fits 38)) (k := 8) (up (p := (Fits 38)) (k := 7) (up (p := (Fits 38)) (k := 6) (up (p := (Fits 38)) (k := 5) (up (p := (Fits 38)) (k := 4) (up (p := (Fits 38)) (k := 3) (up (p := (Fits 38)) (k := 2) (up (p := (Fits 38)) (k := 1) (up (p := (Fits 38)) (k := 0) (first (p := (Fits 38)) ⟨_,cert38_0⟩)
    ⟨_,cert38_1⟩)
    ⟨_,cert38_2⟩)
    ⟨_,cert38_3⟩)
    ⟨_,cert38_4⟩)
    ⟨_,cert38_5⟩)
    ⟨_,cert38_6⟩)
    ⟨_,cert38_7⟩)
    ⟨_,cert38_8⟩)
    ⟨_,cert38_9⟩)
    ⟨_,cert38_10⟩)
    ⟨_,cert38_11⟩)
    ⟨_,cert38_12⟩)
    ⟨_,cert38_13⟩)
    ⟨_,cert38_14⟩)
    ⟨_,cert38_15⟩)
    ⟨_,cert38_16⟩)
    ⟨_,cert38_17⟩)
    ⟨_,cert38_18⟩)
    ⟨_,cert38_19⟩)
    ⟨_,cert38_20⟩)
    ⟨_,cert38_21⟩)
    ⟨_,cert38_22⟩)
    ⟨_,cert38_23⟩)
    ⟨_,cert38_24⟩)
    ⟨_,cert38_25⟩)
    ⟨_,cert38_26⟩)
    ⟨_,cert38_27⟩)
    ⟨_,cert38_28⟩)
    ⟨_,cert38_29⟩)
    ⟨_,cert38_30⟩)
    ⟨_,cert38_31⟩)
    ⟨_,cert38_32⟩)
    ⟨_,cert38_33⟩)
    ⟨_,cert38_34⟩)
theorem slab39 : ∀ b ≤ 34, Fits 39 b :=
  (up (p := (Fits 39)) (k := 33) (up (p := (Fits 39)) (k := 32) (up (p := (Fits 39)) (k := 31) (up (p := (Fits 39)) (k := 30) (up (p := (Fits 39)) (k := 29) (up (p := (Fits 39)) (k := 28) (up (p := (Fits 39)) (k := 27) (up (p := (Fits 39)) (k := 26) (up (p := (Fits 39)) (k := 25) (up (p := (Fits 39)) (k := 24) (up (p := (Fits 39)) (k := 23) (up (p := (Fits 39)) (k := 22) (up (p := (Fits 39)) (k := 21) (up (p := (Fits 39)) (k := 20) (up (p := (Fits 39)) (k := 19) (up (p := (Fits 39)) (k := 18) (up (p := (Fits 39)) (k := 17) (up (p := (Fits 39)) (k := 16) (up (p := (Fits 39)) (k := 15) (up (p := (Fits 39)) (k := 14) (up (p := (Fits 39)) (k := 13) (up (p := (Fits 39)) (k := 12) (up (p := (Fits 39)) (k := 11) (up (p := (Fits 39)) (k := 10) (up (p := (Fits 39)) (k := 9) (up (p := (Fits 39)) (k := 8) (up (p := (Fits 39)) (k := 7) (up (p := (Fits 39)) (k := 6) (up (p := (Fits 39)) (k := 5) (up (p := (Fits 39)) (k := 4) (up (p := (Fits 39)) (k := 3) (up (p := (Fits 39)) (k := 2) (up (p := (Fits 39)) (k := 1) (up (p := (Fits 39)) (k := 0) (first (p := (Fits 39)) ⟨_,cert39_0⟩)
    ⟨_,cert39_1⟩)
    ⟨_,cert39_2⟩)
    ⟨_,cert39_3⟩)
    ⟨_,cert39_4⟩)
    ⟨_,cert39_5⟩)
    ⟨_,cert39_6⟩)
    ⟨_,cert39_7⟩)
    ⟨_,cert39_8⟩)
    ⟨_,cert39_9⟩)
    ⟨_,cert39_10⟩)
    ⟨_,cert39_11⟩)
    ⟨_,cert39_12⟩)
    ⟨_,cert39_13⟩)
    ⟨_,cert39_14⟩)
    ⟨_,cert39_15⟩)
    ⟨_,cert39_16⟩)
    ⟨_,cert39_17⟩)
    ⟨_,cert39_18⟩)
    ⟨_,cert39_19⟩)
    ⟨_,cert39_20⟩)
    ⟨_,cert39_21⟩)
    ⟨_,cert39_22⟩)
    ⟨_,cert39_23⟩)
    ⟨_,cert39_24⟩)
    ⟨_,cert39_25⟩)
    ⟨_,cert39_26⟩)
    ⟨_,cert39_27⟩)
    ⟨_,cert39_28⟩)
    ⟨_,cert39_29⟩)
    ⟨_,cert39_30⟩)
    ⟨_,cert39_31⟩)
    ⟨_,cert39_32⟩)
    ⟨_,cert39_33⟩)
    ⟨_,cert39_34⟩)
theorem slab40 : ∀ b ≤ 34, Fits 40 b :=
  (up (p := (Fits 40)) (k := 33) (up (p := (Fits 40)) (k := 32) (up (p := (Fits 40)) (k := 31) (up (p := (Fits 40)) (k := 30) (up (p := (Fits 40)) (k := 29) (up (p := (Fits 40)) (k := 28) (up (p := (Fits 40)) (k := 27) (up (p := (Fits 40)) (k := 26) (up (p := (Fits 40)) (k := 25) (up (p := (Fits 40)) (k := 24) (up (p := (Fits 40)) (k := 23) (up (p := (Fits 40)) (k := 22) (up (p := (Fits 40)) (k := 21) (up (p := (Fits 40)) (k := 20) (up (p := (Fits 40)) (k := 19) (up (p := (Fits 40)) (k := 18) (up (p := (Fits 40)) (k := 17) (up (p := (Fits 40)) (k := 16) (up (p := (Fits 40)) (k := 15) (up (p := (Fits 40)) (k := 14) (up (p := (Fits 40)) (k := 13) (up (p := (Fits 40)) (k := 12) (up (p := (Fits 40)) (k := 11) (up (p := (Fits 40)) (k := 10) (up (p := (Fits 40)) (k := 9) (up (p := (Fits 40)) (k := 8) (up (p := (Fits 40)) (k := 7) (up (p := (Fits 40)) (k := 6) (up (p := (Fits 40)) (k := 5) (up (p := (Fits 40)) (k := 4) (up (p := (Fits 40)) (k := 3) (up (p := (Fits 40)) (k := 2) (up (p := (Fits 40)) (k := 1) (up (p := (Fits 40)) (k := 0) (first (p := (Fits 40)) ⟨_,cert40_0⟩)
    ⟨_,cert40_1⟩)
    ⟨_,cert40_2⟩)
    ⟨_,cert40_3⟩)
    ⟨_,cert40_4⟩)
    ⟨_,cert40_5⟩)
    ⟨_,cert40_6⟩)
    ⟨_,cert40_7⟩)
    ⟨_,cert40_8⟩)
    ⟨_,cert40_9⟩)
    ⟨_,cert40_10⟩)
    ⟨_,cert40_11⟩)
    ⟨_,cert40_12⟩)
    ⟨_,cert40_13⟩)
    ⟨_,cert40_14⟩)
    ⟨_,cert40_15⟩)
    ⟨_,cert40_16⟩)
    ⟨_,cert40_17⟩)
    ⟨_,cert40_18⟩)
    ⟨_,cert40_19⟩)
    ⟨_,cert40_20⟩)
    ⟨_,cert40_21⟩)
    ⟨_,cert40_22⟩)
    ⟨_,cert40_23⟩)
    ⟨_,cert40_24⟩)
    ⟨_,cert40_25⟩)
    ⟨_,cert40_26⟩)
    ⟨_,cert40_27⟩)
    ⟨_,cert40_28⟩)
    ⟨_,cert40_29⟩)
    ⟨_,cert40_30⟩)
    ⟨_,cert40_31⟩)
    ⟨_,cert40_32⟩)
    ⟨_,cert40_33⟩)
    ⟨_,cert40_34⟩)
theorem slab41 : ∀ b ≤ 34, Fits 41 b :=
  (up (p := (Fits 41)) (k := 33) (up (p := (Fits 41)) (k := 32) (up (p := (Fits 41)) (k := 31) (up (p := (Fits 41)) (k := 30) (up (p := (Fits 41)) (k := 29) (up (p := (Fits 41)) (k := 28) (up (p := (Fits 41)) (k := 27) (up (p := (Fits 41)) (k := 26) (up (p := (Fits 41)) (k := 25) (up (p := (Fits 41)) (k := 24) (up (p := (Fits 41)) (k := 23) (up (p := (Fits 41)) (k := 22) (up (p := (Fits 41)) (k := 21) (up (p := (Fits 41)) (k := 20) (up (p := (Fits 41)) (k := 19) (up (p := (Fits 41)) (k := 18) (up (p := (Fits 41)) (k := 17) (up (p := (Fits 41)) (k := 16) (up (p := (Fits 41)) (k := 15) (up (p := (Fits 41)) (k := 14) (up (p := (Fits 41)) (k := 13) (up (p := (Fits 41)) (k := 12) (up (p := (Fits 41)) (k := 11) (up (p := (Fits 41)) (k := 10) (up (p := (Fits 41)) (k := 9) (up (p := (Fits 41)) (k := 8) (up (p := (Fits 41)) (k := 7) (up (p := (Fits 41)) (k := 6) (up (p := (Fits 41)) (k := 5) (up (p := (Fits 41)) (k := 4) (up (p := (Fits 41)) (k := 3) (up (p := (Fits 41)) (k := 2) (up (p := (Fits 41)) (k := 1) (up (p := (Fits 41)) (k := 0) (first (p := (Fits 41)) ⟨_,cert41_0⟩)
    ⟨_,cert41_1⟩)
    ⟨_,cert41_2⟩)
    ⟨_,cert41_3⟩)
    ⟨_,cert41_4⟩)
    ⟨_,cert41_5⟩)
    ⟨_,cert41_6⟩)
    ⟨_,cert41_7⟩)
    ⟨_,cert41_8⟩)
    ⟨_,cert41_9⟩)
    ⟨_,cert41_10⟩)
    ⟨_,cert41_11⟩)
    ⟨_,cert41_12⟩)
    ⟨_,cert41_13⟩)
    ⟨_,cert41_14⟩)
    ⟨_,cert41_15⟩)
    ⟨_,cert41_16⟩)
    ⟨_,cert41_17⟩)
    ⟨_,cert41_18⟩)
    ⟨_,cert41_19⟩)
    ⟨_,cert41_20⟩)
    ⟨_,cert41_21⟩)
    ⟨_,cert41_22⟩)
    ⟨_,cert41_23⟩)
    ⟨_,cert41_24⟩)
    ⟨_,cert41_25⟩)
    ⟨_,cert41_26⟩)
    ⟨_,cert41_27⟩)
    ⟨_,cert41_28⟩)
    ⟨_,cert41_29⟩)
    ⟨_,cert41_30⟩)
    ⟨_,cert41_31⟩)
    ⟨_,cert41_32⟩)
    ⟨_,cert41_33⟩)
    ⟨_,cert41_34⟩)
theorem slab42 : ∀ b ≤ 34, Fits 42 b :=
  (up (p := (Fits 42)) (k := 33) (up (p := (Fits 42)) (k := 32) (up (p := (Fits 42)) (k := 31) (up (p := (Fits 42)) (k := 30) (up (p := (Fits 42)) (k := 29) (up (p := (Fits 42)) (k := 28) (up (p := (Fits 42)) (k := 27) (up (p := (Fits 42)) (k := 26) (up (p := (Fits 42)) (k := 25) (up (p := (Fits 42)) (k := 24) (up (p := (Fits 42)) (k := 23) (up (p := (Fits 42)) (k := 22) (up (p := (Fits 42)) (k := 21) (up (p := (Fits 42)) (k := 20) (up (p := (Fits 42)) (k := 19) (up (p := (Fits 42)) (k := 18) (up (p := (Fits 42)) (k := 17) (up (p := (Fits 42)) (k := 16) (up (p := (Fits 42)) (k := 15) (up (p := (Fits 42)) (k := 14) (up (p := (Fits 42)) (k := 13) (up (p := (Fits 42)) (k := 12) (up (p := (Fits 42)) (k := 11) (up (p := (Fits 42)) (k := 10) (up (p := (Fits 42)) (k := 9) (up (p := (Fits 42)) (k := 8) (up (p := (Fits 42)) (k := 7) (up (p := (Fits 42)) (k := 6) (up (p := (Fits 42)) (k := 5) (up (p := (Fits 42)) (k := 4) (up (p := (Fits 42)) (k := 3) (up (p := (Fits 42)) (k := 2) (up (p := (Fits 42)) (k := 1) (up (p := (Fits 42)) (k := 0) (first (p := (Fits 42)) ⟨_,cert42_0⟩)
    ⟨_,cert42_1⟩)
    ⟨_,cert42_2⟩)
    ⟨_,cert42_3⟩)
    ⟨_,cert42_4⟩)
    ⟨_,cert42_5⟩)
    ⟨_,cert42_6⟩)
    ⟨_,cert42_7⟩)
    ⟨_,cert42_8⟩)
    ⟨_,cert42_9⟩)
    ⟨_,cert42_10⟩)
    ⟨_,cert42_11⟩)
    ⟨_,cert42_12⟩)
    ⟨_,cert42_13⟩)
    ⟨_,cert42_14⟩)
    ⟨_,cert42_15⟩)
    ⟨_,cert42_16⟩)
    ⟨_,cert42_17⟩)
    ⟨_,cert42_18⟩)
    ⟨_,cert42_19⟩)
    ⟨_,cert42_20⟩)
    ⟨_,cert42_21⟩)
    ⟨_,cert42_22⟩)
    ⟨_,cert42_23⟩)
    ⟨_,cert42_24⟩)
    ⟨_,cert42_25⟩)
    ⟨_,cert42_26⟩)
    ⟨_,cert42_27⟩)
    ⟨_,cert42_28⟩)
    ⟨_,cert42_29⟩)
    ⟨_,cert42_30⟩)
    ⟨_,cert42_31⟩)
    ⟨_,cert42_32⟩)
    ⟨_,cert42_33⟩)
    ⟨_,cert42_34⟩)
theorem slab43 : ∀ b ≤ 34, Fits 43 b :=
  (up (p := (Fits 43)) (k := 33) (up (p := (Fits 43)) (k := 32) (up (p := (Fits 43)) (k := 31) (up (p := (Fits 43)) (k := 30) (up (p := (Fits 43)) (k := 29) (up (p := (Fits 43)) (k := 28) (up (p := (Fits 43)) (k := 27) (up (p := (Fits 43)) (k := 26) (up (p := (Fits 43)) (k := 25) (up (p := (Fits 43)) (k := 24) (up (p := (Fits 43)) (k := 23) (up (p := (Fits 43)) (k := 22) (up (p := (Fits 43)) (k := 21) (up (p := (Fits 43)) (k := 20) (up (p := (Fits 43)) (k := 19) (up (p := (Fits 43)) (k := 18) (up (p := (Fits 43)) (k := 17) (up (p := (Fits 43)) (k := 16) (up (p := (Fits 43)) (k := 15) (up (p := (Fits 43)) (k := 14) (up (p := (Fits 43)) (k := 13) (up (p := (Fits 43)) (k := 12) (up (p := (Fits 43)) (k := 11) (up (p := (Fits 43)) (k := 10) (up (p := (Fits 43)) (k := 9) (up (p := (Fits 43)) (k := 8) (up (p := (Fits 43)) (k := 7) (up (p := (Fits 43)) (k := 6) (up (p := (Fits 43)) (k := 5) (up (p := (Fits 43)) (k := 4) (up (p := (Fits 43)) (k := 3) (up (p := (Fits 43)) (k := 2) (up (p := (Fits 43)) (k := 1) (up (p := (Fits 43)) (k := 0) (first (p := (Fits 43)) ⟨_,cert43_0⟩)
    ⟨_,cert43_1⟩)
    ⟨_,cert43_2⟩)
    ⟨_,cert43_3⟩)
    ⟨_,cert43_4⟩)
    ⟨_,cert43_5⟩)
    ⟨_,cert43_6⟩)
    ⟨_,cert43_7⟩)
    ⟨_,cert43_8⟩)
    ⟨_,cert43_9⟩)
    ⟨_,cert43_10⟩)
    ⟨_,cert43_11⟩)
    ⟨_,cert43_12⟩)
    ⟨_,cert43_13⟩)
    ⟨_,cert43_14⟩)
    ⟨_,cert43_15⟩)
    ⟨_,cert43_16⟩)
    ⟨_,cert43_17⟩)
    ⟨_,cert43_18⟩)
    ⟨_,cert43_19⟩)
    ⟨_,cert43_20⟩)
    ⟨_,cert43_21⟩)
    ⟨_,cert43_22⟩)
    ⟨_,cert43_23⟩)
    ⟨_,cert43_24⟩)
    ⟨_,cert43_25⟩)
    ⟨_,cert43_26⟩)
    ⟨_,cert43_27⟩)
    ⟨_,cert43_28⟩)
    ⟨_,cert43_29⟩)
    ⟨_,cert43_30⟩)
    ⟨_,cert43_31⟩)
    ⟨_,cert43_32⟩)
    ⟨_,cert43_33⟩)
    ⟨_,cert43_34⟩)
theorem slab44 : ∀ b ≤ 34, Fits 44 b :=
  (up (p := (Fits 44)) (k := 33) (up (p := (Fits 44)) (k := 32) (up (p := (Fits 44)) (k := 31) (up (p := (Fits 44)) (k := 30) (up (p := (Fits 44)) (k := 29) (up (p := (Fits 44)) (k := 28) (up (p := (Fits 44)) (k := 27) (up (p := (Fits 44)) (k := 26) (up (p := (Fits 44)) (k := 25) (up (p := (Fits 44)) (k := 24) (up (p := (Fits 44)) (k := 23) (up (p := (Fits 44)) (k := 22) (up (p := (Fits 44)) (k := 21) (up (p := (Fits 44)) (k := 20) (up (p := (Fits 44)) (k := 19) (up (p := (Fits 44)) (k := 18) (up (p := (Fits 44)) (k := 17) (up (p := (Fits 44)) (k := 16) (up (p := (Fits 44)) (k := 15) (up (p := (Fits 44)) (k := 14) (up (p := (Fits 44)) (k := 13) (up (p := (Fits 44)) (k := 12) (up (p := (Fits 44)) (k := 11) (up (p := (Fits 44)) (k := 10) (up (p := (Fits 44)) (k := 9) (up (p := (Fits 44)) (k := 8) (up (p := (Fits 44)) (k := 7) (up (p := (Fits 44)) (k := 6) (up (p := (Fits 44)) (k := 5) (up (p := (Fits 44)) (k := 4) (up (p := (Fits 44)) (k := 3) (up (p := (Fits 44)) (k := 2) (up (p := (Fits 44)) (k := 1) (up (p := (Fits 44)) (k := 0) (first (p := (Fits 44)) ⟨_,cert44_0⟩)
    ⟨_,cert44_1⟩)
    ⟨_,cert44_2⟩)
    ⟨_,cert44_3⟩)
    ⟨_,cert44_4⟩)
    ⟨_,cert44_5⟩)
    ⟨_,cert44_6⟩)
    ⟨_,cert44_7⟩)
    ⟨_,cert44_8⟩)
    ⟨_,cert44_9⟩)
    ⟨_,cert44_10⟩)
    ⟨_,cert44_11⟩)
    ⟨_,cert44_12⟩)
    ⟨_,cert44_13⟩)
    ⟨_,cert44_14⟩)
    ⟨_,cert44_15⟩)
    ⟨_,cert44_16⟩)
    ⟨_,cert44_17⟩)
    ⟨_,cert44_18⟩)
    ⟨_,cert44_19⟩)
    ⟨_,cert44_20⟩)
    ⟨_,cert44_21⟩)
    ⟨_,cert44_22⟩)
    ⟨_,cert44_23⟩)
    ⟨_,cert44_24⟩)
    ⟨_,cert44_25⟩)
    ⟨_,cert44_26⟩)
    ⟨_,cert44_27⟩)
    ⟨_,cert44_28⟩)
    ⟨_,cert44_29⟩)
    ⟨_,cert44_30⟩)
    ⟨_,cert44_31⟩)
    ⟨_,cert44_32⟩)
    ⟨_,cert44_33⟩)
    ⟨_,cert44_34⟩)
theorem slab45 : ∀ b ≤ 34, Fits 45 b :=
  (up (p := (Fits 45)) (k := 33) (up (p := (Fits 45)) (k := 32) (up (p := (Fits 45)) (k := 31) (up (p := (Fits 45)) (k := 30) (up (p := (Fits 45)) (k := 29) (up (p := (Fits 45)) (k := 28) (up (p := (Fits 45)) (k := 27) (up (p := (Fits 45)) (k := 26) (up (p := (Fits 45)) (k := 25) (up (p := (Fits 45)) (k := 24) (up (p := (Fits 45)) (k := 23) (up (p := (Fits 45)) (k := 22) (up (p := (Fits 45)) (k := 21) (up (p := (Fits 45)) (k := 20) (up (p := (Fits 45)) (k := 19) (up (p := (Fits 45)) (k := 18) (up (p := (Fits 45)) (k := 17) (up (p := (Fits 45)) (k := 16) (up (p := (Fits 45)) (k := 15) (up (p := (Fits 45)) (k := 14) (up (p := (Fits 45)) (k := 13) (up (p := (Fits 45)) (k := 12) (up (p := (Fits 45)) (k := 11) (up (p := (Fits 45)) (k := 10) (up (p := (Fits 45)) (k := 9) (up (p := (Fits 45)) (k := 8) (up (p := (Fits 45)) (k := 7) (up (p := (Fits 45)) (k := 6) (up (p := (Fits 45)) (k := 5) (up (p := (Fits 45)) (k := 4) (up (p := (Fits 45)) (k := 3) (up (p := (Fits 45)) (k := 2) (up (p := (Fits 45)) (k := 1) (up (p := (Fits 45)) (k := 0) (first (p := (Fits 45)) ⟨_,cert45_0⟩)
    ⟨_,cert45_1⟩)
    ⟨_,cert45_2⟩)
    ⟨_,cert45_3⟩)
    ⟨_,cert45_4⟩)
    ⟨_,cert45_5⟩)
    ⟨_,cert45_6⟩)
    ⟨_,cert45_7⟩)
    ⟨_,cert45_8⟩)
    ⟨_,cert45_9⟩)
    ⟨_,cert45_10⟩)
    ⟨_,cert45_11⟩)
    ⟨_,cert45_12⟩)
    ⟨_,cert45_13⟩)
    ⟨_,cert45_14⟩)
    ⟨_,cert45_15⟩)
    ⟨_,cert45_16⟩)
    ⟨_,cert45_17⟩)
    ⟨_,cert45_18⟩)
    ⟨_,cert45_19⟩)
    ⟨_,cert45_20⟩)
    ⟨_,cert45_21⟩)
    ⟨_,cert45_22⟩)
    ⟨_,cert45_23⟩)
    ⟨_,cert45_24⟩)
    ⟨_,cert45_25⟩)
    ⟨_,cert45_26⟩)
    ⟨_,cert45_27⟩)
    ⟨_,cert45_28⟩)
    ⟨_,cert45_29⟩)
    ⟨_,cert45_30⟩)
    ⟨_,cert45_31⟩)
    ⟨_,cert45_32⟩)
    ⟨_,cert45_33⟩)
    ⟨_,cert45_34⟩)
theorem slab46 : ∀ b ≤ 34, Fits 46 b :=
  (up (p := (Fits 46)) (k := 33) (up (p := (Fits 46)) (k := 32) (up (p := (Fits 46)) (k := 31) (up (p := (Fits 46)) (k := 30) (up (p := (Fits 46)) (k := 29) (up (p := (Fits 46)) (k := 28) (up (p := (Fits 46)) (k := 27) (up (p := (Fits 46)) (k := 26) (up (p := (Fits 46)) (k := 25) (up (p := (Fits 46)) (k := 24) (up (p := (Fits 46)) (k := 23) (up (p := (Fits 46)) (k := 22) (up (p := (Fits 46)) (k := 21) (up (p := (Fits 46)) (k := 20) (up (p := (Fits 46)) (k := 19) (up (p := (Fits 46)) (k := 18) (up (p := (Fits 46)) (k := 17) (up (p := (Fits 46)) (k := 16) (up (p := (Fits 46)) (k := 15) (up (p := (Fits 46)) (k := 14) (up (p := (Fits 46)) (k := 13) (up (p := (Fits 46)) (k := 12) (up (p := (Fits 46)) (k := 11) (up (p := (Fits 46)) (k := 10) (up (p := (Fits 46)) (k := 9) (up (p := (Fits 46)) (k := 8) (up (p := (Fits 46)) (k := 7) (up (p := (Fits 46)) (k := 6) (up (p := (Fits 46)) (k := 5) (up (p := (Fits 46)) (k := 4) (up (p := (Fits 46)) (k := 3) (up (p := (Fits 46)) (k := 2) (up (p := (Fits 46)) (k := 1) (up (p := (Fits 46)) (k := 0) (first (p := (Fits 46)) ⟨_,cert46_0⟩)
    ⟨_,cert46_1⟩)
    ⟨_,cert46_2⟩)
    ⟨_,cert46_3⟩)
    ⟨_,cert46_4⟩)
    ⟨_,cert46_5⟩)
    ⟨_,cert46_6⟩)
    ⟨_,cert46_7⟩)
    ⟨_,cert46_8⟩)
    ⟨_,cert46_9⟩)
    ⟨_,cert46_10⟩)
    ⟨_,cert46_11⟩)
    ⟨_,cert46_12⟩)
    ⟨_,cert46_13⟩)
    ⟨_,cert46_14⟩)
    ⟨_,cert46_15⟩)
    ⟨_,cert46_16⟩)
    ⟨_,cert46_17⟩)
    ⟨_,cert46_18⟩)
    ⟨_,cert46_19⟩)
    ⟨_,cert46_20⟩)
    ⟨_,cert46_21⟩)
    ⟨_,cert46_22⟩)
    ⟨_,cert46_23⟩)
    ⟨_,cert46_24⟩)
    ⟨_,cert46_25⟩)
    ⟨_,cert46_26⟩)
    ⟨_,cert46_27⟩)
    ⟨_,cert46_28⟩)
    ⟨_,cert46_29⟩)
    ⟨_,cert46_30⟩)
    ⟨_,cert46_31⟩)
    ⟨_,cert46_32⟩)
    ⟨_,cert46_33⟩)
    ⟨_,cert46_34⟩)
theorem slab47 : ∀ b ≤ 34, Fits 47 b :=
  (up (p := (Fits 47)) (k := 33) (up (p := (Fits 47)) (k := 32) (up (p := (Fits 47)) (k := 31) (up (p := (Fits 47)) (k := 30) (up (p := (Fits 47)) (k := 29) (up (p := (Fits 47)) (k := 28) (up (p := (Fits 47)) (k := 27) (up (p := (Fits 47)) (k := 26) (up (p := (Fits 47)) (k := 25) (up (p := (Fits 47)) (k := 24) (up (p := (Fits 47)) (k := 23) (up (p := (Fits 47)) (k := 22) (up (p := (Fits 47)) (k := 21) (up (p := (Fits 47)) (k := 20) (up (p := (Fits 47)) (k := 19) (up (p := (Fits 47)) (k := 18) (up (p := (Fits 47)) (k := 17) (up (p := (Fits 47)) (k := 16) (up (p := (Fits 47)) (k := 15) (up (p := (Fits 47)) (k := 14) (up (p := (Fits 47)) (k := 13) (up (p := (Fits 47)) (k := 12) (up (p := (Fits 47)) (k := 11) (up (p := (Fits 47)) (k := 10) (up (p := (Fits 47)) (k := 9) (up (p := (Fits 47)) (k := 8) (up (p := (Fits 47)) (k := 7) (up (p := (Fits 47)) (k := 6) (up (p := (Fits 47)) (k := 5) (up (p := (Fits 47)) (k := 4) (up (p := (Fits 47)) (k := 3) (up (p := (Fits 47)) (k := 2) (up (p := (Fits 47)) (k := 1) (up (p := (Fits 47)) (k := 0) (first (p := (Fits 47)) ⟨_,cert47_0⟩)
    ⟨_,cert47_1⟩)
    ⟨_,cert47_2⟩)
    ⟨_,cert47_3⟩)
    ⟨_,cert47_4⟩)
    ⟨_,cert47_5⟩)
    ⟨_,cert47_6⟩)
    ⟨_,cert47_7⟩)
    ⟨_,cert47_8⟩)
    ⟨_,cert47_9⟩)
    ⟨_,cert47_10⟩)
    ⟨_,cert47_11⟩)
    ⟨_,cert47_12⟩)
    ⟨_,cert47_13⟩)
    ⟨_,cert47_14⟩)
    ⟨_,cert47_15⟩)
    ⟨_,cert47_16⟩)
    ⟨_,cert47_17⟩)
    ⟨_,cert47_18⟩)
    ⟨_,cert47_19⟩)
    ⟨_,cert47_20⟩)
    ⟨_,cert47_21⟩)
    ⟨_,cert47_22⟩)
    ⟨_,cert47_23⟩)
    ⟨_,cert47_24⟩)
    ⟨_,cert47_25⟩)
    ⟨_,cert47_26⟩)
    ⟨_,cert47_27⟩)
    ⟨_,cert47_28⟩)
    ⟨_,cert47_29⟩)
    ⟨_,cert47_30⟩)
    ⟨_,cert47_31⟩)
    ⟨_,cert47_32⟩)
    ⟨_,cert47_33⟩)
    ⟨_,cert47_34⟩)
theorem slab48 : ∀ b ≤ 34, Fits 48 b :=
  (up (p := (Fits 48)) (k := 33) (up (p := (Fits 48)) (k := 32) (up (p := (Fits 48)) (k := 31) (up (p := (Fits 48)) (k := 30) (up (p := (Fits 48)) (k := 29) (up (p := (Fits 48)) (k := 28) (up (p := (Fits 48)) (k := 27) (up (p := (Fits 48)) (k := 26) (up (p := (Fits 48)) (k := 25) (up (p := (Fits 48)) (k := 24) (up (p := (Fits 48)) (k := 23) (up (p := (Fits 48)) (k := 22) (up (p := (Fits 48)) (k := 21) (up (p := (Fits 48)) (k := 20) (up (p := (Fits 48)) (k := 19) (up (p := (Fits 48)) (k := 18) (up (p := (Fits 48)) (k := 17) (up (p := (Fits 48)) (k := 16) (up (p := (Fits 48)) (k := 15) (up (p := (Fits 48)) (k := 14) (up (p := (Fits 48)) (k := 13) (up (p := (Fits 48)) (k := 12) (up (p := (Fits 48)) (k := 11) (up (p := (Fits 48)) (k := 10) (up (p := (Fits 48)) (k := 9) (up (p := (Fits 48)) (k := 8) (up (p := (Fits 48)) (k := 7) (up (p := (Fits 48)) (k := 6) (up (p := (Fits 48)) (k := 5) (up (p := (Fits 48)) (k := 4) (up (p := (Fits 48)) (k := 3) (up (p := (Fits 48)) (k := 2) (up (p := (Fits 48)) (k := 1) (up (p := (Fits 48)) (k := 0) (first (p := (Fits 48)) ⟨_,cert48_0⟩)
    ⟨_,cert48_1⟩)
    ⟨_,cert48_2⟩)
    ⟨_,cert48_3⟩)
    ⟨_,cert48_4⟩)
    ⟨_,cert48_5⟩)
    ⟨_,cert48_6⟩)
    ⟨_,cert48_7⟩)
    ⟨_,cert48_8⟩)
    ⟨_,cert48_9⟩)
    ⟨_,cert48_10⟩)
    ⟨_,cert48_11⟩)
    ⟨_,cert48_12⟩)
    ⟨_,cert48_13⟩)
    ⟨_,cert48_14⟩)
    ⟨_,cert48_15⟩)
    ⟨_,cert48_16⟩)
    ⟨_,cert48_17⟩)
    ⟨_,cert48_18⟩)
    ⟨_,cert48_19⟩)
    ⟨_,cert48_20⟩)
    ⟨_,cert48_21⟩)
    ⟨_,cert48_22⟩)
    ⟨_,cert48_23⟩)
    ⟨_,cert48_24⟩)
    ⟨_,cert48_25⟩)
    ⟨_,cert48_26⟩)
    ⟨_,cert48_27⟩)
    ⟨_,cert48_28⟩)
    ⟨_,cert48_29⟩)
    ⟨_,cert48_30⟩)
    ⟨_,cert48_31⟩)
    ⟨_,cert48_32⟩)
    ⟨_,cert48_33⟩)
    ⟨_,cert48_34⟩)
theorem allSlabs : ∀ i ≤ 10, ∀ b ≤ 34, Fits (38+i) b :=
  (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 9) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 8) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 7) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 6) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 5) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 4) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 3) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 2) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 1) (up (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) (k := 0) (first (p := (fun i => ∀ b ≤ 34, Fits (38+i) b)) slab38)
    slab39)
    slab40)
    slab41)
    slab42)
    slab43)
    slab44)
    slab45)
    slab46)
    slab47)
    slab48)

-- Biased coordinates, largest first. No table parameter in this theorem.
theorem allWitnesses (a b c d s : ℕ) (lo : 38 ≤ a) (hi : a ≤ 48)
    (ok : admissible a b c d = true) (hs : s < 42) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ wt (central n ^^^ flip n s a b c d) % 2 = 1 := by
  have ho := ok
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
  have h := allSlabs (a-38) (by omega) b (by omega)
  rw [show 38+(a-38) = a by omega] at h
  exact carry_witness h ok hs

end RankFour

namespace RankFour

def Eligible (w : Quad) : Prop :=
  mass w = 96 ∧ mass (pos w) ≤ 24 ∧
  (38 ≤ w.1 ∨ 38 ≤ w.2.1 ∨ 38 ≤ w.2.2.1 ∨ 38 ≤ w.2.2.2) ∧
  ∀ k : ℤ, (k ∣ (w.1:ℤ)-24 ∧ k ∣ (w.2.1:ℤ)-24 ∧ k ∣ (w.2.2.1:ℤ)-24 ∧
    k ∣ (w.2.2.2:ℤ)-24) → k ∣ 1

def Complete (w : Quad) := Eligible w → ∀ s : ℕ, s < 42 →
  ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ wt (total n s w) % 2 = 1

inductive Switch where
  | ab | cd | ac | bd | bc

def sw (t : Switch) (x : Quad) : Quad :=
  let (a,b,c,d) := x
  match t with
  | .ab => (b,a,c,d)
  | .cd => (a,b,d,c)
  | .ac => (c,b,a,d)
  | .bd => (a,d,c,b)
  | .bc => (a,c,b,d)

theorem sw_inv (t : Switch) (x : Quad) : sw t (sw t x) = x := by cases t <;> rfl
theorem sw_mass (t : Switch) (x : Quad) : mass (sw t x) = mass x := by
  cases t <;> simp only [mass,sw] <;> ac_rfl
theorem sw_plus (t : Switch) (x y : Quad) : plus (sw t x) (sw t y) = sw t (plus x y) := by
  cases t <;> rfl
theorem sw_pos (t : Switch) (x : Quad) : pos (sw t x) = sw t (pos x) := by cases t <;> rfl
theorem sw_neg (t : Switch) (x : Quad) : neg (sw t x) = sw t (neg x) := by cases t <;> rfl
theorem sw_coef (t : Switch) (n : ℕ) (x : Quad) :
    multinomial n (sw t x) = multinomial n x := by
  cases t <;> simp only [multinomial,coef,sw] <;> congr 1 <;> ac_rfl

theorem sw_eligible (t : Switch) (w : Quad) (h : Eligible w) : Eligible (sw t w) := by
  refine ⟨(sw_mass t w).trans h.1,by rw [sw_pos,sw_mass]; exact h.2.1,?_,?_⟩
  · have hh := h.2.2.1
    cases t <;> simpa only [sw,or_comm,or_left_comm,or_assoc] using hh
  intro k hk
  apply h.2.2.2 k
  cases t <;> simpa only [sw,and_comm,and_left_comm,and_assoc] using hk

theorem sw_box (t : Switch) (n : ℕ) : ((box n).map (sw t)).Perm (box n) := by
  apply (List.perm_ext_iff_of_nodup (List.Nodup.map
    (Function.LeftInverse.injective (sw_inv t)) (box_nd _)) (box_nd _)).mpr
  intro x
  simp only [List.mem_map,enumerate]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (sw_mass t y).trans hy
  intro hx
  exact ⟨sw t x,(sw_mass t x).trans hx,sw_inv t x⟩

theorem sw_total (t : Switch) (n s : ℕ) (w : Quad) : total n s (sw t w) = total n s w := by
  have he (m : ℕ) : xs (box m) (pairAt n s (sw t (pos w)) (sw t (neg w))) =
      xs (box m) (pairAt n s (pos w) (neg w)) := by
    rw [← xs_perm (sw_box t m) (pairAt n s (sw t (pos w)) (sw t (neg w))),xs_map]
    simp only [pairAt,sw_plus,sw_coef]
    rfl
  have ht (m : ℕ) : xs (box m) (tripleAt n s (sw t (pos w)) (sw t (neg w))) =
      xs (box m) (tripleAt n s (pos w) (neg w)) := by
    rw [← xs_perm (sw_box t m) (tripleAt n s (sw t (pos w)) (sw t (neg w))),xs_map]
    simp only [tripleAt,sw_plus,sw_coef]
    rfl
  simp only [total,sw_pos,sw_neg,sw_mass,he,ht]

theorem back (t : Switch) (w : Quad) (h : Complete (sw t w)) : Complete w := by
  intro hw s hs
  obtain ⟨n,hp,hn,ho⟩ := h (sw_eligible t w hw) s hs
  rw [sw_total] at ho
  exact ⟨n,hp,hn,ho⟩

theorem signed_div {k a : ℕ} (h : k ∣ (a-24)+(24-a)) : (k : ℤ) ∣ (a:ℤ)-24 := by
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast,show ((a:ℤ)-24).natAbs = a-24+(24-a) by omega]
  exact h

theorem sorted (a b c d : ℕ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) :
    Complete (a,b,c,d) := by
  intro hw s hs
  simp only [Eligible,mass,pos] at hw
  let k := Nat.gcd (a-24) (Nat.gcd ((b-24)+(24-b)) ((c-24)+(24-c)))
  have ha : (k:ℤ) ∣ (a:ℤ)-24 := by
    apply signed_div
    rw [show 24-a=0 by omega,add_zero]
    exact Nat.gcd_dvd_left _ _
  have hb : (k:ℤ) ∣ (b:ℤ)-24 := signed_div (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hc : (k:ℤ) ∣ (c:ℤ)-24 := signed_div (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hd : (k:ℤ) ∣ (d:ℤ)-24 := by
    rw [show (d:ℤ)-24 = -(((a:ℤ)-24)+((b:ℤ)-24)+((c:ℤ)-24)) by omega]
    exact dvd_neg.mpr (dvd_add (dvd_add ha hb) hc)
  have hk : k = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
    (show (k:ℤ) ∣ ((1:ℕ):ℤ) from hw.2.2.2 k ⟨ha,hb,hc,hd⟩))
  have ok : admissible a b c d = true := by
    simp only [admissible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hw.1,hcd⟩,hbc⟩,hab⟩,hw.2.1⟩,hk⟩
  obtain ⟨n,hp,hn,ht⟩ := allWitnesses a b c d s (by omega) (by omega) ok hs
  rw [← total_eq] at ht
  exact ⟨n,hp,hn,ht⟩
theorem cmp_ab {a b c d : ℕ} (h : Complete (max a b,min a b,c,d)) : Complete (a,b,c,d) := by
  rcases le_total a b with he|he
  · rw [max_eq_right he,min_eq_left he] at h
    exact back .ab _ h
  · rw [max_eq_left he,min_eq_right he] at h
    exact h

theorem cmp_cd {a b c d : ℕ} (h : Complete (a,b,max c d,min c d)) : Complete (a,b,c,d) := by
  rcases le_total c d with he|he
  · rw [max_eq_right he,min_eq_left he] at h
    exact back .cd _ h
  · rw [max_eq_left he,min_eq_right he] at h
    exact h

theorem cmp_ac {a b c d : ℕ} (h : Complete (max a c,b,min a c,d)) : Complete (a,b,c,d) := by
  rcases le_total a c with he|he
  · rw [max_eq_right he,min_eq_left he] at h
    exact back .ac _ h
  · rw [max_eq_left he,min_eq_right he] at h
    exact h

theorem cmp_bd {a b c d : ℕ} (h : Complete (a,max b d,c,min b d)) : Complete (a,b,c,d) := by
  rcases le_total b d with he|he
  · rw [max_eq_right he,min_eq_left he] at h
    exact back .bd _ h
  · rw [max_eq_left he,min_eq_right he] at h
    exact h

theorem cmp_bc {a b c d : ℕ} (h : Complete (a,max b c,min b c,d)) : Complete (a,b,c,d) := by
  rcases le_total b c with he|he
  · rw [max_eq_right he,min_eq_left he] at h
    exact back .bc _ h
  · rw [max_eq_left he,min_eq_right he] at h
    exact h

theorem normalize (w : Quad) : Complete w := by
  rcases w with ⟨a,b,c,d⟩
  apply cmp_ab
  apply cmp_cd
  apply cmp_ac
  apply cmp_bd
  apply cmp_bc
  apply sorted <;> omega
end RankFour

namespace RankFour

abbrev ZTri := ℤ × ℤ × ℤ
def degree (x : Tri) := x.1+x.2.1+x.2.2
def diff (u v : Tri) : ZTri := ((u.1:ℤ)-v.1,(u.2.1:ℤ)-v.2.1,(u.2.2:ℤ)-v.2.2)
def sign (d : ℤ) : ℤ := if d < 0 then 1 else -1
def height (e : ℤ) (q : ZTri) :=
  max (max (e*q.1) (e*q.2.1)) (max (e*q.2.2) (-e*(q.1+q.2.1+q.2.2)))
def primitiveQ (q : ZTri) := Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2 = 1
def Matches (w : Quad) (d : ℤ) (q : ZTri) : Prop :=
  (w.1:ℤ)-24 = sign d * q.1 ∧ (w.2.1:ℤ)-24 = sign d * q.2.1 ∧
  (w.2.2.1:ℤ)-24 = sign d * q.2.2 ∧ mass w = 96

theorem divides_all {w : Quad} {d : ℤ} {q : ZTri} (h : Matches w d q) (hg : primitiveQ q)
    (k : ℤ) (hk : k ∣ (w.1:ℤ)-24 ∧ k ∣ (w.2.1:ℤ)-24 ∧ k ∣ (w.2.2.1:ℤ)-24 ∧
    k ∣ (w.2.2.2:ℤ)-24) : k ∣ 1 := by
  obtain ⟨a,b,c,he⟩ := bezout3 _ _ _ hg
  rw [h.1,h.2.1,h.2.2.1] at hk
  have hh : k ∣ q.1 ∧ k ∣ q.2.1 ∧ k ∣ q.2.2 := by
    unfold sign at hk
    split at hk <;> simp only [one_mul,neg_mul,dvd_neg] at hk <;>
      exact ⟨hk.1,hk.2.1,hk.2.2.1⟩
  rw [← he]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hh.1 a) (dvd_mul_of_dvd_left hh.2.1 b))
    (dvd_mul_of_dvd_left hh.2.2 c)

theorem eligible_valid (w : Quad) (h : Eligible w) : Valid w := by
  have hm := h.1
  have hh := h.2.2.1
  simp only [Valid,pos,neg,mass] at *
  omega

set_option maxHeartbeats 1800000 in
theorem input (u v : Tri) (d : ℤ) (hu : degree u ≤ 24) (hv : degree v ≤ 24)
    (hg : primitiveQ (diff u v)) (ha : 14 ≤ height (sign d) (diff u v)) :
    ∃ w, Matches w d (diff u v) ∧ Eligible w := by
  let q := diff u v
  let e := sign d
  let w : Quad := ((24+e*q.1).toNat,(24+e*q.2.1).toNat,(24+e*q.2.2).toNat,
    (24-e*(q.1+q.2.1+q.2.2)).toNat)
  have link : Matches w d (diff u v) := by
    simp only [Matches,w,e,q,sign,diff,mass,degree] at *
    split <;> simp only [one_mul,neg_mul] <;> omega
  refine ⟨w,link,link.2.2.2,?_,?_,divides_all link hg⟩
  · simp only [w,pos,mass,e,q,sign,diff,degree] at *
    split <;> simp only [one_mul,neg_mul] <;> omega
  · simp only [height,w,e,q,sign,diff] at ha ⊢
    split at ha <;> split <;> simp only [neg_neg,neg_mul,one_mul] at * <;> omega

def Col (q p : ZTri) := ∃ l k : ℤ, l ≠ 0 ∧ l*p.1 = k*q.1 ∧ l*p.2.1 = k*q.2.1 ∧
  l*p.2.2 = k*q.2.2

theorem foot {a x y : ℕ} {t : ℤ} (ht : 0 < t)
    (hh : (x:ℤ)-y = t*((a:ℤ)-24)) : 24-a ≤ y := by
  by_cases ha : 24 ≤ a
  · omega
  have he := mul_le_mul_of_nonpos_right (show (1:ℤ) ≤ t by omega)
    (show (a:ℤ)-24 ≤ 0 by omega)
  rw [one_mul] at he
  omega

theorem separated_roots {w x y : Quad} {n : ℕ} {q : ZTri} {d : ℤ}
    (link : Matches w d q) (hg : primitiveQ q)
    (hx : x ∈ roots w n) (hy : y ∈ roots w n) (hne : x ≠ y) :
    ¬ Col q (diff (dropLast x) (dropLast y)) := by
  intro hc
  obtain ⟨t,ht⟩ := integral_line _ _ _ _ _ _ hg hc
  simp only [diff,dropLast] at ht
  rw [root_iff] at hx hy
  let r := t * sign d
  have aux (a b : ℕ) (z : ℤ) (c : ℕ) (h : (a:ℤ)-b = t*z)
      (k : (c:ℤ)-24 = sign d * z) : (a:ℤ)-b = r*((c:ℤ)-24) := by
    rw [k,h]
    unfold r sign
    split <;> simp
  have h1 := aux _ _ _ _ ht.1 link.1
  have h2 := aux _ _ _ _ ht.2.1 link.2.1
  have h3 := aux _ _ _ _ ht.2.2 link.2.2.1
  have h4 : (x.2.2.2:ℤ)-y.2.2.2 = r*((w.2.2.2:ℤ)-24) := by
    have hm := link.2.2.2
    simp only [mass] at hm hx hy
    rw [show (w.2.2.2:ℤ)-24 = -(((w.1:ℤ)-24)+((w.2.1:ℤ)-24)+((w.2.2.1:ℤ)-24)) by omega,
      mul_neg,mul_add,mul_add]
    omega
  rcases lt_trichotomy r 0 with hn | hz | hp
  · have opposite (a b c : ℕ) (he : (a:ℤ)-b = r*((c:ℤ)-24)) : 24-c ≤ a := by
      apply foot (x:=b) (show 0 < -r by omega)
      rw [neg_mul,← he]; omega
    exact hx.2 ⟨opposite _ _ _ h1,opposite _ _ _ h2,opposite _ _ _ h3,opposite _ _ _ h4⟩
  · simp only [hz,zero_mul] at h1 h2 h3 h4
    apply hne
    exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  · exact hy.2 ⟨foot hp h1,foot hp h2,foot hp h3,foot hp h4⟩

end RankFour

namespace RankFour

def Bound (q : ZTri) (d : ℤ) (x : Tri) (t : Tri × ℕ) :=
  t.2 ≤ 1476 ∧ ∃ l k : ℤ, 0 < l ∧ l ≤ 24 ∧ -36 ≤ k ∧ k ≤ 36 ∧
  l*(diff t.1 x).1 = k*q.1 ∧ l*(diff t.1 x).2.1 = k*q.2.1 ∧
  l*(diff t.1 x).2.2 = k*q.2.2 ∧ l*(t.2:ℤ) = k*d

theorem jump {w x : Quad} {q : ZTri} {d : ℤ} (h : Matches w d q) (hp : pos w ≤ x) :
    let y := go (pos w) (neg w) x
    diff (dropLast y) (dropLast x) =
      (-sign d * q.1,-sign d * q.2.1,-sign d * q.2.2) := by
  simp only [Matches,Prod.le_def,pos,neg,go,plus,minus,diff,dropLast,
    Prod.mk.injEq,neg_mul] at *
  omega

theorem shift_eq (d : ℤ) : (d.natAbs:ℤ) = -sign d * d := by
  unfold sign
  split <;> simp only [neg_neg,neg_mul,one_mul] <;> omega

theorem sign_bounds (d : ℤ) : -1 ≤ sign d ∧ sign d ≤ 1 := by
  unfold sign; split <;> omega

theorem bundle_bound {w x : Quad} {q : ZTri} {d : ℤ} (h : Matches w d q)
    (hs : d.natAbs < 42) :
    ∀ t ∈ (bundle d.natAbs w x).2, Bound q d (dropLast x) t := by
  intro t ht
  dsimp only [bundle] at ht
  rcases List.mem_cons.mp ht with rfl | ht
  · refine ⟨by simp,1,0,by decide,by decide,by decide,by decide,?_⟩
    simp [diff]
  have hb := sign_bounds d
  split at ht
  next hp =>
    have e := jump h hp
    rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨by dsimp only; omega,1,-sign d,by decide,by decide,by omega,by omega,?_⟩
      simp only [one_mul,e,shift_eq]
      exact ⟨trivial,trivial,trivial,trivial⟩
    split at ht
    next hy =>
      have f := jump h hy
      obtain rfl := List.mem_singleton.mp ht
      refine ⟨by dsimp only; omega,1,2*(-sign d),by decide,by decide,by omega,by omega,?_⟩
      simp only [one_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,shift_eq]
      simp only [diff,dropLast,Prod.mk.injEq] at e f ⊢
      refine ⟨by omega,by omega,by omega,?_⟩
      trivial
    next => simp at ht
  next => simp at ht

theorem realize {q : ZTri} {w : Quad} {n : ℕ} {d : ℤ} (link : Matches w d q)
    (hg : primitiveQ q) (h : Valid w) (hn : n ≤ 36) (hs : d.natAbs < 42) :
    let gs := (roots w n).map (bundle d.natAbs w)
    gs.Pairwise (fun g j => ¬ Col q (diff g.1 j.1)) ∧
    ∀ g ∈ gs, degree g.1 ≤ n ∧ val n g < 2^1024 ∧ ∀ t ∈ g.2, Bound q d g.1 t := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (root_nd w n)
    exact fun hx hy ne => separated_roots link hg hx hy ne
  intro g hmem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
  have hm := ((root_iff _ _ _).mp hx).1
  refine ⟨?_,?_,bundle_bound link hs⟩
  · change degree (dropLast x) ≤ n
    simp only [degree,dropLast,mass] at *
    omega
  · rw [bundle_cost n _ w x h hm]
    exact packed_small _ _ _ _ hn hs

end RankFour

theorem OMA.solution : OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H4 := by
  intro u v hu hv hne q g d hlo hhi e a ha _affine
  obtain ⟨hg,hh,_⟩ := RankFour.primitive u v hu hv hne d ha
  obtain ⟨w,link,ok⟩ := RankFour.input u v d hu hv hg hh
  have hs : d.natAbs < 42 := by omega
  obtain ⟨n,hp,hn,ho⟩ := RankFour.normalize w ok d.natAbs hs
  have hw := RankFour.eligible_valid w ok
  have hr := RankFour.realize link hg hw hn hs
  exact ⟨n,(RankFour.roots w n).map (RankFour.bundle d.natAbs w),hp,hn,RankFour.bundle_perm _ _ _ hw hn,
    hr.1,hr.2,RankFour.bundle_parity _ _ _ hw hn ho⟩
