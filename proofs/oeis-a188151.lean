import OMAStatements.S_oeis_a188151

namespace GridSix
open OMA.S_oeis_a188151

abbrev Word := Fin 5 → Fin 4
abbrev Point := ℤ × ℤ

def q0 : Fin 4 → Point := ![(1,0),(-1,0),(0,1),(0,-1)]
def q1 (p : Point) : Fin 4 :=
  if p.1 = 1 then 0 else if p.1 = -1 then 1 else if p.2 = 1 then 2 else 3

theorem q2 (i : Fin 4) : q1 (q0 i) = i := by fin_cases i <;> rfl

theorem q3 (p : Point) (h : |p.1| + |p.2| = 1) : q0 (q1 p) = p := by
  obtain ⟨x,y⟩ := p
  change |x| + |y| = 1 at h
  have hx := abs_le.mp (show |x| ≤ 1 by linarith [abs_nonneg y])
  have hy := abs_le.mp (show |y| ≤ 1 by linarith [abs_nonneg x])
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num [q1, q0] at * <;> rfl

def steps (s : Word) : ℕ → Point
  | 0 => 0
  | i+1 => steps s i + q0 (s ⟨i % 5, Nat.mod_lt _ (by decide)⟩)

def atPos (s : Word) (i : Fin 6) := steps s i

theorem q4 (s : Word) : atPos s 0 = 0 := rfl

theorem q5 (s : Word) (i : Fin 5) :
    atPos s i.succ = atPos s i.castSucc + q0 (s i) := by
  rcases i with ⟨i,hi⟩
  simp [atPos, steps, Nat.mod_eq_of_lt hi]

abbrev Shape := { s : Word // Function.Injective (atPos s) }

def lo (f : Fin 6 → ℤ) := Finset.univ.inf' Finset.univ_nonempty f
def hi (f : Fin 6 → ℤ) := Finset.univ.sup' Finset.univ_nonempty f
def span (f : Fin 6 → ℤ) : ℕ := (hi f - lo f).toNat

theorem lo_le (f : Fin 6 → ℤ) (i : Fin 6) : lo f ≤ f i :=
  Finset.inf'_le f (Finset.mem_univ i)
theorem le_hi (f : Fin 6 → ℤ) (i : Fin 6) : f i ≤ hi f :=
  Finset.le_sup' f (Finset.mem_univ i)

theorem q6 (f : Fin 6 → ℤ) : (span f : ℤ) = hi f - lo f := by
  have h := (lo_le f 0).trans (le_hi f 0)
  simp [span, h]

def xpos (s : Word) (i : Fin 6) := (atPos s i).1
def ypos (s : Word) (i : Fin 6) := (atPos s i).2

abbrev Walk (n : ℕ) := {w : Fin 6 → Fin n × Fin n //
  Function.Injective w ∧ ∀ i : Fin 5, Adjacent (w i.castSucc) (w i.succ)}

def q7 {n : ℕ} (p : Fin n × Fin n) : Point := (p.1,p.2)

theorem q8 {n : ℕ} : Function.Injective (@q7 n) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · have e : (a.1:ℤ) = (b.1:ℤ) := congrArg Prod.fst h
    exact_mod_cast e
  · have e : (a.2:ℤ) = (b.2:ℤ) := congrArg Prod.snd h
    exact_mod_cast e

def q9 {n : ℕ} (w : Walk n) (i : Fin 5) : Fin 4 :=
  q1 (q7 (w.val i.succ) - q7 (w.val i.castSucc))

theorem qa {n : ℕ} (w : Walk n) (i : Fin 5) :
    q0 (q9 w i) = q7 (w.val i.succ) - q7 (w.val i.castSucc) := by
  apply q3
  have h := w.property.2 i
  unfold Adjacent at h
  simpa [q7, abs_sub_comm] using h

theorem qb {n : ℕ} (w : Walk n) (i : Fin 6) :
    q7 (w.val i) = q7 (w.val 0) + atPos (q9 w) i := by
  induction i using Fin.induction with
  | zero => simp [q4]
  | succ i ih =>
    rw [q5, qa, ← add_assoc, ← ih]
    abel

def qc {n : ℕ} (w : Walk n) : Shape :=
  ⟨q9 w, fun i j e => w.property.1 (q8 (by rw [qb w i, qb w j, e]))⟩

abbrev qd (n : ℕ) (f : Fin 6 → ℤ) := Fin (n - span f)

def qe {n : ℕ} (f : Fin 6 → ℤ) (offset : qd n f) (i : Fin 6) : Fin n :=
  ⟨((offset:ℤ) + f i - lo f).toNat, by
    have h := offset.isLt
    have h₁ := lo_le f i
    have h₂ := le_hi f i
    have h₃ := q6 f
    omega⟩

theorem qf {n : ℕ} (f : Fin 6 → ℤ) (t : qd n f) (i : Fin 6) :
    (qe f t i : ℤ) = (t:ℤ) + f i - lo f := by
  have := lo_le f i
  change (((t:ℤ) + f i - lo f).toNat:ℤ) = _
  omega

theorem qg {n : ℕ} (f : Fin 6 → ℤ) (t : ℤ)
    (h : ∀ i, 0 ≤ t + f i ∧ t + f i < n) :
    0 ≤ t + lo f ∧ (t + lo f).toNat < n - span f := by
  obtain ⟨i, _, ei⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin 6))) Finset.univ_nonempty f
  obtain ⟨j, _, ej⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin 6))) Finset.univ_nonempty f
  change lo f = f i at ei
  change hi f = f j at ej
  have h₁ := (h i).1
  have h₂ := (h j).2
  have h₃ := q6 f
  omega

abbrev qh (n : ℕ) := Σ s : Shape, qd n (xpos s) × qd n (ypos s)

def qi {n : ℕ} (v : qh n) (i : Fin 6) : Fin n × Fin n :=
  (qe (xpos v.1.val) v.2.1 i, qe (ypos v.1.val) v.2.2 i)

theorem qj {n : ℕ} (v : qh n) (i : Fin 6) :
    q7 (qi v i) =
      ((v.2.1:ℤ) - lo (xpos v.1.val), (v.2.2:ℤ) - lo (ypos v.1.val)) + atPos v.1.val i := by
  apply Prod.ext <;> simp [q7, qi, qf, xpos, ypos] <;> ring

def place {n : ℕ} (v : qh n) : Walk n :=
  ⟨qi v, by
    constructor
    · intro i j e
      have h := congrArg q7 e
      rw [qj, qj] at h
      exact v.1.property (add_left_cancel h)
    · intro i
      have h : q7 (qi v i.castSucc) - q7 (qi v i.succ) =
          -q0 (v.1.val i) := by
        rw [qj, qj, q5]
        abel
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change (↑(qi v i.castSucc).1 : ℤ) - ↑(qi v i.succ).1 = _ at hx
      change (↑(qi v i.castSucc).2 : ℤ) - ↑(qi v i.succ).2 = _ at hy
      unfold Adjacent
      rw [hx, hy]
      generalize v.1.val i = k
      fin_cases k <;> decide⟩

theorem qk {n : ℕ} (v : qh n) : q9 (place v) = v.1.val := by
  funext i
  unfold q9
  change q1 (q7 (qi v i.succ) - q7 (qi v i.castSucc)) = _
  rw [qj, qj, q5]
  rw [show ∀ a b c : Point, a + (b+c) - (a+b) = c by intros; abel, q2]

theorem ql {n : ℕ} : Function.Injective (@place n) := by
  rintro ⟨s, x, y⟩ ⟨s', x', y'⟩ h
  have e : s = s' := Subtype.ext (by simpa only [qk] using congrArg q9 h)
  subst s'
  have h0 := congrArg (fun w : Walk n => q7 (w.val 0)) h
  change q7 (qi ⟨s,x,y⟩ 0) = q7 (qi ⟨s,x',y'⟩ 0) at h0
  rw [qj, qj, q4] at h0
  simp only [add_zero, Prod.mk.injEq, sub_left_inj] at h0
  have ex : x = x' := Fin.ext (by exact_mod_cast h0.1)
  have ey : y = y' := Fin.ext (by exact_mod_cast h0.2)
  subst x'; subst y'; rfl

theorem qm {n : ℕ} : Function.Surjective (@place n) := by
  intro w
  let s := qc w
  let t := q7 (w.val 0)
  have h : ∀ i, q7 (w.val i) = t + atPos s.val i := qb w
  have hx (i : Fin 6) : (↑(w.val i).1 : ℤ) = t.1 + xpos s.val i := congrArg Prod.fst (h i)
  have hy (i : Fin 6) : (↑(w.val i).2 : ℤ) = t.2 + ypos s.val i := congrArg Prod.snd (h i)
  have bx := qg (n := n) (xpos s.val) t.1 (fun i => by
    rw [← hx]; exact ⟨by positivity, by exact_mod_cast (w.val i).1.isLt⟩)
  have by' := qg (n := n) (ypos s.val) t.2 (fun i => by
    rw [← hy]; exact ⟨by positivity, by exact_mod_cast (w.val i).2.isLt⟩)
  let x : qd n (xpos s.val) := ⟨_,bx.2⟩
  let y : qd n (ypos s.val) := ⟨_,by'.2⟩
  refine ⟨⟨s,x,y⟩, Subtype.ext (funext fun i => q8 ?_)⟩
  change q7 (qi ⟨s,x,y⟩ i) = _
  rw [qj, h]
  congr 1
  apply Prod.ext
  · change (((t.1 + lo (xpos s.val)).toNat:ℤ) - lo (xpos s.val)) = t.1
    omega
  · change (((t.2 + lo (ypos s.val)).toNat:ℤ) - lo (ypos s.val)) = t.2
    omega

theorem qn (n : ℕ) : a n = ∑ s : Shape, (n - span (xpos s)) * (n - span (ypos s)) := by
  calc
    a n = Fintype.card (Walk n) := (Fintype.card_subtype _).symm
    _ = Fintype.card (qh n) := (Fintype.card_congr (Equiv.ofBijective place
      ⟨ql, qm⟩)).symm
    _ = _ := by simp [qh, qd]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem qo : ∀ s : Shape, span (xpos s) ≤ 5 ∧ span (ypos s) ≤ 5 := by
  decide +kernel

def qp (n : ℕ) (s : Shape) := (n - span (xpos s)) * (n - span (ypos s))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem qq : Fintype.card Shape = 284 ∧
    (∑ s : Shape, ((5 - span (xpos s)) + (5 - span (ypos s)))) = 1612 ∧
    (∑ s : Shape, qp 5 s) = 2112 ∧
    (∑ s : Shape, qp 4 s) = 800 ∧
    (∑ s : Shape, qp 3 s) = 128 ∧
    (∑ s : Shape, qp 2 s) = 0 ∧
    (∑ s : Shape, qp 1 s) = 0 ∧
    (∑ s : Shape, qp 0 s) = 0 := by
  decide +kernel

theorem qr (m : ℕ) : a (m + 5) = 284*m^2 + 1612*m + 2112 := by
  obtain ⟨hc, hd, he, _⟩ := qq
  have expand (s : Shape) :
      (m+5 - span (xpos s)) * (m+5 - span (ypos s)) =
        m^2 + m * ((5 - span (xpos s)) + (5 - span (ypos s))) + qp 5 s := by
    have ⟨hx,hy⟩ := qo s
    rw [show m+5-span (xpos s) = m+(5-span (xpos s)) by omega,
      show m+5-span (ypos s) = m+(5-span (ypos s)) by omega]
    unfold qp; ring
  rw [qn]
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hd, he]
  simp [hc, Nat.mul_comm]

theorem qs (n : ℕ) (h : 5 ≤ n) :
    (a n : ℤ) = 284*(n:ℤ)^2 - 1228*(n:ℤ) + 1152 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+5 := ⟨n-5,by omega⟩
  rw [qr]; push_cast; ring

theorem qt (n : ℕ) (h : 7 < n) :
    (a n : ℤ) = 3 * a (n-1) - 3 * a (n-2) + a (n-3) := by
  rw [qs n (by omega),qs (n-1) (by omega),qs (n-2) (by omega),
    qs (n-3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

open PowerSeries

theorem qu :
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X)^3 =
      8*X^3*(16+52*X+12*X^2-7*X^3-2*X^4) := by
  let A := PowerSeries.mk (fun n => (a n : ℤ))
  change A * (1-X)^3 = _
  have left' : A*(1-X)^3 =
      A - C 3*(A*X^1) + C 3*(A*X^2) - A*X^3 := by simp; ring
  have right' : (8*X^3*(16+52*X+12*X^2-7*X^3-2*X^4) : PowerSeries ℤ) =
      C 128*X^3 + C 416*X^4 + C 96*X^5 - C 56*X^6 - C 16*X^7 := by simp; ring
  rw [left',right']
  ext k
  simp only [map_sub,map_add,coeff_C_mul_X_pow]
  simp only [coeff_C_mul,coeff_mul_X_pow',A,coeff_mk]
  by_cases hk : k ≤ 7
  · obtain ⟨_,_,_,e4,e3,e2,e1,e0⟩ := qq
    change (∑ s : Shape, qp 4 s) = _ at e4
    have hsmall (n : ℕ) : a n = ∑ s : Shape, qp n s := qn n
    have h0 := (hsmall 0).trans e0
    have h1 := (hsmall 1).trans e1
    have h2 := (hsmall 2).trans e2
    have h3 := (hsmall 3).trans e3
    have h4 := (hsmall 4).trans e4
    have h5 : a 5 = 2112 := qr 0
    have h6 : a 6 = 4008 := qr 1
    have h7 : a 7 = 6472 := qr 2
    interval_cases k <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7]
  · have hr := qt k (by omega)
    simp only [if_pos (show 1≤k by omega),if_pos (show 2≤k by omega),
      if_pos (show 3≤k by omega),if_neg (show k≠3 by omega),if_neg (show k≠4 by omega),
      if_neg (show k≠5 by omega),if_neg (show k≠6 by omega),if_neg (show k≠7 by omega)]
    linarith

end GridSix

theorem OMA.solution : type_of% @OMA.S_oeis_a188151.main :=
  ⟨GridSix.qu, GridSix.qt⟩
