import OMAStatements.S_oeis_a188150


namespace Grid5
open OMA.S_oeis_a188150

abbrev Word := Fin 4 → Fin 4
abbrev Point := ℤ × ℤ

def q5 : Fin 4 → Point := ![(1,0),(-1,0),(0,1),(0,-1)]
def q4 (p : Point) : Fin 4 :=
  if p.1 = 1 then 0 else if p.1 = -1 then 1 else if p.2 = 1 then 2 else 3

theorem qt (i : Fin 4) : q4 (q5 i) = i := by fin_cases i <;> rfl

theorem qr (p : Point) (h : |p.1| + |p.2| = 1) : q5 (q4 p) = p := by
  obtain ⟨x,y⟩ := p
  change |x| + |y| = 1 at h
  have hx := abs_le.mp (show |x| ≤ 1 by linarith [abs_nonneg y])
  have hy := abs_le.mp (show |y| ≤ 1 by linarith [abs_nonneg x])
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num [q4, q5] at * <;> rfl

def steps (s : Word) : ℕ → Point
  | 0 => 0
  | i+1 => steps s i + q5 (s ⟨i % 4, Nat.mod_lt _ (by decide)⟩)

def atPos (s : Word) (i : Fin 5) := steps s i

theorem qo (s : Word) : atPos s 0 = 0 := rfl

theorem qi (s : Word) (i : Fin 4) :
    atPos s i.succ = atPos s i.castSucc + q5 (s i) := by
  rcases i with ⟨i,hi⟩
  simp [atPos, steps, Nat.mod_eq_of_lt hi]

abbrev Shape := { s : Word // Function.Injective (atPos s) }

def lo (f : Fin 5 → ℤ) := Finset.univ.inf' Finset.univ_nonempty f
def hi (f : Fin 5 → ℤ) := Finset.univ.sup' Finset.univ_nonempty f
def span (f : Fin 5 → ℤ) : ℕ := (hi f - lo f).toNat

theorem lo_le (f : Fin 5 → ℤ) (i : Fin 5) : lo f ≤ f i :=
  Finset.inf'_le f (Finset.mem_univ i)
theorem le_hi (f : Fin 5 → ℤ) (i : Fin 5) : f i ≤ hi f :=
  Finset.le_sup' f (Finset.mem_univ i)

theorem qn (f : Fin 5 → ℤ) : (span f : ℤ) = hi f - lo f := by
  have h := (lo_le f 0).trans (le_hi f 0)
  simp [span, h]

def xpos (s : Word) (i : Fin 5) := (atPos s i).1
def ypos (s : Word) (i : Fin 5) := (atPos s i).2

abbrev Walk (n : ℕ) := {w : Fin 5 → Fin n × Fin n //
  Function.Injective w ∧ ∀ i : Fin 4, Adjacent (w i.castSucc) (w i.succ)}

def q0 {n : ℕ} (p : Fin n × Fin n) : Point := (p.1,p.2)

theorem qk {n : ℕ} : Function.Injective (@q0 n) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · have e : (a.1:ℤ) = (b.1:ℤ) := congrArg Prod.fst h
    exact_mod_cast e
  · have e : (a.2:ℤ) = (b.2:ℤ) := congrArg Prod.snd h
    exact_mod_cast e

def q9 {n : ℕ} (w : Walk n) (i : Fin 4) : Fin 4 :=
  q4 (q0 (w.val i.succ) - q0 (w.val i.castSucc))

theorem qs {n : ℕ} (w : Walk n) (i : Fin 4) :
    q5 (q9 w i) = q0 (w.val i.succ) - q0 (w.val i.castSucc) := by
  apply qr
  have h := w.property.2 i
  unfold Adjacent at h
  simpa [q0, abs_sub_comm] using h

theorem qh {n : ℕ} (w : Walk n) (i : Fin 5) :
    q0 (w.val i) = q0 (w.val 0) + atPos (q9 w) i := by
  induction i using Fin.induction with
  | zero => simp [qo]
  | succ i ih =>
    rw [qi, qs, ← add_assoc, ← ih]
    abel

def qp {n : ℕ} (w : Walk n) : Shape :=
  ⟨q9 w, fun i j e => w.property.1 (qk (by rw [qh w i, qh w j, e]))⟩

abbrev qb (n : ℕ) (f : Fin 5 → ℤ) := Fin (n - span f)

def qm {n : ℕ} (f : Fin 5 → ℤ) (offset : qb n f) (i : Fin 5) : Fin n :=
  ⟨((offset:ℤ) + f i - lo f).toNat, by
    have h := offset.isLt
    have h₁ := lo_le f i
    have h₂ := le_hi f i
    have h₃ := qn f
    omega⟩

theorem qq {n : ℕ} (f : Fin 5 → ℤ) (t : qb n f) (i : Fin 5) :
    (qm f t i : ℤ) = (t:ℤ) + f i - lo f := by
  have := lo_le f i
  change (((t:ℤ) + f i - lo f).toNat:ℤ) = _
  omega

theorem q6 {n : ℕ} (f : Fin 5 → ℤ) (t : ℤ)
    (h : ∀ i, 0 ≤ t + f i ∧ t + f i < n) :
    0 ≤ t + lo f ∧ (t + lo f).toNat < n - span f := by
  obtain ⟨i, _, ei⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin 5))) Finset.univ_nonempty f
  obtain ⟨j, _, ej⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin 5))) Finset.univ_nonempty f
  change lo f = f i at ei
  change hi f = f j at ej
  have h₁ := (h i).1
  have h₂ := (h j).2
  have h₃ := qn f
  omega

abbrev qe (n : ℕ) := Σ s : Shape, qb n (xpos s) × qb n (ypos s)

def q1 {n : ℕ} (v : qe n) (i : Fin 5) : Fin n × Fin n :=
  (qm (xpos v.1.val) v.2.1 i, qm (ypos v.1.val) v.2.2 i)

theorem q3 {n : ℕ} (v : qe n) (i : Fin 5) :
    q0 (q1 v i) =
      ((v.2.1:ℤ) - lo (xpos v.1.val), (v.2.2:ℤ) - lo (ypos v.1.val)) + atPos v.1.val i := by
  apply Prod.ext <;> simp [q0, q1, qq, xpos, ypos] <;> ring

def place {n : ℕ} (v : qe n) : Walk n :=
  ⟨q1 v, by
    constructor
    · intro i j e
      have h := congrArg q0 e
      rw [q3, q3] at h
      exact v.1.property (add_left_cancel h)
    · intro i
      have h : q0 (q1 v i.castSucc) - q0 (q1 v i.succ) =
          -q5 (v.1.val i) := by
        rw [q3, q3, qi]
        abel
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change (↑(q1 v i.castSucc).1 : ℤ) - ↑(q1 v i.succ).1 = _ at hx
      change (↑(q1 v i.castSucc).2 : ℤ) - ↑(q1 v i.succ).2 = _ at hy
      unfold Adjacent
      rw [hx, hy]
      generalize v.1.val i = k
      fin_cases k <;> decide⟩

theorem ql {n : ℕ} (v : qe n) : q9 (place v) = v.1.val := by
  funext i
  unfold q9
  change q4 (q0 (q1 v i.succ) - q0 (q1 v i.castSucc)) = _
  rw [q3, q3, qi]
  rw [show ∀ a b c : Point, a + (b+c) - (a+b) = c by intros; abel, qt]

theorem qf {n : ℕ} : Function.Injective (@place n) := by
  rintro ⟨s, x, y⟩ ⟨s', x', y'⟩ h
  have e : s = s' := Subtype.ext (by simpa only [ql] using congrArg q9 h)
  subst s'
  have h0 := congrArg (fun w : Walk n => q0 (w.val 0)) h
  change q0 (q1 ⟨s,x,y⟩ 0) = q0 (q1 ⟨s,x',y'⟩ 0) at h0
  rw [q3, q3, qo] at h0
  simp only [add_zero, Prod.mk.injEq, sub_left_inj] at h0
  have ex : x = x' := Fin.ext (by exact_mod_cast h0.1)
  have ey : y = y' := Fin.ext (by exact_mod_cast h0.2)
  subst x'; subst y'; rfl

theorem qd {n : ℕ} : Function.Surjective (@place n) := by
  intro w
  let s := qp w
  let t := q0 (w.val 0)
  have h : ∀ i, q0 (w.val i) = t + atPos s.val i := qh w
  have hx (i : Fin 5) : (↑(w.val i).1 : ℤ) = t.1 + xpos s.val i := congrArg Prod.fst (h i)
  have hy (i : Fin 5) : (↑(w.val i).2 : ℤ) = t.2 + ypos s.val i := congrArg Prod.snd (h i)
  have bx := q6 (n := n) (xpos s.val) t.1 (fun i => by
    rw [← hx]; exact ⟨by positivity, by exact_mod_cast (w.val i).1.isLt⟩)
  have by' := q6 (n := n) (ypos s.val) t.2 (fun i => by
    rw [← hy]; exact ⟨by positivity, by exact_mod_cast (w.val i).2.isLt⟩)
  let x : qb n (xpos s.val) := ⟨_,bx.2⟩
  let y : qb n (ypos s.val) := ⟨_,by'.2⟩
  refine ⟨⟨s,x,y⟩, Subtype.ext (funext fun i => qk ?_)⟩
  change q0 (q1 ⟨s,x,y⟩ i) = _
  rw [q3, h]
  congr 1
  apply Prod.ext
  · change (((t.1 + lo (xpos s.val)).toNat:ℤ) - lo (xpos s.val)) = t.1
    omega
  · change (((t.2 + lo (ypos s.val)).toNat:ℤ) - lo (ypos s.val)) = t.2
    omega

theorem qc (n : ℕ) : a n = ∑ s : Shape, (n - span (xpos s)) * (n - span (ypos s)) := by
  calc
    a n = Fintype.card (Walk n) := (Fintype.card_subtype _).symm
    _ = Fintype.card (qe n) := (Fintype.card_congr (Equiv.ofBijective place
      ⟨qf, qd⟩)).symm
    _ = _ := by simp [qe, qb]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem qj : ∀ s : Shape, span (xpos s) ≤ 4 ∧ span (ypos s) ≤ 4 := by
  decide +kernel

def q2 (n : ℕ) (s : Shape) := (n - span (xpos s)) * (n - span (ypos s))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem qu : Fintype.card Shape = 100 ∧
    (∑ s : Shape, ((4 - span (xpos s)) + (4 - span (ypos s)))) = 440 ∧
    (∑ s : Shape, q2 4 s) = 432 ∧
    (∑ s : Shape, q2 3 s) = 104 ∧
    (∑ s : Shape, q2 2 s) = 0 ∧
    (∑ s : Shape, q2 1 s) = 0 ∧
    (∑ s : Shape, q2 0 s) = 0 := by
  decide +kernel

theorem q7 (m : ℕ) : a (m + 4) = 100*m^2 + 440*m + 432 := by
  obtain ⟨hc, hd, he, _⟩ := qu
  have expand (s : Shape) :
      (m+4 - span (xpos s)) * (m+4 - span (ypos s)) =
        m^2 + m * ((4 - span (xpos s)) + (4 - span (ypos s))) + q2 4 s := by
    have ⟨hx,hy⟩ := qj s
    rw [show m+4-span (xpos s) = m+(4-span (xpos s)) by omega,
      show m+4-span (ypos s) = m+(4-span (ypos s)) by omega]
    unfold q2; ring
  rw [qc]
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hd, he]
  simp [hc, Nat.mul_comm]

theorem q8 (n : ℕ) (h : 4 ≤ n) :
    (a n : ℤ) = 100*(n:ℤ)^2 - 360*(n:ℤ) + 272 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
  rw [q7]; push_cast; ring

theorem qg (n : ℕ) (h : 6 < n) :
    (a n : ℤ) = 3 * a (n-1) - 3 * a (n-2) + a (n-3) := by
  rw [q8 n (by omega),q8 (n-1) (by omega),q8 (n-2) (by omega),
    q8 (n-3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

open PowerSeries

theorem qa :
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 =
      4 * X ^ 3 * (26 + 30 * X - 3 * X ^ 2 - 3 * X ^ 3) := by
  let A := PowerSeries.mk (fun n => (a n : ℤ))
  change A * (1-X)^3 = _
  have left' : A*(1-X)^3 =
      A - C 3*(A*X^1) + C 3*(A*X^2) - A*X^3 := by simp; ring
  have right' : (4 * X ^ 3 * (26 + 30 * X - 3 * X ^ 2 - 3 * X ^ 3) : PowerSeries ℤ) =
      C 104 * X^3 + C 120 * X^4 - C 12 * X^5 - C 12 * X^6 := by simp; ring
  rw [left',right']
  ext k
  simp only [map_sub,map_add,coeff_C_mul_X_pow]
  simp only [coeff_C_mul,coeff_mul_X_pow',A,coeff_mk]
  by_cases hk : k ≤ 6
  · obtain ⟨_,_,e4,e3,e2,e1,e0⟩ := qu
    have hsmall (n : ℕ) : a n = ∑ s : Shape, q2 n s := qc n
    have h0 := (hsmall 0).trans e0
    have h1 := (hsmall 1).trans e1
    have h2 := (hsmall 2).trans e2
    have h3 := (hsmall 3).trans e3
    have h4 := (hsmall 4).trans e4
    have h5 : a 5 = 972 := q7 1
    have h6 : a 6 = 1712 := q7 2
    interval_cases k <;> norm_num [h0,h1,h2,h3,h4,h5,h6]
  · have hr := qg k (by omega)
    simp only [if_pos (show 1 ≤ k by omega), if_pos (show 2 ≤ k by omega), if_pos (show 3 ≤ k by omega), if_neg (show k ≠ 3 by omega), if_neg (show k ≠ 4 by omega), if_neg (show k ≠ 5 by omega), if_neg (show k ≠ 6 by omega)]
    linarith

end Grid5

theorem OMA.solution : type_of% @OMA.S_oeis_a188150.main :=
  ⟨Grid5.qa, Grid5.qg⟩
