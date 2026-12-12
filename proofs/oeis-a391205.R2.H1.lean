import OMAReductions.R_oeis_a391205_R2

/-!
We cover the positive gap quadrant by affine images of pairs of naturals.
For a chosen exponent, each trinomial term is C * 10^(i*u+j*v). To track
the digit at d+s*u+t*v we can discard terms divisible by the next power
of ten. Terms of slope (s,t) contribute exactly after scaling, and those
of smaller slopes contribute between 0 and C. Comparing the two integer
bounds certifies a digit even when the exponents cross or coincide.

The digit criterion is from the parent reduction.
Thanks to ordinarybob for the board discussion of the difficult unit endpoints.
-/

namespace SevenWindows
open OMA.R_oeis_a391205_R2

private def Fits (B W V : ℕ) (q : ℕ × ℕ) : Prop :=
  ∃ z : ℕ, q.1 * W + z * (B * W) ≤ V ∧ V ≤ q.2 * W + z * (B * W)

private def window (B s t C i j : ℕ) : ℕ × ℕ :=
  if s ≤ i ∧ t ≤ j ∧ C % B = 0 then (0, 0)
  else if i = s ∧ j = t then (C, C)
  else if i ≤ s ∧ j ≤ t then (0, C)
  else (0, B)

private theorem tile (B s t C i j u v : ℕ) (hB : 0 < B) :
    Fits B (10^(s*u+t*v)) (C * 10^(i*u+j*v)) (window B s t C i j) := by
  unfold window
  split
  · next h =>
      obtain ⟨hi,hj,hz⟩ := h
      have hd : B * 10^(s*u+t*v) ∣ C * 10^(i*u+j*v) :=
        Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero hz) (pow_dvd_pow 10 (by gcongr))
      obtain ⟨z,hz⟩ := hd
      exact ⟨z, by simp [hz,mul_comm z], by simp [hz,mul_comm z]⟩
  · split
    · next h =>
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨0, by simp, by simp⟩
    · split
      · next h =>
          obtain ⟨hi,hj⟩ := h
          refine ⟨0, by simp, ?_⟩
          simp only [Nat.zero_mul,Nat.add_zero]
          gcongr; norm_num
      · let V := C * 10^(i*u+j*v)
        let D := B * 10^(s*u+t*v)
        have hD : 0 < D := by unfold D; positivity
        refine ⟨V / D, ?_, ?_⟩
        · simpa only [zero_mul,zero_add] using Nat.div_mul_le_self V D
        · change V ≤ D + V / D * D
          have := Nat.mod_lt V hD
          have hh := Nat.mod_add_div V D
          rw [mul_comm D] at hh
          omega

private def collect (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => let a := collect f n
           let b := f n
           (a.1+b.1, a.2+b.2)

private theorem fit_sum {B W : ℕ} (n : ℕ) (f : ℕ → ℕ) (q : ℕ → ℕ × ℕ)
    (h : ∀ i, Fits B W (f i) (q i)) :
    Fits B W (∑ i ∈ Finset.range n, f i) (collect q n) := by
  induction n with
  | zero => exact ⟨0, by simp [collect], by simp [collect]⟩
  | succ n ih =>
    obtain ⟨x,hx,kx⟩ := ih
    obtain ⟨y,hy,ky⟩ := h n
    refine ⟨x+y, ?_, ?_⟩ <;>
      simp only [collect, Finset.sum_range_succ, add_mul] <;> omega

private def coeff (a b c p g k i j : ℕ) :=
  k.choose i * i.choose j * a^j * b^(i-j) * c^(k-i) * 10^(p*i+g*j)

private theorem expand (a b c p g l r m n k u v : ℕ) :
    (a*10^((p+l*u+m*v)+(g+r*u+n*v)) + b*10^(p+l*u+m*v) + c)^k =
      ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (i+1),
        coeff a b c p g k i j * 10^((l*i+r*j)*u+(m*i+n*j)*v) := by
  let P := p+l*u+m*v
  let G := g+r*u+n*v
  rw [show a*10^(P+G) + b*10^P + c = (a*10^G+b)*10^P + c by rw [pow_add]; ring]
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, add_pow, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coeff, Nat.cast_id, mul_pow, ← pow_mul, P, G]
  rw [mul_assoc _ (10^(p*i+g*j)), ← pow_add, show p*i+g*j+((l*i+r*j)*u+(m*i+n*j)*v) =
    (g+r*u+n*v)*j+(p+l*u+m*v)*i by ring, pow_add]
  ring

private def bounds (a b c p g l r m n k d s t : ℕ) : ℕ × ℕ :=
  collect (fun i => collect (fun j =>
    window (10^(d+1)) s t (coeff a b c p g k i j) (l*i+r*j) (m*i+n*j)) (i+1)) (k+1)

private def ok (d : ℕ) (z : ℕ × ℕ) : Bool :=
  z.1 / 10^d % 10 == 7 && z.2 / 10^d == z.1 / 10^d

private theorem read_digit {d w V : ℕ} {z : ℕ × ℕ}
    (h : Fits (10^(d+1)) (10^w) V z) (e : ok d z = true) :
    7 ∈ Nat.digits 10 V := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨b,hb,kb⟩ := h
  let q := z.1 / 10^d
  have he : z.2 / 10^d = q := e.2
  have lo : q * 10^d ≤ z.1 := Nat.div_mul_le_self _ _
  have hi : z.2 < (q+1) * 10^d :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  have h₁ : (q+b*10)*10^(d+w) ≤ V := by
    calc
      _ = q * 10^d * 10^w + b * (10^(d+1)*10^w) := by rw [pow_add, pow_succ]; ring
      _ ≤ _ := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ lo) _) hb
  have h₂ : V < (q+b*10+1)*10^(d+w) := by
    calc
      _ ≤ _ := kb
      _ < (q+1) * 10^d * 10^w + b * (10^(d+1)*10^w) := by gcongr
      _ = _ := by rw [pow_add 10 d w, pow_succ]; ring
  have h₃ := (Nat.le_div_iff_mul_le (by positivity)).mpr h₁
  have h₄ := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h₂
  apply seven_at (j := d+w)
  have hq : q % 10 = 7 := e.1
  omega

private def Hit (a b c p g : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a*10^(p+g)+b*10^p+c)^k)

/-- A certified subdivision. The two direction vectors for the gaps are
(l,r) and (m,n), with origin (p,g). The checker only uses natural arithmetic. -/
private def Plan := { f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool //
  ∀ a b c p g l r m n, f a b c p g l r m n = true →
    ∀ u v, Hit a b c (p+l*u+m*v) (g+r*u+n*v) }

private def leaf (k d s t : ℕ) : Plan :=
  ⟨fun a b c p g l r m n => decide (k ≤ 14) && ok d (bounds a b c p g l r m n k d s t),
   by
    intro a b c p g l r m n h u v
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨k,h.1,?_⟩
    rw [expand]
    apply read_digit (w := s*u+t*v) _ h.2
    unfold bounds
    apply fit_sum
    intro i
    apply fit_sum
    intro j
    exact tile _ _ _ _ _ _ _ _ (by positivity)⟩

private def cutL (A B : Plan) : Plan :=
  ⟨fun a b c p g l r m n => A.val a b c p g 0 0 m n &&
    B.val a b c (p+l) (g+r) l r m n, by
      intro a b c p g l r m n h u v
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      cases u with
      | zero => simpa using A.property _ _ _ _ _ _ _ _ _ h₁ 0 v
      | succ u =>
        simpa only [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm p (l*u),
          Nat.add_right_comm g (r*u)] using B.property _ _ _ _ _ _ _ _ _ h₂ u v⟩

private def cutR (A B : Plan) : Plan :=
  ⟨fun a b c p g l r m n => A.val a b c p g l r 0 0 &&
    B.val a b c (p+m) (g+n) l r m n, by
      intro a b c p g l r m n h u v
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      cases v with
      | zero => simpa using A.property _ _ _ _ _ _ _ _ _ h₁ u 0
      | succ v =>
        convert B.property _ _ _ _ _ _ _ _ _ h₂ u v using 1 <;> ring⟩

/-- Split on the diagonal, then use the strictly positive difference
as a new parameter on each side. -/
private def diagonal (A B C : Plan) : Plan :=
  ⟨fun a b c p g l r m n => A.val a b c p g (l+m) (r+n) 0 0 &&
    B.val a b c (p+l) (g+r) l r (l+m) (r+n) &&
    C.val a b c (p+m) (g+n) m n (l+m) (r+n), by
      intro a b c p g l r m n h u v
      simp only [Bool.and_eq_true] at h
      rcases lt_trichotomy u v with hv|rfl|hu
      · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hv
        rw [hw, Nat.succ_eq_add_one]
        convert C.property _ _ _ _ _ _ _ _ _ h.2 w u using 1 <;> ring
      · convert A.property _ _ _ _ _ _ _ _ _ h.1.1 u 0 using 1 <;> ring
      · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hu
        rw [hw, Nat.succ_eq_add_one]
        convert B.property _ _ _ _ _ _ _ _ _ h.1.2 w v using 1 <;> ring⟩

/- The rows are indexed by a, then b, then c, starting at one.
Each leaf gives (power, digit at the origin, slopes in u and v).
Only the choice of witnesses was searched for externally. -/
private def table : ℕ → List (List Plan)
  | 1 =>
    [[leaf 7 1 1 0,
      cutL (leaf 13 1 0 0) (cutR (leaf 6 17 6 0) (leaf 7 26 7 6)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (cutL (leaf 5 8 0 0) (leaf 5 4 1 0)) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 9 1 0 0) (cutL (leaf 11 2 0 0) (leaf 3 2 0 0))],
     [cutR (leaf 3 5 3 0) (cutL (cutR (leaf 6 4 0 0) (leaf 4 7 0 1)) (cutR (leaf 8 30 8 0) (cutL (cutR (leaf 4 7 0 0) (leaf 7 36 0 6)) (cutL (cutR (leaf 4 13 0 0) (cutR (leaf 4 10 0 0) (leaf 7 48 0 6))) (cutR (leaf 7 7 1 0) (cutL (cutR (leaf 4 17 0 0) (cutR (leaf 4 13 0 0) (leaf 7 60 0 6))) (cutR (leaf 7 9 1 0) (diagonal (leaf 4 21 4 0) (leaf 7 11 1 2) (diagonal (cutL (leaf 4 16 0 0) (leaf 7 14 3 0)) (leaf 7 72 6 18) (diagonal (leaf 7 31 10 0) (leaf 7 36 5 10) (leaf 7 16 3 5))))))))))),
      cutL (cutR (leaf 5 6 0 0) (leaf 9 2 0 0)) (cutL (leaf 7 2 0 0) (cutR (leaf 3 11 3 0) (cutL (cutR (leaf 3 10 0 0) (cutR (leaf 5 14 0 0) (cutR (leaf 3 14 0 0) (leaf 8 7 0 0)))) (leaf 14 5 1 0)))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 5 4 1 0) (cutL (leaf 3 7 0 2) (cutR (leaf 5 4 1 0) (leaf 6 5 1 0))),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 11 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 4 7 0 0) (cutR (leaf 3 3 0 0) (leaf 3 8 0 2))) (cutL (leaf 4 2 0 0) (leaf 3 2 0 0))],
     [leaf 9 1 1 0,
      cutL (leaf 4 1 0 0) (cutR (leaf 5 14 5 0) (leaf 6 3 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 3 3 1 0) (cutL (cutR (leaf 4 13 0 0) (leaf 3 4 0 0)) (leaf 5 4 1 0))),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 7 1 0 0) (cutL (leaf 14 2 0 0) (leaf 3 2 0 0))],
     [cutR (leaf 5 2 1 0) (cutL (leaf 4 2 0 0) (cutR (leaf 10 6 2 0) (cutR (leaf 14 67 14 0) (cutL (leaf 7 34 0 5) (cutL (cutR (leaf 3 7 0 0) (leaf 9 7 0 0)) (cutR (leaf 10 10 2 0) (cutL (cutR (leaf 3 9 0 0) (leaf 9 9 0 0)) (diagonal (leaf 5 17 3 0) (leaf 7 11 1 2) (diagonal (cutL (leaf 3 11 0 0) (leaf 9 13 2 0)) (leaf 9 11 0 2) (diagonal (leaf 7 37 12 0) (leaf 7 43 6 12) (leaf 9 15 2 4))))))))))),
      cutL (leaf 9 1 0 0) (cutR (leaf 3 5 2 0) (cutR (leaf 14 55 14 0) (leaf 6 4 1 0))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 5 6 0 0) (leaf 3 8 3 0)) (cutR (cutL (leaf 5 6 0 0) (leaf 7 6 1 0)) (cutR (leaf 5 4 1 0) (leaf 6 5 1 0))),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 3 3 0 0) (cutR (leaf 5 13 0 0) (leaf 3 3 0 0))) (cutR (leaf 3 8 3 0) (leaf 2 3 1 0))],
     [cutR (leaf 5 2 1 0) (cutR (leaf 8 4 2 0) (leaf 14 54 14 13)),
      cutR (leaf 7 3 1 0) (cutR (leaf 10 4 1 0) (leaf 14 54 14 13)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 5 15 5 0) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      leaf 5 2 0 0,
      cutL (leaf 3 1 0 0) (leaf 8 2 0 0)],
     [cutR (leaf 11 2 1 0) (cutL (leaf 2 2 0 0) (leaf 12 3 1 0)),
      cutL (leaf 13 1 0 0) (cutR (leaf 6 3 1 0) (leaf 3 3 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (cutR (leaf 2 3 0 0) (cutR (leaf 3 6 0 0) (leaf 11 42 0 10))) (cutR (leaf 14 44 14 0) (cutR (leaf 6 5 1 0) (leaf 5 4 1 0))),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 4 2 0 0) (leaf 2 2 0 0)) (cutL (cutR (leaf 4 11 0 0) (leaf 6 3 0 0)) (leaf 3 2 0 0))],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [cutL (cutR (leaf 2 2 0 0) (leaf 4 2 0 0)) (cutR (leaf 3 5 2 0) (leaf 9 3 1 0)),
      cutL (leaf 4 1 0 0) (cutR (leaf 2 3 1 0) (cutR (leaf 6 4 1 0) (leaf 9 43 9 8))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 4 7 0 0) (leaf 6 5 1 0)) (cutR (leaf 5 4 1 0) (leaf 9 34 9 8)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 2 2 0 0) (cutR (leaf 3 3 0 0) (leaf 2 3 0 0))) (cutL (leaf 13 2 0 0) (leaf 3 2 0 0))],
     [leaf 3 1 1 0,
      cutL (leaf 9 1 0 0) (cutR (leaf 2 3 1 0) (leaf 5 4 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 6 18 6 0) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 3 6 0 0) (cutR (leaf 2 3 0 0) (cutR (leaf 6 9 0 0) (leaf 3 4 0 0)))) (cutL (cutR (leaf 4 8 0 0) (cutR (leaf 4 6 0 0) (leaf 3 12 0 2))) (leaf 3 2 0 0))]]
  | 2 =>
    [[leaf 7 1 1 0,
      cutL (leaf 13 1 0 0) (cutR (leaf 4 3 1 0) (cutR (leaf 10 41 10 0) (cutL (leaf 10 5 0 0) (cutL (leaf 14 5 0 0) (leaf 12 5 1 0))))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 2 3 0 1) (leaf 5 2 0 0),
      cutL (leaf 2 3 0 1) (cutL (leaf 11 2 0 0) (leaf 3 2 0 0))],
     [cutR (cutL (leaf 3 5 0 0) (leaf 8 3 1 0)) (cutR (leaf 7 21 7 0) (cutL (leaf 4 13 0 3) (cutR (leaf 11 56 11 0) (cutL (leaf 13 77 0 12) (cutL (cutR (leaf 3 7 0 0) (leaf 8 55 0 6)) (cutL (cutR (leaf 5 26 0 0) (cutR (leaf 3 9 0 0) (leaf 8 67 0 6))) (cutR (leaf 8 67 8 0) (diagonal (leaf 5 32 6 0) (leaf 8 81 8 14) (leaf 14 149 13 27))))))))),
      cutL (cutR (leaf 6 11 0 0) (leaf 4 11 0 3)) (cutR (leaf 5 4 1 0) (cutR (leaf 6 4 1 0) (cutL (leaf 4 14 0 2) (cutL (cutR (leaf 6 14 0 0) (cutR (leaf 4 8 0 0) (leaf 8 7 0 0))) (leaf 14 5 1 0))))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (cutR (leaf 5 10 0 0) (leaf 3 5 0 1)) (cutR (leaf 5 4 1 0) (leaf 6 5 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 11 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 4 8 0 0) (cutR (leaf 3 4 0 0) (leaf 4 3 0 0))) (cutL (leaf 4 2 0 0) (leaf 3 2 0 0))],
     [leaf 9 1 1 0,
      cutL (leaf 4 1 0 0) (cutR (leaf 3 3 1 0) (leaf 6 3 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutL (cutR (leaf 6 15 0 0) (leaf 3 4 0 0)) (leaf 5 4 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 7 1 0 0) (cutL (leaf 14 2 0 0) (leaf 3 2 0 0))],
     [cutR (cutL (leaf 3 3 0 0) (leaf 2 5 2 0)) (cutR (leaf 4 12 4 0) (leaf 6 23 6 5)),
      cutL (leaf 9 1 0 0) (cutR (leaf 2 5 2 0) (cutR (leaf 4 16 4 0) (leaf 6 4 1 0))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 3 5 0 0) (leaf 2 5 2 0)) (cutR (leaf 4 12 4 0) (leaf 6 5 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 5 4 0 0) (cutR (leaf 4 7 0 0) (leaf 3 3 0 0))) (cutL (leaf 7 2 0 0) (leaf 3 2 0 0))],
     [cutL (cutR (leaf 6 6 0 0) (cutR (leaf 3 5 0 0) (leaf 6 3 0 0))) (cutR (leaf 3 3 1 0) (leaf 14 3 1 0)),
      cutL (cutR (leaf 4 5 0 0) (leaf 2 2 0 0)) (cutR (leaf 8 14 4 0) (cutR (leaf 4 16 4 0) (cutR (cutL (leaf 6 12 0 0) (leaf 9 10 2 0)) (cutR (cutL (leaf 4 7 0 0) (leaf 9 11 2 0)) (leaf 14 97 14 13))))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      leaf 5 2 0 0,
      cutL (leaf 3 1 0 0) (leaf 8 2 0 0)],
     [cutR (leaf 3 6 3 0) (leaf 3 8 3 2),
      cutR (leaf 3 6 3 0) (leaf 3 8 3 2),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 2 4 0 0) (leaf 2 5 2 0)) (cutR (leaf 5 15 5 0) (leaf 3 10 3 2)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 2 4 0 0) (leaf 2 2 0 0)) (cutR (leaf 3 9 3 0) (leaf 3 11 3 2))],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [cutR (leaf 2 4 2 0) (cutL (leaf 4 2 0 0) (leaf 9 3 1 0)),
      cutR (leaf 2 4 2 0) (cutL (leaf 2 2 0 0) (cutL (leaf 9 2 0 0) (cutR (leaf 4 19 4 0) (cutR (leaf 4 21 4 0) (cutR (leaf 6 38 6 0) (leaf 14 110 14 13)))))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 5 4 1 0) (cutL (leaf 2 3 0 0) (leaf 7 4 0 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 3 3 0 0) (cutR (leaf 5 8 0 0) (leaf 2 3 0 0))) (cutL (leaf 13 2 0 0) (leaf 3 2 0 0))],
     [leaf 3 1 1 0,
      cutR (leaf 4 9 4 0) (cutR (leaf 7 22 7 0) (leaf 5 19 5 4)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (leaf 4 9 4 0) (cutR (leaf 7 22 7 0) (leaf 5 19 5 4))]]
  | 3 =>
    [[leaf 7 1 1 0,
      cutL (leaf 2 3 0 1) (cutR (leaf 3 3 1 0) (leaf 3 10 3 2)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 7 23 7 0) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 2 2 0 0) (leaf 14 48 14 0)) (leaf 3 9 3 3)],
     [cutR (cutL (leaf 3 4 0 0) (leaf 3 5 2 0)) (leaf 3 9 3 3),
      cutR (cutL (leaf 4 4 0 0) (leaf 6 19 6 0)) (leaf 3 9 3 3),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 6 13 0 0) (cutL (leaf 2 4 0 0) (leaf 3 11 3 0))) (leaf 3 9 3 3),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 11 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 4 8 0 0) (leaf 2 3 1 0)) (leaf 3 9 3 3)],
     [leaf 9 1 1 0,
      cutL (leaf 4 1 0 0) (cutR (leaf 11 4 1 0) (leaf 3 12 3 3)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 3 3 1 0) (leaf 3 12 3 3)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 7 1 0 0) (cutL (leaf 14 2 0 0) (leaf 3 2 0 0))],
     [cutR (leaf 5 2 1 0) (leaf 6 20 6 6),
      cutR (leaf 11 27 11 0) (leaf 6 20 6 6),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 5 6 0 0) (leaf 4 5 1 0)) (leaf 6 20 6 6),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 5 2 0 0) (leaf 11 38 11 0)) (cutR (leaf 8 27 8 0) (leaf 3 12 3 3))],
     [cutR (leaf 5 2 1 0) (cutR (leaf 8 27 8 0) (leaf 3 12 3 3)),
      cutR (leaf 6 3 1 0) (cutR (leaf 4 3 1 0) (leaf 3 12 3 3)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 9 31 9 0) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      leaf 5 2 0 0,
      cutL (leaf 3 1 0 0) (leaf 8 2 0 0)],
     [cutR (leaf 7 17 7 0) (cutR (leaf 4 12 4 0) (leaf 3 12 3 3)),
      cutL (leaf 13 1 0 0) (cutR (leaf 7 24 7 0) (leaf 3 3 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 3 3 0 0) (leaf 3 4 1 0)) (cutR (leaf 8 27 8 0) (leaf 3 12 3 3)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 4 3 0 0) (leaf 7 24 7 0)) (cutR (leaf 8 27 8 0) (leaf 3 12 3 3))],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [cutR (cutL (leaf 4 5 0 0) (leaf 2 3 1 0)) (cutR (leaf 5 15 5 0) (leaf 3 12 3 3)),
      cutR (cutL (leaf 3 5 0 0) (leaf 5 17 5 0)) (cutR (leaf 5 16 5 0) (leaf 3 12 3 3)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 3 6 0 0) (leaf 5 4 1 0)) (cutR (leaf 5 16 5 0) (leaf 3 12 3 3)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 5 9 0 0) (cutL (leaf 4 3 0 0) (leaf 3 2 0 0))) (cutR (leaf 10 34 10 0) (leaf 3 12 3 3))],
     [leaf 3 1 1 0,
      cutL (leaf 9 1 0 0) (cutR (leaf 7 3 1 0) (leaf 5 4 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (cutL (leaf 3 6 0 0) (leaf 5 4 1 0)) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 6 3 0 0) (cutL (leaf 3 8 0 0) (leaf 2 5 1 0))) (cutR (leaf 12 41 12 0) (leaf 3 12 3 3))]]
  | 4 =>
    [[leaf 7 1 1 0,
      cutR (leaf 6 2 1 0) (cutR (leaf 12 42 12 0) (leaf 13 58 13 13)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 9 1 0 0) (cutL (leaf 11 2 0 0) (leaf 3 2 0 0))],
     [cutR (leaf 2 4 2 0) (cutR (leaf 9 31 9 0) (leaf 13 58 13 13)),
      cutR (leaf 2 4 2 0) (cutR (leaf 9 31 9 0) (leaf 13 58 13 13)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 8 6 0 0) (leaf 6 5 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 11 1 0 0) (leaf 5 2 0 0),
      cutR (leaf 3 7 3 0) (cutR (leaf 9 31 9 0) (leaf 13 58 13 13))],
     [leaf 9 1 1 0,
      cutL (leaf 4 1 0 0) (cutR (leaf 2 3 1 0) (leaf 6 3 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutL (leaf 3 4 0 0) (leaf 5 4 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 7 1 0 0) (cutL (leaf 14 2 0 0) (leaf 3 2 0 0))],
     [cutR (leaf 4 9 4 0) (cutR (leaf 5 16 5 0) (cutL (leaf 3 5 0 1) (leaf 13 71 13 13))),
      cutR (leaf 6 15 6 0) (cutL (leaf 2 2 0 0) (cutR (leaf 5 21 5 0) (leaf 6 4 1 0))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 5 4 1 0) (leaf 6 5 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 5 3 0 0) (cutR (leaf 4 10 0 0) (leaf 3 3 0 0))) (cutR (leaf 4 13 4 0) (leaf 2 3 1 0))],
     [cutR (leaf 7 17 7 0) (cutL (cutR (leaf 3 7 0 0) (leaf 6 3 0 0)) (leaf 14 3 1 0)),
      cutR (leaf 9 23 9 0) (cutR (leaf 6 3 1 0) (cutR (leaf 4 16 4 0) (leaf 13 71 13 13))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      leaf 5 2 0 0,
      cutL (leaf 3 1 0 0) (leaf 8 2 0 0)],
     [cutR (leaf 3 6 3 0) (cutL (leaf 2 2 0 0) (leaf 12 3 1 0)),
      cutL (leaf 13 1 0 0) (cutR (leaf 3 9 3 0) (leaf 3 3 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (cutR (leaf 4 8 0 0) (leaf 3 4 0 0)) (leaf 5 4 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 3 2 0 0) (leaf 2 2 0 0)) (cutL (cutR (leaf 3 9 0 0) (leaf 6 3 0 0)) (leaf 3 2 0 0))],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [cutR (leaf 13 34 13 0) (cutL (leaf 4 2 0 0) (leaf 9 3 1 0)),
      cutR (leaf 13 34 13 0) (cutR (leaf 4 12 4 0) (cutR (leaf 12 54 12 0) (leaf 13 71 13 13))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (cutR (leaf 6 6 0 0) (leaf 2 3 0 0)) (leaf 7 4 0 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 4 7 0 0) (leaf 2 5 0 1)) (cutL (leaf 13 2 0 0) (leaf 3 2 0 0))],
     [leaf 3 1 1 0,
      cutR (cutL (leaf 5 3 0 0) (leaf 3 9 3 0)) (leaf 2 5 2 1),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 5 6 0 0) (cutL (leaf 4 6 0 0) (leaf 3 2 0 0))) (cutR (leaf 8 28 8 0) (leaf 2 6 2 1))]]
  | 5 =>
    [[leaf 7 1 1 0,
      cutL (leaf 3 2 0 0) (cutR (leaf 4 13 4 0) (leaf 3 11 3 2)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 4 13 4 0) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 9 1 0 0) (cutR (leaf 6 21 6 0) (leaf 7 32 7 7))],
     [cutR (leaf 2 4 2 0) (cutR (cutL (leaf 5 10 0 0) (cutL (leaf 3 4 0 0) (leaf 13 70 13 0))) (leaf 7 32 7 7)),
      cutR (leaf 2 4 2 0) (cutL (leaf 3 6 0 1) (cutR (cutL (leaf 4 11 0 0) (leaf 13 70 13 0)) (leaf 7 39 7 7))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 2 4 2 0) (cutR (cutL (leaf 4 12 0 0) (leaf 5 4 1 0)) (leaf 7 32 7 7)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 2 2 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 2 4 0 0) (leaf 4 3 0 0)) (cutL (leaf 4 2 0 0) (leaf 3 2 0 0))],
     [leaf 9 1 1 0,
      cutL (leaf 3 2 0 0) (leaf 6 3 1 0),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 3 3 1 0) (cutR (leaf 3 12 3 0) (leaf 7 39 7 7))),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 6 2 0 0) (cutL (leaf 14 2 0 0) (leaf 3 2 0 0))],
     [cutL (leaf 4 2 0 0) (cutR (leaf 3 9 3 0) (cutR (leaf 10 6 2 0) (leaf 7 39 7 7))),
      cutL (leaf 2 2 0 0) (cutR (leaf 3 9 3 0) (leaf 6 4 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 8 21 8 0) (cutR (cutL (leaf 4 7 0 0) (leaf 5 6 1 0)) (leaf 7 32 7 7)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 5 2 0 0) (leaf 6 3 0 0)) (leaf 2 3 1 0)],
     [cutR (leaf 5 2 1 0) (cutL (leaf 6 3 0 0) (leaf 3 11 3 2)),
      cutR (leaf 4 3 1 0) (cutR (leaf 12 43 12 0) (leaf 7 32 7 7)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 6 21 6 0) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      leaf 5 2 0 0,
      cutL (leaf 3 1 0 0) (leaf 8 2 0 0)],
     [cutL (leaf 2 2 0 0) (leaf 12 3 1 0),
      cutL (leaf 13 1 0 0) (leaf 3 3 1 0),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 5 10 0 0) (leaf 3 10 3 0)) (cutR (leaf 14 51 14 0) (leaf 7 32 7 7)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 2 2 0 0) (cutL (leaf 6 3 0 0) (leaf 3 2 0 0))],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [cutL (leaf 4 2 0 0) (cutR (leaf 3 3 1 0) (leaf 9 3 1 0)),
      cutR (leaf 9 24 9 0) (cutR (leaf 6 21 6 0) (leaf 7 32 7 7)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 4 6 0 0) (leaf 6 5 1 0)) (cutR (leaf 5 4 1 0) (leaf 7 32 7 7)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 2 2 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 5 13 0 0) (leaf 2 3 0 0)) (cutL (leaf 13 2 0 0) (leaf 3 2 0 0))],
     [leaf 3 1 1 0,
      cutL (leaf 9 1 0 0) (leaf 5 4 1 0),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 5 18 5 0) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 5 3 0 0) (leaf 5 2 0 0),
      cutR (leaf 5 13 5 0) (cutR (leaf 4 13 4 0) (leaf 7 32 7 7))]]
  | 6 =>
    [[leaf 7 1 1 0,
      cutR (leaf 2 4 2 0) (leaf 5 18 5 5),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 3 4 0 0) (leaf 2 6 2 0)) (leaf 5 18 5 5)],
     [cutR (leaf 6 2 1 0) (leaf 5 18 5 5),
      cutR (cutL (leaf 4 7 0 0) (leaf 4 13 4 0)) (leaf 5 18 5 5),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 4 6 0 0) (leaf 5 4 1 0)) (leaf 5 18 5 5),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 11 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 5 5 0 0) (cutL (leaf 3 3 0 0) (leaf 3 2 0 0))) (leaf 5 18 5 5)],
     [leaf 9 1 1 0,
      cutL (leaf 4 1 0 0) (cutR (leaf 4 13 4 0) (leaf 5 23 5 5)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutL (cutR (leaf 2 5 0 0) (leaf 3 4 0 0)) (leaf 5 4 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 7 1 0 0) (cutL (leaf 14 2 0 0) (leaf 3 2 0 0))],
     [cutR (leaf 11 30 11 0) (cutR (leaf 8 28 8 0) (leaf 5 23 5 5)),
      cutR (leaf 11 30 11 0) (cutR (leaf 8 28 8 0) (leaf 5 23 5 5)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 4 7 0 0) (leaf 5 17 5 0)) (cutR (leaf 5 4 1 0) (leaf 5 23 5 5)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 3 7 0 0) (leaf 11 41 11 0)) (cutR (leaf 8 29 8 0) (leaf 5 23 5 5))],
     [cutR (leaf 3 7 3 0) (cutR (leaf 8 29 8 0) (leaf 5 23 5 5)),
      cutR (leaf 3 7 3 0) (cutR (leaf 8 29 8 0) (leaf 5 23 5 5)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      leaf 5 2 0 0,
      cutL (leaf 3 1 0 0) (leaf 8 2 0 0)],
     [cutR (cutL (leaf 3 2 0 0) (leaf 3 9 3 0)) (leaf 2 5 2 1),
      cutR (leaf 6 2 1 0) (leaf 2 5 2 1),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 3 4 0 0) (leaf 6 5 1 0)) (leaf 2 5 2 1),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 2 3 0 0) (leaf 2 2 0 0)) (cutL (cutR (leaf 2 4 0 0) (leaf 2 7 0 1)) (leaf 3 2 0 0))],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [cutR (leaf 7 18 7 0) (cutL (leaf 2 4 0 1) (leaf 9 3 1 0)),
      cutL (leaf 4 1 0 0) (cutR (leaf 2 3 1 0) (cutR (leaf 3 11 3 0) (leaf 5 28 5 5))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 6 5 1 0) (cutL (leaf 2 3 0 0) (leaf 7 4 0 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (cutR (leaf 2 2 0 0) (cutR (leaf 2 4 0 0) (leaf 2 3 0 0))) (cutL (leaf 13 2 0 0) (leaf 3 2 0 0))],
     [leaf 3 1 1 0,
      cutR (leaf 2 4 2 0) (cutR (leaf 2 6 2 0) (leaf 5 23 5 5)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 4 3 0 0) (leaf 2 6 2 0)) (cutR (leaf 2 6 2 0) (leaf 5 23 5 5))]]
  | 7 =>
    [[leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 0 0 0,
      leaf 1 2 1 1,
      leaf 1 2 1 1],
     [leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 0 0 0,
      leaf 1 2 1 1,
      leaf 1 2 1 1],
     [leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 0 0 0,
      leaf 1 2 1 1,
      leaf 1 2 1 1],
     [leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 0 0 0,
      leaf 1 2 1 1,
      leaf 1 2 1 1],
     [leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 0 0 0,
      leaf 1 2 1 1,
      leaf 1 2 1 1],
     [leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 0 0 0,
      leaf 1 2 1 1,
      leaf 1 2 1 1],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 0 0 0,
      leaf 1 2 1 1,
      leaf 1 2 1 1],
     [leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 2 1 1,
      leaf 1 0 0 0,
      leaf 1 2 1 1,
      leaf 1 2 1 1]]
  | 8 =>
    [[leaf 7 1 1 0,
      cutR (cutL (leaf 3 3 0 0) (leaf 3 3 1 0)) (cutR (leaf 11 41 11 0) (leaf 5 22 5 5)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 9 1 0 0) (cutL (leaf 2 5 0 1) (leaf 3 2 0 0))],
     [cutR (leaf 2 4 2 0) (cutR (leaf 8 30 8 0) (leaf 10 47 10 10)),
      cutR (leaf 2 4 2 0) (cutR (leaf 8 30 8 0) (leaf 10 47 10 10)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 8 6 0 0) (leaf 6 5 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 11 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 2 3 0 0) (leaf 2 3 1 0)) (cutR (leaf 8 30 8 0) (leaf 10 47 10 10))],
     [leaf 9 1 1 0,
      cutR (leaf 3 7 3 0) (cutL (leaf 3 2 0 0) (leaf 6 3 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutL (leaf 3 4 0 0) (leaf 5 4 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutL (leaf 7 1 0 0) (cutL (leaf 14 2 0 0) (leaf 3 2 0 0))],
     [cutR (leaf 2 5 2 0) (cutR (leaf 6 22 6 0) (leaf 3 11 3 2)),
      cutR (leaf 2 5 2 0) (cutR (leaf 6 22 6 0) (leaf 10 47 10 10)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      leaf 6 5 1 0,
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (leaf 2 5 2 0) (cutL (leaf 2 5 0 1) (leaf 2 3 1 0))],
     [cutR (leaf 2 5 2 0) (cutR (leaf 6 22 6 0) (cutR (leaf 5 21 5 0) (leaf 5 27 5 5))),
      cutR (leaf 2 5 2 0) (cutR (leaf 4 3 1 0) (cutR (leaf 5 21 5 0) (leaf 5 27 5 5))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      leaf 5 2 0 0,
      cutL (leaf 3 1 0 0) (leaf 8 2 0 0)],
     [cutR (leaf 2 5 2 0) (cutL (leaf 2 2 0 0) (leaf 12 3 1 0)),
      cutL (leaf 13 1 0 0) (cutR (leaf 2 7 2 0) (leaf 3 3 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (cutR (leaf 2 5 0 0) (leaf 3 4 0 0)) (leaf 5 4 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutR (leaf 2 5 2 0) (cutL (leaf 2 2 0 0) (cutL (leaf 2 6 0 1) (leaf 3 2 0 0)))],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [cutR (leaf 2 4 2 0) (cutL (leaf 4 2 0 0) (leaf 9 3 1 0)),
      cutR (leaf 2 4 2 0) (cutR (leaf 3 9 3 0) (cutR (leaf 6 26 6 0) (leaf 5 27 5 5))),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 11 4 0 0) (leaf 7 4 0 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutR (leaf 2 5 2 0) (cutR (leaf 12 46 12 0) (cutL (leaf 2 3 0 0) (cutL (leaf 3 4 0 0) (leaf 3 2 0 0))))],
     [leaf 3 1 1 0,
      cutL (leaf 9 1 0 0) (cutR (leaf 2 7 2 0) (leaf 5 4 1 0)),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (leaf 3 3 1 0),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (leaf 3 8 3 0) (cutR (leaf 12 46 12 0) (cutL (cutR (leaf 4 5 0 0) (leaf 3 4 0 0)) (leaf 3 14 3 2)))]]
  | 9 =>
    [[leaf 3 8 3 3,
      leaf 3 8 3 3,
      leaf 3 0 0 0,
      leaf 3 8 3 3,
      leaf 3 8 3 3,
      leaf 3 8 3 3,
      leaf 1 0 0 0,
      leaf 3 8 3 3,
      leaf 3 8 3 3],
     [leaf 3 8 3 3,
      leaf 3 8 3 3,
      leaf 3 0 0 0,
      leaf 3 8 3 3,
      leaf 3 8 3 3,
      leaf 3 8 3 3,
      leaf 1 0 0 0,
      leaf 3 8 3 3,
      cutR (leaf 4 11 4 0) (leaf 3 11 3 3)],
     [leaf 9 1 1 0,
      cutR (leaf 4 11 4 0) (leaf 3 11 3 3),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 4 11 4 0) (leaf 3 11 3 3),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutR (leaf 4 11 4 0) (leaf 3 11 3 3),
      cutR (leaf 4 11 4 0) (leaf 3 11 3 3)],
     [cutR (leaf 4 11 4 0) (leaf 2 5 2 1),
      cutR (leaf 4 11 4 0) (leaf 2 5 2 1),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 4 11 4 0) (leaf 3 11 3 3),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutR (leaf 5 14 5 0) (leaf 3 11 3 3),
      cutR (leaf 5 14 5 0) (leaf 3 11 3 3)],
     [cutR (leaf 5 2 1 0) (leaf 3 11 3 3),
      cutR (leaf 5 4 1 0) (leaf 3 11 3 3),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 5 14 5 0) (leaf 3 11 3 3),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      leaf 5 2 0 0,
      cutR (leaf 6 17 6 0) (leaf 3 11 3 3)],
     [cutR (leaf 6 2 1 0) (leaf 3 11 3 3),
      cutR (leaf 6 17 6 0) (leaf 3 11 3 3),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (leaf 7 20 7 0) (leaf 3 11 3 3),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 4 1 0 0) (leaf 5 2 0 0),
      cutR (leaf 8 23 8 0) (leaf 3 11 3 3)],
     [leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0,
      leaf 1 0 0 0,
      leaf 1 1 1 0,
      leaf 1 1 1 0],
     [cutR (leaf 11 2 1 0) (leaf 3 11 3 3),
      cutR (leaf 13 38 13 0) (leaf 3 11 3 3),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutR (cutL (leaf 2 4 0 0) (leaf 6 5 1 0)) (leaf 3 11 3 3),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 3 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 2 4 0 0) (leaf 12 47 12 0)) (leaf 3 11 3 3)],
     [leaf 3 1 1 0,
      cutR (leaf 3 7 3 0) (leaf 3 11 3 3),
      leaf 3 0 0 0,
      leaf 10 1 0 0,
      cutL (leaf 3 1 0 0) (cutR (leaf 3 10 3 0) (leaf 3 3 1 0)),
      leaf 5 1 0 0,
      leaf 1 0 0 0,
      cutL (leaf 7 1 0 0) (leaf 5 2 0 0),
      cutR (cutL (leaf 3 6 0 0) (leaf 3 10 3 0)) (leaf 3 11 3 3)]]

  | _ => []

private def entry (a : ℕ) (b c : Fin 9) : Plan :=
  ((table a).getD b.val []).getD c.val (leaf 0 0 0 0)

private def test (a : ℕ) (b c : Fin 9) : Bool :=
  (entry a b c).val a (b.val+1) (c.val+1) 1 1 1 0 0 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row1 : ∀ b c : Fin 9, test 1 b c = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row2 : ∀ b c : Fin 9, test 2 b c = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row3 : ∀ b c : Fin 9, test 3 b c = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row4 : ∀ b c : Fin 9, test 4 b c = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row5 : ∀ b c : Fin 9, test 5 b c = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row6 : ∀ b c : Fin 9, test 6 b c = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row7 : ∀ b c : Fin 9, test 7 b c = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row8 : ∀ b c : Fin 9, test 8 b c = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem row9 : ∀ b c : Fin 9, test 9 b c = true := by decide +kernel


private theorem verified (a : ℕ) (ha : a ∈ Finset.Icc 1 9) (b c : Fin 9) :
    test a b c = true := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ha
  interval_cases a
  · exact row1 b c
  · exact row2 b c
  · exact row3 b c
  · exact row4 b c
  · exact row5 b c
  · exact row6 b c
  · exact row7 b c
  · exact row8 b c
  · exact row9 b c

theorem all_gaps (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9)
    (hp : 0 < p) (hg : 0 < g) : Hit a b c p g := by
  obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hb
  obtain ⟨lc,uc⟩ := Finset.mem_Icc.mp hc
  let j : Fin 9 := ⟨b-1,by omega⟩
  let k : Fin 9 := ⟨c-1,by omega⟩
  have h := (entry a j k).property a (j.val+1) (k.val+1) 1 1 1 0 0 1
    (verified a ha j k) (p-1) (g-1)
  simp only [j,k,zero_mul,one_mul,add_zero] at h
  rwa [show b-1+1=b by omega, show c-1+1=c by omega,
    show 1+(p-1)=p by omega, show 1+(g-1)=g by omega] at h

end SevenWindows

theorem OMA.solution : OMA.R_oeis_a391205_R2.H1 := by
  intro a b c p g ha hb hc hp hg _ _
  exact SevenWindows.all_gaps a b c p g ha hb hc hp hg
