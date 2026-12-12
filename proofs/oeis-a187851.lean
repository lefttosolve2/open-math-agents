import OMAStatements.S_oeis_a187851

namespace A187851Proof

open OMA.S_oeis_a187851
open Finset
open scoped BigOperators

private abbrev Word := Fin 16 × Fin 16

private def move (j : Fin 16) : ℤ × ℤ := moves.get (show Fin moves.length from j)

private theorem q0 (j : Fin 16) : move j ∈ moves := List.get_mem _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem q1 : Function.Injective move := by decide

private noncomputable def q2 (d : ℤ × ℤ) (h : d ∈ moves) : Fin 16 :=
  Classical.choose (List.mem_iff_get.mp h)

private theorem q3 (d : ℤ × ℤ) (h : d ∈ moves) :
    move (q2 d h) = d :=
  Classical.choose_spec (List.mem_iff_get.mp h)

private def offset (w : Word) : Fin 3 → ℤ × ℤ :=
  ![0, move w.1, move w.1 + move w.2]

private def good (w : Word) : Prop := Function.Injective (offset w)

private instance : DecidablePred good := fun w =>
  inferInstanceAs (Decidable (Function.Injective (offset w)))

private abbrev q4 := {w : Word // good w}

private def lower (f : Fin 3 → ℤ) : ℤ := min (min (f 0) (f 1)) (f 2)
private def upper (f : Fin 3 → ℤ) : ℤ := max (max (f 0) (f 1)) (f 2)
private def span (f : Fin 3 → ℤ) : ℕ := (upper f - lower f).toNat

private theorem q5 (f : Fin 3 → ℤ) (i : Fin 3) : lower f ≤ f i := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

private theorem q6 (f : Fin 3 → ℤ) (i : Fin 3) : f i ≤ upper f := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

private theorem q7 (f : Fin 3 → ℤ) : (span f : ℤ) = upper f - lower f := by
  have h := (q5 f 0).trans (q6 f 0)
  exact Int.toNat_of_nonneg (by omega)

private def q8 (w : Word) (i : Fin 3) : ℤ := (offset w i).1
private def q9 (w : Word) (i : Fin 3) : ℤ := (offset w i).2
private def width (w : Word) : ℕ := span (q8 w)
private def qa (w : Word) : ℕ := span (q9 w)

private theorem qb {n : ℕ} (f : Fin 3 → ℤ)
    (t : Fin (n - span f)) (i : Fin 3) :
    0 ≤ (t.val : ℤ) + f i - lower f ∧ (t.val : ℤ) + f i - lower f < n := by
  have ht := t.isLt
  have hlo := q5 f i
  have hhi := q6 f i
  have hs := q7 f
  omega

private def qc {n : ℕ} (f : Fin 3 → ℤ)
    (t : Fin (n - span f)) (i : Fin 3) : Fin n :=
  ⟨((t.val : ℤ) + f i - lower f).toNat, by
    have h := qb f t i
    omega⟩

private theorem qd {n : ℕ} (f : Fin 3 → ℤ)
    (t : Fin (n - span f)) (i : Fin 3) :
    ((qc f t i).val : ℤ) = (t.val : ℤ) + f i - lower f :=
  Int.toNat_of_nonneg (qb f t i).1

private theorem qe {n : ℕ} (f : Fin 3 → ℤ) (b : ℤ)
    (h : ∀ i, 0 ≤ b + f i ∧ b + f i < n) :
    0 ≤ b + lower f ∧ (b + lower f).toNat < n - span f := by
  have hlo (i : Fin 3) : -b ≤ f i := by have hi := (h i).1; omega
  have hhi (i : Fin 3) : f i ≤ (n : ℤ) - b - 1 := by have hi := (h i).2; omega
  have hl : -b ≤ lower f := le_min (le_min (hlo 0) (hlo 1)) (hlo 2)
  have hu : upper f ≤ (n : ℤ) - b - 1 :=
    max_le (max_le (hhi 0) (hhi 1)) (hhi 2)
  have hs := q7 f
  omega

private def qf {n : ℕ} (f : Fin 3 → ℤ) (b : ℤ)
    (h : ∀ i, 0 ≤ b + f i ∧ b + f i < n) : Fin (n - span f) :=
  ⟨(b + lower f).toNat, (qe f b h).2⟩

private theorem qg {n : ℕ} (f : Fin 3 → ℤ) (b : ℤ)
    (h : ∀ i, 0 ≤ b + f i ∧ b + f i < n) :
    ((qf f b h).val : ℤ) = b + lower f :=
  Int.toNat_of_nonneg (qe f b h).1

private abbrev qh (n : ℕ) :=
  Σ w : q4, Fin (n - width w.val) × Fin (n - qa w.val)

private abbrev Tours (n : ℕ) := {p : Fin 3 → Fin n × Fin n // IsTour n 3 p}

private def draw {n : ℕ} (s : qh n) (i : Fin 3) : Fin n × Fin n :=
  (qc (q8 s.1.val) s.2.1 i, qc (q9 s.1.val) s.2.2 i)

private def shift {n : ℕ} (s : qh n) : ℤ × ℤ :=
  ((s.2.1.val : ℤ) - lower (q8 s.1.val), (s.2.2.val : ℤ) - lower (q9 s.1.val))

private theorem qi {n : ℕ} (s : qh n) (i : Fin 3) :
    toZ (draw s i) = shift s + offset s.1.val i := by
  apply Prod.ext
  · change ((qc (q8 s.1.val) s.2.1 i).val : ℤ) =
      (s.2.1.val : ℤ) - lower (q8 s.1.val) + q8 s.1.val i
    calc
      _ = (s.2.1.val : ℤ) + q8 s.1.val i - lower (q8 s.1.val) :=
        qd (q8 s.1.val) s.2.1 i
      _ = _ := by ring
  · change ((qc (q9 s.1.val) s.2.2 i).val : ℤ) =
      (s.2.2.val : ℤ) - lower (q9 s.1.val) + q9 s.1.val i
    calc
      _ = (s.2.2.val : ℤ) + q9 s.1.val i - lower (q9 s.1.val) :=
        qd (q9 s.1.val) s.2.2 i
      _ = _ := by ring

private theorem qj {n : ℕ} : Function.Injective (@toZ n) := by
  intro q r h
  apply Prod.ext
  · apply Fin.ext
    have hx : (q.1.val : ℤ) = r.1.val := congrArg Prod.fst h
    omega
  · apply Fin.ext
    have hy : (q.2.val : ℤ) = r.2.val := congrArg Prod.snd h
    omega

private theorem qk (i j : Fin 3) :
    j.val = i.val + 1 →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem draw_step₁ {n : ℕ} (s : qh n) :
    toZ (draw s 1) - toZ (draw s 0) = move s.1.val.1 := by
  rw [qi, qi]
  change (shift s + move s.1.val.1) - (shift s + 0) = move s.1.val.1
  abel

private theorem draw_step₂ {n : ℕ} (s : qh n) :
    toZ (draw s 2) - toZ (draw s 1) = move s.1.val.2 := by
  rw [qi, qi]
  change (shift s + (move s.1.val.1 + move s.1.val.2)) -
    (shift s + move s.1.val.1) = move s.1.val.2
  abel

private def ql {n : ℕ} (s : qh n) : Tours n := ⟨draw s, by
  constructor
  · intro i j h
    have hz := congrArg toZ h
    rw [qi, qi] at hz
    exact s.1.property (add_left_cancel hz)
  · intro i j h
    rcases qk i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [draw_step₁]; exact q0 _
    · rw [draw_step₂]; exact q0 _⟩

private theorem qm {n : ℕ} : Function.Injective (@ql n) := by
  intro s t h
  have he (i : Fin 3) : toZ (draw s i) = toZ (draw t i) :=
    congrArg (fun p : Tours n => toZ (p.val i)) h
  have h₁ : s.1.val.1 = t.1.val.1 := q1 (by
    rw [← draw_step₁ s, ← draw_step₁ t, he 0, he 1])
  have h₂ : s.1.val.2 = t.1.val.2 := q1 (by
    rw [← draw_step₂ s, ← draw_step₂ t, he 1, he 2])
  have hw : s.1 = t.1 := Subtype.ext (Prod.ext h₁ h₂)
  have hb := he 0
  rw [qi, qi] at hb
  have hs (u : qh n) : offset u.1.val 0 = 0 := rfl
  simp only [hs, add_zero] at hb
  clear h he h₁ h₂
  obtain ⟨w, u⟩ := s
  obtain ⟨v, z⟩ := t
  change w = v at hw
  subst v
  have hx := congrArg Prod.fst hb
  have hy := congrArg Prod.snd hb
  change (u.1.val : ℤ) - lower (q8 w.val) =
    (z.1.val : ℤ) - lower (q8 w.val) at hx
  change (u.2.val : ℤ) - lower (q9 w.val) =
    (z.2.val : ℤ) - lower (q9 w.val) at hy
  have hu : u = z := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  subst z
  rfl

private noncomputable def qn {n : ℕ} (p : Tours n) : Word :=
  (q2 _ (p.property.2 0 1 rfl), q2 _ (p.property.2 1 2 rfl))

private theorem qo {n : ℕ} (p : Tours n) (i : Fin 3) :
    toZ (p.val i) = toZ (p.val 0) + offset (qn p) i := by
  have h₁ : toZ (p.val 1) = toZ (p.val 0) + move (qn p).1 := by
    change _ = _ + move (q2 _ (p.property.2 0 1 rfl))
    rw [q3]
    abel
  have h₂ : toZ (p.val 2) = toZ (p.val 1) + move (qn p).2 := by
    change _ = _ + move (q2 _ (p.property.2 1 2 rfl))
    rw [q3]
    abel
  fin_cases i
  · change toZ (p.val 0) = toZ (p.val 0) + 0
    exact (add_zero _).symm
  · exact h₁
  · change toZ (p.val 2) = toZ (p.val 0) + (move (qn p).1 + move (qn p).2)
    rw [h₂, h₁]
    abel

private theorem qp {n : ℕ} (p : Tours n) : good (qn p) := by
  intro i j h
  apply p.property.1
  apply qj
  rw [qo p i, qo p j, h]

private theorem qq {n : ℕ} (q : Fin n) : 0 ≤ (q.val : ℤ) ∧ (q.val : ℤ) < n := by
  have h := q.isLt
  omega

private theorem qr {n : ℕ} (p : Tours n) (i : Fin 3) :
    0 ≤ (toZ (p.val 0)).1 + q8 (qn p) i ∧
      (toZ (p.val 0)).1 + q8 (qn p) i < n := by
  have h : ((p.val i).1.val : ℤ) = (toZ (p.val 0)).1 + q8 (qn p) i :=
    congrArg Prod.fst (qo p i)
  rw [← h]
  exact qq (p.val i).1

private theorem qs {n : ℕ} (p : Tours n) (i : Fin 3) :
    0 ≤ (toZ (p.val 0)).2 + q9 (qn p) i ∧
      (toZ (p.val 0)).2 + q9 (qn p) i < n := by
  have h : ((p.val i).2.val : ℤ) = (toZ (p.val 0)).2 + q9 (qn p) i :=
    congrArg Prod.snd (qo p i)
  rw [← h]
  exact qq (p.val i).2

private noncomputable def qt {n : ℕ} (p : Tours n) : qh n :=
  ⟨⟨qn p, qp p⟩,
    qf (q8 (qn p)) (toZ (p.val 0)).1 (qr p),
    qf (q9 (qn p)) (toZ (p.val 0)).2 (qs p)⟩

private theorem qu {n : ℕ} (p : Tours n) : shift (qt p) = toZ (p.val 0) := by
  apply Prod.ext
  · change ((qf (q8 (qn p)) (toZ (p.val 0)).1 (qr p)).val : ℤ) -
      lower (q8 (qn p)) = (toZ (p.val 0)).1
    rw [qg, add_sub_cancel_right]
  · change ((qf (q9 (qn p)) (toZ (p.val 0)).2 (qs p)).val : ℤ) -
      lower (q9 (qn p)) = (toZ (p.val 0)).2
    rw [qg, add_sub_cancel_right]

private theorem qv {n : ℕ} (p : Tours n) : ql (qt p) = p := by
  apply Subtype.ext
  funext i
  apply qj
  change toZ (draw (qt p) i) = toZ (p.val i)
  rw [qi, qu, qo p i]
  rfl

private noncomputable def qw (n : ℕ) : Tours n ≃ qh n where
  toFun := qt
  invFun := ql
  left_inv := qv
  right_inv s := qm (qv (ql s))

private def qx (n : ℕ) : ℕ :=
  ∑ w : q4, (n - width w.val) * (n - qa w.val)

private theorem count (n : ℕ) : a n = qx n := by
  calc
    a n = Fintype.card (Tours n) := (Fintype.card_subtype (IsTour n 3)).symm
    _ = Fintype.card (qh n) := Fintype.card_congr (qw n)
    _ = qx n := by simp only [qx, Fintype.card_sigma,
      Fintype.card_prod, Fintype.card_fin]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
private theorem qy : ∀ w : q4, width w.val ≤ 4 ∧ qa w.val ≤ 4 := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
private theorem qz :
    Fintype.card q4 = 240 ∧
    (∑ w : q4, (width w.val + qa w.val)) = 904 ∧
    (∑ w : q4, width w.val * qa w.val) = 832 := by
  decide

private theorem quadratic (n : ℕ) (hn : 3 < n) :
    (a n : ℤ) = 240 * n ^ 2 - 904 * n + 832 := by
  obtain ⟨hc, hl, hk⟩ := qz
  have hl' : (∑ w : q4, ((width w.val : ℤ) + qa w.val)) = 904 := by
    simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℤ)) hl
  have hk' : (∑ w : q4, (width w.val : ℤ) * qa w.val) = 832 := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℤ)) hk
  rw [count, qx, Nat.cast_sum]
  calc
    _ = ∑ w : q4, ((n : ℤ) ^ 2 -
          ((width w.val : ℤ) + qa w.val) * n + (width w.val : ℤ) * qa w.val) := by
      apply Finset.sum_congr rfl
      intro w _
      have hw : width w.val ≤ n := (qy w).1.trans (by omega)
      have hh : qa w.val ≤ n := (qy w).2.trans (by omega)
      rw [Nat.cast_mul, Nat.cast_sub hw, Nat.cast_sub hh]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, hc, hl', hk']
      norm_num [nsmul_eq_mul]

private def qA : Fin 7 → ℕ := ![0, 0, 24, 304, 1056, 2312, 4048]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 48000000 in
private theorem qB (n : Fin 7) : qx n.val = qA n := by
  fin_cases n <;> decide

private theorem qC (n : Fin 7) : a n.val = qA n :=
  (count n.val).trans (qB n)

private noncomputable abbrev X : PowerSeries ℤ := PowerSeries.X
private noncomputable abbrev C : ℤ →+* PowerSeries ℤ := PowerSeries.C
private abbrev p : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))

private noncomputable abbrev qD : PowerSeries ℤ :=
  8 * X ^ 2 * (3 + 29 * X + 27 * X ^ 2 + 4 * X ^ 3 - 3 * X ^ 4)

private theorem qE (d : ℕ) :
    PowerSeries.coeff d (p * (1 - X) ^ 3) =
      (a d : ℤ) - 3 * (if 1 ≤ d then (a (d - 1) : ℤ) else 0) +
        3 * (if 2 ≤ d then (a (d - 2) : ℤ) else 0) -
        (if 3 ≤ d then (a (d - 3) : ℤ) else 0) := by
  have h : p * (1 - X) ^ 3 =
      p - C 3 * (p * X ^ 1) + C 3 * (p * X ^ 2) - p * X ^ 3 := by
    dsimp only [C]
    simp only [map_ofNat]
    ring
  rw [h]
  dsimp only [p, C, X]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]

private theorem qF (d : ℕ) :
    PowerSeries.coeff d qD =
      (if d = 2 then (24 : ℤ) else 0) + (if d = 3 then 232 else 0) +
        (if d = 4 then 216 else 0) + (if d = 5 then 32 else 0) -
        (if d = 6 then 24 else 0) := by
  have h : qD =
      C 24 * X ^ 2 + C 232 * X ^ 3 + C 216 * X ^ 4 + C 32 * X ^ 5 - C 24 * X ^ 6 := by
    dsimp only [qD, C]
    simp only [map_ofNat]
    ring
  rw [h]
  dsimp only [C, X]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow]

private theorem qG (d : ℕ) :
    PowerSeries.coeff d (p * (1 - X) ^ 3) = PowerSeries.coeff d qD := by
  rw [qE, qF]
  by_cases hd : d ≤ 6
  · have h0 : a 0 = 0 := qC 0
    have h1 : a 1 = 0 := qC 1
    have h2 : a 2 = 24 := qC 2
    have h3 : a 3 = 304 := qC 3
    have h4 : a 4 = 1056 := qC 4
    have h5 : a 5 = 2312 := qC 5
    have h6 : a 6 = 4048 := qC 6
    interval_cases d <;> norm_num [h0, h1, h2, h3, h4, h5, h6]
  · have h1 : 1 ≤ d := by omega
    have h2 : 2 ≤ d := by omega
    have h3 : 3 ≤ d := by omega
    have hn2 : d ≠ 2 := by omega
    have hn3 : d ≠ 3 := by omega
    have hn4 : d ≠ 4 := by omega
    have hn5 : d ≠ 5 := by omega
    have hn6 : d ≠ 6 := by omega
    simp only [if_pos h1, if_pos h2, if_pos h3, if_neg hn2, if_neg hn3,
      if_neg hn4, if_neg hn5, if_neg hn6, add_zero, sub_zero]
    rw [quadratic d (by omega), quadratic (d - 1) (by omega),
      quadratic (d - 2) (by omega), quadratic (d - 3) (by omega),
      Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
    ring

private theorem qH : p * (1 - X) ^ 3 = qD := by
  apply PowerSeries.ext
  exact qG

private theorem qI (d : ℕ) (hd : 6 < d) :
    (a d : ℤ) = 3 * a (d - 1) - 3 * a (d - 2) + a (d - 3) := by
  have h := qG d
  rw [qE, qF] at h
  have h1 : 1 ≤ d := by omega
  have h2 : 2 ≤ d := by omega
  have h3 : 3 ≤ d := by omega
  have hn2 : d ≠ 2 := by omega
  have hn3 : d ≠ 3 := by omega
  have hn4 : d ≠ 4 := by omega
  have hn5 : d ≠ 5 := by omega
  have hn6 : d ≠ 6 := by omega
  simp only [if_pos h1, if_pos h2, if_pos h3, if_neg hn2, if_neg hn3,
    if_neg hn4, if_neg hn5, if_neg hn6, add_zero, sub_zero] at h
  linarith only [h]

end A187851Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a187851.main :=
  ⟨A187851Proof.quadratic, A187851Proof.qH, A187851Proof.qI⟩
