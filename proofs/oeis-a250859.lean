import OMAStatements.S_oeis_a250859
import Mathlib

namespace OMA.A250859Proof

open OMA.S_oeis_a250859

/- For each initial two-digit column and terminal lower digit, the
following polynomial satisfies the two-row transfer equations. -/
private def topTable : Array (Array (Array ℚ)) := #[
  #[#[1, 0, 0, 0, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0], #[0, 1, 2, 0, 0, 0, 0], #[0, (2/3), 2, (4/3), 0, 0, 0]],
  #[#[1, 1, 0, 0, 0, 0, 0], #[0, (3/2), (3/2), 0, 0, 0, 0], #[0, (5/6), 2, (7/6), 0, 0, 0], #[0, (1/3), (17/12), (5/3), (7/12), 0, 0]],
  #[#[1, (3/2), (1/2), 0, 0, 0, 0], #[0, (4/3), 2, (2/3), 0, 0, 0], #[0, (1/2), (19/12), (3/2), (5/12), 0, 0], #[0, (1/3), (7/6), (3/2), (5/6), (1/6), 0]],
  #[#[1, (11/6), 1, (1/6), 0, 0, 0], #[0, 1, (11/6), 1, (1/6), 0, 0], #[0, (1/2), (17/12), (17/12), (7/12), (1/12), 0], #[0, (1/3), (10/9), (17/12), (31/36), (1/4), (1/36)]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0], #[0, 1, 2, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0], #[0, 1, 2, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[1, 1, 0, 0, 0, 0, 0], #[0, (3/2), (3/2), 0, 0, 0, 0], #[0, (1/2), (3/2), 1, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[1, (3/2), (1/2), 0, 0, 0, 0], #[0, 1, (3/2), (1/2), 0, 0, 0], #[0, (1/2), (5/4), 1, (1/4), 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[1, 1, 0, 0, 0, 0, 0], #[0, 1, 1, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0]]
]

private def firstTable : Array (Array ℚ) := #[
  #[16, (47/6), 2, (1/6), 0, 0, 0],
  #[0, (58/3), (28/3), (13/6), (1/6), 0, 0],
  #[0, (35/6), (55/4), (73/12), (5/4), (1/12), 0],
  #[0, (5/3), (205/36), (71/12), (41/18), (5/12), (1/36)]
]

private def weight (s e k : ℕ) : ℚ :=
  if e < 4 then (((topTable.getD s #[]).getD e #[]).getD k 0) else 0

private def form (f : ℕ → ℚ) (x : ℚ) : ℚ :=
  f 0 + f 1*x + f 2*x^2 + f 3*x^3 + f 4*x^4 + f 5*x^5 + f 6*x^6

private def profile (s e : ℕ) (x : ℚ) := form (weight s e) x

private def shifted (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
  | 1 => f 1 + 2*f 2 + 3*f 3 + 4*f 4 + 5*f 5 + 6*f 6
  | 2 => f 2 + 3*f 3 + 6*f 4 + 10*f 5 + 15*f 6
  | 3 => f 3 + 4*f 4 + 10*f 5 + 20*f 6
  | 4 => f 4 + 5*f 5 + 15*f 6
  | 5 => f 5 + 6*f 6
  | 6 => f 6
  | _ => 0

private def agg (take : ℕ → Bool) (f : ℕ → ℚ) : ℚ :=
  ∑ s ∈ Finset.range 16, if take s then f s else 0

private theorem aggAdd (p : ℕ → Bool) (f g : ℕ → ℚ) :
    agg p (fun t => f t + g t) = agg p f + agg p g := by
  unfold agg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : p t <;> simp [h]

private theorem aggMul (p : ℕ → Bool) (f : ℕ → ℚ) (x : ℚ) :
    agg p (fun t => f t * x) = agg p f * x := by
  unfold agg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : p t <;> simp [h]

private theorem aggForm (p : ℕ → Bool) (f : ℕ → ℕ → ℚ) (x : ℚ) :
    agg p (fun t => form (f t) x) = form (fun k => agg p (fun t => f t k)) x := by
  simp only [form, aggAdd, aggMul]

private theorem formExt (f g : ℕ → ℚ) (h : ∀ j : Fin 7, f j.val = g j.val) (x : ℚ) :
    form f x = form g x := by
  unfold form
  have h0 : f 0 = g 0 := h ⟨0, by decide⟩
  have h1 : f 1 = g 1 := h ⟨1, by decide⟩
  have h2 : f 2 = g 2 := h ⟨2, by decide⟩
  have h3 : f 3 = g 3 := h ⟨3, by decide⟩
  have h4 : f 4 = g 4 := h ⟨4, by decide⟩
  have h5 : f 5 = g 5 := h ⟨5, by decide⟩
  have h6 : f 6 = g 6 := h ⟨6, by decide⟩
  rw [h0,h1,h2,h3,h4,h5,h6]

private theorem formShift (f : ℕ → ℚ) (x : ℚ) : form (shifted f) x = form f (x+1) := by
  simp only [form, shifted]
  ring

private theorem initialData : ∀ (s : Fin 16) (e : Fin 4), topWays 0 s.val e.val = weight s.val e.val 0 := by
  decide +kernel

private theorem initial (s e : ℕ) (hs : s < 16) : topWays 0 s e = profile s e 0 := by
  by_cases he : e < 4
  · simpa [profile, form] using initialData ⟨s,hs⟩ ⟨e,he⟩
  · have ne : s/4 ≠ e := by omega
    simp [topWays, profile, form, weight, he, ne]

set_option maxHeartbeats 900000 in
private theorem transitionData : ∀ (s : Fin 16) (e : Fin 4) (j : Fin 7),
    agg (stepOK s.val) (fun t => weight t e.val j.val) = shifted (weight s.val e.val) j.val := by
  decide +kernel

private theorem transfer (s e : ℕ) (hs : s < 16) (x : ℚ) :
    (∑ t ∈ Finset.range 16, if stepOK s t then profile t e x else 0) =
      profile s e (x+1) := by
  change agg (stepOK s) (fun t => form (weight t e) x) = form (weight s e) (x+1)
  rw [aggForm, ← formShift]
  apply formExt
  intro j
  by_cases he : e < 4
  · exact transitionData ⟨s,hs⟩ ⟨e,he⟩ j
  · fin_cases j <;> simp [agg, weight, he, shifted]

private theorem topExact (n s e : ℕ) (hs : s < 16) : topWays n s e = profile s e n := by
  induction n generalizing s with
  | zero => simpa only [Nat.cast_zero] using initial s e hs
  | succ n ih =>
    rw [topWays]
    calc
      _ = ∑ t ∈ Finset.range 16, if stepOK s t then profile t e n else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [ih t (Finset.mem_range.mp ht)]
      _ = _ := by push_cast; exact transfer s e hs n

private theorem extraForms (n : ℕ) :
    extras n 0 = 1 ∧ extras n 1 = (n : ℚ) ∧
    extras n 2 = (n : ℚ)*(n+1)/2 ∧ extras n 3 = (n : ℚ)*(n+1)*(n+2)/6 := by
  induction n with
  | zero => norm_num [extras]
  | succ n ih =>
    rcases ih with ⟨e0,e1,e2,e3⟩
    refine ⟨?_,?_,?_,?_⟩ <;> norm_num [extras, Finset.sum_range_succ, e0,e1,e2,e3] <;> ring

private def rowPoly (h u : ℕ) (x : ℚ) : ℚ :=
  match h, u with
  | 0, 0 => 16 + (47/6)*x + 2*x^2 + (1/6)*x^3
  | 0, 1 => (58/3)*x + (28/3)*x^2 + (13/6)*x^3 + (1/6)*x^4
  | 0, 2 => (35/6)*x + (55/4)*x^2 + (73/12)*x^3 + (5/4)*x^4 + (1/12)*x^5
  | 0, 3 => (5/3)*x + (205/36)*x^2 + (71/12)*x^3 + (41/18)*x^4 + (5/12)*x^5 + (1/36)*x^6
  | 1, 0 => 64 + (94/3)*x + 8*x^2 + (2/3)*x^3
  | 1, 1 => 106*x + (103/2)*x^2 + (25/2)*x^3 + 1*x^4
  | 1, 2 => (83/3)*x + 90*x^2 + (122/3)*x^3 + 9*x^4 + (2/3)*x^5
  | 1, 3 => 7*x + (1145/36)*x^2 + (165/4)*x^3 + (593/36)*x^4 + (13/4)*x^5 + (2/9)*x^6
  | 2, 0 => 256 + (376/3)*x + 32*x^2 + (8/3)*x^3
  | 2, 1 => 510*x + (497/2)*x^2 + (123/2)*x^3 + 5*x^4
  | 2, 2 => (358/3)*x + (1462/3)*x^2 + (671/3)*x^3 + (155/3)*x^4 + 4*x^5
  | 2, 3 => (85/3)*x + (1859/12)*x^2 + 239*x^3 + (1183/12)*x^4 + (62/3)*x^5 + (3/2)*x^6
  | 3, 0 => 1024 + (1504/3)*x + 128*x^2 + (32/3)*x^3
  | 3, 1 => 2298*x + (2243/2)*x^2 + (561/2)*x^3 + 23*x^4
  | 3, 2 => (1484/3)*x + 2376*x^2 + (3305/3)*x^3 + 261*x^4 + (62/3)*x^5
  | 3, 3 => (341/3)*x + (25165/36)*x^2 + (14659/12)*x^3 + (18541/36)*x^4 + (449/4)*x^5 + (76/9)*x^6
  | 4, 0 => 4096 + (6016/3)*x + 512*x^2 + (128/3)*x^3
  | 4, 1 => 9966*x + (9737/2)*x^2 + (2451/2)*x^3 + 101*x^4
  | 4, 2 => (6040/3)*x + (32620/3)*x^2 + (15227/3)*x^3 + (3665/3)*x^4 + 98*x^5
  | 4, 3 => 455*x + (108785/36)*x^2 + (17314/3)*x^3 + (88877/36)*x^4 + (1655/3)*x^5 + (763/18)*x^6
  | 5, 0 => 16384 + (24064/3)*x + 2048*x^2 + (512/3)*x^3
  | 5, 1 => 42186*x + (41243/2)*x^2 + (10425/2)*x^3 + 431*x^4
  | 5, 2 => (24368/3)*x + 47780*x^2 + (67217/3)*x^3 + 5449*x^4 + (1322/3)*x^5
  | 5, 3 => (5461/3)*x + (152815/12)*x^2 + (311015/12)*x^3 + (134351/12)*x^4 + (10173/4)*x^5 + 198*x^6
  | 6, 0 => 65536 + (96256/3)*x + 8192*x^2 + (2048/3)*x^3
  | 6, 1 => 175710*x + (171857/2)*x^2 + (43563/2)*x^3 + 1805*x^4
  | 6, 2 => (97888/3)*x + (613012/3)*x^2 + (288371/3)*x^3 + (70625/3)*x^4 + 1914*x^5
  | 6, 3 => (21845/3)*x + (1901377/36)*x^2 + (337577/3)*x^3 + (1761709/36)*x^4 + (33722/3)*x^5 + (15887/18)*x^6
  | _, _ => 0

private def firstWeight (u k : ℕ) : ℚ := (firstTable.getD u #[]).getD k 0

private theorem firstData : ∀ (u : Fin 4) (j : Fin 7),
    agg (fun _ => true) (fun s => weight s (s/4+u.val) j.val) = firstWeight u.val j.val := by
  decide +kernel

private theorem row0 (n u : ℕ) (hu : u < 4) : layer n 0 u = rowPoly 0 u n := by
  rw [layer]
  calc
    _ = ∑ s ∈ Finset.range 16, profile s (s/4+u) n := by
      apply Finset.sum_congr rfl
      intro s hs
      exact topExact n s _ (Finset.mem_range.mp hs)
    _ = agg (fun _ => true) (fun s => form (weight s (s/4+u)) n) := by simp [agg,profile]
    _ = form (firstWeight u) n := by
      rw [aggForm]
      exact formExt _ _ (firstData ⟨u,hu⟩) _
    _ = _ := by
      interval_cases u <;> norm_num [form, firstWeight, firstTable, rowPoly]

private theorem row1 (n u : ℕ) (hu : u < 4) : layer n 1 u = rowPoly 1 u n := by
  rw [layer]
  rcases extraForms n with ⟨e0,e1,e2,e3⟩
  have p0 := row0 n 0 (by decide)
  have p1 := row0 n 1 (by decide)
  have p2 := row0 n 2 (by decide)
  have p3 := row0 n 3 (by decide)
  interval_cases u <;>
    norm_num [Finset.sum_range_succ, p0,p1,p2,p3,e0,e1,e2,e3,rowPoly] <;> ring

private theorem row2 (n u : ℕ) (hu : u < 4) : layer n 2 u = rowPoly 2 u n := by
  rw [layer]
  rcases extraForms n with ⟨e0,e1,e2,e3⟩
  have p0 := row1 n 0 (by decide)
  have p1 := row1 n 1 (by decide)
  have p2 := row1 n 2 (by decide)
  have p3 := row1 n 3 (by decide)
  interval_cases u <;>
    norm_num [Finset.sum_range_succ, p0,p1,p2,p3,e0,e1,e2,e3,rowPoly] <;> ring

private theorem row3 (n u : ℕ) (hu : u < 4) : layer n 3 u = rowPoly 3 u n := by
  rw [layer]
  rcases extraForms n with ⟨e0,e1,e2,e3⟩
  have p0 := row2 n 0 (by decide)
  have p1 := row2 n 1 (by decide)
  have p2 := row2 n 2 (by decide)
  have p3 := row2 n 3 (by decide)
  interval_cases u <;>
    norm_num [Finset.sum_range_succ, p0,p1,p2,p3,e0,e1,e2,e3,rowPoly] <;> ring

private theorem row4 (n u : ℕ) (hu : u < 4) : layer n 4 u = rowPoly 4 u n := by
  rw [layer]
  rcases extraForms n with ⟨e0,e1,e2,e3⟩
  have p0 := row3 n 0 (by decide)
  have p1 := row3 n 1 (by decide)
  have p2 := row3 n 2 (by decide)
  have p3 := row3 n 3 (by decide)
  interval_cases u <;>
    norm_num [Finset.sum_range_succ, p0,p1,p2,p3,e0,e1,e2,e3,rowPoly] <;> ring

private theorem row5 (n u : ℕ) (hu : u < 4) : layer n 5 u = rowPoly 5 u n := by
  rw [layer]
  rcases extraForms n with ⟨e0,e1,e2,e3⟩
  have p0 := row4 n 0 (by decide)
  have p1 := row4 n 1 (by decide)
  have p2 := row4 n 2 (by decide)
  have p3 := row4 n 3 (by decide)
  interval_cases u <;>
    norm_num [Finset.sum_range_succ, p0,p1,p2,p3,e0,e1,e2,e3,rowPoly] <;> ring

private theorem row6 (n u : ℕ) (hu : u < 4) : layer n 6 u = rowPoly 6 u n := by
  rw [layer]
  rcases extraForms n with ⟨e0,e1,e2,e3⟩
  have p0 := row5 n 0 (by decide)
  have p1 := row5 n 1 (by decide)
  have p2 := row5 n 2 (by decide)
  have p3 := row5 n 3 (by decide)
  interval_cases u <;>
    norm_num [Finset.sum_range_succ, p0,p1,p2,p3,e0,e1,e2,e3,rowPoly] <;> ring

private theorem polynomial (n : ℕ) :
    a n = 15887/18*(n:ℚ)^6 + 39464/3*(n:ℚ)^5 + 2674189/36*(n:ℚ)^4 + 462227/2*(n:ℚ)^3 + 12645859/36*(n:ℚ)^2 + 743119/3*(n:ℚ) + 65536 := by
  unfold a
  have p0 := row6 n 0 (by decide)
  have p1 := row6 n 1 (by decide)
  have p2 := row6 n 2 (by decide)
  have p3 := row6 n 3 (by decide)
  norm_num [Finset.sum_range_succ, p0,p1,p2,p3,rowPoly]
  ring

/-- A legal adjacent block always has a nondecreasing lower row. -/
private theorem lowerMonotone (a b c d : ℤ) (h₁ : b-a ≤ d-c) (h₂ : min a c ≤ min b d) : c ≤ d := by
  rcases le_total a c with h | h <;> rcases le_total b d with g | g
  · rw [min_eq_left h, min_eq_left g] at h₂
    omega
  · rw [min_eq_left h, min_eq_right g] at h₂
    omega
  · rw [min_eq_right h, min_eq_left g] at h₂
    omega
  · rw [min_eq_right h, min_eq_right g] at h₂
    omega

/-- Below a nondecreasing row, the two block constraints say precisely
that the next row has a nonnegative additional increase. -/
private theorem extraIff (a b c d : ℤ) (h : a ≤ b) :
    (b-a ≤ d-c ∧ min a c ≤ min b d) ↔ ∃ z : ℕ, d-c = b-a+z := by
  constructor
  · rintro ⟨h₁,_⟩
    exact ⟨(d-c-(b-a)).toNat, by omega⟩
  · rintro ⟨z,hz⟩
    exact ⟨by omega, min_le_min h (by omega)⟩

private theorem recurrence (n : ℕ) (hn : 7 < n) :
    a n = 7*a (n-1) - 21*a (n-2) + 35*a (n-3) - 35*a (n-4) +
      21*a (n-5) - 7*a (n-6) + a (n-7) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+7 := ⟨n-7, by omega⟩
  rw [show k+7-1 = k+6 by omega, show k+7-2 = k+5 by omega, show k+7-3 = k+4 by omega, show k+7-4 = k+3 by omega, show k+7-5 = k+2 by omega, show k+7-6 = k+1 by omega, show k+7-7 = k by omega]
  simp_rw [polynomial]
  push_cast
  ring

private theorem generating :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => if n = 0 then 0 else a n) * (1-X)^7 =
       X * (983950 - 1406733*X + 2363648*X^2 - 2238796*X^3 + 1326626*X^4 - 458751*X^5 + 65536*X^6)) := by
  open PowerSeries in
  let A : PowerSeries ℚ := mk (fun n => if n = 0 then 0 else a n)
  let X : PowerSeries ℚ := PowerSeries.X
  have lhs : A*(1-X)^7 = A - (7 • A)*X^1 + (21 • A)*X^2 - (35 • A)*X^3 +
      (35 • A)*X^4 - (21 • A)*X^5 + (7 • A)*X^6 - A*X^7 := by
    simp only [nsmul_eq_mul]
    ring
  have rhs : X * (983950 - 1406733*X + 2363648*X^2 - 2238796*X^3 + 1326626*X^4 - 458751*X^5 + 65536*X^6) =
      PowerSeries.C (983950 : ℚ)*X^1 - PowerSeries.C 1406733*X^2 + PowerSeries.C 2363648*X^3 -
      PowerSeries.C 2238796*X^4 + PowerSeries.C 1326626*X^5 - PowerSeries.C 458751*X^6 +
      PowerSeries.C 65536*X^7 := by
    norm_num [map_ofNat]
    ring
  change A*(1-X)^7 = _
  rw [lhs,rhs]
  ext n
  simp only [map_add, map_sub, X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C,
    map_nsmul, A, PowerSeries.coeff_mk]
  by_cases big : 7 < n
  · simp (disch := omega) only [if_neg, if_pos, nsmul_eq_mul]
    norm_num
    linarith [recurrence n big]
  · interval_cases n <;> norm_num [polynomial]

private theorem firstSeven : a 1 = 983950 ∧ a 2 = 5480917 ∧ a 3 = 20067117 ∧ a 4 = 57570016 ∧ a 5 = 140301126 ∧ a 6 = 303858745 ∧ a 7 = 601566177 := by
  norm_num [polynomial]

end OMA.A250859Proof

open OMA.S_oeis_a250859 OMA.A250859Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a250859.main := by
  exact ⟨fun n _ => polynomial n, recurrence, generating⟩
