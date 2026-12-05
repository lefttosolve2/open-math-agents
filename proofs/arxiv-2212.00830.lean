import OMAStatements.S_arxiv_2212_00830

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_arxiv_2212_00830

private structure Ball where
  center : ℤ
  radius : ℤ

private def point (q : ℤ) : Ball := ⟨q, 0⟩
private def encloses (b : Ball) (x : ℝ) : Prop :=
  |x - (b.center : ℝ)| ≤ (b.radius : ℝ)

private def badd (a b : Ball) : Ball :=
  ⟨a.center + b.center, a.radius + b.radius⟩

private def bmul (a b : Ball) : Ball :=
  ⟨a.center * b.center,
    |a.center| * b.radius + |b.center| * a.radius + a.radius * b.radius⟩

private theorem point_sound (q : ℤ) : encloses (point q) q := by
  simp [point, encloses]

private theorem badd_sound {a b : Ball} {x y : ℝ}
    (hx : encloses a x) (hy : encloses b y) : encloses (badd a b) (x+y) := by
  simp only [encloses, badd, Int.cast_add] at *
  rw [show x + y - ((a.center : ℝ) + b.center) =
    (x - a.center) + (y - b.center) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private theorem bmul_sound {a b : Ball} {x y : ℝ}
    (hx : encloses a x) (hy : encloses b y) : encloses (bmul a b) (x*y) := by
  simp only [encloses, bmul, Int.cast_mul, Int.cast_add, Int.cast_abs] at *
  let u := x - (a.center : ℝ)
  let v := y - (b.center : ℝ)
  change |u| ≤ (a.radius : ℝ) at hx
  change |v| ≤ (b.radius : ℝ) at hy
  rw [show x*y - (a.center : ℝ)*b.center =
    (a.center : ℝ)*v + (b.center : ℝ)*u + u*v by dsimp [u,v]; ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private def bsum : {n : ℕ} → (Fin n → Ball) → Ball
  | 0, _ => point 0
  | _ + 1, f => badd (f 0) (bsum fun i => f i.succ)

private theorem bsum_sound {n : ℕ} {f : Fin n → Ball} {x : Fin n → ℝ}
    (hx : ∀ i, encloses (f i) (x i)) : encloses (bsum f) (∑ i, x i) := by
  induction n with
  | zero => simp [bsum, point, encloses]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact badd_sound (hx 0) (ih fun i => hx i.succ)

private def bdet : (n : ℕ) → Matrix (Fin n) (Fin n) Ball → Ball
  | 0, _ => point 1
  | n + 1, A => bsum fun j => bmul (point ((-1 : ℤ)^j.val))
      (bmul (A 0 j) (bdet n (A.submatrix Fin.succ j.succAbove)))

private theorem bdet_sound {n : ℕ}
    {A : Matrix (Fin n) (Fin n) Ball} {X : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, encloses (A i j) (X i j)) : encloses (bdet n A) X.det := by
  induction n with
  | zero => simp [bdet, point, encloses]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    simp only [mul_assoc]
    apply bsum_sound
    intro j
    exact bmul_sound (by simpa using point_sound ((-1 : ℤ)^j.val))
      (bmul_sound (h 0 j) (ih fun a b => h a.succ (j.succAbove b)))

private def edges : Finset (Fin 4 × Fin 4) :=
  {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)}

private def parameters : Params edges ℤ :=
  ⟨![9, 5, 20, -4], fun e =>
    if e.val = (1,2) then -16 else if e.val = (2,3) then -15 else
    if e.val = (0,1) ∨ e.val = (0,2) then -11 else -14⟩

private def realParameters : Params edges ℝ :=
  ⟨fun i => parameters.1 i, fun e => parameters.2 e⟩

private noncomputable def eps : ℝ := 1 / 10^12
private def scale : ℤ := 10^12
private def spread : ℤ := 10^5

private def near (h : Params edges ℝ) : Prop :=
  (∀ i, |h.1 i - realParameters.1 i| < (eps : ℝ)) ∧
  (∀ e, |h.2 e - realParameters.2 e| < (eps : ℝ))

private def signIndex (s : Signing edges) : Fin 64 :=
  ⟨(if s ⟨(0,1), by decide⟩ then 32 else 0) +
    (if s ⟨(0,2), by decide⟩ then 16 else 0) +
    (if s ⟨(0,3), by decide⟩ then 8 else 0) +
    (if s ⟨(1,2), by decide⟩ then 4 else 0) +
    (if s ⟨(1,3), by decide⟩ then 2 else 0) +
    (if s ⟨(2,3), by decide⟩ then 1 else 0), by split_ifs <;> decide⟩

private def midpoints : Fin 64 → Fin 4 → ℤ :=
  ![![-346404605, 144292556, 186537606, 315574443],
    ![-241635218, -65119709, 184012322, 422742605],
    ![-214395609, -119359001, 232718233, 401036377],
    ![-247578012, -86699079, 265978583, 368298508],
    ![-255559314, -42628062, 178349710, 419837667],
    ![-285815640, 22091192, 151231498, 412492949],
    ![-271779528, -40606811, 228159650, 384226690],
    ![-161129352, -62375647, 29031778, 494473221],
    ![-247578012, -86699079, 265978583, 368298508],
    ![-214395609, -119359001, 232718233, 401036377],
    ![-241635218, -65119709, 184012322, 422742605],
    ![-346404605, 144292556, 186537606, 315574443],
    ![-161129352, -62375647, 29031778, 494473221],
    ![-271779528, -40606811, 228159650, 384226690],
    ![-285815640, 22091192, 151231498, 412492949],
    ![-255559314, -42628062, 178349710, 419837667],
    ![-285815640, 22091192, 151231498, 412492949],
    ![-255559314, -42628062, 178349710, 419837667],
    ![-161129352, -62375647, 29031778, 494473221],
    ![-271779528, -40606811, 228159650, 384226690],
    ![-241635218, -65119709, 184012322, 422742605],
    ![-346404605, 144292556, 186537606, 315574443],
    ![-247578012, -86699079, 265978583, 368298508],
    ![-214395609, -119359001, 232718233, 401036377],
    ![-271779528, -40606811, 228159650, 384226690],
    ![-161129352, -62375647, 29031778, 494473221],
    ![-255559314, -42628062, 178349710, 419837667],
    ![-285815640, 22091192, 151231498, 412492949],
    ![-214395609, -119359001, 232718233, 401036377],
    ![-247578012, -86699079, 265978583, 368298508],
    ![-346404605, 144292556, 186537606, 315574443],
    ![-241635218, -65119709, 184012322, 422742605],
    ![-271779528, -40606811, 228159650, 384226690],
    ![-161129352, -62375647, 29031778, 494473221],
    ![-255559314, -42628062, 178349710, 419837667],
    ![-285815640, 22091192, 151231498, 412492949],
    ![-214395609, -119359001, 232718233, 401036377],
    ![-247578012, -86699079, 265978583, 368298508],
    ![-346404605, 144292556, 186537606, 315574443],
    ![-241635218, -65119709, 184012322, 422742605],
    ![-285815640, 22091192, 151231498, 412492949],
    ![-255559314, -42628062, 178349710, 419837667],
    ![-161129352, -62375647, 29031778, 494473221],
    ![-271779528, -40606811, 228159650, 384226690],
    ![-241635218, -65119709, 184012322, 422742605],
    ![-346404605, 144292556, 186537606, 315574443],
    ![-247578012, -86699079, 265978583, 368298508],
    ![-214395609, -119359001, 232718233, 401036377],
    ![-247578012, -86699079, 265978583, 368298508],
    ![-214395609, -119359001, 232718233, 401036377],
    ![-241635218, -65119709, 184012322, 422742605],
    ![-346404605, 144292556, 186537606, 315574443],
    ![-161129352, -62375647, 29031778, 494473221],
    ![-271779528, -40606811, 228159650, 384226690],
    ![-285815640, 22091192, 151231498, 412492949],
    ![-255559314, -42628062, 178349710, 419837667],
    ![-346404605, 144292556, 186537606, 315574443],
    ![-241635218, -65119709, 184012322, 422742605],
    ![-214395609, -119359001, 232718233, 401036377],
    ![-247578012, -86699079, 265978583, 368298508],
    ![-255559314, -42628062, 178349710, 419837667],
    ![-285815640, 22091192, 151231498, 412492949],
    ![-271779528, -40606811, 228159650, 384226690],
    ![-161129352, -62375647, 29031778, 494473221]]

private def center (s : Signing edges) (k : Fin 4) : ℤ :=
  midpoints (signIndex s) k * spread

private def boxMatrix (s : Signing edges) (m r : ℤ) : Matrix (Fin 4) (Fin 4) Ball :=
  Matrix.of fun i j => ⟨(if i = j then m else 0) - scale * entry parameters s i j,
    1 + if i = j then r else 0⟩

private def cofactorBox (s : Signing edges) (k j : Fin 4) : Ball :=
  bdet 4 ((boxMatrix s (center s k) spread).updateCol j
    (fun i => point (if i = 0 then scale else 0)))

private def endpointBox (s : Signing edges) (k : Fin 4) (b : Bool) : Ball :=
  bdet 4 (boxMatrix s (center s k + (if b then spread else -spread)) 0)

private def signB (b : Ball) : Bool := decide (0 < b.center)
private def proper (b : Ball) : Prop := b.radius < |b.center|
private instance (b : Ball) : Decidable (proper b) := inferInstanceAs (Decidable (_ < _))

private theorem sign_sound {b : Ball} {x : ℝ} (hb : proper b) (hx : encloses b x) :
    x ≠ 0 ∧ (0 < x ↔ signB b = true) := by
  simp only [proper, encloses] at *
  have hb' : (b.radius : ℝ) < |(b.center : ℝ)| := by exact_mod_cast hb
  rw [abs_le] at hx
  simp only [signB, decide_eq_true_eq, ← Int.cast_pos (R := ℝ)]
  rcases le_or_gt (b.center : ℝ) 0 with hc | hc
  · rw [abs_of_nonpos hc] at hb'
    exact ⟨by linarith [hx.2], by constructor <;> intro h <;> linarith [hx.2]⟩
  · rw [abs_of_pos hc] at hb'
    exact ⟨by linarith [hx.1], by constructor <;> intro h <;> linarith [hx.1]⟩

private def signPatterns : Fin 64 → Fin 4 → ℕ :=
  ![![0, 7, 14, 11],
    ![0, 7, 10, 3],
    ![0, 7, 14, 5],
    ![8, 15, 10, 1],
    ![0, 13, 8, 9],
    ![4, 13, 8, 1],
    ![2, 11, 10, 1],
    ![6, 11, 10, 1],
    ![0, 7, 2, 9],
    ![8, 15, 6, 13],
    ![8, 15, 2, 11],
    ![8, 15, 6, 3],
    ![14, 3, 2, 9],
    ![10, 3, 2, 9],
    ![12, 5, 0, 9],
    ![8, 5, 0, 1],
    ![0, 9, 12, 5],
    ![4, 9, 12, 13],
    ![2, 15, 14, 5],
    ![6, 15, 14, 5],
    ![4, 3, 14, 7],
    ![4, 3, 10, 15],
    ![12, 11, 14, 5],
    ![4, 3, 10, 1],
    ![14, 7, 6, 13],
    ![10, 7, 6, 13],
    ![12, 1, 4, 5],
    ![8, 1, 4, 13],
    ![12, 11, 2, 9],
    ![4, 3, 6, 13],
    ![12, 11, 2, 7],
    ![12, 11, 6, 15],
    ![0, 9, 8, 3],
    ![4, 9, 8, 3],
    ![2, 15, 10, 11],
    ![6, 15, 10, 3],
    ![2, 5, 12, 7],
    ![10, 13, 8, 3],
    ![2, 5, 12, 9],
    ![2, 5, 8, 1],
    ![14, 7, 2, 11],
    ![10, 7, 2, 3],
    ![12, 1, 0, 11],
    ![8, 1, 0, 11],
    ![10, 13, 0, 9],
    ![10, 13, 4, 1],
    ![2, 5, 0, 11],
    ![10, 13, 4, 15],
    ![14, 9, 12, 7],
    ![6, 1, 8, 3],
    ![6, 1, 12, 5],
    ![6, 1, 8, 13],
    ![0, 13, 12, 7],
    ![4, 13, 12, 7],
    ![2, 11, 14, 7],
    ![6, 11, 14, 15],
    ![14, 9, 0, 5],
    ![14, 9, 4, 13],
    ![14, 9, 0, 11],
    ![6, 1, 4, 15],
    ![14, 3, 6, 7],
    ![10, 3, 6, 15],
    ![12, 5, 4, 15],
    ![8, 5, 4, 15]]

private def tabSign (s : Signing edges) (k j : Fin 4) : Bool :=
  (signPatterns (signIndex s) k).testBit j.val

private def discreteSurplus (s : Signing edges) (k : Fin 4) : ℤ :=
  (((edges.attach.filter fun e =>
    (tabSign s k e.val.1 == tabSign s k e.val.2) ==
      s e).card : ℕ) : ℤ) - k.val

private def discreteCount (j : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Signing edges × Fin 4 =>
    discreteSurplus p.1 p.2 = j).card


private def fromBits (a b c d e f : Bool) : Signing edges := fun p =>
  if p.val = (0,1) then a else if p.val = (0,2) then b else if p.val = (0,3) then c
  else if p.val = (1,2) then d else if p.val = (1,3) then e else f

private theorem fromBits_eq (s : Signing edges) : fromBits
    (s ⟨(0,1), by decide⟩) (s ⟨(0,2), by decide⟩) (s ⟨(0,3), by decide⟩)
    (s ⟨(1,2), by decide⟩) (s ⟨(1,3), by decide⟩) (s ⟨(2,3), by decide⟩) = s := by
  funext e
  fin_cases e <;> simp only [fromBits] <;> split_ifs <;> first | rfl | contradiction | decide

private def validated (s : Signing edges) : Prop :=
  (∀ k, proper (endpointBox s k false) ∧ proper (endpointBox s k true) ∧
    signB (endpointBox s k false) ≠ signB (endpointBox s k true)) ∧
  (∀ k j, proper (cofactorBox s k j) ∧ signB (cofactorBox s k j) = tabSign s k j) ∧
  ∀ i j : Fin 4, i < j → center s i + spread < center s j - spread

private instance (s : Signing edges) : Decidable (validated s) := by
  unfold validated
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified0 : validated (fromBits false false false false false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified1 : validated (fromBits false false false false false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified2 : validated (fromBits false false false false true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified3 : validated (fromBits false false false false true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified4 : validated (fromBits false false false true false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified5 : validated (fromBits false false false true false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified6 : validated (fromBits false false false true true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified7 : validated (fromBits false false false true true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified8 : validated (fromBits false false true false false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified9 : validated (fromBits false false true false false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified10 : validated (fromBits false false true false true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified11 : validated (fromBits false false true false true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified12 : validated (fromBits false false true true false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified13 : validated (fromBits false false true true false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified14 : validated (fromBits false false true true true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified15 : validated (fromBits false false true true true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified16 : validated (fromBits false true false false false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified17 : validated (fromBits false true false false false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified18 : validated (fromBits false true false false true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified19 : validated (fromBits false true false false true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified20 : validated (fromBits false true false true false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified21 : validated (fromBits false true false true false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified22 : validated (fromBits false true false true true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified23 : validated (fromBits false true false true true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified24 : validated (fromBits false true true false false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified25 : validated (fromBits false true true false false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified26 : validated (fromBits false true true false true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified27 : validated (fromBits false true true false true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified28 : validated (fromBits false true true true false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified29 : validated (fromBits false true true true false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified30 : validated (fromBits false true true true true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified31 : validated (fromBits false true true true true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified32 : validated (fromBits true false false false false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified33 : validated (fromBits true false false false false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified34 : validated (fromBits true false false false true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified35 : validated (fromBits true false false false true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified36 : validated (fromBits true false false true false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified37 : validated (fromBits true false false true false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified38 : validated (fromBits true false false true true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified39 : validated (fromBits true false false true true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified40 : validated (fromBits true false true false false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified41 : validated (fromBits true false true false false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified42 : validated (fromBits true false true false true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified43 : validated (fromBits true false true false true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified44 : validated (fromBits true false true true false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified45 : validated (fromBits true false true true false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified46 : validated (fromBits true false true true true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified47 : validated (fromBits true false true true true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified48 : validated (fromBits true true false false false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified49 : validated (fromBits true true false false false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified50 : validated (fromBits true true false false true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified51 : validated (fromBits true true false false true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified52 : validated (fromBits true true false true false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified53 : validated (fromBits true true false true false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified54 : validated (fromBits true true false true true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified55 : validated (fromBits true true false true true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified56 : validated (fromBits true true true false false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified57 : validated (fromBits true true true false false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified58 : validated (fromBits true true true false true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified59 : validated (fromBits true true true false true true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified60 : validated (fromBits true true true true false false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified61 : validated (fromBits true true true true false true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified62 : validated (fromBits true true true true true false) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem verified63 : validated (fromBits true true true true true true) := by
  decide +kernel

private theorem validatedFromBits (a b c d e f : Bool) : validated (fromBits a b c d e f) :=
  match a, b, c, d, e, f with
  | false, false, false, false, false, false => verified0
  | false, false, false, false, false, true => verified1
  | false, false, false, false, true, false => verified2
  | false, false, false, false, true, true => verified3
  | false, false, false, true, false, false => verified4
  | false, false, false, true, false, true => verified5
  | false, false, false, true, true, false => verified6
  | false, false, false, true, true, true => verified7
  | false, false, true, false, false, false => verified8
  | false, false, true, false, false, true => verified9
  | false, false, true, false, true, false => verified10
  | false, false, true, false, true, true => verified11
  | false, false, true, true, false, false => verified12
  | false, false, true, true, false, true => verified13
  | false, false, true, true, true, false => verified14
  | false, false, true, true, true, true => verified15
  | false, true, false, false, false, false => verified16
  | false, true, false, false, false, true => verified17
  | false, true, false, false, true, false => verified18
  | false, true, false, false, true, true => verified19
  | false, true, false, true, false, false => verified20
  | false, true, false, true, false, true => verified21
  | false, true, false, true, true, false => verified22
  | false, true, false, true, true, true => verified23
  | false, true, true, false, false, false => verified24
  | false, true, true, false, false, true => verified25
  | false, true, true, false, true, false => verified26
  | false, true, true, false, true, true => verified27
  | false, true, true, true, false, false => verified28
  | false, true, true, true, false, true => verified29
  | false, true, true, true, true, false => verified30
  | false, true, true, true, true, true => verified31
  | true, false, false, false, false, false => verified32
  | true, false, false, false, false, true => verified33
  | true, false, false, false, true, false => verified34
  | true, false, false, false, true, true => verified35
  | true, false, false, true, false, false => verified36
  | true, false, false, true, false, true => verified37
  | true, false, false, true, true, false => verified38
  | true, false, false, true, true, true => verified39
  | true, false, true, false, false, false => verified40
  | true, false, true, false, false, true => verified41
  | true, false, true, false, true, false => verified42
  | true, false, true, false, true, true => verified43
  | true, false, true, true, false, false => verified44
  | true, false, true, true, false, true => verified45
  | true, false, true, true, true, false => verified46
  | true, false, true, true, true, true => verified47
  | true, true, false, false, false, false => verified48
  | true, true, false, false, false, true => verified49
  | true, true, false, false, true, false => verified50
  | true, true, false, false, true, true => verified51
  | true, true, false, true, false, false => verified52
  | true, true, false, true, false, true => verified53
  | true, true, false, true, true, false => verified54
  | true, true, false, true, true, true => verified55
  | true, true, true, false, false, false => verified56
  | true, true, true, false, false, true => verified57
  | true, true, true, false, true, false => verified58
  | true, true, true, false, true, true => verified59
  | true, true, true, true, false, false => verified60
  | true, true, true, true, false, true => verified61
  | true, true, true, true, true, false => verified62
  | true, true, true, true, true, true => verified63

private theorem validatedAll (s : Signing edges) : validated s := by
  rw [← fromBits_eq s]
  apply validatedFromBits

private theorem endpointSigns (s : Signing edges) (k : Fin 4) :
    proper (endpointBox s k false) ∧ proper (endpointBox s k true) ∧
      signB (endpointBox s k false) ≠ signB (endpointBox s k true) := (validatedAll s).1 k

private theorem cofactorsProper (s : Signing edges) (k j : Fin 4) :
    proper (cofactorBox s k j) ∧ signB (cofactorBox s k j) = tabSign s k j :=
  (validatedAll s).2.1 k j

private theorem separation (s : Signing edges) (i j : Fin 4) (h : i < j) :
    center s i + spread < center s j - spread := (validatedAll s).2.2 i j h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem distinctCounts : discreteCount 1 ≠ discreteCount 2 := by
  decide +kernel

private theorem entry_cast (s : Signing edges) (i j : Fin 4) :
    ((entry parameters s i j : ℤ) : ℝ) = entry realParameters s i j := by
  unfold entry
  split <;> try rfl
  split <;> try simp
  split <;> simp [realParameters]

private theorem entry_close {h : Params edges ℝ} (hh : near h)
    (s : Signing edges) (i j : Fin 4) :
    |entry h s i j - entry realParameters s i j| ≤ eps := by
  unfold entry
  split
  · exact (hh.1 i).le
  split
  · rename_i he
    split
    · rw [show -h.2 ⟨_,he⟩ - -realParameters.2 ⟨_,he⟩ =
        -(h.2 ⟨_,he⟩ - realParameters.2 ⟨_,he⟩) by ring, abs_neg]
      exact (hh.2 ⟨_,he⟩).le
    · exact (hh.2 ⟨_,he⟩).le
  · norm_num [eps]

private theorem box_sound {h : Params edges ℝ} (hh : near h)
    (s : Signing edges) {m r : ℤ} {x : ℝ}
    (hx : |(scale : ℝ) * x - (m : ℝ)| ≤ (r : ℝ)) (i j : Fin 4) :
    encloses (boxMatrix s m r i j) (((scale : ℝ) • characteristic h s x) i j) := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have he := mul_le_mul_of_nonneg_left (entry_close hh s i j) hs.le
  have hsε : (scale : ℝ) * eps = 1 := by norm_num [scale, eps]
  rw [hsε] at he
  have he' : |(scale : ℝ) * (entry h s i j - entry realParameters s i j)| ≤ 1 := by
    simpa only [abs_mul, abs_of_pos hs] using he
  simp only [boxMatrix, Matrix.of_apply, encloses, characteristic, Matrix.scalar_apply,
    Matrix.sub_apply, signedMatrix, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, entry_cast, Int.cast_one]
  by_cases hij : i = j
  · subst j
    simp only [if_true]
    rw [show (scale : ℝ) * (x - entry h s i i) - (↑m - (scale : ℝ) * entry realParameters s i i) =
      ((scale : ℝ) * x - ↑m) + (-((scale : ℝ) * (entry h s i i - entry realParameters s i i))) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; simpa only [add_comm] using add_le_add hx he')
  · simp only [if_neg hij, Int.cast_zero, zero_sub, add_zero]
    rw [show (scale : ℝ) * (-entry h s i j) - (-((scale : ℝ) * entry realParameters s i j)) =
      -((scale : ℝ) * (entry h s i j - entry realParameters s i j)) by ring, abs_neg]
    exact he'

private noncomputable def lower (s : Signing edges) (k : Fin 4) : ℝ :=
  ((center s k - spread : ℤ) : ℝ) / (scale : ℝ)
private noncomputable def upper (s : Signing edges) (k : Fin 4) : ℝ :=
  ((center s k + spread : ℤ) : ℝ) / (scale : ℝ)

private theorem eigenvalue_in_box {h : Params edges ℝ} (hh : near h)
    (s : Signing edges) (k : Fin 4) :
    ∃ x ∈ Icc (lower s k) (upper s k),
      (characteristic h s x).det = 0 := by
  let a := lower s k
  let b := upper s k
  let f := fun x => ((scale : ℝ) • characteristic h s x).det
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have leftBound : encloses (endpointBox s k false) (f a) := by
    apply bdet_sound
    intro i j
    apply box_sound hh
    simp only [Bool.false_eq_true, if_false, a, lower, sub_eq_add_neg, Int.cast_zero]
    rw [mul_comm, div_mul_cancel₀ _ hs.ne', add_neg_cancel, abs_zero]
  have rightBound : encloses (endpointBox s k true) (f b) := by
    apply bdet_sound
    intro i j
    apply box_sound hh
    simp only [if_true, b, upper, Int.cast_zero]
    rw [mul_comm, div_mul_cancel₀ _ hs.ne', sub_self, abs_zero]
  have hl := sign_sound (endpointSigns s k).1 leftBound
  have hr := sign_sound (endpointSigns s k).2.1 rightBound
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ hs.le
    push_cast
    have : 0 ≤ (spread : ℝ) := by norm_num [spread]
    linarith
  have hf : Continuous f := by
    have hc : Continuous (fun _ : ℝ => (scale : ℝ) ^ Fintype.card (Fin 4)) := continuous_const
    have hpoly := (signedMatrix h s).charpoly.continuous
    have hcont : Continuous (fun x : ℝ => (scale : ℝ) ^ Fintype.card (Fin 4) *
        (signedMatrix h s).charpoly.eval x) := hc.mul hpoly
    simpa only [f, Matrix.det_smul, Matrix.eval_charpoly, characteristic] using hcont
  suffices ∃ x ∈ Icc a b, f x = 0 by
    obtain ⟨x, hx, hz⟩ := this
    exact ⟨x, hx, (mul_eq_zero.mp (by simpa [f, Matrix.det_smul] using hz)).resolve_left (pow_ne_zero 4 hs.ne')⟩
  cases hsa : signB (endpointBox s k false) <;> cases hsb : signB (endpointBox s k true)
  · exact False.elim ((endpointSigns s k).2.2 (hsa.trans hsb.symm))
  · have ha : f a ≤ 0 := le_of_not_gt (by simpa [hsa] using hl.2)
    have hb : 0 ≤ f b := (hr.2.mpr hsb).le
    exact intermediate_value_Icc hab hf.continuousOn ⟨ha,hb⟩
  · have ha : 0 ≤ f a := (hl.2.mpr hsa).le
    have hb : f b ≤ 0 := le_of_not_gt (by simpa [hsb] using hr.2)
    exact intermediate_value_Icc' hab hf.continuousOn ⟨hb,ha⟩
  · exact False.elim ((endpointSigns s k).2.2 (hsa.trans hsb.symm))

private theorem unique_ordered_roots (A : Matrix (Fin 4) (Fin 4) ℝ)
    {x y : Fin 4 → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hxr : ∀ i, A.charpoly.IsRoot (x i)) (hyr : ∀ i, A.charpoly.IsRoot (y i)) :
    x = y := by
  classical
  let roots := A.charpoly.roots.toFinset
  have cardR : roots.card ≤ 4 := calc
    _ ≤ A.charpoly.roots.card := Multiset.toFinset_card_le _
    _ ≤ A.charpoly.natDegree := A.charpoly.card_roots'
    _ = 4 := by simp
  have hr (z : Fin 4 → ℝ) (hz : StrictMono z) (hzr : ∀ i, A.charpoly.IsRoot (z i)) :
      Finset.univ.image z = roots := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr (hzr i))
    · rw [Finset.card_image_of_injective _ hz.injective]
      simpa using cardR
  apply (hx.range_inj hy).mp
  have he := congrArg (fun s : Finset ℝ => (s : Set ℝ)) ((hr x hx hxr).trans (hr y hy hyr).symm)
  simpa using he

private theorem roots_in_boxes {h : Params edges ℝ} (hh : near h)
    {r : Signing edges → Fin 4 → ℝ} (hr : Spectrum (n := 3) h r)
    (s : Signing edges) (k : Fin 4) :
    r s k ∈ Icc (lower s k) (upper s k) := by
  choose x hx hxroot using eigenvalue_in_box hh s
  have hmono : StrictMono x := by
    intro i j hij
    have hhij : upper s i < lower s j := by
      apply div_lt_div_of_pos_right _ (by norm_num [scale])
      exact_mod_cast separation s i j hij
    exact (hx i).2.trans_lt (hhij.trans_le (hx j).1)
  have heq : r s = x := by
    apply unique_ordered_roots (signedMatrix h s) (hr s).1 hmono
    · intro i
      simpa [Polynomial.IsRoot, Matrix.eval_charpoly, characteristic] using ((hr s).2 i).1
    · intro i
      simpa [Polynomial.IsRoot, Matrix.eval_charpoly, characteristic] using hxroot i
  rw [heq]
  exact hx k

private theorem cofactor_sign {h : Params edges ℝ} (hh : near h)
    (s : Signing edges) (k j : Fin 4) {x : ℝ}
    (hx : x ∈ Icc (lower s k) (upper s k)) :
    let v := cofactorVector (characteristic h s x) j
    v ≠ 0 ∧ (0 < v ↔ tabSign s k j = true) := by
  dsimp only
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hb : |(scale : ℝ) * x - (center s k : ℝ)| ≤ (spread : ℝ) := by
    have hl := (div_le_iff₀ hs).mp hx.1
    have hu := (le_div_iff₀ hs).mp hx.2
    push_cast at hl hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hv : encloses (cofactorBox s k j)
      (((scale : ℝ) • (characteristic h s x).updateCol j (Pi.single 0 1)).det) := by
    apply bdet_sound
    intro a b
    simp only [Matrix.smul_apply, Matrix.updateCol_apply]
    split
    · by_cases ha : a = 0 <;> simpa [ha, Pi.single_apply] using
        point_sound (if a = 0 then scale else 0)
    · exact box_sound hh s hb a b
  have hv' := sign_sound (cofactorsProper s k j).1 hv
  rw [(cofactorsProper s k j).2] at hv'
  rw [cofactorVector, Matrix.cramer_apply]
  rw [Matrix.det_smul] at hv'
  have hpow : 0 < (scale : ℝ) ^ 4 := pow_pos hs _
  exact ⟨fun h => hv'.1 (by simp [h]), (mul_pos_iff_of_pos_left hpow).symm.trans hv'.2⟩

private theorem surplus_agrees {h : Params edges ℝ} (hh : near h) (hd : h ∈ domain edges)
    {r : Signing edges → Fin 4 → ℝ} (hr : Spectrum (n := 3) h r)
    (s : Signing edges) (k : Fin 4) :
    surplus (n := 3) h s k (r s k) = discreteSurplus s k := by
  unfold surplus discreteSurplus
  apply congrArg (fun c : ℕ => (c : ℤ) - k.val)
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, Finset.mem_attach, true_and]
  have he : e.val.1 < e.val.2 := by
    have hm := e.property
    fin_cases e <;> decide
  have hn := hd e
  have hw : entry h s e.val.1 e.val.2 = if s e then -h.2 e else h.2 e := by
    simp [entry, ne_of_lt he, min_eq_left he.le, max_eq_right he.le, e.property]
  rw [hw]
  let vi := cofactorVector (characteristic h s (r s k)) e.val.1
  let vj := cofactorVector (characteristic h s (r s k)) e.val.2
  let bi := tabSign s k e.val.1
  let bj := tabSign s k e.val.2
  have hi : vi ≠ 0 ∧ (0 < vi ↔ bi = true) := cofactor_sign hh s k e.val.1 (roots_in_boxes hh hr s k)
  have hj : vj ≠ 0 ∧ (0 < vj ↔ bj = true) := cofactor_sign hh s k e.val.2 (roots_in_boxes hh hr s k)
  change 0 < vi * (if s e then -h.2 e else h.2 e) * vj ↔ ((bi == bj) == s e) = true
  cases hb : s e <;> cases hbi : bi <;> cases hbj : bj <;>
    simp only [hb, hbi, hbj, Bool.false_eq_true, if_true, if_false, beq_self_eq_true] at * <;>
    simp_all [mul_pos_iff, mul_neg_iff, lt_of_le_of_ne] <;> (try constructor) <;> linarith

private theorem near_open : IsOpen {h : Params edges ℝ | near h} := by
  have h₁ (i : Fin 4) : IsOpen {h : Params edges ℝ |
      |h.1 i - realParameters.1 i| < (eps : ℝ)} := isOpen_lt (by fun_prop) continuous_const
  have h₂ (e : edges) : IsOpen {h : Params edges ℝ |
      |h.2 e - realParameters.2 e| < (eps : ℝ)} := isOpen_lt (by fun_prop) continuous_const
  simpa only [Set.ofPred_and, near, Set.ofPred_forall] using
    (isOpen_iInter_of_finite h₁).inter (isOpen_iInter_of_finite h₂)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem noGenericSymmetry : ¬ Conjecture := by
  rintro ⟨Good, hGood, -, -⟩
  have hg : graph edges = ⊤ := by
    ext i j
    simp only [graph, SimpleGraph.top_adj]
    fin_cases i <;> fin_cases j <;> decide
  have hOrder (e : Fin 4 × Fin 4) (he : e ∈ edges) : e.1 < e.2 := by
    obtain ⟨i,j⟩ := e
    fin_cases i <;> fin_cases j <;> revert he <;> decide
  obtain ⟨hsub, -, hdense, -, hsymm⟩ := hGood 3 edges hOrder (hg ▸ SimpleGraph.connected_top)
  have hpDom : realParameters ∈ domain edges := by
    intro e
    change ((parameters.2 e : ℤ) : ℝ) < 0
    exact_mod_cast (show parameters.2 e < 0 by fin_cases e <;> decide)
  have hpNear : near realParameters := by
    constructor <;> intro v <;> norm_num [eps]
  obtain ⟨h, hh, hG⟩ := mem_closure_iff.mp (hdense hpDom) _ near_open hpNear
  obtain ⟨roots, hspec, hsym⟩ := hsymm h hG
  have hc (j : ℤ) : counts h roots j = discreteCount j := by
    unfold counts discreteCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro p _
    rw [surplus_agrees hh (hsub hG) hspec]
  have hs := hsym 1
  change counts h roots 1 = counts h roots 2 at hs
  exact distinctCounts ((hc 1).symm.trans (hs.trans (hc 2)))

end OMA.S_arxiv_2212_00830

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_00830.main) :=
  OMA.S_arxiv_2212_00830.noGenericSymmetry
