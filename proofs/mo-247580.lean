import OMAStatements.S_mo_247580
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Abel

open Matrix
open OMA.S_mo_247580

private abbrev q0 := ZMod 72
private abbrev Color := Fin 16
private abbrev Mat := Matrix q0 q0 ℝ

private def color (d : q0) : Color :=
  let u := d.val % 8
  let v := d.val % 9
  let vLevel := if v = 0 then 0 else if v % 3 = 0 then 1 else 2
  if u = 0 then
    if vLevel = 0 then 0 else if vLevel = 1 then 1 else 2
  else if u = 4 then
    if vLevel = 0 then 3 else if vLevel = 1 then 4 else 5
  else if vLevel = 0 then
    if u % 2 = 0 then 6 else 11
  else
    let up := if u % 2 = 0 then decide (u = 2) else decide (u % 4 = 1)
    let vp := if vLevel = 1 then decide (v = 3) else decide (v % 3 = 1)
    if u % 2 = 0 then
      if vLevel = 1 then (if up = vp then 7 else 8) else (if up = vp then 9 else 10)
    else
      if vLevel = 1 then (if up = vp then 12 else 13) else (if up = vp then 14 else 15)

private def q4 (c : Color) : q0 :=
  (#[0, 24, 8, 36, 12, 4, 18, 6, 30, 10, 2, 9, 15, 3, 1, 5] : Array q0)[c.val]!

private def swap (c : Color) : Color :=
  if c = 14 then 15 else if c = 15 then 14 else c

private theorem qJ : ∀ c, color (q4 c) = c := by decide

private theorem z0 : ∀ d, color d = 0 ↔ d = 0 := by decide

private theorem qW : ∀ d, color (-d) = color d := by decide

private theorem qy : ∀ c, swap (swap c) = c := by decide

private theorem z1 : ∀ c, swap c = 0 ↔ c = 0 := by decide

private def qO : List q0 := List.finRange 72

private theorem qB : qO.Nodup := List.nodup_finRange 72

private theorem qq : qO.toFinset = (Finset.univ : Finset q0) :=
  List.toFinset_finRange 72

private def qX (d : q0) : List (Color × Color) :=
  qO.map fun t => (color t, color (d - t))

private def qe (i : Fin 12) : ℕ :=
  (#[1, 11, 13, 23, 25, 35, 37, 47, 49, 59, 61, 71] : Array ℕ)[i.val]!

private theorem qN : ∀ i, (qe i).Coprime 72 := by decide

set_option maxRecDepth 4000 in
private theorem qw : ∀ (i : Fin 12) (d : q0),
    color ((qe i : q0) * d) = color d := by decide +kernel

private theorem qF : ∀ d : q0,
    ∃ i : Fin 12, (qe i : q0) * d = q4 (color d) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem qK : ∀ c : Color,
    ((qX (q4 c)).map (Prod.map swap swap)).Perm
      (qX (q4 (swap c))) := by decide +kernel

private def q3 (f : Color → ℝ) : Mat :=
  Matrix.of fun u v => f (color (v - u))

private def qY (A : Mat) (c : Color) : ℝ := A 0 (q4 c)

private theorem qT (f : Color → ℝ) (c : Color) :
    qY (q3 f) c = f c := by
  simp [qY, q3, qJ]

private noncomputable def q5 (f g : Color → ℝ) (d : q0) : ℝ :=
  ((qX d).map fun c => f c.1 * g c.2).sum

private theorem qb (f g : Color → ℝ) (d : q0) :
    (∑ t : q0, f (color t) * g (color (d - t))) = q5 f g d := by
  rw [← qq, List.sum_toFinset _ qB]
  unfold q5 qX
  rw [List.map_map]
  rfl

private theorem q8 (f g : Color → ℝ) (d : q0) :
    q5 f g (q4 (color d)) = q5 f g d := by
  obtain ⟨i, hi⟩ := qF d
  rw [← hi, ← qb, ← qb]
  symm
  let unit := ZMod.unitOfCoprime (qe i) (qN i)
  refine Fintype.sum_equiv (Units.mulLeft unit) _ _ fun t => ?_
  change f (color t) * g (color (d - t)) =
    f (color ((qe i : q0) * t)) *
      g (color ((qe i : q0) * d - (qe i : q0) * t))
  rw [← mul_sub, qw, qw]

private theorem qr (f g : Color → ℝ) (u v : q0) :
    (q3 f * q3 g) u v = q5 f g (v - u) := by
  rw [Matrix.mul_apply]
  change (∑ t : q0, f (color (t - u)) * g (color (v - t))) = _
  calc
    _ = ∑ t : q0, f (color t) * g (color ((v - u) - t)) := by
      refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun t => ?_
      change f (color (t - u)) * g (color (v - t)) =
        f (color (t + -u)) * g (color (v - u - (t + -u)))
      rw [← sub_eq_add_neg]
      rw [show v - u - (t - u) = v - t by abel]
    _ = _ := qb f g (v - u)

private theorem qG (f g : Color → ℝ) :
    q3 (fun c => q5 f g (q4 c)) =
      q3 f * q3 g := by
  ext u v
  rw [qr]
  exact q8 f g (v - u)

private def qi (x : ℝ) (c : Color) : ℝ := if c = 0 then x else 0

private theorem qu (x : ℝ) :
    q3 (qi x) = algebraMap ℝ Mat x := by
  ext u v
  rw [Matrix.algebraMap_matrix_apply]
  change (if color (v - u) = 0 then x else 0) = if u = v then x else 0
  simp only [z0, sub_eq_zero, eq_comm]

private noncomputable def q6 : Subalgebra ℝ Mat where
  carrier := Set.range q3
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨_, qG f g⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨fun c => f c + g c, rfl⟩
  zero_mem' := ⟨fun _ => 0, rfl⟩
  one_mem' := ⟨qi 1, by simp [qu]⟩
  algebraMap_mem' := fun x => ⟨qi x, qu x⟩

private theorem qa : SymmetricScheme q6 := by
  refine ⟨⟨fun _ => 1, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    ext u v
    change f (color (u - v)) = f (color (v - u))
    rw [← neg_sub v u, qW]
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    exact ⟨fun c => f c * g c, rfl⟩

private def q2 (A : Mat) : Mat :=
  q3 fun c => qY A (swap c)

private theorem q7 (f : Color → ℝ) :
    q2 (q3 f) = q3 (f ∘ swap) := by
  simp only [q2, qT, Function.comp_def]

private theorem qI (A : Mat) (hA : A ∈ q6) : q2 (q2 A) = A := by
  obtain ⟨f, rfl⟩ := hA
  simp only [q7, Function.comp_def, qy]

private theorem qQ (A B : Mat) :
    q2 (A + B) = q2 A + q2 B := rfl

private theorem qk (x : ℝ) :
    q2 (algebraMap ℝ Mat x) = algebraMap ℝ Mat x := by
  rw [← qu, q7]
  congr 1
  funext c
  simp [qi, z1]

private theorem qs {A B : Mat} (hA : A ∈ q6) (hB : B ∈ q6) :
    q2 (A * B) = q2 A * q2 B := by
  obtain ⟨f, rfl⟩ := hA
  obtain ⟨g, rfl⟩ := hB
  rw [← qG, q7, q7, q7]
  ext u v
  rw [qr]
  change q5 f g (q4 (swap (color (v - u)))) =
    q5 (f ∘ swap) (g ∘ swap) (v - u)
  rw [← q8 (f ∘ swap) (g ∘ swap) (v - u)]
  symm
  simpa only [q5, List.map_map, Prod.map_fst, Prod.map_snd, Function.comp_def] using
    (((qK (color (v - u))).map fun c => f c.1 * g c.2).sum_eq)

private theorem qt (A B : Mat) :
    q2 (Matrix.hadamard A B) = Matrix.hadamard (q2 A) (q2 B) := rfl

private theorem qV :
    q2 (Matrix.of (fun _ _ => (1 : ℝ)) : Mat) = Matrix.of (fun _ _ => (1 : ℝ)) := rfl

private def qv (b : Bool) (c : Color) : Bool :=
  let c := if b then swap c else c
  decide (c = 7 ∨ c = 9 ∨ c = 12 ∨ c = 14)

private def edge (b : Bool) (d : q0) : Bool := qv b (color d)

private def q9 (b : Bool) : Set q0 := {d | edge b d}

private theorem ql : ∀ b, (0 : q0) ∉ q9 b := by
  change ∀ b, ¬ (edge b 0 = true)
  decide

private theorem qp (b : Bool) (d : q0) :
    d ∈ q9 b ↔ -d ∈ q9 b := by
  change edge b d = true ↔ edge b (-d) = true
  simp [edge, qW]

private def graph (b : Bool) : SimpleGraph q0 :=
  circulant (q9 b) (ql b) (qp b)

private noncomputable def qx (b : Bool) (c : Color) : ℝ :=
  if qv b c then 1 else 0

private theorem qh (b : Bool) :
    adjacency (graph b) = q3 (qx b) := by
  classical
  ext u v
  simp only [adjacency, SimpleGraph.adjMatrix_apply]
  change (if (graph b).Adj u v then (1 : ℝ) else 0) =
    if qv b (color (v - u)) then 1 else 0
  by_cases h : (graph b).Adj u v
  · rw [if_pos h, if_pos (show qv b (color (v - u)) = true from h)]
  · rw [if_neg h, if_neg (show ¬ qv b (color (v - u)) = true from h)]

private theorem qo (b : Bool) :
    q2 (adjacency (graph b)) = adjacency (graph (!b)) := by
  rw [qh, qh, q7]
  congr 1
  funext c
  cases b <;> simp [qx, qv, qy]

private noncomputable def qE (D : Subalgebra ℝ Mat) : Subalgebra ℝ Mat where
  carrier := {A | A ∈ q6 ∧ q2 A ∈ D}
  add_mem' := by
    rintro A B ⟨hA, hTA⟩ ⟨hB, hTB⟩
    exact ⟨q6.add_mem hA hB, qQ A B ▸ D.add_mem hTA hTB⟩
  mul_mem' := by
    rintro A B ⟨hA, hTA⟩ ⟨hB, hTB⟩
    exact ⟨q6.mul_mem hA hB, qs hA hB ▸ D.mul_mem hTA hTB⟩
  zero_mem' := ⟨q6.zero_mem, D.zero_mem⟩
  one_mem' := by
    refine ⟨q6.one_mem, ?_⟩
    simpa using (qk 1).symm ▸ D.algebraMap_mem 1
  algebraMap_mem' := by
    intro x
    refine ⟨q6.algebraMap_mem x, ?_⟩
    rw [qk]
    exact D.algebraMap_mem x

private theorem qM {D : Subalgebra ℝ Mat} (hD : SymmetricScheme D) :
    SymmetricScheme (qE D) := by
  refine ⟨⟨qa.1, qV ▸ hD.1⟩, ?_, ?_⟩
  · rintro A ⟨hA, _⟩
    exact qa.2.1 A hA
  · rintro A ⟨hA, hTA⟩ B ⟨hB, hTB⟩
    exact ⟨qa.2.2 A hA B hB, qt A B ▸ hD.2.2 _ hTA _ hTB⟩

private theorem qf (b : Bool) : minimalScheme (adjacency (graph b)) ≤ q6 :=
  sInf_le ⟨qa, ⟨_, (qh b).symm⟩⟩

private theorem qc (b : Bool) :
    SymmetricScheme (minimalScheme (adjacency (graph b))) := by
  refine ⟨Algebra.mem_sInf.mpr fun _ h => h.1.1, ?_, ?_⟩
  · exact fun A hA => qa.2.1 A (qf b hA)
  · intro A hA B hB
    exact Algebra.mem_sInf.mpr fun D hD =>
      hD.1.2.2 A (Algebra.mem_sInf.mp hA D hD) B (Algebra.mem_sInf.mp hB D hD)

private theorem qz (b : Bool) {A : Mat}
    (hA : A ∈ minimalScheme (adjacency (graph b))) :
    q2 A ∈ minimalScheme (adjacency (graph (!b))) := by
  let D := minimalScheme (adjacency (graph (!b)))
  have h : A ∈ qE D :=
    Algebra.mem_sInf.mp hA _ ⟨qM (qc (!b)),
      ⟨qf b (markedAdjacency (adjacency (graph b))).property,
        (qo b).symm ▸ (markedAdjacency (adjacency (graph (!b)))).property⟩⟩
  exact h.2

private noncomputable def qS :
    minimalScheme (adjacency (graph false)) ≃ₐ[ℝ] minimalScheme (adjacency (graph true)) where
  toFun A := ⟨q2 A.val, qz false A.property⟩
  invFun A := ⟨q2 A.val, qz true A.property⟩
  left_inv A := Subtype.ext (qI A.val (qf false A.property))
  right_inv A := Subtype.ext (qI A.val (qf true A.property))
  map_mul' A B := Subtype.ext (qs (qf false A.property)
    (qf false B.property))
  map_add' A B := Subtype.ext (qQ A.val B.val)
  commutes' x := Subtype.ext (qk x)

private def qn (left right : q0 → Bool) (d : q0) : ℕ :=
  qO.countP (fun t => left t && right (d - t))

private theorem qZ (f : q0 → Bool) (items : List q0) :
    items.countP f = (items.map fun t => if f t then (1 : ℕ) else 0).sum := by
  induction items with
  | nil => rfl
  | cons a tail ih =>
    cases h : f a <;> simp [h, ← ih, Nat.add_comm]

private theorem qR (left right : q0 → Bool) (d : q0) :
    qn left right d = ∑ t : q0, if left t && right (d - t) then 1 else 0 := by
  rw [← qq, List.sum_toFinset _ qB]
  exact qZ _ _

private def q1 (b : Bool) (d : q0) : ℕ :=
  let counts : Array ℕ :=
    if b then #[
      24, 6, 10, 6, 9, 8, 2, 8, 6, 8, 10, 6,
      13, 6, 10, 8, 6, 8, 0, 8, 9, 8, 10, 6,
      18, 6, 10, 8, 9, 8, 2, 8, 6, 6, 10, 6,
      16, 6, 10, 6, 6, 8, 2, 8, 9, 8, 10, 6,
      18, 6, 10, 8, 9, 8, 0, 8, 6, 8, 10, 6,
      13, 6, 10, 8, 6, 8, 2, 8, 9, 6, 10, 6]
    else #[
      24, 8, 10, 6, 9, 6, 2, 6, 6, 8, 10, 8,
      13, 8, 10, 8, 6, 6, 0, 6, 9, 8, 10, 8,
      18, 8, 10, 8, 9, 6, 2, 6, 6, 6, 10, 8,
      16, 8, 10, 6, 6, 6, 2, 6, 9, 8, 10, 8,
      18, 8, 10, 8, 9, 6, 0, 6, 6, 8, 10, 8,
      13, 8, 10, 8, 6, 6, 2, 6, 9, 6, 10, 8]
  counts[d.val]!

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem qU : ∀ (b : Bool) (d : q0),
    q1 b d = qn (edge b) (edge b) d := by decide +kernel

private def qj (b : Bool) (n : ℕ) (d : q0) : Bool :=
  (!edge b d) && decide (q1 b d = n)

private def mixed (b : Bool) (d : q0) : ℕ :=
  qn (qj b 0) (qj b 10) d

private def qg (b : Bool) (d : q0) : Bool :=
  (!edge b d) && decide (q1 b d = 18 ∨ q1 b d = 24 ∨
    (q1 b d = 6 ∧ mixed b d = 1))

private def qd (b : Bool) (d : q0) : Bool :=
  (!edge b d) && decide (q1 b d = 0 ∨ q1 b d = 8 ∨
    q1 b d = 16 ∨ q1 b d = 24)

private def first : q0 →+* ZMod 8 := ZMod.castHom (by decide) _
private def second : q0 →+* ZMod 9 := ZMod.castHom (by decide) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem qL : ∀ (b : Bool) (d : q0),
    qg b d = true ↔ first d = 0 := by decide +kernel

private theorem qC : ∀ (b : Bool) (d : q0),
    qd b d = true ↔ second d = 0 := by decide

private theorem qA {x y : q0}
    (h₁ : first x = first y) (h₂ : second x = second y) : x = y :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 8 9)).injective (Prod.ext h₁ h₂)

private theorem qP (left right : q0 → Bool) (u v : q0) :
    (∑ z : q0, if left (z - u) && right (v - z) then 1 else 0) =
      qn left right (v - u) := by
  rw [qR]
  refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun t => ?_
  change (if left (t - u) && right (v - t) then (1 : ℕ) else 0) =
    if left (t + -u) && right ((v - u) - (t + -u)) then 1 else 0
  rw [← sub_eq_add_neg]
  rw [show v - u - (t - u) = v - t by abel]

private theorem qm (g : Equiv.Perm q0) {left right left' right' : q0 → Bool}
    (hL : ∀ x y, left' (g y - g x) = left (y - x))
    (hR : ∀ x y, right' (g y - g x) = right (y - x)) (x y : q0) :
    qn left' right' (g y - g x) = qn left right (y - x) := by
  rw [← qP left' right', ← qP left right]
  symm
  exact Fintype.sum_equiv g _ _ fun t => by rw [hL x t, hR t y]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem qD :
    ∀ (a : q0), (second a = 0 ∧ q1 true a = 0) →
    ∀ (b : q0), (second b = 0 ∧ q1 true b = 8) →
    ∀ (c : q0), (first c = 0 ∧ q1 true c = 18) →
    ∀ (d : q0), (first d = 0 ∧ q1 true d = 6) →
      ¬ (edge true (a+c) = true ∧ edge true (a+d) = true ∧
        edge true (b+c) = true ∧ edge true (b+d) = true) := by decide +kernel

private theorem qH : ¬ Nonempty (graph false ≃g graph true) := by
  rintro ⟨g⟩
  have he (x y : q0) : edge true (g y - g x) = edge false (y - x) := by
    have h : (edge true (g y - g x) = true) ↔ (edge false (y - x) = true) := g.map_adj_iff
    cases hx : edge true (g y - g x) <;> cases hy : edge false (y - x) <;> simp_all
  have hc (x y : q0) : q1 true (g y - g x) = q1 false (y - x) := by
    simp only [qU]
    exact qm g.toEquiv he he x y
  have hn (n : ℕ) (x y : q0) :
      qj true n (g y - g x) = qj false n (y - x) := by
    simp only [qj, he, hc]
  have hm (x y : q0) : mixed true (g y - g x) = mixed false (y - x) :=
    qm g.toEquiv (hn 0) (hn 10) x y
  have hf (x y : q0) : first (g y) = first (g x) ↔ first y = first x := by
    have h : qg true (g y - g x) = qg false (y - x) := by
      simp only [qg, he, hc, hm]
    simpa only [map_sub, sub_eq_zero] using
      (qL true (g y - g x)).symm.trans
        ((congrArg (· = true) h).to_iff.trans (qL false (y - x)))
  have hs (x y : q0) : second (g y) = second (g x) ↔ second y = second x := by
    have h : qd true (g y - g x) = qd false (y - x) := by
      simp only [qd, he, hc]
    simpa only [map_sub, sub_eq_zero] using
      (qC true (g y - g x)).symm.trans
        ((congrArg (· = true) h).to_iff.trans (qC false (y - x)))
  have rectangle (a b : q0) (ha : second a = 0) (hb : first b = 0) :
      g (a + b) - g 0 = (g a - g 0) + (g b - g 0) := by
    have hfa : first (g (a + b)) = first (g a) := (hf a (a + b)).mpr (by simp [hb])
    have hfb : first (g b) = first (g 0) := (hf 0 b).mpr (by simp [hb])
    have hsb : second (g (a + b)) = second (g b) := (hs b (a + b)).mpr (by simp [ha])
    have hsa : second (g a) = second (g 0) := (hs 0 a).mpr (by simp [ha])
    apply qA
    · simp only [map_sub, map_add, hfa, hfb, sub_self, add_zero]
    · simp only [map_sub, map_add, hsb, hsa, sub_self, zero_add]
  let a : q0 := g 18 - g 0
  let b : q0 := g 9 - g 0
  let c : q0 := g 48 - g 0
  let d : q0 := g 64 - g 0
  have ha : second a = 0 ∧ q1 true a = 0 := by
    refine ⟨map_sub second _ _ ▸ sub_eq_zero.mpr ((hs 0 18).mpr (by decide)), ?_⟩
    exact (hc 0 18).trans (by decide)
  have hb : second b = 0 ∧ q1 true b = 8 := by
    refine ⟨map_sub second _ _ ▸ sub_eq_zero.mpr ((hs 0 9).mpr (by decide)), ?_⟩
    exact (hc 0 9).trans (by decide)
  have hcc : first c = 0 ∧ q1 true c = 18 := by
    refine ⟨map_sub first _ _ ▸ sub_eq_zero.mpr ((hf 0 48).mpr (by decide)), ?_⟩
    exact (hc 0 48).trans (by decide)
  have hd : first d = 0 ∧ q1 true d = 6 := by
    refine ⟨map_sub first _ _ ▸ sub_eq_zero.mpr ((hf 0 64).mpr (by decide)), ?_⟩
    exact (hc 0 64).trans (by decide)
  have corner (u v : q0) (hu : second u = 0) (hv : first v = 0)
      (h : edge false (u + v) = true) : edge true ((g u - g 0) + (g v - g 0)) = true := by
    simpa only [rectangle u v hu hv, sub_zero, h] using he 0 (u + v)
  exact qD a ha b hb c hcc d hd
    ⟨corner 18 48 (by decide) (by decide) (by decide),
      corner 18 64 (by decide) (by decide) (by decide),
      corner 9 48 (by decide) (by decide) (by decide),
      corner 9 64 (by decide) (by decide) (by decide)⟩

theorem OMA.solution : type_of% @OMA.S_mo_247580.main := by
  refine ⟨72, inferInstance, q9 false, q9 true,
    ql false, ql true, qp false, qp true,
    qc false, qc true, ⟨qS, ?_, ?_⟩, qH⟩
  · constructor
    · intro A B _
      exact qt A.val B.val
    · intro A _
      change q2 ((A.val)ᵀ) = (q2 A.val)ᵀ
      rw [(qc false).2.1 _ A.property]
      exact ((qc true).2.1 _ (qS A).property).symm
  · exact Subtype.ext (qo false)
