import OMAStatements.S_mo_473013
import Mathlib

-- Problem: Hexagon tiling and affine Weyl group $\widetilde{A}_2$
-- Upstream: formal-conjectures statements/mo-473013.lean:0 (declaration OMA.S_mo_473013.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- uses note #1026178 (separation criterion for straight galleries)

/-! Decision procedure: an element is realized iff some gallery of length at most
2(|i|+|j|) (with (i,j) the target room) has the right reflection product and the
integer vectors from left to right endpoints of its crossed sides lie in one open
half-plane (one-variable Fourier-Motzkin test). -/

namespace HexSol
open Hex473013

/-! ## Basic data -/

def opp : Dir → Dir
  | .e => .w | .ne => .sw | .nw => .se | .w => .e | .sw => .ne | .se => .nw

/-- Endpoint offsets (coordinates scaled by six) of the side of a room in direction `d`:
the endpoint on the left of a traveller leaving through that side. -/
def leftOff : Dir → Grid
  | .e => (2, 2) | .ne => (-2, 4) | .nw => (-4, 2) | .w => (-2, -2) | .sw => (2, -4) | .se => (4, -2)

/-- The endpoint on the right of a traveller leaving through side `d`. -/
def rightOff : Dir → Grid
  | .e => (4, -2) | .ne => (2, 2) | .nw => (-2, 4) | .w => (-4, 2) | .sw => (-2, -2) | .se => (2, -4)

def vtx (c o : Grid) : Grid := (6 * c.1 + o.1, 6 * c.2 + o.2)

/-- Left and right endpoints of the successive sides crossed by a gallery. -/
def gates : Grid → List Dir → List (Grid × Grid)
  | _, [] => []
  | c, d :: ds => (vtx c (leftOff d), vtx c (rightOff d)) :: gates (next c d) ds

def endCell : Grid → List Dir → Grid
  | c, [] => c
  | c, d :: ds => endCell (next c d) ds

def toP (a : Grid) : Point := ((a.1 : ℝ), (a.2 : ℝ))

def dotP (v w : Point) : ℝ := v.1 * w.1 + v.2 * w.2

/-- Rate of change of `level c d` along the displacement `w`. -/
def rate (d : Dir) (w : Point) : ℝ :=
  (2 * ((step d).1 : ℝ) + (step d).2) * w.1 + (((step d).1 : ℝ) + 2 * (step d).2) * w.2

/-- Real strict separation of all left endpoints from all right endpoints. -/
def SepReal (G : List (Grid × Grid)) : Prop :=
  ∃ v : Point, ∀ a ∈ G, ∀ b ∈ G,
    0 < v.1 * (((b.2.1 : ℤ) : ℝ) - ((a.1.1 : ℤ) : ℝ)) + v.2 * (((b.2.2 : ℤ) : ℝ) - ((a.1.2 : ℤ) : ℝ))

/-- Separation of every gate by the line `dotP v · = γ`: left endpoint below, right above. -/
def SepAt (v : Point) (γ : ℝ) (G : List (Grid × Grid)) : Prop :=
  ∀ a ∈ G, dotP v (toP a.1) < γ ∧ γ < dotP v (toP a.2)

/-- Direction of travel along the line `dotP v · = γ`. -/
def lineDir (v : Point) : Point := (-v.2, v.1)

/-! ## The integer test -/

def diffs (G : List (Grid × Grid)) : List Grid :=
  G.flatMap fun a => G.map fun b => (b.2.1 - a.1.1, b.2.2 - a.1.2)

/-- Is there a real `t` with `k * r.1 + t * r.2 > 0` for every row `r`? (Fourier–Motzkin.) -/
def chart (k : ℤ) (D : List Grid) : Bool :=
  D.all (fun r => !(decide (r.2 = 0)) || decide (0 < k * r.1)) &&
  D.all (fun P => D.all fun N =>
    !(decide (0 < P.2)) || !(decide (N.2 < 0)) || decide (k * P.1 * N.2 < k * N.1 * P.2))

/-- Do all rows lie in one open half-plane through the origin? -/
def halfplane (D : List Grid) : Bool := chart 1 D || chart (-1) D || chart 0 D

def allDirs : List Dir := [.e, .ne, .nw, .w, .sw, .se]

/-- All words of length at most `n`. -/
def words : ℕ → List (List Dir)
  | 0 => [[]]
  | n + 1 => [] :: (words n).flatMap (fun w => allDirs.map (fun d => d :: w))

def bound (c : Grid) : ℕ := 2 * (c.1.natAbs + c.2.natAbs)

def good (g : Element) (ds : List Dir) : Bool :=
  decide (transport (0, 0) ident ds = g) && halfplane (diffs (gates (0, 0) ds))

def decideW (g : Element) : Bool := (words (bound g.1)).any (good g)

end HexSol

namespace HexSol
open Hex473013

lemma level_atTime (c : Grid) (d : Dir) (p q : Point) (t : ℝ) :
    level c d (atTime p q t) = (1 - t) * level c d p + t * level c d q := by
  simp only [level, atTime]; ring

lemma level_sub (c : Grid) (d : Dir) (p q : Point) :
    level c d q - level c d p = rate d (q - p) := by
  simp only [level, rate, Prod.fst_sub, Prod.snd_sub]; ring

lemma level_add (c : Grid) (d : Dir) (x w : Point) :
    level c d (x + w) = level c d x + rate d w := by
  simp only [level, rate, Prod.fst_add, Prod.snd_add]; ring

lemma rate_smul (d : Dir) (s : ℝ) (w : Point) : rate d (s • w) = s * rate d w := by
  simp only [rate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma rate_neg (d : Dir) (w : Point) : rate d (-w) = - rate d w := by
  simp only [rate, Prod.fst_neg, Prod.snd_neg]; ring

lemma rate_opp (d : Dir) (w : Point) : rate (opp d) w = - rate d w := by
  cases d <;> simp [rate, opp, step] <;> ring

lemma level_next_opp (c : Grid) (d : Dir) (y : Point) :
    level (next c d) (opp d) y = 12 - level c d y := by
  cases d <;> simp [level, next, opp, step] <;> ring

lemma level_left (c : Grid) (d : Dir) : level c d (toP (vtx c (leftOff d))) = 6 := by
  cases d <;> simp [level, toP, vtx, leftOff, step] <;> ring

lemma level_right (c : Grid) (d : Dir) : level c d (toP (vtx c (rightOff d))) = 6 := by
  cases d <;> simp [level, toP, vtx, rightOff, step] <;> ring

/-- The crossing point at parameter `μ` of the side of room `c` in direction `d`. -/
noncomputable def onGate (c : Grid) (d : Dir) (μ : ℝ) : Point :=
  ((1 - μ) * (toP (vtx c (leftOff d))).1 + μ * (toP (vtx c (rightOff d))).1,
   (1 - μ) * (toP (vtx c (leftOff d))).2 + μ * (toP (vtx c (rightOff d))).2)

lemma openGate_onGate (c : Grid) (d : Dir) (μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1) :
    OpenGate c d (onGate c d μ) ∧ OpenGate (next c d) (opp d) (onGate c d μ) := by
  cases d <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (try intro e he) <;> (try cases e) <;>
    simp_all [OpenGate, level, onGate, toP, vtx, leftOff, rightOff, step, next, opp] <;>
    nlinarith

lemma onGate_of_openGate (c : Grid) (d : Dir) (x : Point) (h : OpenGate c d x) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ x = onGate c d μ := by
  obtain ⟨h6, hlt⟩ := h
  have he := hlt .e; have hne := hlt .ne; have hnw := hlt .nw
  have hw := hlt .w; have hsw := hlt .sw; have hse := hlt .se
  obtain ⟨x1, x2⟩ := x
  cases d
  · refine ⟨(x1 - 6 * c.1 - 2) / 2, ?_, ?_, ?_⟩
    · have := hne (by decide); simp [level, step] at this h6; linarith
    · have := hse (by decide); simp [level, step] at this h6; linarith
    · simp [level, step] at h6; ext <;> simp [onGate, toP, vtx, leftOff, rightOff] <;> linarith
  · refine ⟨(x1 - 6 * c.1 + 2) / 4, ?_, ?_, ?_⟩
    · have := hnw (by decide); simp [level, step] at this h6; linarith
    · have := he (by decide); simp [level, step] at this h6; linarith
    · simp [level, step] at h6; ext <;> simp [onGate, toP, vtx, leftOff, rightOff] <;> linarith
  · refine ⟨(x1 - 6 * c.1 + 4) / 2, ?_, ?_, ?_⟩
    · have := hw (by decide); simp [level, step] at this h6; linarith
    · have := hne (by decide); simp [level, step] at this h6; linarith
    · simp [level, step] at h6; ext <;> simp [onGate, toP, vtx, leftOff, rightOff] <;> linarith
  · refine ⟨-(x1 - 6 * c.1 + 2) / 2, ?_, ?_, ?_⟩
    · have := hsw (by decide); simp [level, step] at this h6; linarith
    · have := hnw (by decide); simp [level, step] at this h6; linarith
    · simp [level, step] at h6; ext <;> simp [onGate, toP, vtx, leftOff, rightOff] <;> linarith
  · refine ⟨(2 - (x1 - 6 * c.1)) / 4, ?_, ?_, ?_⟩
    · have := hse (by decide); simp [level, step] at this h6; linarith
    · have := hw (by decide); simp [level, step] at this h6; linarith
    · simp [level, step] at h6; ext <;> simp [onGate, toP, vtx, leftOff, rightOff] <;> linarith
  · refine ⟨(4 - (x1 - 6 * c.1)) / 2, ?_, ?_, ?_⟩
    · have := he (by decide); simp [level, step] at this h6; linarith
    · have := hsw (by decide); simp [level, step] at this h6; linarith
    · simp [level, step] at h6; ext <;> simp [onGate, toP, vtx, leftOff, rightOff] <;> linarith

/-- The side vector of a gate against a direction vector. -/
lemma det_gate (c : Grid) (d : Dir) (δ : Point) :
    δ.2 * ((toP (vtx c (rightOff d))).1 - (toP (vtx c (leftOff d))).1)
      - δ.1 * ((toP (vtx c (rightOff d))).2 - (toP (vtx c (leftOff d))).2) = 2 * rate d δ := by
  cases d <;> simp [toP, vtx, leftOff, rightOff, rate, step] <;> ring

lemma mirror_self (c : Grid) (d : Dir) : mirror c d c = next c d := by
  cases d <;> simp [mirror, next, step]

lemma transport_fst (ds : List Dir) : ∀ (c : Grid) (g : Element), g.1 = c →
    (transport c g ds).1 = endCell c ds := by
  induction ds with
  | nil => intro c g h; simpa [transport, endCell] using h
  | cons d ds ih =>
    intro c g h
    simp only [transport, endCell]
    apply ih
    simp [applyMirror, h, mirror_self]

end HexSol

namespace HexSol
open Hex473013

/-! ## Fourier–Motzkin in one variable -/

lemma hp_above {α : Type*} (B : List α) (q : α → Prop) (g : α → ℝ) (a : ℝ)
    (h : ∀ y ∈ B, q y → a < g y) : ∃ t, a < t ∧ ∀ y ∈ B, q y → t < g y := by
  induction B with
  | nil => exact ⟨a + 1, by linarith, by simp⟩
  | cons b B ih =>
    obtain ⟨t, hat, ht⟩ := ih (fun y hy hq => h y (List.mem_cons_of_mem _ hy) hq)
    by_cases hb : q b
    · have hab : a < g b := h b (by simp) hb
      refine ⟨min t ((a + g b) / 2), ?_, ?_⟩
      · exact lt_min hat (by linarith)
      · intro y hy hq
        rcases List.mem_cons.mp hy with rfl | hy
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (ht y hy hq)
    · refine ⟨t, hat, ?_⟩
      intro y hy hq
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hq hb
      · exact ht y hy hq

lemma hp_below {α : Type*} (B : List α) (q : α → Prop) (g : α → ℝ) :
    ∃ t, ∀ y ∈ B, q y → t < g y := by
  induction B with
  | nil => exact ⟨0, by simp⟩
  | cons b B ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨min t (g b - 1), ?_⟩
    intro y hy hq
    rcases List.mem_cons.mp hy with rfl | hy
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (ht y hy hq)

lemma hp_sep {α : Type*} (A : List α) (p : α → Prop) (f : α → ℝ)
    (B : List α) (q : α → Prop) (g : α → ℝ)
    (h : ∀ x ∈ A, p x → ∀ y ∈ B, q y → f x < g y) :
    ∃ t, (∀ x ∈ A, p x → f x < t) ∧ ∀ y ∈ B, q y → t < g y := by
  induction A with
  | nil =>
    obtain ⟨t, ht⟩ := hp_below B q g
    exact ⟨t, by simp, ht⟩
  | cons x A ih =>
    obtain ⟨t, hA, hB⟩ := ih (fun x' hx' hp => h x' (List.mem_cons_of_mem _ hx') hp)
    by_cases hx : p x
    · by_cases hxt : f x < t
      · refine ⟨t, ?_, hB⟩
        intro x' hx' hp
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hxt
        · exact hA x' hx' hp
      · rw [not_lt] at hxt
        obtain ⟨t', ht', hB'⟩ := hp_above B q g (f x) (fun y hy hq => h x (by simp) hx y hy hq)
        refine ⟨t', ?_, hB'⟩
        intro x' hx' hp
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact ht'
        · linarith [hA x' hx' hp]
    · refine ⟨t, ?_, hB⟩
      intro x' hx' hp
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact absurd hp hx
      · exact hA x' hx' hp

lemma hp_chart_unfold (k : ℤ) (D : List Grid) : chart k D = true ↔
    (∀ r ∈ D, r.2 = 0 → 0 < k * r.1) ∧
    (∀ P ∈ D, ∀ N ∈ D, 0 < P.2 → N.2 < 0 → k * P.1 * N.2 < k * N.1 * P.2) := by
  simp only [chart, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr hr0 => ?_, fun P hP N hN hP0 hN0 => ?_⟩
    · rcases h1 r hr with h | h
      · exact absurd hr0 h
      · exact h
    · rcases h2 P hP N hN with (h | h) | h
      · exact absurd hP0 h
      · exact absurd hN0 h
      · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr => ?_, fun P hP N hN => ?_⟩
    · by_cases hr0 : r.2 = 0
      · exact Or.inr (h1 r hr hr0)
      · exact Or.inl hr0
    · by_cases hP0 : 0 < P.2
      · by_cases hN0 : N.2 < 0
        · exact Or.inr (h2 P hP N hN hP0 hN0)
        · exact Or.inl (Or.inr hN0)
      · exact Or.inl (Or.inl hP0)

lemma hp_chart (k : ℤ) (D : List Grid) :
    chart k D = true ↔ ∃ t : ℝ, ∀ r ∈ D, 0 < (k : ℝ) * (r.1 : ℝ) + t * (r.2 : ℝ) := by
  rw [hp_chart_unfold]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, hA, hB⟩ := hp_sep D (fun P : Grid => 0 < P.2)
      (fun P : Grid => -((k : ℝ) * (P.1 : ℝ)) / (P.2 : ℝ))
      D (fun N : Grid => N.2 < 0) (fun N : Grid => (k : ℝ) * (N.1 : ℝ) / (-(N.2 : ℝ)))
      (by
        intro P hP hP0 N hN hN0
        have hP0' : (0 : ℝ) < (P.2 : ℝ) := by exact_mod_cast hP0
        have hN0' : (0 : ℝ) < -(N.2 : ℝ) := by
          have : ((N.2 : ℤ) : ℝ) < 0 := by exact_mod_cast hN0
          linarith
        have key : ((k * P.1 * N.2 : ℤ) : ℝ) < ((k * N.1 * P.2 : ℤ) : ℝ) := by
          exact_mod_cast h2 P hP N hN hP0 hN0
        push_cast at key
        show -((k : ℝ) * (P.1 : ℝ)) / (P.2 : ℝ) < (k : ℝ) * (N.1 : ℝ) / (-(N.2 : ℝ))
        rw [div_lt_div_iff₀ hP0' hN0']
        nlinarith)
    refine ⟨t, fun r hr => ?_⟩
    rcases lt_trichotomy r.2 0 with h | h | h
    · have hr' : (0 : ℝ) < -(r.2 : ℝ) := by
        have : ((r.2 : ℤ) : ℝ) < 0 := by exact_mod_cast h
        linarith
      have := hB r hr h
      rw [lt_div_iff₀ hr'] at this
      nlinarith
    · have := h1 r hr h
      have h' : (0 : ℝ) < ((k * r.1 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      rw [h]
      simpa using h'
    · have hr' : (0 : ℝ) < (r.2 : ℝ) := by exact_mod_cast h
      have := hA r hr h
      rw [div_lt_iff₀ hr'] at this
      nlinarith
  · rintro ⟨t, ht⟩
    refine ⟨fun r hr hr0 => ?_, fun P hP N hN hP0 hN0 => ?_⟩
    · have := ht r hr
      rw [hr0] at this
      simp only [Int.cast_zero, mul_zero, add_zero] at this
      exact_mod_cast this
    · have hP := ht P hP
      have hN := ht N hN
      have hP0' : (0 : ℝ) < (P.2 : ℝ) := by exact_mod_cast hP0
      have hN0' : ((N.2 : ℤ) : ℝ) < 0 := by exact_mod_cast hN0
      have : ((k * P.1 * N.2 : ℤ) : ℝ) < ((k * N.1 * P.2 : ℤ) : ℝ) := by
        push_cast
        nlinarith [mul_pos hP hP0', mul_pos hN (neg_pos.mpr hN0')]
      exact_mod_cast this

theorem halfplane_iff (D : List Grid) :
    halfplane D = true ↔ ∃ v : Point, ∀ r ∈ D, 0 < v.1 * ((r.1 : ℤ) : ℝ) + v.2 * ((r.2 : ℤ) : ℝ) := by
  simp only [halfplane, Bool.or_eq_true]
  rw [hp_chart, hp_chart, hp_chart]
  constructor
  · rintro ((⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩)
    · exact ⟨(((1 : ℤ) : ℝ), t), fun r hr => ht r hr⟩
    · exact ⟨(((-1 : ℤ) : ℝ), t), fun r hr => ht r hr⟩
    · exact ⟨(((0 : ℤ) : ℝ), t), fun r hr => ht r hr⟩
  · rintro ⟨v, hv⟩
    rcases lt_trichotomy v.1 0 with h | h | h
    · refine Or.inl (Or.inr ⟨v.2 / (-v.1), fun r hr => ?_⟩)
      have hpos : (0 : ℝ) < -v.1 := by linarith
      have hne : -v.1 ≠ 0 := ne_of_gt hpos
      have hE : (-v.1) * (((-1 : ℤ) : ℝ) * (r.1 : ℝ) + v.2 / (-v.1) * (r.2 : ℝ)) =
          v.1 * (r.1 : ℝ) + v.2 * (r.2 : ℝ) := by
        rw [mul_add, ← mul_assoc (-v.1) (v.2 / -v.1), mul_div_cancel₀ _ hne]
        push_cast
        ring
      have := hv r hr
      rw [← hE] at this
      exact pos_of_mul_pos_right this hpos.le
    · refine Or.inr ⟨v.2, fun r hr => ?_⟩
      have := hv r hr
      rw [h] at this
      simpa using this
    · refine Or.inl (Or.inl ⟨v.2 / v.1, fun r hr => ?_⟩)
      have hE : v.1 * (((1 : ℤ) : ℝ) * (r.1 : ℝ) + v.2 / v.1 * (r.2 : ℝ)) =
          v.1 * (r.1 : ℝ) + v.2 * (r.2 : ℝ) := by
        field_simp
        push_cast
        ring
      have := hv r hr
      rw [← hE] at this
      exact pos_of_mul_pos_right this h.le

theorem sepReal_iff (G : List (Grid × Grid)) : SepReal G ↔ halfplane (diffs G) = true := by
  rw [halfplane_iff]
  unfold SepReal
  apply exists_congr
  intro v
  constructor
  · intro h r hr
    simp only [diffs, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    have := h a ha b hb
    push_cast
    exact this
  · intro h a ha b hb
    have := h ((b.2.1 - a.1.1, b.2.2 - a.1.2) : Grid)
      (by simp only [diffs, List.mem_flatMap, List.mem_map]; exact ⟨a, ha, b, hb, rfl⟩)
    push_cast at this
    exact this

end HexSol

namespace HexSol
open Hex473013

/-! ## Primitive recursive integer arithmetic -/

lemma pr_intSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 ((Primrec.encode (α := ℤ)).of_eq fun z => by
    cases z <;> rfl)

lemma pr_intSum_symm : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 ((Primrec.encode (α := ℕ ⊕ ℕ)).of_eq fun s => by
    cases s <;> rfl)

def pr_toPair (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

def pr_ofPair (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

lemma pr_ofPair_toPair (z : ℤ) : pr_ofPair (pr_toPair z) = z := by
  simp only [pr_ofPair, pr_toPair]; omega

lemma pr_toPair_prim : Primrec pr_toPair := by
  refine (Primrec.sumCasesOn pr_intSum
    ((Primrec.pair Primrec.snd (Primrec.const 0)).to₂ :
      Primrec₂ fun (_ : ℤ) (n : ℕ) => (n, 0))
    ((Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂ :
      Primrec₂ fun (_ : ℤ) (n : ℕ) => (0, n.succ))).of_eq ?_
  intro z
  cases z with
  | ofNat n => simp [pr_toPair, Equiv.intEquivNatSumNat]; rfl
  | negSucc n => simp [pr_toPair, Equiv.intEquivNatSumNat]

lemma pr_ofPair_prim : Primrec pr_ofPair := by
  have h : Primrec fun p : ℕ × ℕ =>
      Equiv.intEquivNatSumNat.symm
        (if p.2 ≤ p.1 then Sum.inl (p.1 - p.2) else Sum.inr (p.2 - p.1 - 1)) :=
    pr_intSum_symm.comp (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (Primrec.sumInr.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))
  refine h.of_eq ?_
  rintro ⟨a, b⟩
  simp only [pr_ofPair]
  split_ifs with hab
  · simp [Equiv.intEquivNatSumNat]; omega
  · simp [Equiv.intEquivNatSumNat, Int.negSucc_eq]; omega

lemma pr_int_add : Primrec₂ (fun a b : ℤ => a + b) := by
  have h : Primrec fun p : ℤ × ℤ => pr_ofPair
      ((pr_toPair p.1).1 + (pr_toPair p.2).1, (pr_toPair p.1).2 + (pr_toPair p.2).2) :=
    pr_ofPair_prim.comp (Primrec.pair
      (Primrec.nat_add.comp (Primrec.fst.comp (pr_toPair_prim.comp Primrec.fst))
        (Primrec.fst.comp (pr_toPair_prim.comp Primrec.snd)))
      (Primrec.nat_add.comp (Primrec.snd.comp (pr_toPair_prim.comp Primrec.fst))
        (Primrec.snd.comp (pr_toPair_prim.comp Primrec.snd))))
  refine h.of_eq ?_
  rintro ⟨a, b⟩
  simp only [pr_ofPair, pr_toPair]; push_cast; omega

lemma pr_int_neg : Primrec (fun a : ℤ => -a) := by
  have h : Primrec fun a : ℤ => pr_ofPair ((pr_toPair a).2, (pr_toPair a).1) :=
    pr_ofPair_prim.comp (Primrec.pair (Primrec.snd.comp pr_toPair_prim)
      (Primrec.fst.comp pr_toPair_prim))
  refine h.of_eq ?_
  intro a
  simp only [pr_ofPair, pr_toPair]; omega

lemma pr_int_sub : Primrec₂ (fun a b : ℤ => a - b) :=
  (pr_int_add.comp Primrec.fst (pr_int_neg.comp Primrec.snd)).of_eq fun p => by
    simp [sub_eq_add_neg]

lemma pr_int_mul : Primrec₂ (fun a b : ℤ => a * b) := by
  have h : Primrec fun p : ℤ × ℤ => pr_ofPair
      ((pr_toPair p.1).1 * (pr_toPair p.2).1 + (pr_toPair p.1).2 * (pr_toPair p.2).2,
       (pr_toPair p.1).1 * (pr_toPair p.2).2 + (pr_toPair p.1).2 * (pr_toPair p.2).1) :=
    pr_ofPair_prim.comp (Primrec.pair
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp (pr_toPair_prim.comp Primrec.fst))
          (Primrec.fst.comp (pr_toPair_prim.comp Primrec.snd)))
        (Primrec.nat_mul.comp (Primrec.snd.comp (pr_toPair_prim.comp Primrec.fst))
          (Primrec.snd.comp (pr_toPair_prim.comp Primrec.snd))))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp (pr_toPair_prim.comp Primrec.fst))
          (Primrec.snd.comp (pr_toPair_prim.comp Primrec.snd)))
        (Primrec.nat_mul.comp (Primrec.snd.comp (pr_toPair_prim.comp Primrec.fst))
          (Primrec.fst.comp (pr_toPair_prim.comp Primrec.snd)))))
  refine h.of_eq ?_
  rintro ⟨a, b⟩
  have ha := pr_ofPair_toPair a
  have hb := pr_ofPair_toPair b
  simp only [pr_ofPair] at ha hb ⊢
  generalize pr_toPair a = x at ha ⊢
  generalize pr_toPair b = y at hb ⊢
  subst ha hb
  push_cast; ring

lemma pr_int_lt : Primrec₂ (fun a b : ℤ => decide (a < b)) := by
  have h : Primrec fun p : ℤ × ℤ =>
      decide ((pr_toPair p.1).1 + (pr_toPair p.2).2 < (pr_toPair p.2).1 + (pr_toPair p.1).2) :=
    (Primrec.nat_lt.decide).comp
      (Primrec.nat_add.comp (Primrec.fst.comp (pr_toPair_prim.comp Primrec.fst))
        (Primrec.snd.comp (pr_toPair_prim.comp Primrec.snd)))
      (Primrec.nat_add.comp (Primrec.fst.comp (pr_toPair_prim.comp Primrec.snd))
        (Primrec.snd.comp (pr_toPair_prim.comp Primrec.fst)))
  refine h.of_eq ?_
  rintro ⟨a, b⟩
  simp only [pr_toPair]
  exact decide_eq_decide.mpr (by omega)

lemma pr_int_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_add.comp (Primrec.fst.comp pr_toPair_prim)
    (Primrec.snd.comp pr_toPair_prim)).of_eq fun z => by
    simp only [pr_toPair]; omega

lemma pr_add' {α : Type*} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := pr_int_add.comp hf hg

lemma pr_sub' {α : Type*} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a - g a := pr_int_sub.comp hf hg

lemma pr_mul' {α : Type*} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := pr_int_mul.comp hf hg

/-! ## Directions -/

def pr_dirFin : Dir → Fin 6
  | .e => 0 | .ne => 1 | .nw => 2 | .w => 3 | .sw => 4 | .se => 5

def pr_finDir : Fin 6 → Dir
  | ⟨0, _⟩ => .e | ⟨1, _⟩ => .ne | ⟨2, _⟩ => .nw | ⟨3, _⟩ => .w | ⟨4, _⟩ => .sw
  | ⟨5, _⟩ => .se | ⟨n + 6, h⟩ => absurd h (by omega)

def pr_dirEquiv : Dir ≃ Fin 6 where
  toFun := pr_dirFin
  invFun := pr_finDir
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance pr_primDir : Primcodable Dir := Primcodable.ofEquiv (Fin 6) pr_dirEquiv

instance pr_finiteDir : Finite Dir := Finite.of_equiv (Fin 6) pr_dirEquiv.symm

lemma pr_step : Primrec step := Primrec.dom_finite _

lemma pr_leftOff : Primrec leftOff := Primrec.dom_finite _

lemma pr_rightOff : Primrec rightOff := Primrec.dom_finite _

/-! ## Geometry -/

lemma pr_next : Primrec₂ next :=
  (Primrec.pair
    (pr_add' (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (pr_step.comp Primrec.snd)))
    (pr_add' (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (pr_step.comp Primrec.snd)))).of_eq fun _ => rfl

lemma pr_mirror : Primrec (fun x : (Grid × Dir) × Grid => mirror x.1.1 x.1.2 x.2) := by
  have hc1 : Primrec fun x : (Grid × Dir) × Grid => x.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc2 : Primrec fun x : (Grid × Dir) × Grid => x.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec fun x : (Grid × Dir) × Grid => step x.1.2 :=
    pr_step.comp (Primrec.snd.comp Primrec.fst)
  have hu1 := Primrec.fst.comp hu
  have hu2 := Primrec.snd.comp hu
  have hp1 : Primrec fun x : (Grid × Dir) × Grid => x.2.1 := Primrec.fst.comp Primrec.snd
  have hp2 : Primrec fun x : (Grid × Dir) × Grid => x.2.2 := Primrec.snd.comp Primrec.snd
  have hk := pr_sub' (Primrec.const (1 : ℤ))
    (pr_add' (pr_mul' (pr_add' (pr_mul' (Primrec.const (2 : ℤ)) hu1) hu2) (pr_sub' hp1 hc1))
      (pr_mul' (pr_add' hu1 (pr_mul' (Primrec.const (2 : ℤ)) hu2)) (pr_sub' hp2 hc2)))
  exact (Primrec.pair (pr_add' hp1 (pr_mul' hk hu1)) (pr_add' hp2 (pr_mul' hk hu2))).of_eq
    fun _ => rfl

lemma pr_applyMirror :
    Primrec (fun x : (Grid × Dir) × Element => applyMirror x.1.1 x.1.2 x.2) :=
  (Primrec.pair (pr_mirror.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
    (Primrec.pair
      (pr_mirror.comp (Primrec.pair Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (pr_mirror.comp (Primrec.pair Primrec.fst
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))).of_eq fun _ => rfl

def pr_tstep (s : Grid × Element) (d : Dir) : Grid × Element :=
  (next s.1 d, applyMirror s.1 d s.2)

lemma pr_transport_eq (ds : List Dir) :
    ∀ c g, transport c g ds = (ds.foldl pr_tstep (c, g)).2 := by
  induction ds with
  | nil => intro c g; rfl
  | cons d ds ih => intro c g; exact ih _ _

lemma pr_tstep_prim : Primrec₂ pr_tstep :=
  (Primrec.pair (pr_next.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (pr_applyMirror.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.snd.comp Primrec.fst)))).of_eq fun _ => rfl

lemma pr_transport0 : Primrec fun ds : List Dir => transport (0, 0) ident ds :=
  (Primrec.snd.comp (Primrec.list_foldl Primrec.id (Primrec.const (((0, 0) : Grid), ident))
    (pr_tstep_prim.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂)).of_eq fun ds => (pr_transport_eq ds _ _).symm

lemma pr_vtx : Primrec₂ vtx :=
  (Primrec.pair
    (pr_add' (pr_mul' (Primrec.const (6 : ℤ)) (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd))
    (pr_add' (pr_mul' (Primrec.const (6 : ℤ)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))).of_eq fun _ => rfl

def pr_gstep (s : Grid × List (Grid × Grid)) (d : Dir) : Grid × List (Grid × Grid) :=
  (next s.1 d, s.2 ++ [(vtx s.1 (leftOff d), vtx s.1 (rightOff d))])

lemma pr_gates_eq (ds : List Dir) :
    ∀ c acc, (ds.foldl pr_gstep (c, acc)).2 = acc ++ gates c ds := by
  induction ds with
  | nil => intro c acc; simp [gates]
  | cons d ds ih =>
    intro c acc
    simp only [List.foldl_cons, gates]
    rw [show pr_gstep (c, acc) d =
      (next c d, acc ++ [(vtx c (leftOff d), vtx c (rightOff d))]) from rfl, ih]
    simp

lemma pr_gstep_prim : Primrec₂ pr_gstep :=
  (Primrec.pair (pr_next.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.pair (pr_vtx.comp (Primrec.fst.comp Primrec.fst) (pr_leftOff.comp Primrec.snd))
        (pr_vtx.comp (Primrec.fst.comp Primrec.fst) (pr_rightOff.comp Primrec.snd))))).of_eq
    fun _ => rfl

lemma pr_gates0 : Primrec fun ds : List Dir => gates (0, 0) ds :=
  (Primrec.snd.comp (Primrec.list_foldl Primrec.id
    (Primrec.const (((0, 0) : Grid), ([] : List (Grid × Grid))))
    (pr_gstep_prim.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂)).of_eq fun ds =>
    (pr_gates_eq ds _ _).trans (List.nil_append _)

/-! ## The integer test -/

lemma pr_diffs : Primrec diffs := by
  have hg : Primrec₂ fun (G : List (Grid × Grid)) (a : Grid × Grid) =>
      G.map fun b => (b.2.1 - a.1.1, b.2.2 - a.1.2) :=
    Primrec.list_map Primrec.fst
      (Primrec.pair
        (pr_sub' (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (pr_sub' (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))).to₂
  exact (Primrec.list_flatMap Primrec.id hg).of_eq fun _ => rfl

lemma pr_all {α β : Type*} [Primcodable α] [Primcodable β] {l : α → List β}
    {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).all (p a) :=
  (Primrec.list_foldr hl (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => by
    induction l a with
    | nil => rfl
    | cons b L ih => simp [List.all_cons, ih]

lemma pr_any {α β : Type*} [Primcodable α] [Primcodable β] {l : α → List β}
    {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).any (p a) :=
  (Primrec.list_foldr hl (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => by
    induction l a with
    | nil => rfl
    | cons b L ih => simp [List.any_cons, ih]

lemma pr_chart : Primrec (fun x : ℤ × List Grid => chart x.1 x.2) := by
  have h1 : Primrec fun x : ℤ × List Grid =>
      x.2.all (fun r => !(decide (r.2 = 0)) || decide (0 < x.1 * r.1)) :=
    pr_all Primrec.snd
      (Primrec.or.comp
        (Primrec.not.comp (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.const (0 : ℤ))))
        (pr_int_lt.comp (Primrec.const (0 : ℤ))
          (pr_mul' (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))))
  have hin : Primrec₂ fun (y : (ℤ × List Grid) × Grid) (N : Grid) =>
      !(decide (0 < y.2.2)) || !(decide (N.2 < 0)) ||
        decide (y.1.1 * y.2.1 * N.2 < y.1.1 * N.1 * y.2.2) :=
    Primrec.or.comp
      (Primrec.or.comp
        (Primrec.not.comp (pr_int_lt.comp (Primrec.const (0 : ℤ))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.not.comp (pr_int_lt.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.const (0 : ℤ)))))
      (pr_int_lt.comp
        (pr_mul' (pr_mul' (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (Primrec.snd.comp Primrec.snd))
        (pr_mul' (pr_mul' (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have h2 : Primrec fun x : ℤ × List Grid =>
      x.2.all (fun P => x.2.all fun N => !(decide (0 < P.2)) || !(decide (N.2 < 0)) ||
        decide (x.1 * P.1 * N.2 < x.1 * N.1 * P.2)) :=
    pr_all Primrec.snd (pr_all (Primrec.snd.comp Primrec.fst) hin)
  exact (Primrec.and.comp h1 h2).of_eq fun _ => rfl

lemma pr_halfplane : Primrec halfplane :=
  (Primrec.or.comp
    (Primrec.or.comp (pr_chart.comp (Primrec.pair (Primrec.const (1 : ℤ)) Primrec.id))
      (pr_chart.comp (Primrec.pair (Primrec.const (-1 : ℤ)) Primrec.id)))
    (pr_chart.comp (Primrec.pair (Primrec.const (0 : ℤ)) Primrec.id))).of_eq fun _ => rfl

lemma pr_words : Primrec words := by
  have hf : Primrec₂ fun (_ : ℕ) (W : List (List Dir)) =>
      ([] : List Dir) :: W.flatMap (fun w => allDirs.map (fun d => d :: w)) :=
    Primrec.list_cons.comp (Primrec.const []) (Primrec.list_flatMap Primrec.snd
      (Primrec.list_map (Primrec.const allDirs)
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂)
  refine (Primrec.nat_rec₁ [[]] hf).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [words, ← ih]

lemma pr_bound : Primrec bound :=
  (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_add.comp (pr_int_natAbs.comp Primrec.fst)
      (pr_int_natAbs.comp Primrec.snd))).of_eq fun _ => rfl

lemma pr_good : Primrec₂ good :=
  (Primrec.and.comp (Primrec.eq.decide.comp (pr_transport0.comp Primrec.snd) Primrec.fst)
    (pr_halfplane.comp (pr_diffs.comp (pr_gates0.comp Primrec.snd)))).of_eq fun _ => rfl

lemma pr_decideW : Primrec decideW :=
  (pr_any (pr_words.comp (pr_bound.comp Primrec.fst)) pr_good).of_eq fun _ => rfl

def pr_test (n : ℕ) : Bool :=
  match (Encodable.decode n : Option Element) with
  | some g => decideW g
  | none => false

lemma pr_test_prim : Primrec pr_test :=
  (Primrec.option_casesOn (Primrec.decode (α := Element)) (Primrec.const false)
    (pr_decideW.comp Primrec.snd).to₂).of_eq fun _ => rfl

theorem exists_test : ∃ test : ℕ → Bool, Computable test ∧
    ∀ g : Element, test (Encodable.encode g) = decideW g :=
  ⟨pr_test, pr_test_prim.to_comp, fun g => by
    have h : (Encodable.decode (Encodable.encode g) : Option Element) = some g :=
      Encodable.encodek g
    unfold pr_test
    rw [h]⟩

end HexSol

namespace HexSol
open Hex473013

theorem rates_of_trace (p q : Point) (ds : List Dir) :
    ∀ (c : Grid) (lo : ℝ), Trace p q c lo ds → ∀ d ∈ ds, 0 < rate d (q - p) := by
  induction ds with
  | nil => intro c lo _ d hd; simp at hd
  | cons d0 ds ih =>
    intro c lo h d hd
    obtain ⟨t, _, _, _, hlev, htr⟩ := h
    rcases List.mem_cons.mp hd with rfl | hd
    · have := level_sub c d p q; linarith
    · exact ih _ _ htr d hd

lemma co_gate_sep (p q : Point) (c : Grid) (d : Dir) (t : ℝ)
    (hog : OpenGate c d (atTime p q t)) (hlev : level c d p < level c d q) :
    dotP ((q - p).2, -(q - p).1) (toP (vtx c (leftOff d))) <
        dotP ((q - p).2, -(q - p).1) p ∧
      dotP ((q - p).2, -(q - p).1) p <
        dotP ((q - p).2, -(q - p).1) (toP (vtx c (rightOff d))) := by
  obtain ⟨μ, hμ0, hμ1, hx⟩ := onGate_of_openGate c d _ hog
  have hr : 0 < rate d (q - p) := by have := level_sub c d p q; linarith
  have hdet := det_gate c d (q - p)
  have hx1 := congrArg Prod.fst hx
  have hx2 := congrArg Prod.snd hx
  simp only [atTime, onGate] at hx1 hx2
  generalize rate d (q - p) = r at hr hdet
  generalize toP (vtx c (leftOff d)) = L at hx1 hx2 hdet ⊢
  generalize toP (vtx c (rightOff d)) = R at hx1 hx2 hdet ⊢
  have hD : 0 < μ * (2 * r) := mul_pos hμ0 (by linarith)
  have hD' : 0 < (1 - μ) * (2 * r) := mul_pos (by linarith) (by linarith)
  simp only [dotP, Prod.fst_sub, Prod.snd_sub] at hdet ⊢
  have eL : (q.2 - p.2) * L.1 + -(q.1 - p.1) * L.2 =
      (q.2 - p.2) * p.1 + -(q.1 - p.1) * p.2 - μ * (2 * r) := by
    linear_combination (-(q.2 - p.2)) * hx1 + (q.1 - p.1) * hx2 - μ * hdet
  have eR : (q.2 - p.2) * R.1 + -(q.1 - p.1) * R.2 =
      (q.2 - p.2) * p.1 + -(q.1 - p.1) * p.2 + (1 - μ) * (2 * r) := by
    linear_combination (-(q.2 - p.2)) * hx1 + (q.1 - p.1) * hx2 + (1 - μ) * hdet
  constructor <;> linarith

theorem sepAt_of_trace (p q : Point) (ds : List Dir) :
    ∀ (c : Grid) (lo : ℝ), Trace p q c lo ds →
      SepAt ((q - p).2, -(q - p).1) (dotP ((q - p).2, -(q - p).1) p) (gates c ds) := by
  induction ds with
  | nil => intro c lo _ a ha; simp [gates] at ha
  | cons d ds ih =>
    intro c lo h a ha
    obtain ⟨t, _, _, hog, hlev, htr⟩ := h
    simp only [gates, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact co_gate_sep p q c d t hog hlev
    · exact ih _ _ htr a ha

end HexSol

namespace HexSol
open Hex473013

/-- Twice the inner product of the unit vectors of two directions. -/
def ln_r (a d : Dir) : ℤ :=
  (2 * (step a).1 + (step a).2) * (step d).1 + ((step a).1 + 2 * (step a).2) * (step d).2

lemma ln_key (δ : Point) : ∃ a : Dir, ∀ d, 0 < rate d δ → 1 ≤ ln_r a d := by
  obtain ⟨u, v⟩ := δ
  rcases le_or_gt 0 (2 * u + v) with hx | hx <;> rcases le_or_gt 0 (-u + v) with hz | hz
  · refine ⟨.ne, fun d hd => ?_⟩
    cases d <;> simp [rate, step, ln_r] at hd ⊢ <;> linarith
  · rcases le_or_gt 0 (u + 2 * v) with hy | hy
    · refine ⟨.e, fun d hd => ?_⟩
      cases d <;> simp [rate, step, ln_r] at hd ⊢ <;> linarith
    · refine ⟨.se, fun d hd => ?_⟩
      cases d <;> simp [rate, step, ln_r] at hd ⊢ <;> linarith
  · rcases le_or_gt 0 (u + 2 * v) with hy | hy
    · refine ⟨.nw, fun d hd => ?_⟩
      cases d <;> simp [rate, step, ln_r] at hd ⊢ <;> linarith
    · refine ⟨.w, fun d hd => ?_⟩
      cases d <;> simp [rate, step, ln_r] at hd ⊢ <;> linarith
  · refine ⟨.sw, fun d hd => ?_⟩
    cases d <;> simp [rate, step, ln_r] at hd ⊢ <;> linarith

lemma ln_ind (a : Dir) (δ : Point) (hkey : ∀ d, 0 < rate d δ → 1 ≤ ln_r a d) :
    ∀ (ds : List Dir) (c : Grid), (∀ d ∈ ds, 0 < rate d δ) →
      (ds.length : ℤ) ≤ (2 * (step a).1 + (step a).2) * ((endCell c ds).1 - c.1)
        + ((step a).1 + 2 * (step a).2) * ((endCell c ds).2 - c.2) := by
  intro ds
  induction ds with
  | nil => intro c _; simp [endCell]
  | cons d ds ih =>
    intro c h
    have h1 := hkey d (h d (by simp))
    have h2 := ih (next c d) (fun d' hd' => h d' (by simp [hd']))
    simp only [endCell, next, List.length_cons, Nat.cast_succ]
    simp only [ln_r] at h1
    simp only [next] at h2
    linarith

theorem length_le (δ : Point) (ds : List Dir) (h : ∀ d ∈ ds, 0 < rate d δ) :
    ds.length ≤ bound (endCell (0, 0) ds) := by
  obtain ⟨a, ha⟩ := ln_key δ
  have H := ln_ind a δ ha ds (0, 0) h
  unfold bound
  generalize endCell (0, 0) ds = p at H ⊢
  obtain ⟨x, y⟩ := p
  cases a <;> simp [step] at H <;> omega

end HexSol

namespace HexSol
open Hex473013

/-- Two points on a common line `dotP v . = const` differ by a multiple of `lineDir v`. -/
lemma se_line (v x y : Point) (hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0) (h : dotP v y = dotP v x) :
    ∃ s : ℝ, y = x + s • lineDir v := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (v.1 ^ 2 + v.2 ^ 2) =
      (y.1 - x.1) * (-v.2) + (y.2 - x.2) * v.1 := ⟨_, div_mul_cancel₀ _ hv⟩
  refine ⟨s, ?_⟩
  simp only [dotP] at h
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, lineDir]
    apply mul_right_cancel₀ hv
    linear_combination v.2 * hs + v.1 * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, lineDir]
    apply mul_right_cancel₀ hv
    linear_combination (-v.1) * hs + v.2 * h

/-- A separated gate is crossed by the line at an open gate point. -/
lemma se_gate (v : Point) (γ : ℝ) (c : Grid) (d : Dir)
    (hL : dotP v (toP (vtx c (leftOff d))) < γ) (hR : γ < dotP v (toP (vtx c (rightOff d)))) :
    0 < rate d (lineDir v) ∧ v.1 ^ 2 + v.2 ^ 2 ≠ 0 ∧
      ∃ x : Point, dotP v x = γ ∧ OpenGate c d x ∧ OpenGate (next c d) (opp d) x := by
  have hdet := det_gate c d (lineDir v)
  simp only [lineDir] at hdet
  have hdiff : dotP v (toP (vtx c (rightOff d))) - dotP v (toP (vtx c (leftOff d)))
      = 2 * rate d (lineDir v) := by
    simp only [dotP, lineDir]; linear_combination hdet
  have hD : 0 < dotP v (toP (vtx c (rightOff d))) - dotP v (toP (vtx c (leftOff d))) := by
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · intro h0
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    simp only [dotP, h1, h2] at hD
    simp at hD
  · obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ * (dotP v (toP (vtx c (rightOff d))) -
        dotP v (toP (vtx c (leftOff d)))) = γ - dotP v (toP (vtx c (leftOff d))) :=
      ⟨_, div_mul_cancel₀ _ (ne_of_gt hD)⟩
    have hμ0 : 0 < μ := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    have hμ1 : μ < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    obtain ⟨h1, h2⟩ := openGate_onGate c d μ hμ0 hμ1
    refine ⟨onGate c d μ, ?_, h1, h2⟩
    simp only [dotP, onGate] at hμ ⊢
    linear_combination hμ

theorem exit_level (v : Point) (γ : ℝ) (q : Point) (hq : dotP v q = γ) :
    ∀ (ds : List Dir) (c : Grid) (d : Dir), SepAt v γ (gates c (d :: ds)) →
      Inside (endCell c (d :: ds)) q → 6 < level c d q := by
  intro ds
  induction ds with
  | nil =>
    intro c d _ hin
    have h : level (next c d) (opp d) q < 6 := hin (opp d)
    rw [level_next_opp] at h
    linarith
  | cons d' ds ih =>
    intro c d hsep hin
    have hsep' : SepAt v γ (gates (next c d) (d' :: ds)) :=
      fun a ha => hsep a (List.mem_cons_of_mem _ ha)
    have h6 := ih (next c d) d' hsep' hin
    obtain ⟨hL, hR⟩ := hsep _ (List.mem_cons_self ..)
    obtain ⟨hL', hR'⟩ := hsep' _ (List.mem_cons_self ..)
    obtain ⟨hr, hv, -⟩ := se_gate v γ c d hL hR
    obtain ⟨hr', -, x, hx, hox, -⟩ := se_gate v γ (next c d) d' hL' hR'
    obtain ⟨s, hs⟩ := se_line v x q hv (by rw [hq, hx])
    have hlev : ∀ (g : Grid) (f : Dir), level g f q = level g f x + s * rate f (lineDir v) := by
      intro g f
      rw [hs, level_add, rate_smul]
    have hs0 : 0 < s := by
      have := hlev (next c d) d'
      rw [hox.1] at this
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    have hne : opp d ≠ d' := by
      intro h
      have := rate_opp d (lineDir v)
      rw [h] at this
      linarith
    have h1 := hox.2 (opp d) hne
    rw [level_next_opp] at h1
    have := hlev c d
    nlinarith [mul_pos hs0 hr]

theorem trace_of_sepAt (v : Point) (γ : ℝ) (p q : Point) (hp : dotP v p = γ) (hq : dotP v q = γ)
    (κ : ℝ) (hκ : 0 < κ) (hpq : q - p = κ • lineDir v) :
    ∀ (ds : List Dir) (c : Grid) (lo : ℝ), SepAt v γ (gates c ds) →
      (∀ e : Dir, 0 < rate e (q - p) → level c e (atTime p q lo) < 6) →
      Inside (endCell c ds) q → Trace p q c lo ds := by
  intro ds
  induction ds with
  | nil =>
    intro c lo _ _ hin
    exact hin
  | cons d ds ih =>
    intro c lo hsep hent hin
    have hsep' : SepAt v γ (gates (next c d) ds) :=
      fun a ha => hsep a (List.mem_cons_of_mem _ ha)
    obtain ⟨hL, hR⟩ := hsep _ (List.mem_cons_self ..)
    obtain ⟨hr, hv, x, hx, hox, hox'⟩ := se_gate v γ c d hL hR
    obtain ⟨s, hs⟩ := se_line v p x hv (by rw [hx, hp])
    have hrq : rate d (q - p) = κ * rate d (lineDir v) := by rw [hpq, rate_smul]
    have hkr : 0 < κ * rate d (lineDir v) := mul_pos hκ hr
    have hat : ∀ τ : ℝ, level c d (atTime p q τ) =
        level c d p + τ * (κ * rate d (lineDir v)) := by
      intro τ
      rw [level_atTime, ← hrq, ← level_sub]
      ring
    have hxl : level c d x = level c d p + s * rate d (lineDir v) := by
      rw [hs, level_add, rate_smul]
    obtain ⟨t, hts⟩ : ∃ t : ℝ, t * κ = s := ⟨s / κ, div_mul_cancel₀ s (ne_of_gt hκ)⟩
    have h1 : q.1 = p.1 + κ * (lineDir v).1 := by
      have := congrArg Prod.fst hpq
      simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
      linarith
    have h2 : q.2 = p.2 + κ * (lineDir v).2 := by
      have := congrArg Prod.snd hpq
      simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at this
      linarith
    have hxt : atTime p q t = x := by
      rw [hs]
      ext
      · simp only [atTime, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [h1, ← hts]
        ring
      · simp only [atTime, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [h2, ← hts]
        ring
    have hent_d := hent d (by rw [hrq]; exact hkr)
    have hexit := exit_level v γ q hq ds c d hsep hin
    have ht6 : level c d p + t * (κ * rate d (lineDir v)) = 6 := by
      rw [← hox.1, hxl, ← hts]
      ring
    have hq6 : level c d q = level c d p + κ * rate d (lineDir v) := by
      rw [← hrq, ← level_sub]
      ring
    refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hat] at hent_d
      exact lt_of_mul_lt_mul_right (by linarith) hkr.le
    · have : t * (κ * rate d (lineDir v)) < 1 * (κ * rate d (lineDir v)) := by linarith
      exact lt_of_mul_lt_mul_right this hkr.le
    · rw [hxt]
      exact hox
    · linarith
    · apply ih (next c d) t hsep' _ hin
      intro e0 he
      rw [hxt]
      apply hox'.2 e0
      intro hee
      subst hee
      rw [rate_opp, hrq] at he
      linarith

end HexSol

namespace HexSol
open Hex473013

lemma sf_eps_one (c : Grid) (e : Dir) (x w : Point)
    (h : level c e x < 6 ∨ (level c e x = 6 ∧ rate e w < 0)) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t ≤ ε → level c e (x + t • w) < 6 := by
  rcases h with h | ⟨h6, hr⟩
  · have hpos : 0 < 1 + |rate e w| := by positivity
    refine ⟨(6 - level c e x) / (1 + |rate e w|), div_pos (by linarith) hpos, ?_⟩
    intro t ht hte
    rw [level_add, rate_smul]
    have h1 : t * rate e w ≤ t * |rate e w| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
    have h2 : t * (1 + |rate e w|) ≤ 6 - level c e x := by
      rwa [le_div_iff₀ hpos] at hte
    rw [mul_add, mul_one] at h2
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro t ht _
    rw [level_add, rate_smul]
    have : t * rate e w < 0 := mul_neg_of_pos_of_neg ht hr
    linarith

theorem near_inside (c : Grid) (d : Dir) (x w : Point) (hx : OpenGate c d x) (hw : rate d w < 0) :
    ∃ ε > (0 : ℝ), Inside c (x + ε • w) := by
  have key : ∀ e, ∃ ε > 0, ∀ t : ℝ, 0 < t → t ≤ ε → level c e (x + t • w) < 6 := by
    intro e
    apply sf_eps_one
    by_cases he : e = d
    · subst he; exact Or.inr ⟨hx.1, hw⟩
    · exact Or.inl (hx.2 e he)
  obtain ⟨a1, ha1, h1⟩ := key .e
  obtain ⟨a2, ha2, h2⟩ := key .ne
  obtain ⟨a3, ha3, h3⟩ := key .nw
  obtain ⟨a4, ha4, h4⟩ := key .w
  obtain ⟨a5, ha5, h5⟩ := key .sw
  obtain ⟨a6, ha6, h6⟩ := key .se
  have hpos : 0 < min (min (min a1 a2) (min a3 a4)) (min a5 a6) :=
    lt_min (lt_min (lt_min ha1 ha2) (lt_min ha3 ha4)) (lt_min ha5 ha6)
  refine ⟨min (min (min a1 a2) (min a3 a4)) (min a5 a6), hpos, ?_⟩
  intro e
  cases e
  · exact h1 _ hpos (min_le_of_left_le (min_le_of_left_le (min_le_left a1 a2)))
  · exact h2 _ hpos (min_le_of_left_le (min_le_of_left_le (min_le_right a1 a2)))
  · exact h3 _ hpos (min_le_of_left_le (min_le_of_right_le (min_le_left a3 a4)))
  · exact h4 _ hpos (min_le_of_left_le (min_le_of_right_le (min_le_right a3 a4)))
  · exact h5 _ hpos (min_le_of_right_le (min_le_left a5 a6))
  · exact h6 _ hpos (min_le_of_right_le (min_le_right a5 a6))

theorem sepAt_of_sepReal (G : List (Grid × Grid)) (h : SepReal G) : ∃ v γ, SepAt v γ G := by
  obtain ⟨v, hv⟩ := h
  rcases G with _ | ⟨g0, G'⟩
  · exact ⟨v, 0, fun a ha => by simp at ha⟩
  · have hne : (g0 :: G').toFinset.Nonempty := ⟨g0, by simp⟩
    obtain ⟨a0, ha0, hmax⟩ :=
      Finset.exists_max_image _ (fun a : Grid × Grid => dotP v (toP a.1)) hne
    obtain ⟨b0, hb0, hmin⟩ :=
      Finset.exists_min_image _ (fun a : Grid × Grid => dotP v (toP a.2)) hne
    have key : ∀ a ∈ g0 :: G', ∀ b ∈ g0 :: G', dotP v (toP a.1) < dotP v (toP b.2) := by
      intro a ha b hb
      have := hv a ha b hb
      simp only [dotP, toP]
      linarith
    rw [List.mem_toFinset] at ha0 hb0
    have h0 := key a0 ha0 b0 hb0
    refine ⟨v, (dotP v (toP a0.1) + dotP v (toP b0.2)) / 2, ?_⟩
    intro a ha
    have h1 := hmax a (List.mem_toFinset.mpr ha)
    have h2 := hmin a (List.mem_toFinset.mpr ha)
    constructor <;> linarith

lemma sf_dot_line (v x : Point) (t : ℝ) : dotP v (x + t • lineDir v) = dotP v x := by
  simp only [dotP, lineDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

lemma sf_dot_onGate (v : Point) (c : Grid) (d : Dir) (μ : ℝ) :
    dotP v (onGate c d μ) = dotP v (toP (vtx c (leftOff d))) +
      μ * (dotP v (toP (vtx c (rightOff d))) - dotP v (toP (vtx c (leftOff d)))) := by
  simp only [dotP, onGate]
  ring

lemma sf_cross (v : Point) (γ : ℝ) (c : Grid) (d : Dir)
    (h1 : dotP v (toP (vtx c (leftOff d))) < γ) (h2 : γ < dotP v (toP (vtx c (rightOff d)))) :
    0 < rate d (lineDir v) ∧
      ∃ x, dotP v x = γ ∧ OpenGate c d x ∧ OpenGate (next c d) (opp d) x := by
  refine ⟨?_, ?_⟩
  · have hdet := det_gate c d (lineDir v)
    simp only [dotP, lineDir] at h1 h2 hdet ⊢
    linarith
  · have hab : 0 < dotP v (toP (vtx c (rightOff d))) - dotP v (toP (vtx c (leftOff d))) := by
      linarith
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (γ - dotP v (toP (vtx c (leftOff d)))) /
        (dotP v (toP (vtx c (rightOff d))) - dotP v (toP (vtx c (leftOff d)))) := ⟨_, rfl⟩
    refine ⟨onGate c d μ, ?_, openGate_onGate c d μ ?_ ?_⟩
    · rw [sf_dot_onGate, hμ, div_mul_cancel₀ _ hab.ne']
      ring
    · rw [hμ]; exact div_pos (by linarith) hab
    · rw [hμ, div_lt_one hab]; linarith

lemma sf_endpoint (v : Point) (γ : ℝ) :
    ∀ (ds : List Dir) (c : Grid), ds ≠ [] → SepAt v γ (gates c ds) →
      ∃ q, dotP v q = γ ∧ Inside (endCell c ds) q := by
  intro ds
  induction ds with
  | nil => intro c h; exact absurd rfl h
  | cons d ds ih =>
    intro c _ hs
    by_cases hds : ds = []
    · subst hds
      have hg := hs (vtx c (leftOff d), vtx c (rightOff d)) (by simp [gates])
      obtain ⟨hr, x, hx, _, hog⟩ := sf_cross v γ c d hg.1 hg.2
      have hw : rate (opp d) (lineDir v) < 0 := by rw [rate_opp]; linarith
      obtain ⟨ε, _, hin⟩ := near_inside _ _ x _ hog hw
      exact ⟨x + ε • lineDir v, by rw [sf_dot_line]; exact hx, hin⟩
    · have hs' : SepAt v γ (gates (next c d) ds) := by
        intro a ha
        apply hs a
        simp only [gates]
        exact List.mem_cons_of_mem _ ha
      exact ih (next c d) hds hs'

lemma sf_perp (v w : Point) (hN : 0 < v.1 ^ 2 + v.2 ^ 2) (hd : dotP v w = 0) :
    w = (dotP w (lineDir v) / (v.1 ^ 2 + v.2 ^ 2)) • lineDir v := by
  obtain ⟨a, b⟩ := w
  obtain ⟨v1, v2⟩ := v
  simp only [dotP, lineDir] at hd hN ⊢
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hN.ne']
    linear_combination v1 * hd
  · simp only [Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hN.ne']
    linear_combination v2 * hd

theorem sound_core (ds : List Dir) (v : Point) (γ : ℝ) (hne : ds ≠ []) (hs : SepAt v γ (gates (0, 0) ds)) :
    ∃ p q, Inside (0, 0) p ∧ Inside (endCell (0, 0) ds) q ∧ Trace p q (0, 0) 0 ds := by
  obtain ⟨q, hq, hqin⟩ := sf_endpoint v γ ds (0, 0) hne hs
  obtain ⟨d1, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hg := hs (vtx (0, 0) (leftOff d1), vtx (0, 0) (rightOff d1)) (by simp [gates])
  obtain ⟨hr, x1, hx1, hog, _⟩ := sf_cross v γ (0, 0) d1 hg.1 hg.2
  have hw : rate d1 (-lineDir v) < 0 := by rw [rate_neg]; linarith
  obtain ⟨ε, hε, hpin⟩ := near_inside (0, 0) d1 x1 _ hog hw
  obtain ⟨p, hpdef⟩ : ∃ p : Point, p = x1 + ε • -lineDir v := ⟨_, rfl⟩
  rw [← hpdef] at hpin
  have hp : dotP v p = γ := by
    rw [hpdef, smul_neg, ← neg_smul, sf_dot_line]; exact hx1
  have hexit := exit_level v γ q hq rest (0, 0) d1 hs hqin
  have hN : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    have e1 : v.1 = 0 := by
      have : v.1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg v.2]) (sq_nonneg _)
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have e2 : v.2 = 0 := by
      have : v.2 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg v.1]) (sq_nonneg _)
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have : rate d1 (lineDir v) = 0 := by simp [rate, lineDir, e1, e2]
    linarith
  have hd : dotP v (q - x1) = 0 := by
    rw [show dotP v (q - x1) = dotP v q - dotP v x1 by
      simp only [dotP, Prod.fst_sub, Prod.snd_sub]; ring, hq, hx1, sub_self]
  obtain ⟨s, hqx⟩ : ∃ s : ℝ, q - x1 = s • lineDir v := ⟨_, sf_perp v (q - x1) hN hd⟩
  have hlev : level (0, 0) d1 q = level (0, 0) d1 x1 + s * rate d1 (lineDir v) := by
    have := level_sub (0, 0) d1 x1 q
    rw [hqx, rate_smul] at this
    linarith
  have h6 : level (0, 0) d1 x1 = 6 := hog.1
  have hspos : 0 < s := by
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    nlinarith
  have hpq : q - p = (s + ε) • lineDir v := by
    have e1 := congrArg Prod.fst hqx
    have e2 := congrArg Prod.snd hqx
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    rw [hpdef]
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul]
      linear_combination e1
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul]
      linear_combination e2
  refine ⟨p, q, hpin, hqin, ?_⟩
  apply trace_of_sepAt v γ p q hp hq (s + ε) (by linarith) hpq (d1 :: rest) (0, 0) 0 hs _ hqin
  intro e _
  have hat : atTime p q 0 = p := by
    simp only [atTime, sub_zero, one_mul, zero_mul, add_zero]
  rw [hat]
  exact hpin e

end HexSol

namespace HexSol
open Hex473013

lemma mem_words_iff (n : ℕ) : ∀ ds : List Dir, ds ∈ words n ↔ ds.length ≤ n := by
  induction n with
  | zero =>
    intro ds
    cases ds with
    | nil => simp [words]
    | cons d ds => simp [words]
  | succ n ih =>
    intro ds
    cases ds with
    | nil => simp [words]
    | cons d ds =>
      simp only [words, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_map,
        List.length_cons]
      constructor
      · rintro ⟨w, hw, d', -, h⟩
        have := (ih w).1 hw
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
        omega
      · intro h
        refine ⟨ds, (ih ds).2 (by omega), d, ?_, rfl⟩
        cases d <;> simp [allDirs]

lemma decideW_iff (g : Element) : decideW g = true ↔
    ∃ ds : List Dir, ds.length ≤ bound g.1 ∧ transport (0, 0) ident ds = g ∧
      SepReal (gates (0, 0) ds) := by
  simp only [decideW, List.any_eq_true, good, Bool.and_eq_true, decide_eq_true_eq, mem_words_iff,
    sepReal_iff]

lemma sepReal_of_sepAt (v : Point) (γ : ℝ) (G : List (Grid × Grid)) (h : SepAt v γ G) :
    SepReal G := by
  refine ⟨v, fun a ha b hb => ?_⟩
  have h1 := (h a ha).1
  have h2 := (h b hb).2
  simp only [dotP, toP] at h1 h2
  linarith

lemma inside_origin : Inside ((0 : ℤ), (0 : ℤ)) ((0 : ℝ), (0 : ℝ)) := by
  intro d; cases d <;> simp [level, step]

theorem realized_iff (g : Element) : Realized g ↔ decideW g = true := by
  rw [decideW_iff]
  constructor
  · rintro ⟨p, q, ds, hp, hq, htr, hg⟩
    have hend : endCell (0, 0) ds = g.1 := by
      rw [← hg, transport_fst ds (0, 0) ident rfl]
    refine ⟨ds, ?_, hg, ?_⟩
    · rw [← hend]
      exact length_le (q - p) ds (rates_of_trace p q ds (0, 0) 0 htr)
    · exact sepReal_of_sepAt _ _ _ (sepAt_of_trace p q ds (0, 0) 0 htr)
  · rintro ⟨ds, -, hg, hs⟩
    have hend : endCell (0, 0) ds = g.1 := by
      rw [← hg, transport_fst ds (0, 0) ident rfl]
    by_cases hne : ds = []
    · subst hne
      refine ⟨(0, 0), (0, 0), [], inside_origin, ?_, ?_, hg⟩
      · rw [← hend]; exact inside_origin
      · exact inside_origin
    · obtain ⟨v, γ, hv⟩ := sepAt_of_sepReal _ hs
      obtain ⟨p, q, hp, hq, htr⟩ := sound_core ds v γ hne hv
      exact ⟨p, q, ds, hp, hend ▸ hq, htr, hg⟩

theorem final : Nonempty Solution := by
  obtain ⟨test, hc, ht⟩ := exists_test
  exact ⟨⟨test, hc, fun g _ => by rw [ht, realized_iff]⟩⟩

end HexSol

theorem OMA.solution : type_of% @OMA.S_mo_473013.main := HexSol.final
