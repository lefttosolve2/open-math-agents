import OMAStatements.S_oeis_a288509
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open OMA.S_oeis_a288509 Filter Topology
namespace EvenRewrite

inductive Block where | one | two | three deriving DecidableEq
inductive Phase where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9
  deriving DecidableEq

def q0 : Block → List Bool
  | .one => [true, false]
  | .two => [true, false, false]
  | .three => [true, false, false, false]

def subst : Block → List Block
  | .one => [.two]
  | .two => [.three]
  | .three => [.one, .one, .two]

def q1 : Phase → Phase
  | .s0 => .s1
  | .s1 => .s2
  | .s2 => .s3
  | .s3 => .s4
  | .s4 => .s5
  | .s5 => .s6
  | .s6 => .s7
  | .s7 => .s8
  | .s8 => .s9
  | .s9 => .s0

def q2 : Phase → List Block
  | .s0 => [.one, .one, .two]
  | .s1 => [.two, .two, .one]
  | .s2 => [.three, .three]
  | .s3 => [.two, .one, .one]
  | .s4 => [.three, .two]
  | .s5 => [.one, .two, .one]
  | .s6 => [.two, .three]
  | .s7 => [.three, .one, .one]
  | .s8 => [.one, .two, .two]
  | .s9 => [.two, .three, .one]

def q3 : Phase → List Block
  | .s0 => []
  | .s1 => []
  | .s2 => [.one, .one]
  | .s3 => []
  | .s4 => [.one]
  | .s5 => []
  | .s6 => []
  | .s7 => [.one]
  | .s8 => []
  | .s9 => [.three]

def extra : Phase → ℕ
  | .s0 => 0
  | .s1 => 1
  | .s2 => 1
  | .s3 => 1
  | .s4 => 0
  | .s5 => 1
  | .s6 => 1
  | .s7 => 1
  | .s8 => 0
  | .s9 => 1

def q4 : Phase → Bool
  | .s0 | .s2 | .s4 | .s6 | .s8 => true
  | _ => false

def front (p : Phase) : List Bool :=
  if q4 p then [false, false, false] else [false]

def q5 (p : Phase) : List Block :=
  if q4 p then [.one, .three] else []

def q6 (w : List Block) := w.flatMap q0

structure State where
  phase : Phase
  blocks : List Block
  ones : ℕ

def State.bits (s : State) :=
  front s.phase ++ q6 s.blocks ++ q6 (q2 s.phase) ++ List.replicate s.ones true

def State.step (s : State) : State :=
  ⟨q1 s.phase, q5 s.phase ++ s.blocks.flatMap subst ++ q3 s.phase,
    extra s.phase + s.ones⟩

theorem q7 (a z : List Bool) :
    rewrite (a ++ true :: z) = rewrite a ++ rewrite (true :: z) := by
  induction a using rewrite.induct with
  | case1 => simp [rewrite]
  | case2 b => cases b <;> simp [rewrite]
  | case3 w ih => simp [rewrite, ih]
  | case4 w ih => simp [rewrite, ih]
  | case5 w ih => simpa [rewrite] using congrArg (false :: ·) ih
  | case6 w ih => simpa [rewrite] using congrArg (true :: ·) ih

lemma q8 (t : ℕ) : rewrite (List.replicate t true) = List.replicate t true := by
  induction t with
  | zero => simp [rewrite]
  | succ t ih =>
    cases t with
    | zero => simp [rewrite]
    | succ t => simpa [List.replicate_succ, rewrite] using congrArg (true :: ·) ih

lemma q9 (a : List Bool) (t : ℕ) :
    rewrite (a ++ List.replicate t true) = rewrite a ++ List.replicate t true := by
  cases t with
  | zero => simp
  | succ t =>
    rw [List.replicate_succ, q7]
    exact congrArg (rewrite a ++ ·) (q8 (t+1))

lemma qa (p : Phase) : ∃ t, q6 (q2 p) = true :: t := by
  cases p <;> exact ⟨_, rfl⟩

lemma qb (bs : List Block) (p : Phase) :
    ∃ t, q6 bs ++ q6 (q2 p) = true :: t := by
  cases bs with
  | nil => exact qa p
  | cons k ks => cases k <;> exact ⟨_, rfl⟩

lemma qc (k : Block) :
    rewrite (q0 k) ++ [false,false] = [false,false] ++ q6 (subst k) := by
  cases k <;> simp [q0, subst, q6, rewrite]

lemma qd (p : Phase) : rewrite (q6 (q2 p)) =
    [false,false] ++ q6 (q3 p) ++ q6 (q2 (q1 p)) ++
    List.replicate (extra p) true := by
  cases p <;> simp [q6, q2, q3, q1, q0, extra, rewrite]

lemma qe (p : Phase) : rewrite (front p) ++ [false,false] =
    front (q1 p) ++ q6 (q5 p) := by
  cases p <;> simp [front, q4, q1, q5, q6, q0, rewrite]

lemma qf (bs : List Block) (p : Phase) :
    rewrite (q6 bs ++ q6 (q2 p)) =
    [false,false] ++ q6 (bs.flatMap subst) ++ q6 (q3 p) ++
    q6 (q2 (q1 p)) ++ List.replicate (extra p) true := by
  induction bs with
  | nil => simpa [q6] using qd p
  | cons k ks ih =>
    change rewrite ((q0 k ++ q6 ks) ++ q6 (q2 p)) = _
    obtain ⟨t, ht⟩ := qb ks p
    rw [List.append_assoc, ht, q7, ← ht, ih]
    simp only [q6, List.flatMap_cons, List.flatMap_append, List.append_assoc] at *
    simpa only [q6, List.append_assoc, List.replicate_append_replicate] using congrArg
      (· ++ (q6 (ks.flatMap subst) ++ q6 (q3 p) ++
        q6 (q2 (q1 p)) ++ List.replicate (extra p) true)) (qc k)

lemma qg (s : State) : rewrite s.bits = s.step.bits := by
  obtain ⟨p, bs, t⟩ := s
  obtain ⟨z, hz⟩ := qb bs p
  simp only [State.bits, State.step]
  rw [q9, List.append_assoc (front p), hz, q7, ← hz, qf]
  simp only [q6, List.flatMap_append, List.replicate_append_replicate, List.append_assoc] at *
  simpa only [q6, List.append_assoc, List.replicate_append_replicate] using congrArg
    (· ++ (q6 (bs.flatMap subst) ++ q6 (q3 p) ++
      q6 (q2 (q1 p)) ++ List.replicate (extra p) true ++ List.replicate t true))
    (qe p)

def qh : ℕ → State
  | 0 => ⟨.s0, [.two], 4⟩
  | n+1 => (qh n).step

theorem qi (n : ℕ) : word (n+6) = (qh n).bits := by
  induction n with
  | zero => simp [word, rewrite, qh, State.bits, front, q4, q6, q0, q2]
  | succ n ih => exact (congrArg rewrite ih).trans (qg _)

def sigma (v : List Block) := v.flatMap subst

def tile : ℕ → List Block → List Block
  | 0, v => v
  | n+1, v => sigma (tile n v)

def seed : List Block := [.two,.one,.one,.two]

def qj : ℕ → List Block
  | 0 => []
  | n+1 => seed ++ tile 2 (qj n)

lemma qk (k : ℕ) (u v : List Block) :
    tile k (u++v) = tile k u ++ tile k v := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tile, sigma, ih]

lemma ql (k : ℕ) : tile k [] = [] := by
  induction k <;> simp [tile, sigma, *]

lemma qm (a b : ℕ) (w : List Block) : tile (a+b) w = tile b (tile a w) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg sigma ih

lemma qn (k : ℕ) : qj (k+1) = qj k ++ tile (2*k) seed := by
  induction k with
  | zero => simp [qj, tile, sigma]
  | succ k ih =>
    rw [qj, ih, qk, ← qm, ← List.append_assoc]
    rw [← ih, Nat.mul_succ]
    rfl

lemma qo (v : List Block) : v.length ≤ (sigma v).length := by
  induction v with
  | nil => decide
  | cons k ks ih =>
    cases k <;> simp [sigma, subst] at * <;> omega

lemma qp (k : ℕ) (v : List Block) : v.length ≤ (tile k v).length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact ih.trans (qo _)

lemma qq (k : ℕ) : k ≤ (qj k).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [qn, List.length_append]
    have h := qp (2*k) seed
    have : seed.length = 4 := rfl
    omega

lemma qr {m n : ℕ} (h : m ≤ n) : ∃ tail, qj n = qj m ++ tail := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t ++ _, by rw [Nat.add_succ, qn, ht, List.append_assoc]⟩

lemma qs (p : Phase) : q4 (q1 p) = !(q4 p) := by
  cases p <;> rfl

lemma qt (k : ℕ) : q4 (qh (2*k)).phase = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Nat.mul_succ, qh, State.step, qs, Bool.not_not] using ih

lemma qu (k : ℕ) : ∃ t, (qh (2*k)).blocks = qj k ++ t := by
  induction k with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    have hf := qt k
    let s := qh (2*k)
    change s.blocks = qj k ++ t at ht
    change q4 s.phase = true at hf
    rw [Nat.mul_succ]
    change ∃ _, s.step.step.blocks = qj (k+1) ++ _
    simp only [State.step, q5, qs, hf, Bool.not_true, Bool.false_eq_true,
      if_false, if_true, List.nil_append, ht, List.flatMap_append, qj]
    refine ⟨tile 2 t ++ sigma (q3 s.phase) ++ q3 (q1 s.phase), ?_⟩
    simp only [tile, sigma, seed, subst, List.flatMap_cons, List.flatMap_nil,
                              List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

lemma qv (k m : ℕ) (h : k ≤ m) :
    ∃ t, word (2*m+6) = [false,false,false] ++ q6 (qj k) ++ t := by
  obtain ⟨v,hv⟩ := qr h
  obtain ⟨s,hs⟩ := qu m
  rw [qi, State.bits, front, qt, if_pos rfl, hs, hv]
  refine ⟨q6 v ++ q6 s ++ q6 (q2 (qh (2*m)).phase) ++ List.replicate (qh (2*m)).ones true, ?_⟩
  simp only [q6,List.flatMap_append,List.append_assoc]

def initial (n : ℕ) := (qj n).take n

lemma qw (n : ℕ) : (initial n).length = n := by
  simp [initial, min_eq_left (qq n)]

lemma qx {n m : ℕ} (h : n ≤ m) : (qj m).take n = initial n := by
  obtain ⟨t,ht⟩ := qr h
  rw [ht, List.take_append_of_le_length (qq n)]
  rfl

def qy (n : ℕ) := 4 + (q6 (initial (n-1))).length

lemma qz (v : List Block) : (q6 v).count true = v.length := by
  induction v with
  | nil => rfl
  | cons k t ih => cases k <;> simp [q6, q0] at * <;> omega

lemma qA (n : ℕ) : ∃ k t, qj (n+1) = initial n ++ k :: t := by
  have h := List.take_append_drop n (qj (n+1))
  rw [qx (Nat.le_succ n)] at h
  generalize ht : (qj (n+1)).drop n = remaining at h
  cases remaining with
  | nil =>
    have hh := congrArg List.length h
    simp only [List.append_nil, qw] at hh
    have := qq (n+1)
    omega
  | cons k t => exact ⟨k,t,h.symm⟩

lemma qB : ∃ b : ℝ, 15213/10000 ≤ b ∧ b ≤ 15214/10000 ∧ b^3=b+2 := by
  let f (x : ℝ) := x^3-x-2
  have h : (0:ℝ) ∈ f '' Set.Icc (15213/10000) (15214/10000) :=
    intermediate_value_Icc (by norm_num) (show ContinuousOn f _ from by fun_prop)
      (by constructor <;> norm_num [f])
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b,hb.1,hb.2,by dsimp [f] at he; linarith⟩

def qC (L : ℝ) (v : List Block) : ℝ :=
  (q6 v).length - L*v.length

lemma qD (L : ℝ) (u v : List Block) :
    qC L (u++v) = qC L u + qC L v := by
  simp [qC, q6, List.flatMap_append]
  ring

def g (L : ℝ) (n : ℕ) := qC L (tile n [.one])

lemma qE (n m : ℕ) (k : Block) :
    tile (n+m) [k] = tile n (tile m [k]) := by rw [Nat.add_comm, qm]

lemma qF (L : ℝ) (n : ℕ) : g L (n+3) = g L (n+1) + 2*g L n := by
  simp only [g, qE n 3, qE n 1]
  change qC L (tile n ([.one] ++ [.one] ++ [.two])) =
    qC L (tile n [.two]) + 2*qC L (tile n [.one])
  rw [qk, qk, qD, qD]
  ring

def E (b a c : ℝ) := c^2 + b*a*c+(b^2-1)*a^2

lemma qG {b L : ℝ} (hb : b^3=b+2) (hL : L*(b-1)=b) (hb0 : 3/2 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |g L n| ≤ C*(4/3)^n := by
  have hbhi : b < 8/5 := by nlinarith [sq_nonneg (b-3/2)]
  have base : g L 2 + b*g L 1 + (b^2-1)*g L 0 = 0 := by
    norm_num [g, qC, tile, sigma, subst, q6, q0]
    apply (mul_eq_zero.mp (show ((4-L)+b*(3-L)+(b^2-1)*(2-L))*(b-1)=0 by
      linear_combination hb - (b+b^2)*hL)).resolve_right (by linarith)

  have recur (n : ℕ) : g L (n+2) + b*g L (n+1) + (b^2-1)*g L n = 0 := by
    induction n with
    | zero => exact base
    | succ n ih =>
      change g L (n+3) + b*g L (n+2) + (b^2-1)*g L (n+1) = 0
      rw [qF]
      linear_combination b*ih - (g L n)*hb
  have energy (n : ℕ) : E b (g L n) (g L (n+1)) = (b^2-1)^n * E b (g L 0) (g L 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : g L (n+2) = -b*g L (n+1)-(b^2-1)*g L n := by linarith [recur n]
      change E b (g L (n+1)) (g L (n+2)) = _
      rw [h, pow_succ (b^2-1) n, mul_right_comm ((b^2-1)^n), ← ih]
      simp only [E]
      ring
  have positive (a c : ℝ) : a^2/2 ≤ E b a c := by
    dsimp [E]
    nlinarith [sq_nonneg (c+b*a/2),
      mul_nonneg (sq_nonneg a) (show 0 ≤ 3*b^2/4-3/2 by nlinarith [sq_nonneg (b-3/2)])]
  let C := 2*(E b (g L 0) (g L 1))+1
  have h0 := positive (g L 0) (g L 1)
  have hE0 : 0 ≤ E b (g L 0) (g L 1) := by nlinarith [sq_nonneg (g L 0)]
  refine ⟨C, by dsimp [C]; positivity, fun n => ?_⟩
  have hg := positive (g L n) (g L (n+1))
  rw [energy] at hg
  have hh : (b^2-1)^n ≤ ((4/3:ℝ)^2)^n :=
    pow_le_pow_left₀ (by nlinarith [sq_nonneg (b-3/2)]) (by nlinarith [sq_nonneg (b-8/5)]) _
  have hc : 2*E b (g L 0) (g L 1) ≤ C^2 := by dsimp [C]; nlinarith [sq_nonneg (E b (g L 0) (g L 1))]
  have hm := mul_le_mul_of_nonneg_right hh hE0
  have hm2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ ((4/3:ℝ)^2)^n by positivity)
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hm hm2
  have habs := sq_abs (g L n)
  nlinarith [mul_pow C ((4/3)^n) 2, abs_nonneg (g L n), show 0 ≤ C*(4/3)^n by dsimp [C]; positivity]

def qH (b : ℝ) : Block → ℝ
  | .one => 1
  | .two => b
  | .three => b^2

def mass (b : ℝ) (v : List Block) := (v.map (qH b)).sum

lemma qI (b : ℝ) (u v : List Block) : mass b (u++v) = mass b u + mass b v := by
  simp [mass,List.map_append,List.sum_append]

lemma qJ {b : ℝ} (h : b^3=b+2) (v : List Block) : mass b (sigma v)=b*mass b v := by
  induction v with
  | nil => simp [sigma,mass]
  | cons k t ih =>
    change mass b (subst k ++ sigma t) = _
    rw [qI,ih]
    cases k <;> simp [mass,qH,subst] <;> nlinarith

lemma qK {b : ℝ} (h : b^3=b+2) (n : ℕ) (v : List Block) :
    mass b (tile n v) = b^n * mass b v := by
  induction n with
  | zero => simp [tile]
  | succ n ih => rw [tile,qJ h,ih,pow_succ]; ring

lemma qL {b : ℝ} (hb : 3/2 ≤ b) (hu : b ≤ 8/5) (v : List Block) :
    mass b v ≤ 3*v.length := by
  have hb2 : b^2 ≤ 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 8/5-b) (by linarith : 0 ≤ 8/5+b)]
  induction v with
  | nil => simp [mass]
  | cons k t ih => cases k <;> simp [mass,qH] at * <;> linarith

lemma qM {b : ℝ} (h : b^3=b+2) (hb : 3/2 ≤ b) (hu : b ≤ 8/5) (n : ℕ) (k : Block) :
    (3/2 : ℝ)^n ≤ 3*(tile n [k]).length := by
  have h0 : 1 ≤ mass b [k] := by cases k <;> simp [mass,qH] <;> nlinarith [sq_nonneg (b-1), le_abs_self b]
  have h1 := qL hb hu (tile n [k])
  rw [qK h] at h1
  have h2 : 0 ≤ b^n := pow_nonneg (by linarith) _
  exact (pow_le_pow_left₀ (by norm_num) hb n).trans
    ((le_mul_of_one_le_right h2 h0).trans h1)

lemma qN {b L C : ℝ} (h : b^3=b+2) (hb : 3/2 ≤ b) (hu : b ≤ 8/5) (hc : 0 < C)
    (hg : ∀ n : ℕ, |g L n| ≤ C*(4/3)^n) (n : ℕ) (k : Block) :
    |qC L (tile n [k])| ≤ (6*C*(8/9)^n) * (tile n [k]).length := by
  have hh : |qC L (tile n [k])| ≤ 2*C*(4/3)^n := by
    cases k with
    | one => exact (hg n).trans (by nlinarith [show 0 < (4/3:ℝ)^n by positivity])
    | two =>
      have t := hg (n+1)
      rw [g,qE,pow_add] at t
      change |qC L (tile n [.two])| ≤ _ at t
      norm_num at t
      nlinarith [show 0 < C*(4/3:ℝ)^n by positivity]
    | three =>
      have t := hg (n+2)
      rw [g,qE,pow_add] at t
      change |qC L (tile n [.three])| ≤ _ at t
      norm_num at t
      nlinarith [show 0 < C*(4/3:ℝ)^n by positivity]
  have low := qM h hb hu n k
  have hf := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*C*(8/9:ℝ)^n by positivity)
  have hp : ((8/9:ℝ)^n)*(3/2)^n = (4/3)^n := by rw [← mul_pow]; norm_num
  calc
    _ ≤ 2*C*(4/3)^n := hh
    _ = 2*C*(8/9)^n*(3/2)^n := by linear_combination -(2*C)*hp
    _ ≤ _ := by linarith

lemma qO (m k : ℕ) :
    qj (m+k) = qj k ++ tile (2*k) (qj m) := by
  induction k with
  | zero => simp [qj,tile]
  | succ k ih =>
    change seed ++ tile 2 (qj (m+k)) =
      (seed ++ tile 2 (qj k)) ++ tile (2*(k+1)) (qj m)
    rw [ih,qk,← qm, Nat.mul_succ,List.append_assoc]

lemma qP (v : List Block) : (q6 v).length ≤ 4*v.length := by
  induction v with
  | nil => decide
  | cons k t ih => cases k <;> simp [q0,q6] at * <;> omega

lemma qQ {L : ℝ} (hl : 0 ≤ L) (hu : L ≤ 4) (v : List Block) :
    |qC L v| ≤ 4*v.length := by
  have h : ((q6 v).length : ℝ) ≤ 4*v.length := by exact_mod_cast qP v
  rw [abs_le]
  simp only [qC]
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ 4-L by linarith) (Nat.cast_nonneg v.length),
    mul_nonneg hl (Nat.cast_nonneg v.length), (show 0 ≤ ((q6 v).length:ℝ) by positivity)]

def qR (k : ℕ) :=
  (tile k [.one]).length + (tile k [.two]).length + (tile k [.three]).length

lemma qS (k : ℕ) (a : Block) : (tile k [a]).length ≤ qR k := by
  cases a <;> dsimp [qR] <;> omega

lemma qT {k : ℕ} {e L : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L) (hLu : L ≤ 4)
    (h : ∀ a : Block, |qC L (tile k [a])| ≤ e*(tile k [a]).length)
    (v : List Block) (n : ℕ) :
    |qC L ((tile k v).take n)| ≤ e*((tile k v).take n).length + 4*qR k := by
  induction v generalizing n with
  | nil => simp [ql,qC,q6]
  | cons a t ih =>
    have ha : tile k (a::t) = tile k [a] ++ tile k t := qk k [a] t
    rw [ha]
    by_cases hn : n ≤ (tile k [a]).length
    · rw [List.take_append_of_le_length hn]
      have hlen : ((tile k [a]).take n).length ≤ qR k :=
        (by simp : ((tile k [a]).take n).length ≤ (tile k [a]).length).trans (qS _ _)
      have hs := qQ hL hLu ((tile k [a]).take n)
      have hh : (((tile k [a]).take n).length : ℝ) ≤ qR k := by exact_mod_cast hlen
      nlinarith [mul_nonneg he (Nat.cast_nonneg ((tile k [a]).take n).length)]
    · rw [List.take_append,List.take_of_length_le (Nat.le_of_not_ge hn)]
      rw [qD,List.length_append,Nat.cast_add]
      have hb := abs_add_le (qC L (tile k [a])) (qC L ((tile k t).take (n-(tile k [a]).length)))
      linarith [ih (n-(tile k [a]).length),h a]

lemma qU {e L : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L) (hLu : L ≤ 4) (k : ℕ)
    (h : ∀ a : Block, |qC L (tile (2*k) [a])| ≤ e*(tile (2*k) [a]).length) :
    ∃ D : ℝ, ∀ n : ℕ, (qj k).length ≤ n → |qC L (initial n)| ≤ e*n+D := by
  refine ⟨4*(qj k).length + 4*qR (2*k), fun n hn => ?_⟩
  have hkn : k ≤ n := (qq k).trans hn
  have hs : initial n = qj k ++ (tile (2*k) (qj (n-k))).take (n-(qj k).length) := by
    rw [initial, show n = (n-k)+k from by omega, qO, List.take_append]
    simp only [Nat.sub_add_cancel hkn, List.take_of_length_le hn]
  have hh := congrArg List.length hs
  simp only [qw,List.length_append] at hh
  rw [hs,qD]
  have hlen : (((tile (2*k) (qj (n-k))).take (n-(qj k).length)).length : ℝ) ≤ n := by
    exact_mod_cast (by omega : ((tile (2*k) (qj (n-k))).take (n-(qj k).length)).length ≤ n)
  have b := qT he hL hLu h (qj (n-k)) (n-(qj k).length)
  have c := qQ hL hLu (qj k)
  have ab := abs_add_le (qC L (qj k))
    (qC L ((tile (2*k) (qj (n-k))).take (n-(qj k).length)))
  linarith [mul_le_mul_of_nonneg_left hlen he]

lemma qV (w : List Block) : 2*w.length ≤ (q6 w).length := by
  induction w with
  | nil => decide
  | cons k t ih => cases k <;> simp [q6,q0] at * <;> omega

theorem qW {b L : ℝ} (hb : b^3=b+2) (hL : L*(b-1)=b)
    (hblo : 3/2 < b) (hbhi : b ≤ 8/5) (hlo : 0 ≤ L) (hhi : L ≤ 4) :
    Tendsto (fun n : ℕ => (qy n : ℝ)/n) atTop (𝓝 L) := by
  obtain ⟨C,hC,hg⟩ := qG hb hL hblo
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  have ht : Tendsto (fun k : ℕ => 6*C*(8/9:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 8/9)
      (by norm_num : (8/9:ℝ) < 1)).const_mul (6*C)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_lt_const (by linarith : 0 < eps/2))
  have tiles (a : Block) : |qC L (tile (2*k) [a])| ≤ eps/2 * (tile (2*k) [a]).length := by
    exact (qN hb hblo.le hbhi hC hg (2*k) a).trans <|
      mul_le_mul_of_nonneg_right (hk _ (by omega : k ≤ 2*k)).le (Nat.cast_nonneg _)
  obtain ⟨D,hD⟩ := qU (by positivity) hlo hhi k tiles
  obtain ⟨M,hM⟩ := exists_nat_gt ((D+4+|L|)/(eps/2))
  refine ⟨max (M+1) ((qj k).length+1), fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hMle : (M:ℝ) ≤ n := by exact_mod_cast (by omega : M ≤ n)
  have hc : D+4+|L| < (eps/2)*(n:ℝ) := by
    have hh := (div_lt_iff₀ (by positivity : 0 < eps/2)).mp hM
    nlinarith [mul_le_mul_of_nonneg_left hMle (by positivity : 0 ≤ eps/2)]
  have err := hD (n-1) (by omega)
  simp only [qC, qw] at err
  have hn1 : (((n-1:ℕ):ℝ)) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  rw [hn1] at err
  rw [Real.dist_eq, abs_lt]
  change -eps < (qy n : ℝ)/n-L ∧ (qy n : ℝ)/n-L < eps
  have he : ((qy n : ℕ):ℝ) = 4 + (q6 (initial (n-1))).length := by
    simp only [qy,Nat.cast_add,Nat.cast_ofNat]
  rw [he]
  have hneg := (abs_le.mp err).1
  have hpos := (abs_le.mp err).2
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hnr]
    nlinarith [neg_abs_le L]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hnr]
    nlinarith [le_abs_self L]

lemma qX (k : ℕ) : ∃ b, initial (k+1) = initial k ++ [b] := by
  obtain ⟨b,t,h⟩ := qA k
  refine ⟨b,?_⟩
  change (List.take (k+1) (qj (k+1))) = _
  rw [h,List.take_append,qw,List.take_of_length_le (by rw [qw]; omega)]
  simp

def qY (k : ℕ) := 3 + (q6 (initial k)).length - k

lemma qZ (k : ℕ) : qY k + k = 3+(q6 (initial k)).length := by
  have h := qV (initial k)
  rw [qw] at h
  unfold qY
  omega

lemma z0 (k : ℕ) : k+3 ≤ qY k ∧ qY k ≤ 3*k+3 := by
  have h := qZ k
  have hlo := qV (initial k)
  have hhi := qP (initial k)
  rw [qw] at hlo hhi
  omega

lemma z1 {k : ℕ} {b : Block} (h : initial (k+1) = initial k ++ [b]) :
    qY (k+1) + 1 = qY k + (q0 b).length := by
  have hv := qZ (k+1)
  rw [h] at hv
  simp only [q6,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append] at hv
  have hu := qZ k
  unfold q6 at hu
  omega

noncomputable def z2 (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, n ≤ qY k from ⟨n,(by omega : n ≤ n+3).trans (z0 n).1⟩)

lemma z3 (n : ℕ) : n ≤ qY (z2 n) := by unfold z2; exact Nat.find_spec (p:=fun k => n ≤ qY k) _
lemma z4 {n k : ℕ} (h : k < z2 n) : qY k < n :=
  by unfold z2 at h; exact Nat.lt_of_not_ge (Nat.find_min (p:=fun k => n ≤ qY k) _ h)

lemma z5 (n : ℕ) : z2 n ≤ n := Nat.find_min' _ ((by omega : n ≤ n+3).trans (z0 n).1)

lemma z6 : Tendsto z2 atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (3*b+4)] with n hn
  have := (z3 n).trans (z0 (z2 n)).2
  omega

noncomputable def z7 (n : ℕ) := n+z2 n

lemma z8 (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3) :
    ∀ᶠ t : ℕ in atTop, IsPosition false (word (2*t)) n (z7 n) := by
  have hm : z2 n = 0 := Nat.le_zero.mp (Nat.find_min' _ (show n ≤ qY 0 from by simpa [qY,initial,qj,q6] using hu))
  rw [show z7 n = n by simp [z7,hm],eventually_atTop]
  refine ⟨3, fun t ht => ?_⟩
  obtain ⟨u,hu'⟩ := qv 0 (t-3) (by omega)
  rw [show 2*t = 2*(t-3)+6 by omega, hu']
  have hh : n=1 ∨ n=2 ∨ n=3 := by omega
  rcases hh with rfl|rfl|rfl <;> simp [IsPosition,qj,q6]

lemma z9 (k : ℕ) : 3+(q6 (initial k)).count false = qY k := by
  have hc : ∀ v : List Bool, v.count true+v.count false=v.length := by
    intro v
    induction v with
    | nil => rfl
    | cons b v ih => cases b <;> simp only [List.count_cons, List.length_cons] <;> simp <;> omega
  have h := hc (q6 (initial k))
  rw [qz,qw] at h
  have hh := qZ k
  omega

lemma za (u z : List Bool) : IsPosition false (u++false::z) (u.count false+1) (u.length+1) := by
  refine ⟨by omega, by simp, ?_⟩
  rw [List.take_append,List.take_of_length_le (Nat.le_succ _)]
  simp

lemma zb (n k : ℕ) (hm : z2 n = k+1) :
    ∀ᶠ t : ℕ in atTop, IsPosition false (word (2*t)) n (z7 n) := by
  obtain ⟨b,v,hb⟩ := qA k
  have hbi : initial (k+1) = initial k ++ [b] := by
    change ((qj (k+1)).take (k+1)) = _
    rw [hb,List.take_append,qw,List.take_of_length_le (by rw [qw];omega)]
    simp
  have hmin : qY k < n := z4 (by omega : k < z2 n)
  have hmax := z3 n
  rw [hm] at hmax
  have hstep := z1 hbi
  let j := n - qY k
  have hj : 0 < j := by dsimp [j]; omega
  have hjmax : j < (q0 b).length := by dsimp [j]; omega
  have hdig : q0 b = [true] ++ List.replicate ((q0 b).length-1) false := by cases b <;> rfl
  let u := [false,false,false] ++ q6 (initial k) ++ [true] ++ List.replicate (j-1) false
  have huc : u.count false+1=n := by
    simp [u,List.count_append]
    have hh := z9 k
    dsimp [j]; omega
  have hul : u.length+1=z7 n := by
    simp [u,z7,hm]
    have hh := qZ k
    dsimp [j]; omega
  rw [eventually_atTop]
  refine ⟨k+4,fun t ht => ?_⟩
  obtain ⟨v',hv⟩ := qv (k+1) (t-3) (by omega)
  have htrue : (q0 b).length-1 = (j-1) + 1 + ((q0 b).length-1-j) := by omega
  rw [show 2*t=2*(t-3)+6 by omega, hv,hb, ← hul, ← huc]
  have hbits : q6 (initial k ++ b :: v) = q6 (initial k) ++ q0 b ++ q6 v := by simp [q6,List.flatMap_append,List.append_assoc]
  rw [hbits,hdig]
  have hRep : List.replicate ((q0 b).length-1) false =
      List.replicate (j-1) false ++ false :: List.replicate ((q0 b).length-1-j) false := by
    rw [← List.replicate_succ, List.replicate_append_replicate]
    congr 1
    omega
  rw [hRep]
  simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using
    (za u (List.replicate ((q0 b).length-1-j) false ++ q6 v ++ v'))

lemma zc (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ t : ℕ in atTop, IsPosition false (word (2*t)) n (z7 n) := by
  cases hm : z2 n with
  | zero =>
    exact z8 n hn (by have h := z3 n; rw [hm] at h; exact h)
  | succ k => exact zb n k hm

lemma zd {n : ℕ} (hm : 0 < z2 n) :
    qy (z2 n) ≤ n+z2 n ∧ n+z2 n ≤ qy (z2 n)+3 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hlow := z4 (by omega : k < z2 n)
  have hhi := z3 n
  rw [hk] at hhi ⊢
  obtain ⟨b,hb⟩ := qX k
  have h := z1 hb
  have hh := qZ k
  have hlen : (q0 b).length ≤ 4 := by cases b <;> decide
  simp only [Nat.succ_eq_add_one,qy,Nat.add_sub_cancel] at hhi ⊢
  omega

lemma ze {b L : ℝ} (hb : b^3=b+2) (hL : L*(b-1)=b)
    (hblo : 3/2 < b) (hbhi : b ≤ 8/5) (hlo : 1 < L) (hhi : L ≤ 4) :
    Tendsto (fun n : ℕ => (z7 n : ℝ)/n) atTop (𝓝 b) := by
  have h1 := (qW hb hL hblo hbhi (by linarith) hhi).comp z6
  have ho : Tendsto (fun n : ℕ => (qy (z2 n):ℝ)/(z2 n:ℝ) - 1)
      atTop (𝓝 (L-1)) := h1.sub_const 1
  have hi : Tendsto (fun n : ℕ => ((z2 n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp z6)
  have hu := ho.add (hi.const_mul 3)
  have hbnd : ∀ᶠ n : ℕ in atTop,
      (qy (z2 n):ℝ)/(z2 n:ℝ) - 1 ≤ (n:ℝ)/(z2 n:ℝ) ∧
      (n:ℝ)/(z2 n:ℝ) ≤ (qy (z2 n):ℝ)/(z2 n:ℝ) - 1 + 3*((z2 n:ℝ))⁻¹ := by
    filter_upwards [z6.eventually_ge_atTop 1] with n hn
    have hpos : 0 < (z2 n : ℝ) := by exact_mod_cast hn
    obtain ⟨lo,hi⟩ := zd hn
    have l : (qy (z2 n) : ℝ) ≤ n + (z2 n:ℝ) := by exact_mod_cast lo
    have u : (n:ℝ) + (z2 n:ℝ) ≤ qy (z2 n) + 3 := by exact_mod_cast hi
    constructor <;> (field_simp [hpos.ne']; linarith)
  have hrat : Tendsto (fun n : ℕ => (n:ℝ)/(z2 n:ℝ)) atTop (𝓝 (L-1)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ho (by simpa using hu) (hbnd.mono fun _ => And.left)
      (hbnd.mono fun _ => And.right)
  have hlim := (hrat.inv₀ (by linarith : L-1 ≠ 0)).const_add 1
  have hv : 1+(L-1)⁻¹=b := by field_simp [show L-1 ≠ 0 by linarith]; nlinarith
  rw [hv] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [z7,Nat.cast_add,inv_div,add_div,div_self hp.ne']

theorem zf :
    ∃ a : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n →
      ∀ᶠ t : ℕ in atTop, IsPosition false (word (2*t)) n (a n)) ∧
    ∃ m : ℝ, 152/100 ≤ m ∧ m < 153/100 ∧
      Tendsto (fun n : ℕ => (a n : ℝ)/n) atTop (𝓝 m) ∧
      ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ)/n ∧ m - (a n : ℝ)/n < 1 := by
  obtain ⟨b,h1,h2,hb⟩ := qB
  let L := b/(b-1)
  have hpos : 0 < b-1 := by linarith
  have hL : L*(b-1)=b := div_mul_cancel₀ _ hpos.ne'
  have hLlo : 1 < L := by apply (lt_div_iff₀ hpos).mpr; linarith
  have hLhi : L ≤ 4 := by apply (div_le_iff₀ hpos).mpr; linarith
  refine ⟨z7,zc,b,by linarith,by linarith,
    ze hb hL (by linarith) (by linarith) hLlo hLhi,?_⟩
  intro n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : (z2 n:ℝ) ≤ n := by exact_mod_cast z5 n
  have hl : 1 ≤ (z7 n:ℝ)/n := by
    apply (le_div_iff₀ hp).mpr
    simp [z7]
  have hu : (z7 n:ℝ)/n ≤ 2 := by
    apply (div_le_iff₀ hp).mpr
    simp only [z7,Nat.cast_add]
    linarith
  constructor <;> linarith
end EvenRewrite

theorem OMA.solution : type_of% @OMA.S_oeis_a288509.main := EvenRewrite.zf
