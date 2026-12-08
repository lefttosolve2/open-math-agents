import OMAStatements.S_mo_115639
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases
import Mathlib.Topology.Constructible
import Mathlib.Topology.Constructions
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Irreducible
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace

namespace MO115639Cert

/-- Binary exponentiation via `Nat.mul` (depth at most 9, zero `Nat.decEq`). -/
def fastPow (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
      bif Nat.ble n 1 then (bif Nat.beq n 0 then 1 else b)
      else
        let p := fastPow b fuel (Nat.div n 2)
        let p2 := Nat.mul p p
        bif Nat.beq (Nat.mod n 2) 0 then p2 else Nat.mul p2 b

lemma fastPow_eq (b : ℕ) : ∀ fuel n, n < 2 ^ fuel → fastPow b fuel n = b ^ n
  | 0, n, hn => by
      have h0 : n = 0 := by change n < 1 at hn; omega
      rw [h0]; simp [fastPow]
  | _ + 1, 0, _ => rfl
  | _ + 1, 1, _ => (pow_one b).symm
  | fuel + 1, n' + 2, hn => by
      set n := n' + 2
      have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have ih := fastPow_eq b fuel (n / 2) hlt
      have hble : Nat.ble n 1 = false := by
        by_contra h; exact absurd (Nat.le_of_ble_eq_true (Bool.eq_true_of_not_eq_false h)) (by omega)
      unfold fastPow; rw [hble, cond_false]
      change (bif Nat.beq (n % 2) 0 then fastPow b fuel (n / 2) * fastPow b fuel (n / 2)
        else fastPow b fuel (n / 2) * fastPow b fuel (n / 2) * b) = b ^ n
      rw [ih, ← pow_add]
      by_cases hm : n % 2 = 0
      · rw [show (n % 2).beq 0 = true by rw [hm]; rfl, cond_true]; congr 1; omega
      · have h1 : n % 2 = 1 := by omega
        rw [show (n % 2).beq 0 = false by rw [h1]; rfl, cond_false, ← pow_succ]; congr 1; omega

def lane (r s : ℕ) : ℕ := (s / 8192 ^ r) % 8192

def uCoeff (u k : ℕ) : ℕ := (u / 8 ^ k) % 8

/-- Binary divide-and-conquer dot product: `∑_{i < len} uCoeff u i * f (base + i)` (depth 9!). -/
def dotRange (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | _ + 1, _, 0, _ => 0
  | _ + 1, base, 1, u =>
      let d := Nat.mod u 8
      bif Nat.beq d 0 then 0 else Nat.mul d (f base)
  | fuel + 1, base, len, u =>
      let h := Nat.div len 2
      Nat.add (dotRange f fuel base h u)
        (dotRange f fuel (Nat.add base h) (Nat.sub len h) (Nat.div u (Nat.pow 8 h)))

/-- Single-lane mod-5 check (depth 1). -/
def laneOk (target idx s : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.mod s 8192) 5) (bif Nat.beq idx target then 1 else 0)

/-- 4-way divide-and-conquer lane check (depth 5, zero `Nat.decEq`). -/
def checkLanesRange (target : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, idx, len, s =>
      bif Nat.ble len 3 then
        bif Nat.ble len 1 then (bif Nat.beq len 0 then true else laneOk target idx s)
        else bif Nat.beq len 2 then
          bif laneOk target idx s then laneOk target (Nat.add idx 1) (Nat.div s 8192) else false
        else
          bif laneOk target idx s then
            let s1 := Nat.div s 8192
            bif laneOk target (Nat.add idx 1) s1 then
              laneOk target (Nat.add idx 2) (Nat.div s1 8192)
            else false
          else false
      else
        let h := Nat.div len 2
        let q1 := Nat.div h 2
        let sh := Nat.div s (fastPow 8192 9 h)
        let rlen := Nat.sub len h
        let q2 := Nat.div rlen 2
        bif checkLanesRange target fuel idx q1 s then
          bif checkLanesRange target fuel (Nat.add idx q1) (Nat.sub h q1)
              (Nat.div s (fastPow 8192 9 q1)) then
            bif checkLanesRange target fuel (Nat.add idx h) q2 sh then
              checkLanesRange target fuel (Nat.add (Nat.add idx h) q2) (Nat.sub rlen q2)
                (Nat.div sh (fastPow 8192 9 q2))
            else false
          else false
        else false

/-- Binary divide-and-conquer column packer: `∑_{i < len} (M (base + i) col % 5) * 8192^i` (depth 9!). -/
def packColRange (M : ℕ → ℕ × ℕ × ℕ → ℕ) (col : ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, base, 1 => Nat.mod (M base col) 5
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | _ + 1, base, 1 => Nat.mod (M base col) 5
  | fuel + 1, base, len =>
      let h := Nat.div len 2
      Nat.add (packColRange M col fuel base h)
        (Nat.mul (Nat.pow 8192 h) (packColRange M col fuel (Nat.add base h) (Nat.sub len h)))

/-- Compact binary array (lookup depth 9!). -/
inductive BArr (α : Type) where
  | empty : BArr α
  | leaf : α → BArr α
  | fork : ℕ → BArr α → BArr α → BArr α

def BArr.getD {α : Type} (d : α) : BArr α → ℕ → α
  | .empty, _ => d
  | .leaf v, _ => v
  | .fork h l r, i => bif Nat.ble (Nat.add i 1) h then l.getD d i else r.getD d (Nat.sub i h)

def BArr.map {α β : Type} (f : α → β) : BArr α → BArr β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .fork h l r => .fork h (l.map f) (r.map f)

def BArr.all {α : Type} (f : α → Bool) : BArr α → Bool
  | .empty => true
  | .leaf v => f v
  | .fork _ l r => bif l.all f then r.all f else false

lemma BArr.getD_map {α β : Type} (d : α) (f : α → β) :
    ∀ (t : BArr α) (i : ℕ), (t.map f).getD (f d) i = f (t.getD d i)
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .fork h l r, i => by
      simp only [BArr.map, BArr.getD]
      cases Nat.ble (Nat.add i 1) h <;> simp [BArr.getD_map]

lemma BArr.all_getD {α : Type} (d : α) (f : α → Bool) (hd : f d = true) :
    ∀ (t : BArr α) (i : ℕ), t.all f = true → f (t.getD d i) = true
  | .empty, _, _ => hd
  | .leaf _, _, h => h
  | .fork h l r, i, hall => by
      simp only [BArr.all] at hall
      cases hl : l.all f <;> rw [hl] at hall <;> simp only [cond_false, cond_true] at hall
      · cases hall
      simp only [BArr.getD]
      cases Nat.ble (Nat.add i 1) h <;> simp [BArr.all_getD d f hd _ _ hl, BArr.all_getD d f hd _ _ hall]

def BArr.force : BArr ℕ → Bool
  | .empty => true
  | .leaf n => Nat.ble 0 n
  | .fork _ _ _ => true

def BArr.mapStrict {α : Type} (f : α → ℕ) : BArr α → BArr ℕ
  | .empty => .empty
  | .leaf v =>
      let n := f v
      bif Nat.beq n 0 then .leaf 0 else .leaf n
  | .fork h (.fork h1 l1 r1) (.fork h2 l2 r2) =>
      let a1 := l1.mapStrict f
      let b1 := r1.mapStrict f
      let a2 := l2.mapStrict f
      let b2 := r2.mapStrict f
      bif a1.force then
        bif b1.force then
          bif a2.force then
            bif b2.force then .fork h (.fork h1 a1 b1) (.fork h2 a2 b2) else .empty
          else .empty
        else .empty
      else .empty
  | .fork h l r =>
      let a := l.mapStrict f
      let b := r.mapStrict f
      bif a.force then bif b.force then .fork h a b else .empty else .empty

private lemma BArr.force_eq_true (t : BArr ℕ) : t.force = true := by
  cases t with
  | empty => rfl
  | leaf n => exact Nat.ble_eq.mpr (Nat.zero_le n)
  | fork _ _ _ => rfl

lemma BArr.mapStrict_eq {α : Type} (f : α → ℕ) :
    ∀ t : BArr α, t.mapStrict f = t.map f
  | .empty => rfl
  | .leaf v => by
      simp only [BArr.mapStrict, BArr.map]
      cases h : Nat.beq (f v) 0
      · rfl
      · simp [Nat.eq_of_beq_eq_true h]
  | .fork h (.fork h1 l1 r1) (.fork h2 l2 r2) => by
      simp only [BArr.mapStrict, BArr.force_eq_true, cond_true, BArr.map,
        BArr.mapStrict_eq f l1, BArr.mapStrict_eq f r1,
        BArr.mapStrict_eq f l2, BArr.mapStrict_eq f r2]
  | .fork h .empty r => by
      simp only [BArr.mapStrict, BArr.force_eq_true, cond_true, BArr.map, BArr.mapStrict_eq f r]
  | .fork h (.leaf v) r => by
      have hv := BArr.mapStrict_eq f (.leaf v)
      simp only [BArr.mapStrict, BArr.map] at hv
      simp only [BArr.mapStrict, BArr.force_eq_true, cond_true, BArr.map, hv, BArr.mapStrict_eq f r]
  | .fork h (.fork h1 l1 r1) .empty => by
      simp only [BArr.mapStrict, BArr.force_eq_true, cond_true, BArr.map,
        BArr.mapStrict_eq f (.fork h1 l1 r1)]
  | .fork h (.fork h1 l1 r1) (.leaf v) => by
      have hv := BArr.mapStrict_eq f (.leaf v)
      simp only [BArr.mapStrict, BArr.map] at hv
      simp only [BArr.mapStrict, BArr.force_eq_true, cond_true, BArr.map, hv,
        BArr.mapStrict_eq f (.fork h1 l1 r1)]

/-- Single-pass 4-way tree dot product (depth 5 for `m = 280`). -/
def dotArr : BArr ℕ → ℕ → ℕ
  | .empty, _ => 0
  | .leaf cp, u =>
      let d := Nat.mod u 8
      bif Nat.beq d 0 then 0 else Nat.mul d cp
  | .fork h (.fork h1 l1 r1) (.fork h2 l2 r2), u =>
      let uh := Nat.div u (fastPow 8 9 h)
      Nat.add
        (Nat.add (dotArr l1 u) (dotArr r1 (Nat.div u (fastPow 8 9 h1))))
        (Nat.add (dotArr l2 uh) (dotArr r2 (Nat.div uh (fastPow 8 9 h2))))
  | .fork h l r, u =>
      Nat.add (dotArr l u) (dotArr r (Nat.div u (fastPow 8 9 h)))

private lemma dotArr_fork (h : ℕ) (l r : BArr ℕ) (u : ℕ) :
    dotArr (.fork h l r) u = dotArr l u + dotArr r (u / fastPow 8 9 h) := by
  cases l with
  | empty => rfl
  | leaf _ => rfl
  | fork h1 l1 r1 =>
    cases r with
    | empty => rfl
    | leaf _ => rfl
    | fork h2 l2 r2 =>
      change (dotArr l1 u + dotArr r1 (u / fastPow 8 9 h1)) +
          (dotArr l2 (u / fastPow 8 9 h) + dotArr r2 (u / fastPow 8 9 h / fastPow 8 9 h2)) = _
      rw [dotArr_fork h1 l1 r1 u, dotArr_fork h2 l2 r2 (u / fastPow 8 9 h)]
termination_by sizeOf l + sizeOf r

def checkBatch (m : ℕ) (cps : BArr ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | _ + 1, j, [u] =>
      let s := dotArr cps u
      bif Nat.beq s 0 then false else checkLanesRange j 6 0 m s
  | fuel + 1, j, us =>
      let h := Nat.div us.length 2
      bif checkBatch m cps fuel j (us.take h) then
        checkBatch m cps fuel (Nat.add j h) (us.drop h)
      else false

def colIn388 (c : ℕ × ℕ × ℕ) : Bool :=
  bif Nat.ble (Nat.add c.1 1) 4 then
    bif Nat.ble (Nat.add c.2.1 1) 9 then Nat.ble (Nat.add c.2.2 1) 9 else false
  else false

/-- Exact no-carry lane additivity when every lane stays `< 8192`. -/
lemma lane_add_of_lt {a b : ℕ} (hall : ∀ q, lane q a + lane q b < 8192) (r : ℕ) :
    lane r (a + b) = lane r a + lane r b := by
  have hmod_lt : a % 8192 ^ r + b % 8192 ^ r < 8192 ^ r := by
    induction r with
    | zero => omega
    | succ q ih =>
      have hq := hall q
      simp only [lane] at hq
      have hsplit : ∀ x : ℕ,
          x % 8192 ^ (q + 1) = x % 8192 ^ q + 8192 ^ q * ((x / 8192 ^ q) % 8192) := by
        intro x
        have h1 := (Nat.div_add_mod x (8192 ^ q)).symm
        have h2 := (Nat.div_add_mod (x / 8192 ^ q) 8192).symm
        have hlt : x % 8192 ^ q + 8192 ^ q * ((x / 8192 ^ q) % 8192) < 8192 ^ (q + 1) := by
          have hr1 : x % 8192 ^ q < 8192 ^ q := Nat.mod_lt _ (by positivity)
          have hr2 : (x / 8192 ^ q) % 8192 ≤ 8191 := by omega
          have hm : 8192 ^ q * ((x / 8192 ^ q) % 8192) ≤ 8192 ^ q * 8191 :=
            Nat.mul_le_mul_left _ hr2
          have hp : 8192 ^ (q + 1) = 8192 ^ q + 8192 ^ q * 8191 := by ring
          linarith
        have heq : x = (x % 8192 ^ q + 8192 ^ q * ((x / 8192 ^ q) % 8192)) +
            ((x / 8192 ^ q) / 8192) * 8192 ^ (q + 1) := by
          calc x = 8192 ^ q * (x / 8192 ^ q) + x % 8192 ^ q := h1
            _ = 8192 ^ q * (8192 * ((x / 8192 ^ q) / 8192) + (x / 8192 ^ q) % 8192) +
                  x % 8192 ^ q := by congr 2
            _ = _ := by ring
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [hsplit a, hsplit b]
      have hle : (a / 8192 ^ q) % 8192 + (b / 8192 ^ q) % 8192 ≤ 8191 := by omega
      have hmul : 8192 ^ q * ((a / 8192 ^ q) % 8192 + (b / 8192 ^ q) % 8192) ≤
          8192 ^ q * 8191 := Nat.mul_le_mul_left _ hle
      have hp : 8192 ^ (q + 1) = 8192 ^ q + 8192 ^ q * 8191 := by ring
      linarith
  have hdiv : (a + b) / 8192 ^ r = a / 8192 ^ r + b / 8192 ^ r := by
    have ha := (Nat.div_add_mod a (8192 ^ r)).symm
    have hb := (Nat.div_add_mod b (8192 ^ r)).symm
    have hp : 0 < 8192 ^ r := by positivity
    have hsum : a + b = (a % 8192 ^ r + b % 8192 ^ r) +
        (a / 8192 ^ r + b / 8192 ^ r) * 8192 ^ r := by
      calc a + b = (8192 ^ r * (a / 8192 ^ r) + a % 8192 ^ r) +
              (8192 ^ r * (b / 8192 ^ r) + b % 8192 ^ r) := by congr 1
        _ = _ := by ring
    rw [hsum, Nat.add_mul_div_right _ _ hp, Nat.div_eq_zero_iff.mpr (Or.inr hmod_lt), zero_add]
  have hr := hall r
  simp only [lane] at hr ⊢
  rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt hr]

lemma lane_mul_digit {d cp : ℕ} (hd : d ≤ 7) (hcp : ∀ q, lane q cp ≤ 4) :
    ∀ r, lane r (d * cp) = d * lane r cp := by
  induction d with
  | zero => intro r; simp [lane]
  | succ d ih =>
    have hd' : d ≤ 7 := by omega
    intro r
    rw [Nat.succ_mul, lane_add_of_lt (fun q => by rw [ih hd' q]; have h1 := Nat.mul_le_mul hd' (hcp q); have h2 := hcp q; omega), ih hd' r]
    ring

lemma lane_packColRange (M : ℕ → ℕ × ℕ × ℕ → ℕ) (col : ℕ × ℕ × ℕ) :
    ∀ fuel base len, len ≤ 2 ^ fuel →
      (packColRange M col fuel base len < 8192 ^ len) ∧
      ∀ r, lane r (packColRange M col fuel base len) =
        if r < len then (M (base + r) col) % 5 else 0
  | _, _, 0, _ => by
      have hv : ∀ f b, packColRange M col f b 0 = 0 := fun f b => by cases f <;> rfl
      simp [hv, lane]
  | _, base, 1, _ => by
      have hv : ∀ f, packColRange M col f base 1 = M base col % 5 := fun f => by cases f <;> rfl
      simp only [hv, pow_one]
      refine ⟨by omega, fun r => ?_⟩
      cases r with
      | zero => simp only [lane, pow_zero, Nat.div_one, zero_lt_one, ite_true, add_zero]; omega
      | succ r' =>
        have hlt : M base col % 5 < 8192 ^ (r' + 1) :=
          lt_of_lt_of_le (by omega : M base col % 5 < 8192 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega))
        simp [lane, Nat.div_eq_zero_iff.mpr (Or.inr hlt)]
  | 0, _, _ + 2, hlen => by change _ + 2 ≤ 1 at hlen; omega
  | fuel + 1, base, len' + 2, hlen => by
      set len := len' + 2
      set h := len / 2
      have hh : h ≤ 2 ^ fuel := by rw [pow_succ] at hlen; omega
      have hsh : len - h ≤ 2 ^ fuel := by rw [pow_succ] at hlen; omega
      obtain ⟨hlt1, hl1⟩ := lane_packColRange M col fuel base h hh
      obtain ⟨hlt2, hl2⟩ := lane_packColRange M col fuel (base + h) (len - h) hsh
      have hval : packColRange M col (fuel + 1) base len =
          packColRange M col fuel base h +
            8192 ^ h * packColRange M col fuel (base + h) (len - h) := rfl
      rw [hval]
      set A := packColRange M col fuel base h
      set B := packColRange M col fuel (base + h) (len - h)
      refine ⟨?_, fun r => ?_⟩
      · have hleB : B + 1 ≤ 8192 ^ (len - h) := hlt2
        calc A + 8192 ^ h * B < 8192 ^ h + 8192 ^ h * B := by omega
          _ = 8192 ^ h * (B + 1) := by ring
          _ ≤ 8192 ^ h * 8192 ^ (len - h) := Nat.mul_le_mul_left _ hleB
          _ = 8192 ^ len := by rw [← pow_add, show h + (len - h) = len by omega]
      · by_cases hrh : r < h
        · have hrl : r < len := by omega
          have hpow : 8192 ^ h = 8192 ^ r * (8192 * 8192 ^ (h - r - 1)) := by
            rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
          have hdiv : (A + 8192 ^ h * B) / 8192 ^ r =
              A / 8192 ^ r + (B * 8192 ^ (h - r - 1)) * 8192 := by
            have heq : A + 8192 ^ h * B =
                A + (B * 8192 ^ (h - r - 1) * 8192) * 8192 ^ r := by rw [hpow]; ring
            rw [heq, Nat.add_mul_div_right _ _ (by positivity)]
          simp only [lane, hdiv, Nat.add_mul_mod_self_right]
          have := hl1 r; simp only [lane, if_pos hrh] at this
          rw [if_pos hrl, this]
        · have hpow : 8192 ^ r = 8192 ^ h * 8192 ^ (r - h) := by
            rw [← pow_add]; congr 1; omega
          have hdiv : (A + 8192 ^ h * B) / 8192 ^ r = B / 8192 ^ (r - h) := by
            rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm (8192 ^ h) B,
              Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_zero_iff.mpr (Or.inr hlt1), zero_add]
          simp only [lane, hdiv]
          have := hl2 (r - h); simp only [lane] at this; rw [this]
          by_cases hrl : r < len
          · rw [if_pos (by omega : r - h < len - h), if_pos hrl,
              show base + h + (r - h) = base + r by omega]
          · rw [if_neg (by omega : ¬ (r - h < len - h)), if_neg hrl]

def BArr.size {α : Type} : BArr α → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .fork _ l r => l.size + r.size

def BArr.wf {α : Type} : BArr α → Bool
  | .empty => true
  | .leaf _ => true
  | .fork h l r => bif Nat.beq h l.size then (bif l.wf then r.wf else false) else false

lemma BArr.size_map {α β : Type} (f : α → β) : ∀ t : BArr α, (t.map f).size = t.size
  | .empty => rfl
  | .leaf _ => rfl
  | .fork _ l r => by simp [BArr.map, BArr.size, BArr.size_map f l, BArr.size_map f r]

lemma BArr.wf_map {α β : Type} (f : α → β) : ∀ t : BArr α, t.wf = true → (t.map f).wf = true
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .fork h l r, hw => by
      simp only [BArr.wf, BArr.map, BArr.size_map] at hw ⊢
      cases hh : Nat.beq h l.size <;> rw [hh] at hw <;> simp only [cond_false, cond_true] at hw ⊢
      · cases hw
      cases hl : l.wf <;> rw [hl] at hw <;> simp only [cond_false, cond_true] at hw
      · cases hw
      simp [BArr.wf_map f l hl, BArr.wf_map f r hw]

lemma lane_dotArr :
    ∀ (t : BArr ℕ) (u : ℕ), t.wf = true → (∀ i < t.size, ∀ q, lane q (t.getD 0 i) ≤ 4) →
      28 * t.size < 8192 →
      ∀ r, lane r (dotArr t u) = ∑ i : Fin t.size, uCoeff u i.1 * lane r (t.getD 0 i.1)
  | .empty, _, _, _, _, r => by change lane r 0 = ∑ i : Fin 0, _; simp [lane]
  | .leaf cp, u, _, hf, _, r => by
      change lane r (bif Nat.beq (u % 8) 0 then 0 else (u % 8) * cp) =
        ∑ i : Fin 1, uCoeff u i.1 * lane r ((BArr.leaf cp).getD 0 i.1)
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, uCoeff, pow_zero, Nat.div_one, BArr.getD]
      cases h0 : Nat.beq (u % 8) 0
      · simp only [cond_false]; exact lane_mul_digit (by omega : u % 8 ≤ 7) (hf 0 Nat.one_pos) r
      · simp [Nat.eq_of_beq_eq_true h0, lane]
  | .fork h l r, u, hw, hf, h28, row => by
      simp only [BArr.wf] at hw
      cases hh : Nat.beq h l.size <;> rw [hh] at hw <;> simp only [cond_false, cond_true] at hw
      · cases hw
      cases hlw : l.wf <;> rw [hlw] at hw <;> simp only [cond_false, cond_true] at hw
      · cases hw
      have hhe : h = l.size := Nat.eq_of_beq_eq_true hh
      subst hhe
      simp only [BArr.size] at h28 hf
      have hgl : ∀ i < l.size, (BArr.fork l.size l r).getD 0 i = l.getD 0 i := fun i hi => by
        simp [BArr.getD, Nat.ble_eq.mpr hi]
      have hgr : ∀ j < r.size, (BArr.fork l.size l r).getD 0 (l.size + j) = r.getD 0 j :=
        fun j _ => by
          have hb : Nat.ble (Nat.add (l.size + j) 1) l.size = false := by
            cases hc : Nat.ble (Nat.add (l.size + j) 1) l.size
            · rfl
            · have := Nat.le_of_ble_eq_true hc; change l.size + j + 1 ≤ l.size at this; omega
          simp only [BArr.getD, hb, cond_false]
          exact congrArg (r.getD 0) (show l.size + j - l.size = j by omega)
      have hfl : ∀ i < l.size, ∀ q, lane q (l.getD 0 i) ≤ 4 :=
        fun i hi q => hgl i hi ▸ hf i (by omega) q
      have hfr : ∀ j < r.size, ∀ q, lane q (r.getD 0 j) ≤ 4 :=
        fun j hj q => hgr j hj ▸ hf (l.size + j) (by omega) q
      have ihl := lane_dotArr l u hlw hfl (by omega)
      have ihr := lane_dotArr r (u / 8 ^ l.size) hw hfr (by omega)
      have hbnd : ∀ (a : BArr ℕ) (ha : ∀ i < a.size, ∀ q, lane q (a.getD 0 i) ≤ 4) v q,
          (∑ i : Fin a.size, uCoeff v i.1 * lane q (a.getD 0 i.1)) ≤ 28 * a.size := by
        intro a ha v q
        calc (∑ i : Fin a.size, uCoeff v i.1 * lane q (a.getD 0 i.1))
            ≤ ∑ _ : Fin a.size, 28 := Finset.sum_le_sum fun i _ =>
                Nat.mul_le_mul (show (v / 8 ^ i.1) % 8 ≤ 7 by omega) (ha i.1 i.2 q)
          _ = 28 * a.size := by simp [mul_comm]
      have hval : dotArr (.fork l.size l r) u =
          dotArr l u + dotArr r (u / 8 ^ l.size) := by
        rw [dotArr_fork, fastPow_eq 8 9 l.size (by omega)]
      rw [hval, lane_add_of_lt (fun q => by
          rw [ihl q, ihr q]
          have := hbnd l hfl u q; have := hbnd r hfr (u / 8 ^ l.size) q; omega),
        ihl row, ihr row]
      change _ = ∑ i : Fin (l.size + r.size), _
      rw [Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_castAdd, hgl i.1 i.2]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.val_natAdd, hgr j.1 j.2]
        simp only [uCoeff, Nat.div_div_eq_div_mul, ← pow_add]

private lemma laneOk_sound {target idx s : ℕ} (h : laneOk target idx s = true) :
    lane 0 s % 5 = if idx = target then 1 else 0 := by
  have heq : (s % 8192) % 5 = (bif Nat.beq idx target then 1 else 0) :=
    Nat.eq_of_beq_eq_true h
  simp only [lane, pow_zero, Nat.div_one, heq]
  by_cases ht : idx = target
  · subst ht; simp
  · cases hb : idx.beq target <;> [simp [ht]; exact absurd (Nat.eq_of_beq_eq_true hb) ht]

private lemma lane_shift (k d s : ℕ) : lane d (s / 8192 ^ k) = lane (k + d) s := by
  simp only [lane, Nat.div_div_eq_div_mul, ← pow_add]

private lemma bif_and_eq_true {a b : Bool} (h : (bif a then b else false) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢

lemma checkLanesRange_sound (target : ℕ) :
    ∀ fuel idx len s r, len ≤ 512 → idx ≤ r → r < idx + len →
      checkLanesRange target fuel idx len s = true →
      lane (r - idx) s % 5 = if r = target then 1 else 0
  | 0, _, _, _, _, _, _, _, h => by cases h
  | _ + 1, _, 0, _, _, _, h1, h2, _ => by omega
  | _ + 1, idx, 1, s, r, _, h1, h2, h => by
      have hri : r = idx := by omega
      subst hri; simpa using laneOk_sound h
  | _ + 1, idx, 2, s, r, _, h1, h2, h => by
      obtain ⟨ha, hb⟩ := bif_and_eq_true h
      rcases (show r = idx ∨ r = idx + 1 by omega) with rfl | rfl
      · simpa using laneOk_sound ha
      · have hb' : lane 0 (s / 8192) % 5 = _ := laneOk_sound hb
        simpa [lane] using hb'
  | _ + 1, idx, 3, s, r, _, h1, h2, h => by
      obtain ⟨ha, hbc⟩ := bif_and_eq_true h
      obtain ⟨hb, hc⟩ := bif_and_eq_true hbc
      rcases (show r = idx ∨ r = idx + 1 ∨ r = idx + 2 by omega) with rfl | rfl | rfl
      · simpa using laneOk_sound ha
      · have hb' : lane 0 (s / 8192) % 5 = _ := laneOk_sound hb
        simpa [lane] using hb'
      · have hc0 : lane 0 (s / 8192 / 8192) % 5 =
            if idx + 2 = target then 1 else 0 := laneOk_sound hc
        have hc' : lane 0 (s / 8192 ^ 1 / 8192 ^ 1) % 5 =
            if idx + 2 = target then 1 else 0 := by simpa only [pow_one] using hc0
        rw [lane_shift, lane_shift] at hc'
        simpa [show idx + 2 - idx = 1 + (1 + 0) by omega] using hc'
  | fuel + 1, idx, len' + 4, s, r, h512, h1, h2, h => by
      set len := len' + 4
      set hl := len / 2
      set q1 := hl / 2
      set rlen := len - hl
      set q2 := rlen / 2
      have hnb : Nat.ble len 3 = false := by
        by_contra hc; exact absurd (Nat.le_of_ble_eq_true (Bool.eq_true_of_not_eq_false hc)) (by omega)
      unfold checkLanesRange at h; rw [hnb, cond_false] at h
      obtain ⟨ha, hrest⟩ := bif_and_eq_true h
      obtain ⟨hb, hrest2⟩ := bif_and_eq_true hrest
      obtain ⟨hc, hd⟩ := bif_and_eq_true hrest2
      have hfp_hl : fastPow 8192 9 hl = 8192 ^ hl := fastPow_eq 8192 9 hl (by omega)
      have hfp_q1 : fastPow 8192 9 q1 = 8192 ^ q1 := fastPow_eq 8192 9 q1 (by omega)
      have hfp_q2 : fastPow 8192 9 q2 = 8192 ^ q2 := fastPow_eq 8192 9 q2 (by omega)
      by_cases h_1 : r < idx + q1
      · exact checkLanesRange_sound target fuel idx q1 s r (by omega) h1 h_1 ha
      · by_cases h_2 : r < idx + hl
        · have hb' : checkLanesRange target fuel (idx + q1) (hl - q1) (s / 8192 ^ q1) = true :=
            hfp_q1 ▸ hb
          have ih := checkLanesRange_sound target fuel (idx + q1) (hl - q1) (s / 8192 ^ q1) r
            (by omega) (by omega) (by omega) hb'
          rwa [lane_shift, show q1 + (r - (idx + q1)) = r - idx by omega] at ih
        · by_cases h_3 : r < idx + hl + q2
          · have hc' : checkLanesRange target fuel (idx + hl) q2 (s / 8192 ^ hl) = true :=
              hfp_hl ▸ hc
            have ih := checkLanesRange_sound target fuel (idx + hl) q2 (s / 8192 ^ hl) r
              (by omega) (by omega) (by omega) hc'
            rwa [lane_shift, show hl + (r - (idx + hl)) = r - idx by omega] at ih
          · have hd' : checkLanesRange target fuel (idx + hl + q2) (rlen - q2)
                (s / 8192 ^ hl / 8192 ^ q2) = true := hfp_q2 ▸ hfp_hl ▸ hd
            have ih := checkLanesRange_sound target fuel (idx + hl + q2) (rlen - q2)
              (s / 8192 ^ hl / 8192 ^ q2) r (by omega) (by omega) (by omega) hd'
            rwa [lane_shift, lane_shift,
              show hl + (q2 + (r - (idx + hl + q2))) = r - idx by omega] at ih

lemma checkBatch_sound (m : ℕ) (hm512 : m ≤ 512) (cps : BArr ℕ) :
    ∀ fuel j0 us j, j0 ≤ j → j < j0 + us.length →
      checkBatch m cps fuel j0 us = true →
      ∃ u : ℕ, ∀ r < m, lane r (dotArr cps u) % 5 = if r = j then 1 else 0
  | 0, _, _, _, _, _, h => by simp [checkBatch] at h
  | _ + 1, _, [], _, _, h2, _ => by simp at h2; omega
  | _ + 1, j0, [u], j, h1, h2, h => by
      have hjj : j = j0 := by simp at h2; omega
      subst hjj
      simp only [checkBatch] at h
      cases hs : Nat.beq (dotArr cps u) 0 <;> rw [hs] at h <;> simp only [cond_true, cond_false] at h
      · exact ⟨u, fun r hr => by
          simpa using checkLanesRange_sound j 6 0 m _ r hm512 (Nat.zero_le _) (by omega) h⟩
      · cases h
  | fuel + 1, j0, u1 :: u2 :: rest, j, h1, h2, h => by
      set us := u1 :: u2 :: rest
      set hl := us.length / 2
      have hval : (bif checkBatch m cps fuel j0 (us.take hl) then
          checkBatch m cps fuel (j0 + hl) (us.drop hl) else false) = true := h
      cases hok1 : checkBatch m cps fuel j0 (us.take hl) <;>
        rw [hok1] at hval <;> simp only [cond_false, cond_true] at hval
      · cases hval
      have hlen : 2 ≤ us.length := by simp [us]
      by_cases hlt : j < j0 + hl
      · exact checkBatch_sound m hm512 cps fuel j0 (us.take hl) j h1
          (by rw [List.length_take]; omega) hok1
      · exact checkBatch_sound m hm512 cps fuel (j0 + hl) (us.drop hl) j (by omega)
          (by rw [List.length_drop]; omega) hval

def checkAllBatches (m : ℕ) (pk : (ℕ × ℕ × ℕ) → ℕ) (cols : BArr (ℕ × ℕ × ℕ))
    (jStart : ℕ) (uss : List (List ℕ)) : Bool :=
  let rec go (cps : BArr ℕ) : ℕ → List (List ℕ) → Bool
    | _, [] => true
    | j0, us :: rest =>
        bif checkBatch m cps 6 j0 us then go cps (Nat.add j0 us.length) rest else false
  match cols.mapStrict pk with
  | .empty => false
  | .leaf n => go (.leaf n) jStart uss
  | .fork h l r => go (.fork h l r) jStart uss

lemma checkAllBatches_sound (m : ℕ) (hm512 : m ≤ 512) (pk : (ℕ × ℕ × ℕ) → ℕ)
    (cols : BArr (ℕ × ℕ × ℕ))
    (jStart : ℕ) (uss : List (List ℕ)) (hok : checkAllBatches m pk cols jStart uss = true)
    (j : ℕ) (hj0 : jStart ≤ j) (hj : j < jStart + (uss.map List.length).sum) :
    ∃ u : ℕ, ∀ r < m, lane r (dotArr (cols.map pk) u) % 5 = if r = j then 1 else 0 := by
  have hgo : ∀ (cps : BArr ℕ) j0 bs, checkAllBatches.go m cps j0 bs = true →
      j0 ≤ j → j < j0 + (bs.map List.length).sum →
      ∃ u : ℕ, ∀ r < m, lane r (dotArr cps u) % 5 = if r = j then 1 else 0 := by
    intro cps j0 bs; induction bs generalizing j0 with
    | nil => intro _ h1 h2; simp at h2; omega
    | cons us rest ih =>
      intro h h1 h2
      simp only [checkAllBatches.go] at h
      cases hb : checkBatch m cps 6 j0 us <;> rw [hb] at h <;> simp only [cond_false, cond_true] at h
      · cases h
      simp only [List.map_cons, List.sum_cons] at h2
      by_cases hlt : j < j0 + us.length
      · exact checkBatch_sound m hm512 cps 6 j0 us j h1 hlt hb
      · exact ih (j0 + us.length) h (by omega) (by omega)
  unfold checkAllBatches at hok
  have hms := BArr.mapStrict_eq pk cols
  cases hc : cols.mapStrict pk <;> rw [hc] at hok hms
  · cases hok
  · rw [← hms]; exact hgo _ jStart uss hok hj0 hj
  · rw [← hms]; exact hgo _ jStart uss hok hj0 hj

abbrev Idx388 : Type := Fin 4 × Fin 9 × Fin 9

lemma colIn388_sound {c : ℕ × ℕ × ℕ} (h : colIn388 c = true) :
    c.1 < 4 ∧ c.2.1 < 9 ∧ c.2.2 < 9 := by
  simp only [colIn388] at h
  cases h1 : Nat.ble (Nat.add c.1 1) 4 <;> rw [h1] at h <;> simp only [cond_false, cond_true] at h
  · cases h
  cases h2 : Nat.ble (Nat.add c.2.1 1) 9 <;> rw [h2] at h <;> simp only [cond_false, cond_true] at h
  · cases h
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h⟩

lemma barr_linIndep_388 (m : ℕ) (M : ℕ → ℕ × ℕ × ℕ → ℕ) (pk : (ℕ × ℕ × ℕ) → ℕ)
    (hpk_spec : ∀ col, col.1 < 4 → col.2.1 < 9 → col.2.2 < 9 →
      ∀ r, lane r (pk col) = if r < m then M r col % 5 else 0)
    (cols : BArr (ℕ × ℕ × ℕ))
    (hm : 28 * m < 8192) (hsz : cols.size = m) (hwf : cols.wf = true)
    (hbnd : cols.all colIn388 = true)
    (hall : ∀ j < m, ∃ u : ℕ, ∀ r < m,
      lane r (dotArr (cols.map pk) u) % 5 = if r = j then 1 else 0) :
    LinearIndependent (ZMod 5)
      (fun r : Fin m => fun c : Idx388 => (M r.1 (c.1.1, c.2.1.1, c.2.2.1) : ZMod 5)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨u, hu⟩ := hall j.1 j.2
  set cps := cols.map pk
  have hcps_sz : cps.size = m := (BArr.size_map pk cols).trans hsz
  have hcps_wf : cps.wf = true := BArr.wf_map pk cols hwf
  have hcases : ∀ (t : BArr (ℕ × ℕ × ℕ)) (i : ℕ),
      (t.map pk).getD 0 i = 0 ∨ (t.map pk).getD 0 i = pk (t.getD (0, 0, 0) i) := by
    intro t; induction t with
    | empty => intro _; exact Or.inl rfl
    | leaf _ => intro _; exact Or.inr rfl
    | fork h l r ihl ihr =>
      intro i; simp only [BArr.map, BArr.getD]
      cases Nat.ble (Nat.add i 1) h <;> [exact ihr _; exact ihl _]
  have hf_le : ∀ i < cps.size, ∀ q, lane q (cps.getD 0 i) ≤ 4 := by
    intro i _ q
    rcases hcases cols i with h0 | hcol
    · simp [cps, h0, lane]
    · obtain ⟨h1, h2, h3⟩ := colIn388_sound (BArr.all_getD (0, 0, 0) colIn388 rfl cols i hbnd)
      rw [hcol, hpk_spec _ h1 h2 h3 q]; split_ifs <;> omega
  have h5 : ∀ n : ℕ, (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) := fun n => by
    have hdm := (Nat.div_add_mod n 5).symm
    have h50 : ((5 : ℕ) : ZMod 5) = 0 := ZMod.natCast_self 5
    conv_lhs => rw [hdm]
    rw [Nat.cast_add, Nat.cast_mul, h50, zero_mul, zero_add]
  have hmod5 : ∀ r : Fin m,
      (∑ k : Fin cps.size, (uCoeff u k.1 : ZMod 5) * ((lane r.1 (cps.getD 0 k.1) : ℕ) : ZMod 5)) =
      if r = j then 1 else 0 := by
    intro r
    have hr := hu r.1 r.2
    rw [lane_dotArr cps u hcps_wf hf_le (hcps_sz.symm ▸ hm) r.1] at hr
    have hc1 : ((∑ k : Fin cps.size, uCoeff u k.1 * lane r.1 (cps.getD 0 k.1) : ℕ) : ZMod 5) =
        if r = j then 1 else 0 := by
      rw [h5, hr]; by_cases h : r = j
      · subst h; simp
      · have : r.1 ≠ j.1 := fun he => h (Fin.ext he); simp [h, this]
    simpa [Nat.cast_sum, Nat.cast_mul] using hc1
  have hcol0 : ∀ k : Fin cps.size,
      ∑ r : Fin m, c r * ((lane r.1 (cps.getD 0 k.1) : ℕ) : ZMod 5) = 0 := by
    intro k
    have hck := BArr.all_getD (0, 0, 0) colIn388 rfl cols k.1 hbnd
    rcases hcases cols k.1 with h0 | hpk
    · simp [cps, h0, lane]
    · obtain ⟨h1, h2, h3⟩ := colIn388_sound hck
      set ck := cols.getD (0, 0, 0) k.1
      have h := congrFun hc (⟨ck.1, h1⟩, ⟨ck.2.1, h2⟩, ⟨ck.2.2, h3⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hpk, hpk_spec ck h1 h2 h3 r.1, if_pos r.2, ← h5]
  calc c j = ∑ r : Fin m, c r * (if r = j then (1 : ZMod 5) else 0) := by simp
    _ = ∑ r : Fin m, c r * ∑ k : Fin cps.size, (uCoeff u k.1 : ZMod 5) *
          ((lane r.1 (cps.getD 0 k.1) : ℕ) : ZMod 5) :=
          Finset.sum_congr rfl fun r _ => by rw [hmod5 r]
    _ = ∑ k : Fin cps.size, (uCoeff u k.1 : ZMod 5) *
          ∑ r : Fin m, c r * ((lane r.1 (cps.getD 0 k.1) : ℕ) : ZMod 5) := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hcol0]

lemma exists_invertible_submatrix {K α : Type*} [Field K] [Fintype α] {m : ℕ}
    (v : Fin m → α → K) (hli : LinearIndependent K v) :
    ∃ σ : Fin m → α, (Matrix.of (fun i j : Fin m => v i (σ j))).det ≠ 0 := by
  classical
  let A : Matrix (Fin m) α K := Matrix.of v
  have hrank : Module.finrank K (Submodule.span K (Set.range A.col)) = m := by
    rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_transpose,
      Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin m)
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range A.col)
  let _ : Fintype b := ((Set.finite_range A.col).subset hb_sub).fintype
  have hs_card : Fintype.card b = m := by
    have h1 := finrank_span_eq_card hb_li
    rw [Subtype.range_val, hb_span, hrank] at h1; exact h1.symm
  let e : Fin m ≃ b := Fintype.equivOfCardEq ((Fintype.card_fin m).trans hs_card.symm)
  choose σ hσ using fun j : Fin m => hb_sub (e j).2
  refine ⟨σ, fun h0 => ?_⟩
  let B : Matrix (Fin m) (Fin m) K := Matrix.of (fun i j => v i (σ j))
  have hB_li : LinearIndependent K B.col := by
    have heq : B.col = fun j : Fin m => (e j).1 := by ext j i; exact congrFun (hσ j) i
    rw [heq]; exact hb_li.comp e e.injective
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  refine hw_ne (funext fun j => Fintype.linearIndependent_iff.mp hB_li w (funext fun i => ?_) j)
  have hi := congrFun hw0 i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply] at hi ⊢
  simpa only [mul_comm] using hi

lemma fact_prime_five : Fact (Nat.Prime 5) :=
  ⟨by rw [Nat.prime_def_lt']; refine ⟨by omega, fun d h1 h2 => ?_⟩; interval_cases d <;> omega⟩

lemma complex_linIndep_of_zmod5 {α : Type*} [Fintype α] (m : ℕ) (M : ℕ → α → ℕ)
    (hli : LinearIndependent (ZMod 5) (fun i : Fin m => fun col : α => (M i.1 col : ZMod 5))) :
    LinearIndependent ℂ (fun i : Fin m => fun col : α => (M i.1 col : ℂ)) := by
  have : Fact (Nat.Prime 5) := fact_prime_five
  obtain ⟨σ, hdet5⟩ := exists_invertible_submatrix _ hli
  let Bℤ : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => (M i.1 (σ j) : ℤ))
  have hdetℤ : Bℤ.det ≠ 0 := fun h0 => hdet5 <| by
    have hm : Matrix.of (fun i j : Fin m => (M i.1 (σ j) : ZMod 5)) =
        (Int.castRingHom (ZMod 5)).mapMatrix Bℤ := by ext i j; simp [Bℤ]
    rw [hm, ← RingHom.map_det (Int.castRingHom (ZMod 5)) Bℤ, h0, map_zero]
  let Bℂ : Matrix (Fin m) (Fin m) ℂ := (Int.castRingHom ℂ).mapMatrix Bℤ
  have hdetℂ : Bℂ.det ≠ 0 := by
    rw [← RingHom.map_det (Int.castRingHom ℂ) Bℤ]; exact Int.cast_ne_zero.mpr hdetℤ
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmul : Bℂ.vecMul c = 0 := funext fun j => by
    have h := congrFun hc (σ j)
    simpa [Matrix.vecMul, dotProduct, Bℂ, Bℤ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdetℂ hmul) i

/-! ### Explicit `4 × 9 × 9` witness on `{0, 1, 2}^3` (`r = 14`, `s = 13`) -/

def uNat (p : ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => 1 | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2 | _ => 0

def vNat (p : ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => 1 | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2
  | 4 => p.1 * p.1 | 5 => p.2.1 * p.2.1 | 6 => p.2.2 * p.2.2
  | 7 => p.1 * p.2.1 | 8 => p.1 * p.2.2 | _ => 0

def wNat (p : ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => 1 | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2
  | 4 => p.1 * p.1 | 5 => p.2.1 * p.2.1 | 6 => p.2.2 * p.2.2
  | 7 => p.1 * p.2.1 | 8 => p.2.1 * p.2.2 | _ => 0

def ptsP : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0) | 1 => (0, 0, 1) | 2 => (0, 0, 2) | 3 => (0, 1, 0)
  | 4 => (0, 2, 1) | 5 => (0, 2, 2) | 6 => (1, 0, 0) | 7 => (1, 0, 1)
  | 8 => (1, 1, 0) | 9 => (1, 2, 0) | 10 => (2, 0, 0) | 11 => (2, 0, 2)
  | 12 => (2, 1, 1) | 13 => (2, 2, 0) | _ => (0, 0, 0)

def ptsQExt : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 1) | 1 => (0, 1, 2) | 2 => (0, 2, 0) | 3 => (1, 0, 2)
  | 4 => (1, 1, 1) | 5 => (1, 1, 2) | 6 => (1, 2, 1) | 7 => (1, 2, 2)
  | 8 => (2, 0, 1) | 9 => (2, 1, 0) | 10 => (2, 1, 2) | 11 => (2, 2, 1)
  | 12 => (2, 2, 2) | _ => (0, 0, 0)

def terrRowRaw (idx : ℕ) (c : ℕ × ℕ × ℕ) : ℕ :=
  let p := ptsP (idx / 20)
  let t := idx % 20
  bif Nat.ble (t + 1) 4 then
    (bif Nat.beq c.1 t then 1 else 0) * vNat p c.2.1 * wNat p c.2.2
  else bif Nat.ble (t + 1) 12 then
    uNat p c.1 * (bif Nat.beq c.2.1 (t - 3) then 1 else 0) * wNat p c.2.2
  else
    uNat p c.1 * vNat p c.2.1 * (bif Nat.beq c.2.2 (t - 11) then 1 else 0)

def qExtRowRaw (b : ℕ) (c : ℕ × ℕ × ℕ) : ℕ :=
  let p := ptsQExt b
  uNat p c.1 * vNat p c.2.1 * wNat p c.2.2

def terrRowNat (idx : ℕ) (c : Idx388) : ℕ := terrRowRaw idx (c.1.1, c.2.1.1, c.2.2.1)
def qExtRowNat (b : ℕ) (c : Idx388) : ℕ := qExtRowRaw b (c.1.1, c.2.1.1, c.2.2.1)

/-- O(14) packed packer for a column of `terrRowRaw`. -/
def fastBlock20 (p col : ℕ × ℕ × ℕ) : ℕ :=
  let t1 := Nat.mul (fastPow 8192 5 col.1) (Nat.mod (Nat.mul (vNat p col.2.1) (wNat p col.2.2)) 5)
  let t2 := bif Nat.beq col.2.1 0 then 0
    else Nat.mul (fastPow 8192 5 (Nat.add 3 col.2.1))
      (Nat.mod (Nat.mul (uNat p col.1) (wNat p col.2.2)) 5)
  let t3 := bif Nat.beq col.2.2 0 then 0
    else Nat.mul (fastPow 8192 5 (Nat.add 11 col.2.2))
      (Nat.mod (Nat.mul (uNat p col.1) (vNat p col.2.1)) 5)
  Nat.add t1 (Nat.add t2 t3)

def fastTerrPack (col : ℕ × ℕ × ℕ) : ℕ :=
  let b1 := fastPow 8192 5 20
  let b2 := Nat.mul b1 b1
  let b4 := Nat.mul b2 b2
  let b8 := Nat.mul b4 b4
  let p01 := Nat.add (fastBlock20 (ptsP 0) col) (Nat.mul b1 (fastBlock20 (ptsP 1) col))
  let p23 := Nat.add (fastBlock20 (ptsP 2) col) (Nat.mul b1 (fastBlock20 (ptsP 3) col))
  let p45 := Nat.add (fastBlock20 (ptsP 4) col) (Nat.mul b1 (fastBlock20 (ptsP 5) col))
  let p67 := Nat.add (fastBlock20 (ptsP 6) col) (Nat.mul b1 (fastBlock20 (ptsP 7) col))
  let p89 := Nat.add (fastBlock20 (ptsP 8) col) (Nat.mul b1 (fastBlock20 (ptsP 9) col))
  let pAB := Nat.add (fastBlock20 (ptsP 10) col) (Nat.mul b1 (fastBlock20 (ptsP 11) col))
  let pCD := Nat.add (fastBlock20 (ptsP 12) col) (Nat.mul b1 (fastBlock20 (ptsP 13) col))
  let q03 := Nat.add p01 (Nat.mul b2 p23)
  let q47 := Nat.add p45 (Nat.mul b2 p67)
  let q8B := Nat.add p89 (Nat.mul b2 pAB)
  Nat.add (Nat.add q03 (Nat.mul b4 q47)) (Nat.mul b8 (Nat.add q8B (Nat.mul b4 pCD)))

lemma lane_fastBlock20 (p col : ℕ × ℕ × ℕ) (h1 : col.1 < 4) (h2 : col.2.1 < 9) (h3 : col.2.2 < 9) :
    fastBlock20 p col < 8192 ^ 20 ∧
      ∀ t < 20, lane t (fastBlock20 p col) =
        (if t < 4 then (if col.1 = t then 1 else 0) * vNat p col.2.1 * wNat p col.2.2
         else if t < 12 then uNat p col.1 * (if col.2.1 = t - 3 then 1 else 0) * wNat p col.2.2
         else uNat p col.1 * vNat p col.2.1 * (if col.2.2 = t - 11 then 1 else 0)) % 5 := by
  rcases col with ⟨ci, cj, ck⟩
  dsimp only at h1 h2 h3
  have hsingle : ∀ idx d, d < 5 → ∀ q, lane q (8192 ^ idx * d) = if q = idx then d else 0 := by
    intro idx d hd q
    by_cases hq : q = idx
    · subst hq; simp [lane, Nat.mul_div_right _ (show 0 < 8192 ^ q by positivity),
        Nat.mod_eq_of_lt (show d < 8192 by omega)]
    · by_cases hlt : q < idx
      · have hp : 8192 ^ idx * d = (8192 ^ (idx - q - 1) * d * 8192) * 8192 ^ q := by
          have : 8192 ^ idx = 8192 ^ (idx - q - 1) * 8192 ^ 1 * 8192 ^ q := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [this]; ring
        simp [lane, hq, hp, Nat.mul_div_left _ (show 0 < 8192 ^ q by positivity)]
      · have hlt2 : 8192 ^ idx * d < 8192 ^ q :=
          calc 8192 ^ idx * d < 8192 ^ idx * 8192 := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
            _ = 8192 ^ (idx + 1) := by rw [pow_succ]
            _ ≤ 8192 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
        simp [lane, hq, Nat.div_eq_zero_iff.mpr (Or.inr hlt2)]
  set v1 := (vNat p cj * wNat p ck) % 5
  set t1 := 8192 ^ ci * v1
  set t2 := match cj with | 0 => 0 | j' + 1 => 8192 ^ (4 + j') * ((uNat p ci * wNat p ck) % 5)
  set t3 := match ck with | 0 => 0 | k' + 1 => 8192 ^ (12 + k') * ((uNat p ci * vNat p cj) % 5)
  have ht1 : ∀ q, lane q t1 = if q = ci then v1 else 0 := hsingle ci v1 (by omega)
  have ht2 : ∀ q, lane q t2 = if 4 ≤ q ∧ q < 12 ∧ cj = q - 3 then (uNat p ci * wNat p ck) % 5 else 0 := by
    intro q; cases cj with
    | zero => simp [t2, lane]; omega
    | succ j' =>
      dsimp only [t2]; rw [hsingle (4 + j') _ (by omega)]
      by_cases hq : q = 4 + j'
      · subst hq; have : 4 ≤ 4 + j' ∧ 4 + j' < 12 ∧ j' + 1 = 4 + j' - 3 := by omega
        simp [this]
      · have : ¬ (4 ≤ q ∧ q < 12 ∧ j' + 1 = q - 3) := by omega
        simp [hq, this]
  have ht3 : ∀ q, lane q t3 = if 12 ≤ q ∧ q < 20 ∧ ck = q - 11 then (uNat p ci * vNat p cj) % 5 else 0 := by
    intro q; cases ck with
    | zero => simp [t3, lane]; omega
    | succ k' =>
      dsimp only [t3]; rw [hsingle (12 + k') _ (by omega)]
      by_cases hq : q = 12 + k'
      · subst hq; have : 12 ≤ 12 + k' ∧ 12 + k' < 20 ∧ k' + 1 = 12 + k' - 11 := by omega
        simp [this]
      · have : ¬ (12 ≤ q ∧ q < 20 ∧ k' + 1 = q - 11) := by omega
        simp [hq, this]
  have hb1 : t1 < 8192 ^ 4 :=
    calc 8192 ^ ci * v1 < 8192 ^ ci * 8192 := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 8192 ^ (ci + 1) := by rw [pow_succ]
      _ ≤ 8192 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hb2 : t2 < 8192 ^ 12 := by
    cases cj with
    | zero => positivity
    | succ j' =>
      calc 8192 ^ (4 + j') * _ < 8192 ^ (4 + j') * 8192 :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = 8192 ^ (4 + j' + 1) := by rw [pow_succ]
        _ ≤ 8192 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  have hb3 : t3 ≤ 8192 ^ 19 * 4 := by
    cases ck with
    | zero => simp [t3]
    | succ k' =>
      calc 8192 ^ (12 + k') * _ ≤ 8192 ^ (12 + k') * 4 := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 8192 ^ 19 * 4 := Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by omega) (by omega))
  have hval : fastBlock20 p (ci, cj, ck) = t1 + (t2 + t3) := by
    unfold fastBlock20; dsimp only
    change fastPow 8192 5 ci * v1 + (_ + _) = t1 + (t2 + t3)
    rw [fastPow_eq 8192 5 ci (by omega)]
    congr 1; congr 1
    · cases cj with
      | zero => rfl
      | succ j' =>
        have hbeq : Nat.beq (j' + 1) 0 = false := rfl
        have hadd : Nat.add 3 (j' + 1) = 4 + j' := by change 3 + (j' + 1) = 4 + j'; omega
        dsimp only [t2]; rw [hbeq, cond_false, hadd]
        change fastPow 8192 5 (4 + j') * ((uNat p ci * wNat p ck) % 5) = _
        rw [fastPow_eq 8192 5 (4 + j') (by omega)]
    · cases ck with
      | zero => rfl
      | succ k' =>
        have hbeq : Nat.beq (k' + 1) 0 = false := rfl
        have hadd : Nat.add 11 (k' + 1) = 12 + k' := by change 11 + (k' + 1) = 12 + k'; omega
        dsimp only [t3]; rw [hbeq, cond_false, hadd]
        change fastPow 8192 5 (12 + k') * ((uNat p ci * vNat p cj) % 5) = _
        rw [fastPow_eq 8192 5 (12 + k') (by omega)]
  rw [hval]
  refine ⟨by
    have h4 : (8192 : ℕ) ^ 4 ≤ 8192 ^ 19 := Nat.pow_le_pow_right (by omega) (by omega)
    have h12 : (8192 : ℕ) ^ 12 ≤ 8192 ^ 19 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [show (8192 : ℕ) ^ 20 = 8192 ^ 19 * 8192 from pow_succ 8192 19]
    generalize (8192 : ℕ) ^ 19 = P at hb3 h4 h12 ⊢
    omega, fun t ht => ?_⟩
  have hl23 : ∀ q, lane q (t2 + t3) = lane q t2 + lane q t3 :=
    lane_add_of_lt fun q => by rw [ht2, ht3]; split_ifs <;> omega
  rw [lane_add_of_lt (fun q => by rw [ht1, hl23, ht2, ht3]; split_ifs <;> omega),
    hl23, ht1, ht2, ht3]
  by_cases h_4 : t < 4
  · have hno2 : ¬ (4 ≤ t ∧ t < 12 ∧ cj = t - 3) := by omega
    have hno3 : ¬ (12 ≤ t ∧ t < 20 ∧ ck = t - 11) := by omega
    simp only [h_4, ite_true, hno2, hno3, ite_false, add_zero]
    by_cases hct : t = ci
    · subst hct; simp [v1]
    · simp [hct, Ne.symm hct]
  · by_cases h_12 : t < 12
    · have hno1 : t ≠ ci := by omega
      have hno3 : ¬ (12 ≤ t ∧ t < 20 ∧ ck = t - 11) := by omega
      simp only [h_4, h_12, hno1, hno3, ite_false, ite_true, zero_add, add_zero,
        show 4 ≤ t by omega, true_and]
      by_cases hcj : cj = t - 3 <;> simp [hcj]
    · have hno1 : t ≠ ci := by omega
      have hno2 : ¬ (4 ≤ t ∧ t < 12 ∧ cj = t - 3) := by omega
      simp only [h_4, h_12, hno1, ite_false, zero_add, show 12 ≤ t by omega, ht, true_and]
      by_cases hck : ck = t - 11 <;> simp [hck]

lemma lane_fastTerrPack (col : ℕ × ℕ × ℕ) (h1 : col.1 < 4) (h2 : col.2.1 < 9) (h3 : col.2.2 < 9)
    (r : ℕ) :
    lane r (fastTerrPack col) = if r < 280 then terrRowRaw r col % 5 else 0 := by
  let f : ℕ → ℕ := fun a => fastBlock20 (ptsP a) col
  have hf : ∀ a, f a < 8192 ^ 20 := fun a => (lane_fastBlock20 (ptsP a) col h1 h2 h3).1
  have hjoin : ∀ {k lo hi B : ℕ}, B = 8192 ^ k → lo < 8192 ^ k →
      (∀ q, lane q (Nat.add lo (Nat.mul B hi)) = if q < k then lane q lo else lane (q - k) hi) ∧
      (∀ m, hi < 8192 ^ m → Nat.add lo (Nat.mul B hi) < 8192 ^ (k + m)) := by
    intro k lo hi B hB hlo
    refine ⟨fun q => ?_, fun m hhi => ?_⟩
    · change lane q (lo + B * hi) = _; rw [hB]
      by_cases hqk : q < k
      · rw [if_pos hqk]
        have hpow : 8192 ^ k = (8192 ^ (k - q - 1) * 8192) * 8192 ^ q := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        have heq : lo + 8192 ^ k * hi = lo + (hi * 8192 ^ (k - q - 1) * 8192) * 8192 ^ q := by
          rw [hpow]; ring
        unfold lane
        rw [heq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_right]
      · rw [if_neg hqk]
        have hqeq : q = k + (q - k) := by omega
        conv_lhs => rw [hqeq]
        unfold lane
        rw [pow_add, ← Nat.div_div_eq_div_mul, mul_comm (8192 ^ k) hi,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
          Nat.div_eq_zero_iff.mpr (Or.inr hlo), zero_add]
    · change lo + B * hi < _; rw [hB, pow_add]
      have hle : hi + 1 ≤ 8192 ^ m := hhi
      calc lo + 8192 ^ k * hi < 8192 ^ k + 8192 ^ k * hi := Nat.add_lt_add_right hlo _
        _ = 8192 ^ k * (hi + 1) := by ring
        _ ≤ 8192 ^ k * 8192 ^ m := Nat.mul_le_mul_left _ hle
  let b1 := fastPow 8192 5 20
  let b2 := Nat.mul b1 b1
  let b4 := Nat.mul b2 b2
  let b8 := Nat.mul b4 b4
  have hb1 : b1 = 8192 ^ 20 := fastPow_eq 8192 5 20 (by omega)
  have hb2 : b2 = 8192 ^ 40 := by change b1 * b1 = _; rw [hb1, ← pow_add]
  have hb4 : b4 = 8192 ^ 80 := by change b2 * b2 = _; rw [hb2, ← pow_add]
  have hb8 : b8 = 8192 ^ 160 := by change b4 * b4 = _; rw [hb4, ← pow_add]
  have hpair : ∀ a, (∀ q, lane q (Nat.add (f a) (Nat.mul b1 (f (a + 1)))) =
      if q < 40 then lane (q % 20) (f (a + q / 20)) else 0) ∧
      Nat.add (f a) (Nat.mul b1 (f (a + 1))) < 8192 ^ 40 := fun a => by
    obtain ⟨hl, hlt⟩ := hjoin hb1 (hf a)
    refine ⟨fun q => ?_, hlt 20 (hf (a + 1))⟩
    rw [hl q]
    by_cases h20 : q < 20
    · rw [if_pos h20, if_pos (by omega), Nat.mod_eq_of_lt h20,
        show q / 20 = 0 by omega, add_zero]
    · rw [if_neg h20]
      by_cases h40 : q < 40
      · rw [if_pos h40, show q % 20 = q - 20 by omega, show q / 20 = 1 by omega]
      · rw [if_neg h40]; unfold lane
        rw [Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le (hf (a + 1))
          (Nat.pow_le_pow_right (by omega) (by omega)))), Nat.zero_mod]
  have hquad : ∀ a, (∀ q, lane q (Nat.add (Nat.add (f a) (Nat.mul b1 (f (a + 1))))
      (Nat.mul b2 (Nat.add (f (a + 2)) (Nat.mul b1 (f (a + 3)))))) =
      if q < 80 then lane (q % 20) (f (a + q / 20)) else 0) ∧
      Nat.add (Nat.add (f a) (Nat.mul b1 (f (a + 1))))
        (Nat.mul b2 (Nat.add (f (a + 2)) (Nat.mul b1 (f (a + 3))))) < 8192 ^ 80 := fun a => by
    obtain ⟨hl1, hlt1⟩ := hpair a; obtain ⟨hl2, hlt2⟩ := hpair (a + 2)
    obtain ⟨hl, hlt⟩ := hjoin hb2 hlt1
    refine ⟨fun q => ?_, hlt 40 hlt2⟩
    rw [hl q]
    by_cases h40 : q < 40
    · rw [if_pos h40, hl1 q, if_pos h40, if_pos (by omega)]
    · rw [if_neg h40, hl2 (q - 40)]
      by_cases h80 : q < 80
      · rw [if_pos (by omega), if_pos h80, show (q - 40) % 20 = q % 20 by omega,
          show a + 2 + (q - 40) / 20 = a + q / 20 by omega]
      · rw [if_neg (by omega), if_neg h80]
  obtain ⟨h03, hlt03⟩ := hquad 0; obtain ⟨h47, hlt47⟩ := hquad 4
  obtain ⟨h8B, hlt8B⟩ := hquad 8; obtain ⟨hCD, _⟩ := hpair 12
  obtain ⟨h07, hlt07⟩ := hjoin hb4 hlt03
  obtain ⟨h8D, _⟩ := hjoin hb4 hlt8B
  obtain ⟨htop, _⟩ := hjoin hb8 (hlt07 80 hlt47)
  have hflat : lane r (fastTerrPack col) =
      if r < 280 then lane (r % 20) (f (r / 20)) else 0 := by
    change lane r (Nat.add _ (Nat.mul b8 _)) = _
    rw [htop r]
    by_cases h160 : r < 160
    · rw [if_pos h160, h07 r]
      by_cases h80 : r < 80
      · rw [if_pos h80, h03 r, if_pos h80, if_pos (by omega), zero_add]
      · rw [if_neg h80, h47 (r - 80), if_pos (by omega), if_pos (by omega),
          show (r - 80) % 20 = r % 20 by omega, show 4 + (r - 80) / 20 = r / 20 by omega]
    · rw [if_neg h160, h8D (r - 160)]
      by_cases h240 : r < 240
      · rw [if_pos (by omega), h8B (r - 160), if_pos (by omega), if_pos (by omega),
          show (r - 160) % 20 = r % 20 by omega, show 8 + (r - 160) / 20 = r / 20 by omega]
      · rw [if_neg (by omega), hCD (r - 160 - 80)]
        by_cases h280 : r < 280
        · rw [if_pos (by omega), if_pos h280, show (r - 160 - 80) % 20 = r % 20 by omega,
            show 12 + (r - 160 - 80) / 20 = r / 20 by omega]
        · rw [if_neg (by omega), if_neg h280]
  rw [hflat]
  by_cases hr : r < 280
  · simp only [hr, ite_true, f]
    rw [(lane_fastBlock20 (ptsP (r / 20)) col h1 h2 h3).2 (r % 20) (by omega)]
    congr 1
    simp only [terrRowRaw]
    by_cases h4 : r % 20 < 4
    · rw [if_pos h4, show Nat.ble (r % 20 + 1) 4 = true from Nat.ble_eq.mpr h4, cond_true]
      by_cases hc : col.1 = r % 20
      · simp [hc]
      · cases hb : col.1.beq (r % 20) <;> [simp [hc]; exact absurd (Nat.eq_of_beq_eq_true hb) hc]
    · have hb4 : Nat.ble (r % 20 + 1) 4 = false := by
        cases hb : Nat.ble (r % 20 + 1) 4 <;> [rfl; exact absurd (Nat.le_of_ble_eq_true hb) h4]
      rw [if_neg h4, hb4, cond_false]
      by_cases h12 : r % 20 < 12
      · rw [if_pos h12, show Nat.ble (r % 20 + 1) 12 = true from Nat.ble_eq.mpr h12, cond_true]
        by_cases hc : col.2.1 = r % 20 - 3
        · simp [hc]
        · cases hb : col.2.1.beq (r % 20 - 3) <;>
            [simp [hc]; exact absurd (Nat.eq_of_beq_eq_true hb) hc]
      · have hb12 : Nat.ble (r % 20 + 1) 12 = false := by
          cases hb : Nat.ble (r % 20 + 1) 12 <;> [rfl; exact absurd (Nat.le_of_ble_eq_true hb) h12]
        rw [if_neg h12, hb12, cond_false]
        by_cases hc : col.2.2 = r % 20 - 11
        · simp [hc]
        · cases hb : col.2.2.beq (r % 20 - 11) <;>
            [simp [hc]; exact absurd (Nat.eq_of_beq_eq_true hb) hc]
  · simp [hr]

def terrCols : BArr (ℕ × ℕ × ℕ) :=
  (.fork 140 (.fork 70 (.fork 35 (.fork 17 (.fork 8 (.fork 4 (.fork 2 (.fork 1 (.leaf (1,8,8))
  (.leaf (2,8,8))) (.fork 1 (.leaf (3,7,8)) (.leaf (3,8,7)))) (.fork 2 (.fork 1 (.leaf (1,7,8))
  (.leaf (2,8,7))) (.fork 1 (.leaf (3,7,7)) (.leaf (0,8,8))))) (.fork 4 (.fork 2 (.fork 1 (.leaf
  (1,3,8)) (.leaf (1,6,8))) (.fork 1 (.leaf (2,8,3)) (.leaf (2,8,6)))) (.fork 2 (.fork 1 (.leaf
  (3,1,8)) (.leaf (3,4,8))) (.fork 1 (.leaf (3,8,2)) (.fork 1 (.leaf (3,8,5)) (.leaf
  (3,8,8))))))) (.fork 9 (.fork 4 (.fork 2 (.fork 1 (.leaf (0,7,8)) (.leaf (0,8,7))) (.fork 1
  (.leaf (1,2,8)) (.leaf (1,3,7)))) (.fork 2 (.fork 1 (.leaf (1,5,8)) (.leaf (1,6,7))) (.fork 1
  (.leaf (1,7,3)) (.fork 1 (.leaf (1,7,6)) (.leaf (1,8,2)))))) (.fork 4 (.fork 2 (.fork 1 (.leaf
  (1,8,5)) (.leaf (1,8,7))) (.fork 1 (.leaf (2,1,8)) (.leaf (2,3,7)))) (.fork 2 (.fork 1 (.leaf
  (2,4,8)) (.leaf (2,6,7))) (.fork 1 (.leaf (2,7,3)) (.fork 1 (.leaf (2,7,6)) (.leaf
  (2,7,8)))))))) (.fork 17 (.fork 8 (.fork 4 (.fork 2 (.fork 1 (.leaf (2,8,1)) (.leaf (2,8,4)))
  (.fork 1 (.leaf (3,1,7)) (.leaf (3,2,7)))) (.fork 2 (.fork 1 (.leaf (3,4,7)) (.leaf (3,5,7)))
  (.fork 1 (.leaf (3,7,1)) (.leaf (3,7,2))))) (.fork 4 (.fork 2 (.fork 1 (.leaf (3,7,4)) (.leaf
  (3,7,5))) (.fork 1 (.leaf (1,8,3)) (.leaf (1,8,6)))) (.fork 2 (.fork 1 (.leaf (2,3,8)) (.leaf
  (2,6,8))) (.fork 1 (.leaf (2,8,2)) (.fork 1 (.leaf (2,8,5)) (.leaf (3,2,8))))))) (.fork 9
  (.fork 4 (.fork 2 (.fork 1 (.leaf (3,3,7)) (.leaf (3,5,8))) (.fork 1 (.leaf (3,6,7)) (.leaf
  (3,7,3)))) (.fork 2 (.fork 1 (.leaf (3,7,6)) (.leaf (3,8,1))) (.fork 1 (.leaf (3,8,4)) (.fork 1
  (.leaf (1,1,8)) (.leaf (1,2,3)))))) (.fork 4 (.fork 2 (.fork 1 (.leaf (1,2,6)) (.leaf (1,3,2)))
  (.fork 1 (.leaf (1,3,5)) (.leaf (1,4,8)))) (.fork 2 (.fork 1 (.leaf (1,5,3)) (.leaf (1,5,6)))
  (.fork 1 (.leaf (1,6,2)) (.fork 1 (.leaf (1,6,5)) (.leaf (2,0,8))))))))) (.fork 35 (.fork 17
  (.fork 8 (.fork 4 (.fork 2 (.fork 1 (.leaf (2,1,3)) (.leaf (2,1,6))) (.fork 1 (.leaf (2,3,1))
  (.leaf (2,3,4)))) (.fork 2 (.fork 1 (.leaf (2,4,3)) (.leaf (2,4,6))) (.fork 1 (.leaf (2,6,1))
  (.leaf (2,6,4))))) (.fork 4 (.fork 2 (.fork 1 (.leaf (2,8,0)) (.leaf (3,0,8))) (.fork 1 (.leaf
  (3,1,2)) (.leaf (3,2,4)))) (.fork 2 (.fork 1 (.leaf (3,5,1)) (.leaf (3,5,4))) (.fork 1 (.leaf
  (3,8,0)) (.fork 1 (.leaf (0,8,2)) (.leaf (1,0,8))))))) (.fork 9 (.fork 4 (.fork 2 (.fork 1
  (.leaf (1,8,0)) (.leaf (2,0,7))) (.fork 1 (.leaf (2,7,0)) (.leaf (0,1,8)))) (.fork 2 (.fork 1
  (.leaf (0,7,7)) (.leaf (1,0,7))) (.fork 1 (.leaf (1,2,7)) (.fork 1 (.leaf (1,5,7)) (.leaf
  (1,7,0)))))) (.fork 4 (.fork 2 (.fork 1 (.leaf (1,7,2)) (.leaf (1,7,5))) (.fork 1 (.leaf
  (1,7,7)) (.leaf (2,1,7)))) (.fork 2 (.fork 1 (.leaf (2,4,7)) (.leaf (2,7,1))) (.fork 1 (.leaf
  (2,7,4)) (.fork 1 (.leaf (2,7,7)) (.leaf (0,2,8)))))))) (.fork 17 (.fork 8 (.fork 4 (.fork 2
  (.fork 1 (.leaf (0,3,8)) (.leaf (0,5,8))) (.fork 1 (.leaf (0,6,8)) (.leaf (0,8,3)))) (.fork 2
  (.fork 1 (.leaf (0,8,6)) (.leaf (1,3,3))) (.fork 1 (.leaf (1,3,6)) (.leaf (1,6,3))))) (.fork 4
  (.fork 2 (.fork 1 (.leaf (1,6,6)) (.leaf (2,2,3))) (.fork 1 (.leaf (2,2,6)) (.leaf (2,2,8))))
  (.fork 2 (.fork 1 (.leaf (2,3,2)) (.leaf (2,3,3))) (.fork 1 (.leaf (2,3,5)) (.fork 1 (.leaf
  (2,3,6)) (.leaf (2,5,3))))))) (.fork 9 (.fork 4 (.fork 2 (.fork 1 (.leaf (2,5,6)) (.leaf
  (2,5,8))) (.fork 1 (.leaf (2,6,2)) (.leaf (2,6,3)))) (.fork 2 (.fork 1 (.leaf (2,6,5)) (.leaf
  (2,6,6))) (.fork 1 (.leaf (3,1,3)) (.fork 1 (.leaf (3,1,6)) (.leaf (3,2,2)))))) (.fork 4 (.fork
  2 (.fork 1 (.leaf (3,2,3)) (.leaf (3,2,5))) (.fork 1 (.leaf (3,2,6)) (.leaf (3,3,1)))) (.fork 2
  (.fork 1 (.leaf (3,3,2)) (.leaf (3,3,4))) (.fork 1 (.leaf (3,3,5)) (.fork 1 (.leaf (3,3,8))
  (.leaf (3,4,3)))))))))) (.fork 70 (.fork 35 (.fork 17 (.fork 8 (.fork 4 (.fork 2 (.fork 1
  (.leaf (3,4,6)) (.leaf (3,5,2))) (.fork 1 (.leaf (3,5,3)) (.leaf (3,5,5)))) (.fork 2 (.fork 1
  (.leaf (3,5,6)) (.leaf (3,6,1))) (.fork 1 (.leaf (3,6,2)) (.leaf (3,6,4))))) (.fork 4 (.fork 2
  (.fork 1 (.leaf (3,6,5)) (.leaf (3,6,8))) (.fork 1 (.leaf (3,8,3)) (.leaf (3,8,6)))) (.fork 2
  (.fork 1 (.leaf (0,0,0)) (.leaf (0,8,1))) (.fork 1 (.leaf (0,8,4)) (.fork 1 (.leaf (1,0,0))
  (.leaf (1,1,3))))))) (.fork 9 (.fork 4 (.fork 2 (.fork 1 (.leaf (1,1,6)) (.leaf (1,3,1)))
  (.fork 1 (.leaf (1,3,4)) (.leaf (1,4,3)))) (.fork 2 (.fork 1 (.leaf (1,4,6)) (.leaf (1,6,1)))
  (.fork 1 (.leaf (1,6,4)) (.fork 1 (.leaf (1,8,1)) (.leaf (1,8,4)))))) (.fork 4 (.fork 2 (.fork
  1 (.leaf (2,0,0)) (.leaf (2,0,2))) (.fork 1 (.leaf (2,0,3)) (.leaf (2,0,5)))) (.fork 2 (.fork 1
  (.leaf (2,2,0)) (.leaf (2,3,0))) (.fork 1 (.leaf (2,5,0)) (.fork 1 (.leaf (2,6,0)) (.leaf
  (3,0,0)))))))) (.fork 17 (.fork 8 (.fork 4 (.fork 2 (.fork 1 (.leaf (3,0,3)) (.leaf (3,0,6)))
  (.fork 1 (.leaf (3,1,1)) (.leaf (3,1,4)))) (.fork 2 (.fork 1 (.leaf (3,3,0)) (.leaf (3,4,1)))
  (.fork 1 (.leaf (3,4,4)) (.leaf (3,6,0))))) (.fork 4 (.fork 2 (.fork 1 (.leaf (0,2,7)) (.leaf
  (0,5,7))) (.fork 1 (.leaf (0,7,2)) (.leaf (0,7,5)))) (.fork 2 (.fork 1 (.leaf (1,0,2)) (.leaf
  (1,0,3))) (.fork 1 (.leaf (1,0,5)) (.fork 1 (.leaf (1,0,6)) (.leaf (1,2,0))))))) (.fork 9
  (.fork 4 (.fork 2 (.fork 1 (.leaf (1,2,2)) (.leaf (1,2,5))) (.fork 1 (.leaf (1,3,0)) (.leaf
  (1,5,0)))) (.fork 2 (.fork 1 (.leaf (1,5,2)) (.leaf (1,5,5))) (.fork 1 (.leaf (1,6,0)) (.fork 1
  (.leaf (2,0,1)) (.leaf (2,0,4)))))) (.fork 4 (.fork 2 (.fork 1 (.leaf (2,1,0)) (.leaf (2,1,2)))
  (.fork 1 (.leaf (2,1,5)) (.leaf (2,2,1)))) (.fork 2 (.fork 1 (.leaf (2,2,4)) (.leaf (2,2,7)))
  (.fork 1 (.leaf (2,4,0)) (.fork 1 (.leaf (2,4,2)) (.leaf (2,4,5))))))))) (.fork 35 (.fork 17
  (.fork 8 (.fork 4 (.fork 2 (.fork 1 (.leaf (2,5,1)) (.leaf (2,5,4))) (.fork 1 (.leaf (2,5,7))
  (.leaf (2,7,5)))) (.fork 2 (.fork 1 (.leaf (3,0,4)) (.leaf (3,1,0))) (.fork 1 (.leaf (3,4,0))
  (.leaf (0,1,7))))) (.fork 4 (.fork 2 (.fork 1 (.leaf (0,4,7)) (.leaf (0,7,1))) (.fork 1 (.leaf
  (0,7,4)) (.leaf (1,0,1)))) (.fork 2 (.fork 1 (.leaf (1,0,4)) (.leaf (1,1,0))) (.fork 1 (.leaf
  (1,1,2)) (.fork 1 (.leaf (1,1,5)) (.leaf (1,1,7))))))) (.fork 9 (.fork 4 (.fork 2 (.fork 1
  (.leaf (1,2,1)) (.leaf (1,2,4))) (.fork 1 (.leaf (1,4,0)) (.leaf (1,4,2)))) (.fork 2 (.fork 1
  (.leaf (1,4,5)) (.leaf (1,4,7))) (.fork 1 (.leaf (1,5,1)) (.fork 1 (.leaf (1,5,4)) (.leaf
  (2,1,1)))))) (.fork 4 (.fork 2 (.fork 1 (.leaf (0,0,8)) (.leaf (0,2,3))) (.fork 1 (.leaf
  (0,6,2)) (.leaf (0,6,5)))) (.fork 2 (.fork 1 (.leaf (0,8,0)) (.leaf (0,0,7))) (.fork 1 (.leaf
  (0,1,3)) (.fork 1 (.leaf (0,1,6)) (.leaf (0,4,6)))))))) (.fork 17 (.fork 8 (.fork 4 (.fork 2
  (.fork 1 (.leaf (0,7,0)) (.leaf (0,1,2))) (.fork 1 (.leaf (0,0,2)) (.leaf (0,0,3)))) (.fork 2
  (.fork 1 (.leaf (0,0,5)) (.leaf (0,0,6))) (.fork 1 (.leaf (0,2,0)) (.leaf (0,2,2))))) (.fork 4
  (.fork 2 (.fork 1 (.leaf (0,3,0)) (.leaf (0,3,3))) (.fork 1 (.leaf (0,3,6)) (.leaf (0,5,0))))
  (.fork 2 (.fork 1 (.leaf (0,5,5)) (.leaf (0,6,0))) (.fork 1 (.leaf (0,6,3)) (.fork 1 (.leaf
  (0,6,6)) (.leaf (2,2,2))))))) (.fork 9 (.fork 4 (.fork 2 (.fork 1 (.leaf (2,2,5)) (.leaf
  (2,5,5))) (.fork 1 (.leaf (3,3,3)) (.leaf (3,3,6)))) (.fork 2 (.fork 1 (.leaf (3,6,3)) (.leaf
  (3,6,6))) (.fork 1 (.leaf (0,0,1)) (.fork 1 (.leaf (0,0,4)) (.leaf (0,1,0)))))) (.fork 4 (.fork
  2 (.fork 1 (.leaf (0,4,0)) (.leaf (0,1,1))) (.fork 1 (.leaf (0,1,4)) (.leaf (0,4,1)))) (.fork 2
  (.fork 1 (.leaf (0,4,4)) (.leaf (1,1,1))) (.fork 1 (.leaf (1,1,4)) (.fork 1 (.leaf (1,4,1))
  (.leaf (1,4,4)))))))))))

def terrU_0 : List ℕ := [
  0x4dc2940004dc0e14185010001006402d040185009a49061c2d045b86261c49108801b71248b48a40a4a10032a229c0910d880081a86340948c6c22e04cb4c84110580046044842d06448526803030042620d88d000848969972390361991a7222593184022e30e2481,
  0x8d90000000000000200010001020007184526d80092c87148804a282400c8c84430c849060810000950b8208e06482e002020000a4d22236546a02d22134a060111011b89b40a0ca90c6802808e171149910045002068091822040b4140c40dc2816dc21a82148a30c,
  0x11002000100010000071831b8000d80008d00081244c391860b6190182886000000192d04400000000000180002000502216c01214190211000000130503022942cc0880c18008041206100c00000104212038cc9116c08cc2198c244212301c64b409,
  0x8d90000000000000020000000000000000000020c00000000000000000800000e020324000400000800000080080081100300204001062010408841800000000000000004325b0c08c36981230902400000e470284822048a04088980006470a01940311a,
  0x8d901904000000002000100010200071891a6d80092003120804984242cc8086030c846060809800950b8200200080d00202000090d22236526a02d22134a06031100536a080a2c230a6a02808c15114991084000206808002204134140c40dc2808d421b82128a264,
  0x1100200002000400007208cb8006d80006e000810b2c341060b21c2189108000000192d46000000000000180002000502212c01214190a11000000220a031b4a281b0100e04002cc2406100e30000108c18002a45040c090861c2c152211201b04a443,
  0x8d90000006480000020000200000000000000048c00000000000c00400800000e02000000000008c80c00108008008124030138540106238040880db0030000000001006902510c070b48012309829000010c6d971048928a0dc68a60249c713018401119,
  0x146402000000000000000000030000006000000c080048100001040068000000000009801b0c000000001200001008000000000000000000000000000000000000000485860020081800200048000000000000000011800149061b60010240360009801b000401062,
  0x1100090030000800008886184000200004100082400d201a42321a0206a360000001b2430000000000000200024880c86182802216482dc8000000dc0132017034990d02a100002110a08808800002068b00280a0d40c962449180c1202c02634cb711,
  0x140032400000000030002c80000000000000012000000000000001000000000008c000000400048051000848000000362041b29900000251801b01400200000000004091002100010881c4000880d80000880931209202000cc2002012012c102249a000,
  0x80000000c80028000032000000000000000002008000000000000000000000000000000000000000000000000000000000000000000a000000002001801200081840000001800240008000341801340000400100265800b6c046009c,
  0x20010000000000000000048000000000000000000000000000800000000000000180c00000000024000000140000000000000190000000000000002080040008400000000000000001200d98482118000838018000d0008000063004,
  0x8d90c10010000000200010001020007188522c00110c87048802e281200a8c84430d049400810000950b8208e06480d002021000a4d22a36546a02d22134a36c311011069b45c24931a00a2000a091440002004002068090349a41b32244400b4894642918e1624298,
  0x11002000000024000025091b6000cb0002c80084a44e490c80b61c0080928000000095104000000000000000802000202085007134d829140000000b0517048188c10888508008c30a46600980000200218022484214da1032648c025206301c682881,
  0x8d90006000400010020000000000000000000020c000000000000000008000002301b20000400000a00201080080041900300110001000010000841b0c40000000000c06586a300008191809a1088500000e47190c12c861a10089001031c6c10596c0083,
  0x846080080000000000000000030000006c84c28e10206a12406a36142cc8003009203132181000000000120105080880000006136030040590004000010004040c406304a4992a170925204090b4011230982d80000500949206db4498c15012240e000900250a064,
  0x1100080030080800006006a00000180004100086d92c966122381a0086da80000002466200000000000001a00080006000210048128c81b6800000130c842060b45911820a80025061810062000000891b00080a31c8900912918131102e2002259651,
  0x840030002000400030000000000000000000011000000000000000000400000000008000000000000000004804002236040030800008400026182100430000000000800440431000c340002408060002051000405a8500a10404204188c904329930c841,
  0x800000068000c0000c80000000000000000000088000000000000000000000000000000002200000030800008000020000000430028000000040000000000000030000000000820000030020000804000100180c04c001b40061a,
  0x100000000000000000000000000000000000000000000000000400000000000000000022000000308001082010208000068900000000000000004300000308002208040000000000211c6980c20000584086a088000062040b
]
def terrU_1 : List ℕ := [
  0x490d42102030000828006006a040002000041421024011201a51b88306361a70149440b08201c50429b08872000062249000109a6098d16934400132808cb20160b2410034c96c06c484b4d31202080183190240d41034c966144868349a291719660293,
  0x40000180000000000000037000000000001000800400000100c00000020225182900580004000048040246630000012a00182020010000000000c00cb60b0808d82200830602a00000800cc8986940d805a91941382028c6190c4689,
  0xd00100030000800008a06a040002000041001024011201a41b80302061a60000001b2800000000000000180000180486148c042168a3186000000888cb20160b2c101840c0000407020c40e06000200136006d345b61a6a2622623109642022259010,
  0x3200d36106430000845004486a040002000041025024011201a51b88302361a72449c40b08401c50929a0808886004002d98182c36010c332141080a8e18cb20160b3012416886401198048980200580182225104e10509126db45b3132190c129c044851,
  0x40000000000000000000021000000000000000000400000101180000000220180100500004000016040000220000000000182030000000000000002426200804008000830083180001200524c00196d800251b01029029c6190c068c,
  0xd00100030000800008806a040002000041001024011201a41b80302061a60000001b28400000000000001800001804862144042168884060000008a8cb20160b30111841900005885a0c405b6000206130006d349b61a69a622623109641023259010,
  0x2dc0044002c00000028808480000000000000010400000000000000000c200002300960000200000a0040202d060080b84981a2cb02021a0831100e46530000000000402c33124c044a51150a0d885000004951941205a4490840136944c485b6c040c703,
  0x400000000000000000000200000000000000000000000000b1000000000220000080400000000000000000000000000000000000000000000000006080040006000000000000000000c8002700402000083602000010000000003000,
  0x600200010001000007003188000180008200204800e400c80960101820c2000000095030000000000000080046980902010c081a5106832000000d16514022114020d00e000070c6cc0440c86000080c100290a0816cc2c93018013204124594d3808,
  0x4510022007000000044404d80000000000000020800000000000000000820000190116000030000140030182e020061171a42465c0184090c10c36218890000000000004d94d944061c6e32d40506a00001128c86146882920034226620a141225484a8c0,
  0x80040002800000000000044001000014004230001036046000500202c00990d1,
  0x1000000000000000000400000101000000000220180080400004000000040000000000000000182200000000000000006426200808408000830083180000500808082044d808031981022028961968b689,
  0x40000180000000000000037000000000001000800400000100c00000020225182900480004206148040a36a30004012a10192c40c00000000000404d901000309c4204020988800000800c311162464011a9106230d824365924161a,
  0xd00100030000800002a06a040002000041001024011201a41b80302061a60000001b2800000000000000081004000a00108c080431125c3000001118cb20160b30101840a0004400020c20e08000104130016ca8d39206a2612803619718022659712,
  0x2dc0042004c00000026809000000000000000014400000000000000001000000646180102020000090020102d06004238492020910206108440508227200000000000406606891006192614990204480000495206e304a71801901a2a32648147036c9694,
  0x40000200000000000000036800000000001000800c00000080400000010225202a00580000006148040119230004036510002020c200000000004012304909821b2100200201200000c80492019092410248040a0300024001000001,
  0x600200010001000008003188000180008200204800e400c80960101820c2000000095030000000000000140002201180011006c28e12144c00000606514022114820c881c00046020c0406100000208c90048c820b8982924d98094d089c0044144e2,
  0x48900260030000000484060800000000000000440000000000000000000000005a6200102040000130010082c80004220d001c22460060151400002185400000000004092169b00040961a8980d009800000a8d240146481a01390b10b0e181a4cb082080,
  0x4180000011000006000040000000810000000000000000000000000020000000001020000020830c00c06001100104d88c000b40820c,
  0xd00100030000800008a06a040002000041001024011201a41b80302061a60000001b2800000000000000080000180886148c08017112583000008618cb20160b28101840c0004400020c10e04000104136046cb0638606a26628230d945802231351b
]
def terrU_2 : List ℕ := [
  0x6480604204410001037006e03188000180008226a04800e400c90964111c20c32125421130201350c6630504e020041991241484c20a4604d082060991365140221144245351124052264c0c90984900084802d82588040022d191c40002249a2e2282459,
  0x40000100000000000000037000000000000c00800400000100c00000030138d82900580004000048040095230000048c801820200400000000008031b61b0407086080831102a00000080cb6208ca6d80d02a22134586526194d2088,
  0x600200010001000007183188000180008200204800e400c80960101820c2000000095020000000000000080002000902216c080230448a20000001365140221140209825c0008034241210d04000180108020838d36d921b6480116a110b0038106d3,
  0xdc09a4185020000c06407184c860000800061829890005b0136d228200b4134cb48b4224c20218e229c0904e02000000922226cc40c08870372060928a2a280442284428b30c50009265930c02065801086051164b48851250a2c28485083022e0641201,
  0x40000000000000000000011000000000000000000400000101200000000130180100480004000034040000210000000000182040000000000000006496240408c080008300825000012011c8986018d80404a141022064a6194d4089,
  0x600200010001000007203188000180008200204800e400c80960101820c20000000950100000000000000800020009020b04080230201a20000001065140221144205824900081385412104440001821060208390b6d92116480120a11090008106d3,
  0x84c0026003000000048404d80000000000000010c000000000000000000200001901260000000001400301868880022351b42465a02021980b10872472100000000010041245268032350b2e20588a00000a00c930388a5130d06240485194238892824e4,
  0x300000000000000000000200000000000000000000000000c0c00000000210000100800000000000000000000000000000000000000000000000006080040003000000000000000000c800232080c200003204200110000000000000,
  0x980180020000c00002d84c860000800061801890005b0136122020084134000000128c30000000000000100040501204206c061c0cc04b4c00001222a28044229040d06000006e06cb0e10c04000100c16020024440c84646080046605124d9408058,
  0x30c0018006800000014c032000000000000000408000000000000000010400001401c20000300001900201032020080a7222108210088134da04461c8500000000001006937132c04d245c68b0182c80000000a249261025a04900b6e08c425b2e04c488c,
  0x800400044000000000000420010000160022200008380380005001830009b062,
  0xc00000000000000000800000200c00000000210080100800008000000030000000000000000084180000000000000006822180806806001010104a000005010061040244810071a62041829220a309112,
  0x40000100000000000000037000000000000c00800400000100c00000030138d82900500004206148040484230004048c90193030c30000000000005220e00018cb8088120488800000080c291985a643050289423710609659654019,
  0x600200010001000005183188000180008200204800e400c80960101820c20000000950200000000000001010041811842464060b0ca50c5000000616514022115020988d400044406405309820002081060084071b8d929b6490116610180034938c1,
  0x84c0022007000000044404180000000000000014c000000000000000008000009a62001840300001300100868880020b51b0226610202092930c84237110000000001008234920003214cb2da1188980000a00d124b9027110c361c8499194638492824e4,
  0x30000080000000000000012800000000000401000c000000800000000402166050008800000061360301a2d90004025190004040c10000000000c049164c0882132180a01200d80000a009228189351900c4041082c0024002880099,
  0x980180020000c00006004c860000800061801890005b0136122020084134000000128c10000000000000240002000d800010024485a42084000001c2a280442290405060b00089841308082000001865160269441160850c80a61a85870b00384285c,
  0x2640016008800000012c064800000000000000180000000000000000000000011121000880200001c00301831800080309081a30922081908a10001c84c00000000004049365b08088b7228a40106e00000400888db20389b12125151a8c450a101449890,
  0x4180000011000006000040000000810000000000000000000000000040000000001010000040c108004020008802071090000c21820c,
  0x980180020000c00002c84c860000800061801890005b0136122020084134000000128c40000000000000200002080e041c3002146548d28c00006802a280442284410866000088309b0a010800001862060260145970a50926201a602248001600463
]
def terrU_3 : List ℕ := [
  0x880100040000400008886043000d300041001871230b41161c02001045b6000000236ca00000000000001000021010861b30049b29181b6000001110014016c191804840c4c04c06c98c00200000206d880108100109c20010811841901000012028a,
  0x800400004000045071b4800240004580006cb2090212206020206d840000002466220000000000000800002009880a5004c889b81a6c00000580522d26230a31002d480028c85c71305820000846020480860c7110844198cc00931100249b492,
  0x580200010001000002d885050012300025002082369820300a4100208a06000000118042000000000000200004000e042360021c8636da9000000d211b6c98c36c00088232c04980e40440486000088412022636d929431a6e420b70c65c018322800,
  0x30000000000000000002180000031000202180c31000000000000000000000c008100010110801c1006000000032010c40902840c00880102d0700023518021,
  0x80040000400004502534800240008580006d06098a122040202070840000002466220000000000000800002009880a5004c889b81a6c000005811a4c82238831182d980044405c71305020000841020008040b9110036180c8919308002698423,
  0x1100100030000800004600a12000500000480082426d231a41b81a01070280000001b2a00000000000000100002181188118008c171164c3000001090ca2dc01928106041160066021b2c401860001080980480a05a8200c2319859063658019803681,
  0x30000000000000000002180000040800202188d31000000000000000000000c009b00011170801c0906000000032010c40602840cc0880134d0702021518021,
  0x4000000800006c00000186004c00000000000d000000000000000000000000000000000000000000000000000000000000000131040080000000000070000000000000000000000062040a2000c260220011801200060210b,
  0x1100180020000c00000086ca0000800004a00082530d211a41321c0004d920000001b29b20000000000001800041804001c2408413109033000000e00a126364021805842140065061c4c304820001821240180990a8a051c8118a460126400909b114,
  0x8800000000000000000000000000000000000000000000000000000000000000000000000000086000000000000000000000000000000000000000100004584016000180000000980034882038000808038026d289b01b90b002,
  0x80040000400004506534800240004580006cb2090212204020206d840000002466220000000000000800002009880a5004c889b81a6c000005811a2d26230831002dc80044405c71305020000846020400040b9110046180c8911308002698423,
  0x6800000000000000001100016d0402600100602600000010000109003,
  0x800400004000045031b88001c00044000088b21b0232206020186d900000002466220000000000000800080009880c4804c809b8186c000001a0584d27118e410006380060b2596210884000084602032e170450c6c44dc2cc8513040028c24cc,
  0x1100100030000800008a00514000600000480088d14d982321b41a0206408000000138622000000000000000004080086108802c445846184000000c1198cb0a121b11851c88051a81c2ca0d08000006d18003230986449046c425262372201860a2a0,
  0x30000000000000000002200000030800202100c30400000000000000000000c00430001030880240806000000032010c40906840c00a00102d06400e3518021,
  0x4a068328c0004c80004ca4198a120080020885a80000000000000000000000000000022000000308000080000200000004310a1236d490c01809b00031160401a1108000001180033234624c22c16442132d80240002220d1,
  0x1100180020000c00002c86026000880004a00084496e211c41301c00851820000000a4a22000000000000200004000e041a2407012e350b4c00000e00030586982d11007018802a261a48910040000808a4046d14d90548580ca68240108c00b64130a,
  0x1000004000000000000000000000008100004c00000400180000086000044996c040004005b400002898600064400,
  0x800400004000045071b88001c0004580006cb2090212206020186d840000002466220000000000000800002009880a5004c889b81a6c00000580504d26230a41002d480028c85971305820000846020180b60c6916844d98dc009311002483492,
  0x30000000000000000004180000011000200180c01000000000000000000000c008100010110801c1006000000032010c31102840c00080188d0100023500011
]
def terrU_4 : List ℕ := [
  0x980180020000c00004104c860000800061801890005b0136122020084134000000220c10000000000000080006000d800b50042409b2647000009022a280442280405072444010230268b1082000108840046413114a14d94e20c16830c40145098d8,
  0x100000000000000000000000000000000000000000000000000030000000000000000000000000095000000048c80000000040000000000800c80180009106080001100000000900008608d12000d46d12024644ca000722620,
  0x980180020000c00006904c860000800061801890005b01361220200841340000000a2c40000000000000180000200d060c48060c2e021a4000006d02a28044228841106818804e166129b0802000080dc2018110d88d04632616640c961a01481360c,
  0x980180020000c00007084c860000800061801890005b0136122020084134000000220c200000000000002000060009021924042429969270000028b2a28044228c40887134406d29112880580000109218032216c362146008c2599134d101b2d02e2,
  0x80040009000000000000000000900008608212000c16d12000644ca000722620,
  0xd00100030000800008a06a040002000041001024011201a41b80302061a60000001b28100000000000000800082008861184081931929c28000000c8cb20160b2c10585092004020ca0ca0608000109198036d471b12362440a623308718018081104,
  0x3180000000000000000000000000000000000000000000000000020000000000000180000001202226c00002016930000004da0000000000800a002360070880c6020c88000000a280472044a2c00e07122da09041100890c40a,
  0x180020004c00000000000000001180014986134001044034000c8000000001000,
  0x600200010001000007183188000180008200204800e400c80960101820c2000000095040000000000000100002001102216c06128da44c40000009465140221148212085340030308c0630d82000088a440261030c21a2dc30a6118c85200126896d4,
  0x6a00000000000000000000000000000000000000000000000000010000000000000080000000506119000004038490000002620000000000800600126004d84228041186000000446014588cb4400532e35092c409b018463210,
  0x180020005000000000000000000800024608132000c40632000cb8580000da28c,
  0x980000000000000004d00000044c0000018621,
  0x1000000000000000000000000000000000000000000000000000300000000000000000080800000b4800002048cb0000001010000000000400c82090024512087020e080000009000248b8991080946e380a00c4dc0002e3703,
  0xd00100030000800004406a040002000041001024011201a41b80302061a60000002388200000000000001800040005880410041b6a44607000000c88cb20160b2410804100c00208e20c401860002011980271024b61c6034226198e0641019681402,
  0x2400000000000000000000000000000000000000000000000188010000000000000180008001208010000004082810c000048b0000000000800402c81002542d47140206000000a28012db49228a09071c4e266052404c4c8510,
  0x8080000020c00002000030000001020000000000400006e401084c8000930482000000000028cb72165b0808018e449800900088309c,
  0x600200010001000004483188000180008200204800e400c80960101820c20000001970000000000000000800082009881a2008923002c83000000146514022115020008c20405148840520c08000180cc4027144e440c2c92d26106406d9010891408,
  0x4200000000000000000000000000000000000000000000000188020000000000000200004100980138c041800c6980c00002db0000000000400a06431001230e32a40c060000011c60010b0644980dc2a08427140002134196a4,
  0x200000000000000000000000000000000000000000000000000010000000000000000002200000108000008036520000000410000000001000500080006e02130000e000000012000171c7225004632e240c28b8540002cc218,
  0xd00100030000800003186a040002000041001024011201a41b80302061a6000000238840000000000000200004201202207004190a02c17000008198cb20160b28111841b0c02d80d82c31102000200c88048c201209c65171905109026000428a219
]
def terrU_5 : List ℕ := [
  0x1080080040000400004888502000100002080086c008902122440401082180000001c84200000000000000800041805861b28080b50065a28000021c51c60381c6430404c380048c8510d108040002069c4007092db6e19189128204920d901085000b,
  0x180000000000000000000000000000000000000000000000000020000000000000000000000000246400000012a00000000010000000000c00a00080009202200000600000000d80048a08992000d90c120280140c00024220b,
  0x1080080040000400004c88502000100002080086c008902122440401082180000001404100000000000002000020005841b24020b25404484000040251c60381c6031106e260068405909204880001001960248906264990144381026461001b40a6c1,
  0xd00100030000800004506a040002000041001024011201a41b80302061a60000000b6830000000000000080000000d880b4806210e04424400008e38cb20160b3010508a160091951485808800001825060320182121c6e385c1002480cb003862624,
  0x200010009000000000000000000d80048a08012000c00c120000140c00024220b,
  0x600200010001000007183188000180008200204800e400c80960101820c2000000095030000000000000100004201102246006224d24084800000136514022114020108934008c110405801800002065300232465141c25c8cc2218807080218d26d8,
  0x69000000000000000000000000000000000000000000000000000200000000000002000022005060a4c00102242a30800004c800000000008011006040000b89a8230c820000008a80309c51810201b2e051049108100b302613,
  0x100030008800000000000000000500048d02196000818016000a0000000003000,
  0x980180020000c00002c84c860000800061801890005b0136122020084134000000128c20000000000000200006200e04182c020c6448528800000e02a28044229040486e18004040530900c80000106ca4012e400b00940a41c20a49849800b402649,
  0x84800000000000000000000000000000000000000000000000000000000000000000800080804881c24001880a6120c000029c0000000000001201108004da4d940a05880000004320448132344306128b09844449b02124221c,
  0x100030002000000000000000000c000120001c0000016440000a282000008051c,
  0x6800000000000000000d00016d0402600100242600002810000119411,
  0x180000000000000000000000000000000000000000000000000020000000000000000002200000226c00008012a20000000440000000001000a085c0042a46202630902000000d80022128d12611190e4622259422000681240,
  0x600200010001000008883188000180008200204800e400c80960101820c20000001910200000000000000800000008861b2808219184993000000d36514022114c209049a0009195240d80500000180530010408613242cb8d00046906cb023810488,
  0x61000000000000000000000000000000000000000000000001060400000000000002000021005000c4c001020c81b0c00004d800000000008011012000000a8da80b0c820000008a8030544a01030002e071409108100b302613,
  0x2200000030800008000020000000430000000001000006a102084980009a10880000000000388a84801a08000184400000900088309c,
  0x980180020000c00008804c860000800061801890005b01361220200841340000000a0c200000000000001000041010860210070c8d10804400000a02a28044228c40888db0004a42630500500000080ca4008085136995044c18218a081c00c513301,
  0x5200000000000000000000000000000000000000000000000202010000000000000100008100d82128808008040620000002a00000000000c00580080000202132020a08000000e32020416a004000988805b8dc0c402284341a,
  0x800000000000000000000000000000000000000000000000000400000000000000000080800001820000020251b0000001040000000000401180100006d841900009800000004800169a64a48084a00241c21281300048c411,
  0x980180020000c00004d04c860000800061801890005b01361220200841340000000a0c200000000000000000001805840c4c06144e02a44800008832a28044228040988640006db4a26610c840000804820204952249a45a0908cb2da2130020a0109
]
def terrU_6 : List ℕ := [
  0x498480000005200180020000c28002d000202008051009422324971211a51908404352040109000000881c50429b0887000004024204084da10a81480a0400130232012d904a4d90834822000090490d80c00080106624221232034d08946d021b2932d270b000264,
  0x3206d90000005200000000001045000084a02600525107102a349492430c9098841137200140d801b2a422251929204071020041830201c24381a5184112a06120832cc21b46391b6cc6dc84024c4d42910104800204528c141b62100289391344b4d34a45002484d3,
  0x8d80100030000800008a06a34000e00004c000310b2832e061a80b02071900000002464c8000000000000080000180886148c045c2926a36000000882ca10168901c08048a2006816e36d90e04000006040002231105192930242dc3004c001350251b,
  0x40000000000000000000020400000000000000001000000180000000000000100000008806000016010000000000000000108080000000000000001034080c06002000c20208800000e00c264000809000080201890b0142945102d3,
  0x2dc88b00000000001000300010288089880324011205829848024181245a4580c20927102130a001b29840b65a8e411801020001870a62165085070c25c26060008b00388c81b7248d026364072369b3210085180108e045181005109a06464165c10830382204c309,
  0x8d80100030000800008806cb4008e00006c000312448305061a22142069100000002464b80000000000000800001808860200045c29405360000008a2a21104a144c0604812003092136d900b4000006a400384b4e211925a6218d82484d20131034e1,
  0x40000200000000000000036400000000001000801000000180000000010005101000088806000048010128e30000036500100cc00300000000010080c4030c00c80100c20408080000400240186db49005420041869b0002935142d0,
  0x45145c0000000000200010000044407102a14800e405891950049a0242cc8488c202284080409000950c80b64c8db10002040000b4d42085216a02d08634982041130c802320c8215094922806a11214da0988500206809190d866030c0a068048c2a04c361c69349a,
  0x100480000000000000100000800000188180000830000000000030000000000000000000000000095000000048c80000000045200000c00880d00040000000080581000000000500040c00c8062012000024018000000000000,
  0x400000000000000000000360000000000010008000000000010000000000024028801888000000480000002300000000000b00a00000000000000041100b00012020360002012000008804b1208202000c12002c180148402029a400,
  0x8d80100030000800008a06534014e00040c000312448305061a40b42060100000002464c8000000000000080000180886148c045c2926a360000008831a1104890040904902008218e36d90d84000006540046c37033192d44236d80004e4013701484,
  0x400000000000000001000000180400000000000100201008806000000010000000000000000108080000000000000005034080c04c02000c20208800000e011a45860149004020341880b01c2944442d2,
  0x2dc8530000000000100030001026808a08a384811a60029948008b2032000188020d861c01405801b29c40b01902210001020001b90a6148d185070960c2606040880c08828437114616e46c24036898900880a00108184ca71a40b6444c42d2460108309822522200,
  0x8d80100030000800008a06a36000cc0004c80036cb2892e121880900811c80000002464c8000000000000080000180886148c045c2926a36000000882c970470045a0803192000020e470c0906000006040016d21080930d31026c48104db013809410,
  0x400000000000000000000204000000000000000010000001901800000000001400201088060000160100000000000000001080b00000000000000071840a0006002c00c20208a00000e00ca6d000849300081a61890b0942145102d3,
  0x4894cc0000000000200010000048407183190880c460091c50065140241a40860204081920212000950b80b0030091080204008120d42207246a04d22114982010d201380430491329c6222508605134830082000206088022113216526c34046210104d161c0624d0,
  0x200008000000002000080000018018020000000000000000000000000000000000418000001100000600004000000081404818000001000000000000001000600000000000000100040000810000000808000000000000,
  0x40000000000000000000020c00000000000000000800000000000000000000000000008808000016030000000000000000084080000000000000000832180c02c02001010104000000e000265841846004080242049902468a89484c,
  0x8d80100030000800008a06a32400d20004980036cb2892e121a80b01011a40000002464c80000000000000800021008861280045c0926a06000000cb2cb50170011908031b2000020e070b0902000006040006932180d38d30e26e46584db013811410,
  0x40004000000000020802180c00000d8000098480000693819
]
def terrU_7 : List ℕ := [
  0x32000080000000000000018000000000000400c01020000040d80000040116418d20e044000061360001a2d300040251900001a0c10000000000400da8910c04c141805a05882000005800b45928362204c0134020c90db4404e4841,
  0x16400080000000000000008c00000000000400c004200001909000000400b6548db10044080061080301a2c200040251900841b0c10000000000c04210800802c101801c0406c00000580803192988420496e442241046064a6cc208,
  0x41800000110000060000400000008100000000004001089400000140005b1182000000180021044a22e20005100102642c3000418259,
  0x16400080000000000000009000000000000400c00020000090d00000040116648d30c02c040022080401930200080251a01822304000000000008091462100010081808308831000012005c0e20218180c94002021240018d9622683,
  0x32c00200000000000000006c00000000001000800c300001a0c80000010225132890500008000004030128d80000036500084000030000000000003102181002c06101020d08500000c811c2986506480600d442341c4e220a214509,
  0x180000000000000000000000000000000000000000000000000020000000000000000004180000206000006012a400000008200000000010009088b0000094e005b01a2000000180021045222e20185100102642c3000418259,
  0x32c001000000000000000410000000000000000008300000a0200000030000230010088804006122040084220004048c90180890c30000000000808228c908064c2080510205180000c805168984b22309141a80325b094498283842,
  0x17000200000000000000046400000000001000800030000010d80000010225212920400006000026010128cc00000365001080100300000000008065c40c0c00c02100c40e07180000c805101864289006266041b8a38444144248d0,
  0x800000000000000000000000000000000000000000000000000400000000000000000000000001b28000000251800000000200000000004010801a0006906181100900000000c800271051a64b10960262049001200060110b,
  0x17000080000000000000030c00000000000000000c300001401800000400001900201088080022440301931100080251a00240c04000000000008068464910025b2180a21208c80000d80a02ca42161908900c80468a12490285b684,
  0x41800000110000060000400000008100000000004000089100004140005b11820000010800385c68b6e20843108103042c300041b259,
  0x7000200000000000000016800000000001000801030000240d800000102250929204088020061320201190c0004036510206090c200000000004061a0c30406040100131002000000a01146817046430232c20234824106a349020a,
  0x34c00000000000000000046c000000000000000008000001911000000002201400b04000080000220300001c00000000000840100000000000008068c21c1008006001020108c80000000a28c001a2480026d102048c4ca20a21050c,
  0x22000000308000080000200000004300000000000001000000068000000000000000001800469244268010050a61880c2d0000119224,
  0x34c000000000000000000470000000000000000004000000901000000000002400301888040080a2040020dc00020000301820b1020000000000804486240001008000840087200000c804c12391b0580c241822048b0814996c28a4,
  0x13000000000000000000016400000000000000001000000030480000000220020240600006000030010000090000000000108040000000000000409214090408c02000c002000000000000485860a49004466141891384c4144248d4,
  0x2200000030800008000020000000430000000000000000000000000000004000000000000030820c0080018100018418000000008000,
  0x130000000000000000000160000000000000000000000001300800000000001a00402088000080b0000020c900020000300000c1020000000000802040001004000000010004d00000d809c4435014c0004023010202058880118610,
  0x22000000308000080000200000004300000000008001000300068000000100040000001800469225a68010051261890c2d0000119224,
  0x800100030006800000010004000000180016d021a600100522600084250000519423
]
def terrU_8 : List ℕ := [
  0x1000300008000088091964008a00020800921b85060201062000810100000001b29b40000000000001000060010860104085010b12024000000905001a8194020401087000620a320b0202000108a04003222146d00c929425341008a00485a514,
  0x200010000000007204526c00090007100094628628dc40042200830120000000950a8000000000000200006180d02109006a06d470448000009111b89b40a0411204143007201014c009800002068080110202104a00b4400a30d36e0003458203,
  0x2900200010000000007204500400420007100141236c345062342000044420000000001a4000000000000000000080102118c009960b6940c000011211869b4630930186807009210d30990804000088c120384a6481194e151182480a6c901c1130c4,
  0x8080000020c000020000300000010200000000008002000100030000000100040000000800132370c2c00c185c21031b8a000011a61b,
  0x100030000000008980010800c400010800024261241a41800300091000000001b29840000000000001000001810862164085070c25c24000008b00368b01992000844460050b89b2e20008000108584006d00632e212311a65291b6640044018cb,
  0x2900100030000000008806a440012000050800b90889b0d36138230200830000000128c300000000000001800040804860310024964208c88000010b0c868164a6921186e30008c40488931082000200498036904114494212827132226440182e1718,
  0x180000000000000000000000000000000000000000000000000020000000000000000008080000217000002012a30000001030000000000000a00230003088200010c840000000800132368c2c00d185c21031b8a100411a61b,
  0x200010000c00007108a210010300021000049842420c80880000004020000000950c8000000000000200000080d02085006a02d08634800001130c842080a4240e088c20044992145c0a06000206d880491045385c1206c96a245928000340161c,
  0x5200200010000c000070831b8000d80008d00196d068992121961101845320000002464000000000000000800081009021c2004922814c37000000d305030229426305825a0006430807210104000180e26002a09128d28235042db80428300845a2c8,
  0x100000000000000000000000000000000000000000000000000030000000000000000000000000095000000048c80000000040000000000800c801000065840c4001180000001000016082d28000948028016992d302049b003,
  0x2900200010000c00007102a04800a40008d000b01488024000380302025320000000001c4000000000000000004200102094c009920c90b0c00000540cb50226324910012360028a8cb00808800000880120032049c70351125c2233202a301c6e24a3,
  0x8080000020c00002000030000001020000000000800100030000000000010004000001200020439180c00006580102a388000001061a,
  0x100030000000008a00a16800cc00052000008c0042c881880300882460000001b29c40000000000001000060010861390085010960824000000c0c068164388b0d829b6400414893181100000108084032638ca21b4c225c24070364900405a891,
  0x2900100030000000008a06a440012000050800b8088988430128030200a32000000128c40000000000000180000180486148c02490406d88800000880c868164a61911000204008025880204080002004980288950991b4d82819216da663018463681,
  0x6100000040400004000010000000c40000000000400202d80008446801130502000000080038c96d468a0818518188c38ca1006db721,
  0x200010000c00007188a208290400040800080961870300880080030a00000000950b8000000000000200008100d02207006a04d22114800000d208940c6d348306020124025871050400060002066080265470c68230350a69a8992890032e168b,
  0x5200200010000c000071831b8000d80008d001271068b69161961101852080000002464300000000000000800081009022070049228024b7000000d20503022942820c06e20408042886900c80000180926005198022248c85034ca0d42a200871c259,
  0x6100000040400004000010000000c40000000000400002dc0006840001130502000000000047118e04831000126188490d080010120a,
  0x2900200010000c00007183180800840008d000b0548821184036030002a280000000001b4000000000000000006180102226800990092e00c000009405030226325c0884496406032e10e40e060000885120071429b21081a4da61964829101c0514d8,
  0x8002000100030000000100040000000800026060c3000c181c20010b0a0000122613
]
def terrU_9 : List ℕ := [
  0x6480000000000000000102525000630008d000170960b45160440902068c6000000128cb80000000000001800041804000a4c02138518928c000008091c8a230a2521108922c06416918580580000086632004644d85133092233024018a302385c721,
  0x6480080040000400004602a32401120008880012a44140ca82480c01028c8000000095000000000000000200004100d88148806db6c46844400000d88cb0e43002910c80020c00806c04000800000100434034a42e32e428b2a328a324719020801294,
  0x200010001000007108536c004900020801b08b20430881840200846080000000950c8000000000000200006180d020c4006a06d086448000009291944a8800930c831b2401023245080500000206188025016d150146469308b61c85800348440b,
  0x800000000000000000000010d04006001001106000002c0000089600,
  0x80040000400004402018800dc0009080006c26093212200000186888000000246642000000000000080000200988010004c889c0926c000005900465b2216910c02db8009040547100900000084d020041849131111b4834c989b891002511710,
  0x8d80200010001000007186cc80011800050801990881b49361a20c01831a8000000128e320000000000001800081005022070028405b2808400000d22a388c70224311860b80021840288012000001044c40404348c0481126a01090d229a0122202d3,
  0x180000906000000100000000000010d04806001181106000002c2003089600,
  0x100030000800008900527000cb00004000026361269a4184030082c000000001b29940000000000001000001810860b50085070a88424000008911861201c8d00904486001030832e00e00000108884042d04a02e20db3046516217030046e2214,
  0x2900080040000400004500c92000500000480242426126da4032130108c380000001b28a8000000000000100002181188084408c11128c030000009b4a22dc0d149c0c04142004a02032c00580000186d16026520e366001b0ca65211b8e001b409860,
  0x800000000000000000000000000000000000000000000000000400000000000000000000000001b28000000251800000000200000000004011800000060001b00008000000004800470010a00000a00208209a410018108603,
  0x8d80080040000400004587195000230004a001901140064000a61802049a2000000000116000000000000000008000188227000d462126408000001c25130b70b7110500404007030a00200c000002032480269344a30211a2626194c38580118d84e2,
  0x6800000000000000000000016d04026001001126000002d0000121603,
  0x80040000400004502516800cc00051800005b8036a022040000861a40000002466220000000000000800041009880b4c04c849b8196c00000d91006426c469111000488390145b0031002000084082034988830cb3020db4d001b891002409710,
  0x8d802000100010000071871c60010800050801932101349261861c00829c8000000128e320000000000001800042005022460028445b2818400000512542986a22910182da9006c48019110104000104c44004588212632122e350c48228801269c308,
  0x800000000000000000000010004000031001000000002000c0089600,
  0x100030000800008a011a0432c200084800071301305061860320004a80000001b29c40000000000001000040810861088085030960b2400001090d18222db8dc0e080169821888a2430002000109004024d86a34092806034c251970c00445b283,
  0x29000800400004000045005160004800004801104c0026d84034130088c380000001b28a80000000000001000041011880b4c08c19128c23000000d95184e20a15020006622c08036002a20c880001868160100420468165b8480493138d301b91889a,
  0x400000000000000000000000000000018000000000002018600000080,
  0x8d80080040000400004506511000030004a001940262064400a41800049a2000000000126000000000000000006080188094000d482488a08000011c31b11a6937110c87225004028880890884000202d480049944a81805126341482386101161b411,
  0x1000000000000000000000040608002c00c00602000008400000a4218
]
def terrU_10 : List ℕ := [
  0x6480910000000000200010000c37007106a272004b3084c26808228d808310885210c00a62105000950c81350c6630504e02000098d220850c6a02d08634a06091134cb49b6d42a24630132800d81214040d86900206208dc46025a4a20e405b2982816112e170244b,
  0xdc4940000000000000000000406400184510580824d06182c084c05a89b4c04a31032840230c80000020138ca29405084080000000302464c0000012a000841100191b2a145441845a06400024b8200230c820800001002028848b2010d860c80032110304a09a04b,
  0x180020000c00002c84cc6001080007100006210c88510102120084d46000000128d160000000000001800081806041b2003186644249000000a24a42844612800a04094006404e18c20208000182086044dc3244042418c350025b24a00144c319,
  0x40000000000000000000010400000000000000001000000180000000000000100000004c06000034010000000000000000108080000000000000001044081006002000c20208800001100c060000809000045a01890b8948d44c06d3,
  0x84c4cc0000000000100030000c48408884528c001909870450024421249a4984c411a72080908801b29a41a2a48e310801040001a10c6182a48507084d425820108c11a8c941c6110240486408a30932200600000108984000404d90520532c00606a491c61831c218,
  0x180020000c00002d04046007080001100006034c87010100114085046000000128d06000000000000180008180604094803186619149000000a44042a20410c80504194008187118c209c8000183206006140cb6043080c2704003241001649282,
  0x40000180000000000000036400000000000c00801000000180000000020008d00c00104c06000048010246630000012a001010b0010000000000c06514131004604200c20188d000002009c4c829189009a25b81b60389b8d04c36d2,
  0x30c31a0000000000180020000414c02c045328009410870884091301b2537104410146d82031180128d260c50964a0c80186000108614030083184620499108000e31188124108a42d811150009a6ca8080580a00183206cc8a085831b064681308891254410254848,
  0x100900000000000000000000400000002200000440000000000030000000000000000000000000095000000048c80000000048d80000400a00d001c0006906080601100000000500046d04ca72111260260a48801200060110b,
  0x30000080000000000000012000000000000401000000000000c000000400048051000884000000360001b29900000251800c0140020000000000409140110006d84188000980d800001809069872240004c40244469c0530084d4803,
  0x800400004000045091b2028d00034e00002018502c20206248108db2000000246622000000000000080006080988094004c829b81b6c000011c85351c09a52010882480071825a6440086000085002044d38c06034412444c20e1482002294504,
  0x800000000000000000c00000080800000000000200180c08402000000020000000000000000206100000000000000004c38100c04c04000440187000000e00a041860452004028b40861171b663844262,
  0x84c45c0000000000100030000c44408a04a26d00096003115007184098c101880404869a00a06001b29c41a02302110001040060350c61392185010960825820400c0db8d88e26c330166164404168a4a11084500108205182a20dc24230272426048c912618651251,
  0x180020000c00002c84cc0001030007200009210db8536102110008d02000000128d160000000000001800020806041c3003182644239000001234a24804140410a07224002c20e388c0c86000182086020812444cb80184811021b25c0010182e4,
  0x40000000000000000000010400000000000000001000000190200000000000140010084c060000340100000000000000001080c0000000000000009204090006003000c20208a00001100c862000809000045a21890b8948d44c06d3,
  0x2642e20000000000180020000412c02c84035232a320051184061a0201030100013205048010500128d160c0040230d801860040306141a24931806442091080402108240b64c80a8498c34603042e0853040200018320603049082712444300808811251410884810,
  0x400010000000000000040000000020008000000000000000000000000000000000418000001100000600004000000081803608000004000000000000002000800000000000003102040080608100018808000000008000,
  0x30000000000000000000020c00000000000000000800000000000000000000000000008408000018030000000000000000084100000000000000000832180c08c04001010104000000e000265841844804080242049c00b04a09490c,
  0x80040000400004508538800dc0002400006da0496a122042401866000000002466220000000000000800041009880b4c04c849b8196c00000d99183038234041182d98004440597120508000084102041026938516026800e048948b00200845b,
  0x4000200000000000040220000000020000060040000901801
]
def terrU_11 : List ℕ := [
  0x24400000000000000000034c000000000004010004100000c11800000101a66150a1186808002242030030a10182080430c84240430000000000c06da2d91003046d01130502d800005149020c09348a0c44848086e16228a309b709,
  0x5000000000000000000008800000000000800c004200000a0a000000201a2a38d911830020041800200112100841008106061c08100000000004062385408088346006309822000010280b8cb71c66410250980008130b100423043,
  0x200000000000000000041800000110000841008104000008100000000004009029c00020166011c11060000001a80126225a48800240422049c02200a252509,
  0x5000000000000000000008c00000000000800c00020000220e000000000c28b8d10d86808000000030000210000000000084240000000000000008921000403020000090c05100000e00593218c44440c00542204188e088a6ca208,
  0x13000000000000000000016400000000000c00800430000240e00000000138c928a0600006000030010000090000000000108040000000000000001014081002002000c20208000000d800224081c69000040c01888c1244144588d8,
  0x1000000000000000000000000000000000000000000000000000000000000000000000041800000a4c00084148090400000800000000000c001029000020960011c0d160000001a80126230248801140422369c02200a252509,
  0x13000000000000000000040800000000000000000030000140180000030000190020104c02006126020040530206180c41204490c400000000010064b6e30c08449080900480c80000432a191390b6980822916103036c92d97010a3,
  0x46800000000000000000003000000000000401000010000020500000000216645230a00004000002040000200000000000182000000000000000008586220402808000830082c80000400a42508040d8104024610201061619711292,
  0x200000000000000000000000000000000000000000000000000010000000000000000000000000128c000000365000000000300000000010006001b0006906101080d00000000a000365045260c1246026014a001200060110b,
  0x46800000000000000000010c000000000000000004100001901000000200001400301884080041b40300110c00841008104141108100000000004052248a0803012600d81200a00001028cc25a2624d00c38dc4188424a48944440ca,
  0x40000000000000000008080000020c00108201020800001020000000000801085090004422980cb0e020000005c6012046a051008060321884301c0144a28d2,
  0x26800000000000000000022400000000000401000c100001105000000102165c5230a08406002210010030a00182080430d08100430000000000c08130411000830d00240806500000c94e10212dc4c010430820009430024000a621,
  0x170000000000000000000464000000000000000010000002310800000001300a00c04000060022260100308c00080000201080104300000000004090429908088160011811011800008805181265b6ca10460961028410a414899913,
  0x20000000000000000006100000040400082100830400000c40000000000800900c30006c406001204080000001a8047142924c10424226188cc01000a691403,
  0x17000000000000000000046800000000000000000c000001300800000300001a0040204c020061260200404c0206180c412060a0c40000000001002627230008429080880c80d00000432998d390b4990822996103036893197010a3,
  0x488000000000000000000430000000000000000004000000411800000002100100a0900004006120040040640004000010182010c40000000000c025c0400000c30000220808000000e00010d92c1041041620420411040619894221,
  0x8080000020c00002000030000001020000000000000000000000000000002000000000000030c2080080020100018610000000008000,
  0x488000000000000000000420000000000000000000000001c01800000200001100201084000041a00000112400841008104001108100000000004068250a0c02c22600cc0e068800004a8e32512ca2920430946205126e404a8e18c3,
  0x400000000000000000000000000000001062010408000000000000000004012004400024309802008000000000c6003212d490208480421890b020014322801,
  0x400000000000000000022000000308001042010108000004300000000004012004400024309802008000000000c60222429488208484c2000c392001451a008
]
def terrU_12 : List ℕ := [
  0x1000000000000000000000000000000000000000000000000000300000000000000000022000000c4400008048ca0000000420000000000c004025c0c00036081220508000000e000400461b6090142580040cc882000688301,
  0x2000000000000000000000000000000000000000000000000000100000000000000000041800001388000060365400000008400000000008008848a0403012100da0a08000000880002634004120e33142030912e40002a24d8,
  0x1000000000000000000000000000000000000000000000000000100000000000000000061000000840002061c84c1000000c30000000000401202d90c010471011001000000001b2040c290b9080d220000400c002023110122,
  0x1000000000000000000000000000000000000000000000000000000000000000000000080800000b4800080148080400001010000000000400d03190c050264010a09080000009a80351946184a0d128b40408a71a00a264524,
  0x800000000000000000000000000000000000000000000000000400000000000000000000000001b2800000025180000000020000000000c00c80020003000180030802000000580022603142000c888c2020437200000d201b,
  0x1000000000000000000000000000000000000000000000000000100000000000000000041800000a4c002081c84a1000000800000000000c00e008300010111001b0c02000000a32000c32a03040d01100046802c0023488821,
  0x200000000000000000000000000000000000000000000000000030000000000000000006100000119000082136d30400000c20000000000000100dc00051464801011000000012280451a8832410e005b40150389a00871c223,
  0x100000000000000000000000000000000000000000000000000030000000000000000000000000095000000048c80000000040000000000c00400010008c00080021008000000980008d88c14000532e140405244800009c012,
  0x800000000000000000000000000000000000000000000000000000000000000000000080800001820001860a41c0c00001040000000000000901030000c20c00090004000000514030814a040304a0e001a12044001991061a,
  0x1000000000000000000000000000000000000000000000000000200000000000000000022000000c44001042488908000004200000000004011806100084b8a00200480000000846048642218820934892032c3709004092419,
  0x800000000000000000000000000000000000000000000000000000000000000000000080800001820001860a41c0c00001040000000001001081040002820c000c00060000005940122169c6c310a8042020230200198a2608,
  0x80000000000000000000000000000000000000000000000000030000000000000000002200000193000104224d90800000400000000001000a00420007030880231002000000446036142522820c951260205c2d001425940a,
  0x6100000040400004000010000000c40000000001000104491004c32000e20a08000000580014992cc6d104088b41032371c0002540c4,
  0x30000000000000000006100000040400206180c41000000c40000000001000d08510804835080610984000000a32034d82100231031134204d82db0238cc85b,
  0x20000000000000000000000000000000088100820400000000000000000000806200802008600810084000001228002218e32db00204c21884b9210ca45a292,
  0x8080000020c00002000030000001020000000000800082db0c04c460011105040000011000049b51c30b0406e340869245a00065c118,
  0x10000000000000000008080000020c00186080440c00001020000000000800488d30804444d005405860000011940345b5003220810e342041845b019214654,
  0x40000000000000000004180000011000102201030800000810000000000401108940802414980581180000000dc60422331142308410c2102e3323614722861,
  0x10000000000000000006100000040400188080420c00000c40000000001000406a11000c18d009810800000000940400469c31904180002049b0010197206a4,
  0x8080000020c00002000030000001020000000000800209130808424000490d84000000580038090db2240800c180008340b00048b041
]
def terrU_13 : List ℕ := [
  0x80040000800004484cb44012200068000020b2900c202021b02002340000002466220000000000000800060809881b2c04d889140260000011a6a26d249988b0186528408d38dc6a10184000084448025022926601234630c92840e0011888858,
  0x10000001871c1000c30004100003211132d260060a0008c10000000000000000000000000000002200000226c00200192201000000442528cc7196900908580808e37000620d080000011320292470b9230188892028a270002346360c,
  0x200010000c00007088ca28011400020800065308a49940821a0102892000000095088000000000000200002000d02183006a00d34884800000146a01029230110106402808a370a4a00c00000206d88042da64b09385a66449a8a15190032d4521,
  0x30000000000000000002200000030800200180c01000000430000000000c00c808000088110801b1002000000232038db9097041042014001220080234cc00b,
  0x180020000800002d871b28001400044000090181b6d36106010104482000000128d46000000000000180000100604226403184632c19000000e40532a461149c0c071b40090a8c28880900000183086016886d128b05261a91b6046e200149408a,
  0x100030000400008a04014000600006600002602d26da41801202084040000001b2994000000000000100000181086148c08585196892800000884018d04136e00d850460008a8c42cb0c02000108822042e349062380170c24c9134ca009502908,
  0x800000000000000000000000000000000000000000000000000200000000000000000022000001930002001a49810000004000000000010008808a0008a132001b0a02000000232038db8e170410820140292200c0244cc00b,
  0x1000300010000089871a8c00d900046000025a01291a41860401849080000001b29840000000000001000001810862164085070c25c24000008b05021b6182090204616000d369b2e00080000108d84023086504e21242148510894980042d9081,
  0x180020000000002c88a460010800030000091c65b0d36108240080196000000128d46000000000000180000100604192803106544e48c00000e08cc2899136d005864840029b4818a20a080001824b8030424dc70a2c466010221a69a024840309,
  0x200008888002000080000001080019104016001006017042641090088d1204,
  0x800000204a33000930007100000106406000008240102c82000000000000000000000000000000000000128c00106236140800000038cb81840484b05005b0004d368202101040000001c6025092035027242db81910408c0144a0713,
  0x10000000000000000004180000011000180080400c00000810000000000400581040009020d00090c04000000e14038096c92c30c1401800104008019853012,
  0x180020000800002c86cb4800240008580004506242840102010204d30000000128d16000000000000180006200604182c031886442290000006409229028b4820988524c19006e36620188000182906036482dc6d08441229102846e200145c08a,
  0x100030000400008a04a10000400006600000826c444881881200089c80000001b29940000000000001000021010861280085831968b2800000cb4cb6ca4436040186226c08c06c228000800001085a2010c22dc00428184804869b4d30092d8864,
  0x30000000000000000008080000020c00204180c11000001020000000000400c85090000422080ca0e08000000232020dc89989108420841029a1040636490dc,
  0x100030001000008a06026428ca00065800041300804201800480864120000001b29c4000000000000100002101086128008505096092400000cb0c36225212230c00d46484042882140586000109004017184532546806d24202e148200480304c,
  0x180020000000002c88cc40012000030000044346271c4102240200d38000000128d460000000000001800040006041a2403102544e38c00000218a069a88b6820180c14400c428081104040001831380190988165c4042a191860a6a3024723260,
  0x2200000030800008000020000000430000000000800006630006430000a10884000000000048490d851908010980869431020008b094,
  0x8000000040370008b0007100006a444c2498000240082034000000000040000000000000000002200000030800104201010800000438010094a48441184c904000429b0d006000000004460011a8012944c069840021c0990140016d9,
  0x10000000000000000008080000020c00186080440c00001020000000000400501000007020d00090c04000000194016096d22c30c34428000e481001988a019
]

def qExtCols : BArr (ℕ × ℕ × ℕ) :=
  (.fork 7 (.fork 3 (.fork 1 (.leaf (0,1,8)) (.fork 1 (.leaf (0,4,8)) (.leaf (0,6,7)))) (.fork 2
  (.fork 1 (.leaf (0,7,8)) (.leaf (1,5,6))) (.fork 1 (.leaf (1,6,7)) (.leaf (1,7,8))))) (.fork 3
  (.fork 1 (.leaf (0,0,7)) (.fork 1 (.leaf (0,0,8)) (.leaf (0,1,3)))) (.fork 2 (.fork 1 (.leaf
  (0,1,6)) (.leaf (0,2,6))) (.fork 1 (.leaf (0,0,2)) (.leaf (0,0,0))))))

def qExtU_0 : List ℕ := [
  0x80201010a,
  0x6020200ca,
  0x38032000c1,
  0xd00042c2,
  0x16c4,
  0xc2060,
  0x1a220,
  0x4c012,
  0x88001681,
  0x600103,
  0x4081a,
  0x811a,
  0x906e1,
  0xa8132d101b
]


lemma terr_ok_0 : checkAllBatches 280 fastTerrPack terrCols 0 [terrU_0] = true := rfl
lemma terr_ok_1 : checkAllBatches 280 fastTerrPack terrCols 20 [terrU_1] = true := rfl
lemma terr_ok_2 : checkAllBatches 280 fastTerrPack terrCols 40 [terrU_2] = true := rfl
lemma terr_ok_3 : checkAllBatches 280 fastTerrPack terrCols 60 [terrU_3] = true := rfl
lemma terr_ok_4 : checkAllBatches 280 fastTerrPack terrCols 80 [terrU_4] = true := rfl
lemma terr_ok_5 : checkAllBatches 280 fastTerrPack terrCols 100 [terrU_5] = true := rfl
lemma terr_ok_6 : checkAllBatches 280 fastTerrPack terrCols 120 [terrU_6] = true := rfl
lemma terr_ok_7 : checkAllBatches 280 fastTerrPack terrCols 140 [terrU_7] = true := rfl
lemma terr_ok_8 : checkAllBatches 280 fastTerrPack terrCols 160 [terrU_8] = true := rfl
lemma terr_ok_9 : checkAllBatches 280 fastTerrPack terrCols 180 [terrU_9] = true := rfl
lemma terr_ok_10 : checkAllBatches 280 fastTerrPack terrCols 200 [terrU_10] = true := rfl
lemma terr_ok_11 : checkAllBatches 280 fastTerrPack terrCols 220 [terrU_11] = true := rfl
lemma terr_ok_12 : checkAllBatches 280 fastTerrPack terrCols 240 [terrU_12] = true := rfl
lemma terr_ok_13 : checkAllBatches 280 fastTerrPack terrCols 260 [terrU_13] = true := rfl

private lemma terr_batch {j0 : ℕ} {us : List ℕ}
    (hok : checkAllBatches 280 fastTerrPack terrCols j0 [us] = true)
    (hlen : ([us].map List.length).sum = 20) {j : ℕ} (h1 : j0 ≤ j) (h2 : j < j0 + 20) :
    ∃ u : ℕ, ∀ r < 280, lane r (dotArr (terrCols.map fastTerrPack) u) % 5 =
      if r = j then 1 else 0 :=
  checkAllBatches_sound 280 (by omega) fastTerrPack terrCols j0 [us] hok j h1 (hlen.symm ▸ h2)

lemma terr_all (j : ℕ) (hj : j < 280) :
    ∃ u : ℕ, ∀ r < 280, lane r (dotArr (terrCols.map fastTerrPack) u) % 5 =
      if r = j then 1 else 0 := by
  have hq : j / 20 < 14 := by omega
  interval_cases h : j / 20
  · exact terr_batch terr_ok_0 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_1 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_2 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_3 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_4 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_5 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_6 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_7 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_8 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_9 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_10 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_11 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_12 rfl (by omega) (by omega)
  · exact terr_batch terr_ok_13 rfl (by omega) (by omega)

theorem terracini_linearIndependent :
    LinearIndependent ℂ (fun i : Fin 280 => fun c : Idx388 => (terrRowNat i.1 c : ℂ)) :=
  complex_linIndep_of_zmod5 280 terrRowNat
    (barr_linIndep_388 280 terrRowRaw fastTerrPack lane_fastTerrPack
      terrCols (by omega) rfl rfl rfl terr_all)

lemma qExt_ok : checkAllBatches 14 (fun col => packColRange qExtRowRaw col 10 0 14)
    qExtCols 0 [qExtU_0] = true := rfl

theorem qExt_linearIndependent :
    LinearIndependent ℂ (fun b : Fin 14 => fun c : Idx388 => (qExtRowNat b.1 c : ℂ)) :=
  complex_linIndep_of_zmod5 14 qExtRowNat
    (barr_linIndep_388 14 qExtRowRaw (fun col => packColRange qExtRowRaw col 10 0 14)
      (fun col _ _ _ r => by
        simpa using (lane_packColRange qExtRowRaw col 10 0 14 (by omega)).2 r)
      qExtCols (by omega) rfl rfl rfl
      (fun j hj => checkAllBatches_sound 14 (by omega) _ qExtCols 0 [qExtU_0] qExt_ok j
        (Nat.zero_le _) (by
          have hlen : ([qExtU_0].map List.length).sum = 14 := rfl
          omega)))

end MO115639Cert

namespace MO115639Sec5Alg

/-- A polynomial ring `MvPolynomial τ ℂ` (and its fraction field) cannot contain more than `|τ|`
algebraically independent elements over `ℂ`. -/
lemma not_algIndep_fractionRing_mvPoly_of_card_lt {τ α : Type*} [Fintype τ] [Fintype α]
    (hcard : Fintype.card τ < Fintype.card α)
    (f : α → FractionRing (MvPolynomial τ ℂ)) :
    ¬ AlgebraicIndependent ℂ f := by
  classical
  intro hfK
  let R := MvPolynomial τ ℂ
  let K := FractionRing R
  let ι : R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let x : τ → K := fun t => ι (MvPolynomial.X t)
  have hx_ai : AlgebraicIndependent ℂ x :=
    (MvPolynomial.algebraicIndependent_X τ ℂ).map' hι_inj
  have hadj : Algebra.adjoin ℂ (Set.range x) = ι.range := by
    have hr : Set.range x = ι '' Set.range (MvPolynomial.X : τ → R) := by
      ext y; simp [x]
    rw [hr, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
  have hx_alg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) K := by
    refine ⟨fun y => ?_⟩
    obtain ⟨⟨p, q, hq⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) y
    let qA : Algebra.adjoin ℂ (Set.range x) := ⟨ι q, hadj.symm ▸ ⟨q, rfl⟩⟩
    let pA : Algebra.adjoin ℂ (Set.range x) := ⟨ι p, hadj.symm ▸ ⟨p, rfl⟩⟩
    refine ⟨Polynomial.C qA * Polynomial.X - Polynomial.C pA, ?_, ?_⟩
    · intro h0
      have hc1 := congrArg (fun P => (Polynomial.coeff P 1).1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero, ZeroMemClass.coe_zero, qA] at hc1
      have hq0 : q = 0 := hι_inj (by simpa using hc1)
      exact nonZeroDivisors.ne_zero hq hq0
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change ι q * IsLocalization.mk' K p ⟨q, hq⟩ - ι p = 0
      have hmul : algebraMap R K q * IsLocalization.mk' K p ⟨q, hq⟩ = algebraMap R K p :=
        IsLocalization.mk'_spec' K p ⟨q, hq⟩
      exact sub_eq_zero.mpr hmul
  have htb : IsTranscendenceBasis ℂ x :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hx_ai, hx_alg⟩
  have hle := hfK.lift_cardinalMk_le_trdeg
  have htr : Algebra.trdeg ℂ K = Cardinal.mk τ := by
    simpa using htb.lift_cardinalMk_eq_trdeg.symm
  rw [htr] at hle
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le] at hle
  omega

/-- Prime-drop transcendence bound: if an integral domain `D` over `ℂ` embeds into
`FractionRing (MvPolynomial τ ℂ)`, `Q` is a nonzero prime ideal of `D`, and `|τ| ≤ |α|`, then no
`α`-tuple of fractions `(mk (a i)) / (mk s)` (`s ∉ Q`) in `FractionRing (D ⧸ Q)` is algebraically
independent over `ℂ`. -/
lemma not_algIndep_quotient_of_prime_ne_bot {τ α D : Type*} [Fintype τ] [Fintype α]
    [CommRing D] [IsDomain D] [Algebra ℂ D]
    (emb : D →ₐ[ℂ] FractionRing (MvPolynomial τ ℂ)) (hemb : Function.Injective emb)
    {Q : Ideal D} (hQ_prime : Q.IsPrime) (hQ_ne : Q ≠ ⊥)
    (hcard : Fintype.card τ ≤ Fintype.card α) (g : α → D) {s : D} (hs : s ∉ Q) :
    letI : IsDomain (D ⧸ Q) := (Ideal.Quotient.isDomain_iff_prime Q).mpr hQ_prime
    ¬ AlgebraicIndependent ℂ (fun i : α =>
      algebraMap (D ⧸ Q) (FractionRing (D ⧸ Q)) (Ideal.Quotient.mk Q (g i)) *
        (algebraMap (D ⧸ Q) (FractionRing (D ⧸ Q)) (Ideal.Quotient.mk Q s))⁻¹) := by
  classical
  let _ : Q.IsPrime := hQ_prime
  let _ : IsDomain (D ⧸ Q) := (Ideal.Quotient.isDomain_iff_prime Q).mpr hQ_prime
  intro hg
  have hs0 : s ≠ 0 := fun h => hs (h ▸ Q.zero_mem)
  have hemb_s : emb s ≠ 0 := fun h => hs0 (hemb (by rwa [map_zero]))
  obtain ⟨b, hbQ, hb0⟩ : ∃ b ∈ Q, b ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ_ne (le_antisymm (fun x hx => by simp [hall x hx]) bot_le)
  let fK : Option α → FractionRing (MvPolynomial τ ℂ) :=
    fun o => Option.casesOn o (emb b) (fun i => emb (g i) * (emb s)⁻¹)
  have hnot : ¬ AlgebraicIndependent ℂ fK :=
    not_algIndep_fractionRing_mvPoly_of_card_lt (by simp; omega) fK
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨H, hH_ev, hH_ne⟩
  let e := MvPolynomial.optionEquivLeft ℂ α
  let P : Polynomial (MvPolynomial α ℂ) := e H
  have hP_ne : P ≠ 0 := fun h0 => hH_ne (e.injective (by simpa [P] using h0))
  let k : ℕ := P.natTrailingDegree
  have hPk_ne : P.coeff k ≠ 0 := by
    change P.trailingCoeff ≠ 0
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP_ne
  let fRat : α → FractionRing (MvPolynomial τ ℂ) := fun i => emb (g i) * (emb s)⁻¹
  have hevP : Polynomial.eval₂ (MvPolynomial.aeval fRat).toRingHom (emb b) P = 0 := by
    have h1 : ∀ F : MvPolynomial (Option α) ℂ,
        Polynomial.eval₂ (MvPolynomial.aeval fRat).toRingHom (emb b) (e F) =
          MvPolynomial.aeval fK F := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C c => simp [e]
      | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
      | mul_X p o hp =>
        rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, MvPolynomial.aeval_X]
        cases o <;> simp [e, fK, fRat]
    rw [h1 H, hH_ev]
  -- Clear `(emb s)^M` across all coefficients `P.coeff n` to land in the domain `D`!
  let M : ℕ := P.support.sup fun n => (P.coeff n).totalDegree
  let clr : MvPolynomial α ℂ → D := fun F =>
    ∑ m ∈ F.support, algebraMap ℂ D (MvPolynomial.coeff m F) *
      (∏ i : α, g i ^ m i) * s ^ (M - ∑ i : α, m i)
  have hclr_emb : ∀ F : MvPolynomial α ℂ, F.totalDegree ≤ M →
      emb (clr F) = (MvPolynomial.aeval fRat) F * (emb s) ^ M := by
    intro F hFM
    simp only [clr, map_sum, map_mul, AlgHom.commutes, map_prod, map_pow]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : (∑ i : α, m i) ≤ M := by
      have h1 := le_trans (MvPolynomial.le_totalDegree hm) hFM
      rw [Finsupp.sum] at h1
      have hs1 : (∑ i ∈ m.support, m i) = ∑ i : α, m i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
      omega
    simp only [fRat, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hpow : (emb s)⁻¹ ^ (∑ i : α, m i) * emb s ^ M = emb s ^ (M - ∑ i : α, m i) := by
      have hsp : emb s ^ M = emb s ^ (∑ i : α, m i) * emb s ^ (M - ∑ i : α, m i) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hsp, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hemb_s, one_pow, one_mul]
    calc (algebraMap ℂ _) (MvPolynomial.coeff m F) * (∏ i, emb (g i) ^ m i) *
          emb s ^ (M - ∑ i, m i)
        = (algebraMap ℂ _) (MvPolynomial.coeff m F) * (∏ i, emb (g i) ^ m i) *
          ((emb s)⁻¹ ^ (∑ i, m i) * emb s ^ M) := by rw [hpow]
      _ = _ := by ring
  have hsumD : ∑ n ∈ P.support, clr (P.coeff n) * b ^ n = 0 := by
    apply hemb
    rw [map_zero, map_sum]
    have hmul0 := congrArg (fun z => z * emb s ^ M) hevP
    simp only [zero_mul, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Finset.sum_mul] at hmul0
    rw [← hmul0]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, map_pow,
      hclr_emb (P.coeff n) (Finset.le_sup (f := fun n => (P.coeff n).totalDegree) hn)]
    ring
  have hk_mem : k ∈ P.support := Polynomial.mem_support_iff.mpr hPk_ne
  have hge : ∀ n ∈ P.support, k ≤ n := fun n hn =>
    Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hn)
  let rest : D := ∑ n ∈ P.support.erase k, clr (P.coeff n) * b ^ (n - k - 1)
  have hfac : (∑ n ∈ P.support, clr (P.coeff n) * b ^ n) =
      b ^ k * (clr (P.coeff k) + b * rest) := by
    rw [← Finset.add_sum_erase _ _ hk_mem, mul_add, mul_comm (b ^ k), ← mul_assoc,
      ← pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hne : n ≠ k := (Finset.mem_erase.mp hn).1
    have hlt : k < n := lt_of_le_of_ne (hge n (Finset.mem_erase.mp hn).2) hne.symm
    have hpow : b ^ (k + 1) * b ^ (n - k - 1) = b ^ n := by
      rw [← pow_add]; congr 1; omega
    calc clr (P.coeff n) * b ^ n
        = clr (P.coeff n) * (b ^ (k + 1) * b ^ (n - k - 1)) := by rw [hpow]
      _ = b ^ (k + 1) * (clr (P.coeff n) * b ^ (n - k - 1)) := by ring
  rw [hfac] at hsumD
  have hclrQ : clr (P.coeff k) ∈ Q := by
    have h0 := (mul_eq_zero.mp hsumD).resolve_left (pow_ne_zero k hb0)
    rw [eq_neg_of_add_eq_zero_left h0]
    exact Q.neg_mem (Q.mul_mem_right rest hbQ)
  -- Project `clr (P.coeff k) ∈ Q` into `FractionRing (D ⧸ Q)` and divide by `(mk s)^M ≠ 0`!
  let mkQ : D →ₐ[ℂ] D ⧸ Q := Ideal.Quotient.mkₐ ℂ Q
  let jQ : D ⧸ Q →ₐ[ℂ] FractionRing (D ⧸ Q) :=
    IsScalarTower.toAlgHom ℂ (D ⧸ Q) (FractionRing (D ⧸ Q))
  let hQ : D →ₐ[ℂ] FractionRing (D ⧸ Q) := jQ.comp mkQ
  have hsQ_ne : hQ s ≠ 0 := by
    intro h0
    have hmk0 : mkQ s = 0 := IsFractionRing.injective (D ⧸ Q) (FractionRing (D ⧸ Q))
      (show jQ (mkQ s) = jQ 0 by rw [map_zero]; exact h0)
    exact hs (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
  have hclr0 : hQ (clr (P.coeff k)) = 0 := by
    change jQ (mkQ (clr (P.coeff k))) = 0
    have : mkQ (clr (P.coeff k)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hclrQ
    rw [this, map_zero]
  let gQ : α → FractionRing (D ⧸ Q) := fun i => hQ (g i) * (hQ s)⁻¹
  have hrel : (MvPolynomial.aeval gQ) (P.coeff k) * hQ s ^ M = 0 := by
    rw [← hclr0]
    symm
    simp only [clr, map_sum, map_mul, AlgHom.commutes, map_prod, map_pow]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : (∑ i : α, m i) ≤ M := by
      have h1 := le_trans (MvPolynomial.le_totalDegree hm)
        (Finset.le_sup (f := fun n => (P.coeff n).totalDegree) hk_mem)
      rw [Finsupp.sum] at h1
      have hs1 : (∑ i ∈ m.support, m i) = ∑ i : α, m i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
      omega
    simp only [gQ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hpow : (hQ s)⁻¹ ^ (∑ i : α, m i) * hQ s ^ M = hQ s ^ (M - ∑ i : α, m i) := by
      have hsp : hQ s ^ M = hQ s ^ (∑ i : α, m i) * hQ s ^ (M - ∑ i : α, m i) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hsp, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsQ_ne, one_pow, one_mul]
    calc (algebraMap ℂ _) (MvPolynomial.coeff m (P.coeff k)) * (∏ i, hQ (g i) ^ m i) *
          hQ s ^ (M - ∑ i, m i)
        = (algebraMap ℂ _) (MvPolynomial.coeff m (P.coeff k)) * (∏ i, hQ (g i) ^ m i) *
          ((hQ s)⁻¹ ^ (∑ i, m i) * hQ s ^ M) := by rw [hpow]
      _ = _ := by ring
  have haev0 : (MvPolynomial.aeval gQ) (P.coeff k) = 0 :=
    (mul_eq_zero.mp hrel).resolve_right (pow_ne_zero M hsQ_ne)
  exact hPk_ne (algebraicIndependent_iff.mp hg (P.coeff k) haev0)

/-- Denominator-cleared evaluation `den^D * H(num / den)` for `H.totalDegree ≤ D`. -/
noncomputable def clearedEval {τ α : Type*} [Fintype α]
    (D : ℕ) (num : α → MvPolynomial τ ℂ) (den : MvPolynomial τ ℂ)
    (H : MvPolynomial α ℂ) : MvPolynomial τ ℂ :=
  ∑ m ∈ H.support,
    MvPolynomial.C (MvPolynomial.coeff m H) *
      (∏ i : α, num i ^ m i) * den ^ (D - ∑ i : α, m i)

lemma sum_le_totalDegree_of_mem_support {α : Type*} [Fintype α]
    {H : MvPolynomial α ℂ} {m : α →₀ ℕ} (hm : m ∈ H.support) :
    (∑ i : α, m i) ≤ H.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum] at h
  have hsub : (∑ i ∈ m.support, m i) = ∑ i : α, m i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  omega

lemma clearedEval_add_deg {τ α : Type*} [Fintype α]
    {D₁ D₂ : ℕ} (num : α → MvPolynomial τ ℂ) (den : MvPolynomial τ ℂ)
    (H : MvPolynomial α ℂ) (hH : H.totalDegree ≤ D₁) (h12 : D₁ ≤ D₂) :
    clearedEval D₂ num den H = clearedEval D₁ num den H * den ^ (D₂ - D₁) := by
  unfold clearedEval
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : (∑ i : α, m i) ≤ D₁ := le_trans (sum_le_totalDegree_of_mem_support hm) hH
  rw [mul_assoc (MvPolynomial.C _ * _), ← pow_add]
  congr 2; omega

lemma pderiv_prod_pow {τ α : Type*} [Fintype α] [DecidableEq α]
  (num : α → MvPolynomial τ ℂ) (j : τ) (s : Finset α) (m : α →₀ ℕ) :
  MvPolynomial.pderiv j (∏ i ∈ s, num i ^ m i) =
    ∑ i ∈ s, MvPolynomial.C ((m i : ℕ) : ℂ) *
      (num i ^ (m i - 1) * ∏ i' ∈ s.erase i, num i' ^ m i') *
      MvPolynomial.pderiv j (num i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
  rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
    Finset.erase_insert ha]
  have hpa : MvPolynomial.pderiv j (num a ^ m a) =
      MvPolynomial.C ((m a : ℕ) : ℂ) * num a ^ (m a - 1) * MvPolynomial.pderiv j (num a) := by
    cases m a with
    | zero => simp
    | succ k =>
      rw [Derivation.leibniz_pow]
      simp [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm]
  have hpa' : (∏ i ∈ s, num i ^ m i) • MvPolynomial.pderiv j (num a ^ m a) =
      MvPolynomial.C ((m a : ℕ) : ℂ) * (num a ^ (m a - 1) * ∏ i ∈ s, num i ^ m i) *
        MvPolynomial.pderiv j (num a) := by
    rw [smul_eq_mul, hpa]; ring
  have hsm : (num a ^ m a) •
        (∑ i ∈ s, MvPolynomial.C ((m i : ℕ) : ℂ) *
          (num i ^ (m i - 1) * ∏ i' ∈ s.erase i, num i' ^ m i') *
          MvPolynomial.pderiv j (num i)) =
      ∑ i ∈ s, MvPolynomial.C ((m i : ℕ) : ℂ) *
        (num i ^ (m i - 1) * ∏ i' ∈ (insert a s).erase i, num i' ^ m i') *
        MvPolynomial.pderiv j (num i) := by
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hne_s : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hne_s]
    ring
  rw [hpa', hsm, add_comm]

lemma clearedEval_pderiv_lhs {τ α : Type*} [Fintype α] [DecidableEq α]
  (D : ℕ) (num : α → MvPolynomial τ ℂ) (den : MvPolynomial τ ℂ)
  (H : MvPolynomial α ℂ) (hH : H.totalDegree ≤ D + 1) (j : τ) :
  den * MvPolynomial.pderiv j (clearedEval (D + 1) num den H) -
    MvPolynomial.C ((D + 1 : ℕ) : ℂ) * clearedEval (D + 1) num den H *
      MvPolynomial.pderiv j den =
  ∑ m ∈ H.support, ∑ i : α,
    MvPolynomial.C (MvPolynomial.coeff m H * (m i : ℂ)) *
      (num i ^ (m i - 1) * ∏ i' ∈ Finset.univ.erase i, num i' ^ m i') *
      den ^ (D + 1 - ∑ i' : α, m i') *
      (den * MvPolynomial.pderiv j (num i) - num i * MvPolynomial.pderiv j den) := by
  have hpderiv_den : ∀ k : ℕ, MvPolynomial.pderiv j (den ^ k) =
      MvPolynomial.C ((k : ℕ) : ℂ) * den ^ (k - 1) * MvPolynomial.pderiv j den := by
    intro k; cases k with
    | zero => simp
    | succ k' =>
      rw [Derivation.leibniz_pow]
      simp [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm]
  unfold clearedEval
  rw [map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  set K : ℕ := ∑ i : α, m i
  have hKle : K ≤ D + 1 := le_trans (sum_le_totalDegree_of_mem_support hm) hH
  set P := ∏ i : α, num i ^ m i
  set c := MvPolynomial.C (MvPolynomial.coeff m H)
  have hleib : MvPolynomial.pderiv j (c * P * den ^ (D + 1 - K)) =
      c * MvPolynomial.pderiv j P * den ^ (D + 1 - K) +
      c * P * MvPolynomial.pderiv j (den ^ (D + 1 - K)) := by
    rw [Derivation.leibniz, Derivation.leibniz]
    simp [c, smul_eq_mul]; ring
  have hden_term : den * (c * P * MvPolynomial.pderiv j (den ^ (D + 1 - K))) =
      MvPolynomial.C (((D + 1 - K : ℕ) : ℂ)) * c * P * den ^ (D + 1 - K) *
        MvPolynomial.pderiv j den := by
    rw [hpderiv_den]
    cases hsub : D + 1 - K with
    | zero => simp
    | succ q =>
      have hpow : den * den ^ q = den ^ (q + 1) := by rw [pow_succ']
      calc den * (c * P * (MvPolynomial.C (((q + 1 : ℕ) : ℂ)) * den ^ q *
              MvPolynomial.pderiv j den))
          = MvPolynomial.C (((q + 1 : ℕ) : ℂ)) * c * P * (den * den ^ q) *
              MvPolynomial.pderiv j den := by ring
        _ = _ := by rw [hpow]
  have hdiff_DK : (MvPolynomial.C (((D + 1 - K : ℕ) : ℂ)) : MvPolynomial τ ℂ) -
        MvPolynomial.C (((D + 1 : ℕ) : ℂ)) =
      - ∑ i : α, (MvPolynomial.C ((m i : ℂ)) : MvPolynomial τ ℂ) := by
    have hKc : ((K : ℕ) : ℂ) = ∑ i : α, (m i : ℂ) := by simp [K]
    rw [← map_sub, Nat.cast_sub hKle, hKc, show ((D + 1 : ℕ) : ℂ) - ∑ i : α, (m i : ℂ) -
      ((D + 1 : ℕ) : ℂ) = - ∑ i : α, (m i : ℂ) by ring, map_neg, map_sum]
  have hsum_num : ∑ i : α, MvPolynomial.C ((m i : ℂ)) * c * P * den ^ (D + 1 - K) *
        MvPolynomial.pderiv j den =
      ∑ i : α, MvPolynomial.C (MvPolynomial.coeff m H * (m i : ℂ)) *
        (num i ^ (m i - 1) * ∏ i' ∈ Finset.univ.erase i, num i' ^ m i') *
        den ^ (D + 1 - K) * (num i * MvPolynomial.pderiv j den) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hmi : m i with
    | zero => simp [c]
    | succ q =>
      have hPfac : P = num i ^ (q + 1) * ∏ i' ∈ Finset.univ.erase i, num i' ^ m i' := by
        rw [← hmi]
        exact (Finset.mul_prod_erase Finset.univ (fun i' => num i' ^ m i') (Finset.mem_univ i)).symm
      simp only [c, map_mul, Nat.add_sub_cancel, hPfac, pow_succ]
      ring
  rw [hleib, mul_add, hden_term]
  have hcomb :
      den * (c * MvPolynomial.pderiv j P * den ^ (D + 1 - K)) +
        MvPolynomial.C (((D + 1 - K : ℕ) : ℂ)) * c * P * den ^ (D + 1 - K) *
          MvPolynomial.pderiv j den -
        MvPolynomial.C (((D + 1 : ℕ) : ℂ)) * (c * P * den ^ (D + 1 - K)) *
          MvPolynomial.pderiv j den =
      den * (c * MvPolynomial.pderiv j P * den ^ (D + 1 - K)) +
        (MvPolynomial.C (((D + 1 - K : ℕ) : ℂ)) - MvPolynomial.C (((D + 1 : ℕ) : ℂ))) *
          (c * P * den ^ (D + 1 - K) * MvPolynomial.pderiv j den) := by ring
  rw [hcomb, hdiff_DK, neg_mul, Finset.sum_mul]
  have hsum_eq : (∑ i : α, MvPolynomial.C ((m i : ℂ)) *
        (c * P * den ^ (D + 1 - K) * MvPolynomial.pderiv j den)) =
      ∑ i : α, MvPolynomial.C ((m i : ℂ)) * c * P * den ^ (D + 1 - K) *
        MvPolynomial.pderiv j den :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eq, hsum_num, pderiv_prod_pow num j Finset.univ m]
  simp only [c, map_mul, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Inner coefficient sum in the formal chain rule for `clearedEval`. -/
private lemma clearedEval_pderiv_inner {τ α : Type*} [Fintype α] [DecidableEq α]
    (D : ℕ) (num : α → MvPolynomial τ ℂ) (den : MvPolynomial τ ℂ)
    (H : MvPolynomial α ℂ) (i : α) :
    (∑ x ∈ H.support,
      MvPolynomial.C (MvPolynomial.coeff x H * (x i : ℂ)) *
        (num i ^ (x i - 1) * ∏ i' ∈ Finset.univ.erase i, num i' ^ x i') *
        den ^ (D + 1 - ∑ i' : α, x i')) =
    clearedEval D num den (MvPolynomial.pderiv i H) := by
  unfold clearedEval
  have hfilt : (∑ x ∈ H.support,
      MvPolynomial.C (MvPolynomial.coeff x H * (x i : ℂ)) *
        (num i ^ (x i - 1) * ∏ i' ∈ Finset.univ.erase i, num i' ^ x i') *
        den ^ (D + 1 - ∑ i' : α, x i')) =
      ∑ x ∈ H.support with x i ≠ 0,
        MvPolynomial.C (MvPolynomial.coeff x H * (x i : ℂ)) *
          (num i ^ (x i - 1) * ∏ i' ∈ Finset.univ.erase i, num i' ^ x i') *
          den ^ (D + 1 - ∑ i' : α, x i') := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    rw [Finset.mem_filter, not_and] at hnot
    have hxi : x i = 0 := Classical.not_not.mp (hnot hx)
    rw [hxi, Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_mul]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun m' _ => m' + Finsupp.single i 1) ?_ ?_ ?_ ?_
  · intro m' hm'
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm'
    refine Finset.mem_filter.mpr
      ⟨MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm'), ?_⟩
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
    exact Nat.succ_ne_zero _
  · intro m₁ _ m₂ _ h; exact add_right_cancel h
  · intro m hm
    obtain ⟨hmS, hmi⟩ := Finset.mem_filter.mp hm
    have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext q
      rw [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hq : q = i
      · subst hq; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hq]; omega
    refine ⟨m - Finsupp.single i 1, ?_, hadd⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, hadd]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmS) (by norm_cast)
  · intro m' _
    rw [MvPolynomial.coeff_pderiv]
    let m1 : α →₀ ℕ := m' + Finsupp.single i 1
    have hprod : (∏ x : α, num x ^ m' x) =
        num i ^ m' i * ∏ i' ∈ Finset.univ.erase i, num i' ^ m1 i' := by
      rw [← Finset.mul_prod_erase Finset.univ (fun x => num x ^ m' x) (Finset.mem_univ i)]
      congr 1
      refine Finset.prod_congr rfl fun i' hi' => ?_
      simp only [m1, Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi'),
        add_zero]
    have hsum : (∑ i' : α, m1 i') = (∑ i' : α, m' i') + 1 := by
      simp only [m1, Finsupp.add_apply, Finset.sum_add_distrib, add_right_inj]
      rw [Finset.sum_eq_single i (fun q _ hq => Finsupp.single_eq_of_ne hq)
        (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same]
    have hmi : m1 i = m' i + 1 := by simp only [m1, Finsupp.add_apply, Finsupp.single_eq_same]
    change _ = MvPolynomial.C (MvPolynomial.coeff m1 H * (m1 i : ℂ)) *
      (num i ^ (m1 i - 1) * ∏ i' ∈ Finset.univ.erase i, num i' ^ m1 i') *
      den ^ (D + 1 - ∑ i' : α, m1 i')
    rw [hprod, hsum, Nat.add_sub_add_right, hmi, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- Formal chain rule for `clearedEval (D + 1) num den H`. -/
lemma clearedEval_pderiv {τ α : Type*} [Fintype α] [DecidableEq α]
    (D : ℕ) (num : α → MvPolynomial τ ℂ) (den : MvPolynomial τ ℂ)
    (H : MvPolynomial α ℂ) (hH : H.totalDegree ≤ D + 1) (j : τ) :
    den * MvPolynomial.pderiv j (clearedEval (D + 1) num den H) -
      MvPolynomial.C ((D + 1 : ℕ) : ℂ) * clearedEval (D + 1) num den H *
        MvPolynomial.pderiv j den =
    ∑ i : α, clearedEval D num den (MvPolynomial.pderiv i H) *
      (den * MvPolynomial.pderiv j (num i) - num i * MvPolynomial.pderiv j den) := by
  rw [clearedEval_pderiv_lhs D num den H hH j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, clearedEval_pderiv_inner D num den H i]

/-- Formal Jacobian criterion for algebraic independence of rational functions `num / den`. -/
lemma eq_zero_of_clearedEval_eq_zero {τ : Type*} [Fintype τ] [DecidableEq τ]
    (num : τ → MvPolynomial τ ℂ) (den : MvPolynomial τ ℂ)
    (hden0 : MvPolynomial.eval 0 den ≠ 0)
    (hJ : (Matrix.of fun i j : τ =>
      MvPolynomial.eval 0 (den * MvPolynomial.pderiv j (num i) -
        num i * MvPolynomial.pderiv j den)).det ≠ 0) :
    ∀ (D : ℕ) (H : MvPolynomial τ ℂ), H.totalDegree ≤ D →
      clearedEval D num den H = 0 → H = 0 := by
  have hden_ne : den ≠ 0 := fun h => hden0 (by simp [h])
  let J : Matrix τ τ (MvPolynomial τ ℂ) := Matrix.of fun i j =>
    den * MvPolynomial.pderiv j (num i) - num i * MvPolynomial.pderiv j den
  have hJdet_ne : J.det ≠ 0 := fun h0 => hJ <| by
    have := congrArg (MvPolynomial.eval (0 : τ → ℂ)) h0
    rwa [RingHom.map_det, map_zero] at this
  intro D
  induction D with
  | zero =>
    intro H hH hcl
    have hdeg0 : H.totalDegree = 0 := Nat.eq_zero_of_le_zero hH
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0] at hcl ⊢
    by_cases hc : MvPolynomial.coeff 0 H = 0
    · simp [hc]
    · have hsupp : (MvPolynomial.C (MvPolynomial.coeff 0 H) : MvPolynomial τ ℂ).support = {0} := by
        ext d; simp [MvPolynomial.coeff_C]; by_cases hd : d = 0 <;> simp [hd, Ne.symm, hc]
      unfold clearedEval at hcl
      rw [hsupp, Finset.sum_singleton] at hcl
      simp only [MvPolynomial.coeff_C, ite_true, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
        Finset.prod_const_one, mul_one, Finset.sum_const_zero, Nat.sub_zero] at hcl
      exact absurd (by simpa using congrArg (MvPolynomial.coeff 0) hcl) hc
  | succ D ih =>
    intro H hH hcl
    have hv_zero : ∀ j : τ, (J.vecMul (fun i => clearedEval D num den (MvPolynomial.pderiv i H))) j = 0 := by
      intro j
      have hch := clearedEval_pderiv D num den H hH j
      rw [hcl, map_zero] at hch
      simp only [mul_zero, zero_mul, sub_zero] at hch
      simpa [Matrix.vecMul, dotProduct, J] using hch.symm
    have hvm : J.vecMul (fun i => clearedEval D num den (MvPolynomial.pderiv i H)) = 0 :=
      funext hv_zero
    have hadj := congrArg (fun v => J.adjugate.vecMul v) hvm
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at hadj
    have hpderiv_zero : ∀ i : τ, MvPolynomial.pderiv i H = 0 := by
      intro i
      have hi : J.det * clearedEval D num den (MvPolynomial.pderiv i H) = 0 := by
        have := congrFun hadj i
        simpa [Matrix.vecMul_smul, Matrix.vecMul_one] using this
      have hcli : clearedEval D num den (MvPolynomial.pderiv i H) = 0 :=
        (mul_eq_zero.mp hi).resolve_left hJdet_ne
      have hdeg_i : (MvPolynomial.pderiv i H).totalDegree ≤ D := by
        refine Finset.sup_le fun m hm => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        have hm' : m + Finsupp.single i 1 ∈ H.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
        have h1 := le_trans (MvPolynomial.le_totalDegree hm') hH
        have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        omega
      exact ih (MvPolynomial.pderiv i H) hdeg_i hcli
    ext m
    rw [MvPolynomial.coeff_zero]
    by_cases hm0 : m = 0
    · subst hm0
      by_contra hc0
      have hsupp : H.support = {0} := by
        ext d
        simp only [MvPolynomial.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro hd
          by_contra hd0
          obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
            by_contra h; push Not at h; exact hd0 (Finsupp.ext h)
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
          have hpd := congrArg (MvPolynomial.coeff (d - Finsupp.single i 1)) (hpderiv_zero i)
          rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hpd
          have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
            ext q; by_cases hq : q = i
            · subst hq; simp; omega
            · simp [Finsupp.single_eq_of_ne hq]
          have hsubi : ((d - Finsupp.single i 1 : τ →₀ ℕ) i) = k := by simp [hk]
          rw [hadd, hsubi] at hpd
          have hk0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          exact mul_ne_zero hd hk0 hpd
        · rintro rfl; exact hc0
      unfold clearedEval at hcl
      rw [hsupp, Finset.sum_singleton] at hcl
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
        Finset.sum_const_zero, Nat.sub_zero] at hcl
      have hC0 := (mul_eq_zero.mp hcl).resolve_right (pow_ne_zero _ hden_ne)
      exact hc0 (by simpa using congrArg (MvPolynomial.coeff 0) hC0)
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hpd := congrArg (MvPolynomial.coeff (m - Finsupp.single i 1)) (hpderiv_zero i)
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hpd
      have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext q; by_cases hq : q = i
        · subst hq; simp; omega
        · simp [Finsupp.single_eq_of_ne hq]
      have hsubi : ((m - Finsupp.single i 1 : τ →₀ ℕ) i) = k := by simp [hk]
      rw [hadd, hsubi] at hpd
      exact (mul_eq_zero.mp hpd).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)

/-- Chevalley's theorem at the generic point: an injective finitely presented morphism `f : A →+* B`
from an integral domain `A` into a nontrivial ring `B` contains a nonempty basic open `D(g)` (`g ≠ 0`)
in `Set.range (PrimeSpectrum.comap f)`. -/
lemma exists_basicOpen_subset_range_comap {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [Nontrivial B] (f : A →+* B) (hinj : Function.Injective f)
    (hfp : f.FinitePresentation) :
    ∃ g : A, g ≠ 0 ∧
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) ⊆ Set.range (PrimeSpectrum.comap f) := by
  let gen : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  -- Step 1: `gen ∈ Set.range (PrimeSpectrum.comap f)` via localizing `B` at `f(A \ {0})`.
  have hgen_mem : gen ∈ Set.range (PrimeSpectrum.comap f) := by
    let M : Submonoid B := (nonZeroDivisors A).map f
    have h0M : (0 : B) ∉ M := by
      rintro ⟨a, ha, hfa⟩
      exact nonZeroDivisors.ne_zero ha (hinj (by rw [hfa, map_zero]))
    let L := Localization M
    have _ : Nontrivial L := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      exact h0M ((IsLocalization.subsingleton_iff (S := L)).mp hsub)
    obtain ⟨m, hm_max⟩ := Ideal.exists_maximal L
    have _ : m.IsPrime := hm_max.isPrime
    let p : Ideal B := Ideal.comap (algebraMap B L) m
    have _ : p.IsPrime := Ideal.comap_isPrime (algebraMap B L) m
    refine ⟨⟨p, inferInstance⟩, PrimeSpectrum.ext (le_antisymm (fun a ha => ?_) bot_le)⟩
    change algebraMap B L (f a) ∈ m at ha
    by_contra ha0
    have haM : f a ∈ M := ⟨a, mem_nonZeroDivisors_of_ne_zero ha0, rfl⟩
    exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m ha (IsLocalization.map_units L ⟨f a, haM⟩))
  -- Step 2: Every constructible set containing `gen` contains `basicOpen g` for some `g ≠ 0`!
  let Good : Set (PrimeSpectrum A) → Prop := fun S =>
    gen ∈ S → ∃ g : A, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) ⊆ S
  let BA : BooleanSubalgebra (Set (PrimeSpectrum A)) :=
    { carrier := {S | Good S ∧ Good Sᶜ}
      supClosed' := fun {S} hS {T} hT => ⟨
        fun h => h.elim
          (fun h1 => let ⟨g, hg, hsub⟩ := hS.1 h1; ⟨g, hg, hsub.trans Set.subset_union_left⟩)
          (fun h2 => let ⟨g, hg, hsub⟩ := hT.1 h2; ⟨g, hg, hsub.trans Set.subset_union_right⟩),
        fun h => by
          have h1 : gen ∈ Sᶜ := fun hs => h (Or.inl hs)
          have h2 : gen ∈ Tᶜ := fun ht => h (Or.inr ht)
          obtain ⟨g₁, hg₁, hs₁⟩ := hS.2 h1
          obtain ⟨g₂, hg₂, hs₂⟩ := hT.2 h2
          refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
          intro x hx
          have hx' : x ∈ (PrimeSpectrum.basicOpen g₁ : Set _) ∩ PrimeSpectrum.basicOpen g₂ := by
            rw [← TopologicalSpace.Opens.coe_inf, ← PrimeSpectrum.basicOpen_mul]; exact hx
          exact fun hst => hst.elim (fun hs => hs₁ hx'.1 hs) (fun ht => hs₂ hx'.2 ht)⟩
      infClosed' := fun {S} hS {T} hT => ⟨
        fun ⟨h1, h2⟩ => by
          obtain ⟨g₁, hg₁, hs₁⟩ := hS.1 h1
          obtain ⟨g₂, hg₂, hs₂⟩ := hT.1 h2
          refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
          intro x hx
          have hx' : x ∈ (PrimeSpectrum.basicOpen g₁ : Set _) ∩ PrimeSpectrum.basicOpen g₂ := by
            rw [← TopologicalSpace.Opens.coe_inf, ← PrimeSpectrum.basicOpen_mul]; exact hx
          exact ⟨hs₁ hx'.1, hs₂ hx'.2⟩,
        fun h => by
          have hor : gen ∈ Sᶜ ∨ gen ∈ Tᶜ := by
            by_cases hs : gen ∈ S
            · exact Or.inr fun ht => h ⟨hs, ht⟩
            · exact Or.inl hs
          exact hor.elim
            (fun h1 => let ⟨g, hg, hsub⟩ := hS.2 h1
              ⟨g, hg, fun x hx hst => hsub hx hst.1⟩)
            (fun h2 => let ⟨g, hg, hsub⟩ := hT.2 h2
              ⟨g, hg, fun x hx hst => hsub hx hst.2⟩)⟩
      bot_mem' := ⟨fun h => False.elim h, fun _ => ⟨1, one_ne_zero, fun _ _ h => h⟩⟩
      compl_mem' := fun {S} hS => ⟨hS.2, by simpa only [compl_compl] using hS.1⟩ }
  have hopen_mem : ∀ U : Set (PrimeSpectrum A), IsOpen U → U ∈ BA := by
    intro U hU
    refine ⟨fun hgenU => ?_, fun hgenUc => ?_⟩
    · obtain ⟨_, ⟨g, rfl⟩, hgg, hsub⟩ :=
        (TopologicalSpace.IsTopologicalBasis.isOpen_iff
          PrimeSpectrum.isTopologicalBasis_basic_opens).mp hU gen hgenU
      have hg0 : g ≠ 0 := fun h0 => by
        rw [h0] at hgg; exact hgg (Submodule.zero_mem ⊥)
      exact ⟨g, hg0, hsub⟩
    · refine ⟨1, one_ne_zero, fun x _ hxU => ?_⟩
      obtain ⟨_, ⟨g, rfl⟩, hgx, hsub⟩ :=
        (TopologicalSpace.IsTopologicalBasis.isOpen_iff
          PrimeSpectrum.isTopologicalBasis_basic_opens).mp hU x hxU
      have hg0 : g ≠ 0 := fun h0 => hgx (h0 ▸ x.asIdeal.zero_mem)
      have hgg : gen ∈ PrimeSpectrum.basicOpen g := fun h => hg0 (Ideal.mem_bot.mp h)
      exact hgenUc (hsub hgg)
  have hconst := PrimeSpectrum.isConstructible_comap_image (f := f) hfp
    Topology.IsConstructible.univ
  rw [Set.image_univ] at hconst
  have hmemBA : Set.range (PrimeSpectrum.comap f) ∈ BA :=
    BooleanSubalgebra.closure_le.mpr (fun U hU => hopen_mem U hU.1) hconst
  exact hmemBA.1 hgen_mem

end MO115639Sec5Alg

namespace MO115639Geom

open OMA.S_mo_115639

/-! ### Section 1: Projective and multi-projective Zariski topologies -/

lemma isTopologicalBasis_proj (ι : Type*) :
    @TopologicalSpace.IsTopologicalBasis (ProjSpace ι) (projZariskiTopology ι)
      {U | ∃ (F : MvPolynomial ι ℂ) (d : ℕ),
        F.IsHomogeneous d ∧ U = {p | MvPolynomial.eval p.rep F ≠ 0}} := by
  let _ := projZariskiTopology ι
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨F, d₁, hF, rfl⟩ _ ⟨G, d₂, hG, rfl⟩ p ⟨hpF, hpG⟩
    exact ⟨{q | MvPolynomial.eval q.rep (F * G) ≠ 0}, ⟨F * G, d₁ + d₂, hF.mul hG, rfl⟩,
      by change MvPolynomial.eval p.rep (F * G) ≠ 0; rw [map_mul]; exact mul_ne_zero hpF hpG, fun q hq => by
        simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hq
        exact hq⟩
  · ext p
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨Set.univ, ⟨1, 0, MvPolynomial.isHomogeneous_one ι ℂ, by ext q; simp⟩, trivial⟩

lemma isMultiHomogeneous_one {ι : Type*} [Fintype ι] {r : ℕ} :
    IsMultiHomogeneous (1 : MvPolynomial (Option (Fin r) × ι) ℂ) 0 := by
  classical
  intro m hm a
  have hm0 : m = 0 := by
    rw [MvPolynomial.mem_support_iff] at hm
    by_contra hne
    apply hm
    rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)]
  subst hm0
  simp

lemma isMultiHomogeneous_C {ι : Type*} [Fintype ι] {r : ℕ} (c : ℂ) :
    IsMultiHomogeneous (MvPolynomial.C c : MvPolynomial (Option (Fin r) × ι) ℂ) 0 := by
  classical
  intro m hm a
  have hm0 : m = 0 := by
    rw [MvPolynomial.mem_support_iff] at hm
    by_contra hne
    apply hm
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)]
  subst hm0
  simp

lemma isMultiHomogeneous_X {ι : Type*} [Fintype ι] {r : ℕ} (a₀ : Option (Fin r)) (i₀ : ι) :
    IsMultiHomogeneous (MvPolynomial.X (a₀, i₀) : MvPolynomial (Option (Fin r) × ι) ℂ)
      (fun a => if a = a₀ then 1 else 0) := by
  classical
  intro m hm a
  rw [MvPolynomial.support_X] at hm
  rw [Finset.mem_singleton.mp hm]
  dsimp only
  split_ifs with ha
  · subst ha
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (Prod.mk.inj h).2)
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    exact Finsupp.single_eq_of_ne (fun h => ha (Prod.mk.inj h).1)

lemma isMultiHomogeneous_add {ι : Type*} [Fintype ι] {r : ℕ}
    {F G : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d) (hG : IsMultiHomogeneous G d) :
    IsMultiHomogeneous (F + G) d := by
  classical
  intro m hm a
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hF m h a
  · exact hG m h a

lemma isMultiHomogeneous_sub {ι : Type*} [Fintype ι] {r : ℕ}
    {F G : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d) (hG : IsMultiHomogeneous G d) :
    IsMultiHomogeneous (F - G) d := by
  rw [sub_eq_add_neg]
  refine isMultiHomogeneous_add hF ?_
  intro m hm a
  rw [MvPolynomial.support_neg] at hm
  exact hG m hm a

lemma isMultiHomogeneous_smul {ι : Type*} [Fintype ι] {r : ℕ} (c : ℂ)
    {F : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d) :
    IsMultiHomogeneous (c • F) d := by
  intro m hm a
  exact hF m (MvPolynomial.support_smul hm) a

lemma isMultiHomogeneous_sum {ι α : Type*} [Fintype ι] {r : ℕ} (s : Finset α)
    (F : α → MvPolynomial (Option (Fin r) × ι) ℂ) (d : Option (Fin r) → ℕ)
    (hF : ∀ x ∈ s, IsMultiHomogeneous (F x) d) :
    IsMultiHomogeneous (∑ x ∈ s, F x) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    simp at hm
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isMultiHomogeneous_add (hF x (Finset.mem_insert_self x s))
      (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))

lemma isMultiHomogeneous_mul {ι : Type*} [Fintype ι] {r : ℕ}
    {F G : MvPolynomial (Option (Fin r) × ι) ℂ} {d₁ d₂ : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d₁) (hG : IsMultiHomogeneous G d₂) :
    IsMultiHomogeneous (F * G) (d₁ + d₂) := by
  classical
  intro m hm a
  rcases Finset.mem_add.mp (MvPolynomial.support_mul F G hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp [Finset.sum_add_distrib, hF m₁ hm₁ a, hG m₂ hm₂ a]

lemma isMultiHomogeneous_prod {ι α : Type*} [Fintype ι] {r : ℕ} (s : Finset α)
    (F : α → MvPolynomial (Option (Fin r) × ι) ℂ) (d : α → Option (Fin r) → ℕ)
    (hF : ∀ x ∈ s, IsMultiHomogeneous (F x) (d x)) :
    IsMultiHomogeneous (∏ x ∈ s, F x) (∑ x ∈ s, d x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiHomogeneous_one
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact isMultiHomogeneous_mul (hF x (Finset.mem_insert_self x s))
      (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))

lemma isMultiHomogeneous_pow {ι : Type*} [Fintype ι] {r : ℕ}
    {F : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d) (k : ℕ) :
    IsMultiHomogeneous (F ^ k) (k • d) := by
  induction k with
  | zero => simpa using isMultiHomogeneous_one
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact isMultiHomogeneous_mul ih hF

lemma eval_multiHomogeneous_scale {ι : Type*} [Fintype ι] {r : ℕ}
    {F : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d) (s : Option (Fin r) → ℂ)
    (v : Option (Fin r) → ι → ℂ) :
    MvPolynomial.eval (fun k : Option (Fin r) × ι => s k.1 * v k.1 k.2) F =
      (∏ a : Option (Fin r), s a ^ d a) * MvPolynomial.eval (fun k => v k.1 k.2) F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : (∏ k : Option (Fin r) × ι, (s k.1 * v k.1 k.2) ^ m k) =
      (∏ a : Option (Fin r), s a ^ d a) * (∏ k : Option (Fin r) × ι, v k.1 k.2 ^ m k) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only; rw [Finset.prod_pow_eq_pow_sum, hF m hm a]
  rw [h1]
  ring

lemma proj_mk_rep_scale {ι : Type*} {v : ι → ℂ} (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ v = c • (Projectivization.mk ℂ v hv).rep := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ v _ hv
    (Projectivization.rep_nonzero (Projectivization.mk ℂ v hv))).mp
    (Projectivization.mk_rep _).symm
  exact ⟨(u : ℂ), Units.ne_zero u, hu.symm⟩

lemma evalMultiProj_mk_eq_zero_iff {ι : Type*} [Fintype ι] {r : ℕ}
    {F : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d)
    (vx : Fin r → ι → ℂ) (hvx : ∀ a, vx a ≠ 0) (vq : ι → ℂ) (hvq : vq ≠ 0) :
    evalMultiProj (fun a => Projectivization.mk ℂ (vx a) (hvx a),
      Projectivization.mk ℂ vq hvq) F = 0 ↔
      MvPolynomial.eval
        (fun k : Option (Fin r) × ι => Option.casesOn k.1 vq vx k.2) F = 0 := by
  have hx : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ vx a = c • (Projectivization.mk ℂ (vx a) (hvx a)).rep :=
    fun a => proj_mk_rep_scale (hvx a)
  choose cx hcx_ne hcx using hx
  obtain ⟨cq, hcq_ne, hcq⟩ := proj_mk_rep_scale hvq
  let s : Option (Fin r) → ℂ := fun a => Option.casesOn a cq cx
  let z : (Fin r → ProjSpace ι) × ProjSpace ι :=
    (fun a => Projectivization.mk ℂ (vx a) (hvx a), Projectivization.mk ℂ vq hvq)
  have hfun : (fun k : Option (Fin r) × ι => Option.casesOn k.1 vq vx k.2) =
      (fun k : Option (Fin r) × ι =>
        s k.1 * (Option.casesOn k.1 z.2.rep (fun a => (z.1 a).rep) k.2)) := by
    ext ⟨a, i⟩
    cases a with
    | none => exact congrFun hcq i
    | some a => exact congrFun (hcx a) i
  rw [hfun, eval_multiHomogeneous_scale hF s]
  have hs_ne : (∏ a : Option (Fin r), s a ^ d a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (by cases a <;> [exact hcq_ne; exact hcx_ne _])
  exact (mul_eq_zero_iff_left hs_ne).symm

lemma eval_homog_scale {ι : Type*} [Fintype ι] {F : MvPolynomial ι ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (c : ℂ) (v : ι → ℂ) :
    MvPolynomial.eval (c • v) F = c ^ d * MvPolynomial.eval v F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ i : ι, m i = d := by
    have hFm := hF (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum] at hFm
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hFm
    rw [← hFm]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    simpa using Finsupp.notMem_support_iff.mp hi
  have hp : (∏ i : ι, (c * v i) ^ m i) = c ^ d * ∏ i : ι, v i ^ m i := by
    simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  simp only [Pi.smul_apply, smul_eq_mul, hp]; ring

lemma isTopologicalBasis_multiProj (ι : Type*) [Fintype ι] (r : ℕ) :
    @TopologicalSpace.IsTopologicalBasis ((Fin r → ProjSpace ι) × ProjSpace ι)
      (multiProjZariskiTopology ι r)
      {U | ∃ (F : MvPolynomial (Option (Fin r) × ι) ℂ) (d : Option (Fin r) → ℕ),
        IsMultiHomogeneous F d ∧ U = {z | evalMultiProj z F ≠ 0}} := by
  let _ := multiProjZariskiTopology ι r
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨F, d₁, hF, rfl⟩ _ ⟨G, d₂, hG, rfl⟩ z ⟨hzF, hzG⟩
    exact ⟨{w | evalMultiProj w (F * G) ≠ 0}, ⟨F * G, d₁ + d₂, isMultiHomogeneous_mul hF hG, rfl⟩,
      by change evalMultiProj z (F * G) ≠ 0; unfold evalMultiProj; rw [map_mul]; exact mul_ne_zero hzF hzG, fun w hw => by
        simp only [evalMultiProj, map_mul, ne_eq, mul_eq_zero, not_or] at hw
        exact hw⟩
  · ext z
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨Set.univ, ⟨1, 0, isMultiHomogeneous_one, by ext w; simp [evalMultiProj]⟩, trivial⟩

/-- Every projective and multi-projective Zariski space is Noetherian by Hilbert's Basis Theorem. -/
lemma noetherianSpace_of_eval_basis {α σ : Type*} [TopologicalSpace α] [Finite σ]
    (φ : α → σ → ℂ)
    (hbasis : ∀ (U : Set α), IsOpen U → ∀ x ∈ U,
      ∃ F : MvPolynomial σ ℂ, MvPolynomial.eval (φ x) F ≠ 0 ∧
        {y | MvPolynomial.eval (φ y) F ≠ 0} ⊆ U) :
    TopologicalSpace.NoetherianSpace α := by
  refine ⟨⟨?_⟩⟩
  let toIdeal : TopologicalSpace.Opens α → Ideal (MvPolynomial σ ℂ) :=
    fun U => MvPolynomial.vanishingIdeal ℂ (φ '' (U : Set α)ᶜ)
  have hstrict : ∀ U₁ U₂ : TopologicalSpace.Opens α, U₁ < U₂ → toIdeal U₁ < toIdeal U₂ := by
    intro U₁ U₂ hlt
    have hle : toIdeal U₁ ≤ toIdeal U₂ :=
      MvPolynomial.vanishingIdeal_anti_mono (Set.image_mono (Set.compl_subset_compl.mpr hlt.le))
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨x, hx₂, hx₁⟩ := Set.not_subset.mp hlt.not_ge
    obtain ⟨F, hFx, hFU⟩ := hbasis U₂ U₂.2 x hx₂
    have hF₂ : F ∈ toIdeal U₂ := by
      rintro _ ⟨y, hy, rfl⟩; by_contra hne; exact hy (hFU hne)
    rw [← heq] at hF₂
    exact hFx (hF₂ (φ x) ⟨x, hx₁, rfl⟩)
  have hwf : WellFounded ((· > ·) : Ideal (MvPolynomial σ ℂ) → Ideal (MvPolynomial σ ℂ) → Prop) :=
    (inferInstance : IsNoetherianRing (MvPolynomial σ ℂ)).wf
  exact (Subrelation.wf (fun {U₂ U₁} (h : U₁ < U₂) => hstrict U₁ U₂ h) (InvImage.wf toIdeal hwf)).apply

lemma noetherianSpace_proj (ι : Type*) [Fintype ι] :
    @TopologicalSpace.NoetherianSpace (ProjSpace ι) (projZariskiTopology ι) := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariskiTopology ι
  refine noetherianSpace_of_eval_basis (fun p : ProjSpace ι => p.rep) fun U hU x hx => ?_
  obtain ⟨_, ⟨F, _, _, rfl⟩, hxF, hFU⟩ :=
    (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_proj ι)).mp hU x hx
  exact ⟨F, hxF, hFU⟩

lemma noetherianSpace_multiProj (ι : Type*) [Fintype ι] (r : ℕ) :
    @TopologicalSpace.NoetherianSpace ((Fin r → ProjSpace ι) × ProjSpace ι)
      (multiProjZariskiTopology ι r) := by
  let _ : TopologicalSpace ((Fin r → ProjSpace ι) × ProjSpace ι) := multiProjZariskiTopology ι r
  refine noetherianSpace_of_eval_basis
    (fun (z : (Fin r → ProjSpace ι) × ProjSpace ι) (k : Option (Fin r) × ι) =>
      Option.casesOn k.1 z.2.rep (fun a => (z.1 a).rep) k.2) fun U hU x hx => ?_
  obtain ⟨_, ⟨F, _, _, rfl⟩, hxF, hFU⟩ :=
    (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_multiProj ι r)).mp hU x hx
  exact ⟨F, hxF, hFU⟩

lemma isOpen_basic_proj {ι : Type*} {F : MvPolynomial ι ℂ} {d : ℕ} (hF : F.IsHomogeneous d) :
    @IsOpen (ProjSpace ι) (projZariskiTopology ι) {p | MvPolynomial.eval p.rep F ≠ 0} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨F, d, hF, rfl⟩

lemma isClosed_zero_proj {ι : Type*} {F : MvPolynomial ι ℂ} {d : ℕ} (hF : F.IsHomogeneous d) :
    @IsClosed (ProjSpace ι) (projZariskiTopology ι) {p | MvPolynomial.eval p.rep F = 0} := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariskiTopology ι
  have heq : {p : ProjSpace ι | MvPolynomial.eval p.rep F = 0} =
      {p : ProjSpace ι | MvPolynomial.eval p.rep F ≠ 0}ᶜ := by ext p; simp
  rw [heq]
  exact (isOpen_basic_proj hF).isClosed_compl

lemma isOpen_basic_multiProj {ι : Type*} [Fintype ι] {r : ℕ}
    {F : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d) :
    @IsOpen ((Fin r → ProjSpace ι) × ProjSpace ι) (multiProjZariskiTopology ι r)
      {z | evalMultiProj z F ≠ 0} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨F, d, hF, rfl⟩

lemma isClosed_zero_multiProj {ι : Type*} [Fintype ι] {r : ℕ}
    {F : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hF : IsMultiHomogeneous F d) :
    @IsClosed ((Fin r → ProjSpace ι) × ProjSpace ι) (multiProjZariskiTopology ι r)
      {z | evalMultiProj z F = 0} := by
  let _ : TopologicalSpace ((Fin r → ProjSpace ι) × ProjSpace ι) := multiProjZariskiTopology ι r
  have heq : {z : (Fin r → ProjSpace ι) × ProjSpace ι | evalMultiProj z F = 0} =
      {z | evalMultiProj z F ≠ 0}ᶜ := by ext z; simp
  rw [heq]
  exact (isOpen_basic_multiProj hF).isClosed_compl

lemma isMultiHomogeneous_rename_factor {ι : Type*} [Fintype ι] {r : ℕ}
    (a₀ : Option (Fin r)) {G : MvPolynomial ι ℂ} {d : ℕ} (hG : G.IsHomogeneous d) :
    IsMultiHomogeneous
      (MvPolynomial.rename (fun i : ι => (a₀, i)) G : MvPolynomial (Option (Fin r) × ι) ℂ)
      (fun a => if a = a₀ then d else 0) := by
  classical
  have hinj : Function.Injective (fun i : ι => (a₀, i)) := fun _ _ h => (Prod.mk.inj h).2
  intro m hm a
  rw [MvPolynomial.support_rename_of_injective hinj, Finset.mem_image] at hm
  rcases hm with ⟨n, hn, rfl⟩
  dsimp only
  split_ifs with ha
  · subst ha
    have hmap : ∀ i : ι, (Finsupp.mapDomain (fun j : ι => (a, j)) n) (a, i) = n i :=
      fun i => Finsupp.mapDomain_apply hinj n i
    simp_rw [hmap]
    have hGn := hG (MvPolynomial.mem_support_iff.mp hn)
    rw [Finsupp.weight_apply, Finsupp.sum] at hGn
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hGn
    rw [← hGn]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    simpa using Finsupp.notMem_support_iff.mp hi
  · refine Finset.sum_eq_zero fun i _ => ?_
    exact Finsupp.mapDomain_of_notMem_range n (a, i) (by rintro ⟨j, hj⟩; exact ha (Prod.mk.inj hj.symm).1)

lemma continuous_factor_multiProj {ι : Type*} [Fintype ι] {r : ℕ} (a₀ : Option (Fin r)) :
    @Continuous ((Fin r → ProjSpace ι) × ProjSpace ι) (ProjSpace ι)
      (multiProjZariskiTopology ι r) (projZariskiTopology ι)
      (fun z => Option.casesOn a₀ z.2 (fun a => z.1 a)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨G, d, hG, rfl⟩
  have heq : (fun z : (Fin r → ProjSpace ι) × ProjSpace ι =>
        Option.casesOn a₀ z.2 (fun a => z.1 a)) ⁻¹' {p : ProjSpace ι | MvPolynomial.eval p.rep G ≠ 0} =
      {z | evalMultiProj z (MvPolynomial.rename (fun i : ι => (a₀, i)) G) ≠ 0} := by
    ext z
    simp only [Set.mem_preimage, evalMultiProj, MvPolynomial.eval_rename]
    cases a₀ <;> rfl
  rw [heq]
  exact isOpen_basic_multiProj (isMultiHomogeneous_rename_factor a₀ hG)

lemma continuous_secantMap {ι : Type*} [Fintype ι] (X : Set (ProjSpace ι)) (r : ℕ) :
    let _ : TopologicalSpace (ProjSpace ι) := projZariskiTopology ι
    let _ : TopologicalSpace (IncidenceAmbient X r) := incidenceAmbientTopology X r
    Continuous (secantMap X r) := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariskiTopology ι
  let _ : TopologicalSpace ((Fin r → ProjSpace ι) × ProjSpace ι) := multiProjZariskiTopology ι r
  let _ : TopologicalSpace (IncidenceAmbient X r) := incidenceAmbientTopology X r
  refine Continuous.subtype_mk ?_ _
  exact (continuous_factor_multiProj (ι := ι) (r := r) none).comp
    (continuous_subtype_val.comp continuous_subtype_val)

lemma proj_eq_iff_proportional {ι : Type*} (p q : ProjSpace ι) :
    p = q ↔ ∀ i j : ι, p.rep i * q.rep j = p.rep j * q.rep i := by
  constructor
  · rintro rfl; intro i j; ring
  · intro h
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, q.rep i₀ ≠ 0 := Function.ne_iff.mp q.rep_nonzero
    have hrep : p.rep = (p.rep i₀ * (q.rep i₀)⁻¹) • q.rep := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      have hij := h i₀ j
      calc p.rep j = (p.rep j * q.rep i₀) * (q.rep i₀)⁻¹ := by field_simp [hi₀]
        _ = (p.rep i₀ * q.rep j) * (q.rep i₀)⁻¹ := by rw [hij]
        _ = p.rep i₀ * (q.rep i₀)⁻¹ * q.rep j := by ring
    have hc : p.rep i₀ * (q.rep i₀)⁻¹ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hrep
      exact p.rep_nonzero hrep
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 _ hc, hrep.symm⟩

lemma isClosed_singleton_proj {ι : Type*} (q : ProjSpace ι) :
    @IsClosed (ProjSpace ι) (projZariskiTopology ι) {q} := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariskiTopology ι
  have heq : ({q} : Set (ProjSpace ι)) =
      ⋂ p : ι × ι, {x : ProjSpace ι |
        MvPolynomial.eval x.rep
          (q.rep p.2 • MvPolynomial.X p.1 - q.rep p.1 • MvPolynomial.X p.2) = 0} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter, proj_eq_iff_proportional]
    have hmem : ∀ i j : ι, x ∈ {y : ProjSpace ι |
        MvPolynomial.eval y.rep (q.rep j • MvPolynomial.X i - q.rep i • MvPolynomial.X j) = 0} ↔
        x.rep i * q.rep j = x.rep j * q.rep i := by
      intro i j
      change MvPolynomial.eval x.rep _ = 0 ↔ _
      simp only [map_sub, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
        MvPolynomial.eval_C, MvPolynomial.eval_X, sub_eq_zero]
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    exact ⟨fun h ⟨i, j⟩ => (hmem i j).mpr (h i j), fun h i j => (hmem i j).mp (h (i, j))⟩
  rw [heq]
  refine isClosed_iInter fun p => isClosed_zero_proj (d := 1) ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ((MvPolynomial.isHomogeneous_X ℂ p.1).C_mul _).sub
    ((MvPolynomial.isHomogeneous_X ℂ p.2).C_mul _)

lemma t1Space_proj (ι : Type*) : @T1Space (ProjSpace ι) (projZariskiTopology ι) :=
  let _ := projZariskiTopology ι
  ⟨isClosed_singleton_proj⟩

lemma t1Space_multiProj (ι : Type*) [Fintype ι] (r : ℕ) :
    @T1Space ((Fin r → ProjSpace ι) × ProjSpace ι) (multiProjZariskiTopology ι r) := by
  let _ := projZariskiTopology ι
  let _ := multiProjZariskiTopology ι r
  refine ⟨fun z => ?_⟩
  have heq : ({z} : Set ((Fin r → ProjSpace ι) × ProjSpace ι)) =
      ⋂ a : Option (Fin r),
        (fun w : (Fin r → ProjSpace ι) × ProjSpace ι => (Option.casesOn a w.2 (fun i => w.1 i) : ProjSpace ι)) ⁻¹'
          {(Option.casesOn a z.2 (fun i => z.1 i) : ProjSpace ι)} := by
    ext w
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage, Prod.ext_iff, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ a; cases a with | none => exact h2 | some a => exact h1 a
    · intro h; exact ⟨fun a => h (some a), h none⟩
  rw [heq]
  exact isClosed_iInter fun a =>
    (isClosed_singleton_proj _).preimage (continuous_factor_multiProj a)

lemma isClosed_tripleSegre (n₁ n₂ n₃ : ℕ) :
    @IsClosed (ProjSpace (SegreIdx n₁ n₂ n₃)) (projZariskiTopology (SegreIdx n₁ n₂ n₃))
      (tripleSegre n₁ n₂ n₃) := by
  let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
  have heq : tripleSegre n₁ n₂ n₃ =
      (⋂ q : SegreIdx n₁ n₂ n₃ × SegreIdx n₁ n₂ n₃,
        {p : ProjSpace (SegreIdx n₁ n₂ n₃) |
          MvPolynomial.eval p.rep
            (MvPolynomial.X q.1 * MvPolynomial.X q.2 -
             MvPolynomial.X (q.2.1, q.1.2.1, q.1.2.2) *
             MvPolynomial.X (q.1.1, q.2.2.1, q.2.2.2)) = 0}) ∩
      (⋂ q : SegreIdx n₁ n₂ n₃ × SegreIdx n₁ n₂ n₃,
        {p : ProjSpace (SegreIdx n₁ n₂ n₃) |
          MvPolynomial.eval p.rep
            (MvPolynomial.X q.1 * MvPolynomial.X q.2 -
             MvPolynomial.X (q.1.1, q.2.2.1, q.1.2.2) *
             MvPolynomial.X (q.2.1, q.1.2.1, q.2.2.2)) = 0}) := by
    ext p
    simp only [tripleSegre, Set.mem_inter_iff, Set.mem_iInter]
    change (∃ u v w, _) ↔
      (∀ q : SegreIdx n₁ n₂ n₃ × SegreIdx n₁ n₂ n₃, MvPolynomial.eval p.rep _ = 0) ∧
      (∀ q : SegreIdx n₁ n₂ n₃ × SegreIdx n₁ n₂ n₃, MvPolynomial.eval p.rep _ = 0)
    simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero]
    constructor
    · rintro ⟨u, v, w, h⟩
      have hp : ∀ idx, p.rep idx = u idx.1 * v idx.2.1 * w idx.2.2 := fun idx => (congrFun h idx).symm
      exact ⟨fun ⟨a, b⟩ => by simp only [hp]; ring, fun ⟨a, b⟩ => by simp only [hp]; ring⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨i₀, j₀, k₀⟩, h0⟩ : ∃ idx, p.rep idx ≠ 0 := Function.ne_iff.mp p.rep_nonzero
      set c := p.rep (i₀, j₀, k₀)
      refine ⟨fun i => p.rep (i, j₀, k₀), fun j => c⁻¹ * p.rep (i₀, j, k₀),
        fun k => c⁻¹ * p.rep (i₀, j₀, k), ?_⟩
      ext ⟨i, j, k⟩
      have ha := h1 ((i, j, k), (i₀, j₀, k₀))
      have hb := h2 ((i₀, j, k), (i₀, j₀, k₀))
      calc p.rep (i, j₀, k₀) * (c⁻¹ * p.rep (i₀, j, k₀)) * (c⁻¹ * p.rep (i₀, j₀, k))
          = c⁻¹ * (c⁻¹ * (p.rep (i₀, j, k₀) * p.rep (i₀, j₀, k))) * p.rep (i, j₀, k₀) := by ring
        _ = c⁻¹ * (c⁻¹ * (p.rep (i₀, j, k) * c)) * p.rep (i, j₀, k₀) := by
            have hb' : p.rep (i₀, j, k₀) * p.rep (i₀, j₀, k) = p.rep (i₀, j, k) * c := by rw [mul_comm]; exact hb.symm
            rw [hb']
        _ = c⁻¹ * (p.rep (i, j₀, k₀) * p.rep (i₀, j, k)) := by field_simp [h0]
        _ = c⁻¹ * (p.rep (i, j, k) * c) := by
            have ha' : p.rep (i, j₀, k₀) * p.rep (i₀, j, k) = p.rep (i, j, k) * c := by
              linear_combination -ha
            rw [ha']
        _ = p.rep (i, j, k) := by field_simp [h0]
  rw [heq]
  have hquad : ∀ a b c d : SegreIdx n₁ n₂ n₃,
      (MvPolynomial.X a * MvPolynomial.X b -
        MvPolynomial.X c * MvPolynomial.X d : MvPolynomial _ ℂ).IsHomogeneous (1 + 1) := by
    intro a b c d
    exact ((MvPolynomial.isHomogeneous_X ℂ a).mul (MvPolynomial.isHomogeneous_X ℂ b)).sub
      ((MvPolynomial.isHomogeneous_X ℂ c).mul (MvPolynomial.isHomogeneous_X ℂ d))
  exact (isClosed_iInter fun q => isClosed_zero_proj (hquad _ _ _ _)).inter
    (isClosed_iInter fun q => isClosed_zero_proj (hquad _ _ _ _))

/-! ### Section 2: Determinant polynomials, `openSecantIncidence`, and irreducibility -/

lemma isMultiHomogeneous_det_factors {ι : Type*} [Fintype ι] {r : ℕ}
    (σ : Fin r → ι) :
    IsMultiHomogeneous
      ((Matrix.of fun a b : Fin r =>
        (MvPolynomial.X (some a, σ b) : MvPolynomial (Option (Fin r) × ι) ℂ)).det)
      (fun x => Option.casesOn x 0 (fun _ => 1)) := by
  classical
  rw [Matrix.det_apply']
  refine isMultiHomogeneous_sum _ _ _ fun π _ => ?_
  have hprod : IsMultiHomogeneous
      (∏ i : Fin r, (MvPolynomial.X (some (π i), σ i) : MvPolynomial (Option (Fin r) × ι) ℂ))
      (∑ i : Fin r, fun x : Option (Fin r) => if x = some (π i) then 1 else 0) :=
    isMultiHomogeneous_prod _ _ _ fun i _ => isMultiHomogeneous_X (some (π i)) (σ i)
  have hdeg : (∑ i : Fin r, fun x : Option (Fin r) => if x = some (π i) then (1 : ℕ) else 0) =
      (fun x : Option (Fin r) => Option.casesOn x 0 (fun _ => 1)) := by
    ext (none | a)
    · simp
    · simp only [Finset.sum_apply, Option.some.injEq]
      rw [Finset.sum_eq_single (π.symm a)]
      · simp
      · intro b _ hb; exact if_neg fun h => hb (by rw [h, π.symm_apply_apply])
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdeg] at hprod
  have hmul : (((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin r) × ι) ℂ) *
      ∏ i : Fin r, MvPolynomial.X (some (π i), σ i)) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • ∏ i : Fin r, MvPolynomial.X (some (π i), σ i) := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast]
  simpa only [Matrix.of_apply, hmul] using isMultiHomogeneous_smul _ hprod

lemma isMultiHomogeneous_det_all {ι : Type*} [Fintype ι] {r : ℕ}
    (τ : Option (Fin r) → ι) :
    IsMultiHomogeneous
      ((Matrix.of fun a b : Option (Fin r) =>
        (MvPolynomial.X (a, τ b) : MvPolynomial (Option (Fin r) × ι) ℂ)).det)
      (fun _ => 1) := by
  classical
  rw [Matrix.det_apply']
  refine isMultiHomogeneous_sum _ _ _ fun π _ => ?_
  have hprod : IsMultiHomogeneous
      (∏ i : Option (Fin r), (MvPolynomial.X (π i, τ i) : MvPolynomial (Option (Fin r) × ι) ℂ))
      (∑ i : Option (Fin r), fun x : Option (Fin r) => if x = π i then 1 else 0) :=
    isMultiHomogeneous_prod _ _ _ fun i _ => isMultiHomogeneous_X (π i) (τ i)
  have hdeg : (∑ i : Option (Fin r), fun x : Option (Fin r) => if x = π i then (1 : ℕ) else 0) =
      (fun _ : Option (Fin r) => 1) := by
    ext a
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (π.symm a)]
    · simp
    · intro b _ hb; exact if_neg fun h => hb (by rw [h, π.symm_apply_apply])
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdeg] at hprod
  have hmul : (((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin r) × ι) ℂ) *
      ∏ i : Option (Fin r), MvPolynomial.X (π i, τ i)) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • ∏ i : Option (Fin r), MvPolynomial.X (π i, τ i) := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast]
  simpa only [Matrix.of_apply, hmul] using isMultiHomogeneous_smul _ hprod

lemma exists_submatrix_det_ne_zero {K α β : Type*} [Field K] [Fintype α] [Fintype β] [DecidableEq β]
    (v : β → α → K) (hli : LinearIndependent K v) :
    ∃ σ : β → α, (Matrix.of fun i j : β => v i (σ j)).det ≠ 0 := by
  classical
  let A : Matrix β α K := Matrix.of v
  have hrank : Module.finrank K (Submodule.span K (Set.range A.col)) = Fintype.card β := by
    rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_transpose,
      Matrix.rank_eq_finrank_span_cols]
    have htr : A.transpose.col = v := rfl
    rw [htr, finrank_span_eq_card hli]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range A.col)
  have _ : Fintype b := ((Set.finite_range A.col).subset hb_sub).fintype
  have hcard : Fintype.card b = Fintype.card β := by
    have h1 := finrank_span_eq_card hb_li
    rw [Subtype.range_val, hb_span, hrank] at h1
    exact h1.symm
  let e : β ≃ b := Fintype.equivOfCardEq hcard.symm
  choose σ hσ using fun j : β => hb_sub (e j).2
  refine ⟨σ, ?_⟩
  let B : Matrix β β K := Matrix.of fun i j => v i (σ j)
  have hB_li : LinearIndependent K B.col := by
    have heq : B.col = fun j : β => (e j).1 := by ext j i; exact congrFun (hσ j) i
    rw [heq]
    exact hb_li.comp e e.injective
  intro h0
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hw_ne
  ext j
  refine Fintype.linearIndependent_iff.mp hB_li w ?_ j
  ext i
  have hi := congrFun hw0 i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply] at hi ⊢
  simpa only [mul_comm] using hi

lemma MvPolynomial.eval_bind₁_eq {σ τ : Type*} (x : τ → ℂ)
    (f : σ → MvPolynomial τ ℂ) (F : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f F) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma infinite_complex : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective

lemma mvPoly_eval_det {σ β : Type*} [Fintype β] [DecidableEq β]
    (x : σ → ℂ) (M : Matrix β β (MvPolynomial σ ℂ)) :
    MvPolynomial.eval x M.det = (Matrix.of fun i j => MvPolynomial.eval x (M i j)).det :=
  RingHom.map_det (MvPolynomial.eval x) M

/-- Over the linearly-independent locus, `abstractSecantVariety X r` agrees with
`openSecantIncidence X r` on the nose! -/
lemma mem_openSecantIncidence_of_linIndep {ι : Type*} [Fintype ι]
    {X : Set (ProjSpace ι)} {r : ℕ} {z : IncidenceAmbient X r}
    (hz : z ∈ abstractSecantVariety X r)
    (hli : LinearIndependent ℂ (fun a : Fin r => (z.1.1 a).rep)) :
    z ∈ openSecantIncidence X r := by
  classical
  let _ := multiProjZariskiTopology ι r
  let _ := incidenceAmbientTopology X r
  refine ⟨hli, ?_⟩
  by_contra hnot
  let vec : Option (Fin r) → ι → ℂ := fun x => Option.casesOn x z.1.2.rep (fun a => (z.1.1 a).rep)
  have hli_all : LinearIndependent ℂ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c none • z.1.2.rep + ∑ a : Fin r, c (some a) • (z.1.1 a).rep = 0 := by
      simpa [vec, Fintype.sum_option] using hc
    have hc0 : c none = 0 := by
      by_contra hne
      apply hnot
      have heq : z.1.2.rep = ∑ a : Fin r, (-(c none)⁻¹ * c (some a)) • (z.1.1 a).rep := by
        ext i
        have hi := congrFun hsum i
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        calc z.1.2.rep i = (c none)⁻¹ * (c none * z.1.2.rep i) := by field_simp [hne]
          _ = (c none)⁻¹ * (-(∑ a : Fin r, c (some a) * (z.1.1 a).rep i)) := by
              congr 1; linear_combination hi
          _ = _ := by simp [Finset.mul_sum, mul_assoc]
      rw [heq]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [hc0, zero_smul, zero_add] at hsum
    rintro (none | a)
    · exact hc0
    · exact Fintype.linearIndependent_iff.mp hli (fun b => c (some b)) hsum a
  obtain ⟨τ, hdet⟩ := exists_submatrix_det_ne_zero vec hli_all
  let F : MvPolynomial (Option (Fin r) × ι) ℂ :=
    (Matrix.of fun a b : Option (Fin r) => MvPolynomial.X (a, τ b)).det
  let U : Set (IncidenceAmbient X r) := {w | evalMultiProj w.1 F ≠ 0}
  have hU_open : IsOpen U := (isOpen_basic_multiProj (isMultiHomogeneous_det_all τ)).preimage
    continuous_subtype_val
  have hzU : z ∈ U := by
    change evalMultiProj z.1 F ≠ 0
    unfold evalMultiProj F
    rw [mvPoly_eval_det]
    simpa [Matrix.of_apply, vec] using hdet
  obtain ⟨w, hwU, hwO⟩ := mem_closure_iff.mp hz U hU_open hzU
  apply hwU
  unfold evalMultiProj F
  rw [mvPoly_eval_det]
  let Mw : Matrix (Option (Fin r)) (Option (Fin r)) ℂ :=
    Matrix.of fun a b => Option.casesOn a w.1.2.rep (fun i => (w.1.1 i).rep) (τ b)
  suffices hMw : Mw.det = 0 by simpa [Mw, Matrix.of_apply] using hMw
  have hspan := hwO.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan
  rcases hspan with ⟨c, hc⟩
  let u : Option (Fin r) → ℂ := fun x => Option.casesOn x (-1) c
  have hu_ne : u ≠ 0 := fun h => by have := congrFun h none; norm_num [u] at this
  have hvm : Mw.vecMul u = 0 := by
    ext b
    have hb := congrFun hc (τ b)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_option, u, Mw, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb ⊢
    linear_combination hb
  by_contra hne
  exact hu_ne (Matrix.eq_zero_of_vecMul_eq_zero hne hvm)

/-- Polynomial vanishing over `ℂ` on a nonempty principal open implies identical vanishing. -/
lemma mvPoly_eq_zero_of_eval_eq_zero_on {σ : Type*} {H P : MvPolynomial σ ℂ}
    (hH : H ≠ 0) (h : ∀ x : σ → ℂ, MvPolynomial.eval x H ≠ 0 → MvPolynomial.eval x P = 0) :
    P = 0 := by
  have _ : Infinite ℂ := infinite_complex
  have hmul : H * P = 0 := by
    refine MvPolynomial.funext fun x => ?_
    simp only [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x H = 0
    · simp [hx]
    · simp [h x hx]
  exact (mul_eq_zero.mp hmul).resolve_left hH

lemma isIrreducible_tripleSegre (n₁ n₂ n₃ : ℕ) :
    let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
    IsIrreducible (tripleSegre n₁ n₂ n₃) := by
  let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
  classical
  let σ := Fin (n₁ + 1) ⊕ Fin (n₂ + 1) ⊕ Fin (n₃ + 1)
  let Φ : SegreIdx n₁ n₂ n₃ → MvPolynomial σ ℂ := fun idx =>
    MvPolynomial.X (Sum.inl idx.1) * MvPolynomial.X (Sum.inr (Sum.inl idx.2.1)) *
      MvPolynomial.X (Sum.inr (Sum.inr idx.2.2))
  let pt0 : SegreIdx n₁ n₂ n₃ → ℂ := fun idx =>
    (if idx.1 = 0 then 1 else 0) * (if idx.2.1 = 0 then 1 else 0) * (if idx.2.2 = 0 then 1 else 0)
  have hpt0 : pt0 ≠ 0 := fun h => by have := congrFun h (0, 0, 0); norm_num [pt0] at this
  refine ⟨⟨Projectivization.mk ℂ pt0 hpt0, ?_⟩, ?_⟩
  · obtain ⟨c, hc0, hc⟩ := proj_mk_rep_scale hpt0
    refine ⟨fun i => c⁻¹ * if i = 0 then 1 else 0, fun j => if j = 0 then 1 else 0,
      fun k => if k = 0 then 1 else 0, ?_⟩
    ext ⟨i, j, k⟩
    have hi := congrFun hc (i, j, k)
    simp only [pt0, Pi.smul_apply, smul_eq_mul] at hi
    calc c⁻¹ * (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) * (if k = 0 then 1 else 0)
        = c⁻¹ * (c * (Projectivization.mk ℂ pt0 hpt0).rep (i, j, k)) := by rw [← hi]; ring
      _ = _ := by field_simp [hc0]
  · intro U₁ U₂ hU₁ hU₂ ⟨p₁, hp₁X, hp₁U⟩ ⟨p₂, hp₂X, hp₂U⟩
    obtain ⟨_, ⟨F₁, d₁, hF₁, rfl⟩, hp₁F, hF₁U⟩ :=
      (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_proj _)).mp hU₁ p₁ hp₁U
    obtain ⟨_, ⟨F₂, d₂, hF₂, rfl⟩, hp₂F, hF₂U⟩ :=
      (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_proj _)).mp hU₂ p₂ hp₂U
    have hpull_ne : ∀ (p : ProjSpace (SegreIdx n₁ n₂ n₃)) (F : MvPolynomial _ ℂ),
        p ∈ tripleSegre n₁ n₂ n₃ → MvPolynomial.eval p.rep F ≠ 0 →
        MvPolynomial.bind₁ Φ F ≠ 0 := by
      rintro p F ⟨u, v, w, hrep⟩ hne h0
      apply hne
      let x : σ → ℂ := Sum.elim u (Sum.elim v w)
      have hev : MvPolynomial.eval x (MvPolynomial.bind₁ Φ F) = MvPolynomial.eval p.rep F := by
        rw [MvPolynomial.eval_bind₁_eq, ← hrep]
        refine congrArg (fun g => MvPolynomial.eval g F) (funext fun idx => ?_); rcases idx with ⟨i, j, k⟩; simp [Φ, x]
      rw [← hev, h0, map_zero]
    let H : MvPolynomial σ ℂ := Φ (0, 0, 0)
    have hH_ne : H ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval (fun _ : σ => (1 : ℂ))) h0
      simp [H, Φ] at this
    have hprod_ne : H * MvPolynomial.bind₁ Φ F₁ * MvPolynomial.bind₁ Φ F₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hH_ne (hpull_ne p₁ F₁ hp₁X hp₁F)) (hpull_ne p₂ F₂ hp₂X hp₂F)
    have _ : Infinite ℂ := infinite_complex
    obtain ⟨x, hx⟩ : ∃ x : σ → ℂ,
        MvPolynomial.eval x (H * MvPolynomial.bind₁ Φ F₁ * MvPolynomial.bind₁ Φ F₂) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hprod_ne (MvPolynomial.funext fun x => by simp [hall x])
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hx
    rcases hx with ⟨⟨hxH, hx₁⟩, hx₂⟩
    let t : SegreIdx n₁ n₂ n₃ → ℂ := fun idx => MvPolynomial.eval x (Φ idx)
    have ht_ne : t ≠ 0 := fun h => hxH (congrFun h (0, 0, 0))
    let q := Projectivization.mk ℂ t ht_ne
    obtain ⟨c, hc_ne, hc⟩ := proj_mk_rep_scale ht_ne
    have hqX : q ∈ tripleSegre n₁ n₂ n₃ := by
      refine ⟨fun i => c⁻¹ * x (Sum.inl i), fun j => x (Sum.inr (Sum.inl j)),
        fun k => x (Sum.inr (Sum.inr k)), ?_⟩
      ext ⟨i, j, k⟩
      have hi : x (Sum.inl i) * x (Sum.inr (Sum.inl j)) * x (Sum.inr (Sum.inr k)) =
          c * q.rep (i, j, k) := by
        have h0 : t (i, j, k) = c * q.rep (i, j, k) := congrFun hc (i, j, k)
        simpa only [t, Φ, map_mul, MvPolynomial.eval_X] using h0
      calc c⁻¹ * x (Sum.inl i) * x (Sum.inr (Sum.inl j)) * x (Sum.inr (Sum.inr k))
          = c⁻¹ * (c * q.rep (i, j, k)) := by linear_combination c⁻¹ * hi
        _ = q.rep (i, j, k) := by field_simp [hc_ne]
    refine ⟨q, hqX, hF₁U ?_, hF₂U ?_⟩
    · intro h0
      apply hx₁
      rw [MvPolynomial.eval_bind₁_eq]; change MvPolynomial.eval t F₁ = 0
      rw [hc, eval_homog_scale hF₁, h0, mul_zero]
    · intro h0
      apply hx₂
      rw [MvPolynomial.eval_bind₁_eq]; change MvPolynomial.eval t F₂ = 0
      rw [hc, eval_homog_scale hF₂, h0, mul_zero]

lemma isIrreducible_abstractSecant {n₁ n₂ n₃ r : ℕ}
    (hne : (openSecantIncidence (tripleSegre n₁ n₂ n₃) r).Nonempty) :
    let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
    IsIrreducible (abstractSecantVariety (tripleSegre n₁ n₂ n₃) r) := by
  let _ := multiProjZariskiTopology (SegreIdx n₁ n₂ n₃) r
  let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
  refine IsIrreducible.closure ⟨hne, ?_⟩
  -- Polynomial parametrization by `(u_a, v_a, w_a)` (`a : Fin r`) and `c : Fin r`!
  classical
  let τ := (Fin r × (Fin (n₁ + 1) ⊕ Fin (n₂ + 1) ⊕ Fin (n₃ + 1))) ⊕ Fin r
  let segPoly : Fin r → SegreIdx n₁ n₂ n₃ → MvPolynomial τ ℂ := fun a idx =>
    MvPolynomial.X (Sum.inl (a, Sum.inl idx.1)) *
      MvPolynomial.X (Sum.inl (a, Sum.inr (Sum.inl idx.2.1))) *
      MvPolynomial.X (Sum.inl (a, Sum.inr (Sum.inr idx.2.2)))
  let sumPoly : SegreIdx n₁ n₂ n₃ → MvPolynomial τ ℂ := fun idx =>
    ∑ a : Fin r, MvPolynomial.X (Sum.inr a) * segPoly a idx
  let Ψ : Option (Fin r) × SegreIdx n₁ n₂ n₃ → MvPolynomial τ ℂ := fun k =>
    Option.casesOn k.1 (sumPoly k.2) (fun a => segPoly a k.2)
  have hpoint_to_param : ∀ z ∈ openSecantIncidence (tripleSegre n₁ n₂ n₃) r,
      ∃ x : τ → ℂ,
        (∀ a, (fun idx => MvPolynomial.eval x (segPoly a idx)) = (z.1.1 a).rep) ∧
        (fun idx => MvPolynomial.eval x (sumPoly idx)) = z.1.2.rep := by
    rintro z ⟨_, hsp⟩
    have hseg := z.2
    choose u v w huvw using hseg
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp
    rcases hsp with ⟨c, hc⟩
    refine ⟨Sum.elim (fun p => Sum.elim (u p.1) (Sum.elim (v p.1) (w p.1)) p.2) c, ?_, ?_⟩
    · intro a; ext idx; simpa [segPoly] using congrFun (huvw a) idx
    · ext idx
      have hi := congrFun hc idx
      simp only [sumPoly, map_sum, map_mul, MvPolynomial.eval_X, segPoly, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [← hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← congrFun (huvw a) idx]; simp
  rcases hne with ⟨z₀, hz₀⟩
  obtain ⟨x₀, hx₀_seg, hx₀_sum⟩ := hpoint_to_param z₀ hz₀
  obtain ⟨σ, hdet₀⟩ := exists_submatrix_det_ne_zero (fun a : Fin r => (z₀.1.1 a).rep) hz₀.1
  obtain ⟨idx₀, hidx₀⟩ : ∃ idx₀, z₀.1.2.rep idx₀ ≠ 0 := Function.ne_iff.mp z₀.1.2.rep_nonzero
  let D : MvPolynomial τ ℂ :=
    (Matrix.of fun a b : Fin r => segPoly a (σ b)).det * sumPoly idx₀
  have hD_ne : D ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval x₀) h0
    simp only [D, map_mul, map_zero, mvPoly_eval_det] at hev
    have hm : (Matrix.of fun a b : Fin r => MvPolynomial.eval x₀ ((Matrix.of fun i j => segPoly i (σ j)) a b)) =
        Matrix.of fun a b : Fin r => (z₀.1.1 a).rep (σ b) := by
      ext a b; exact congrFun (hx₀_seg a) (σ b)
    have hs : MvPolynomial.eval x₀ (sumPoly idx₀) = z₀.1.2.rep idx₀ := congrFun hx₀_sum idx₀
    rw [hm, hs] at hev
    exact mul_ne_zero hdet₀ hidx₀ hev
  intro U₁ U₂ hU₁ hU₂ ⟨z₁, hz₁O, hz₁U⟩ ⟨z₂, hz₂O, hz₂U⟩
  rcases isOpen_induced_iff.mp hU₁ with ⟨V₁, hV₁, rfl⟩
  rcases isOpen_induced_iff.mp hU₂ with ⟨V₂, hV₂, rfl⟩
  obtain ⟨_, ⟨F₁, d₁, hF₁, rfl⟩, hz₁F, hF₁V⟩ :=
    (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_multiProj _ r)).mp
      hV₁ z₁.1 hz₁U
  obtain ⟨_, ⟨F₂, d₂, hF₂, rfl⟩, hz₂F, hF₂V⟩ :=
    (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_multiProj _ r)).mp
      hV₂ z₂.1 hz₂U
  have hne_bind : ∀ (z : IncidenceAmbient (tripleSegre n₁ n₂ n₃) r) (F : MvPolynomial _ ℂ),
      z ∈ openSecantIncidence (tripleSegre n₁ n₂ n₃) r → evalMultiProj z.1 F ≠ 0 →
      MvPolynomial.bind₁ Ψ F ≠ 0 := by
    intro z F hzO hFne h0
    obtain ⟨x, hxs, hxq⟩ := hpoint_to_param z hzO
    apply hFne
    have hev : MvPolynomial.eval x (MvPolynomial.bind₁ Ψ F) = evalMultiProj z.1 F := by
      rw [MvPolynomial.eval_bind₁_eq]; unfold evalMultiProj
      refine congrArg (fun g => MvPolynomial.eval g F) (funext fun k => ?_)
      rcases k with ⟨none | a, idx⟩
      · exact congrFun hxq idx
      · exact congrFun (hxs a) idx
    rw [← hev, h0, map_zero]
  have hprod_ne : D * MvPolynomial.bind₁ Ψ F₁ * MvPolynomial.bind₁ Ψ F₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hD_ne (hne_bind z₁ F₁ hz₁O hz₁F)) (hne_bind z₂ F₂ hz₂O hz₂F)
  have _ : Infinite ℂ := infinite_complex
  obtain ⟨x, hx⟩ : ∃ x : τ → ℂ,
      MvPolynomial.eval x (D * MvPolynomial.bind₁ Ψ F₁ * MvPolynomial.bind₁ Ψ F₂) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod_ne (MvPolynomial.funext fun x => by simp [hall x])
  simp only [D, map_mul, ne_eq, mul_eq_zero, not_or, mvPoly_eval_det] at hx
  rcases hx with ⟨⟨⟨hxdet, hxsum⟩, hx₁⟩, hx₂⟩
  let vx : Fin r → SegreIdx n₁ n₂ n₃ → ℂ := fun a idx => MvPolynomial.eval x (segPoly a idx)
  let vq : SegreIdx n₁ n₂ n₃ → ℂ := fun idx => MvPolynomial.eval x (sumPoly idx)
  have hli_vx : LinearIndependent ℂ vx := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    let Mx : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => vx i (σ j)
    have hvm : Mx.vecMul c = 0 := by
      ext j; have := congrFun hc (σ j)
      simpa [Matrix.vecMul, dotProduct, Mx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hxdet hvm) a
  have hvx_ne : ∀ a, vx a ≠ 0 := fun a => hli_vx.ne_zero a
  have hvq_ne : vq ≠ 0 := fun h => hxsum (congrFun h idx₀)
  let w_raw : (Fin r → ProjSpace (SegreIdx n₁ n₂ n₃)) × ProjSpace (SegreIdx n₁ n₂ n₃) :=
    (fun a => Projectivization.mk ℂ (vx a) (hvx_ne a), Projectivization.mk ℂ vq hvq_ne)
  have hcx : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ vx a = s • (w_raw.1 a).rep := fun a => proj_mk_rep_scale (hvx_ne a)
  choose sx hsx_ne hsx using hcx
  obtain ⟨sq, hsq_ne, hsq⟩ := proj_mk_rep_scale hvq_ne
  have hw_amb : w_raw ∈ IncidenceAmbient (tripleSegre n₁ n₂ n₃) r := by
    intro a
    refine ⟨fun i => (sx a)⁻¹ * x (Sum.inl (a, Sum.inl i)),
      fun j => x (Sum.inl (a, Sum.inr (Sum.inl j))),
      fun k => x (Sum.inl (a, Sum.inr (Sum.inr k))), ?_⟩
    ext ⟨i, j, k⟩
    have hi := congrFun (hsx a) (i, j, k)
    simp only [vx, segPoly, map_mul, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul] at hi
    calc (sx a)⁻¹ * x (Sum.inl (a, Sum.inl i)) * x (Sum.inl (a, Sum.inr (Sum.inl j))) *
          x (Sum.inl (a, Sum.inr (Sum.inr k)))
        = (sx a)⁻¹ * (sx a * (w_raw.1 a).rep (i, j, k)) := by rw [← hi]; ring
      _ = _ := by field_simp [hsx_ne a]
  have hwO : (⟨w_raw, hw_amb⟩ : IncidenceAmbient (tripleSegre n₁ n₂ n₃) r) ∈
      openSecantIncidence (tripleSegre n₁ n₂ n₃) r := by
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc a
      have : ∑ b : Fin r, (c b * (sx b)⁻¹) • vx b = 0 := by
        have h1 : ∀ b, (c b * (sx b)⁻¹) • vx b = c b • (w_raw.1 b).rep := by
          intro b; rw [hsx b, smul_smul]; congr 1; field_simp [hsx_ne b]
        simpa [h1] using hc
      have h0 := Fintype.linearIndependent_iff.mp hli_vx _ this a
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (hsx_ne a))
    · have hrep : w_raw.2.rep = ∑ a : Fin r, (sq⁻¹ * x (Sum.inr a) * sx a) • (w_raw.1 a).rep := by
        ext idx
        have hsum_eq : (∑ a : Fin r, x (Sum.inr a) * vx a idx) = sq * w_raw.2.rep idx := by
          have hqi : vq idx = sq * w_raw.2.rep idx := congrFun hsq idx
          simpa only [vq, sumPoly, map_sum, map_mul, MvPolynomial.eval_X] using hqi
        calc w_raw.2.rep idx = sq⁻¹ * (sq * w_raw.2.rep idx) := by field_simp [hsq_ne]
          _ = sq⁻¹ * ∑ a : Fin r, x (Sum.inr a) * (sx a * (w_raw.1 a).rep idx) := by
              rw [← hsum_eq]
              congr 1; refine Finset.sum_congr rfl fun a _ => ?_
              rw [congrFun (hsx a) idx]; rfl
          _ = _ := by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrep]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨⟨w_raw, hw_amb⟩, hwO, hF₁V ?_, hF₂V ?_⟩
  · intro h0; apply hx₁
    rw [MvPolynomial.eval_bind₁_eq]
    have h0' := (evalMultiProj_mk_eq_zero_iff hF₁ vx hvx_ne vq hvq_ne).mp h0
    exact Eq.trans (congrArg (fun g => MvPolynomial.eval g _) (funext fun k => by rcases k with ⟨none | a, idx⟩ <;> rfl)) h0'
  · intro h0; apply hx₂
    rw [MvPolynomial.eval_bind₁_eq]
    have h0' := (evalMultiProj_mk_eq_zero_iff hF₂ vx hvx_ne vq hvq_ne).mp h0
    exact Eq.trans (congrArg (fun g => MvPolynomial.eval g _) (funext fun k => by rcases k with ⟨none | a, idx⟩ <;> rfl)) h0'

lemma isIrreducible_secantVariety {n₁ n₂ n₃ r : ℕ}
    (hne : (openSecantIncidence (tripleSegre n₁ n₂ n₃) r).Nonempty) :
    let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
    IsIrreducible (secantVariety (tripleSegre n₁ n₂ n₃) r) := by
  let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
  let _ := multiProjZariskiTopology (SegreIdx n₁ n₂ n₃) r
  let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
  have hcont : Continuous (fun z : IncidenceAmbient (tripleSegre n₁ n₂ n₃) r => z.1.2) :=
    (continuous_factor_multiProj (r := r) none).comp continuous_subtype_val
  exact ((isIrreducible_abstractSecant hne).image _ hcont.continuousOn).closure

/-! ### Section 3: Positive-dimensional fiber component from an `(r - 1)`-decomposition -/

def pureTensor {n₁ n₂ n₃ : ℕ} (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ)
    (w : Fin (n₃ + 1) → ℂ) : SegreIdx n₁ n₂ n₃ → ℂ :=
  fun idx => u idx.1 * v idx.2.1 * w idx.2.2

lemma mk_pureTensor_mem_tripleSegre {n₁ n₂ n₃ : ℕ}
    (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ) (w : Fin (n₃ + 1) → ℂ)
    (h : pureTensor u v w ≠ 0) :
    Projectivization.mk ℂ (pureTensor u v w) h ∈ tripleSegre n₁ n₂ n₃ := by
  obtain ⟨c, hc_ne, hc⟩ := proj_mk_rep_scale h
  refine ⟨fun i => c⁻¹ * u i, v, w, ?_⟩
  ext ⟨i, j, k⟩
  have hi := congrFun hc (i, j, k)
  simp only [pureTensor, Pi.smul_apply, smul_eq_mul] at hi
  calc c⁻¹ * u i * v j * w k = c⁻¹ * (c * (Projectivization.mk ℂ (pureTensor u v w) h).rep (i, j, k)) := by
        rw [← hi]; ring
    _ = _ := by field_simp [hc_ne]

/-- If `T = ∑ b : Fin s, y_b` with `y_0, …, y_{s-1}, y_extra` linearly independent pure tensors,
then the fiber of `secantMap X (s + 1)` over `[T]` has an irreducible component of Krull
dimension `≥ 1` (containing an embedded closed copy of `X = tripleSegre n₁ n₂ n₃`). -/
theorem hasPositiveDimensionalComponent_of_shorter_decomp {n₁ n₂ n₃ s : ℕ}
    (hn₁ : 0 < n₁)
    (uy : Fin (s + 1) → Fin (n₁ + 1) → ℂ)
    (vy : Fin (s + 1) → Fin (n₂ + 1) → ℂ)
    (wy : Fin (s + 1) → Fin (n₃ + 1) → ℂ)
    (hli : LinearIndependent ℂ (fun b : Fin (s + 1) => pureTensor (uy b) (vy b) (wy b)))
    {T : SegreIdx n₁ n₂ n₃ → ℂ} (hT_ne : T ≠ 0)
    (hT_eq : T = ∑ b : Fin s, pureTensor (uy b.castSucc) (vy b.castSucc) (wy b.castSucc)) :
    let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
    let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) (s + 1)
    ∃ hq : Projectivization.mk ℂ T hT_ne ∈ secantVariety (tripleSegre n₁ n₂ n₃) (s + 1),
      HasPositiveDimensionalComponent
        (secantMap (tripleSegre n₁ n₂ n₃) (s + 1) ⁻¹' {⟨Projectivization.mk ℂ T hT_ne, hq⟩}) := by
  let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
  let _ := multiProjZariskiTopology (SegreIdx n₁ n₂ n₃) (s + 1)
  let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) (s + 1)
  classical
  let X := tripleSegre n₁ n₂ n₃
  let yVec : Fin (s + 1) → SegreIdx n₁ n₂ n₃ → ℂ := fun b => pureTensor (uy b) (vy b) (wy b)
  have hy_ne : ∀ b, yVec b ≠ 0 := fun b => hli.ne_zero b
  let yPt : Fin (s + 1) → ProjSpace (SegreIdx n₁ n₂ n₃) := fun b =>
    Projectivization.mk ℂ (yVec b) (hy_ne b)
  have hyX : ∀ b, yPt b ∈ X := fun b => mk_pureTensor_mem_tripleSegre _ _ _ (hy_ne b)
  let qPt : ProjSpace (SegreIdx n₁ n₂ n₃) := Projectivization.mk ℂ T hT_ne
  let embAmb : X → IncidenceAmbient X (s + 1) := fun p =>
    ⟨(Fin.lastCases p.1 (fun b => yPt b.castSucc), qPt),
     fun a => Fin.lastCases (by simp [p.2]) (fun b => by simp [hyX b.castSucc]) a⟩
  have hemb_cont : Continuous embAmb := by
    refine Continuous.subtype_mk (continuous_generateFrom_iff.mpr ?_) _
    rintro _ ⟨F, d, hF, rfl⟩
    -- Substituting fixed homogeneous reps at `some b.castSucc` and `none` leaves a degree-`d (some last)` homogeneous poly in `p.rep`!
    let φ : Option (Fin (s + 1)) × SegreIdx n₁ n₂ n₃ → MvPolynomial (SegreIdx n₁ n₂ n₃) ℂ :=
      fun k => Option.casesOn k.1 (MvPolynomial.C (qPt.rep k.2)) fun a =>
        Fin.lastCases (MvPolynomial.X k.2) (fun b => MvPolynomial.C ((yPt b.castSucc).rep k.2)) a
    let G : MvPolynomial (SegreIdx n₁ n₂ n₃) ℂ := MvPolynomial.bind₁ φ F
    have hG_hom : G.IsHomogeneous (d (some (Fin.last s))) := by
      change (MvPolynomial.bind₁ φ F).IsHomogeneous _
      conv_lhs => rw [MvPolynomial.as_sum F]
      rw [map_sum]
      refine F.support.sum_induction _ (fun P : MvPolynomial (SegreIdx n₁ n₂ n₃) ℂ => P.IsHomogeneous (d (some (Fin.last s)))) (fun _ _ ha hb => ha.add hb) (MvPolynomial.isHomogeneous_zero _ _ _) fun m hm => ?_
      rw [MvPolynomial.bind₁_monomial]; change (MvPolynomial.C (MvPolynomial.coeff m F) * ∏ k ∈ m.support, φ k ^ m k).IsHomogeneous _
      have hterm : (∏ k ∈ m.support, φ k ^ m k).IsHomogeneous (d (some (Fin.last s))) := by
        have hdeg : d (some (Fin.last s)) =
            ∑ k ∈ m.support, m k * (if k.1 = some (Fin.last s) then 1 else 0) := by
          rw [← hF m hm (some (Fin.last s))]
          have h1 : (∑ k ∈ m.support, m k * (if k.1 = some (Fin.last s) then 1 else 0)) =
              ∑ k : Option (Fin (s + 1)) × SegreIdx n₁ n₂ n₃,
                if k.1 = some (Fin.last s) then m k else 0 := by
            trans (∑ k ∈ m.support, if k.1 = some (Fin.last s) then m k else 0)
            · refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
            · refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
              simp [Finsupp.notMem_support_iff.mp hk]
          rw [h1]
          symm
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (some (Fin.last s))]
          · simp [Fintype.sum_prod_type]
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdeg]
        have hfac : ∀ k : Option (Fin (s + 1)) × SegreIdx n₁ n₂ n₃,
            (φ k ^ m k).IsHomogeneous (m k * if k.1 = some (Fin.last s) then 1 else 0) := by
          rintro ⟨none | a, idx⟩
          · simpa [φ] using
              (MvPolynomial.isHomogeneous_C (SegreIdx n₁ n₂ n₃) (qPt.rep idx)).pow (m (none, idx))
          · refine Fin.lastCases ?_ ?_ a
            · simpa [φ, mul_comm] using
                (MvPolynomial.isHomogeneous_X ℂ idx).pow (m (some (Fin.last s), idx))
            · intro b
              have hne : (some b.castSucc : Option (Fin (s + 1))) ≠ some (Fin.last s) :=
                fun h => Fin.castSucc_ne_last b (Option.some.inj h)
              simpa [φ, hne] using
                (MvPolynomial.isHomogeneous_C (SegreIdx n₁ n₂ n₃) ((yPt b.castSucc).rep idx)).pow
                  (m (some b.castSucc, idx))
        clear hdeg
        induction m.support using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (SegreIdx n₁ n₂ n₃) ℂ
        | @insert k S hk ih =>
          rw [Finset.prod_insert hk, Finset.sum_insert hk]
          exact (hfac k).mul ih
      simpa using hterm.C_mul (MvPolynomial.coeff m F)
    have hpre : (fun p : X => (embAmb p).1) ⁻¹' {z | evalMultiProj z F ≠ 0} =
        ((↑) : X → ProjSpace _) ⁻¹' {p | MvPolynomial.eval p.rep G ≠ 0} := by
      ext p
      simp only [Set.mem_preimage, evalMultiProj, G, MvPolynomial.eval_bind₁_eq]
      suffices hfg : (fun k : Option (Fin (s + 1)) × SegreIdx n₁ n₂ n₃ => Option.casesOn k.1 qPt.rep (fun a => ((embAmb p).1.1 a).rep) k.2) = (fun k => MvPolynomial.eval p.1.rep (φ k)) by
        change MvPolynomial.eval _ F ≠ 0 ↔ MvPolynomial.eval _ F ≠ 0; rw [hfg]
      ext ⟨none | a, idx⟩
      · simp [φ]
      · refine Fin.lastCases ?_ ?_ a <;> simp [φ, embAmb]
    rw [hpre]
    exact (isOpen_basic_proj hG_hom).preimage continuous_subtype_val
  -- Helper: if `Fin.lastCases p.rep (fun b => (yPt b.castSucc).rep)` is linearly independent, `embAmb p ∈ openSecantIncidence X (s + 1)`!
  have hmem_open : ∀ p : X,
      LinearIndependent ℂ (fun a : Fin (s + 1) => ((embAmb p).1.1 a).rep) →
      embAmb p ∈ openSecantIncidence X (s + 1) := by
    intro p hlip
    refine ⟨hlip, ?_⟩
    obtain ⟨cq, hcq_ne, hcq⟩ := proj_mk_rep_scale hT_ne
    have hcy : ∀ b : Fin s, ∃ c : ℂ, c ≠ 0 ∧ yVec b.castSucc = c • (yPt b.castSucc).rep :=
      fun b => proj_mk_rep_scale (hy_ne b.castSucc)
    choose cy _ hcy using hcy
    have hrep : qPt.rep = ∑ b : Fin s, (cq⁻¹ * cy b) • (yPt b.castSucc).rep := by
      ext idx
      have hqi : (∑ b : Fin s, yVec b.castSucc idx) = (cq • qPt.rep) idx := by
        simpa only [qPt, Finset.sum_apply] using (congrFun hT_eq idx).symm.trans (congrFun hcq idx)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hqi ⊢
      calc qPt.rep idx = cq⁻¹ * (cq * qPt.rep idx) := by field_simp [hcq_ne]
        _ = cq⁻¹ * ∑ b : Fin s, cy b * (yPt b.castSucc).rep idx := by
            rw [← hqi]; congr 1; refine Finset.sum_congr rfl fun b _ => congrFun (hcy b) idx
        _ = _ := by simp [Finset.mul_sum, mul_assoc]
    change qPt.rep ∈ _
    rw [hrep]
    refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.castSucc, ?_⟩)
    simp [embAmb]
  -- At `p_last := ⟨yPt (Fin.last s), hyX (Fin.last s)⟩`, linear independence holds!
  let pLast : X := ⟨yPt (Fin.last s), hyX (Fin.last s)⟩
  have hli_last : LinearIndependent ℂ (fun a : Fin (s + 1) => ((embAmb pLast).1.1 a).rep) := by
    have hfam : (fun a : Fin (s + 1) => ((embAmb pLast).1.1 a).rep) = fun a => (yPt a).rep := by
      ext a idx; refine Fin.lastCases ?_ ?_ a <;> simp [embAmb, pLast]
    rw [hfam]
    have hca : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ yVec a = c • (yPt a).rep := fun a => proj_mk_rep_scale (hy_ne a)
    choose ca hca_ne hca using hca
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have : ∑ b : Fin (s + 1), (c b * (ca b)⁻¹) • yVec b = 0 := by
      have h1 : ∀ b, (c b * (ca b)⁻¹) • yVec b = c b • (yPt b).rep := by
        intro b; rw [hca b, smul_smul]; congr 1; field_simp [hca_ne b]
      simpa [h1] using hc
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ this a)).resolve_right
      (inv_ne_zero (hca_ne a))
  -- Open nonempty subset `V ⊆ X` mapped into `openSecantIncidence`, dense in irreducible `X`!
  obtain ⟨σ, hdet_last⟩ := exists_submatrix_det_ne_zero _ hli_last
  let Fdet : MvPolynomial (Option (Fin (s + 1)) × SegreIdx n₁ n₂ n₃) ℂ :=
    (Matrix.of fun a b : Fin (s + 1) => MvPolynomial.X (some a, σ b)).det
  let V : Set X := {p : X | evalMultiProj (embAmb p).1 Fdet ≠ 0}
  have hV_open : IsOpen V :=
    ((isOpen_basic_multiProj (isMultiHomogeneous_det_factors σ)).preimage
      continuous_subtype_val).preimage hemb_cont
  have hpLastV : pLast ∈ V := by
    change evalMultiProj (embAmb pLast).1 Fdet ≠ 0
    unfold evalMultiProj Fdet
    rw [mvPoly_eval_det]
    simpa [Matrix.of_apply] using hdet_last
  have hV_sub : V ⊆ embAmb ⁻¹' abstractSecantVariety X (s + 1) := by
    intro p hpV
    refine subset_closure (hmem_open p ?_)
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hdetp : (Matrix.of fun i j : Fin (s + 1) => ((embAmb p).1.1 i).rep (σ j)).det ≠ 0 := by
      change evalMultiProj (embAmb p).1 Fdet ≠ 0 at hpV
      unfold evalMultiProj Fdet at hpV
      rw [mvPoly_eval_det] at hpV; simpa [Matrix.of_apply] using hpV
    have hvm : (Matrix.of fun i j : Fin (s + 1) => ((embAmb p).1.1 i).rep (σ j)).vecMul c = 0 := by
      ext j; have := congrFun hc (σ j)
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdetp hvm) a
  have hX_irred : IsIrreducible (Set.univ : Set X) := by
    have hX := isIrreducible_tripleSegre n₁ n₂ n₃
    refine ⟨⟨pLast, trivial⟩, fun A B hA hB ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_⟩
    rcases isOpen_induced_iff.mp hA with ⟨A', hA', rfl⟩
    rcases isOpen_induced_iff.mp hB with ⟨B', hB', rfl⟩
    obtain ⟨x, hxX, hxA, hxB⟩ := hX.2 A' B' hA' hB' ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩
    exact ⟨⟨x, hxX⟩, trivial, hxA, hxB⟩
  have hV_dense : closure V = Set.univ :=
    Set.eq_univ_of_univ_subset <| by
      by_contra hnot
      have hne_c : ((closure V)ᶜ : Set X).Nonempty := Set.nonempty_compl.mpr (fun h => hnot (h ▸ Set.Subset.rfl))
      obtain ⟨x, _, hx1, hx2⟩ := hX_irred.2 V (closure V)ᶜ hV_open isClosed_closure.isOpen_compl
        ⟨pLast, trivial, hpLastV⟩ ⟨hne_c.some, trivial, hne_c.some_mem⟩
      exact hx2 (subset_closure hx1)
  have hall_mem : ∀ p : X, embAmb p ∈ abstractSecantVariety X (s + 1) := by
    have hcl : IsClosed (embAmb ⁻¹' abstractSecantVariety X (s + 1)) :=
      isClosed_closure.preimage hemb_cont
    have hsub := closure_minimal hV_sub hcl
    rw [hV_dense] at hsub
    exact fun p => hsub trivial
  have hq : qPt ∈ secantVariety X (s + 1) :=
    subset_closure ⟨embAmb pLast, hall_mem pLast, rfl⟩
  refine ⟨hq, ?_⟩
  let qSub : secantVariety X (s + 1) := ⟨qPt, hq⟩
  let F := secantMap X (s + 1) ⁻¹' {qSub}
  let embF : X → F := fun p => ⟨⟨embAmb p, hall_mem p⟩, rfl⟩
  have hembF_cont : Continuous embF :=
    Continuous.subtype_mk (Continuous.subtype_mk hemb_cont _) _
  have hY_irred : IsIrreducible (Set.range embF) := by
    rw [← Set.image_univ]
    exact hX_irred.image embF hembF_cont.continuousOn
  have hY_closed : IsClosed (Set.range embF) := by
    have heq : Set.range embF =
        ⋂ b : Fin s, {w : F | w.1.1.1.1 b.castSucc = yPt b.castSucc} := by
      ext w
      simp only [Set.mem_range, Set.mem_iInter]
      constructor
      · rintro ⟨p, rfl⟩ b; simp [embF, embAmb]
      · intro hb
        refine ⟨⟨w.1.1.1.1 (Fin.last s), w.1.1.2 (Fin.last s)⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        refine Prod.ext (funext fun a => Fin.lastCases (by simp [embF, embAmb]) (fun b => by simpa [embF, embAmb] using (hb b).symm) a) ?_
        have hwq : secantMap X (s + 1) w.1 = qSub := w.2
        exact (congrArg Subtype.val hwq).symm
    rw [heq]
    refine isClosed_iInter fun b => (isClosed_singleton_proj _).preimage ?_
    exact (continuous_factor_multiProj (some b.castSucc)).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  -- Build two distinct points `p₀ ≠ p₁` in `X` using `0 < n₁`!
  let i₁ : Fin (n₁ + 1) := ⟨1, Nat.succ_lt_succ hn₁⟩
  let u₀ : Fin (n₁ + 1) → ℂ := fun i => if i = 0 then 1 else 0
  let u₁ : Fin (n₁ + 1) → ℂ := fun i => if i = i₁ then 1 else 0
  let v₀ : Fin (n₂ + 1) → ℂ := fun j => if j = 0 then 1 else 0
  let w₀ : Fin (n₃ + 1) → ℂ := fun k => if k = 0 then 1 else 0
  have hpt₀ : pureTensor u₀ v₀ w₀ ≠ 0 := fun h => by
    have := congrFun h (0, 0, 0); simp [pureTensor, u₀, v₀, w₀] at this
  have hpt₁' : pureTensor u₁ v₀ w₀ ≠ 0 := fun h => by
    have := congrFun h (i₁, 0, 0); simp [pureTensor, u₁, v₀, w₀] at this
  let p₀ : X := ⟨Projectivization.mk ℂ (pureTensor u₀ v₀ w₀) hpt₀,
    mk_pureTensor_mem_tripleSegre u₀ v₀ w₀ hpt₀⟩
  let p₁ : X := ⟨Projectivization.mk ℂ (pureTensor u₁ v₀ w₀) hpt₁',
    mk_pureTensor_mem_tripleSegre u₁ v₀ w₀ hpt₁'⟩
  have hp_ne : embF p₀ ≠ embF p₁ := by
    intro heq
    have hmk : Projectivization.mk ℂ (pureTensor u₀ v₀ w₀) hpt₀ =
        Projectivization.mk ℂ (pureTensor u₁ v₀ w₀) hpt₁' := by
      have := congrArg (fun w : F => w.1.1.1.1 (Fin.last s)) heq
      simpa [embF, embAmb] using this
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have h00 := congrFun hc (0, 0, 0)
    have hi1 : (0 : Fin (n₁ + 1)) ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₁] at this
    simp [pureTensor, u₀, u₁, v₀, w₀, hi1] at h00
  -- Pick the maximal irreducible subset `C ∈ irreducibleComponents F` containing `Set.range embF` via Zorn!
  obtain ⟨C, hC_mem, hY_sub⟩ :
      ∃ C ∈ irreducibleComponents F, Set.range embF ⊆ C := by
    have hex := zorn_subset_nonempty {S : Set F | IsIrreducible S ∧ Set.range embF ⊆ S}
      (fun c hc hchain hne => by
        obtain ⟨S₀, hS₀⟩ := hne
        have hne_u : (⋃₀ c).Nonempty := ⟨embF p₀, S₀, hS₀, (hc hS₀).2 ⟨p₀, rfl⟩⟩
        have hpre_u : IsPreirreducible (⋃₀ c) := by
          rintro U V hU hV ⟨x, ⟨Sx, hSx, hxS⟩, hxU⟩ ⟨y, ⟨Sy, hSy, hyS⟩, hyV⟩
          obtain ⟨Sz, hSz, hxz, hyz⟩ := hchain.directedOn Sx hSx Sy hSy
          obtain ⟨z, hz, hzU, hzV⟩ :=
            (hc hSz).1.2 U V hU hV ⟨x, hxz hxS, hxU⟩ ⟨y, hyz hyS, hyV⟩
          exact ⟨z, ⟨Sz, hSz, hz⟩, hzU, hzV⟩
        have hsub_u : Set.range embF ⊆ ⋃₀ c := (hc hS₀).2.trans (Set.subset_sUnion_of_mem hS₀)
        exact ⟨⋃₀ c, ⟨⟨hne_u, hpre_u⟩, hsub_u⟩, fun S hS => Set.subset_sUnion_of_mem hS⟩)
      (Set.range embF) ⟨hY_irred, Set.Subset.rfl⟩
    rcases hex with ⟨C, hY_sub, hC_max⟩
    exact ⟨C, ⟨hC_max.prop.1, fun T hT hCT =>
      hC_max.eq_of_subset ⟨hT, hY_sub.trans hCT⟩ hCT ▸ Set.Subset.rfl⟩, hY_sub⟩
  have hw₀_C : embF p₀ ∈ C := hY_sub ⟨p₀, rfl⟩
  refine ⟨C, hC_mem, ?_⟩
  have _ : T1Space F := by
    have _ := t1Space_multiProj (SegreIdx n₁ n₂ n₃) (s + 1)
    infer_instance
  let w₀C : C := ⟨embF p₀, hw₀_C⟩
  let w₁C : C := ⟨embF p₁, hY_sub ⟨p₁, rfl⟩⟩
  let Z₀ : TopologicalSpace.IrreducibleCloseds C :=
    ⟨{w₀C}, isIrreducible_singleton, isClosed_singleton⟩
  let Z₁ : TopologicalSpace.IrreducibleCloseds C :=
    ⟨((↑) : C → F) ⁻¹' Set.range embF,
     ⟨⟨w₀C, ⟨p₀, rfl⟩⟩, fun A B hA hB ⟨a, haY, haA⟩ ⟨b, hbY, hbB⟩ => by
       rcases isOpen_induced_iff.mp hA with ⟨A', hA', rfl⟩
       rcases isOpen_induced_iff.mp hB with ⟨B', hB', rfl⟩
       obtain ⟨x, hxY, hxA, hxB⟩ := hY_irred.2 A' B' hA' hB' ⟨a.1, haY, haA⟩ ⟨b.1, hbY, hbB⟩
       exact ⟨⟨x, hY_sub hxY⟩, hxY, hxA, hxB⟩⟩,
     hY_closed.preimage continuous_subtype_val⟩
  have hlt : Z₀ < Z₁ := by
    refine lt_of_le_of_ne (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact ⟨p₀, rfl⟩) ?_
    intro heq
    have hw₁ : w₁C ∈ Z₁.carrier := ⟨p₁, rfl⟩
    rw [← heq] at hw₁
    exact hp_ne (congrArg Subtype.val (Set.mem_singleton_iff.mp hw₁)).symm
  unfold topologicalKrullDim Order.krullDim
  refine le_iSup_of_le ⟨1, ![Z₀, Z₁], fun i => ?_⟩ (by simp)
  fin_cases i; exact hlt

/-! ### Section 4: Nakayama isolated-point criterion for Terracini-injective decompositions -/

/-- Pure commutative-algebra isolated-point lemma: if `S ⊆ (β → ℂ)` contains `0`, has prime
vanishing ideal `I`, and every coordinate `X p` lies in `I ⊔ 𝔪₀²`, then `S = {0}`. -/
lemma eq_zero_of_X_mem_vanishing_sup_sq {β : Type*} [Finite β]
    {S : Set (β → ℂ)} (h0 : (0 : β → ℂ) ∈ S)
    (hprime : (MvPolynomial.vanishingIdeal ℂ S).IsPrime)
    (hlin : ∀ p : β, (MvPolynomial.X p : MvPolynomial β ℂ) ∈
      MvPolynomial.vanishingIdeal ℂ S ⊔
        (Ideal.span (Set.range (MvPolynomial.X : β → MvPolynomial β ℂ))) ^ 2) :
    ∀ x ∈ S, x = 0 := by
  set I : Ideal (MvPolynomial β ℂ) := MvPolynomial.vanishingIdeal ℂ S
  set m₀ : Ideal (MvPolynomial β ℂ) :=
    Ideal.span (Set.range (MvPolynomial.X : β → MvPolynomial β ℂ))
  have hm₀_eq : m₀ = RingHom.ker (MvPolynomial.eval (0 : β → ℂ)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨p, rfl⟩
      simp [RingHom.mem_ker]
    · intro f hf
      rw [RingHom.mem_ker] at hf
      rw [MvPolynomial.as_sum f]
      refine Ideal.sum_mem _ fun d hd => ?_
      by_cases hd0 : d = 0
      · subst hd0
        have hcf : MvPolynomial.coeff 0 f = 0 := by
          rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]; exact hf
        simp [hcf]
      · obtain ⟨p, hp⟩ : ∃ p : β, d p ≠ 0 := by
          by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
        obtain ⟨k, hk⟩ : ∃ k, d p = k + 1 := Nat.exists_eq_succ_of_ne_zero hp
        classical
        have hfac : (MvPolynomial.monomial d (MvPolynomial.coeff d f)) =
            MvPolynomial.X p * MvPolynomial.monomial (d - Finsupp.single p 1)
              (MvPolynomial.coeff d f) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d f)) (Finsupp.ext fun q => ?_)
          by_cases hqp : q = p
          · subst hqp; simp; omega
          · simp [Finsupp.single_eq_of_ne hqp]
        rw [hfac]
        exact Ideal.mul_mem_right _ m₀ (Ideal.subset_span ⟨p, rfl⟩)
  have hI_le : I ≤ m₀ := by
    rw [hm₀_eq]
    intro f hf
    exact hf 0 h0
  let R := MvPolynomial β ℂ ⧸ I
  have _ : IsDomain R := (Ideal.Quotient.isDomain_iff_prime I).mpr hprime
  have _ : IsNoetherianRing R := Ideal.Quotient.isNoetherianRing I
  let mk : MvPolynomial β ℂ →+* R := Ideal.Quotient.mk I
  let m : Ideal R := Ideal.map mk m₀
  have hm_ne_top : m ≠ ⊤ := by
    have hev_surj : Function.Surjective (MvPolynomial.eval (0 : β → ℂ)) :=
      fun c => ⟨MvPolynomial.C c, by simp⟩
    have hm₀_max : m₀.IsMaximal := by
      rw [hm₀_eq]
      exact RingHom.ker_isMaximal_of_surjective _ hev_surj
    intro htop
    have h1 : (1 : R) ∈ m := htop ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at h1
    rcases h1 with ⟨f, hf, hmk⟩
    have hsub : 1 - f ∈ I := Ideal.Quotient.eq.mp (by rw [map_one]; exact hmk.symm)
    have h1m : (1 : MvPolynomial β ℂ) ∈ m₀ := by
      have := m₀.add_mem hf (hI_le hsub)
      simpa using this
    exact hm₀_max.ne_top (Ideal.eq_top_of_isUnit_mem m₀ h1m isUnit_one)
  have hm_prime : m.IsPrime := by
    refine ⟨hm_ne_top, fun {a b} hab => ?_⟩
    rcases Ideal.Quotient.mk_surjective a with ⟨fa, rfl⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨fb, rfl⟩
    have hmem : fa * fb ∈ m₀ := by
      rw [← map_mul, Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at hab
      rcases hab with ⟨g, hg, hgk⟩
      have hdiff : fa * fb - g ∈ I := Ideal.Quotient.eq.mp hgk.symm
      have := m₀.add_mem hg (hI_le hdiff)
      simpa using this
    rw [hm₀_eq, RingHom.mem_ker, map_mul, mul_eq_zero] at hmem
    exact hmem.imp (fun h => Ideal.mem_map_of_mem mk (hm₀_eq.symm ▸ h))
      (fun h => Ideal.mem_map_of_mem mk (hm₀_eq.symm ▸ h))
  have hm_le_sq : m ≤ m ^ 2 := by
    have hm₀_le : m₀ ≤ I ⊔ m₀ ^ 2 := by
      rw [Ideal.span_le]; rintro _ ⟨p, rfl⟩; exact hlin p
    calc m = Ideal.map mk m₀ := rfl
      _ ≤ Ideal.map mk (I ⊔ m₀ ^ 2) := Ideal.map_mono hm₀_le
      _ = Ideal.map mk I ⊔ Ideal.map mk (m₀ ^ 2) := Ideal.map_sup mk I (m₀ ^ 2)
      _ = Ideal.map mk (m₀ ^ 2) := by
          have h0I : Ideal.map mk I = ⊥ := by
            rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
          rw [h0I, bot_sup_eq]
      _ = m ^ 2 := Ideal.map_pow mk m₀ 2
  have _ : m.IsPrime := hm_prime
  let A := Localization.AtPrime m
  let φ : R →+* A := algebraMap R A
  let N : Ideal A := Ideal.map φ m
  have hN_fg : (N : Submodule A A).FG := by
    classical
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian m : m.FG)
    refine ⟨s.image φ, ?_⟩
    change Ideal.span (↑(s.image φ) : Set A) = Ideal.map φ m
    rw [Finset.coe_image, ← Ideal.map_span]
    exact congrArg (Ideal.map φ) hs
  have hN_smul : (N : Submodule A A) ≤ N • (N : Submodule A A) := by
    rw [smul_eq_mul, ← pow_two, ← Ideal.map_pow]
    exact Ideal.map_mono hm_le_sq
  have hmax : N ≤ IsLocalRing.maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    by_contra hnot
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff A m r).mp
      (IsLocalRing.notMem_maximalIdeal.mp hnot)) hr
  have hN_bot : N = ⊥ := by
    -- Explicit determinant-trick Nakayama proof on finite generators `s` of `m` (zero instance diamond!):
    classical
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian m : m.FG)
    let g : s → A := fun x => φ x.1
    have hmem_span : ∀ i : s, g i ∈ N • (N : Submodule A A) := fun i =>
      hN_smul (Ideal.mem_map_of_mem φ (by rw [← hs]; exact Submodule.subset_span i.2))
    have hcoeff : ∀ i : s, ∃ c : s → A, (∀ j, c j ∈ N) ∧ g i = ∑ j : s, c j * g j := by
      intro i
      have hi : g i ∈ N * N := by simpa only [smul_eq_mul] using hmem_span i
      have hN_sp : N = Ideal.span (Set.range g) := by
        have hr : Set.range g = φ '' (↑s : Set R) := by
          ext y; simp [g]
        rw [hr, ← Ideal.map_span]; exact (congrArg (Ideal.map φ) hs).symm
      rw [hN_sp] at hi
      have hsub : ∀ z ∈ Ideal.span (Set.range g) * Ideal.span (Set.range g),
          ∃ c : s → A, (∀ j, c j ∈ N) ∧ z = ∑ j : s, c j * g j := by
        intro z hz
        rw [← hN_sp] at hz
        refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y hx hy => ?_)
        · rw [hN_sp, Ideal.mem_span_range_iff_exists_fun] at hb
          rcases hb with ⟨d, rfl⟩
          refine ⟨fun j => a * d j, fun j => N.mul_mem_right (d j) ha, ?_⟩
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
        · rcases hx with ⟨cx, hcx, rfl⟩; rcases hy with ⟨cy, hcy, rfl⟩
          exact ⟨fun j => cx j + cy j, fun j => N.add_mem (hcx j) (hcy j),
            by simp [add_mul, Finset.sum_add_distrib]⟩
      exact hsub (g i) hi
    choose cMat hcN hcg using hcoeff
    let M : Matrix s s A := 1 - Matrix.of cMat
    have hmul0 : M.mulVec g = 0 := by
      ext i
      have hadd_eq : M.mulVec g i + ∑ j : s, cMat i j * g j = g i := by
        calc M.mulVec g i + ∑ j : s, cMat i j * g j
            = ∑ j : s, (M i j * g j + cMat i j * g j) := Finset.sum_add_distrib.symm
          _ = ∑ j : s, if i = j then g j else 0 := Finset.sum_congr rfl fun j _ => by
              have hMj : M i j + cMat i j = (1 : Matrix s s A) i j := by
                change (1 : Matrix s s A) i j - cMat i j + cMat i j = _; ring
              calc M i j * g j + cMat i j * g j = (M i j + cMat i j) * g j := (add_mul _ _ _).symm
                _ = (1 : Matrix s s A) i j * g j := by rw [hMj]
                _ = if i = j then g j else 0 := by
                  by_cases hij : i = j
                  · subst hij; rw [if_pos rfl, Matrix.one_apply_eq]; exact one_mul (g i)
                  · rw [if_neg hij, Matrix.one_apply_ne hij]; exact zero_mul (g j)
          _ = g i := by simp
      calc M.mulVec g i
          = (M.mulVec g i + ∑ j : s, cMat i j * g j) - ∑ j : s, cMat i j * g j := by ring
        _ = g i - g i := by rw [hadd_eq, ← hcg i]
        _ = 0 := by ring
    have hadj0 := congrArg M.adjugate.mulVec hmul0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at hadj0
    -- Direct Leibniz check `M.det - 1 ∈ maximalIdeal A`, so `IsUnit M.det`!
    let mA : Ideal A := IsLocalRing.maximalIdeal A
    have hneg_mA : ∀ {x : A}, x ∈ mA → -x ∈ mA := fun {x} hx => by
      convert mA.mul_mem_left (-1 : A) hx using 1; ring
    have hdet_sub : M.det - 1 ∈ mA := by
      rw [Matrix.det_apply', ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm s))]
      have hdiag : ∀ t : Finset s, (∏ i ∈ t, M i i) - 1 ∈ mA := by
        intro t
        refine Finset.induction_on t (by simp) fun a t ha ih => ?_
        rw [Finset.prod_insert ha]
        have hM : M a a = 1 - cMat a a := by simp [M]
        have hrew : (1 - cMat a a) * (∏ i ∈ t, M i i) - 1 =
            ((∏ i ∈ t, M i i) - 1) + -((∏ i ∈ t, M i i) * cMat a a) := by ring
        rw [hM, hrew]
        exact mA.add_mem ih (hneg_mA (mA.mul_mem_left _ (hmax (hcN a a))))
      have hoff : ∀ π ∈ Finset.univ.erase (1 : Equiv.Perm s),
          ((Equiv.Perm.sign π : ℤ) : A) * (∏ i : s, M (π i) i) ∈ mA := by
        intro π hπ
        have hne : π ≠ 1 := Finset.ne_of_mem_erase hπ
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : s, π i₀ ≠ i₀ := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
        rw [← Finset.mul_prod_erase Finset.univ (fun i => M (π i) i) (Finset.mem_univ i₀)]
        have hMi : M (π i₀) i₀ = -cMat (π i₀) i₀ := by simp [M, hi₀]
        rw [hMi]
        have hmul := mA.mul_mem_left (((Equiv.Perm.sign π : ℤ) : A) *
          ∏ i ∈ Finset.univ.erase i₀, M (π i) i) (hneg_mA (hmax (hcN (π i₀) i₀)))
        convert hmul using 1; ring
      have h1 : (((Equiv.Perm.sign (1 : Equiv.Perm s) : ℤ) : A) * ∏ i : s, M i i) +
            (∑ π ∈ Finset.univ.erase 1, ((Equiv.Perm.sign π : ℤ) : A) * ∏ i : s, M (π i) i) - 1 =
          ((∏ i : s, M i i) - 1) +
            ∑ π ∈ Finset.univ.erase 1, ((Equiv.Perm.sign π : ℤ) : A) * ∏ i : s, M (π i) i := by
        simp; ring
      change _ = _ at h1; simp only [Equiv.Perm.coe_one, id_eq]
      rw [h1]
      exact mA.add_mem (hdiag Finset.univ) (Ideal.sum_mem mA hoff)
    have hdet_unit : IsUnit M.det := by
      apply IsLocalRing.notMem_maximalIdeal.mp
      intro hmem
      have h1 : (1 : A) ∈ mA := by
        convert mA.add_mem hmem (hneg_mA hdet_sub) using 1; ring
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem mA h1 isUnit_one)
    rcases hdet_unit with ⟨u, hu⟩
    have hg0 : ∀ i : s, g i = 0 := by
      intro i
      have hi : M.det * g i = 0 := by
        simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using congrFun hadj0 i
      rw [← hu] at hi
      have := congrArg (fun z => (↑u⁻¹ : A) * z) hi
      simpa [← mul_assoc] using this
    have hsp0 : Ideal.span (↑(s.image φ) : Set A) = ⊥ := by
      rw [Ideal.span_eq_bot]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxs, rfl⟩
      exact hg0 ⟨x, hxs⟩
    have hNeq : Ideal.span (↑(s.image φ) : Set A) = N := by
      rw [Finset.coe_image, ← Ideal.map_span]; exact congrArg (Ideal.map φ) hs
    rw [← hNeq, hsp0]
  have hinj : Function.Injective φ :=
    IsLocalization.injective A m.primeCompl_le_nonZeroDivisors
  have hX_mem : ∀ p : β, MvPolynomial.X p ∈ I := by
    intro p
    have hm_p : mk (MvPolynomial.X p) ∈ m :=
      Ideal.mem_map_of_mem mk (Ideal.subset_span ⟨p, rfl⟩)
    have hφ0 : φ (mk (MvPolynomial.X p)) = 0 := by
      have : φ (mk (MvPolynomial.X p)) ∈ N := Ideal.mem_map_of_mem φ hm_p
      rwa [hN_bot, Ideal.mem_bot] at this
    have hmk0 : mk (MvPolynomial.X p) = 0 := hinj (by rwa [map_zero])
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  intro x hx
  ext p
  simpa using hX_mem p x hx

/-- Parameter index for the affine Terracini tangent chart of `r` points on `tripleSegre n₁ n₂ n₃`. -/
abbrev TerrParam (n₁ n₂ n₃ r : ℕ) : Type :=
  Fin r × (Fin (n₁ + 1) ⊕ Fin n₂ ⊕ Fin n₃)

/-- Explicit Terracini basis vectors at `(u, v, w)` (normalized with `v a 0 = 1`, `w a 0 = 1`). -/
noncomputable def terrBasis {n₁ n₂ n₃ r : ℕ}
    (u : Fin r → Fin (n₁ + 1) → ℂ) (v : Fin r → Fin (n₂ + 1) → ℂ)
    (w : Fin r → Fin (n₃ + 1) → ℂ) :
    TerrParam n₁ n₂ n₃ r → SegreIdx n₁ n₂ n₃ → ℂ
  | (a, Sum.inl i) =>
      pureTensor (fun i' => if i' = i then 1 else 0) (v a) (w a)
  | (a, Sum.inr (Sum.inl j)) =>
      pureTensor (u a) (fun j' => if j' = j.succ then 1 else 0) (w a)
  | (a, Sum.inr (Sum.inr k)) =>
      pureTensor (u a) (v a) (fun k' => if k' = k.succ then 1 else 0)

lemma pureTensor_eq_sum_terrBasis {n₁ n₂ n₃ r : ℕ}
    (u : Fin r → Fin (n₁ + 1) → ℂ) (v : Fin r → Fin (n₂ + 1) → ℂ)
    (w : Fin r → Fin (n₃ + 1) → ℂ) (a : Fin r) :
    pureTensor (u a) (v a) (w a) =
      ∑ i : Fin (n₁ + 1), u a i • terrBasis u v w (a, Sum.inl i) := by
  ext ⟨i, j, k⟩
  simp [pureTensor, terrBasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma linIndep_pureTensor_of_terrBasis {n₁ n₂ n₃ r : ℕ}
    {u : Fin r → Fin (n₁ + 1) → ℂ} {v : Fin r → Fin (n₂ + 1) → ℂ}
    {w : Fin r → Fin (n₃ + 1) → ℂ}
    (hu : ∀ a, u a 0 ≠ 0)
    (hterr : LinearIndependent ℂ (terrBasis u v w)) :
    LinearIndependent ℂ (fun a : Fin r => pureTensor (u a) (v a) (w a)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  let coeff : TerrParam n₁ n₂ n₃ r → ℂ
    | (b, Sum.inl i) => c b * u b i
    | (_, Sum.inr _) => 0
  have hsum : ∑ p : TerrParam n₁ n₂ n₃ r, coeff p • terrBasis u v w p = 0 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ b : Fin r, (∑ q : Fin (n₁ + 1) ⊕ Fin n₂ ⊕ Fin n₃,
          coeff (b, q) • terrBasis u v w (b, q)) =
        c b • pureTensor (u b) (v b) (w b) := by
      intro b
      simp [Fintype.sum_sum_type, coeff, pureTensor_eq_sum_terrBasis u v w b,
        Finset.smul_sum, smul_smul]
    simpa [h1] using hc
  have h0 : c a * u a 0 = 0 :=
    Fintype.linearIndependent_iff.mp hterr coeff hsum (a, Sum.inl 0)
  exact (mul_eq_zero.mp h0).resolve_right (hu a)

/-- Clearing denominators of any polynomial `P` in rational multi-homogeneous entries `num / den`
produces a multi-homogeneous polynomial of multidegree `P.totalDegree • d`. -/
noncomputable def homogenizeMulti {ι β : Type*} [Fintype ι] [Fintype β] {r : ℕ}
    (num : β → MvPolynomial (Option (Fin r) × ι) ℂ)
    (den : MvPolynomial (Option (Fin r) × ι) ℂ)
    (P : MvPolynomial β ℂ) : MvPolynomial (Option (Fin r) × ι) ℂ :=
  ∑ m ∈ P.support,
    MvPolynomial.C (MvPolynomial.coeff m P) *
      (∏ p : β, num p ^ m p) * den ^ (P.totalDegree - ∑ p : β, m p)

lemma isMultiHomogeneous_homogenizeMulti {ι β : Type*} [Fintype ι] [Fintype β] {r : ℕ}
    {num : β → MvPolynomial (Option (Fin r) × ι) ℂ}
    {den : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ}
    (hnum : ∀ p, IsMultiHomogeneous (num p) d) (hden : IsMultiHomogeneous den d)
    (P : MvPolynomial β ℂ) :
    IsMultiHomogeneous (homogenizeMulti num den P) (P.totalDegree • d) := by
  refine isMultiHomogeneous_sum _ _ _ fun m hm => ?_
  have hle : (∑ p : β, m p) ≤ P.totalDegree := by
    have := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum] at this
    have hsub : (∑ p ∈ m.support, m p) = ∑ p : β, m p :=
      Finset.sum_subset (Finset.subset_univ _) fun p _ hp => Finsupp.notMem_support_iff.mp hp
    omega
  have hp1 : IsMultiHomogeneous (∏ p : β, num p ^ m p) (∑ p : β, m p • d) :=
    isMultiHomogeneous_prod _ _ _ fun p _ => isMultiHomogeneous_pow (hnum p) (m p)
  have hp2 : IsMultiHomogeneous (den ^ (P.totalDegree - ∑ p : β, m p))
      ((P.totalDegree - ∑ p : β, m p) • d) :=
    isMultiHomogeneous_pow hden _
  have hcm : IsMultiHomogeneous
      (MvPolynomial.C (MvPolynomial.coeff m P) * (∏ p : β, num p ^ m p) *
        den ^ (P.totalDegree - ∑ p : β, m p))
      (0 + (∑ p : β, m p • d) + (P.totalDegree - ∑ p : β, m p) • d) :=
    isMultiHomogeneous_mul (isMultiHomogeneous_mul (isMultiHomogeneous_C _) hp1) hp2
  have hdeg : (0 + (∑ p : β, m p • d) + (P.totalDegree - ∑ p : β, m p) • d) =
      P.totalDegree • d := by
    ext a
    simp only [Pi.add_apply, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul, ← add_mul, Nat.add_sub_of_le hle]
  rwa [hdeg] at hcm

lemma eval_homogenizeMulti {ι β : Type*} [Fintype ι] [Fintype β] {r : ℕ}
    (num : β → MvPolynomial (Option (Fin r) × ι) ℂ)
    (den : MvPolynomial (Option (Fin r) × ι) ℂ)
    (P : MvPolynomial β ℂ) (x : Option (Fin r) × ι → ℂ)
    (hden : MvPolynomial.eval x den ≠ 0) :
    MvPolynomial.eval x (homogenizeMulti num den P) =
      (MvPolynomial.eval x den) ^ P.totalDegree *
        MvPolynomial.eval (fun p => MvPolynomial.eval x (num p) * (MvPolynomial.eval x den)⁻¹) P := by
  unfold homogenizeMulti
  rw [map_sum, MvPolynomial.eval_eq'
    (fun p => MvPolynomial.eval x (num p) * (MvPolynomial.eval x den)⁻¹) P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : (∑ p : β, m p) ≤ P.totalDegree := by
    have := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum] at this
    have hsub : (∑ p ∈ m.support, m p) = ∑ p : β, m p :=
      Finset.sum_subset (Finset.subset_univ _) fun p _ hp => Finsupp.notMem_support_iff.mp hp
    omega
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  set D := MvPolynomial.eval x den
  set K := ∑ p : β, m p
  have hD : D ^ P.totalDegree * (D⁻¹ ^ K) = D ^ (P.totalDegree - K) := by
    have hsplit : D ^ P.totalDegree = D ^ (P.totalDegree - K) * D ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hden, one_pow, mul_one]
  calc MvPolynomial.coeff m P * (∏ p : β, MvPolynomial.eval x (num p) ^ m p) *
        D ^ (P.totalDegree - K)
      = MvPolynomial.coeff m P * (∏ p : β, MvPolynomial.eval x (num p) ^ m p) *
          (D ^ P.totalDegree * D⁻¹ ^ K) := by rw [hD]
    _ = _ := by ring

/-- **Theorem (Terracini–Nakayama Isolated Fiber Component)**: if `T = ∑_{a=0}^{r-1} u_a ⊗ v_a ⊗ w_a`
has `u_a 0 ≠ 0`, `v_a 0 = w_a 0 = 1`, and `terrBasis u v w` is `ℂ`-linearly independent, then
`z₀ = (([u_0 ⊗ v_0 ⊗ w_0], …, [u_{r-1} ⊗ v_{r-1} ⊗ w_{r-1}]), [T])` is both an open singleton
(isolated point) and an irreducible component of `secantMap X r ⁻¹' {[T]}`! -/
theorem isolated_component_of_terrBasis {n₁ n₂ n₃ r : ℕ} (hr : 0 < r)
    (u : Fin r → Fin (n₁ + 1) → ℂ) (v : Fin r → Fin (n₂ + 1) → ℂ)
    (w : Fin r → Fin (n₃ + 1) → ℂ)
    (hu0 : ∀ a, u a 0 ≠ 0) (hv0 : ∀ a, v a 0 = 1) (hw0 : ∀ a, w a 0 = 1)
    (hterr : LinearIndependent ℂ (terrBasis u v w)) :
    letI := projZariskiTopology (SegreIdx n₁ n₂ n₃)
    letI := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
    let xVec : Fin r → SegreIdx n₁ n₂ n₃ → ℂ := fun a => pureTensor (u a) (v a) (w a)
    let T : SegreIdx n₁ n₂ n₃ → ℂ := ∑ a : Fin r, xVec a
    ∃ (hx_ne : ∀ a, xVec a ≠ 0) (hT_ne : T ≠ 0),
      let zRaw : (Fin r → ProjSpace (SegreIdx n₁ n₂ n₃)) × ProjSpace (SegreIdx n₁ n₂ n₃) :=
        (fun a => Projectivization.mk ℂ (xVec a) (hx_ne a), Projectivization.mk ℂ T hT_ne)
      ∃ (hzAmb : zRaw ∈ IncidenceAmbient (tripleSegre n₁ n₂ n₃) r)
        (hzOpen : (⟨zRaw, hzAmb⟩ : IncidenceAmbient (tripleSegre n₁ n₂ n₃) r) ∈
          openSecantIncidence (tripleSegre n₁ n₂ n₃) r),
        let zS : abstractSecantVariety (tripleSegre n₁ n₂ n₃) r :=
          ⟨⟨zRaw, hzAmb⟩, subset_closure hzOpen⟩
        let F := secantMap (tripleSegre n₁ n₂ n₃) r ⁻¹' {secantMap (tripleSegre n₁ n₂ n₃) r zS}
        ({(⟨zS, rfl⟩ : F)} : Set F) ∈ irreducibleComponents F ∧
          IsOpen ({(⟨zS, rfl⟩ : F)} : Set F) := by
  classical
  let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
  let _ := multiProjZariskiTopology (SegreIdx n₁ n₂ n₃) r
  let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
  let X := tripleSegre n₁ n₂ n₃
  let xVec : Fin r → SegreIdx n₁ n₂ n₃ → ℂ := fun a => pureTensor (u a) (v a) (w a)
  let T : SegreIdx n₁ n₂ n₃ → ℂ := ∑ a : Fin r, xVec a
  have hx_li : LinearIndependent ℂ xVec := linIndep_pureTensor_of_terrBasis hu0 hterr
  have hx_ne : ∀ a, xVec a ≠ 0 := fun a => hx_li.ne_zero a
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 := Fintype.linearIndependent_iff.mp hx_li (fun _ => (1 : ℂ)) (by simpa [T] using h0)
      ⟨0, hr⟩
    exact one_ne_zero h1
  refine ⟨hx_ne, hT_ne, ?_⟩
  let zRaw : (Fin r → ProjSpace (SegreIdx n₁ n₂ n₃)) × ProjSpace (SegreIdx n₁ n₂ n₃) :=
    (fun a => Projectivization.mk ℂ (xVec a) (hx_ne a), Projectivization.mk ℂ T hT_ne)
  have hzAmb : zRaw ∈ IncidenceAmbient X r :=
    fun a => mk_pureTensor_mem_tripleSegre (u a) (v a) (w a) (hx_ne a)
  have hcx : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ xVec a = s • (zRaw.1 a).rep := fun a => proj_mk_rep_scale (hx_ne a)
  choose sx hsx_ne hsx using hcx
  obtain ⟨sq, hsq_ne, hsq⟩ := proj_mk_rep_scale hT_ne
  have hzOpen : (⟨zRaw, hzAmb⟩ : IncidenceAmbient X r) ∈ openSecantIncidence X r := by
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc a
      have : ∑ b : Fin r, (c b * (sx b)⁻¹) • xVec b = 0 := by
        have h1 : ∀ b, (c b * (sx b)⁻¹) • xVec b = c b • (zRaw.1 b).rep := by
          intro b; rw [hsx b, smul_smul]; congr 1; field_simp [hsx_ne b]
        simpa [h1] using hc
      exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hx_li _ this a)).resolve_right
        (inv_ne_zero (hsx_ne a))
    · have hrep : zRaw.2.rep = ∑ a : Fin r, (sq⁻¹ * sx a) • (zRaw.1 a).rep := by
        ext idx
        have hqi : T idx = sq * zRaw.2.rep idx := congrFun hsq idx
        simp only [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hqi ⊢
        calc zRaw.2.rep idx = sq⁻¹ * (sq * zRaw.2.rep idx) := by field_simp [hsq_ne]
          _ = sq⁻¹ * ∑ a : Fin r, sx a * (zRaw.1 a).rep idx := by
              rw [← hqi]; congr 1; refine Finset.sum_congr rfl fun a _ => congrFun (hsx a) idx
          _ = _ := by simp [Finset.mul_sum, mul_assoc]
      rw [hrep]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨hzAmb, hzOpen, ?_⟩
  let zS : abstractSecantVariety X r := ⟨⟨zRaw, hzAmb⟩, subset_closure hzOpen⟩
  let F := secantMap X r ⁻¹' {secantMap X r zS}
  let zF : F := ⟨zS, rfl⟩
  have _ : TopologicalSpace.NoetherianSpace ((Fin r → ProjSpace (SegreIdx n₁ n₂ n₃)) ×
      ProjSpace (SegreIdx n₁ n₂ n₃)) := noetherianSpace_multiProj _ r
  have _ : TopologicalSpace.NoetherianSpace F := inferInstance
  have _ : T1Space ((Fin r → ProjSpace (SegreIdx n₁ n₂ n₃)) × ProjSpace (SegreIdx n₁ n₂ n₃)) :=
    t1Space_multiProj _ r
  have _ : T1Space F := inferInstance
  -- Pick `r × r` invertible minor `σ` of `xVec` and build rational affine chart `θ` on `Ω ⊆ F`!
  obtain ⟨σ, hdet_σ⟩ := exists_submatrix_det_ne_zero xVec hx_li
  let β := TerrParam n₁ n₂ n₃ r
  let z000 : SegreIdx n₁ n₂ n₃ := (0, 0, 0)
  -- Multi-homogeneous polynomials in `Option (Fin r) × SegreIdx`:
  -- `Mpoly a b = X (some a, σ b)`, `den = (∏ a, X (some a, 0)) * det Mpoly`
  -- Note `Mpoly` has multideg `some a ↦ 1`, so `det Mpoly` has multideg `(some _ ↦ 1, none ↦ 0)`,
  -- and `den` has multideg `d_den = (some _ ↦ 2, none ↦ 0)`!!
  let Mpoly : Matrix (Fin r) (Fin r) (MvPolynomial (Option (Fin r) × SegreIdx n₁ n₂ n₃) ℂ) :=
    Matrix.of fun a b => MvPolynomial.X (some a, σ b)
  let detPoly := Mpoly.det
  let prodZ0 : MvPolynomial (Option (Fin r) × SegreIdx n₁ n₂ n₃) ℂ :=
    ∏ a : Fin r, MvPolynomial.X (some a, z000)
  let denPoly := prodZ0 * detPoly
  let d1 : Option (Fin r) → ℕ := fun x => Option.casesOn x 0 (fun _ => 1)
  have hdet_mh : IsMultiHomogeneous detPoly d1 := isMultiHomogeneous_det_factors σ
  have hprod_mh : IsMultiHomogeneous prodZ0 d1 := by
    have hp := isMultiHomogeneous_prod Finset.univ
      (fun a : Fin r => (MvPolynomial.X (some a, z000) : MvPolynomial _ ℂ))
      (fun a x => if x = some a then 1 else 0) (fun a _ => isMultiHomogeneous_X (some a) z000)
    have hd : (∑ a : Fin r, fun x : Option (Fin r) => if x = some a then (1 : ℕ) else 0) = d1 := by
      ext (none | a) <;> simp [d1]
    rwa [hd] at hp
  have hden_mh : IsMultiHomogeneous denPoly (d1 + d1) := isMultiHomogeneous_mul hprod_mh hdet_mh
  -- For `c'_raw a := (vecMul T_σ (adjugate Mpoly)) a = ∑ b, T (σ b) * adjugate Mpoly b a`:
  -- `adjugate Mpoly b a` is cofactor of `(a, b)`, so multideg is `d1 - single (some a) 1`!!
  -- Multiplying by `X (some a, (i, 0, 0))` restores multideg `d1`, and multiplying by `prodZ0` gives `d1 + d1`!!
  let cAdj : Fin r → MvPolynomial (Option (Fin r) × SegreIdx n₁ n₂ n₃) ℂ := fun a =>
    ∑ b : Fin r, MvPolynomial.C (T (σ b)) * Mpoly.adjugate b a
  have hadj_mh : ∀ a b : Fin r, IsMultiHomogeneous (Mpoly.adjugate b a)
      (fun x => if x = some a then 0 else d1 x) := by
    intro a b
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine isMultiHomogeneous_sum _ _ _ fun π _ => ?_
    have hp := isMultiHomogeneous_prod Finset.univ
      (fun j : Fin r => Mpoly.updateRow a (Pi.single b 1) (π j) j)
      (fun j x => if π j = a then 0 else if x = some (π j) then 1 else 0)
      (fun j _ => by
        by_cases hja : π j = a
        · rw [hja]; simp only [Matrix.updateRow_self, Pi.single_apply, if_true]
          split_ifs
          · exact isMultiHomogeneous_one
          · intro m hm; simp at hm
        · simp only [Matrix.updateRow_ne hja, hja, if_false, Mpoly, Matrix.of_apply]
          exact isMultiHomogeneous_X (some (π j)) (σ j))
    have hd : (∑ j : Fin r, fun x : Option (Fin r) =>
          if π j = a then 0 else if x = some (π j) then (1 : ℕ) else 0) =
        (fun x => if x = some a then 0 else d1 x) := by
      ext (none | c)
      · simp [d1]
      · simp only [Finset.sum_apply, Option.some.injEq, d1]
        by_cases hca : c = a
        · subst hca; rw [if_pos rfl]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases h : π j = c
          · simp [h]
          · simp [h, Ne.symm h]
        · rw [if_neg hca, Finset.sum_eq_single (π.symm c)]
          · simp [hca]
          · intro j _ hj
            by_cases h1 : π j = a
            · simp [h1]
            · have h2 : c ≠ π j := fun h => hj (by rw [h, π.symm_apply_apply])
              simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [hd] at hp
    have hmul : (((Equiv.Perm.sign π : ℤ) : MvPolynomial _ ℂ) *
        ∏ j : Fin r, Mpoly.updateRow a (Pi.single b 1) (π j) j) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) •
          ∏ j : Fin r, Mpoly.updateRow a (Pi.single b 1) (π j) j := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast]
    simpa only [hmul] using isMultiHomogeneous_smul _ hp
  have hcAdj_mh : ∀ a : Fin r,
      IsMultiHomogeneous (cAdj a) (fun x => if x = some a then 0 else d1 x) := by
    intro a
    refine isMultiHomogeneous_sum _ _ _ fun b _ => ?_
    simpa [zero_add] using isMultiHomogeneous_mul (isMultiHomogeneous_C _) (hadj_mh a b)
  let prodZ0Except : Fin r → MvPolynomial (Option (Fin r) × SegreIdx n₁ n₂ n₃) ℂ := fun a =>
    ∏ b ∈ Finset.univ.erase a, MvPolynomial.X (some b, z000)
  have hprodEx_mh : ∀ a : Fin r,
      IsMultiHomogeneous (prodZ0Except a) (fun x => if x = some a then 0 else d1 x) := by
    intro a
    have hp := isMultiHomogeneous_prod (Finset.univ.erase a)
      (fun b : Fin r => (MvPolynomial.X (some b, z000) : MvPolynomial _ ℂ))
      (fun b x => if x = some b then 1 else 0) (fun b _ => isMultiHomogeneous_X (some b) z000)
    have hd : (∑ b ∈ Finset.univ.erase a, fun x : Option (Fin r) =>
          if x = some b then (1 : ℕ) else 0) =
        (fun x => if x = some a then 0 else d1 x) := by
      ext (none | c)
      · simp [d1]
      · simp only [Finset.sum_apply, Option.some.injEq, d1]
        by_cases hca : c = a
        · subst hca; simp
        · rw [if_neg hca, Finset.sum_eq_single c]
          · simp
          · intro b _ hbc; exact if_neg (Ne.symm hbc)
          · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩) hc
    rwa [hd] at hp
  have hadd_da : ∀ a : Fin r,
      ((fun x : Option (Fin r) => if x = some a then 1 else 0) +
        (fun x => if x = some a then 0 else d1 x)) = d1 := by
    intro a; ext (none | c)
    · simp [d1]
    · dsimp [d1]; split_ifs <;> omega
  let numPoly : β → MvPolynomial (Option (Fin r) × SegreIdx n₁ n₂ n₃) ℂ
    | (a, Sum.inl i) =>
        prodZ0 * (MvPolynomial.X (some a, (i, 0, 0)) * cAdj a) -
          MvPolynomial.C (u a i) * denPoly
    | (a, Sum.inr (Sum.inl j)) =>
        (MvPolynomial.X (some a, (0, j.succ, 0)) * prodZ0Except a) * detPoly -
          MvPolynomial.C (v a j.succ) * denPoly
    | (a, Sum.inr (Sum.inr k)) =>
        (MvPolynomial.X (some a, (0, 0, k.succ)) * prodZ0Except a) * detPoly -
          MvPolynomial.C (w a k.succ) * denPoly
  have hnum_mh : ∀ p : β, IsMultiHomogeneous (numPoly p) (d1 + d1) := by
    rintro ⟨a, i | j | k⟩
    · refine isMultiHomogeneous_sub ?_
        (by simpa [zero_add] using isMultiHomogeneous_mul (isMultiHomogeneous_C _) hden_mh)
      have h1 := isMultiHomogeneous_mul (isMultiHomogeneous_X (some a) (i, 0, 0)) (hcAdj_mh a)
      rw [hadd_da a] at h1
      exact isMultiHomogeneous_mul hprod_mh h1
    · refine isMultiHomogeneous_sub ?_
        (by simpa [zero_add] using isMultiHomogeneous_mul (isMultiHomogeneous_C _) hden_mh)
      have h1 := isMultiHomogeneous_mul (isMultiHomogeneous_X (some a) (0, j.succ, 0)) (hprodEx_mh a)
      rw [hadd_da a] at h1
      exact isMultiHomogeneous_mul h1 hdet_mh
    · refine isMultiHomogeneous_sub ?_
        (by simpa [zero_add] using isMultiHomogeneous_mul (isMultiHomogeneous_C _) hden_mh)
      have h1 := isMultiHomogeneous_mul (isMultiHomogeneous_X (some a) (0, 0, k.succ)) (hprodEx_mh a)
      rw [hadd_da a] at h1
      exact isMultiHomogeneous_mul h1 hdet_mh
  let Ω : Set F := {z : F | evalMultiProj z.1.1.1 denPoly ≠ 0}
  have hΩ_open : IsOpen Ω :=
    (isOpen_basic_multiProj hden_mh).preimage
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hxVec_000 : ∀ a, xVec a z000 = u a 0 := by
    intro a; simp [xVec, z000, pureTensor, hv0 a, hw0 a]
  have hzRaw_000 : ∀ a, (zRaw.1 a).rep z000 ≠ 0 := by
    intro a h0
    have := congrFun (hsx a) z000
    rw [hxVec_000 a, Pi.smul_apply, h0, smul_zero] at this
    exact hu0 a this
  have hzF_Ω : zF ∈ Ω := by
    change evalMultiProj zRaw denPoly ≠ 0
    unfold evalMultiProj denPoly
    rw [map_mul]
    refine mul_ne_zero ?_ ?_
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => by simpa using hzRaw_000 a
    · unfold detPoly; rw [mvPoly_eval_det]
      have hmat : (Matrix.of fun a b : Fin r => (zRaw.1 a).rep (σ b)) =
          Matrix.diagonal (fun a => (sx a)⁻¹) * Matrix.of fun a b => xVec a (σ b) := by
        ext a b; simp [Matrix.diagonal_mul, congrFun (hsx a) (σ b), inv_mul_cancel_left₀ (hsx_ne a)]
      have hne : (Matrix.of fun a b : Fin r => (zRaw.1 a).rep (σ b)).det ≠ 0 := by
        rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => inv_ne_zero (hsx_ne a)) hdet_σ
      simpa [Mpoly, Matrix.of_apply] using hne
  -- Define `θ : F → (β → ℂ)` and verify its 4 exact properties on `Ω`!
  let θ : F → β → ℂ := fun z p =>
    evalMultiProj z.1.1.1 (numPoly p) * (evalMultiProj z.1.1.1 denPoly)⁻¹
  have hθ_props : ∀ z ∈ Ω,
      let rz : Fin r → SegreIdx n₁ n₂ n₃ → ℂ := fun a => (z.1.1.1.1 a).rep
      let d0 : Fin r → ℂ := fun a => rz a z000
      (∀ a, d0 a ≠ 0) ∧
      (∃ c : Fin r → ℂ,
        T = ∑ a : Fin r, c a • rz a ∧
        (∀ a i, θ z (a, Sum.inl i) = c a * rz a (i, 0, 0) - u a i) ∧
        (∀ a j, θ z (a, Sum.inr (Sum.inl j)) = rz a (0, j.succ, 0) * (d0 a)⁻¹ - v a j.succ) ∧
        (∀ a k, θ z (a, Sum.inr (Sum.inr k)) = rz a (0, 0, k.succ) * (d0 a)⁻¹ - w a k.succ) ∧
        (∀ a (i : Fin (n₁ + 1)) (j : Fin (n₂ + 1)) (k : Fin (n₃ + 1)), c a * rz a (i, j, k) =
          (u a i + θ z (a, Sum.inl i)) *
            Fin.cases 1 (fun j' => v a j'.succ + θ z (a, Sum.inr (Sum.inl j'))) j *
            Fin.cases 1 (fun k' => w a k'.succ + θ z (a, Sum.inr (Sum.inr k'))) k)) := by
    intro z hzΩ
    set rz : Fin r → SegreIdx n₁ n₂ n₃ → ℂ := fun a => (z.1.1.1.1 a).rep
    set d0 : Fin r → ℂ := fun a => rz a z000
    set ev : MvPolynomial (Option (Fin r) × SegreIdx n₁ n₂ n₃) ℂ →+* ℂ :=
      MvPolynomial.eval
        (fun k : Option (Fin r) × SegreIdx n₁ n₂ n₃ =>
          Option.casesOn k.1 z.1.1.1.2.rep (fun a => (z.1.1.1.1 a).rep) k.2)
    have hD : ev denPoly ≠ 0 := hzΩ
    have hP0 : ev prodZ0 ≠ 0 := left_ne_zero_of_mul (by simpa only [denPoly, map_mul] using hD)
    have hDet : ev detPoly ≠ 0 := right_ne_zero_of_mul (by simpa only [denPoly, map_mul] using hD)
    have hd0 : ∀ a, d0 a ≠ 0 := by
      intro a
      have hp : ev prodZ0 = ∏ b : Fin r, d0 b := by simp [ev, prodZ0, d0, rz]
      rw [hp, Finset.prod_ne_zero_iff] at hP0
      exact hP0 a (Finset.mem_univ a)
    let Mz : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => rz a (σ b)
    have hMz_det : Mz.det = ev detPoly := by
      unfold detPoly; rw [RingHom.map_det]; congr 1; ext a b; simp [Mz, Mpoly, ev, rz]
    have hMz_ne : Mz.det ≠ 0 := hMz_det ▸ hDet
    have hrz_li : LinearIndependent ℂ rz := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have hvm : Mz.vecMul c = 0 := by
        ext b; have := congrFun hc (σ b)
        simpa [Matrix.vecMul, dotProduct, Mz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hMz_ne hvm) a
    have hz_open : z.1.1 ∈ openSecantIncidence X r :=
      mem_openSecantIncidence_of_linIndep z.1.2 hrz_li
    have hzq : z.1.1.1.2 = zRaw.2 := congrArg Subtype.val z.2
    have hT_span : T ∈ Submodule.span ℂ (Set.range rz) := by
      have hz2 : z.1.1.1.2.rep ∈ Submodule.span ℂ (Set.range rz) := hz_open.2
      rw [hsq]; change sq • zRaw.2.rep ∈ _; rw [← hzq]
      exact Submodule.smul_mem _ sq hz2
    rw [Submodule.mem_span_range_iff_exists_fun] at hT_span
    rcases hT_span with ⟨c, hcT⟩
    -- Cramer's rule: `c a = ev (cAdj a) * (Mz.det)⁻¹`!
    have hvmT : Mz.vecMul c = fun b => T (σ b) := by
      ext b; have := congrFun hcT (σ b)
      simpa [Matrix.vecMul, dotProduct, Mz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hc_adj : ∀ a, ev (cAdj a) = Mz.det * c a := by
      intro a
      have hadj_eq : ∀ i j, ev (Mpoly.adjugate i j) = Mz.adjugate i j := by
        intro i j
        have hm : ev.mapMatrix Mpoly = Mz := by ext a' b'; simp [Mpoly, Mz, ev, rz]
        rw [← hm]
        exact congrFun (congrFun (RingHom.map_adjugate ev Mpoly) i) j
      have hev_c : ev (cAdj a) = (Mz.adjugate.vecMul (fun b => T (σ b))) a := by
        have hC : ∀ s : ℂ, ev (MvPolynomial.C s) = s := fun s => MvPolynomial.eval_C s
        simp [cAdj, hC, map_sum, map_mul, hadj_eq, Matrix.vecMul, dotProduct]
      rw [hev_c, ← hvmT, Matrix.vecMul_vecMul, Matrix.mul_adjugate]
      simp [Matrix.vecMul_smul, Matrix.vecMul_one]
    have hP0_split : ∀ a, ev prodZ0 = d0 a * ev (prodZ0Except a) := by
      intro a
      have hp1 : ev prodZ0 = ∏ b : Fin r, d0 b := by simp [ev, prodZ0, d0, rz]
      have hp2 : ev (prodZ0Except a) = ∏ b ∈ Finset.univ.erase a, d0 b := by
        simp [ev, prodZ0Except, d0, rz]
      rw [hp1, hp2, Finset.mul_prod_erase Finset.univ d0 (Finset.mem_univ a)]
    have hθ_u : ∀ a i, θ z (a, Sum.inl i) = c a * rz a (i, 0, 0) - u a i := by
      intro a i
      change ev (numPoly (a, Sum.inl i)) * (ev denPoly)⁻¹ = _
      have hden_ev : ev denPoly = ev prodZ0 * Mz.det := by simp [denPoly, hMz_det]
      have hC : ∀ s : ℂ, ev (MvPolynomial.C s) = s := fun s => MvPolynomial.eval_C s
      simp only [numPoly, map_sub, map_mul, hC, hc_adj a, hden_ev]
      have : ev (MvPolynomial.X (some a, (i, 0, 0))) = rz a (i, 0, 0) := by simp [ev, rz]
      rw [this]; field_simp [hP0, hMz_ne]
    have hθ_v : ∀ a j, θ z (a, Sum.inr (Sum.inl j)) = rz a (0, j.succ, 0) * (d0 a)⁻¹ - v a j.succ := by
      intro a j
      change ev (numPoly (a, Sum.inr (Sum.inl j))) * (ev denPoly)⁻¹ = _
      have hden_ev : ev denPoly = d0 a * ev (prodZ0Except a) * Mz.det := by
        simp [denPoly, hMz_det, hP0_split a, mul_assoc]
      have hPex : ev (prodZ0Except a) ≠ 0 := right_ne_zero_of_mul (hP0_split a ▸ hP0)
      have hC : ∀ s : ℂ, ev (MvPolynomial.C s) = s := fun s => MvPolynomial.eval_C s
      simp only [numPoly, map_sub, map_mul, hC, ← hMz_det, hden_ev]
      have : ev (MvPolynomial.X (some a, (0, j.succ, 0))) = rz a (0, j.succ, 0) := by simp [ev, rz]
      rw [this]; field_simp [hd0 a, hPex, hMz_ne]
    have hθ_w : ∀ a k, θ z (a, Sum.inr (Sum.inr k)) = rz a (0, 0, k.succ) * (d0 a)⁻¹ - w a k.succ := by
      intro a k
      change ev (numPoly (a, Sum.inr (Sum.inr k))) * (ev denPoly)⁻¹ = _
      have hden_ev : ev denPoly = d0 a * ev (prodZ0Except a) * Mz.det := by
        simp [denPoly, hMz_det, hP0_split a, mul_assoc]
      have hPex : ev (prodZ0Except a) ≠ 0 := right_ne_zero_of_mul (hP0_split a ▸ hP0)
      have hC : ∀ s : ℂ, ev (MvPolynomial.C s) = s := fun s => MvPolynomial.eval_C s
      simp only [numPoly, map_sub, map_mul, hC, ← hMz_det, hden_ev]
      have : ev (MvPolynomial.X (some a, (0, 0, k.succ))) = rz a (0, 0, k.succ) := by simp [ev, rz]
      rw [this]; field_simp [hd0 a, hPex, hMz_ne]
    refine ⟨hd0, c, hcT.symm, hθ_u, hθ_v, hθ_w, fun a i j k => ?_⟩
    -- Segre rank-1 identity: `rz a (i, j, k) = rz a (i, 0, 0) * (rz a (0, j, 0) / d0 a) * (rz a (0, 0, k) / d0 a)`!
    rcases z.1.1.2 a with ⟨ua, va, wa, hseg⟩
    have hr_eq : ∀ idx, rz a idx = ua idx.1 * va idx.2.1 * wa idx.2.2 :=
      fun idx => (congrFun hseg idx).symm
    have hfac : rz a (i, j, k) =
        rz a (i, 0, 0) * (rz a (0, j, 0) * (d0 a)⁻¹) * (rz a (0, 0, k) * (d0 a)⁻¹) := by
      have hda := hd0 a
      simp only [hr_eq, d0, z000] at hda ⊢
      have hua : ua 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hda)
      have hva : va 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hda)
      have hwa : wa 0 ≠ 0 := right_ne_zero_of_mul hda
      field_simp [hua, hva, hwa]
    have h1 : u a i + θ z (a, Sum.inl i) = c a * rz a (i, 0, 0) := by rw [hθ_u]; ring
    have h2 : (Fin.cases (1 : ℂ) (fun j' => v a j'.succ + θ z (a, Sum.inr (Sum.inl j'))) j) =
        rz a (0, j, 0) * (d0 a)⁻¹ := by
      refine Fin.cases ?_ ?_ j
      · exact (mul_inv_cancel₀ (hd0 a)).symm
      · intro j'; simp only [Fin.cases_succ, hθ_v]; ring
    have h3 : (Fin.cases (1 : ℂ) (fun k' => w a k'.succ + θ z (a, Sum.inr (Sum.inr k'))) k) =
        rz a (0, 0, k) * (d0 a)⁻¹ := by
      refine Fin.cases ?_ ?_ k
      · exact (mul_inv_cancel₀ (hd0 a)).symm
      · intro k'; simp only [Fin.cases_succ, hθ_w]; ring
    rw [h1, h2, h3, hfac]; ring
  have hθ_zF : θ zF = 0 := by
    obtain ⟨hd0, c, hcT, hθ_u, hθ_v, hθ_w, _⟩ := hθ_props zF hzF_Ω
    have hc_eq : ∀ a, c a = sx a := by
      have hsum : ∑ a : Fin r, (c a * (sx a)⁻¹ - 1) • xVec a = 0 := by
        have h1 : (∑ a : Fin r, (c a * (sx a)⁻¹) • xVec a) = T := by
          have : ∀ a, (c a * (sx a)⁻¹) • xVec a = c a • (zRaw.1 a).rep := by
            intro a; rw [hsx a, smul_smul]; congr 1; field_simp [hsx_ne a]
          simpa [this] using hcT.symm
        simp [sub_smul, Finset.sum_sub_distrib, h1, T]
      intro a
      have h0 := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hx_li _ hsum a)
      calc c a = c a * (sx a)⁻¹ * sx a := by field_simp [hsx_ne a]
        _ = sx a := by rw [h0, one_mul]
    ext ⟨a, i | j | k⟩
    · rw [Pi.zero_apply, hθ_u, hc_eq a]
      have hi : xVec a (i, 0, 0) = sx a * (zRaw.1 a).rep (i, 0, 0) := congrFun (hsx a) (i, 0, 0)
      have hxv : xVec a (i, 0, 0) = u a i := by simp [xVec, pureTensor, hv0 a, hw0 a]
      rw [← hi, hxv, sub_self]
    · rw [Pi.zero_apply, hθ_v]
      have hj : u a 0 * v a j.succ = sx a * (zRaw.1 a).rep (0, j.succ, 0) := by
        simpa [xVec, pureTensor, hw0 a] using congrFun (hsx a) (0, j.succ, 0)
      have h0 : u a 0 = sx a * (zRaw.1 a).rep z000 := by
        simpa [hxVec_000 a] using congrFun (hsx a) z000
      have hd0a : (zRaw.1 a).rep z000 ≠ 0 := hd0 a
      have hsxa := hsx_ne a
      have hrat : (zRaw.1 a).rep (0, j.succ, 0) * ((zRaw.1 a).rep z000)⁻¹ = v a j.succ := by
        apply mul_left_cancel₀ (mul_ne_zero hsxa hd0a)
        calc sx a * (zRaw.1 a).rep z000 *
              ((zRaw.1 a).rep (0, j.succ, 0) * ((zRaw.1 a).rep z000)⁻¹)
            = sx a * (zRaw.1 a).rep (0, j.succ, 0) := by field_simp [hd0a]
          _ = u a 0 * v a j.succ := hj.symm
          _ = sx a * (zRaw.1 a).rep z000 * v a j.succ := by rw [h0]
      exact sub_eq_zero.mpr hrat
    · rw [Pi.zero_apply, hθ_w]
      have hk : u a 0 * w a k.succ = sx a * (zRaw.1 a).rep (0, 0, k.succ) := by
        simpa [xVec, pureTensor, hv0 a] using congrFun (hsx a) (0, 0, k.succ)
      have h0 : u a 0 = sx a * (zRaw.1 a).rep z000 := by
        simpa [hxVec_000 a] using congrFun (hsx a) z000
      have hd0a : (zRaw.1 a).rep z000 ≠ 0 := hd0 a
      have hsxa := hsx_ne a
      have hrat : (zRaw.1 a).rep (0, 0, k.succ) * ((zRaw.1 a).rep z000)⁻¹ = w a k.succ := by
        apply mul_left_cancel₀ (mul_ne_zero hsxa hd0a)
        calc sx a * (zRaw.1 a).rep z000 *
              ((zRaw.1 a).rep (0, 0, k.succ) * ((zRaw.1 a).rep z000)⁻¹)
            = sx a * (zRaw.1 a).rep (0, 0, k.succ) := by field_simp [hd0a]
          _ = u a 0 * w a k.succ := hk.symm
          _ = sx a * (zRaw.1 a).rep z000 * w a k.succ := by rw [h0]
      exact sub_eq_zero.mpr hrat
  have hθ_inj : ∀ z ∈ Ω, θ z = 0 → z = zF := by
    intro z hzΩ h0
    obtain ⟨hd0, c, _, hθ_u, _, _, hprod⟩ := hθ_props z hzΩ
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    refine Prod.ext (funext fun a => ?_) (congrArg Subtype.val z.2)
    have hca : c a ≠ 0 := by
      intro hc0
      have h0u : θ z (a, Sum.inl 0) = c a * (z.1.1.1.1 a).rep (0, 0, 0) - u a 0 := hθ_u a 0
      rw [h0] at h0u
      simp only [Pi.zero_apply, hc0, zero_mul, zero_sub] at h0u
      exact hu0 a (neg_eq_zero.mp h0u.symm)
    have hrep : c a • (z.1.1.1.1 a).rep = xVec a := by
      ext ⟨i, j, k⟩
      have hp := hprod a i j k
      simp only [h0, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul] at hp ⊢
      rw [hp]
      simp only [xVec, pureTensor]
      congr 1; congr 1
      · exact Fin.cases (hv0 a).symm (fun _ => rfl) j
      · exact Fin.cases (hw0 a).symm (fun _ => rfl) k
    have hmk1 := (Projectivization.mk_rep (z.1.1.1.1 a)).symm
    rw [hmk1]
    change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ (xVec a) (hx_ne a)
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (c a)⁻¹ (inv_ne_zero hca), by
      rw [← hrep, Units.smul_def, smul_smul, Units.val_mk0, inv_mul_cancel₀ hca, one_smul]⟩
  -- Build polynomial `polyG idx : MvPolynomial β ℂ` vanishing on `θ '' Ω` with linear part `terrBasis`!
  let m₀ : Ideal (MvPolynomial β ℂ) := Ideal.span (Set.range MvPolynomial.X)
  let duP : Fin r → Fin (n₁ + 1) → MvPolynomial β ℂ := fun a i => MvPolynomial.X (a, Sum.inl i)
  let dvP : Fin r → Fin (n₂ + 1) → MvPolynomial β ℂ := fun a =>
    Fin.cases 0 (fun j' => MvPolynomial.X (a, Sum.inr (Sum.inl j')))
  let dwP : Fin r → Fin (n₃ + 1) → MvPolynomial β ℂ := fun a =>
    Fin.cases 0 (fun k' => MvPolynomial.X (a, Sum.inr (Sum.inr k')))
  let polyG : SegreIdx n₁ n₂ n₃ → MvPolynomial β ℂ := fun idx =>
    ∑ a : Fin r,
      ((MvPolynomial.C (u a idx.1) + duP a idx.1) *
       (MvPolynomial.C (v a idx.2.1) + dvP a idx.2.1) *
       (MvPolynomial.C (w a idx.2.2) + dwP a idx.2.2) -
       MvPolynomial.C (u a idx.1 * v a idx.2.1 * w a idx.2.2))
  let linG : SegreIdx n₁ n₂ n₃ → MvPolynomial β ℂ := fun idx =>
    ∑ p : β, MvPolynomial.C (terrBasis u v w p idx) * MvPolynomial.X p
  have hpolyG_eval : ∀ z ∈ Ω, ∀ idx, MvPolynomial.eval (θ z) (polyG idx) = 0 := by
    intro z hzΩ idx
    obtain ⟨_, c, hcT, _, _, _, hprod⟩ := hθ_props z hzΩ
    have hsumT : (∑ a : Fin r, c a * (z.1.1.1.1 a).rep idx) = ∑ a : Fin r, xVec a idx := by
      have := congrFun hcT idx
      simpa [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    simp only [polyG, map_sum, map_sub, map_mul, map_add, MvPolynomial.eval_C, Finset.sum_sub_distrib]
    refine sub_eq_zero.mpr (Eq.trans ?_ hsumT)
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases idx with ⟨i, j, k⟩
    rw [hprod a i j k]
    congr 1; congr 1
    · simp [duP]
    · exact Fin.cases (by simp [dvP, hv0 a]) (fun j' => by simp [dvP]) j
    · exact Fin.cases (by simp [dwP, hw0 a]) (fun k' => by simp [dwP]) k
  have hpolyG_lin : ∀ idx, polyG idx - linG idx ∈ m₀ ^ 2 := by
    intro ⟨i, j, k⟩
    have hlin_eq : linG (i, j, k) = ∑ a : Fin r,
        (duP a i * MvPolynomial.C (v a j) * MvPolynomial.C (w a k) +
         MvPolynomial.C (u a i) * dvP a j * MvPolynomial.C (w a k) +
         MvPolynomial.C (u a i) * MvPolynomial.C (v a j) * dwP a k) := by
      change (∑ p : Fin r × _, _) = _; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Fintype.sum_sum_type, terrBasis, pureTensor]
      have h1 : (∑ i' : Fin (n₁ + 1),
          MvPolynomial.C ((if i = i' then (1 : ℂ) else 0) * v a j * w a k) *
            MvPolynomial.X (a, Sum.inl i')) =
          duP a i * MvPolynomial.C (v a j) * MvPolynomial.C (w a k) := by
        rw [Finset.sum_eq_single i]
        · simp [duP, map_mul]; ring
        · intro i' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ j' : Fin n₂,
          MvPolynomial.C (u a i * (if j = j'.succ then (1 : ℂ) else 0) * w a k) *
            MvPolynomial.X (a, Sum.inr (Sum.inl j'))) =
          MvPolynomial.C (u a i) * dvP a j * MvPolynomial.C (w a k) := by
        refine Fin.cases ?_ ?_ j
        · simp [dvP, (Fin.succ_ne_zero _).symm]
        · intro j₀
          rw [Finset.sum_eq_single j₀]
          · simp [dvP, map_mul]; ring
          · intro j' _ hne; simp [Fin.succ_inj, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have h3 : (∑ k' : Fin n₃,
          MvPolynomial.C (u a i * v a j * (if k = k'.succ then (1 : ℂ) else 0)) *
            MvPolynomial.X (a, Sum.inr (Sum.inr k'))) =
          MvPolynomial.C (u a i) * MvPolynomial.C (v a j) * dwP a k := by
        refine Fin.cases ?_ ?_ k
        · simp [dwP, (Fin.succ_ne_zero _).symm]
        · intro k₀
          rw [Finset.sum_eq_single k₀]
          · simp [dwP, map_mul]
          · intro k' _ hne; simp [Fin.succ_inj, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, h3, add_assoc]
    rw [hlin_eq]
    simp only [polyG, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun a _ => ?_
    have hdu : duP a i ∈ m₀ := Ideal.subset_span ⟨(a, Sum.inl i), rfl⟩
    have hdv : dvP a j ∈ m₀ := by
      exact Fin.cases m₀.zero_mem (fun j' => Ideal.subset_span ⟨(a, Sum.inr (Sum.inl j')), rfl⟩) j
    have hdw : dwP a k ∈ m₀ := by
      exact Fin.cases m₀.zero_mem (fun k' => Ideal.subset_span ⟨(a, Sum.inr (Sum.inr k')), rfl⟩) k
    have hexp : ((MvPolynomial.C (u a i) + duP a i) * (MvPolynomial.C (v a j) + dvP a j) *
          (MvPolynomial.C (w a k) + dwP a k) - MvPolynomial.C (u a i * v a j * w a k)) -
        (duP a i * MvPolynomial.C (v a j) * MvPolynomial.C (w a k) +
         MvPolynomial.C (u a i) * dvP a j * MvPolynomial.C (w a k) +
         MvPolynomial.C (u a i) * MvPolynomial.C (v a j) * dwP a k) =
        (duP a i * dvP a j) * MvPolynomial.C (w a k) +
        (duP a i * dwP a k) * MvPolynomial.C (v a j) +
        (dvP a j * dwP a k) * MvPolynomial.C (u a i) +
        (duP a i * dvP a j) * dwP a k := by simp only [map_mul]; ring
    rw [hexp, pow_two]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hdu hdv))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hdu hdw)))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hdv hdw)))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hdu hdv))
  -- Dual coefficients from `hterr` express every `X p` as a `ℂ`-linear combination of `linG idx`!
  obtain ⟨ω, hdet_ω⟩ := exists_submatrix_det_ne_zero (terrBasis u v w) hterr
  let Bω : Matrix β β ℂ := Matrix.of fun p q => terrBasis u v w p (ω q)
  have hBω_unit : IsUnit Bω.det := isUnit_iff_ne_zero.mpr hdet_ω
  have hX_linG : ∀ p : β, (MvPolynomial.X p : MvPolynomial β ℂ) =
      ∑ q : β, MvPolynomial.C (Bω⁻¹ q p) * linG (ω q) := by
    intro p
    have hmul : Bω * Bω⁻¹ = 1 := Matrix.mul_nonsing_inv Bω hBω_unit
    simp only [linG, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (MvPolynomial.X p : MvPolynomial β ℂ)
        = ∑ p' : β, MvPolynomial.C ((1 : Matrix β β ℂ) p' p) * MvPolynomial.X p' := by
            rw [Finset.sum_eq_single p]
            · simp
            · intro p' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ p' : β, ∑ q : β, MvPolynomial.C (Bω⁻¹ q p) *
            (MvPolynomial.C (terrBasis u v w p' (ω q)) * MvPolynomial.X p') := by
            refine Finset.sum_congr rfl fun p' _ => ?_
            rw [← hmul, Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by simp [Bω, map_mul]; ring
  -- Every irreducible component `C` of `F` containing `zF` equals `{zF}`!
  have hcomp_eq : ∀ C ∈ irreducibleComponents F, zF ∈ C → C = {zF} := by
    intro C hC hzC
    have hC_irred : IsIrreducible C := hC.1
    let S : Set (β → ℂ) := θ '' (C ∩ Ω)
    have h0S : (0 : β → ℂ) ∈ S := ⟨zF, ⟨hzC, hzF_Ω⟩, hθ_zF⟩
    have hprime : (MvPolynomial.vanishingIdeal ℂ S).IsPrime := by
      refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
      · have h1 : (1 : MvPolynomial β ℂ) ∈ MvPolynomial.vanishingIdeal ℂ S :=
          htop ▸ Submodule.mem_top
        exact one_ne_zero (by simpa using h1 0 h0S : (1 : ℂ) = 0)
      · by_contra hnor; push Not at hnor
        rcases hnor with ⟨hP, hQ⟩
        have hexP : ∃ z₁ ∈ C ∩ Ω, MvPolynomial.eval (θ z₁) P ≠ 0 := by
          by_contra hall; push Not at hall; apply hP
          rintro _ ⟨z, hz, rfl⟩; exact hall z hz
        have hexQ : ∃ z₂ ∈ C ∩ Ω, MvPolynomial.eval (θ z₂) Q ≠ 0 := by
          by_contra hall; push Not at hall; apply hQ
          rintro _ ⟨z, hz, rfl⟩; exact hall z hz
        rcases hexP with ⟨z₁, ⟨hz₁C, hz₁Ω⟩, hz₁P⟩
        rcases hexQ with ⟨z₂, ⟨hz₂C, hz₂Ω⟩, hz₂Q⟩
        let UP : Set F := Ω ∩ {z | evalMultiProj z.1.1.1 (homogenizeMulti numPoly denPoly P) ≠ 0}
        let UQ : Set F := Ω ∩ {z | evalMultiProj z.1.1.1 (homogenizeMulti numPoly denPoly Q) ≠ 0}
        have hUP : IsOpen UP := hΩ_open.inter <|
          (isOpen_basic_multiProj (isMultiHomogeneous_homogenizeMulti hnum_mh hden_mh P)).preimage
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hUQ : IsOpen UQ := hΩ_open.inter <|
          (isOpen_basic_multiProj (isMultiHomogeneous_homogenizeMulti hnum_mh hden_mh Q)).preimage
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hz₁UP : z₁ ∈ UP := ⟨hz₁Ω, by
          change MvPolynomial.eval _ (homogenizeMulti numPoly denPoly P) ≠ 0
          rw [eval_homogenizeMulti numPoly denPoly P _ hz₁Ω]
          exact mul_ne_zero (pow_ne_zero _ hz₁Ω) hz₁P⟩
        have hz₂UQ : z₂ ∈ UQ := ⟨hz₂Ω, by
          change MvPolynomial.eval _ (homogenizeMulti numPoly denPoly Q) ≠ 0
          rw [eval_homogenizeMulti numPoly denPoly Q _ hz₂Ω]
          exact mul_ne_zero (pow_ne_zero _ hz₂Ω) hz₂Q⟩
        obtain ⟨z₃, hz₃C, ⟨hz₃Ω, hz₃P⟩, ⟨_, hz₃Q⟩⟩ :=
          hC_irred.2 UP UQ hUP hUQ ⟨z₁, hz₁C, hz₁UP⟩ ⟨z₂, hz₂C, hz₂UQ⟩
        have hevP : MvPolynomial.eval (θ z₃) P ≠ 0 := fun h0 => hz₃P <| by
          change MvPolynomial.eval _ (homogenizeMulti numPoly denPoly P) = 0
          rw [eval_homogenizeMulti numPoly denPoly P _ hz₃Ω]; change _ * MvPolynomial.eval (θ z₃) P = 0; rw [h0, mul_zero]
        have hevQ : MvPolynomial.eval (θ z₃) Q ≠ 0 := fun h0 => hz₃Q <| by
          change MvPolynomial.eval _ (homogenizeMulti numPoly denPoly Q) = 0
          rw [eval_homogenizeMulti numPoly denPoly Q _ hz₃Ω]; change _ * MvPolynomial.eval (θ z₃) Q = 0; rw [h0, mul_zero]
        have hmul0 : MvPolynomial.eval (θ z₃) (P * Q) = 0 := hPQ (θ z₃) ⟨z₃, ⟨hz₃C, hz₃Ω⟩, rfl⟩
        rw [map_mul] at hmul0
        exact mul_ne_zero hevP hevQ hmul0
    have hlin : ∀ p : β, MvPolynomial.X p ∈ MvPolynomial.vanishingIdeal ℂ S ⊔ m₀ ^ 2 := by
      intro p
      rw [hX_linG p]
      refine Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ ?_
      have hG_mem : polyG (ω q) ∈ MvPolynomial.vanishingIdeal ℂ S := by
        rintro _ ⟨z, ⟨_, hzΩ⟩, rfl⟩; exact hpolyG_eval z hzΩ (ω q)
      have hsub_mem : linG (ω q) - polyG (ω q) ∈ m₀ ^ 2 := by
        have := (m₀ ^ 2).neg_mem (hpolyG_lin (ω q)); simpa using this
      have : linG (ω q) = polyG (ω q) + (linG (ω q) - polyG (ω q)) := by ring
      rw [this]
      exact Submodule.add_mem_sup hG_mem hsub_mem
    have hall0 := eq_zero_of_X_mem_vanishing_sup_sq h0S hprime hlin
    have hCΩ_sub : C ∩ Ω ⊆ {zF} := fun z ⟨hzC', hzΩ'⟩ =>
      hθ_inj z hzΩ' (hall0 (θ z) ⟨z, ⟨hzC', hzΩ'⟩, rfl⟩)
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hzC)
    by_contra hnot
    obtain ⟨w, hwC, hwne⟩ := Set.not_subset.mp hnot
    have hw_not_zF : w ∈ ({zF}ᶜ : Set F) := hwne
    obtain ⟨y, hyC, hyΩ, hyne⟩ :=
      hC_irred.2 Ω ({zF}ᶜ) hΩ_open isClosed_singleton.isOpen_compl
        ⟨zF, hzC, hzF_Ω⟩ ⟨w, hwC, hw_not_zF⟩
    exact hyne (hCΩ_sub ⟨hyC, hyΩ⟩)
  have hmem_comp : ({zF} : Set F) ∈ irreducibleComponents F := by
    have hic := irreducibleComponent_mem_irreducibleComponents zF
    rwa [hcomp_eq _ hic mem_irreducibleComponent] at hic
  refine ⟨hmem_comp, ?_⟩
  have hfin : (irreducibleComponents F).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let others : Set (Set F) := {C | C ∈ irreducibleComponents F ∧ zF ∉ C}
  have hothers_fin : others.Finite := hfin.subset fun _ hC => hC.1
  have hcompl : ({zF}ᶜ : Set F) = ⋃₀ others := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sUnion, others]
    constructor
    · intro hne
      refine ⟨irreducibleComponent w,
        ⟨irreducibleComponent_mem_irreducibleComponents w, fun hz => hne ?_⟩,
        mem_irreducibleComponent⟩
      have heq := hcomp_eq _ (irreducibleComponent_mem_irreducibleComponents w) hz
      have hw : w ∈ ({zF} : Set F) := heq ▸ mem_irreducibleComponent
      exact hw
    · rintro ⟨C, ⟨_, hznot⟩, hwC⟩ rfl; exact hznot hwC
  rw [← isClosed_compl_iff, hcompl, Set.sUnion_eq_biUnion]
  exact hothers_fin.isClosed_biUnion
    fun C hC => isClosed_of_mem_irreducibleComponents C hC.1

/-- Applying any `ℂ`-algebra homomorphism `φ : R →ₐ[ℂ] K` into a field to a renamed `clearedEval`
recovers `φ(den)^D * aeval (φ(num_t) / φ(den)) H`. -/
private lemma map_rename_clearedEval_eq_zero {ι τ β K : Type*}
    [Fintype τ] [Field K] [Algebra ℂ K]
    (f : ι → β) (ω' : τ → ι) (idx₀ : ι) (φ : MvPolynomial β ℂ →ₐ[ℂ] K)
    (hs : φ (MvPolynomial.X (f idx₀)) ≠ 0) (H : MvPolynomial τ ℂ)
    (hH : MvPolynomial.aeval
      (fun t : τ => φ (MvPolynomial.X (f (ω' t))) * (φ (MvPolynomial.X (f idx₀)))⁻¹) H = 0) :
    φ (MvPolynomial.rename f
      (MO115639Sec5Alg.clearedEval H.totalDegree
        (fun t => MvPolynomial.X (ω' t)) (MvPolynomial.X idx₀) H)) = 0 := by
  set s0 : K := φ (MvPolynomial.X (f idx₀))
  set g0 : τ → K := fun t => φ (MvPolynomial.X (f (ω' t)))
  suffices heq : φ (MvPolynomial.rename f
      (MO115639Sec5Alg.clearedEval H.totalDegree
        (fun t => MvPolynomial.X (ω' t)) (MvPolynomial.X idx₀) H)) =
      s0 ^ H.totalDegree * MvPolynomial.aeval (fun t => g0 t * s0⁻¹) H by
    rw [heq, hH, mul_zero]
  unfold MO115639Sec5Alg.clearedEval
  simp only [map_sum, map_mul, MvPolynomial.rename_C, map_prod, map_pow, MvPolynomial.rename_X]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := MO115639Sec5Alg.sum_le_totalDegree_of_mem_support hm
  have hpr : (∏ t : τ, (g0 t * s0⁻¹) ^ m t) =
      (∏ t : τ, g0 t ^ m t) * s0⁻¹ ^ (∑ t : τ, m t) := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsp : s0 ^ H.totalDegree = s0 ^ (H.totalDegree - ∑ t : τ, m t) * s0 ^ (∑ t : τ, m t) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hpow : s0 ^ H.totalDegree * s0⁻¹ ^ (∑ t : τ, m t) =
      s0 ^ (H.totalDegree - ∑ t : τ, m t) := by
    rw [hsp, mul_assoc, ← mul_pow, mul_inv_cancel₀ hs, one_pow, mul_one]
  have hC : φ (MvPolynomial.C (MvPolynomial.coeff m H)) =
      (algebraMap ℂ K) (MvPolynomial.coeff m H) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [hC, hpr]
  change (algebraMap ℂ K) (MvPolynomial.coeff m H) * (∏ t : τ, g0 t ^ m t) *
      s0 ^ (H.totalDegree - ∑ t : τ, m t) = _
  rw [← hpow]; ring

/-! ### Section 5: Generic finiteness of the secant map from full Terracini rank -/

lemma isMultiHomogeneous_det_rows {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    (M : Matrix β β (MvPolynomial (Option (Fin r) × ι) ℂ))
    (d : β → Option (Fin r) → ℕ)
    (hM : ∀ p q : β, IsMultiHomogeneous (M p q) (d p)) :
    IsMultiHomogeneous M.det (∑ p : β, d p) := by
  rw [Matrix.det_apply']
  refine isMultiHomogeneous_sum _ _ _ fun π _ => ?_
  have hp := isMultiHomogeneous_prod Finset.univ (fun q => M (π q) q) (fun q => d (π q))
    (fun q _ => hM (π q) q)
  have hdeg : (∑ q : β, d (π q)) = ∑ p : β, d p := Equiv.sum_comp π d
  rw [hdeg] at hp
  have hsm : (((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin r) × ι) ℂ) *
      ∏ q : β, M (π q) q) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • ∏ q : β, M (π q) q := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast]
  simpa only [hsm] using isMultiHomogeneous_smul _ hp

/-- Single-space homogenization of `G : MvPolynomial ι ℂ` with respect to `X idx₀`. -/
noncomputable def homogenizeProj {ι : Type*} [Fintype ι]
    (idx₀ : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ m ∈ G.support,
    MvPolynomial.C (MvPolynomial.coeff m G) *
      (∏ i : ι, MvPolynomial.X i ^ m i) *
      MvPolynomial.X idx₀ ^ (G.totalDegree - ∑ i : ι, m i)

lemma isHomogeneous_homogenizeProj {ι : Type*} [Fintype ι]
    (idx₀ : ι) (G : MvPolynomial ι ℂ) :
    (homogenizeProj idx₀ G).IsHomogeneous G.totalDegree := by
  refine Finset.sum_induction _ (fun p : MvPolynomial ι ℂ => p.IsHomogeneous G.totalDegree)
    (fun _ _ => MvPolynomial.IsHomogeneous.add) (MvPolynomial.isHomogeneous_zero ι ℂ _)
    fun m hm => ?_
  have hle := MO115639Sec5Alg.sum_le_totalDegree_of_mem_support hm
  have hp1 : (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι ℂ) ^ m i).IsHomogeneous
      (∑ i : ι, m i) := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i => (MvPolynomial.X i : MvPolynomial ι ℂ) ^ m i) (fun i => m i)
      (fun i _ => by simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow (m i))
  have hp2 : ((MvPolynomial.X idx₀ : MvPolynomial ι ℂ) ^
      (G.totalDegree - ∑ i : ι, m i)).IsHomogeneous (G.totalDegree - ∑ i : ι, m i) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ idx₀).pow (G.totalDegree - ∑ i : ι, m i)
  have hmul := ((MvPolynomial.isHomogeneous_C ι (MvPolynomial.coeff m G)).mul hp1).mul hp2
  simpa only [zero_add, Nat.add_sub_of_le hle] using hmul

lemma eval_homogenizeProj {ι : Type*} [Fintype ι]
    (idx₀ : ι) (G : MvPolynomial ι ℂ) (v : ι → ℂ) (hv : v idx₀ ≠ 0) :
    MvPolynomial.eval v (homogenizeProj idx₀ G) =
      v idx₀ ^ G.totalDegree * MvPolynomial.eval (fun i => v i * (v idx₀)⁻¹) G := by
  unfold homogenizeProj
  rw [map_sum, MvPolynomial.eval_eq' (fun i => v i * (v idx₀)⁻¹) G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := MO115639Sec5Alg.sum_le_totalDegree_of_mem_support hm
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow : v idx₀ ^ G.totalDegree * (v idx₀)⁻¹ ^ (∑ i : ι, m i) =
      v idx₀ ^ (G.totalDegree - ∑ i : ι, m i) := by
    have hsp : v idx₀ ^ G.totalDegree =
        v idx₀ ^ (G.totalDegree - ∑ i : ι, m i) * v idx₀ ^ (∑ i : ι, m i) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsp, mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
  calc MvPolynomial.coeff m G * (∏ i, v i ^ m i) * v idx₀ ^ (G.totalDegree - ∑ i, m i)
      = MvPolynomial.coeff m G * (∏ i, v i ^ m i) *
          (v idx₀ ^ G.totalDegree * (v idx₀)⁻¹ ^ (∑ i, m i)) := by rw [hpow]
    _ = _ := by ring

/-- Multi-factor homogenization of `F : MvPolynomial (Option (Fin r) × ι) ℂ` using chosen reference
coordinates `idxF a` in each factor `a : Option (Fin r)`. -/
noncomputable def multiHomogenize {ι : Type*} [Fintype ι] {r : ℕ}
    (idxF : Option (Fin r) → ι)
    (F : MvPolynomial (Option (Fin r) × ι) ℂ) :
    MvPolynomial (Option (Fin r) × ι) ℂ :=
  let d : Option (Fin r) → ℕ := fun a => F.support.sup fun m => ∑ i : ι, m (a, i)
  ∑ m ∈ F.support,
    MvPolynomial.C (MvPolynomial.coeff m F) *
      (∏ k : Option (Fin r) × ι, MvPolynomial.X k ^ m k) *
      (∏ a : Option (Fin r), MvPolynomial.X (a, idxF a) ^ (d a - ∑ i : ι, m (a, i)))

lemma isMultiHomogeneous_multiHomogenize {ι : Type*} [Fintype ι] {r : ℕ}
    (idxF : Option (Fin r) → ι)
    (F : MvPolynomial (Option (Fin r) × ι) ℂ) :
    IsMultiHomogeneous (multiHomogenize idxF F)
      (fun a => F.support.sup fun m => ∑ i : ι, m (a, i)) := by
  classical
  set d : Option (Fin r) → ℕ := fun a => F.support.sup fun m => ∑ i : ι, m (a, i)
  refine isMultiHomogeneous_sum _ _ _ fun m hm => ?_
  have hp1 := isMultiHomogeneous_prod Finset.univ
    (fun k : Option (Fin r) × ι => (MvPolynomial.X k : MvPolynomial _ ℂ) ^ m k)
    (fun k => m k • fun a => if a = k.1 then 1 else 0)
    (fun k _ => isMultiHomogeneous_pow (isMultiHomogeneous_X k.1 k.2) (m k))
  have hp2 := isMultiHomogeneous_prod Finset.univ
    (fun a : Option (Fin r) =>
      (MvPolynomial.X (a, idxF a) : MvPolynomial _ ℂ) ^ (d a - ∑ i : ι, m (a, i)))
    (fun a => (d a - ∑ i : ι, m (a, i)) • fun b => if b = a then 1 else 0)
    (fun a _ => isMultiHomogeneous_pow (isMultiHomogeneous_X a (idxF a)) _)
  have hcm := isMultiHomogeneous_mul
    (isMultiHomogeneous_mul (isMultiHomogeneous_C (MvPolynomial.coeff m F)) hp1) hp2
  have hdeg : (0 + (∑ k : Option (Fin r) × ι, m k • fun a => if a = k.1 then (1 : ℕ) else 0) +
      ∑ a : Option (Fin r), (d a - ∑ i : ι, m (a, i)) • fun b => if b = a then 1 else 0) = d := by
    ext a
    have hle : (∑ i : ι, m (a, i)) ≤ d a :=
      Finset.le_sup (f := fun m : (Option (Fin r) × ι) →₀ ℕ => ∑ i : ι, m (a, i)) hm
    simp only [Pi.add_apply, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
    have hs1 : (∑ b : Option (Fin r), ∑ i : ι, if a = b then m (b, i) else 0) =
        ∑ i : ι, m (a, i) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hs2 : (∑ b : Option (Fin r), if a = b then d b - ∑ i : ι, m (b, i) else 0) =
        d a - ∑ i : ι, m (a, i) := by simp
    rw [hs1, hs2, Nat.add_sub_of_le hle]
  rwa [hdeg] at hcm

lemma eval_multiHomogenize {ι : Type*} [Fintype ι] {r : ℕ}
    (idxF : Option (Fin r) → ι)
    (F : MvPolynomial (Option (Fin r) × ι) ℂ)
    (x : Option (Fin r) × ι → ℂ) (hx : ∀ a, x (a, idxF a) ≠ 0) :
    MvPolynomial.eval x (multiHomogenize idxF F) =
      (∏ a : Option (Fin r), x (a, idxF a) ^
        (F.support.sup fun m => ∑ i : ι, m (a, i))) *
      MvPolynomial.eval (fun k => x k * (x (k.1, idxF k.1))⁻¹) F := by
  set d : Option (Fin r) → ℕ := fun a => F.support.sup fun m => ∑ i : ι, m (a, i)
  unfold multiHomogenize
  rw [map_sum, MvPolynomial.eval_eq' (fun k => x k * (x (k.1, idxF k.1))⁻¹) F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, mul_pow,
    Finset.prod_mul_distrib]
  have hprod_inv : (∏ a : Option (Fin r), x (a, idxF a) ^ d a) *
      (∏ k : Option (Fin r) × ι, (x (k.1, idxF k.1))⁻¹ ^ m k) =
      ∏ a : Option (Fin r), x (a, idxF a) ^ (d a - ∑ i : ι, m (a, i)) := by
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum]
    have hle : (∑ i : ι, m (a, i)) ≤ d a :=
      Finset.le_sup (f := fun m : (Option (Fin r) × ι) →₀ ℕ => ∑ i : ι, m (a, i)) hm
    have hsp : x (a, idxF a) ^ d a =
        x (a, idxF a) ^ (d a - ∑ i : ι, m (a, i)) * x (a, idxF a) ^ (∑ i : ι, m (a, i)) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsp, mul_assoc, ← mul_pow, mul_inv_cancel₀ (hx a), one_pow, mul_one]
  calc MvPolynomial.coeff m F * (∏ k, x k ^ m k) *
        (∏ a, x (a, idxF a) ^ (d a - ∑ i, m (a, i)))
      = MvPolynomial.coeff m F * (∏ k, x k ^ m k) *
        ((∏ a, x (a, idxF a) ^ d a) * ∏ k, (x (k.1, idxF k.1))⁻¹ ^ m k) := by rw [hprod_inv]
    _ = _ := by ring

/-- A Noetherian topological space in which every singleton is open is finite. -/
lemma finite_of_noetherian_of_isOpen_singleton {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (hopen : ∀ x : α, IsOpen ({x} : Set α)) :
    Finite α := by
  have _ : DiscreteTopology α := discreteTopology_iff_isOpen_singleton.mpr hopen
  have hfin : (irreducibleComponents α).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hmem : ∀ x : α, ({x} : Set α) ∈ irreducibleComponents α := fun x =>
    ⟨isIrreducible_singleton, fun C hC hxC y hyC => by
      by_contra hne
      obtain ⟨z, _, hz1, hz2⟩ := hC.2 {x} {x}ᶜ (hopen x) (isOpen_discrete _)
        ⟨x, hxC rfl, rfl⟩ ⟨y, hyC, hne⟩
      exact hz2 hz1⟩
  let f : α → irreducibleComponents α := fun x => ⟨{x}, hmem x⟩
  have hfin_sub : Finite (irreducibleComponents α) := hfin.to_subtype
  exact Finite.of_injective f fun x y h =>
    Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)

/-- Helper: factor projection `a : Option (Fin r)` of a multi-projective point. -/
def factorProj {ι : Type*} {r : ℕ}
    (z : (Fin r → ProjSpace ι) × ProjSpace ι) : Option (Fin r) → ProjSpace ι
  | none => z.2
  | some a => z.1 a

/-- Helper: raw coordinate evaluation vector for `z : (Fin r → ProjSpace ι) × ProjSpace ι`. -/
noncomputable def multiRep {ι : Type*} {r : ℕ}
    (z : (Fin r → ProjSpace ι) × ProjSpace ι) : Option (Fin r) × ι → ℂ :=
  fun k => Option.casesOn k.1 z.2.rep (fun a => (z.1 a).rep) k.2

/-- Helper: multi-affine coordinate vector of `z` on the standard chart `{rep (idxF a) ≠ 0}`. -/
noncomputable def affMulti {ι : Type*} {r : ℕ} (idxF : Option (Fin r) → ι)
    (z : (Fin r → ProjSpace ι) × ProjSpace ι) : Option (Fin r) × ι → ℂ :=
  fun k => multiRep z k * (multiRep z (k.1, idxF k.1))⁻¹

/-- **Chevalley-Nullstellensatz Dominance Lemma**: the secant map `π : S^r(X) → σ_r(X)` of a
triple Segre variety contains a nonempty Zariski-open subset `U₂ ⊆ σ_r(X)` in its image. -/
private lemma exists_open_nonempty_subset_range_secantMap {n₁ n₂ n₃ r : ℕ}
    (zS : abstractSecantVariety (tripleSegre n₁ n₂ n₃) r)
    (idx₀ : SegreIdx n₁ n₂ n₃)
    (hzS_0 : zS.1.1.2.rep idx₀ ≠ 0)
    (hzS_a : ∀ a : Fin r, (zS.1.1.1 a).rep (0, 0, 0) ≠ 0) :
    letI := projZariskiTopology (SegreIdx n₁ n₂ n₃)
    letI := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
    ∃ U₂ : Set (secantVariety (tripleSegre n₁ n₂ n₃) r), IsOpen U₂ ∧ U₂.Nonempty ∧
      ∀ q ∈ U₂, (secantMap (tripleSegre n₁ n₂ n₃) r ⁻¹' {q}).Nonempty := by
  classical
  let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
  let _ := multiProjZariskiTopology (SegreIdx n₁ n₂ n₃) r
  let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
  let ι := SegreIdx n₁ n₂ n₃
  let X := tripleSegre n₁ n₂ n₃
  let S := abstractSecantVariety X r
  let Sv := secantVariety X r
  let π := secantMap X r
  let z000 : ι := (0, 0, 0)
  let sCont : S → (Fin r → ProjSpace ι) × ProjSpace ι := fun z => z.1.1
  have hsCont : Continuous sCont := continuous_subtype_val.comp continuous_subtype_val
  have hne_open : (openSecantIncidence X r).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hmem : zS.1 ∈ closure (∅ : Set (IncidenceAmbient X r)) := hem ▸ zS.2
    rw [closure_empty] at hmem; exact hmem
  have hS_irred_set : IsIrreducible S := isIrreducible_abstractSecant hne_open
  have hSv_irred_set : IsIrreducible Sv := isIrreducible_secantVariety hne_open
  have hS_univ : IsIrreducible (Set.univ : Set S) :=
    ⟨⟨zS, trivial⟩, fun U V hU hV ⟨a, _, haU⟩ ⟨b, _, hbV⟩ => by
      rcases isOpen_induced_iff.mp hU with ⟨U', hU', rfl⟩
      rcases isOpen_induced_iff.mp hV with ⟨V', hV', rfl⟩
      obtain ⟨c, hcS, hcU, hcV⟩ := hS_irred_set.2 U' V' hU' hV' ⟨a.1, a.2, haU⟩ ⟨b.1, b.2, hbV⟩
      exact ⟨⟨c, hcS⟩, trivial, hcU, hcV⟩⟩
  have hSv_univ : IsIrreducible (Set.univ : Set Sv) :=
    ⟨⟨π zS, trivial⟩, fun U V hU hV ⟨a, _, haU⟩ ⟨b, _, hbV⟩ => by
      rcases isOpen_induced_iff.mp hU with ⟨U', hU', rfl⟩
      rcases isOpen_induced_iff.mp hV with ⟨V', hV', rfl⟩
      obtain ⟨c, hcSv, hcU, hcV⟩ := hSv_irred_set.2 U' V' hU' hV' ⟨a.1, a.2, haU⟩ ⟨b.1, b.2, hbV⟩
      exact ⟨⟨c, hcSv⟩, trivial, hcU, hcV⟩⟩
  -- Substep C: Chevalley + Hilbert Nullstellensatz gives nonempty open `U₂ ⊆ Set.range π`!
  let idx0F : Option (Fin r) → ι := fun o => Option.casesOn o idx₀ (fun _ => z000)
  let Chart0 : Set S := {z | ∀ a : Option (Fin r), multiRep z.1.1 (a, idx0F a) ≠ 0}
  have hzS_C0 : zS ∈ Chart0 := by
    rintro (none | a)
    · exact hzS_0
    · exact hzS_a a
  let Rbig := MvPolynomial (Option (Fin r) × ι) ℂ
  let RSv := MvPolynomial ι ℂ
  let affSet0 : Set (Option (Fin r) × ι → ℂ) := affMulti idx0F '' (sCont '' Chart0)
  let P0 : Ideal Rbig := MvPolynomial.vanishingIdeal ℂ affSet0
  -- `affSet0` is affine-Zariski-closed: `zeroLocus ℂ P0 ⊆ affSet0`!
  have hclosed_aff0 : ∀ x ∈ MvPolynomial.zeroLocus ℂ P0, x ∈ affSet0 := by
    intro x hx
    have hx1 : ∀ a : Option (Fin r), x (a, idx0F a) = 1 := fun a => by
      have hmem : (MvPolynomial.X (a, idx0F a) - 1 : Rbig) ∈ P0 := by
        rintro _ ⟨_, ⟨z, hzC, rfl⟩, rfl⟩
        have hza := hzC a; simp [affMulti, sCont, hza]
      exact sub_eq_zero.mp (by simpa using hx _ hmem)
    have hxa_ne : ∀ a : Option (Fin r), (fun i : ι => x (a, i)) ≠ 0 := fun a h0 =>
      one_ne_zero ((hx1 a).symm.trans (congrFun h0 (idx0F a)))
    let zxRaw : (Fin r → ProjSpace ι) × ProjSpace ι :=
      (fun a => Projectivization.mk ℂ (fun i => x (some a, i)) (hxa_ne (some a)),
       Projectivization.mk ℂ (fun i => x (none, i)) (hxa_ne none))
    choose cx hcx_ne hcx using fun a : Option (Fin r) => proj_mk_rep_scale (hxa_ne a)
    have hmr : ∀ k : Option (Fin r) × ι, x k = cx k.1 * multiRep zxRaw k := by
      rintro ⟨none | a, i⟩
      · exact congrFun (hcx none) i
      · exact congrFun (hcx (some a)) i
    have hzxAmb : zxRaw ∈ IncidenceAmbient X r := by
      intro a; by_contra hnotX
      obtain ⟨_, ⟨F, d, hF, rfl⟩, hzxF, hFsub⟩ :=
        (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_proj ι)).mp
          (isClosed_tripleSegre n₁ n₂ n₃).isOpen_compl (zxRaw.1 a) hnotX
      have hmem : MvPolynomial.rename (fun i : ι => (some a, i)) F ∈ P0 := by
        rintro _ ⟨_, ⟨z, hzC, rfl⟩, rfl⟩
        change MvPolynomial.eval _ (MvPolynomial.rename _ F) = 0
        rw [MvPolynomial.eval_rename]
        have harg : (affMulti idx0F (sCont z) ∘ fun i : ι => (some a, i)) =
            (multiRep z.1.1 (some a, z000))⁻¹ • (z.1.1.1 a).rep := by
          ext i; simp [affMulti, multiRep, sCont, idx0F, mul_comm]
        have hz0 : MvPolynomial.eval (z.1.1.1 a).rep F = 0 :=
          Classical.not_not.mp fun hne => hFsub hne (z.1.2 a)
        rw [harg, eval_homog_scale hF, hz0, mul_zero]
      have h0 : MvPolynomial.eval x (MvPolynomial.rename (fun i : ι => (some a, i)) F) = 0 :=
        hx _ hmem
      rw [MvPolynomial.eval_rename] at h0
      have harg : (x ∘ fun i : ι => (some a, i)) = cx (some a) • (zxRaw.1 a).rep := hcx (some a)
      rw [harg, eval_homog_scale hF] at h0
      exact hzxF ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero d (hcx_ne (some a))))
    have hzxS : (⟨zxRaw, hzxAmb⟩ : IncidenceAmbient X r) ∈ S := by
      by_contra hnotS
      have hS_cl : IsClosed S := isClosed_closure
      rcases isOpen_induced_iff.mp hS_cl.isOpen_compl with ⟨VS, hVS, hVSeq⟩
      obtain ⟨_, ⟨F, d, hF, rfl⟩, hzxF, hFsub⟩ :=
        (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_multiProj ι r)).mp
          hVS zxRaw (by have : (⟨zxRaw, hzxAmb⟩ : IncidenceAmbient X r) ∈ Subtype.val ⁻¹' VS := hVSeq.symm ▸ (hnotS : (⟨zxRaw, hzxAmb⟩ : IncidenceAmbient X r) ∈ Sᶜ); exact this)
      have hmem : F ∈ P0 := by
        rintro _ ⟨_, ⟨z, hzC, rfl⟩, rfl⟩
        have hz0 : evalMultiProj z.1.1 F = 0 := Classical.not_not.mp fun hne =>
          (show z.1 ∈ Sᶜ from hVSeq ▸ hFsub hne) z.2
        have hsc := eval_multiHomogeneous_scale hF
          (fun a => (multiRep z.1.1 (a, idx0F a))⁻¹) (fun a i => multiRep z.1.1 (a, i))
        have harg : (fun k : Option (Fin r) × ι =>
            (multiRep z.1.1 (k.1, idx0F k.1))⁻¹ * multiRep z.1.1 k) = affMulti idx0F (sCont z) := by
          ext k; simp [affMulti, sCont, mul_comm]
        rw [harg] at hsc; change MvPolynomial.eval (affMulti idx0F (sCont z)) F = 0
        rw [hsc]; change _ * evalMultiProj z.1.1 F = 0; rw [hz0, mul_zero]
      have h0 : MvPolynomial.eval x F = 0 := hx _ hmem
      have hsc := eval_multiHomogeneous_scale hF cx (fun a i => multiRep zxRaw (a, i))
      have harg : x = fun k => cx k.1 * multiRep zxRaw (k.1, k.2) := funext hmr
      rw [harg, hsc] at h0
      exact hzxF ((mul_eq_zero.mp h0).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hcx_ne a)))
    let zx : S := ⟨⟨zxRaw, hzxAmb⟩, hzxS⟩
    have hzxC : zx ∈ Chart0 := fun a h0 =>
      one_ne_zero ((hx1 a).symm.trans (by rw [hmr (a, idx0F a), h0, mul_zero]))
    refine ⟨sCont zx, ⟨zx, hzxC, rfl⟩, ?_⟩
    ext k
    have hk := hmr k
    have hk0 := (hmr (k.1, idx0F k.1)).symm.trans (hx1 k.1)
    simp only [affMulti, sCont, zx]
    have h1 := hcx_ne k.1; have h2 := hzxC k.1
    calc multiRep zxRaw k * (multiRep zxRaw (k.1, idx0F k.1))⁻¹
        = (cx k.1 * multiRep zxRaw k) * (cx k.1 * multiRep zxRaw (k.1, idx0F k.1))⁻¹ := by
          field_simp [h1, h2]
      _ = x k := by rw [← hk, hk0, inv_one, mul_one]
  let ChartSv : Set Sv := {q | q.1.rep idx₀ ≠ 0}
  have hCSv_open : IsOpen ChartSv := by
    have heq : ChartSv = Subtype.val ⁻¹'
        {p : ProjSpace ι | MvPolynomial.eval p.rep (MvPolynomial.X idx₀) ≠ 0} := by
      ext q; simp [ChartSv]
    rw [heq]
    exact (isOpen_basic_proj (MvPolynomial.isHomogeneous_X ℂ idx₀)).preimage continuous_subtype_val
  let affProj : Sv → ι → ℂ := fun q i => q.1.rep i * (q.1.rep idx₀)⁻¹
  let PSv : Ideal RSv := MvPolynomial.vanishingIdeal ℂ (affProj '' ChartSv)
  have hPSv_prime : PSv.IsPrime := by
    refine ⟨fun htop => ?_, fun {G₁ G₂} h12 => ?_⟩
    · have h1 : (1 : RSv) ∈ PSv := htop ▸ Submodule.mem_top
      have hzS_Sv : π zS ∈ ChartSv := hzS_C0 none
      exact one_ne_zero (by simpa using h1 _ ⟨π zS, hzS_Sv, rfl⟩ : (1 : ℂ) = 0)
    · by_contra hnor; push Not at hnor; rcases hnor with ⟨hn1, hn2⟩
      have hex : ∀ G : RSv, G ∉ PSv →
          ∃ q ∈ ChartSv, MvPolynomial.eval q.1.rep (homogenizeProj idx₀ G) ≠ 0 := by
        intro G hG; by_contra hall; push Not at hall; apply hG
        rintro _ ⟨q, hqC, rfl⟩
        have hev := eval_homogenizeProj idx₀ G q.1.rep hqC
        rw [hall q hqC] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hqC)
      obtain ⟨q₁, hq₁C, hq₁G⟩ := hex G₁ hn1
      obtain ⟨q₂, hq₂C, hq₂G⟩ := hex G₂ hn2
      obtain ⟨q₃, _, ⟨hq₃C, hq₃1⟩, ⟨_, hq₃2⟩⟩ := hSv_univ.2
        (ChartSv ∩ {q | MvPolynomial.eval q.1.rep (homogenizeProj idx₀ G₁) ≠ 0})
        (ChartSv ∩ {q | MvPolynomial.eval q.1.rep (homogenizeProj idx₀ G₂) ≠ 0})
        (hCSv_open.inter ((isOpen_basic_proj (isHomogeneous_homogenizeProj idx₀ G₁)).preimage continuous_subtype_val))
        (hCSv_open.inter ((isOpen_basic_proj (isHomogeneous_homogenizeProj idx₀ G₂)).preimage continuous_subtype_val))
        ⟨q₁, trivial, hq₁C, hq₁G⟩ ⟨q₂, trivial, hq₂C, hq₂G⟩
      have hnz : ∀ G, MvPolynomial.eval q₃.1.rep (homogenizeProj idx₀ G) ≠ 0 →
          MvPolynomial.eval (affProj q₃) G ≠ 0 := fun G hne h0 => hne <| by
        rw [eval_homogenizeProj idx₀ G q₃.1.rep hq₃C]
        change _ * MvPolynomial.eval (affProj q₃) G = 0; rw [h0, mul_zero]
      have h0 := h12 _ ⟨q₃, hq₃C, rfl⟩
      rw [map_mul] at h0
      exact mul_ne_zero (hnz G₁ hq₃1) (hnz G₂ hq₃2) h0
  let _ : PSv.IsPrime := hPSv_prime
  let Achev := RSv ⧸ PSv
  let Bchev := Rbig ⧸ P0
  have _ : IsDomain Achev := (Ideal.Quotient.isDomain_iff_prime PSv).mpr hPSv_prime
  have hP0_ne_top : P0 ≠ ⊤ := fun htop => by
    have h1 : (1 : Rbig) ∈ P0 := htop ▸ Submodule.mem_top
    exact one_ne_zero (by simpa using h1 _ ⟨sCont zS, ⟨zS, hzS_C0, rfl⟩, rfl⟩ : (1 : ℂ) = 0)
  have _ : Nontrivial Bchev := Ideal.Quotient.nontrivial_iff.mpr hP0_ne_top
  let renNone : RSv →ₐ[ℂ] Rbig := MvPolynomial.rename (fun i : ι => ((none : Option (Fin r)), i))
  have hmap_PSv : ∀ G : RSv, renNone G ∈ P0 ↔ G ∈ PSv := by
    intro G; constructor
    · intro hG
      have hC0_open : IsOpen Chart0 := by
        have heq : Chart0 = ⋂ a : Option (Fin r),
            sCont ⁻¹' {z | evalMultiProj z (MvPolynomial.X (a, idx0F a)) ≠ 0} := by
          ext z; simp [Chart0, evalMultiProj, multiRep, sCont]
        rw [heq]
        exact isOpen_iInter_of_finite fun a =>
          (isOpen_basic_multiProj (isMultiHomogeneous_X a (idx0F a))).preimage hsCont
      have hvan_C0 : ∀ z ∈ Chart0, MvPolynomial.eval (π z).1.rep (homogenizeProj idx₀ G) = 0 := by
        intro z hzC
        rw [eval_homogenizeProj idx₀ G (π z).1.rep (hzC none)]
        have h0 := hG _ ⟨sCont z, ⟨z, hzC, rfl⟩, rfl⟩
        change MvPolynomial.eval _ (MvPolynomial.rename _ G) = 0 at h0
        rw [MvPolynomial.eval_rename] at h0
        have harg : (affMulti idx0F (sCont z) ∘ fun i : ι => ((none : Option (Fin r)), i)) =
            fun i => (π z).1.rep i * ((π z).1.rep idx₀)⁻¹ := rfl
        rw [harg] at h0; rw [h0, mul_zero]
      have hvan_S : ∀ z : S, MvPolynomial.eval (π z).1.rep (homogenizeProj idx₀ G) = 0 :=
        fun z => by
          by_contra hne
          obtain ⟨z', _, hz'C, hz'G⟩ := hS_univ.2 Chart0
            {w | MvPolynomial.eval (π w).1.rep (homogenizeProj idx₀ G) ≠ 0} hC0_open
            (((isOpen_basic_proj (isHomogeneous_homogenizeProj idx₀ G)).preimage
              continuous_subtype_val).preimage (continuous_secantMap X r))
            ⟨zS, trivial, hzS_C0⟩ ⟨z, trivial, hne⟩
          exact hz'G (hvan_C0 z' hz'C)
      have hvan_Sv : ∀ q : Sv, MvPolynomial.eval q.1.rep (homogenizeProj idx₀ G) = 0 := by
        intro q
        have hcl := closure_minimal
          (s := (fun z : IncidenceAmbient X r => z.1.2) '' S)
          (t := {p : ProjSpace ι | MvPolynomial.eval p.rep (homogenizeProj idx₀ G) = 0})
          (by rintro _ ⟨z, hzS, rfl⟩; exact hvan_S ⟨z, hzS⟩)
          (isClosed_zero_proj (isHomogeneous_homogenizeProj idx₀ G))
        exact hcl q.2
      rintro _ ⟨q, hqC, rfl⟩
      have hev := eval_homogenizeProj idx₀ G q.1.rep hqC
      rw [hvan_Sv q] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hqC)
    · rintro hG _ ⟨_, ⟨z, hzC, rfl⟩, rfl⟩
      change MvPolynomial.eval _ (MvPolynomial.rename _ G) = 0
      rw [MvPolynomial.eval_rename]
      exact hG _ ⟨π z, hzC none, rfl⟩
  let fChev : Achev →+* Bchev := Ideal.Quotient.lift PSv
    ((Ideal.Quotient.mk P0).comp renNone.toRingHom)
    (fun G hG => Ideal.Quotient.eq_zero_iff_mem.mpr ((hmap_PSv G).mpr hG))
  have hfChev_inj : Function.Injective fChev := by
    intro a b hab
    rcases Ideal.Quotient.mk_surjective a with ⟨Ga, rfl⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨Gb, rfl⟩
    refine Ideal.Quotient.eq.mpr ((hmap_PSv (Ga - Gb)).mp ?_)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub]
    exact sub_eq_zero.mpr hab
  have hfChev_fp : fChev.FinitePresentation := by
    have _ : IsNoetherianRing RSv := MvPolynomial.isNoetherianRing
    have _ : IsNoetherianRing Achev := Ideal.Quotient.isNoetherianRing PSv
    have hft : fChev.FiniteType := by
      let _ : Algebra Achev Bchev := fChev.toAlgebra
      change Algebra.FiniteType Achev Bchev
      refine ⟨⟨Finset.univ.image fun k : Option (Fin r) × ι =>
        Ideal.Quotient.mk P0 (MvPolynomial.X k), eq_top_iff.mpr ?_⟩⟩
      have hmem_ad : ∀ F : Rbig, Ideal.Quotient.mk P0 F ∈
          Algebra.adjoin Achev ((Finset.univ.image fun k : Option (Fin r) × ι =>
            Ideal.Quotient.mk P0 (MvPolynomial.X k) : Finset Bchev) : Set Bchev) := fun F => by
        induction F using MvPolynomial.induction_on with
        | C c =>
          have hc : Ideal.Quotient.mk P0 (MvPolynomial.C c) =
              fChev (Ideal.Quotient.mk PSv (MvPolynomial.C c)) := by
            change _ = Ideal.Quotient.mk P0 (MvPolynomial.rename _ (MvPolynomial.C c))
            rw [MvPolynomial.rename_C]
          rw [hc]; exact Subalgebra.algebraMap_mem _ _
        | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
        | mul_X p k hp =>
          rw [map_mul]
          exact Subalgebra.mul_mem _ hp
            (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
      intro b _; rcases Ideal.Quotient.mk_surjective b with ⟨F, rfl⟩; exact hmem_ad F
    let _ : Algebra Achev Bchev := fChev.toAlgebra
    exact Algebra.FinitePresentation.of_finiteType.mp hft
  obtain ⟨gChev, hgChev_ne, hgChev_sub⟩ :=
    MO115639Sec5Alg.exists_basicOpen_subset_range_comap fChev hfChev_inj hfChev_fp
  rcases Ideal.Quotient.mk_surjective gChev with ⟨Gchev, rfl⟩
  have hGchev_not : Gchev ∉ PSv := fun h => hgChev_ne (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let U₂ : Set Sv := ChartSv ∩ {q | MvPolynomial.eval q.1.rep (homogenizeProj idx₀ Gchev) ≠ 0}
  have hU₂_open : IsOpen U₂ := hCSv_open.inter
    ((isOpen_basic_proj (isHomogeneous_homogenizeProj idx₀ Gchev)).preimage continuous_subtype_val)
  have hU₂_ne : U₂.Nonempty := by
    by_contra hem
    apply hGchev_not
    rintro _ ⟨q, hqC, rfl⟩
    have h0 : MvPolynomial.eval q.1.rep (homogenizeProj idx₀ Gchev) = 0 :=
      Classical.not_not.mp fun hne => hem ⟨q, hqC, hne⟩
    rw [eval_homogenizeProj idx₀ Gchev q.1.rep hqC] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hqC)
  have hU₂_surj : ∀ q ∈ U₂, (π ⁻¹' {q}).Nonempty := by
    rintro q ⟨hqC, hqG⟩
    have hevG : MvPolynomial.eval (affProj q) Gchev ≠ 0 := fun h0 => hqG <| by
      rw [eval_homogenizeProj idx₀ Gchev q.1.rep hqC]
      change _ * MvPolynomial.eval (affProj q) Gchev = 0; rw [h0, mul_zero]
    let evA : Achev →+* ℂ := Ideal.Quotient.lift PSv (MvPolynomial.eval (affProj q))
      (fun F hF => hF _ ⟨q, hqC, rfl⟩)
    have hevA_surj : Function.Surjective evA := fun c =>
      ⟨Ideal.Quotient.mk PSv (MvPolynomial.C c), MvPolynomial.eval_C c⟩
    let mq : Ideal Achev := RingHom.ker evA
    have hmq_prime : mq.IsPrime := (RingHom.ker_isMaximal_of_surjective evA hevA_surj).isPrime
    have hmq_bo : (⟨mq, hmq_prime⟩ : PrimeSpectrum Achev) ∈
        PrimeSpectrum.basicOpen (Ideal.Quotient.mk PSv Gchev) := hevG
    obtain ⟨pB, hpB_eq⟩ := hgChev_sub hmq_bo
    obtain ⟨mB, hmB_max, hpB_le⟩ := pB.asIdeal.exists_le_maximal pB.isPrime.ne_top
    let J : Ideal Rbig := Ideal.comap (Ideal.Quotient.mk P0) mB
    have hJ_ne_top : J ≠ ⊤ := fun htop => hmB_max.ne_top
      (Ideal.eq_top_of_isUnit_mem mB (show Ideal.Quotient.mk P0 1 ∈ mB from show (1 : Rbig) ∈ J from htop ▸ Submodule.mem_top) isUnit_one)
    have hP0_le_J : P0 ≤ J := fun F hF => by
      change Ideal.Quotient.mk P0 F ∈ mB
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hF]; exact mB.zero_mem
    -- Hilbert Weak Nullstellensatz: `zeroLocus ℂ J` is nonempty!
    have hzl_ne : (MvPolynomial.zeroLocus ℂ J).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      have h1 : (1 : Rbig) ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) := by
        rw [hem]; intro _ h; exact False.elim h
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J] at h1
      rcases h1 with ⟨n, hn⟩
      rw [one_pow] at hn
      exact hJ_ne_top (Ideal.eq_top_of_isUnit_mem J hn isUnit_one)
    obtain ⟨x, hxJ⟩ := hzl_ne
    have hxP0 : x ∈ MvPolynomial.zeroLocus ℂ P0 := fun F hF => hxJ F (hP0_le_J hF)
    obtain ⟨_, ⟨z, hzC, rfl⟩, hzx⟩ := hclosed_aff0 x hxP0
    refine ⟨z, Subtype.ext ?_⟩
    -- For every `i : ι`, `X (none, i) - C (affProj q i) ∈ J`, so `affMulti z (none, i) = affProj q i`!
    have hcoord : ∀ i : ι, affMulti idx0F (sCont z) (none, i) = affProj q i := fun i => by
      have hmq_i : Ideal.Quotient.mk PSv (MvPolynomial.X i - MvPolynomial.C (affProj q i)) ∈ mq := by
        change MvPolynomial.eval (affProj q) (MvPolynomial.X i - MvPolynomial.C (affProj q i)) = 0
        simp
      have hpB_i : fChev (Ideal.Quotient.mk PSv (MvPolynomial.X i - MvPolynomial.C (affProj q i))) ∈
          pB.asIdeal := by
        have : Ideal.comap fChev pB.asIdeal = mq := congrArg PrimeSpectrum.asIdeal hpB_eq
        rwa [← this] at hmq_i
      have hJ_i : (MvPolynomial.X (none, i) - MvPolynomial.C (affProj q i) : Rbig) ∈ J := by
        have hfeq : fChev (Ideal.Quotient.mk PSv (MvPolynomial.X i - MvPolynomial.C (affProj q i))) =
            Ideal.Quotient.mk P0 (MvPolynomial.X (none, i) - MvPolynomial.C (affProj q i)) := by
          change Ideal.Quotient.mk P0 (MvPolynomial.rename _ (_ - _)) = _
          rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]
        change Ideal.Quotient.mk P0 _ ∈ mB
        rw [← hfeq]; exact hpB_le hpB_i
      rw [hzx]; exact sub_eq_zero.mp (by simpa using hxJ _ hJ_i)
    rw [proj_eq_iff_proportional]
    intro i j
    have hi : z.1.1.2.rep i * (z.1.1.2.rep idx₀)⁻¹ = q.1.rep i * (q.1.rep idx₀)⁻¹ := hcoord i
    have hj : z.1.1.2.rep j * (z.1.1.2.rep idx₀)⁻¹ = q.1.rep j * (q.1.rep idx₀)⁻¹ := hcoord j
    have hz0 : z.1.1.2.rep idx₀ ≠ 0 := hzC none
    have hri : z.1.1.2.rep i = q.1.rep i * (q.1.rep idx₀)⁻¹ * z.1.1.2.rep idx₀ := by
      rw [← hi]; field_simp [hz0]
    have hrj : z.1.1.2.rep j = q.1.rep j * (q.1.rep idx₀)⁻¹ * z.1.1.2.rep idx₀ := by
      rw [← hj]; field_simp [hz0]
    change z.1.1.2.rep i * q.1.rep j = z.1.1.2.rep j * q.1.rep i
    rw [hri, hrj]; ring
  exact ⟨U₂, hU₂_open, hU₂_ne, hU₂_surj⟩

/-- **Open Terracini-Nondegenerate Locus**: given a full-rank Terracini basepoint `zS ∈ S^r(X)`
with witness `r`-minor `σ` and witness Terracini minor `ω`, there is a Zariski-open subset `W ⊆ S^r(X)`
containing `zS` such that every `z ∈ W` admits nonzero affine scaling weights and every fiber of
`π` contained in `W` is finite. -/
private lemma exists_open_terracini_locus {n₁ n₂ n₃ r : ℕ} (hr : 0 < r)
    (u : Fin r → Fin (n₁ + 1) → ℂ) (v : Fin r → Fin (n₂ + 1) → ℂ)
    (w : Fin r → Fin (n₃ + 1) → ℂ)
    (hu0 : ∀ a, u a 0 ≠ 0) (hv0 : ∀ a, v a 0 = 1) (hw0 : ∀ a, w a 0 = 1)
    (hterr : LinearIndependent ℂ (terrBasis u v w)) :
    letI := projZariskiTopology (SegreIdx n₁ n₂ n₃)
    letI := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
    ∀ (hx_ne : ∀ a : Fin r, pureTensor (u a) (v a) (w a) ≠ 0)
      (hT_ne : (∑ a : Fin r, pureTensor (u a) (v a) (w a)) ≠ 0)
      (hzAmb : (fun a => Projectivization.mk ℂ (pureTensor (u a) (v a) (w a)) (hx_ne a),
        Projectivization.mk ℂ (∑ a : Fin r, pureTensor (u a) (v a) (w a)) hT_ne) ∈
        IncidenceAmbient (tripleSegre n₁ n₂ n₃) r)
      (hzS_mem : (⟨(fun a => Projectivization.mk ℂ (pureTensor (u a) (v a) (w a)) (hx_ne a),
        Projectivization.mk ℂ (∑ a : Fin r, pureTensor (u a) (v a) (w a)) hT_ne), hzAmb⟩ :
        IncidenceAmbient (tripleSegre n₁ n₂ n₃) r) ∈
        abstractSecantVariety (tripleSegre n₁ n₂ n₃) r),
      ∃ W : Set (abstractSecantVariety (tripleSegre n₁ n₂ n₃) r),
        IsOpen W ∧
        (⟨⟨(fun a => Projectivization.mk ℂ (pureTensor (u a) (v a) (w a)) (hx_ne a),
          Projectivization.mk ℂ (∑ a : Fin r, pureTensor (u a) (v a) (w a)) hT_ne), hzAmb⟩,
          hzS_mem⟩ : abstractSecantVariety (tripleSegre n₁ n₂ n₃) r) ∈ W ∧
        (∀ z ∈ W, (∀ a : Fin r, (z.1.1.1 a).rep (0, 0, 0) ≠ 0) ∧
          ∃ cz : Fin r → ℂ, (∀ a, cz a ≠ 0) ∧
            z.1.1.2.rep = ∑ a : Fin r, cz a • (z.1.1.1 a).rep) ∧
        (∀ q : secantVariety (tripleSegre n₁ n₂ n₃) r,
          secantMap (tripleSegre n₁ n₂ n₃) r ⁻¹' {q} ⊆ W →
          (secantMap (tripleSegre n₁ n₂ n₃) r ⁻¹' {q}).Finite) := by
  classical
  let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
  let _ := multiProjZariskiTopology (SegreIdx n₁ n₂ n₃) r
  let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
  intro hx_ne hT_ne hzAmb hzS_mem
  let ι := SegreIdx n₁ n₂ n₃
  let X := tripleSegre n₁ n₂ n₃
  let S := abstractSecantVariety X r
  let Sv := secantVariety X r
  let π := secantMap X r
  let β := TerrParam n₁ n₂ n₃ r
  let z000 : ι := (0, 0, 0)
  have _ : TopologicalSpace.NoetherianSpace ((Fin r → ProjSpace ι) × ProjSpace ι) :=
    noetherianSpace_multiProj ι r
  have _ : TopologicalSpace.NoetherianSpace S := inferInstance
  let xVec : Fin r → ι → ℂ := fun a => pureTensor (u a) (v a) (w a)
  let T : ι → ℂ := ∑ a : Fin r, xVec a
  have hx_li : LinearIndependent ℂ xVec := linIndep_pureTensor_of_terrBasis hu0 hterr
  let zRaw : (Fin r → ProjSpace ι) × ProjSpace ι :=
    (fun a => Projectivization.mk ℂ (xVec a) (hx_ne a), Projectivization.mk ℂ T hT_ne)
  let zS : S := ⟨⟨zRaw, hzAmb⟩, hzS_mem⟩
  choose sx hsx_ne hsx using fun a : Fin r => proj_mk_rep_scale (hx_ne a)
  obtain ⟨sq, hsq_ne, hsq⟩ := proj_mk_rep_scale hT_ne
  obtain ⟨σ, hdet_σ⟩ := exists_submatrix_det_ne_zero xVec hx_li
  obtain ⟨ω, hdet_ω⟩ := exists_submatrix_det_ne_zero (terrBasis u v w) hterr
  -- Substep A: Open Terracini-nondegenerate locus `W ⊆ S` with finite fibers.
  let Mpoly : Matrix (Fin r) (Fin r) (MvPolynomial (Option (Fin r) × ι) ℂ) :=
    Matrix.of fun a b => MvPolynomial.X (some a, σ b)
  let detPoly := Mpoly.det
  let prodZ0 : MvPolynomial (Option (Fin r) × ι) ℂ :=
    ∏ a : Fin r, MvPolynomial.X (some a, z000)
  let d1 : Option (Fin r) → ℕ := fun x => Option.casesOn x 0 (fun _ => 1)
  let eOpt : Option (Fin r) → Option (Fin r) → ℕ := fun a x => if x = a then 1 else 0
  have hdet_mh : IsMultiHomogeneous detPoly d1 := isMultiHomogeneous_det_factors σ
  have hprod_mh : IsMultiHomogeneous prodZ0 d1 := by
    have hp := isMultiHomogeneous_prod Finset.univ
      (fun a : Fin r => (MvPolynomial.X (some a, z000) : MvPolynomial _ ℂ))
      (fun a => eOpt (some a)) (fun a _ => isMultiHomogeneous_X (some a) z000)
    have hd : (∑ a : Fin r, eOpt (some a)) = d1 := by ext (none | a) <;> simp [eOpt, d1]
    rwa [hd] at hp
  have hadj_mh : ∀ a b : Fin r, IsMultiHomogeneous (Mpoly.adjugate b a)
      (fun x => if x = some a then 0 else d1 x) := by
    intro a b
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine isMultiHomogeneous_sum _ _ _ fun τp _ => ?_
    have hp := isMultiHomogeneous_prod Finset.univ
      (fun j : Fin r => Mpoly.updateRow a (Pi.single b 1) (τp j) j)
      (fun j x => if τp j = a then 0 else if x = some (τp j) then 1 else 0)
      (fun j _ => by
        by_cases hja : τp j = a
        · rw [hja]; simp only [Matrix.updateRow_self, Pi.single_apply, if_true]
          split_ifs
          · exact isMultiHomogeneous_one
          · intro m hm; simp at hm
        · simp only [Matrix.updateRow_ne hja, hja, if_false, Mpoly, Matrix.of_apply]
          exact isMultiHomogeneous_X (some (τp j)) (σ j))
    have hd : (∑ j : Fin r, fun x : Option (Fin r) =>
          if τp j = a then 0 else if x = some (τp j) then (1 : ℕ) else 0) =
        (fun x => if x = some a then 0 else d1 x) := by
      ext (none | c)
      · simp [d1]
      · simp only [Finset.sum_apply, Option.some.injEq, d1]
        by_cases hca : c = a
        · subst hca; rw [if_pos rfl]; refine Finset.sum_eq_zero fun j _ => ?_
          by_cases h : τp j = c <;> simp [h, Ne.symm]
        · rw [if_neg hca, Finset.sum_eq_single (τp.symm c)]
          · simp [hca]
          · intro j _ hj
            by_cases h1 : τp j = a
            · simp [h1]
            · simp [h1, show c ≠ τp j from fun h => hj (by rw [h, τp.symm_apply_apply])]
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [hd] at hp
    have hsm : (((Equiv.Perm.sign τp : ℤ) : MvPolynomial _ ℂ) *
        ∏ j : Fin r, Mpoly.updateRow a (Pi.single b 1) (τp j) j) =
        ((Equiv.Perm.sign τp : ℤ) : ℂ) •
          ∏ j : Fin r, Mpoly.updateRow a (Pi.single b 1) (τp j) j := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast]
    simpa only [hsm] using isMultiHomogeneous_smul _ hp
  let cAdjV : Fin r → MvPolynomial (Option (Fin r) × ι) ℂ := fun a =>
    ∑ b : Fin r, MvPolynomial.X (none, σ b) * Mpoly.adjugate b a
  let dcAdj : Fin r → Option (Fin r) → ℕ := fun a =>
    eOpt none + fun x => if x = some a then 0 else d1 x
  have hcAdjV_mh : ∀ a : Fin r, IsMultiHomogeneous (cAdjV a) (dcAdj a) := fun a =>
    isMultiHomogeneous_sum _ _ _ fun b _ =>
      isMultiHomogeneous_mul (isMultiHomogeneous_X none (σ b)) (hadj_mh a b)
  let tMat : Matrix β β (MvPolynomial (Option (Fin r) × ι) ℂ) := Matrix.of fun p q =>
    match p with
    | (a, Sum.inl i) =>
        MvPolynomial.C (if (ω q).1 = i then (1 : ℂ) else 0) *
          MvPolynomial.X (some a, (0, (ω q).2.1, 0)) *
          MvPolynomial.X (some a, (0, 0, (ω q).2.2))
    | (a, Sum.inr (Sum.inl j)) =>
        cAdjV a * MvPolynomial.X (some a, ((ω q).1, 0, 0)) *
          MvPolynomial.C (if (ω q).2.1 = j.succ then (1 : ℂ) else 0) *
          MvPolynomial.X (some a, (0, 0, (ω q).2.2))
    | (a, Sum.inr (Sum.inr k)) =>
        cAdjV a * MvPolynomial.X (some a, ((ω q).1, 0, 0)) *
          MvPolynomial.X (some a, (0, (ω q).2.1, 0)) *
          MvPolynomial.C (if (ω q).2.2 = k.succ then (1 : ℂ) else 0)
  let tRowDeg : β → Option (Fin r) → ℕ
    | (a, Sum.inl _) => 0 + eOpt (some a) + eOpt (some a)
    | (a, Sum.inr (Sum.inl _)) => dcAdj a + eOpt (some a) + 0 + eOpt (some a)
    | (a, Sum.inr (Sum.inr _)) => dcAdj a + eOpt (some a) + eOpt (some a) + 0
  have htDet_mh : IsMultiHomogeneous tMat.det (∑ p : β, tRowDeg p) :=
    isMultiHomogeneous_det_rows tMat tRowDeg fun p q => by
      rcases p with ⟨a, i | j | k⟩
      · exact isMultiHomogeneous_mul (isMultiHomogeneous_mul
          (isMultiHomogeneous_C _) (isMultiHomogeneous_X _ _)) (isMultiHomogeneous_X _ _)
      · exact isMultiHomogeneous_mul (isMultiHomogeneous_mul (isMultiHomogeneous_mul
          (hcAdjV_mh a) (isMultiHomogeneous_X _ _)) (isMultiHomogeneous_C _))
          (isMultiHomogeneous_X _ _)
      · exact isMultiHomogeneous_mul (isMultiHomogeneous_mul (isMultiHomogeneous_mul
          (hcAdjV_mh a) (isMultiHomogeneous_X _ _)) (isMultiHomogeneous_X _ _))
          (isMultiHomogeneous_C _)
  let sCont : S → (Fin r → ProjSpace ι) × ProjSpace ι := fun z => z.1.1
  have hsCont : Continuous sCont := continuous_subtype_val.comp continuous_subtype_val
  let W : Set S := {z | evalMultiProj z.1.1 prodZ0 ≠ 0 ∧ evalMultiProj z.1.1 detPoly ≠ 0 ∧
    (∀ a : Fin r, evalMultiProj z.1.1 (cAdjV a) ≠ 0) ∧ evalMultiProj z.1.1 tMat.det ≠ 0}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {z : S | evalMultiProj z.1.1 prodZ0 ≠ 0} :=
      (isOpen_basic_multiProj hprod_mh).preimage hsCont
    have h2 : IsOpen {z : S | evalMultiProj z.1.1 detPoly ≠ 0} :=
      (isOpen_basic_multiProj hdet_mh).preimage hsCont
    have h3 : IsOpen {z : S | ∀ a : Fin r, evalMultiProj z.1.1 (cAdjV a) ≠ 0} := by
      have heq : {z : S | ∀ a : Fin r, evalMultiProj z.1.1 (cAdjV a) ≠ 0} =
          ⋂ a : Fin r, sCont ⁻¹' {w | evalMultiProj w (cAdjV a) ≠ 0} := by ext z; simp [sCont]
      rw [heq]
      exact isOpen_iInter_of_finite fun a => (isOpen_basic_multiProj (hcAdjV_mh a)).preimage hsCont
    have h4 : IsOpen {z : S | evalMultiProj z.1.1 tMat.det ≠ 0} :=
      (isOpen_basic_multiProj htDet_mh).preimage hsCont
    exact h1.inter (h2.inter (h3.inter h4))
  -- Helper evaluating `prodZ0, detPoly, cAdjV, tMat` on any `z ∈ S` with `prodZ0 ≠ 0`, `detPoly ≠ 0`.
  have hcramer : ∀ (z : S), evalMultiProj z.1.1 detPoly ≠ 0 →
      ∃ c : Fin r → ℂ, z.1.1.2.rep = ∑ a : Fin r, c a • (z.1.1.1 a).rep ∧
        ∀ a, evalMultiProj z.1.1 (cAdjV a) = evalMultiProj z.1.1 detPoly * c a := by
    intro z hdet
    let rz : Fin r → ι → ℂ := fun a => (z.1.1.1 a).rep
    let Mz : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => rz a (σ b)
    have hMz : Mz.det = evalMultiProj z.1.1 detPoly := by
      unfold evalMultiProj detPoly; rw [mvPoly_eval_det]; congr 1; ext a b; simp [Mpoly, Mz, rz]
    have hMz_ne : Mz.det ≠ 0 := hMz ▸ hdet
    have hli_rz : LinearIndependent ℂ rz := by
      rw [Fintype.linearIndependent_iff]; intro c hc a
      have hvm : Mz.vecMul c = 0 := funext fun b => by
        simpa [Matrix.vecMul, dotProduct, Mz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          using congrFun hc (σ b)
      exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hMz_ne hvm) a
    have hopen := mem_openSecantIncidence_of_linIndep z.2 hli_rz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hopen.2
    refine ⟨c, hc.symm, fun a => ?_⟩
    have hvm : Mz.vecMul c = fun b => z.1.1.2.rep (σ b) := funext fun b => by
      simpa [Matrix.vecMul, dotProduct, Mz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using congrFun hc (σ b)
    let ev := MvPolynomial.eval (multiRep z.1.1)
    have hm : ev.mapMatrix Mpoly = Mz := by ext a' b'; simp [ev, Mpoly, Mz, rz, multiRep]
    have hadj : ∀ i j, ev (Mpoly.adjugate i j) = Mz.adjugate i j := fun i j => by
      rw [← hm]; exact congrFun (congrFun (RingHom.map_adjugate ev Mpoly) i) j
    have hev : evalMultiProj z.1.1 (cAdjV a) =
        (Mz.adjugate.vecMul (fun b => z.1.1.2.rep (σ b))) a := by
      change ev (cAdjV a) = _
      simp [cAdjV, map_sum, map_mul, hadj, Matrix.vecMul, dotProduct, ev, multiRep]
    rw [hev, ← hvm, Matrix.vecMul_vecMul, Matrix.mul_adjugate, ← hMz]
    simp [Matrix.vecMul_smul, Matrix.vecMul_one]
  -- Basepoint `zS ∈ W`!
  have hzS_prod : evalMultiProj zRaw prodZ0 ≠ 0 := by
    unfold evalMultiProj prodZ0; rw [map_prod, Finset.prod_ne_zero_iff]
    intro a _ h0
    have := congrFun (hsx a) z000
    simp only [z000, pureTensor, hv0 a, hw0 a, mul_one, Pi.smul_apply, smul_eq_mul] at this
    have h0' : (zRaw.1 a).rep (0, 0, 0) = 0 := by simpa [z000] using h0
    rw [h0', mul_zero] at this; exact hu0 a this
  have hzS_det : evalMultiProj zRaw detPoly ≠ 0 := by
    unfold evalMultiProj detPoly; rw [mvPoly_eval_det]
    let M0 : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => xVec a (σ b)
    have hm : M0 = Matrix.diagonal sx * Matrix.of (fun a b => (zRaw.1 a).rep (σ b)) := by
      ext a b; simpa [M0, Matrix.diagonal_mul] using congrFun (hsx a) (σ b)
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_mul] at hd
    refine fun h0 => hdet_σ ?_
    have h0' : (Matrix.of fun a b => (zRaw.1 a).rep (σ b)).det = 0 := by
      convert h0 using 2; ext a b; simp [Mpoly]
    change M0.det = 0; rw [hd, h0', mul_zero]
  have hzS_W : zS ∈ W := by
    obtain ⟨cz, hcz_eq, hcz_adj⟩ := hcramer zS hzS_det
    -- Identify `cz a = sq⁻¹ * sx a` by linear independence of `(zRaw.1 a).rep`!
    have hcz_val : ∀ a, cz a = sq⁻¹ * sx a := by
      have hT2 : ∑ a : Fin r, (sq⁻¹ * sx a) • (zRaw.1 a).rep = zRaw.2.rep := by
        ext idx
        have hqi : T idx = sq * zRaw.2.rep idx := congrFun hsq idx
        simp only [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hqi ⊢
        calc (∑ a, sq⁻¹ * sx a * (zRaw.1 a).rep idx)
            = sq⁻¹ * ∑ a, xVec a idx := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [show xVec a idx = sx a * (zRaw.1 a).rep idx from congrFun (hsx a) idx]; ring
          _ = sq⁻¹ * (sq * zRaw.2.rep idx) := by rw [hqi]
          _ = zRaw.2.rep idx := by field_simp [hsq_ne]
      have hdiff : ∑ a : Fin r, ((cz a - sq⁻¹ * sx a) * (sx a)⁻¹) • xVec a = 0 := by
        have h1 : ∀ a, ((cz a - sq⁻¹ * sx a) * (sx a)⁻¹) • xVec a =
            (cz a - sq⁻¹ * sx a) • (zRaw.1 a).rep := fun a => by
          have hx_eq : xVec a = sx a • (zRaw.1 a).rep := hsx a
          rw [hx_eq, smul_smul]; congr 1; field_simp [hsx_ne a]
        simp only [h1, sub_smul, Finset.sum_sub_distrib]; rw [← hcz_eq, hT2, sub_self]
      intro a
      have h0 := (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hx_li _ hdiff a)).resolve_right
        (inv_ne_zero (hsx_ne a))
      exact sub_eq_zero.mp h0
    have hzS_cadj : ∀ a, evalMultiProj zRaw (cAdjV a) ≠ 0 := fun a => by
      change evalMultiProj zS.1.1 (cAdjV a) ≠ 0
      rw [hcz_adj a, hcz_val a]
      exact mul_ne_zero hzS_det (mul_ne_zero (inv_ne_zero hsq_ne) (hsx_ne a))
    refine ⟨hzS_prod, hzS_det, hzS_cadj, ?_⟩
    change evalMultiProj zRaw tMat.det ≠ 0
    unfold evalMultiProj; rw [mvPoly_eval_det]
    let rowScale : β → ℂ
      | (a, Sum.inl _) => ((sx a)⁻¹ * u a 0) ^ 2
      | (a, Sum.inr _) => evalMultiProj zRaw detPoly * sq⁻¹ * (sx a)⁻¹ * u a 0
    have hsc_ne : ∀ p : β, rowScale p ≠ 0 := by
      rintro ⟨a, _ | _ | _⟩
      · exact pow_ne_zero 2 (mul_ne_zero (inv_ne_zero (hsx_ne a)) (hu0 a))
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hzS_det (inv_ne_zero hsq_ne))
          (inv_ne_zero (hsx_ne a))) (hu0 a)
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hzS_det (inv_ne_zero hsq_ne))
          (inv_ne_zero (hsx_ne a))) (hu0 a)
    have hrep_a : ∀ a idx, (zRaw.1 a).rep idx = (sx a)⁻¹ * xVec a idx := fun a idx => by
      have hxi : xVec a idx = sx a * (zRaw.1 a).rep idx := congrFun (hsx a) idx
      rw [hxi]; field_simp [hsx_ne a]
    have hmat : (Matrix.of fun p q : β =>
          MvPolynomial.eval (fun k : Option (Fin r) × ι =>
            Option.casesOn k.1 zRaw.2.rep (fun a => (zRaw.1 a).rep) k.2) (tMat p q)) =
        Matrix.diagonal rowScale * Matrix.of (fun p q : β => terrBasis u v w p (ω q)) := by
      ext ⟨a, i | j | k⟩ q
      · simp only [tMat, Matrix.of_apply, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.diagonal_mul, rowScale, terrBasis, pureTensor, hrep_a, xVec, hv0 a, hw0 a]
        ring
      · have hca : evalMultiProj zRaw (cAdjV a) =
            evalMultiProj zRaw detPoly * (sq⁻¹ * sx a) := (hcz_adj a).trans (by rw [hcz_val a])
        simp only [Matrix.of_apply, tMat, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        change evalMultiProj zRaw (cAdjV a) * (zRaw.1 a).rep ((ω q).1, 0, 0) *
            (if (ω q).2.1 = j.succ then 1 else 0) * (zRaw.1 a).rep (0, 0, (ω q).2.2) = _
        simp only [hca, hrep_a, xVec, pureTensor, hv0 a, hw0 a, Matrix.diagonal_mul,
          Matrix.of_apply, rowScale, terrBasis]
        field_simp [hsx_ne a]
      · have hca : evalMultiProj zRaw (cAdjV a) =
            evalMultiProj zRaw detPoly * (sq⁻¹ * sx a) := (hcz_adj a).trans (by rw [hcz_val a])
        simp only [Matrix.of_apply, tMat, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        change evalMultiProj zRaw (cAdjV a) * (zRaw.1 a).rep ((ω q).1, 0, 0) *
            (zRaw.1 a).rep (0, (ω q).2.1, 0) * (if (ω q).2.2 = k.succ then 1 else 0) = _
        simp only [hca, hrep_a, xVec, pureTensor, hv0 a, hw0 a, Matrix.diagonal_mul,
          Matrix.of_apply, rowScale, terrBasis]
        field_simp [hsx_ne a]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => hsc_ne p) hdet_ω
  -- Every `z ∈ W` is isolated in its fiber `π ⁻¹' {π z}`!
  have hW_iso : ∀ z ∈ W,
      IsOpen ({(⟨z, rfl⟩ : π ⁻¹' {π z})} : Set (π ⁻¹' {π z})) := by
    rintro z ⟨hzP0, hzDet, hzCadj, hzTdet⟩
    let rz : Fin r → ι → ℂ := fun a => (z.1.1.1 a).rep
    have hd0 : ∀ a, rz a z000 ≠ 0 := fun a => by
      have hp : evalMultiProj z.1.1 prodZ0 = ∏ b : Fin r, rz b z000 := by
        unfold evalMultiProj prodZ0; simp [rz]
      exact (Finset.prod_ne_zero_iff.mp (hp ▸ hzP0)) a (Finset.mem_univ a)
    obtain ⟨cz, hcz_eq, hcz_adj⟩ := hcramer z hzDet
    have hcz_ne : ∀ a, cz a ≠ 0 := fun a h0 => hzCadj a (by rw [hcz_adj a, h0, mul_zero])
    let uz : Fin r → Fin (n₁ + 1) → ℂ := fun a i => cz a * rz a (i, 0, 0)
    let vz : Fin r → Fin (n₂ + 1) → ℂ := fun a j => rz a (0, j, 0) * (rz a z000)⁻¹
    let wz : Fin r → Fin (n₃ + 1) → ℂ := fun a k => rz a (0, 0, k) * (rz a z000)⁻¹
    have huz0 : ∀ a, uz a 0 ≠ 0 := fun a => mul_ne_zero (hcz_ne a) (hd0 a)
    have hvz0 : ∀ a, vz a 0 = 1 := fun a => mul_inv_cancel₀ (hd0 a)
    have hwz0 : ∀ a, wz a 0 = 1 := fun a => mul_inv_cancel₀ (hd0 a)
    have hpt_eq : ∀ a, pureTensor (uz a) (vz a) (wz a) = cz a • rz a := fun a => by
      rcases z.1.2 a with ⟨ua, va, wa, hseg⟩
      have hr : ∀ idx, rz a idx = ua idx.1 * va idx.2.1 * wa idx.2.2 :=
        fun idx => (congrFun hseg idx).symm
      have hda := hd0 a; simp only [hr, z000] at hda
      have hua : ua 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hda)
      have hva : va 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hda)
      have hwa : wa 0 ≠ 0 := right_ne_zero_of_mul hda
      ext ⟨i, j, k⟩
      simp only [pureTensor, uz, vz, wz, hr, z000, Pi.smul_apply, smul_eq_mul]
      field_simp [hua, hva, hwa]
    have hterr_z : LinearIndependent ℂ (terrBasis uz vz wz) := by
      let rowSc : β → ℂ
        | (a, Sum.inl _) => (rz a z000) ^ 2
        | (a, Sum.inr _) => evalMultiProj z.1.1 detPoly * rz a z000
      let Bz : Matrix β β ℂ := Matrix.of fun p q => terrBasis uz vz wz p (ω q)
      have hmat : (Matrix.of fun p q : β => evalMultiProj z.1.1 (tMat p q)) =
          Matrix.diagonal rowSc * Bz := by
        ext ⟨a, i | j | k⟩ q
        · simp only [Matrix.of_apply, evalMultiProj, tMat, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X]
          change (if (ω q).1 = i then 1 else 0) * rz a (0, (ω q).2.1, 0) *
              rz a (0, 0, (ω q).2.2) = _
          simp only [Matrix.diagonal_mul, rowSc, Bz, Matrix.of_apply, terrBasis, pureTensor,
            vz, wz]
          have := hd0 a; field_simp [this]
        · simp only [Matrix.of_apply, tMat]; unfold evalMultiProj
          simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          change evalMultiProj z.1.1 (cAdjV a) * rz a ((ω q).1, 0, 0) *
              (if (ω q).2.1 = j.succ then 1 else 0) * rz a (0, 0, (ω q).2.2) = _
          simp only [hcz_adj a, Matrix.diagonal_mul, rowSc, Bz, Matrix.of_apply, terrBasis,
            pureTensor, uz, wz]
          have := hd0 a; field_simp [this]
        · simp only [Matrix.of_apply, tMat]; unfold evalMultiProj
          simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          change evalMultiProj z.1.1 (cAdjV a) * rz a ((ω q).1, 0, 0) *
              rz a (0, (ω q).2.1, 0) * (if (ω q).2.2 = k.succ then 1 else 0) = _
          simp only [hcz_adj a, Matrix.diagonal_mul, rowSc, Bz, Matrix.of_apply, terrBasis,
            pureTensor, uz, vz]
          have := hd0 a; field_simp [this]
      have hBz_ne : Bz.det ≠ 0 := fun h0 => hzTdet <| by
        unfold evalMultiProj; rw [mvPoly_eval_det]
        change (Matrix.of fun p q => evalMultiProj z.1.1 (tMat p q)).det = 0
        rw [hmat, Matrix.det_mul, h0, mul_zero]
      rw [Fintype.linearIndependent_iff]; intro c hc p
      have hvm : Bz.vecMul c = 0 := funext fun q => by
        simpa [Matrix.vecMul, dotProduct, Bz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          using congrFun hc (ω q)
      exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hBz_ne hvm) p
    obtain ⟨hx_ne', hT_ne', hzAmb', hzOpen', _, hiso'⟩ :=
      isolated_component_of_terrBasis hr uz vz wz huz0 hvz0 hwz0 hterr_z
    let zS' : S := ⟨⟨(fun a => Projectivization.mk ℂ _ (hx_ne' a),
      Projectivization.mk ℂ _ hT_ne'), hzAmb'⟩, subset_closure hzOpen'⟩
    have hz_eq : zS' = z := by
      apply Subtype.ext; apply Subtype.ext; refine Prod.ext (funext fun a => ?_) ?_
      · rw [← Projectivization.mk_rep (z.1.1.1 a)]
        change Projectivization.mk ℂ (pureTensor (uz a) (vz a) (wz a)) _ = _
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (cz a) (hcz_ne a), (hpt_eq a).symm⟩
      · have hsum_eq : (∑ a : Fin r, pureTensor (uz a) (vz a) (wz a)) = z.1.1.2.rep := by
          simp only [hpt_eq]; exact hcz_eq.symm
        rw [← Projectivization.mk_rep z.1.1.2]
        change Projectivization.mk ℂ (∑ a, pureTensor (uz a) (vz a) (wz a)) _ = _
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨1, by simp [hsum_eq]⟩
    rcases isOpen_induced_iff.mp hiso' with ⟨V, hV, hVeq⟩
    refine isOpen_induced_iff.mpr ⟨V, hV, ?_⟩
    ext ⟨w, hw⟩
    have hw' : π w = π zS' := by rw [hz_eq]; exact hw
    have hiff := Set.ext_iff.mp hVeq ⟨w, hw'⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hiff ⊢
    exact ⟨fun h => Subtype.ext ((congrArg Subtype.val (hiff.mp h)).trans hz_eq),
      fun h => hiff.mpr (Subtype.ext ((congrArg Subtype.val h).trans hz_eq.symm))⟩
  have hW_fin : ∀ q : Sv, π ⁻¹' {q} ⊆ W → (π ⁻¹' {q}).Finite := by
    intro q hsub
    have _ : TopologicalSpace.NoetherianSpace (π ⁻¹' {q}) := inferInstance
    have _ : Finite (π ⁻¹' {q}) := finite_of_noetherian_of_isOpen_singleton fun ⟨z, hz⟩ => by
      have ho := hW_iso z (hsub hz)
      have hq : π z = q := hz
      rcases isOpen_induced_iff.mp ho with ⟨V, hV, hVeq⟩
      refine isOpen_induced_iff.mpr ⟨V, hV, ?_⟩
      ext ⟨w, hw⟩
      have hw' : π w = π z := by rw [hq]; exact hw
      have hiff := Set.ext_iff.mp hVeq ⟨w, hw'⟩
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff] using hiff
    exact Set.toFinite _
  refine ⟨W, hW_open, hzS_W, ?_, hW_fin⟩
  rintro z ⟨hzP0, hzDet, hzCadj, _⟩
  refine ⟨fun a => ?_, ?_⟩
  · have hp : evalMultiProj z.1.1 prodZ0 = ∏ b : Fin r, (z.1.1.1 b).rep z000 := by
      unfold evalMultiProj prodZ0; simp
    exact (Finset.prod_ne_zero_iff.mp (hp ▸ hzP0)) a (Finset.mem_univ a)
  · obtain ⟨cz, hcz_eq, hcz_adj⟩ := hcramer z hzDet
    exact ⟨cz, fun a h0 => hzCadj a (by rw [hcz_adj a, h0, mul_zero]), hcz_eq⟩

/-- **Theorem (Generic Finiteness of the Secant Map from Full Terracini Rank)**:
if `T = ∑ a : Fin r, u_a ⊗ v_a ⊗ w_a` has `u_a 0 ≠ 0`, `v_a 0 = w_a 0 = 1`, and `terrBasis u v w`
is `ℂ`-linearly independent, then `secantMap (tripleSegre n₁ n₂ n₃) r` is generically finite-to-one. -/
theorem isGenericallyFinite_of_terrBasis {n₁ n₂ n₃ r : ℕ} (hr : 0 < r)
    (u : Fin r → Fin (n₁ + 1) → ℂ) (v : Fin r → Fin (n₂ + 1) → ℂ)
    (w : Fin r → Fin (n₃ + 1) → ℂ)
    (hu0 : ∀ a, u a 0 ≠ 0) (hv0 : ∀ a, v a 0 = 1) (hw0 : ∀ a, w a 0 = 1)
    (hterr : LinearIndependent ℂ (terrBasis u v w)) :
    letI := projZariskiTopology (SegreIdx n₁ n₂ n₃)
    letI := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
    IsGenericallyFinite (secantMap (tripleSegre n₁ n₂ n₃) r) := by
  classical
  let _ := projZariskiTopology (SegreIdx n₁ n₂ n₃)
  let _ := multiProjZariskiTopology (SegreIdx n₁ n₂ n₃) r
  let _ := incidenceAmbientTopology (tripleSegre n₁ n₂ n₃) r
  let ι := SegreIdx n₁ n₂ n₃
  let X := tripleSegre n₁ n₂ n₃
  let S := abstractSecantVariety X r
  let Sv := secantVariety X r
  let π := secantMap X r
  let β := TerrParam n₁ n₂ n₃ r
  let z000 : ι := (0, 0, 0)
  have _ : TopologicalSpace.NoetherianSpace ((Fin r → ProjSpace ι) × ProjSpace ι) :=
    noetherianSpace_multiProj ι r
  have _ : TopologicalSpace.NoetherianSpace S := inferInstance
  have _ : TopologicalSpace.NoetherianSpace (ProjSpace ι) := noetherianSpace_proj ι
  have _ : TopologicalSpace.NoetherianSpace Sv := inferInstance
  -- Obtain the basepoint `zS ∈ S` and irreducibility of `S` and `Sv`.
  obtain ⟨hx_ne, hT_ne, hzAmb, hzOpen, _⟩ :=
    isolated_component_of_terrBasis hr u v w hu0 hv0 hw0 hterr
  let xVec : Fin r → ι → ℂ := fun a => pureTensor (u a) (v a) (w a)
  let T : ι → ℂ := ∑ a : Fin r, xVec a
  have hx_li : LinearIndependent ℂ xVec := linIndep_pureTensor_of_terrBasis hu0 hterr
  let zRaw : (Fin r → ProjSpace ι) × ProjSpace ι :=
    (fun a => Projectivization.mk ℂ (xVec a) (hx_ne a), Projectivization.mk ℂ T hT_ne)
  let zS : S := ⟨⟨zRaw, hzAmb⟩, subset_closure hzOpen⟩
  have hne_open : (openSecantIncidence X r).Nonempty := ⟨⟨zRaw, hzAmb⟩, hzOpen⟩
  have hS_irred_set : IsIrreducible S := isIrreducible_abstractSecant hne_open
  have hSv_irred_set : IsIrreducible Sv := isIrreducible_secantVariety hne_open
  have hS_univ : IsIrreducible (Set.univ : Set S) :=
    ⟨⟨zS, trivial⟩, fun U V hU hV ⟨a, _, haU⟩ ⟨b, _, hbV⟩ => by
      rcases isOpen_induced_iff.mp hU with ⟨U', hU', rfl⟩
      rcases isOpen_induced_iff.mp hV with ⟨V', hV', rfl⟩
      obtain ⟨c, hcS, hcU, hcV⟩ := hS_irred_set.2 U' V' hU' hV' ⟨a.1, a.2, haU⟩ ⟨b.1, b.2, hbV⟩
      exact ⟨⟨c, hcS⟩, trivial, hcU, hcV⟩⟩
  have hSv_univ : IsIrreducible (Set.univ : Set Sv) :=
    ⟨⟨π zS, trivial⟩, fun U V hU hV ⟨a, _, haU⟩ ⟨b, _, hbV⟩ => by
      rcases isOpen_induced_iff.mp hU with ⟨U', hU', rfl⟩
      rcases isOpen_induced_iff.mp hV with ⟨V', hV', rfl⟩
      obtain ⟨c, hcSv, hcU, hcV⟩ := hSv_irred_set.2 U' V' hU' hV' ⟨a.1, a.2, haU⟩ ⟨b.1, b.2, hbV⟩
      exact ⟨⟨c, hcSv⟩, trivial, hcU, hcV⟩⟩
  obtain ⟨sq, _, hsq⟩ := proj_mk_rep_scale hT_ne
  obtain ⟨σ, hdet_σ⟩ := exists_submatrix_det_ne_zero xVec hx_li
  obtain ⟨idx₀, hT_idx₀⟩ : ∃ idx₀ : ι, T idx₀ ≠ 0 := Function.ne_iff.mp hT_ne
  -- Substep A: Open Terracini-nondegenerate locus `W ⊆ S` with finite fibers.
  let sCont : S → (Fin r → ProjSpace ι) × ProjSpace ι := fun z => z.1.1
  have hsCont : Continuous sCont := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨W, hW_open, hzS_W, hW_decomp, hW_fin⟩ :=
    exists_open_terracini_locus hr u v w hu0 hv0 hw0 hterr hx_ne hT_ne hzAmb (subset_closure hzOpen)
  -- Substep B: Normalized `(m - 1)`-parameter chart `Ψτ` + Jacobian & prime-drop for `B ⊆ Wᶜ`.
  let p0 : β := (⟨0, hr⟩, Sum.inl 0)
  let τ := {p : β // p ≠ p0}
  let uτ : Fin r → Fin (n₁ + 1) → MvPolynomial τ ℂ := fun a i =>
    if h : ((a, Sum.inl i) : β) = p0 then MvPolynomial.C (u a i)
    else MvPolynomial.C (u a i) + MvPolynomial.X ⟨(a, Sum.inl i), h⟩
  let vτ : Fin r → Fin (n₂ + 1) → MvPolynomial τ ℂ := fun a =>
    Fin.cases 1 fun j => MvPolynomial.C (v a j.succ) +
      MvPolynomial.X ⟨(a, Sum.inr (Sum.inl j)), fun h => nomatch (congrArg Prod.snd h)⟩
  let wτ : Fin r → Fin (n₃ + 1) → MvPolynomial τ ℂ := fun a =>
    Fin.cases 1 fun k => MvPolynomial.C (w a k.succ) +
      MvPolynomial.X ⟨(a, Sum.inr (Sum.inr k)), fun h => nomatch (congrArg Prod.snd h)⟩
  let segτ : Fin r → ι → MvPolynomial τ ℂ := fun a idx =>
    uτ a idx.1 * vτ a idx.2.1 * wτ a idx.2.2
  let sumτ : ι → MvPolynomial τ ℂ := fun idx => ∑ a : Fin r, segτ a idx
  let Ψτ : Option (Fin r) × ι → MvPolynomial τ ℂ := fun k =>
    Option.casesOn k.1 (sumτ k.2) (fun a => segτ a k.2)
  -- Contrapositive density of `Ψτ`: any multi-homogeneous `F` nonzero somewhere on `S` has `bind₁ Ψτ F ≠ 0`!
  have hbind_Ψ_ne : ∀ {F : MvPolynomial (Option (Fin r) × ι) ℂ} {d : Option (Fin r) → ℕ},
      IsMultiHomogeneous F d → (∃ z : S, evalMultiProj z.1.1 F ≠ 0) →
      MvPolynomial.bind₁ Ψτ F ≠ 0 := by
    intro F d hF ⟨z₁, hz₁F⟩
    obtain ⟨z, _, hzW, hzF⟩ :=
      hS_univ.2 W {w | evalMultiProj w.1.1 F ≠ 0} hW_open
        ((isOpen_basic_multiProj hF).preimage hsCont) ⟨zS, trivial, hzS_W⟩ ⟨z₁, trivial, hz₁F⟩
    let rz : Fin r → ι → ℂ := fun a => (z.1.1.1 a).rep
    obtain ⟨hd0, cz, hcz_ne, hcz_eq⟩ := hW_decomp z hzW
    have hc0_ne : cz ⟨0, hr⟩ ≠ 0 := hcz_ne ⟨0, hr⟩
    let a0 : Fin r := ⟨0, hr⟩
    let lam : ℂ := u a0 0 * (cz a0 * rz a0 z000)⁻¹
    have hlam_ne : lam ≠ 0 :=
      mul_ne_zero (hu0 a0) (inv_ne_zero (mul_ne_zero hc0_ne (hd0 a0)))
    let xPt : τ → ℂ := fun t =>
      match t.1 with
      | (a, Sum.inl i) => lam * cz a * rz a (i, 0, 0) - u a i
      | (a, Sum.inr (Sum.inl j)) => rz a (0, j.succ, 0) * (rz a z000)⁻¹ - v a j.succ
      | (a, Sum.inr (Sum.inr k)) => rz a (0, 0, k.succ) * (rz a z000)⁻¹ - w a k.succ
    have hseg_ev : ∀ a idx, MvPolynomial.eval xPt (segτ a idx) =
        (lam * cz a) * rz a idx := by
      intro a ⟨i, j, k⟩
      rcases z.1.2 a with ⟨ua, va, wa, hseg⟩
      have hr_eq : ∀ id', rz a id' = ua id'.1 * va id'.2.1 * wa id'.2.2 :=
        fun id' => (congrFun hseg id').symm
      have hda : ua 0 * va 0 * wa 0 ≠ 0 := hr_eq (0, 0, 0) ▸ hd0 a
      have hua : ua 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hda)
      have hva : va 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hda)
      have hwa : wa 0 ≠ 0 := right_ne_zero_of_mul hda
      have hu_ev : MvPolynomial.eval xPt (uτ a i) = lam * cz a * rz a (i, 0, 0) := by
        simp only [uτ]
        split_ifs with hp
        · have ha : a = a0 := congrArg Prod.fst hp
          have hi : i = 0 := Sum.inl.inj (congrArg Prod.snd hp)
          subst ha; subst hi
          have h1 : cz a0 ≠ 0 := hc0_ne
          have h2 : rz a0 (0, 0, 0) ≠ 0 := hd0 a0
          simp only [MvPolynomial.eval_C, lam, z000]
          field_simp [h1, h2]
        · simp [xPt]
      have hv_ev : MvPolynomial.eval xPt (vτ a j) = rz a (0, j, 0) * (rz a z000)⁻¹ :=
        Fin.cases (by simp [vτ]; exact (mul_inv_cancel₀ (hd0 a)).symm)
          (fun j' => by simp [vτ, xPt]) j
      have hw_ev : MvPolynomial.eval xPt (wτ a k) = rz a (0, 0, k) * (rz a z000)⁻¹ :=
        Fin.cases (by simp [wτ]; exact (mul_inv_cancel₀ (hd0 a)).symm)
          (fun k' => by simp [wτ, xPt]) k
      simp only [segτ, map_mul, hu_ev, hv_ev, hw_ev, hr_eq, z000]
      field_simp [hua, hva, hwa]
    have hsum_ev : ∀ idx, MvPolynomial.eval xPt (sumτ idx) = lam * z.1.1.2.rep idx := fun idx => by
      simp only [sumτ, map_sum, hseg_ev, mul_assoc, ← Finset.mul_sum]
      congr 1
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rz] using (congrFun hcz_eq idx).symm
    intro h0
    have hev := congrArg (MvPolynomial.eval xPt) h0
    rw [MvPolynomial.eval_bind₁_eq, map_zero] at hev
    have hsc := eval_multiHomogeneous_scale hF
      (fun o => Option.casesOn o lam fun a => lam * cz a)
      (fun o i => multiRep z.1.1 (o, i))
    have harg : (fun k : Option (Fin r) × ι => MvPolynomial.eval xPt (Ψτ k)) =
        fun k => (Option.casesOn k.1 lam fun a => lam * cz a) * multiRep z.1.1 (k.1, k.2) := by
      ext ⟨none | a, idx⟩
      · exact hsum_ev idx
      · exact hseg_ev a idx
    rw [harg, hsc] at hev
    exact hzF ((mul_eq_zero.mp hev).resolve_left (Finset.prod_ne_zero_iff.mpr fun o _ =>
      pow_ne_zero _ (Option.casesOn o hlam_ne fun a => mul_ne_zero hlam_ne (hcz_ne a))))
  -- Projective Terracini vectors `terrProj : τ → ι → ℂ` are linearly independent, giving Jacobian ≠ 0!
  let terrProj : τ → ι → ℂ := fun t idx =>
    T idx₀ * terrBasis u v w t.1 idx - T idx * terrBasis u v w t.1 idx₀
  have htp_li : LinearIndependent ℂ terrProj := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let μ : ℂ := ∑ t : τ, c t * terrBasis u v w t.1 idx₀
    let coeff : β → ℂ := fun p =>
      (if h : p = p0 then 0 else c ⟨p, h⟩ * T idx₀) -
        match p with | (a, Sum.inl i) => μ * u a i | (_, Sum.inr _) => 0
    have hsum : ∑ p : β, coeff p • terrBasis u v w p = 0 := by
      have hs1 : (∑ p : β, (if h : p = p0 then (0 : ℂ) else c ⟨p, h⟩ * T idx₀) •
            terrBasis u v w p) =
          ∑ t : τ, (c t * T idx₀) • terrBasis u v w t.1 := by
        symm
        have hsub : (∑ p : β, (if h : p = p0 then (0 : ℂ) else c ⟨p, h⟩ * T idx₀) •
              terrBasis u v w p) =
            ∑ p ∈ Finset.univ.erase p0,
              (if h : p = p0 then (0 : ℂ) else c ⟨p, h⟩ * T idx₀) • terrBasis u v w p := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]; simp
        rw [hsub]
        refine Finset.sum_bij (fun t _ => t.1)
          (fun t _ => Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ => Subtype.ext)
          (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
          (fun t _ => by simp [t.2])
      have hs2 : (∑ p : β, (match p with
              | (a, Sum.inl i) => μ * u a i | (_, Sum.inr _) => (0 : ℂ)) •
            terrBasis u v w p) = μ • T := by
        change (∑ p : Fin r × _, _) = _; rw [Fintype.sum_prod_type]
        simp only [T, xVec, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Fintype.sum_sum_type, pureTensor_eq_sum_terrBasis u v w a,
          Finset.smul_sum, smul_smul]
      simp only [coeff, sub_smul, Finset.sum_sub_distrib, hs1, hs2]
      ext idx
      have hi := congrFun hc idx
      simp only [terrProj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        Pi.zero_apply, μ, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib] at hi ⊢
      rw [← hi]; congr 1 <;> (refine Finset.sum_congr rfl fun _ _ => by ring)
    have hcoeff0 := Fintype.linearIndependent_iff.mp hterr coeff hsum
    have hp0_eq : coeff p0 = -(μ * u ⟨0, hr⟩ 0) := by simp [coeff, p0]
    have hμ0 : μ = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp (hp0_eq ▸ hcoeff0 p0))).resolve_right (hu0 ⟨0, hr⟩)
    intro t
    have ht_eq : c t * T idx₀ = 0 := by
      have h0 := hcoeff0 t.1
      have hsub0 : (match t.1 with | (a, Sum.inl i) => μ * u a i | (_, Sum.inr _) => 0) = 0 := by
        rcases t.1 with ⟨a, i | j | k⟩ <;> simp [hμ0]
      simpa only [coeff, dif_neg t.2, hsub0, sub_zero] using h0
    exact (mul_eq_zero.mp ht_eq).resolve_right hT_idx₀
  obtain ⟨ω', hdet_ω'⟩ := exists_submatrix_det_ne_zero terrProj htp_li
  -- Verify `eval 0 (sumτ idx) = T idx` and `eval 0 (pderiv t (sumτ idx)) = terrBasis u v w t.1 idx`!
  have hsumτ_0 : ∀ idx, MvPolynomial.eval 0 (sumτ idx) = T idx := by
    intro ⟨i, j, k⟩
    simp only [sumτ, segτ, map_sum, map_mul, T, xVec, Finset.sum_apply, pureTensor]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; congr 1
    · simp only [uτ]; split_ifs <;> simp
    · exact Fin.cases (by simp [vτ, hv0 a]) (fun j' => by simp [vτ]) j
    · exact Fin.cases (by simp [wτ, hw0 a]) (fun k' => by simp [wτ]) k
  have hpderiv_sumτ_0 : ∀ (t : τ) (idx : ι),
      MvPolynomial.eval 0 (MvPolynomial.pderiv t (sumτ idx)) = terrBasis u v w t.1 idx := by
    intro t ⟨i, j, k⟩
    have hu0_ev : ∀ a, MvPolynomial.eval 0 (uτ a i) = u a i := fun a => by
      simp only [uτ]; split_ifs <;> simp
    have hv0_ev : ∀ a, MvPolynomial.eval 0 (vτ a j) = v a j := fun a =>
      Fin.cases (by simp [vτ, hv0 a]) (fun _ => by simp [vτ]) j
    have hw0_ev : ∀ a, MvPolynomial.eval 0 (wτ a k) = w a k := fun a =>
      Fin.cases (by simp [wτ, hw0 a]) (fun _ => by simp [wτ]) k
    have hpu : ∀ a, MvPolynomial.eval 0 (MvPolynomial.pderiv t (uτ a i)) =
        if t.1 = (a, Sum.inl i) then 1 else 0 := fun a => by
      by_cases hp : ((a, Sum.inl i) : β) = p0
      · have hne : t.1 ≠ (a, Sum.inl i) := fun h => t.2 (h.trans hp)
        rw [show uτ a i = MvPolynomial.C (u a i) from dif_pos hp,
          if_neg hne, MvPolynomial.pderiv_C, map_zero]
      · rw [show uτ a i = MvPolynomial.C (u a i) + MvPolynomial.X ⟨(a, Sum.inl i), hp⟩ from
          dif_neg hp]
        rw [map_add, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_X]
        by_cases h : ((a, Sum.inl i) : β) = t.1
        · have ht_eq : (⟨(a, Sum.inl i), hp⟩ : τ) = t := Subtype.ext h
          rw [ht_eq, Pi.single_eq_same, if_pos h.symm, map_one]
        · have ht_ne : (⟨(a, Sum.inl i), hp⟩ : τ) ≠ t := fun he => h (congrArg Subtype.val he)
          rw [Pi.single_eq_of_ne ht_ne, if_neg (Ne.symm h), map_zero]
    let vInd : Fin r → Fin (n₂ + 1) → ℂ := fun a =>
      Fin.cases 0 fun j' => if t.1 = (a, Sum.inr (Sum.inl j')) then 1 else 0
    let wInd : Fin r → Fin (n₃ + 1) → ℂ := fun a =>
      Fin.cases 0 fun k' => if t.1 = (a, Sum.inr (Sum.inr k')) then 1 else 0
    have hpv : ∀ a, MvPolynomial.eval 0 (MvPolynomial.pderiv t (vτ a j)) = vInd a j := fun a => by
      refine Fin.cases (by simp [vτ, vInd]) (fun j' => ?_) j
      simp only [vτ, vInd, Fin.cases_succ, map_add, MvPolynomial.pderiv_C, zero_add,
        MvPolynomial.pderiv_X]
      by_cases h : ((a, Sum.inr (Sum.inl j')) : β) = t.1
      · have ht_eq : (⟨(a, Sum.inr (Sum.inl j')),
            fun he => nomatch (congrArg Prod.snd he)⟩ : τ) = t := Subtype.ext h
        rw [ht_eq, Pi.single_eq_same, if_pos h.symm, map_one]
      · have ht_ne : (⟨(a, Sum.inr (Sum.inl j')),
            fun he => nomatch (congrArg Prod.snd he)⟩ : τ) ≠ t := fun he => h (congrArg Subtype.val he)
        rw [Pi.single_eq_of_ne ht_ne, if_neg (Ne.symm h), map_zero]
    have hpw : ∀ a, MvPolynomial.eval 0 (MvPolynomial.pderiv t (wτ a k)) = wInd a k := fun a => by
      refine Fin.cases (by simp [wτ, wInd]) (fun k' => ?_) k
      simp only [wτ, wInd, Fin.cases_succ, map_add, MvPolynomial.pderiv_C, zero_add,
        MvPolynomial.pderiv_X]
      by_cases h : ((a, Sum.inr (Sum.inr k')) : β) = t.1
      · have ht_eq : (⟨(a, Sum.inr (Sum.inr k')),
            fun he => nomatch (congrArg Prod.snd he)⟩ : τ) = t := Subtype.ext h
        rw [ht_eq, Pi.single_eq_same, if_pos h.symm, map_one]
      · have ht_ne : (⟨(a, Sum.inr (Sum.inr k')),
            fun he => nomatch (congrArg Prod.snd he)⟩ : τ) ≠ t := fun he => h (congrArg Subtype.val he)
        rw [Pi.single_eq_of_ne ht_ne, if_neg (Ne.symm h), map_zero]
    have hterm : ∀ a, MvPolynomial.eval 0 (MvPolynomial.pderiv t (segτ a (i, j, k))) =
        (if t.1 = (a, Sum.inl i) then 1 else 0) * v a j * w a k +
          u a i * vInd a j * w a k + u a i * v a j * wInd a k := fun a => by
      simp only [segτ, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        hu0_ev, hv0_ev, hw0_ev, hpu, hpv, hpw]; ring
    simp only [sumτ, map_sum, hterm]
    rcases ht : t.1 with ⟨a₀, i₀ | j₀ | k₀⟩
    · rw [Finset.sum_eq_single a₀]
      · have hvz : vInd a₀ j = 0 := Fin.cases rfl (fun _ => by dsimp [vInd]; rw [ht]; exact if_neg (by intro h; cases congrArg Prod.snd h)) j
        have hwz : wInd a₀ k = 0 := Fin.cases rfl (fun _ => by dsimp [wInd]; rw [ht]; exact if_neg (by intro h; cases congrArg Prod.snd h)) k
        rw [hvz, hwz]; simp only [terrBasis, pureTensor, mul_zero, zero_mul, add_zero]
        congr 2; by_cases hi : i₀ = i
        · subst hi; simp
        · rw [if_neg fun he => hi (Sum.inl.inj (congrArg Prod.snd he)), if_neg (Ne.symm hi)]
      · intro a _ hne
        have hvz : vInd a j = 0 := Fin.cases rfl (fun _ => by dsimp [vInd]; rw [ht]; exact if_neg (by intro h; cases congrArg Prod.snd h)) j
        have hwz : wInd a k = 0 := Fin.cases rfl (fun _ => by dsimp [wInd]; rw [ht]; exact if_neg (by intro h; cases congrArg Prod.snd h)) k
        have hno : ((a₀, Sum.inl i₀) : β) ≠ (a, Sum.inl i) := fun h => hne (congrArg Prod.fst h).symm
        rw [hvz, hwz, if_neg hno]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single a₀]
      · have hwz : wInd a₀ k = 0 := Fin.cases rfl (fun _ => by dsimp [wInd]; rw [ht]; exact if_neg (by intro h; cases congrArg Prod.snd h)) k
        have hvm : vInd a₀ j = if j = j₀.succ then 1 else 0 := Fin.cases
          (by simp [vInd, (Fin.succ_ne_zero _).symm])
          (fun j' => by
            dsimp [vInd]; rw [ht]
            by_cases h : j' = j₀
            · subst h; simp
            · rw [if_neg fun he => h (Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd he))).symm,
                if_neg fun he => h (Fin.succ_inj.mp he)]) j
        have hno : ((a₀, Sum.inr (Sum.inl j₀)) : β) ≠ (a₀, Sum.inl i) :=
          fun h => by cases congrArg Prod.snd h
        rw [hwz, hvm, if_neg hno]; dsimp only [terrBasis, pureTensor]
        by_cases hj : j = j₀.succ <;> simp [hj]
      · intro a _ hne
        have hvz : vInd a j = 0 := Fin.cases rfl
          (fun _ => by dsimp [vInd]; rw [ht]; exact if_neg fun h => hne (congrArg Prod.fst h).symm) j
        have hwz : wInd a k = 0 := Fin.cases rfl (fun _ => by dsimp [wInd]; rw [ht]; exact if_neg (by intro h; cases congrArg Prod.snd h)) k
        have hno : ((a₀, Sum.inr (Sum.inl j₀)) : β) ≠ (a, Sum.inl i) :=
          fun h => hne (congrArg Prod.fst h).symm
        rw [hvz, hwz, if_neg hno]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single a₀]
      · have hvz : vInd a₀ j = 0 := Fin.cases rfl (fun _ => by dsimp [vInd]; rw [ht]; exact if_neg (by intro h; cases congrArg Prod.snd h)) j
        have hwm : wInd a₀ k = if k = k₀.succ then 1 else 0 := Fin.cases
          (by simp [wInd, (Fin.succ_ne_zero _).symm])
          (fun k' => by
            dsimp [wInd]; rw [ht]
            by_cases h : k' = k₀
            · subst h; simp
            · rw [if_neg fun he => h (Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd he))).symm,
                if_neg fun he => h (Fin.succ_inj.mp he)]) k
        have hno : ((a₀, Sum.inr (Sum.inr k₀)) : β) ≠ (a₀, Sum.inl i) :=
          fun h => by cases congrArg Prod.snd h
        rw [hvz, hwm, if_neg hno]; dsimp only [terrBasis, pureTensor]
        by_cases hk : k = k₀.succ <;> simp [hk]
      · intro a _ hne
        have hvz : vInd a j = 0 := Fin.cases rfl (fun _ => by dsimp [vInd]; rw [ht]; exact if_neg (by intro h; cases congrArg Prod.snd h)) j
        have hwz : wInd a k = 0 := Fin.cases rfl
          (fun _ => by dsimp [wInd]; rw [ht]; exact if_neg fun h => hne (congrArg Prod.fst h).symm) k
        have hno : ((a₀, Sum.inr (Sum.inr k₀)) : β) ≠ (a, Sum.inl i) :=
          fun h => hne (congrArg Prod.fst h).symm
        rw [hvz, hwz, if_neg hno]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
  have hjac_clear : ∀ H : MvPolynomial τ ℂ,
      MO115639Sec5Alg.clearedEval H.totalDegree (fun t => sumτ (ω' t)) (sumτ idx₀) H = 0 →
      H = 0 := fun H hcl =>
    MO115639Sec5Alg.eq_zero_of_clearedEval_eq_zero (fun t => sumτ (ω' t)) (sumτ idx₀)
      (by rwa [hsumτ_0])
      (by
        have hm : (Matrix.of fun t₁ t₂ : τ =>
              MvPolynomial.eval 0 (sumτ idx₀ * MvPolynomial.pderiv t₂ (sumτ (ω' t₁)) -
                sumτ (ω' t₁) * MvPolynomial.pderiv t₂ (sumτ idx₀))) =
            (Matrix.of fun t₁ t₂ : τ => terrProj t₁ (ω' t₂)).transpose := by
          ext t₁ t₂
          simp only [Matrix.transpose_apply, Matrix.of_apply, map_sub, map_mul,
            hsumτ_0, hpderiv_sumτ_0, terrProj]
        rwa [hm, Matrix.det_transpose])
      H.totalDegree H (le_refl _) hcl
  -- Every irreducible component `B₀` of `Wᶜ` maps to a non-dense subset of `Sv`!
  have hB_nondense : ∀ B₀ ∈ irreducibleComponents (Wᶜ : Set S),
      closure (π '' (((↑) : (Wᶜ : Set S) → S) '' B₀)) ≠ Set.univ := by
    intro B₀ hB₀ hdens
    let B : Set S := ((↑) : (Wᶜ : Set S) → S) '' B₀
    have hB_irred : IsIrreducible B := hB₀.1.image _ continuous_subtype_val.continuousOn
    have hB_closed : IsClosed B :=
      hW_open.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap B₀
        (isClosed_of_mem_irreducibleComponents B₀ hB₀)
    have hB_sub : B ⊆ Wᶜ := by rintro _ ⟨y, _, rfl⟩; exact y.2
    obtain ⟨zB, hzB⟩ := hB_irred.1
    choose idxF hidxF using fun a : Option (Fin r) =>
      Function.ne_iff.mp (show (fun i => multiRep zB.1.1 (a, i)) ≠ 0 from
        Option.casesOn a zB.1.1.2.rep_nonzero (fun i => (zB.1.1.1 i).rep_nonzero))
    let ChartS : Set S := {z | ∀ a : Option (Fin r), multiRep z.1.1 (a, idxF a) ≠ 0}
    have hChart_open : IsOpen ChartS := by
      have heq : ChartS = ⋂ a : Option (Fin r),
          sCont ⁻¹' {z | evalMultiProj z (MvPolynomial.X (a, idxF a)) ≠ 0} := by
        ext z; simp [ChartS, evalMultiProj, multiRep, sCont]
      rw [heq]
      exact isOpen_iInter_of_finite fun a =>
        (isOpen_basic_multiProj (isMultiHomogeneous_X a (idxF a))).preimage hsCont
    have hzB_C : zB ∈ ChartS := hidxF
    let Rbig := MvPolynomial (Option (Fin r) × ι) ℂ
    let PS : Ideal Rbig := MvPolynomial.vanishingIdeal ℂ (affMulti idxF '' (sCont '' ChartS))
    let PB : Ideal Rbig := MvPolynomial.vanishingIdeal ℂ (affMulti idxF '' (sCont '' (B ∩ ChartS)))
    have hprime_of : ∀ (Y : Set S), IsIrreducible Y → (Y ∩ ChartS).Nonempty →
        (MvPolynomial.vanishingIdeal ℂ (affMulti idxF '' (sCont '' (Y ∩ ChartS)))).IsPrime := by
      intro Y hY ⟨y₀, hy₀Y, hy₀C⟩
      refine ⟨fun htop => ?_, fun {F₁ F₂} h12 => ?_⟩
      · have h1 : (1 : Rbig) ∈ MvPolynomial.vanishingIdeal ℂ _ := htop ▸ Submodule.mem_top
        exact one_ne_zero (by simpa using h1 _ ⟨sCont y₀, ⟨y₀, ⟨hy₀Y, hy₀C⟩, rfl⟩, rfl⟩ : (1 : ℂ) = 0)
      · by_contra hnor; push Not at hnor; rcases hnor with ⟨hn1, hn2⟩
        have hex : ∀ G : Rbig,
            G ∉ MvPolynomial.vanishingIdeal ℂ (affMulti idxF '' (sCont '' (Y ∩ ChartS))) →
            ∃ y ∈ Y ∩ ChartS, evalMultiProj y.1.1 (multiHomogenize idxF G) ≠ 0 := by
          intro G hG
          by_contra hall; push Not at hall; apply hG
          rintro _ ⟨_, ⟨y, ⟨hyY, hyC⟩, rfl⟩, rfl⟩
          have hev := eval_multiHomogenize idxF G (multiRep y.1.1) hyC
          change evalMultiProj y.1.1 (multiHomogenize idxF G) = _ at hev
          rw [hall y ⟨hyY, hyC⟩] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left
            (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hyC a))
        obtain ⟨y₁, ⟨hy₁Y, hy₁C⟩, hy₁F⟩ := hex F₁ hn1
        obtain ⟨y₂, ⟨hy₂Y, hy₂C⟩, hy₂F⟩ := hex F₂ hn2
        obtain ⟨y₃, hy₃Y, ⟨hy₃C, hy₃1⟩, ⟨_, hy₃2⟩⟩ := hY.2
          (ChartS ∩ {y | evalMultiProj y.1.1 (multiHomogenize idxF F₁) ≠ 0})
          (ChartS ∩ {y | evalMultiProj y.1.1 (multiHomogenize idxF F₂) ≠ 0})
          (hChart_open.inter ((isOpen_basic_multiProj (isMultiHomogeneous_multiHomogenize idxF F₁)).preimage hsCont))
          (hChart_open.inter ((isOpen_basic_multiProj (isMultiHomogeneous_multiHomogenize idxF F₂)).preimage hsCont))
          ⟨y₁, hy₁Y, hy₁C, hy₁F⟩ ⟨y₂, hy₂Y, hy₂C, hy₂F⟩
        have hnz : ∀ G, evalMultiProj y₃.1.1 (multiHomogenize idxF G) ≠ 0 →
            MvPolynomial.eval (affMulti idxF (sCont y₃)) G ≠ 0 := fun G hne h0 => hne <| by
          change MvPolynomial.eval (multiRep y₃.1.1) (multiHomogenize idxF G) = 0
          rw [eval_multiHomogenize idxF G (multiRep y₃.1.1) hy₃C]
          change _ * MvPolynomial.eval (affMulti idxF (sCont y₃)) G = 0; rw [h0, mul_zero]
        have h0 := h12 _ ⟨sCont y₃, ⟨y₃, ⟨hy₃Y, hy₃C⟩, rfl⟩, rfl⟩
        rw [map_mul] at h0
        exact mul_ne_zero (hnz F₁ hy₃1) (hnz F₂ hy₃2) h0
    have hPS_prime : PS.IsPrime := by
      simpa only [PS, Set.univ_inter] using hprime_of Set.univ hS_univ ⟨zB, trivial, hzB_C⟩
    have hPB_prime : PB.IsPrime := hprime_of B hB_irred ⟨zB, hzB, hzB_C⟩
    have hPS_le_PB : PS ≤ PB := by
      rintro F hF _ ⟨_, ⟨y, ⟨_, hyC⟩, rfl⟩, rfl⟩
      exact hF _ ⟨sCont y, ⟨y, hyC, rfl⟩, rfl⟩
    -- Strict containment `PS < PB` since `zS ∈ Bᶜ`!
    have hzS_notB : zS ∉ B := fun h => hB_sub h hzS_W
    rcases isOpen_induced_iff.mp hB_closed.isOpen_compl with ⟨VB, hVB, hVBeq⟩
    rcases isOpen_induced_iff.mp hVB with ⟨VB', hVB', rfl⟩
    obtain ⟨_, ⟨FB, dFB, hFB_mh, rfl⟩, hzS_FB, hFB_sub⟩ :=
      (TopologicalSpace.IsTopologicalBasis.isOpen_iff (isTopologicalBasis_multiProj ι r)).mp
        hVB' zS.1.1 (by have : zS ∈ sCont ⁻¹' VB' := hVBeq.symm ▸ hzS_notB; exact this)
    have hFB_PB : FB ∈ PB := by
      rintro _ ⟨_, ⟨y, ⟨hyB, hyC⟩, rfl⟩, rfl⟩
      have hy0 : evalMultiProj y.1.1 FB = 0 := by
        by_contra hne
        have : y ∈ Bᶜ := hVBeq ▸ hFB_sub hne
        exact this hyB
      have hsc := eval_multiHomogeneous_scale hFB_mh
        (fun a => (multiRep y.1.1 (a, idxF a))⁻¹) (fun a i => multiRep y.1.1 (a, i))
      have harg : (fun k : Option (Fin r) × ι =>
          (multiRep y.1.1 (k.1, idxF k.1))⁻¹ * multiRep y.1.1 k) = affMulti idxF (sCont y) := by
        ext k; simp [affMulti, sCont, mul_comm]
      rw [harg] at hsc; change MvPolynomial.eval (affMulti idxF (sCont y)) FB = 0
      rw [hsc]; change _ * evalMultiProj y.1.1 FB = 0; rw [hy0, mul_zero]
    have hFB_notPS : FB ∉ PS := by
      intro hmem
      obtain ⟨y, _, hyC, hyFB⟩ := hS_univ.2 ChartS {w | evalMultiProj w.1.1 FB ≠ 0}
        hChart_open ((isOpen_basic_multiProj hFB_mh).preimage hsCont)
        ⟨zB, trivial, hzB_C⟩ ⟨zS, trivial, hzS_FB⟩
      have h0 : MvPolynomial.eval (affMulti idxF (sCont y)) FB = 0 :=
        hmem _ ⟨sCont y, ⟨y, hyC, rfl⟩, rfl⟩
      have hsc := eval_multiHomogeneous_scale hFB_mh
        (fun a => (multiRep y.1.1 (a, idxF a))⁻¹) (fun a i => multiRep y.1.1 (a, i))
      have harg : (fun k : Option (Fin r) × ι =>
          (multiRep y.1.1 (k.1, idxF k.1))⁻¹ * multiRep y.1.1 k) = affMulti idxF (sCont y) := by
        ext k; simp [affMulti, sCont, mul_comm]
      rw [harg, h0] at hsc
      exact hyFB ((mul_eq_zero.mp hsc.symm).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (inv_ne_zero (hyC a))))
    -- Embed `D := Rbig ⧸ PS` into `Kτ := FractionRing (MvPolynomial τ ℂ)`!
    let Rτ := MvPolynomial τ ℂ
    let Kτ := FractionRing Rτ
    let jτ : Rτ →ₐ[ℂ] Kτ := IsScalarTower.toAlgHom ℂ Rτ Kτ
    have hjτ_inj : Function.Injective jτ := IsFractionRing.injective Rτ Kτ
    have hΨ_ref_ne : ∀ a : Option (Fin r), jτ (Ψτ (a, idxF a)) ≠ 0 := fun a h0 =>
      hbind_Ψ_ne (isMultiHomogeneous_X a (idxF a)) ⟨zB, by simpa [evalMultiProj, multiRep] using hzB_C a⟩
        (by simpa using hjτ_inj (h0.trans (map_zero jτ).symm))
    let phiRaw : Rbig →ₐ[ℂ] Kτ := MvPolynomial.aeval
      (fun k => jτ (Ψτ k) * (jτ (Ψτ (k.1, idxF k.1)))⁻¹)
    have hphi_mh : ∀ F : Rbig,
        jτ (MvPolynomial.bind₁ Ψτ (multiHomogenize idxF F)) =
          (∏ a : Option (Fin r), jτ (Ψτ (a, idxF a)) ^
            (F.support.sup fun m => ∑ i : ι, m (a, i))) * phiRaw F := by
      intro F
      unfold multiHomogenize phiRaw
      simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, map_prod, map_pow,
        MvPolynomial.bind₁_X_right]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      set d : Option (Fin r) → ℕ := fun a => F.support.sup fun m => ∑ i : ι, m (a, i)
      simp only [mul_pow, Finset.prod_mul_distrib]
      have hpinv : (∏ a : Option (Fin r), jτ (Ψτ (a, idxF a)) ^ d a) *
          (∏ k : Option (Fin r) × ι, (jτ (Ψτ (k.1, idxF k.1)))⁻¹ ^ m k) =
          ∏ a : Option (Fin r), jτ (Ψτ (a, idxF a)) ^ (d a - ∑ i : ι, m (a, i)) := by
        rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        dsimp only
        rw [Finset.prod_pow_eq_pow_sum]
        have hle : (∑ i : ι, m (a, i)) ≤ d a :=
          Finset.le_sup (f := fun m : (Option (Fin r) × ι) →₀ ℕ => ∑ i : ι, m (a, i)) hm
        have hsp : jτ (Ψτ (a, idxF a)) ^ d a =
            jτ (Ψτ (a, idxF a)) ^ (d a - ∑ i : ι, m (a, i)) *
              jτ (Ψτ (a, idxF a)) ^ (∑ i : ι, m (a, i)) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hsp, mul_assoc, ← mul_pow, mul_inv_cancel₀ (hΨ_ref_ne a), one_pow, mul_one]
      calc jτ (MvPolynomial.C (MvPolynomial.coeff m F)) * (∏ k, jτ (Ψτ k) ^ m k) *
            (∏ a, jτ (Ψτ (a, idxF a)) ^ (d a - ∑ i, m (a, i)))
          = (algebraMap ℂ Kτ) (MvPolynomial.coeff m F) * (∏ k, jτ (Ψτ k) ^ m k) *
            ((∏ a, jτ (Ψτ (a, idxF a)) ^ d a) * ∏ k, (jτ (Ψτ (k.1, idxF k.1)))⁻¹ ^ m k) := by
              rw [hpinv]; rfl
        _ = _ := by ring
    have hker_phi : RingHom.ker phiRaw.toRingHom = PS := by
      ext F
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      constructor
      · intro h0
        rintro _ ⟨_, ⟨y, hyC, rfl⟩, rfl⟩
        have hbind0 : MvPolynomial.bind₁ Ψτ (multiHomogenize idxF F) = 0 :=
          hjτ_inj (by rw [hphi_mh F, h0, mul_zero, map_zero])
        have hev0 : evalMultiProj y.1.1 (multiHomogenize idxF F) = 0 := by
          by_contra hne
          exact hbind_Ψ_ne (isMultiHomogeneous_multiHomogenize idxF F) ⟨y, hne⟩ hbind0
        change MvPolynomial.eval (multiRep y.1.1) (multiHomogenize idxF F) = 0 at hev0
        rw [eval_multiHomogenize idxF F (multiRep y.1.1) hyC] at hev0
        exact (mul_eq_zero.mp hev0).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hyC a))
      · intro hF
        have hbind0 : MvPolynomial.bind₁ Ψτ (multiHomogenize idxF F) = 0 := by
          -- Reuse `hbind_Ψ_ne`? No, evaluate directly on `x` with `Ψτ (a, idxF a) ≠ 0`!
          have hall_C : ∀ y ∈ ChartS, evalMultiProj y.1.1 (multiHomogenize idxF F) = 0 := by
            intro y hyC
            change MvPolynomial.eval (multiRep y.1.1) (multiHomogenize idxF F) = 0
            rw [eval_multiHomogenize idxF F (multiRep y.1.1) hyC]
            have h0 : MvPolynomial.eval (affMulti idxF (sCont y)) F = 0 :=
              hF _ ⟨sCont y, ⟨y, hyC, rfl⟩, rfl⟩
            change _ * MvPolynomial.eval (affMulti idxF (sCont y)) F = 0; rw [h0, mul_zero]
          have hall_S : ∀ y : S, evalMultiProj y.1.1 (multiHomogenize idxF F) = 0 := by
            intro y; by_contra hne
            obtain ⟨y', _, hy'C, hy'F⟩ := hS_univ.2 ChartS
              {w | evalMultiProj w.1.1 (multiHomogenize idxF F) ≠ 0} hChart_open
              ((isOpen_basic_multiProj (isMultiHomogeneous_multiHomogenize idxF F)).preimage hsCont)
              ⟨zB, trivial, hzB_C⟩ ⟨y, trivial, hne⟩
            exact hy'F (hall_C y' hy'C)
          -- For any `x : τ → ℂ` with `det_σ(segτ x) ≠ 0` and `sumτ idx₀ x ≠ 0`, `[segτ x, sumτ x] ∈ S`!
          let Hne : Rτ := (Matrix.of fun a b : Fin r => segτ a (σ b)).det * sumτ idx₀
          have hHne : Hne ≠ 0 := fun h0 => by
            have hev := congrArg (MvPolynomial.eval (0 : τ → ℂ)) h0
            simp only [Hne, map_mul, map_zero, mvPoly_eval_det, hsumτ_0] at hev
            have hm : (Matrix.of fun a b : Fin r => MvPolynomial.eval 0 (segτ a (σ b))) =
                Matrix.of fun a b : Fin r => xVec a (σ b) := by
              ext a b; dsimp only [Matrix.of_apply]
              rcases hσ : σ b with ⟨i, j, k⟩
              simp only [segτ, map_mul, xVec, pureTensor]
              congr 1; congr 1
              · by_cases hp : ((a, Sum.inl i) : β) = p0 <;> simp [uτ, hp]
              · exact Fin.cases (by simp [vτ, hv0 a]) (fun _ => by simp [vτ]) j
              · exact Fin.cases (by simp [wτ, hw0 a]) (fun _ => by simp [wτ]) k
            have hm' : (Matrix.of fun a b : Fin r =>
                MvPolynomial.eval 0 ((Matrix.of fun a' b' => segτ a' (σ b')) a b)) =
                Matrix.of fun a b : Fin r => xVec a (σ b) := hm
            rw [hm'] at hev; exact mul_ne_zero hdet_σ hT_idx₀ hev
          refine mvPoly_eq_zero_of_eval_eq_zero_on hHne fun x hx => ?_
          have hdx : (Matrix.of fun a b : Fin r => MvPolynomial.eval x (segτ a (σ b))).det ≠ 0 := by
            have := left_ne_zero_of_mul (by simpa only [Hne, map_mul] using hx)
            rwa [mvPoly_eval_det] at this
          have hsx0 : MvPolynomial.eval x (sumτ idx₀) ≠ 0 :=
            right_ne_zero_of_mul (by simpa only [Hne, map_mul] using hx)
          let vx : Fin r → ι → ℂ := fun a idx => MvPolynomial.eval x (segτ a idx)
          let tx : ι → ℂ := fun idx => MvPolynomial.eval x (sumτ idx)
          have hvx_li : LinearIndependent ℂ vx := by
            rw [Fintype.linearIndependent_iff]; intro c hc a
            have hvm : (Matrix.of fun a b : Fin r => vx a (σ b)).vecMul c = 0 := funext fun b => by
              simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                using congrFun hc (σ b)
            exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdx hvm) a
          have hvx_ne : ∀ a, vx a ≠ 0 := fun a => hvx_li.ne_zero a
          have htx_ne : tx ≠ 0 := fun h0 => hsx0 (congrFun h0 idx₀)
          let zxRaw : (Fin r → ProjSpace ι) × ProjSpace ι :=
            (fun a => Projectivization.mk ℂ (vx a) (hvx_ne a), Projectivization.mk ℂ tx htx_ne)
          have hzxAmb : zxRaw ∈ IncidenceAmbient X r := fun a => by
            have hvx_eq : vx a = pureTensor (fun i => MvPolynomial.eval x (uτ a i))
                (fun j => MvPolynomial.eval x (vτ a j)) (fun k => MvPolynomial.eval x (wτ a k)) := by
              ext idx; simp [vx, segτ, pureTensor]
            simpa only [zxRaw, hvx_eq] using mk_pureTensor_mem_tripleSegre _ _ _ (hvx_eq ▸ hvx_ne a)
          choose cxa hcxa_ne hcxa using fun a => proj_mk_rep_scale (hvx_ne a)
          obtain ⟨cxq, hcxq_ne, hcxq⟩ := proj_mk_rep_scale htx_ne
          have hzxOpen : (⟨zxRaw, hzxAmb⟩ : IncidenceAmbient X r) ∈ openSecantIncidence X r := by
            refine ⟨?_, ?_⟩
            · rw [Fintype.linearIndependent_iff]; intro c hc a
              have : ∑ b : Fin r, (c b * (cxa b)⁻¹) • vx b = 0 := by
                have h1 : ∀ b, (c b * (cxa b)⁻¹) • vx b = c b • (zxRaw.1 b).rep := fun b => by
                  rw [hcxa b, smul_smul]; congr 1; field_simp [hcxa_ne b]
                simpa [h1] using hc
              exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hvx_li _ this a)).resolve_right
                (inv_ne_zero (hcxa_ne a))
            · have hrep : zxRaw.2.rep = ∑ a : Fin r, (cxq⁻¹ * cxa a) • (zxRaw.1 a).rep := by
                ext idx
                have hqi : tx idx = cxq * zxRaw.2.rep idx := congrFun hcxq idx
                have hti : tx idx = ∑ a : Fin r, cxa a * (zxRaw.1 a).rep idx := by
                  simp only [tx, sumτ, map_sum]
                  exact Finset.sum_congr rfl fun a _ => congrFun (hcxa a) idx
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                calc zxRaw.2.rep idx = cxq⁻¹ * (cxq * zxRaw.2.rep idx) := by field_simp [hcxq_ne]
                  _ = cxq⁻¹ * ∑ a, cxa a * (zxRaw.1 a).rep idx := by rw [← hqi, hti]
                  _ = _ := by simp [Finset.mul_sum, mul_assoc]
              rw [hrep]
              exact Submodule.sum_mem _ fun a _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
          have hev_z := hall_S ⟨⟨zxRaw, hzxAmb⟩, subset_closure hzxOpen⟩
          rw [MvPolynomial.eval_bind₁_eq]
          have hsc := eval_multiHomogeneous_scale (isMultiHomogeneous_multiHomogenize idxF F)
            (fun o => Option.casesOn o cxq cxa) (fun o i => multiRep zxRaw (o, i))
          have harg : (fun k : Option (Fin r) × ι => MvPolynomial.eval x (Ψτ k)) =
              fun k => Option.casesOn k.1 cxq cxa * multiRep zxRaw (k.1, k.2) := by
            ext ⟨none | a, idx⟩
            · exact congrFun hcxq idx
            · exact congrFun (hcxa a) idx
          rw [harg, hsc]
          change _ * evalMultiProj zxRaw (multiHomogenize idxF F) = 0
          rw [hev_z, mul_zero]
        have hpm := hphi_mh F
        rw [hbind0, map_zero] at hpm
        exact (mul_eq_zero.mp hpm.symm).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hΨ_ref_ne a))
    let _ : PS.IsPrime := hPS_prime
    let D := Rbig ⧸ PS
    have _ : IsDomain D := (Ideal.Quotient.isDomain_iff_prime PS).mpr hPS_prime
    let mkS : Rbig →ₐ[ℂ] D := Ideal.Quotient.mkₐ ℂ PS
    let emb : D →ₐ[ℂ] Kτ := Ideal.Quotient.liftₐ PS phiRaw (fun F hF => by
      rw [← hker_phi] at hF; exact hF)
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      rcases Ideal.Quotient.mk_surjective x with ⟨Fx, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨Fy, rfl⟩
      refine Ideal.Quotient.eq.mpr ?_
      rw [← hker_phi]
      change phiRaw (Fx - Fy) = 0
      rw [map_sub]; exact sub_eq_zero.mpr hxy
    let Q : Ideal D := Ideal.map (Ideal.Quotient.mk PS) PB
    have hmem_Q : ∀ F : Rbig, Ideal.Quotient.mk PS F ∈ Q ↔ F ∈ PB := fun F => by
      constructor
      · intro h
        rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h with
          ⟨G, hG, hGF⟩
        have hdiff : F - G ∈ PS := Ideal.Quotient.eq.mp hGF.symm
        simpa using PB.add_mem hG (hPS_le_PB hdiff)
      · exact Ideal.mem_map_of_mem _
    have hQ_prime : Q.IsPrime := by
      refine ⟨fun htop => hPB_prime.ne_top (Ideal.eq_top_of_isUnit_mem PB
          ((hmem_Q 1).mp (htop ▸ Submodule.mem_top)) isUnit_one), fun {a b} hab => ?_⟩
      rcases Ideal.Quotient.mk_surjective a with ⟨Fa, rfl⟩
      rcases Ideal.Quotient.mk_surjective b with ⟨Fb, rfl⟩
      rw [← map_mul, hmem_Q] at hab
      exact (hPB_prime.mem_or_mem hab).imp (hmem_Q Fa).mpr (hmem_Q Fb).mpr
    have hQ_ne : Q ≠ ⊥ := fun hbot => hFB_notPS <| by
      have : Ideal.Quotient.mk PS FB = 0 :=
        Ideal.mem_bot.mp (hbot ▸ (hmem_Q FB).mpr hFB_PB)
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    -- Show `s := mk PS (X (none, idx₀)) ∉ Q` using `closure (π '' B) = Set.univ`!
    have hs_notQ : Ideal.Quotient.mk PS (MvPolynomial.X (none, idx₀)) ∉ Q := by
      rw [hmem_Q]; intro hmem
      let U₀ : Set Sv := {q | q.1.rep idx₀ ≠ 0}
      have hU₀_open : IsOpen U₀ := by
        have heq : U₀ = Subtype.val ⁻¹'
            {p : ProjSpace ι | MvPolynomial.eval p.rep (MvPolynomial.X idx₀) ≠ 0} := by
          ext q; simp [U₀]
        rw [heq]
        exact (isOpen_basic_proj (MvPolynomial.isHomogeneous_X ℂ idx₀)).preimage continuous_subtype_val
      have hzS_U₀ : π zS ∈ U₀ := by
        intro h0; have h0' : zRaw.2.rep idx₀ = 0 := h0
        have hti : T idx₀ = sq * zRaw.2.rep idx₀ := congrFun hsq idx₀
        exact hT_idx₀ (by rw [hti, h0', mul_zero])
      have hmeet : (U₀ ∩ π '' B).Nonempty := by
        by_contra hem
        have hsub : π '' B ⊆ U₀ᶜ := fun q hq hqU => hem ⟨q, hqU, hq⟩
        have hcl := closure_minimal hsub hU₀_open.isClosed_compl
        rw [hdens] at hcl
        exact hcl (Set.mem_univ (π zS)) hzS_U₀
      rcases hmeet with ⟨_, hqU₀, z₂, hz₂B, rfl⟩
      obtain ⟨z₃, hz₃B, hz₃C, hz₃0⟩ := hB_irred.2 ChartS
        {w | evalMultiProj w.1.1 (MvPolynomial.X (none, idx₀)) ≠ 0} hChart_open
        ((isOpen_basic_multiProj (isMultiHomogeneous_X none idx₀)).preimage hsCont)
        ⟨zB, hzB, hzB_C⟩ ⟨z₂, hz₂B, by simpa [evalMultiProj, U₀, π, secantMap] using hqU₀⟩
      have h0 : affMulti idxF (sCont z₃) (none, idx₀) = 0 := by
        simpa using hmem _ ⟨sCont z₃, ⟨z₃, ⟨hz₃B, hz₃C⟩, rfl⟩, rfl⟩
      exact mul_ne_zero (by simpa [evalMultiProj, multiRep] using hz₃0) (inv_ne_zero (hz₃C none)) h0
    let gD : τ → D := fun t => Ideal.Quotient.mk PS (MvPolynomial.X (none, ω' t))
    let sD : D := Ideal.Quotient.mk PS (MvPolynomial.X (none, idx₀))
    have hnot_ai := MO115639Sec5Alg.not_algIndep_quotient_of_prime_ne_bot
      emb hemb_inj hQ_prime hQ_ne (le_refl _) gD hs_notQ
    let _ : IsDomain (D ⧸ Q) := (Ideal.Quotient.isDomain_iff_prime Q).mpr hQ_prime
    rw [algebraicIndependent_iff] at hnot_ai; push Not at hnot_ai
    rcases hnot_ai with ⟨H, hH_ev, hH_ne⟩
    -- Extract the homogeneous polynomial `GH : MvPolynomial ι ℂ` vanishing on `Sv`!
    let GH : MvPolynomial ι ℂ :=
      MO115639Sec5Alg.clearedEval H.totalDegree
        (fun t => MvPolynomial.X (ω' t)) (MvPolynomial.X idx₀) H
    have hGH_hom : GH.IsHomogeneous H.totalDegree := by
      unfold GH MO115639Sec5Alg.clearedEval
      refine Finset.sum_induction _ (fun p : MvPolynomial ι ℂ => p.IsHomogeneous H.totalDegree)
        (fun _ _ => MvPolynomial.IsHomogeneous.add) (MvPolynomial.isHomogeneous_zero ι ℂ _)
        fun m hm => ?_
      have hle := MO115639Sec5Alg.sum_le_totalDegree_of_mem_support hm
      have hp1 : (∏ t : τ, (MvPolynomial.X (ω' t) : MvPolynomial ι ℂ) ^ m t).IsHomogeneous
          (∑ t : τ, m t) := by
        simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun t => (MvPolynomial.X (ω' t) : MvPolynomial ι ℂ) ^ m t) (fun t => m t)
          (fun t _ => by simpa using (MvPolynomial.isHomogeneous_X ℂ (ω' t)).pow (m t))
      have hp2 : ((MvPolynomial.X idx₀ : MvPolynomial ι ℂ) ^
          (H.totalDegree - ∑ t : τ, m t)).IsHomogeneous (H.totalDegree - ∑ t : τ, m t) := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ idx₀).pow _
      simpa only [zero_add, Nat.add_sub_of_le hle] using
        ((MvPolynomial.isHomogeneous_C ι (MvPolynomial.coeff m H)).mul hp1).mul hp2
    have hGH_PB : MvPolynomial.rename (fun i : ι => ((none : Option (Fin r)), i)) GH ∈ PB := by
      rw [← hmem_Q, ← Ideal.Quotient.eq_zero_iff_mem]
      apply IsFractionRing.injective (D ⧸ Q) (FractionRing (D ⧸ Q))
      rw [map_zero]
      let φQ : Rbig →ₐ[ℂ] FractionRing (D ⧸ Q) :=
        (IsScalarTower.toAlgHom ℂ (D ⧸ Q) (FractionRing (D ⧸ Q))).comp
          ((Ideal.Quotient.mkₐ ℂ Q).comp mkS)
      have hsQ_ne : φQ (MvPolynomial.X (none, idx₀)) ≠ 0 := fun h0 => hs_notQ <|
        Ideal.Quotient.eq_zero_iff_mem.mp
          (IsFractionRing.injective (D ⧸ Q) (FractionRing (D ⧸ Q)) (h0.trans (map_zero _).symm))
      exact map_rename_clearedEval_eq_zero (fun i : ι => ((none : Option (Fin r)), i))
        ω' idx₀ φQ hsQ_ne H hH_ev
    have hGH_BC : ∀ y ∈ B ∩ ChartS, MvPolynomial.eval (π y).1.rep GH = 0 := by
      intro y ⟨hyB, hyC⟩
      have h0 : MvPolynomial.eval (affMulti idxF (sCont y))
          (MvPolynomial.rename (fun i : ι => ((none : Option (Fin r)), i)) GH) = 0 :=
        hGH_PB _ ⟨sCont y, ⟨y, ⟨hyB, hyC⟩, rfl⟩, rfl⟩
      rw [MvPolynomial.eval_rename] at h0
      have harg : (affMulti idxF (sCont y) ∘ fun i : ι => ((none : Option (Fin r)), i)) =
          (multiRep y.1.1 (none, idxF none))⁻¹ • (π y).1.rep := by
        ext i; simp [affMulti, multiRep, sCont, π, secantMap, mul_comm]
      rw [harg, eval_homog_scale hGH_hom] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (inv_ne_zero (hyC none)))
    have hGH_B : ∀ y ∈ B, MvPolynomial.eval (π y).1.rep GH = 0 := fun y hyB => by
      by_contra hne
      obtain ⟨y', hy'B, hy'C, hy'G⟩ := hB_irred.2 ChartS
        {w | MvPolynomial.eval (π w).1.rep GH ≠ 0} hChart_open
        (((isOpen_basic_proj hGH_hom).preimage continuous_subtype_val).preimage
          (continuous_secantMap X r))
        ⟨zB, hzB, hzB_C⟩ ⟨y, hyB, hne⟩
      exact hy'G (hGH_BC y' ⟨hy'B, hy'C⟩)
    have hGH_Sv : ∀ q : Sv, MvPolynomial.eval q.1.rep GH = 0 := by
      have hcl := closure_minimal
        (s := π '' B) (t := {q : Sv | MvPolynomial.eval q.1.rep GH = 0})
        (by rintro _ ⟨y, hyB, rfl⟩; exact hGH_B y hyB)
        ((isClosed_zero_proj hGH_hom).preimage continuous_subtype_val)
      rw [hdens] at hcl
      exact fun q => hcl (Set.mem_univ q)
    have hcl_sumτ : MO115639Sec5Alg.clearedEval H.totalDegree
        (fun t => sumτ (ω' t)) (sumτ idx₀) H = 0 := by
      have hbd : MvPolynomial.bind₁ sumτ GH =
          MO115639Sec5Alg.clearedEval H.totalDegree (fun t => sumτ (ω' t)) (sumτ idx₀) H := by
        unfold GH MO115639Sec5Alg.clearedEval
        simp [map_sum, map_mul, map_prod, map_pow]
      rw [← hbd]
      have hbd2 : MvPolynomial.bind₁ sumτ GH =
          MvPolynomial.bind₁ Ψτ (MvPolynomial.rename (fun i : ι => ((none : Option (Fin r)), i)) GH) := by
        rw [MvPolynomial.bind₁_rename]; rfl
      rw [hbd2]
      by_contra hne
      -- Wait: contrapositive! If `bind₁ sumτ GH = 0`, we're done; prove `= 0` via `mvPoly_eq_zero_of_eval_eq_zero_on`!
      apply hne
      let Hne : Rτ := (Matrix.of fun a b : Fin r => segτ a (σ b)).det * sumτ idx₀
      have hHne : Hne ≠ 0 := fun h0 => by
        have hev := congrArg (MvPolynomial.eval (0 : τ → ℂ)) h0
        simp only [Hne, map_mul, map_zero, mvPoly_eval_det, hsumτ_0] at hev
        have hm : (Matrix.of fun a b : Fin r => MvPolynomial.eval 0 (segτ a (σ b))) =
            Matrix.of fun a b : Fin r => xVec a (σ b) := by
          ext a b; dsimp only [Matrix.of_apply]
          rcases hσ : σ b with ⟨i, j, k⟩
          simp only [segτ, map_mul, xVec, pureTensor]; congr 1; congr 1
          · by_cases hp : ((a, Sum.inl i) : β) = p0 <;> simp [uτ, hp]
          · exact Fin.cases (by simp [vτ, hv0 a]) (fun _ => by simp [vτ]) j
          · exact Fin.cases (by simp [wτ, hw0 a]) (fun _ => by simp [wτ]) k
        have hm' : (Matrix.of fun a b : Fin r =>
            MvPolynomial.eval 0 ((Matrix.of fun a' b' => segτ a' (σ b')) a b)) =
            Matrix.of fun a b : Fin r => xVec a (σ b) := hm
        rw [hm'] at hev; exact mul_ne_zero hdet_σ hT_idx₀ hev
      rw [← hbd2]
      refine mvPoly_eq_zero_of_eval_eq_zero_on hHne fun x hx => ?_
      have hdx : (Matrix.of fun a b : Fin r => MvPolynomial.eval x (segτ a (σ b))).det ≠ 0 := by
        have := left_ne_zero_of_mul (by simpa only [Hne, map_mul] using hx)
        rwa [mvPoly_eval_det] at this
      have hsx0 : MvPolynomial.eval x (sumτ idx₀) ≠ 0 :=
        right_ne_zero_of_mul (by simpa only [Hne, map_mul] using hx)
      let vx : Fin r → ι → ℂ := fun a idx => MvPolynomial.eval x (segτ a idx)
      let tx : ι → ℂ := fun idx => MvPolynomial.eval x (sumτ idx)
      have hvx_li : LinearIndependent ℂ vx := by
        rw [Fintype.linearIndependent_iff]; intro c hc a
        have hvm : (Matrix.of fun a b : Fin r => vx a (σ b)).vecMul c = 0 := funext fun b => by
          simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            using congrFun hc (σ b)
        exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdx hvm) a
      have hvx_ne : ∀ a, vx a ≠ 0 := fun a => hvx_li.ne_zero a
      have htx_ne : tx ≠ 0 := fun h0 => hsx0 (congrFun h0 idx₀)
      let zxRaw : (Fin r → ProjSpace ι) × ProjSpace ι :=
        (fun a => Projectivization.mk ℂ (vx a) (hvx_ne a), Projectivization.mk ℂ tx htx_ne)
      have hzxAmb : zxRaw ∈ IncidenceAmbient X r := fun a => by
        have hvx_eq : vx a = pureTensor (fun i => MvPolynomial.eval x (uτ a i))
            (fun j => MvPolynomial.eval x (vτ a j)) (fun k => MvPolynomial.eval x (wτ a k)) := by
          ext idx; simp [vx, segτ, pureTensor]
        simpa only [zxRaw, hvx_eq] using mk_pureTensor_mem_tripleSegre _ _ _ (hvx_eq ▸ hvx_ne a)
      choose cxa hcxa_ne hcxa using fun a => proj_mk_rep_scale (hvx_ne a)
      obtain ⟨cxq, hcxq_ne, hcxq⟩ := proj_mk_rep_scale htx_ne
      have hzxOpen : (⟨zxRaw, hzxAmb⟩ : IncidenceAmbient X r) ∈ openSecantIncidence X r := by
        refine ⟨?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]; intro c hc a
          have : ∑ b : Fin r, (c b * (cxa b)⁻¹) • vx b = 0 := by
            have h1 : ∀ b, (c b * (cxa b)⁻¹) • vx b = c b • (zxRaw.1 b).rep := fun b => by
              rw [hcxa b, smul_smul]; congr 1; field_simp [hcxa_ne b]
            simpa [h1] using hc
          exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hvx_li _ this a)).resolve_right
            (inv_ne_zero (hcxa_ne a))
        · have hrep : zxRaw.2.rep = ∑ a : Fin r, (cxq⁻¹ * cxa a) • (zxRaw.1 a).rep := by
            ext idx
            have hqi : tx idx = cxq * zxRaw.2.rep idx := congrFun hcxq idx
            have hti : tx idx = ∑ a : Fin r, cxa a * (zxRaw.1 a).rep idx := by
              simp only [tx, sumτ, map_sum]
              exact Finset.sum_congr rfl fun a _ => congrFun (hcxa a) idx
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            calc zxRaw.2.rep idx = cxq⁻¹ * (cxq * zxRaw.2.rep idx) := by field_simp [hcxq_ne]
              _ = cxq⁻¹ * ∑ a, cxa a * (zxRaw.1 a).rep idx := by rw [← hqi, hti]
              _ = _ := by simp [Finset.mul_sum, mul_assoc]
          rw [hrep]
          exact Submodule.sum_mem _ fun a _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      let zxS : S := ⟨⟨zxRaw, hzxAmb⟩, subset_closure hzxOpen⟩
      rw [MvPolynomial.eval_bind₁_eq]; change MvPolynomial.eval tx GH = 0
      have hgz : MvPolynomial.eval zxRaw.2.rep GH = 0 := hGH_Sv (π zxS)
      rw [hcxq, eval_homog_scale hGH_hom, hgz, mul_zero]
    exact hH_ne (hjac_clear H hcl_sumτ)
  -- Construct `U₁ : Set Sv` (open, nonempty, every fiber finite)!
  have _ : TopologicalSpace.NoetherianSpace (Wᶜ : Set S) := inferInstance
  have hcomp_fin : (irreducibleComponents (Wᶜ : Set S)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let bad : Set Sv := ⋃ B ∈ irreducibleComponents (Wᶜ : Set S),
    closure (π '' (((↑) : (Wᶜ : Set S) → S) '' B))
  have hbad_closed : IsClosed bad := hcomp_fin.isClosed_biUnion fun _ _ => isClosed_closure
  let U₁ : Set Sv := badᶜ
  have hU₁_open : IsOpen U₁ := hbad_closed.isOpen_compl
  have hU₁_ne : U₁.Nonempty := by
    by_contra hem
    have hbad_univ : bad = Set.univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hem)
    -- In irreducible `Sv`, finite union of proper closed sets cannot be `univ`!
    have hnot : ∀ (t : Set (Set (Wᶜ : Set S))), t.Finite →
        (∀ B ∈ t, closure (π '' (((↑) : (Wᶜ : Set S) → S) '' B)) ≠ Set.univ) →
        (⋃ B ∈ t, closure (π '' (((↑) : (Wᶜ : Set S) → S) '' B))) ≠ Set.univ := by
      intro t ht; refine Set.Finite.induction_on t ht (by simp; exact hSv_univ.1.ne_empty.symm) ?_
      intro B t _ ht' ih hall huniv
      rw [Set.biUnion_insert] at huniv
      have h1 : (closure (π '' (((↑) : (Wᶜ : Set S) → S) '' B)))ᶜ.Nonempty :=
        Set.nonempty_compl.mpr (hall B (Set.mem_insert B t))
      have h2 : (⋃ B' ∈ t, closure (π '' (((↑) : (Wᶜ : Set S) → S) '' B')))ᶜ.Nonempty :=
        Set.nonempty_compl.mpr (ih fun B' hB' => hall B' (Set.mem_insert_of_mem B hB'))
      have ht_cl : IsClosed (⋃ B' ∈ t, closure (π '' (((↑) : (Wᶜ : Set S) → S) '' B'))) :=
        ht'.isClosed_biUnion fun _ _ => isClosed_closure
      rcases h1 with ⟨q₁, hq₁⟩; rcases h2 with ⟨q₂, hq₂⟩
      obtain ⟨q₃, _, h31, h32⟩ := hSv_univ.2 _ _ isClosed_closure.isOpen_compl ht_cl.isOpen_compl
        ⟨q₁, trivial, hq₁⟩ ⟨q₂, trivial, hq₂⟩
      have hmem : q₃ ∈ _ ∪ _ := huniv ▸ Set.mem_univ q₃
      exact hmem.elim h31 h32
    exact hnot _ hcomp_fin (fun B hB => hB_nondense _ hB) hbad_univ
  have hU₁_fin : ∀ q ∈ U₁, (π ⁻¹' {q}).Finite := fun q hq =>
    hW_fin q fun z hz => by
      by_contra hzWc
      let zW : (Wᶜ : Set S) := ⟨z, hzWc⟩
      refine hq (Set.mem_iUnion₂.mpr ⟨irreducibleComponent zW,
        irreducibleComponent_mem_irreducibleComponents zW, subset_closure ?_⟩)
      have hzq : π z = q := hz
      exact ⟨z, ⟨zW, mem_irreducibleComponent, rfl⟩, hzq⟩
  -- Substep C: Chevalley + Hilbert Nullstellensatz gives nonempty open `U₂ ⊆ Set.range π`.
  obtain ⟨U₂, hU₂_open, hU₂_ne, hU₂_surj⟩ :=
    exists_open_nonempty_subset_range_secantMap zS idx₀
      (fun h0 => hT_idx₀ (by
        have hti : T idx₀ = sq * zRaw.2.rep idx₀ := congrFun hsq idx₀
        have h0' : zRaw.2.rep idx₀ = 0 := h0
        rw [hti, h0', mul_zero]))
      ((hW_decomp zS hzS_W).1)
  -- Substep D: `U := U₁ ∩ U₂` is open, nonempty, dense in `Sv`, with every fiber nonempty & finite!
  rcases hU₁_ne with ⟨q₁, hq₁⟩; rcases hU₂_ne with ⟨q₂, hq₂⟩
  have hU_open : IsOpen (U₁ ∩ U₂) := hU₁_open.inter hU₂_open
  obtain ⟨q₀, _, hq₀1, hq₀2⟩ := hSv_univ.2 U₁ U₂ hU₁_open hU₂_open
    ⟨q₁, trivial, hq₁⟩ ⟨q₂, trivial, hq₂⟩
  have hU_dense : Dense (U₁ ∩ U₂) := by
    rw [dense_iff_inter_open]
    intro V hV ⟨qV, hqV⟩
    obtain ⟨q', _, hq'V, hq'U⟩ := hSv_univ.2 V (U₁ ∩ U₂) hV hU_open
      ⟨qV, trivial, hqV⟩ ⟨q₀, trivial, hq₀1, hq₀2⟩
    exact ⟨q', hq'V, hq'U⟩
  exact ⟨U₁ ∩ U₂, hU_open, ⟨q₀, hq₀1, hq₀2⟩, hU_dense,
    fun q hq => ⟨hU₂_surj q hq.2, hU₁_fin q hq.1⟩⟩

/-! ### Section 6: Explicit `Seg(ℂℙ³ × ℂℙ⁸ × ℂℙ⁸)` (`r = 14`) witness on `{0, 1, 2}³` -/

def mu1 : Fin 3 → ℂ
  | 0 => 1
  | 1 => -2
  | 2 => 1

lemma mu1_ne_zero (t : Fin 3) : mu1 t ≠ 0 := by
  fin_cases t <;> norm_num [mu1]

lemma sum_mu1_pow {e : ℕ} (he : e ≤ 1) :
    ∑ t : Fin 3, mu1 t * (t.1 : ℂ) ^ e = 0 := by
  interval_cases e <;> norm_num [Fin.sum_univ_three, mu1]

def mu3 (p : Fin 3 × Fin 3 × Fin 3) : ℂ :=
  mu1 p.1 * mu1 p.2.1 * mu1 p.2.2

lemma mu3_ne_zero (p : Fin 3 × Fin 3 × Fin 3) : mu3 p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mu1_ne_zero p.1) (mu1_ne_zero p.2.1)) (mu1_ne_zero p.2.2)

def uCube (p : Fin 3 × Fin 3 × Fin 3) (i : Fin 4) : ℂ :=
  (MO115639Cert.uNat (p.1.1, p.2.1.1, p.2.2.1) i.1 : ℂ)

def vCube (p : Fin 3 × Fin 3 × Fin 3) (j : Fin 9) : ℂ :=
  (MO115639Cert.vNat (p.1.1, p.2.1.1, p.2.2.1) j.1 : ℂ)

def wCube (p : Fin 3 × Fin 3 × Fin 3) (k : Fin 9) : ℂ :=
  (MO115639Cert.wNat (p.1.1, p.2.1.1, p.2.2.1) k.1 : ℂ)

lemma cube_sum_eq_zero (idx : SegreIdx 3 8 8) :
    ∑ p : Fin 3 × Fin 3 × Fin 3,
      mu3 p * pureTensor (uCube p) (vCube p) (wCube p) idx = 0 := by
  rcases idx with ⟨i, j, k⟩
  have hu : ∃ a b c : ℕ, a + b + c ≤ 1 ∧ ∀ p : Fin 3 × Fin 3 × Fin 3,
      uCube p i = (p.1.1 : ℂ) ^ a * (p.2.1.1 : ℂ) ^ b * (p.2.2.1 : ℂ) ^ c := by
    fin_cases i
    · exact ⟨0, 0, 0, by omega, fun _ => by simp [uCube, MO115639Cert.uNat]⟩
    · exact ⟨1, 0, 0, by omega, fun _ => by simp [uCube, MO115639Cert.uNat]⟩
    · exact ⟨0, 1, 0, by omega, fun _ => by simp [uCube, MO115639Cert.uNat]⟩
    · exact ⟨0, 0, 1, by omega, fun _ => by simp [uCube, MO115639Cert.uNat]⟩
  have hv : ∃ a b c : ℕ, a + b + c ≤ 2 ∧ ∀ p : Fin 3 × Fin 3 × Fin 3,
      vCube p j = (p.1.1 : ℂ) ^ a * (p.2.1.1 : ℂ) ^ b * (p.2.2.1 : ℂ) ^ c := by
    fin_cases j
    · exact ⟨0, 0, 0, by omega, fun _ => by simp [vCube, MO115639Cert.vNat]⟩
    · exact ⟨1, 0, 0, by omega, fun _ => by simp [vCube, MO115639Cert.vNat]⟩
    · exact ⟨0, 1, 0, by omega, fun _ => by simp [vCube, MO115639Cert.vNat]⟩
    · exact ⟨0, 0, 1, by omega, fun _ => by simp [vCube, MO115639Cert.vNat]⟩
    · exact ⟨2, 0, 0, by omega, fun _ => by simp [vCube, MO115639Cert.vNat, sq]⟩
    · exact ⟨0, 2, 0, by omega, fun _ => by simp [vCube, MO115639Cert.vNat, sq]⟩
    · exact ⟨0, 0, 2, by omega, fun _ => by simp [vCube, MO115639Cert.vNat, sq]⟩
    · exact ⟨1, 1, 0, by omega, fun _ => by simp [vCube, MO115639Cert.vNat]⟩
    · exact ⟨1, 0, 1, by omega, fun _ => by simp [vCube, MO115639Cert.vNat]⟩
  have hw : ∃ a b c : ℕ, a + b + c ≤ 2 ∧ ∀ p : Fin 3 × Fin 3 × Fin 3,
      wCube p k = (p.1.1 : ℂ) ^ a * (p.2.1.1 : ℂ) ^ b * (p.2.2.1 : ℂ) ^ c := by
    fin_cases k
    · exact ⟨0, 0, 0, by omega, fun _ => by simp [wCube, MO115639Cert.wNat]⟩
    · exact ⟨1, 0, 0, by omega, fun _ => by simp [wCube, MO115639Cert.wNat]⟩
    · exact ⟨0, 1, 0, by omega, fun _ => by simp [wCube, MO115639Cert.wNat]⟩
    · exact ⟨0, 0, 1, by omega, fun _ => by simp [wCube, MO115639Cert.wNat]⟩
    · exact ⟨2, 0, 0, by omega, fun _ => by simp [wCube, MO115639Cert.wNat, sq]⟩
    · exact ⟨0, 2, 0, by omega, fun _ => by simp [wCube, MO115639Cert.wNat, sq]⟩
    · exact ⟨0, 0, 2, by omega, fun _ => by simp [wCube, MO115639Cert.wNat, sq]⟩
    · exact ⟨1, 1, 0, by omega, fun _ => by simp [wCube, MO115639Cert.wNat]⟩
    · exact ⟨0, 1, 1, by omega, fun _ => by simp [wCube, MO115639Cert.wNat]⟩
  rcases hu with ⟨a₁, b₁, c₁, h1, hu⟩
  rcases hv with ⟨a₂, b₂, c₂, h2, hv⟩
  rcases hw with ⟨a₃, b₃, c₃, h3, hw⟩
  set A := a₁ + a₂ + a₃
  set B := b₁ + b₂ + b₃
  set C := c₁ + c₂ + c₃
  have hfac : (∑ p : Fin 3 × Fin 3 × Fin 3,
        mu3 p * pureTensor (uCube p) (vCube p) (wCube p) (i, j, k)) =
      (∑ x : Fin 3, mu1 x * (x.1 : ℂ) ^ A) *
      (∑ y : Fin 3, mu1 y * (y.1 : ℂ) ^ B) *
      (∑ z : Fin 3, mu1 z * (z.1 : ℂ) ^ C) := by
    calc (∑ p : Fin 3 × Fin 3 × Fin 3,
            mu3 p * pureTensor (uCube p) (vCube p) (wCube p) (i, j, k))
        = ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3,
            (mu1 x * (x.1 : ℂ) ^ A) * ((mu1 y * (y.1 : ℂ) ^ B) * (mu1 z * (z.1 : ℂ) ^ C)) := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [mu3, pureTensor, hu, hv, hw, A, B, C, pow_add]; ring
      _ = _ := by
          simp only [← Finset.mul_sum]
          rw [← Finset.sum_mul, mul_assoc]
          congr 1; rw [← Finset.sum_mul]
  rw [hfac]
  rcases (show A ≤ 1 ∨ B ≤ 1 ∨ C ≤ 1 by omega) with hA | hB | hC
  · simp [sum_mu1_pow hA]
  · simp [sum_mu1_pow hB]
  · simp [sum_mu1_pow hC]

def ptsPF : Fin 14 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 0, 0) | 1 => (0, 0, 1) | 2 => (0, 0, 2) | 3 => (0, 1, 0)
  | 4 => (0, 2, 1) | 5 => (0, 2, 2) | 6 => (1, 0, 0) | 7 => (1, 0, 1)
  | 8 => (1, 1, 0) | 9 => (1, 2, 0) | 10 => (2, 0, 0) | 11 => (2, 0, 2)
  | 12 => (2, 1, 1) | 13 => (2, 2, 0)

def ptsQF : Fin 13 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 1, 1) | 1 => (0, 1, 2) | 2 => (0, 2, 0) | 3 => (1, 0, 2)
  | 4 => (1, 1, 1) | 5 => (1, 1, 2) | 6 => (1, 2, 1) | 7 => (1, 2, 2)
  | 8 => (2, 0, 1) | 9 => (2, 1, 0) | 10 => (2, 1, 2) | 11 => (2, 2, 1)
  | 12 => (2, 2, 2)

def cubeInv : Fin 3 × Fin 3 × Fin 3 → Fin 14 ⊕ Fin 13
  | (0, 0, 0) => .inl 0  | (0, 0, 1) => .inl 1  | (0, 0, 2) => .inl 2
  | (0, 1, 0) => .inl 3  | (0, 1, 1) => .inr 0  | (0, 1, 2) => .inr 1
  | (0, 2, 0) => .inr 2  | (0, 2, 1) => .inl 4  | (0, 2, 2) => .inl 5
  | (1, 0, 0) => .inl 6  | (1, 0, 1) => .inl 7  | (1, 0, 2) => .inr 3
  | (1, 1, 0) => .inl 8  | (1, 1, 1) => .inr 4  | (1, 1, 2) => .inr 5
  | (1, 2, 0) => .inl 9  | (1, 2, 1) => .inr 6  | (1, 2, 2) => .inr 7
  | (2, 0, 0) => .inl 10 | (2, 0, 1) => .inr 8  | (2, 0, 2) => .inl 11
  | (2, 1, 0) => .inr 9  | (2, 1, 1) => .inl 12 | (2, 1, 2) => .inr 10
  | (2, 2, 0) => .inl 13 | (2, 2, 1) => .inr 11 | (2, 2, 2) => .inr 12

def pqEquivCube : Fin 14 ⊕ Fin 13 ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun := Sum.elim ptsPF ptsQF
  invFun := cubeInv
  left_inv x := by
    rcases x with a | b
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
  right_inv p := by rcases p with ⟨x, y, z⟩; fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

lemma ptsPF_val (a : Fin 14) :
    ((ptsPF a).1.1, (ptsPF a).2.1.1, (ptsPF a).2.2.1) = MO115639Cert.ptsP a.1 := by
  fin_cases a <;> rfl

lemma ptsQF_val (b : Fin 13) :
    ((ptsQF b).1.1, (ptsQF b).2.1.1, (ptsQF b).2.2.1) = MO115639Cert.ptsQExt b.1 := by
  fin_cases b <;> rfl

end MO115639Geom

open MO115639Geom

theorem OMA.solution : type_of% @OMA.S_mo_115639.main := by
  refine ⟨3, 8, 8, 14, by omega, by omega, by omega, by omega, ?_⟩
  let _ := OMA.S_mo_115639.projZariskiTopology (OMA.S_mo_115639.SegreIdx 3 8 8)
  let _ := OMA.S_mo_115639.incidenceAmbientTopology (OMA.S_mo_115639.tripleSegre 3 8 8) 14
  let uP : Fin 14 → Fin 4 → ℂ := fun a i => mu3 (ptsPF a) * uCube (ptsPF a) i
  let vP : Fin 14 → Fin 9 → ℂ := fun a => vCube (ptsPF a)
  let wP : Fin 14 → Fin 9 → ℂ := fun a => wCube (ptsPF a)
  have huP0 : ∀ a : Fin 14, uP a 0 ≠ 0 := fun a => by
    simp [uP, uCube, MO115639Cert.uNat, mu3_ne_zero]
  have hvP0 : ∀ a : Fin 14, vP a 0 = 1 := fun _ => by simp [vP, vCube, MO115639Cert.vNat]
  have hwP0 : ∀ a : Fin 14, wP a 0 = 1 := fun _ => by simp [wP, wCube, MO115639Cert.wNat]
  -- Transfer `MO115639Cert.terracini_linearIndependent` to `terrBasis uP vP wP`!
  have hterr : LinearIndependent ℂ (MO115639Geom.terrBasis uP vP wP) := by
    let toFin280 : TerrParam 3 8 8 14 → Fin 280
      | (a, Sum.inl i) => ⟨20 * a.1 + i.1, by omega⟩
      | (a, Sum.inr (Sum.inl j)) => ⟨20 * a.1 + 4 + j.1, by omega⟩
      | (a, Sum.inr (Sum.inr k)) => ⟨20 * a.1 + 12 + k.1, by omega⟩
    have hinj : Function.Injective toFin280 := by
      rintro ⟨a₁, i₁ | j₁ | k₁⟩ ⟨a₂, i₂ | j₂ | k₂⟩ h <;>
        simp only [toFin280, Fin.mk.injEq] at h
      · have : i₁.1 < 4 := i₁.2; have : i₂.1 < 4 := i₂.2
        have ha : a₁.1 = a₂.1 := by omega
        exact Prod.ext (Fin.ext ha) (congrArg Sum.inl (Fin.ext (by omega)))
      · omega
      · omega
      · omega
      · have : j₁.1 < 8 := j₁.2; have : j₂.1 < 8 := j₂.2
        have ha : a₁.1 = a₂.1 := by omega
        exact Prod.ext (Fin.ext ha) (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega)))
      · omega
      · omega
      · omega
      · have : k₁.1 < 8 := k₁.2; have : k₂.1 < 8 := k₂.2
        have ha : a₁.1 = a₂.1 := by omega
        exact Prod.ext (Fin.ext ha) (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega)))
    let sc : TerrParam 3 8 8 14 → ℂ
      | (_, Sum.inl _) => 1
      | (a, Sum.inr _) => mu3 (ptsPF a)
    have hsc_ne : ∀ p, sc p ≠ 0 := by
      rintro ⟨a, _ | _ | _⟩
      · exact one_ne_zero
      · exact mu3_ne_zero (ptsPF a)
      · exact mu3_ne_zero (ptsPF a)
    have hrow : ∀ (p : TerrParam 3 8 8 14) (idx : OMA.S_mo_115639.SegreIdx 3 8 8),
        terrBasis uP vP wP p idx =
          sc p * (MO115639Cert.terrRowNat (toFin280 p).1 idx : ℂ) := by
      rintro ⟨a, i | j | k⟩ ⟨ci, cj, ck⟩
      · have hd : (20 * a.1 + i.1) / 20 = a.1 := by omega
        have hm : (20 * a.1 + i.1) % 20 = i.1 := by omega
        have hb : Nat.ble (i.1 + 1) 4 = true := Nat.ble_eq.mpr i.2
        simp only [terrBasis, pureTensor, sc, one_mul, toFin280, MO115639Cert.terrRowNat,
          MO115639Cert.terrRowRaw, hd, hm, hb, cond_true, vP, wP, vCube, wCube, ptsPF_val a,
          Nat.cast_mul]
        congr 2
        by_cases hci : ci = i
        · subst hci; simp
        · have hne : ci.1 ≠ i.1 := fun h => hci (Fin.ext h)
          cases hbeq : ci.1.beq i.1 <;> [simp [hci]; exact absurd (Nat.eq_of_beq_eq_true hbeq) hne]
      · have hd : (20 * a.1 + 4 + j.1) / 20 = a.1 := by omega
        have hm : (20 * a.1 + 4 + j.1) % 20 = 4 + j.1 := by omega
        have hb4 : Nat.ble (4 + j.1 + 1) 4 = false := by
          by_contra h; exact absurd (Nat.le_of_ble_eq_true (Bool.eq_true_of_not_eq_false h)) (by omega)
        have hb12 : Nat.ble (4 + j.1 + 1) 12 = true := Nat.ble_eq.mpr (by omega)
        have hsub : 4 + j.1 - 3 = j.1 + 1 := by omega
        simp only [terrBasis, pureTensor, sc, toFin280, MO115639Cert.terrRowNat,
          MO115639Cert.terrRowRaw, hd, hm, hb4, hb12, hsub, cond_false, cond_true,
          uP, wP, uCube, wCube, ptsPF_val a, Nat.cast_mul]
        by_cases hcj : cj = j.succ
        · subst hcj; simp; ring
        · have hbeq : cj.1.beq (j.1 + 1) = false := by
            by_contra h
            exact hcj (Fin.ext (Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false h)))
          rw [if_neg hcj, hbeq]; simp
      · have hd : (20 * a.1 + 12 + k.1) / 20 = a.1 := by omega
        have hm : (20 * a.1 + 12 + k.1) % 20 = 12 + k.1 := by omega
        have hb4 : Nat.ble (12 + k.1 + 1) 4 = false := by
          by_contra h; exact absurd (Nat.le_of_ble_eq_true (Bool.eq_true_of_not_eq_false h)) (by omega)
        have hb12 : Nat.ble (12 + k.1 + 1) 12 = false := by
          by_contra h; exact absurd (Nat.le_of_ble_eq_true (Bool.eq_true_of_not_eq_false h)) (by omega)
        have hsub : 12 + k.1 - 11 = k.1 + 1 := by omega
        simp only [terrBasis, pureTensor, sc, toFin280, MO115639Cert.terrRowNat,
          MO115639Cert.terrRowRaw, hd, hm, hb4, hb12, hsub, cond_false,
          uP, vP, uCube, vCube, ptsPF_val a, Nat.cast_mul]
        by_cases hck : ck = k.succ
        · subst hck; simp; ring
        · have hbeq : ck.1.beq (k.1 + 1) = false := by
            by_contra h
            exact hck (Fin.ext (Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false h)))
          rw [if_neg hck, hbeq]; simp
    have hli_comp := MO115639Cert.terracini_linearIndependent.comp toFin280 hinj
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have hsum : ∑ q : TerrParam 3 8 8 14,
        (c q * sc q) • (fun idx => (MO115639Cert.terrRowNat (toFin280 q).1 idx : ℂ)) = 0 := by
      ext idx; have := congrFun hc idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow, ← mul_assoc,
        Pi.zero_apply] at this ⊢
      exact this
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_comp _ hsum p)).resolve_right
      (hsc_ne p)
  refine ⟨MO115639Geom.isGenericallyFinite_of_terrBasis (by omega) uP vP wP huP0 hvP0 hwP0 hterr,
    ?_⟩
  -- Isolated-point component at `q := secantMap X 14 zS`!
  obtain ⟨hx_ne, hT_ne, hzAmb, hzOpen, hcomp, hopen⟩ :=
    MO115639Geom.isolated_component_of_terrBasis (by omega) uP vP wP huP0 hvP0 hwP0 hterr
  let zRaw := (fun a : Fin 14 => Projectivization.mk ℂ (MO115639Geom.pureTensor (uP a) (vP a) (wP a))
      (hx_ne a),
    Projectivization.mk ℂ (∑ a : Fin 14, MO115639Geom.pureTensor (uP a) (vP a) (wP a)) hT_ne)
  let zS : OMA.S_mo_115639.abstractSecantVariety (OMA.S_mo_115639.tripleSegre 3 8 8) 14 :=
    ⟨⟨zRaw, hzAmb⟩, subset_closure hzOpen⟩
  let q := OMA.S_mo_115639.secantMap (OMA.S_mo_115639.tripleSegre 3 8 8) 14 zS
  refine ⟨q, ⟨⟨zS, rfl⟩, hcomp, hopen⟩, ?_⟩
  -- Positive-dimensional component at the SAME `q` from the 13-point `Q` decomposition!
  let uy : Fin 14 → Fin 4 → ℂ := Fin.lastCases (uCube (0, 0, 0))
    fun b i => -mu3 (ptsQF b) * uCube (ptsQF b) i
  let vy : Fin 14 → Fin 9 → ℂ := Fin.lastCases (vCube (0, 0, 0)) fun b => vCube (ptsQF b)
  let wy : Fin 14 → Fin 9 → ℂ := Fin.lastCases (wCube (0, 0, 0)) fun b => wCube (ptsQF b)
  have hy_li : LinearIndependent ℂ (fun b : Fin 14 => pureTensor (uy b) (vy b) (wy b)) := by
    let scQ : Fin 14 → ℂ := Fin.lastCases 1 fun b => -mu3 (ptsQF b)
    have hscQ : ∀ b, scQ b ≠ 0 := Fin.lastCases
      (by dsimp only [scQ]; rw [Fin.lastCases_last]; exact one_ne_zero)
      (fun b => by simp [scQ, Fin.lastCases_castSucc, mu3_ne_zero (ptsQF b)])
    have hrowQ : ∀ (b : Fin 14) (idx : OMA.S_mo_115639.SegreIdx 3 8 8),
        pureTensor (uy b) (vy b) (wy b) idx = scQ b * (MO115639Cert.qExtRowNat b.1 idx : ℂ) := by
      refine Fin.lastCases ?_ ?_
      · intro ⟨ci, cj, ck⟩
        have hl : (Fin.last 13).1 = 13 := rfl
        simp only [pureTensor, uy, vy, wy, scQ, Fin.lastCases_last, one_mul, hl,
          uCube, vCube, wCube, MO115639Cert.qExtRowNat, MO115639Cert.qExtRowRaw,
          MO115639Cert.ptsQExt, Fin.val_zero, Nat.cast_mul]
      · intro b ⟨ci, cj, ck⟩
        simp only [Fin.lastCases_castSucc, pureTensor, uy, vy, wy, scQ, uCube, vCube, wCube,
          MO115639Cert.qExtRowNat, MO115639Cert.qExtRowRaw, Fin.val_castSucc, ← ptsQF_val b,
          Nat.cast_mul]
        ring
    rw [Fintype.linearIndependent_iff]; intro c hc b
    have hsum : ∑ b' : Fin 14,
        (c b' * scQ b') • (fun idx => (MO115639Cert.qExtRowNat b'.1 idx : ℂ)) = 0 := by
      ext idx; have := congrFun hc idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrowQ, ← mul_assoc,
        Pi.zero_apply] at this ⊢
      exact this
    exact (mul_eq_zero.mp
      (Fintype.linearIndependent_iff.mp MO115639Cert.qExt_linearIndependent _ hsum b)).resolve_right
      (hscQ b)
  have hT_eq : (∑ a : Fin 14, pureTensor (uP a) (vP a) (wP a)) =
      ∑ b : Fin 13, pureTensor (uy b.castSucc) (vy b.castSucc) (wy b.castSucc) := by
    ext idx
    have h0 := cube_sum_eq_zero idx
    rw [← Equiv.sum_comp pqEquivCube, Fintype.sum_sum_type] at h0
    simp only [pqEquivCube, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] at h0
    simp only [Finset.sum_apply, pureTensor, uP, vP, wP, uy, vy, wy, Fin.lastCases_castSucc]
    have hP : (∑ a : Fin 14, mu3 (ptsPF a) * uCube (ptsPF a) idx.1 *
          vCube (ptsPF a) idx.2.1 * wCube (ptsPF a) idx.2.2) =
        ∑ a : Fin 14, mu3 (ptsPF a) * pureTensor (uCube (ptsPF a))
          (vCube (ptsPF a)) (wCube (ptsPF a)) idx :=
      Finset.sum_congr rfl fun _ _ => by simp [pureTensor]; ring
    have hQ : (∑ b : Fin 13, -mu3 (ptsQF b) * uCube (ptsQF b) idx.1 *
          vCube (ptsQF b) idx.2.1 * wCube (ptsQF b) idx.2.2) =
        -(∑ b : Fin 13, mu3 (ptsQF b) * pureTensor (uCube (ptsQF b))
          (vCube (ptsQF b)) (wCube (ptsQF b)) idx) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp [pureTensor]; ring
    rw [hP, hQ]; linear_combination h0
  obtain ⟨_, hpos⟩ := MO115639Geom.hasPositiveDimensionalComponent_of_shorter_decomp
    (by omega) uy vy wy hy_li hT_ne hT_eq
  exact hpos
