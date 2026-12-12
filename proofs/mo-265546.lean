import OMAStatements.S_mo_265546
import Mathlib

-- Problem: mo-265546
-- Upstream: https://mathoverflow.net/questions/265546
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_265546
open OMA.S_mo_265546

lemma small (n : ℕ) : n < 2 ^ bitLen n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [bitLen]
    | succ n =>
      have := ih ((n+1)/2) (by omega)
      rw [bitLen, pow_succ]
      omega

lemma mono (m n : ℕ) (h : m ≤ n) : bitLen m ≤ bitLen n := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases m with
    | zero => simp [bitLen]
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        rw [bitLen, bitLen.eq_2 n]
        exact Nat.succ_le_succ (ih _ (by omega : (n+1)/2 < n+1) _ (by omega))

lemma oddLen (n : ℕ) : bitLen (2*n+1) = bitLen n + 1 := by
  rw [bitLen, show (2*n+1)/2 = n by omega]

lemma powLen (n : ℕ) : bitLen (2^n) = n+1 := by
  induction n with
  | zero => rw [pow_zero]; exact (oddLen 0).trans (by rw [bitLen])
  | succ n ih =>
    have h : 0 < 2^n := by positivity
    rw [pow_succ, show 2^n*2 = (2^n*2-1)+1 by omega, bitLen,
      show (2^n*2-1+1)/2 = 2^n by omega, ih]

lemma smashLen (x y : ℕ) : bitLen (smashHF x y) = bitLen x * bitLen y + 1 :=
  powLen _

variable {α β : Type} {N : α → ℕ} {d e : ℕ} {f g : α → ℕ}

def B (N : α → ℕ) (d : ℕ) (f : α → ℕ) :=
  ∃ C : ℕ, ∀ x, f x ≤ C * (N x + 1)^d

lemma B.down (h : B N d f) (p : ∀ x, g x ≤ f x) : B N d g := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun x => (p x).trans (h x)⟩

lemma B.up (h : B N d f) (p : d ≤ e) : B N e f := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun x => (h x).trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_right (by omega) p))⟩

lemma bc (N : α → ℕ) (d c : ℕ) : B N d (fun _ => c) :=
  ⟨c, fun x => Nat.le_mul_of_pos_right _ (by positivity)⟩

lemma bid (N : α → ℕ) : B N 1 N := ⟨1, by simp⟩

lemma B.add (h : B N d f) (p : B N d g) : B N d (fun x => f x + g x) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,p⟩ := p
  exact ⟨C+D, fun x => by rw [add_mul]; exact Nat.add_le_add (h x) (p x)⟩

lemma B.inc (h : B N d f) : B N d (fun x => f x + 1) := h.add (bc N d 1)

lemma B.mul (h : B N d f) (p : B N e g) : B N (d+e) (fun x => f x * g x) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,p⟩ := p
  exact ⟨C*D, fun x => by rw [pow_add, mul_mul_mul_comm]; exact Nat.mul_le_mul (h x) (p x)⟩

lemma B.subst {M F : β → ℕ} (h : B M d F) (v : α → β)
    (p : B N e (fun x => M (v x))) : B N (d*e) (fun x => F (v x)) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,p⟩ := p.inc
  exact ⟨C*D^d, fun x => by
    rw [mul_assoc, Nat.mul_comm d e, pow_mul, ← mul_pow]
    exact (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (p x) _))⟩

lemma entry {k : ℕ} (v : Fin k → ℕ) (i : Fin k) : v i ≤ maxNatTuple v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [maxNatTuple]
    by_cases h : i.val < k
    · exact le_trans (ih (fun j => v ⟨j.val, by omega⟩) ⟨i.val,h⟩) (le_max_left _ _)
    · have eq : i = ⟨k,by omega⟩ := Fin.ext (by simp; omega)
      rw [eq]
      exact le_max_right _ _

lemma tupleLe {k : ℕ} {v : Fin k → ℕ} {n : ℕ} (h : ∀ i, v i ≤ n) :
    maxNatTuple v ≤ n := by
  induction k with
  | zero => simp [maxNatTuple]
  | succ k ih =>
    rw [maxNatTuple]
    exact max_le (ih fun i => h _) (h _)

lemma tuples {k : ℕ} (v : α → Fin k → ℕ) (h : ∀ i, B N d (fun x => v x i)) :
    B N d (fun x => maxNatTuple (v x)) ∧ B N d (fun x => sumNatTuple (v x)) := by
  induction k with
  | zero => simpa only [maxNatTuple, sumNatTuple] using And.intro (bc N d 0) (bc N d 0)
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun x i => v x ⟨i.val,by omega⟩) (fun i => h _)
    simp only [maxNatTuple, sumNatTuple]
    exact ⟨(a.add (h ⟨k,by omega⟩)).down fun x => max_le (Nat.le_add_right ..)
      (Nat.le_add_left ..), b.add (h _)⟩


lemma B.pull {M F : β → ℕ} (h : B M d F) (v : α → β)
    (p : ∀ x, M (v x) ≤ N x) : B N d (fun x => F (v x)) := by
  simpa only [mul_one] using h.subst v ((bid N).down p)

abbrev Inputs (k : ℕ) := (Fin k → ℕ) × ℕ
variable {k : ℕ}

def sizeIn (x : Inputs k) := max (maxBitLen x.1) (bitLen x.2)
def splitIn (v : Fin (k+1) → ℕ) : Inputs k :=
  (fun i => v ⟨i.val,by omega⟩, v ⟨k,by omega⟩)

lemma splitLe (v : Fin (k+1) → ℕ) : sizeIn (splitIn v) ≤ maxBitLen v := by
  unfold sizeIn splitIn maxBitLen
  exact le_rfl

def bd (x : Inputs k) (i : Fin (k+1)) :=
  if h : i.val < k then x.1 ⟨i.val,h⟩ else x.2

lemma bdLe (x : Inputs k) : maxBitLen (bd x) ≤ sizeIn x := by
  apply tupleLe
  intro i
  simp only [bd]
  split
  · exact le_trans (entry (fun j => bitLen (x.1 j)) _) (le_max_left _ _)
  · exact le_max_right _ _

def halfIn (x : Inputs k) : Inputs k := (x.1,x.2/2)

lemma halfLe (x : Inputs k) : sizeIn (halfIn x) ≤ sizeIn x :=
  max_le_max le_rfl (mono _ _ (Nat.div_le_self ..))

def args (R : Inputs k → ℕ) (x : Inputs k) (i : Fin (k+2)) :=
  if h : i.val < k then x.1 ⟨i.val,h⟩ else if i.val = k then x.2 else R (halfIn x)

lemma argsB {R : Inputs k → ℕ} (h : B sizeIn d (fun x => bitLen (R x))) :
    B sizeIn (max 1 d) (fun x => maxBitLen (args R x)) := by
  apply (((bid (sizeIn (k := k))).up (le_max_left 1 d)).add
    ((h.pull halfIn halfLe).up (le_max_right 1 d))).down
  intro x
  apply tupleLe
  intro i
  simp only [args]
  split
  · exact (entry (fun j => bitLen (x.1 j)) _).trans
      ((le_max_left _ _).trans (Nat.le_add_right ..))
  · split
    · exact (le_max_right _ _).trans (Nat.le_add_right ..)
    · exact Nat.le_add_left ..

lemma accumulate (T L : Inputs k → ℕ) (A : (Fin k → ℕ) → ℕ)
    (ha : B maxBitLen e A) (hl : B sizeIn d L)
    (hz : ∀ u, T (u,0) = A u)
    (hs : ∀ u y, T (u,y+1) ≤ T (u,(y+1)/2) + L (u,y+1)) :
    B sizeIn (max e (d+1)) T := by
  obtain ⟨C,hC⟩ := hl
  have aux (u : Fin k → ℕ) (y : ℕ) :
      T (u,y) ≤ A u + C * (sizeIn (u,y)+1)^d * bitLen y := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      cases y with
      | zero => simp [hz, bitLen]
      | succ y =>
        have p := ih ((y+1)/2) (by omega)
        have q : C * (sizeIn (u,(y+1)/2)+1)^d ≤ C * (sizeIn (u,y+1)+1)^d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (halfLe (u,y+1))) _)
        apply (hs u y).trans
        apply (Nat.add_le_add (p.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ q) _))
          (hC (u,y+1))).trans
        rw [bitLen.eq_2 y, mul_add, mul_one, add_assoc]
  have hb : B (sizeIn (k := k)) (d+1)
      (fun x => C * (sizeIn x+1)^d * bitLen x.2) := by
    refine ⟨C, fun x => ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_left _ ((le_max_right _ _).trans (Nat.le_succ _))
  exact (((ha.pull Prod.fst (fun _ => le_max_left _ _)).up (le_max_left _ _)).add
    (hb.up (le_max_right _ _))).down (fun x => aux x.1 x.2)


def Good (a : Cobham k) :=
  B maxBitLen (lenDeg a) (fun v => bitLen (evalCobham a v)) ∧
  B maxBitLen (timeDeg a) (cobhamTime a)

lemma brnGood (a : Cobham k) (s t : Cobham (k+2)) (b : Cobham (k+1))
    (ha : Good a) (hs : Good s) (ht : Good t) (hb : Good b) :
    Good (.brn a s t b) := by
  let R : Inputs k → ℕ := fun x =>
    evalBrnRec (evalCobham a) (evalCobham s) (evalCobham t) (evalCobham b) x.1 x.2
  let T : Inputs k → ℕ := fun x =>
    evalBrnTime (evalCobham a) (evalCobham s) (evalCobham t) (evalCobham b)
      (cobhamTime a) (cobhamTime s) (cobhamTime t) (cobhamTime b) x.1 x.2
  let D := max (lenDeg a) (lenDeg b)
  let E := max 1 D * max (timeDeg s) (timeDeg t)
  let F := max (timeDeg b) (max (lenDeg b) E)
  have ba := hb.1.pull bd bdLe
  have hr : B sizeIn D (fun x => bitLen (R x)) := by
    apply (((ha.1.pull Prod.fst (fun x : Inputs k => show maxBitLen x.1 ≤ sizeIn x from
      le_max_left _ _)).up (le_max_left _ _)).add (ba.up (le_max_right _ _))).down
    rintro ⟨u,_|y⟩
    · simp only [R, evalBrnRec]
      exact Nat.le_add_right ..
    · simp only [R, evalBrnRec]
      exact (mono _ _ (Nat.min_le_right ..)).trans (Nat.le_add_left ..)
  have step (z : Cobham (k+2)) (hz : Good z) (p : timeDeg z ≤ max (timeDeg s) (timeDeg t)) :
      B sizeIn F (fun x => cobhamTime z (args R x)) := by
    have q := (hz.2.up p).subst (args R) (argsB hr)
    rw [Nat.mul_comm] at q
    exact q.up ((le_max_right (lenDeg b) E).trans (le_max_right _ _))
  have cost := ((((step s hs (le_max_left ..)).add (step t ht (le_max_right ..))).add
    ((hb.2.pull bd bdLe).up (le_max_left _ _))).add
      (ba.up ((le_max_left _ E).trans (le_max_right _ _)))).inc
  have hT : B sizeIn (max (timeDeg a) (F+1)) T := by
    apply accumulate T _ _ ha.2 cost
    · intro u
      simp only [T, evalBrnTime]
    · intro u y
      let x : Inputs k := (u,y+1)
      have eq : T x = T (halfIn x) +
          (if (y+1)%2 = 0 then cobhamTime s (args R x) else cobhamTime t (args R x)) +
          cobhamTime b (bd x) + bitLen (evalCobham b (bd x)) + 1 := by
        dsimp only [T,x,halfIn]
        rw [evalBrnTime]
        rfl
      change T x ≤ T (halfIn x) + (cobhamTime s (args R x) + cobhamTime t (args R x) +
        cobhamTime b (bd x) + bitLen (evalCobham b (bd x)) + 1)
      rw [eq]
      split <;> omega
  unfold Good
  rw [lenDeg, timeDeg]
  constructor
  · simp only [evalCobham]
    exact hr.pull splitIn splitLe
  · have q := hT.pull splitIn splitLe
    obtain ⟨C,h⟩ := q
    exact ⟨C, fun v => by rw [cobhamTime]; exact h v⟩


lemma inputB (i : Fin k) : B maxBitLen 1 (fun v => bitLen (v i)) :=
  (bid maxBitLen).down (fun v => entry (fun j => bitLen (v j)) i)

lemma good (a : Cobham k) : Good a := by
  induction a with
  | brn a s t b ha hs ht hb => exact brnGood a s t b ha hs ht hb
  | zero =>
    unfold Good B
    simp only [lenDeg, timeDeg, evalCobham, cobhamTime, bitLen]
    exact ⟨bc _ _ _, bc _ _ _⟩
  | s0 =>
    unfold Good B
    simp only [lenDeg, timeDeg, evalCobham, cobhamTime]
    exact ⟨(inputB (0 : Fin 1)).inc.down (fun v => (mono _ _ (Nat.le_succ _)).trans
      (oddLen _).le), (inputB (0 : Fin 1)).inc⟩
  | s1 =>
    unfold Good B
    simp only [lenDeg, timeDeg, evalCobham, cobhamTime, oddLen]
    exact ⟨(inputB (0 : Fin 1)).inc, (inputB (0 : Fin 1)).inc⟩
  | proj i =>
    unfold Good B
    simp only [lenDeg, timeDeg, evalCobham, cobhamTime]
    exact ⟨inputB i, (inputB i).inc⟩
  | smash a b ha hb =>
    unfold Good B
    simp only [lenDeg, timeDeg, evalCobham, cobhamTime, smashLen]
    exact ⟨(ha.1.mul hb.1).inc,
      (((ha.2.up (le_max_left ..)).add (hb.2.up (le_max_right ..))).up
        (le_max_left ..)).add ((ha.1.inc.mul hb.1.inc).up (le_max_right ..))⟩
  | @comp k m g hs hg ih =>
    let v := fun (x : Fin k → ℕ) j => evalCobham (hs j) x
    have hl := (tuples (fun x j => bitLen (v x j)) (fun j =>
      (ih j).1.up (entry (fun i => lenDeg (hs i)) j))).1
    have ht := (tuples (fun x j => cobhamTime (hs j) x) (fun j =>
      (ih j).2.up (entry (fun i => timeDeg (hs i)) j))).2
    unfold Good B
    simp only [lenDeg, timeDeg, evalCobham, cobhamTime]
    exact ⟨hg.1.subst v hl, (ht.up (le_max_left ..)).add
      ((hg.2.subst v hl).up (le_max_right ..))⟩

lemma unary (x : ℕ) : maxBitLen (fun _ : Fin 1 => x) = bitLen x := by
  change max 0 (bitLen x) = _
  simp

lemma witness (d : ℕ) : ∃ P : Cobham 1, lenDeg P = d+1 ∧
    ∀ x, (bitLen x)^(d+1) ≤ bitLen (evalCobham P (fun _ => x)) := by
  induction d with
  | zero => exact ⟨.proj 0, by rw [lenDeg], fun x => by rw [pow_one, evalCobham]⟩
  | succ d ih =>
    obtain ⟨p,hp,h⟩ := ih
    refine ⟨.smash p (.proj 0), by rw [lenDeg, hp, lenDeg], fun x => ?_⟩
    rw [evalCobham, smashLen, evalCobham, pow_succ]
    exact (Nat.mul_le_mul_right _ (h x)).trans (Nat.le_succ _)

lemma dominant (d C : ℕ) (x : ℕ) (h : C * 2^d < bitLen x) :
    C * (bitLen x + 1)^d < bitLen x ^ (d+1) := by
  calc
    _ ≤ C * (2 * bitLen x)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = C * 2^d * bitLen x ^d := by rw [mul_pow, mul_assoc]
    _ < bitLen x * bitLen x ^d := Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega) _)
    _ = _ := (pow_succ' _ _).symm


lemma big (d C : ℕ) : ∃ x : ℕ, C * (bitLen x + 1)^d ≤ x := by
  let s := d+C+5
  have hs : 5 ≤ s := by unfold s; omega
  have hd : d ≤ s := by unfold s; omega
  have hc : C ≤ s := by unfold s; omega
  have h : s < 2^s := Nat.lt_two_pow_self
  have p : s + (3*s+1)*d ≤ 2^(3*s) := by
    calc
      _ ≤ s + (3*s+1)*s := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
      _ ≤ s^3 := by nlinarith [Nat.mul_le_mul_right (s^2) hs]
      _ ≤ (2^s)^3 := Nat.pow_le_pow_left h.le _
      _ = _ := by rw [← pow_mul, Nat.mul_comm s 3]
  refine ⟨2^(2^(3*s)), ?_⟩
  rw [powLen]
  have q : 2 ≤ 2^(3*s) := by
    have := Nat.lt_two_pow_self (n := 3*s)
    omega
  calc
    _ ≤ 2^s * (2^(3*s+1))^d := Nat.mul_le_mul (hc.trans h.le)
      (Nat.pow_le_pow_left (by rw [pow_succ]; omega) _)
    _ = 2^(s+(3*s+1)*d) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) p

end OMA.Aux_mo_265546

open OMA.S_mo_265546 OMA.Aux_mo_265546

theorem OMA.solution : type_of% @OMA.S_mo_265546.main := by
  refine ⟨⟨small, OMA.Aux_mo_265546.mono, oddLen, smashLen⟩, ?_, ?_, ?_⟩
  · intro k f
    obtain ⟨A,hA⟩ := (good f).1
    obtain ⟨B,hB⟩ := (good f).2
    exact ⟨A+B, fun v => ⟨(hA v).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),
      (hB v).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩⟩
  · intro d
    obtain ⟨P,hP,h⟩ := witness d
    refine ⟨P,hP,fun f hf => ?_⟩
    obtain ⟨C,hC⟩ := (good f).1.up hf
    let x := 2^(C*2^d)
    have hx := hC (fun _ => x)
    rw [unary] at hx
    exact ⟨x, hx.trans_lt ((dominant d C x (by unfold x; rw [powLen]; omega)).trans_le (h x))⟩
  · rintro ⟨f,h⟩
    obtain ⟨C,hC⟩ := (good f).1
    obtain ⟨x,hx⟩ := big (lenDeg f) C
    have p := hC (fun _ => x)
    simp only [h, powLen, unary] at p
    omega

