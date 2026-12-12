import OMAReductions.R_oeis_a376478_R1_H2_R1_H1_R1_H2_R1

/-! Write n = p^a q^b r^c s^d with p < q < r < s. A solution needs
2 * sigma(n) / n + 1 / n = 3. Upper bounds for prime-power divisor sums
force p = 5 and leave 22 possible pairs (q,r). For each pair the initial
domain includes every s above r and every positive exponent. The proof
splits these domains and bounds the score using exact rational arithmetic.
At every leaf the score is strictly on one side of 3, or the remaining
integer allowed for s is composite. The kernel checks all 22 trees.
Credit: @Tina-Sprant
-/

namespace GrahamFour
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def ratio (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | e+1 => 1+ratio p e / p

theorem ratio_nonneg (p e : ℕ) : 0 ≤ ratio p e := by
  induction e with
  | zero => simp [ratio]
  | succ e ih => simp only [ratio]; positivity

theorem ratio_mono (p : ℕ) : Monotone (ratio p) := by
  apply monotone_nat_of_le_succ
  intro e
  induction e with
  | zero => simp [ratio]
  | succ e ih =>
    change 1+ratio p e/p ≤ 1+ratio p (e+1)/p
    exact add_le_add_right (div_le_div_of_nonneg_right ih (Nat.cast_nonneg p)) 1

theorem ratio_antitone {p q : ℕ} (hp : 0 < p) (pq : p ≤ q) (e : ℕ) :
    ratio q e ≤ ratio p e := by
  have xp : (0 : ℚ) < p := by exact_mod_cast hp
  have xq : (p : ℚ) ≤ q := by exact_mod_cast pq
  induction e with
  | zero => simp [ratio]
  | succ e ih =>
    change 1+ratio q e/q ≤ 1+ratio p e/p
    apply add_le_add_right
    exact (div_le_div_of_nonneg_right ih (xp.le.trans xq)).trans
      (div_le_div_of_nonneg_left (ratio_nonneg p e) xp xq)

theorem ratio_upper (p e : ℕ) (hp : 1 < p) : ratio p e ≤ (p:ℚ)/((p:ℚ)-1) := by
  have one_lt : (1:ℚ) < p := by exact_mod_cast hp
  have pos : (0:ℚ) < p := by linarith
  have sub : (0:ℚ) < p-1 := by linarith
  induction e with
  | zero =>
    change 1 ≤ (p:ℚ)/(p-1)
    apply (le_div_iff₀ sub).mpr
    linarith
  | succ e ih =>
    calc ratio p (e+1) = 1+ratio p e/p := rfl
         _ ≤ 1+((p:ℚ)/(p-1))/p := add_le_add_right (div_le_div_of_nonneg_right ih pos.le) 1
         _ = (p:ℚ)/(p-1) := by field_simp [pos.ne',sub.ne']; ring

theorem ratio_eq (p e : ℕ) (hp : p.Prime) :
    ratio p e = (σ 1 (p^e) : ℚ)/(p:ℚ)^e := by
  have pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  induction e with
  | zero => simp [ratio]
  | succ e ih =>
    have add : σ 1 (p^(e+1)) = σ 1 (p^e) + p^(e+1) := by
      rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,sum_range_succ]
    rw [ratio,ih,add,Nat.cast_add,Nat.cast_pow,pow_succ]
    field_simp [pos.ne']
    ring

def reciprocal (p e : ℕ) : ℚ := 1/((p^e : ℕ) : ℚ)

theorem reciprocal_nonneg (p e : ℕ) : 0 ≤ reciprocal p e := by
  unfold reciprocal
  positivity

theorem reciprocal_antitone {p q e f : ℕ} (hp : 0 < p) (pq : p ≤ q) (ef : e ≤ f) :
    reciprocal q f ≤ reciprocal p e := by
  have ppos : 0 < p^e := pow_pos hp e
  have bound : p^e ≤ q^f := (Nat.pow_le_pow_left pq e).trans
    (Nat.pow_le_pow_right (hp.trans_le pq) ef)
  exact one_div_le_one_div_of_le (by exact_mod_cast ppos) (by exact_mod_cast bound)

structure Axis where
  lo : ℕ
  hi : Option ℕ
  emin : ℕ
  fixed : Bool
  deriving DecidableEq

def Axis.Contains (box : Axis) (p e : ℕ) : Prop :=
  box.lo ≤ p ∧ (∀ h ∈ box.hi, p ≤ h) ∧ box.emin ≤ e ∧ (box.fixed = true → e = box.emin)

def Axis.lowRatio (box : Axis) : ℚ :=
  match box.hi with
  | some upper => ratio upper box.emin
  | none => 1

def Axis.highRatio (box : Axis) : ℚ :=
  if box.fixed then ratio box.lo box.emin else (box.lo : ℚ)/((box.lo : ℚ)-1)

def Axis.lowInv (box : Axis) : ℚ :=
  match box.fixed, box.hi with
  | true, some upper => reciprocal upper box.emin
  | _, _ => 0

def Axis.highInv (box : Axis) : ℚ := reciprocal box.lo box.emin

theorem Axis.ratio_bounds {box : Axis} {p e : ℕ} (lo : 1 < box.lo)
    (mem : box.Contains p e) : box.lowRatio ≤ ratio p e ∧ ratio p e ≤ box.highRatio := by
  obtain ⟨hpl,hph,hel,hfix⟩ := mem
  have pos : 0 < p := by omega
  constructor
  · cases h : box.hi with
    | some upper =>
      simpa only [lowRatio,h] using
        (ratio_antitone pos (hph upper (by simp [h])) _).trans (ratio_mono p hel)
    | none => simpa only [lowRatio,h,ratio] using ratio_mono p (Nat.zero_le e)
  · cases h : box.fixed with
    | true =>
      rw [hfix h]
      simpa [highRatio,h] using ratio_antitone (by omega) hpl box.emin
    | false =>
      simpa [highRatio,h] using
        (ratio_antitone (by omega) hpl e).trans (ratio_upper _ _ lo)

theorem Axis.reciprocal_bounds {box : Axis} {p e : ℕ} (lo : 1 < box.lo)
    (mem : box.Contains p e) : box.lowInv ≤ reciprocal p e ∧ reciprocal p e ≤ box.highInv := by
  obtain ⟨hpl,hph,hel,hfix⟩ := mem
  constructor
  · cases hf : box.fixed with
    | false => simpa only [lowInv,hf] using reciprocal_nonneg p e
    | true =>
      cases hh : box.hi with
      | none => simpa only [lowInv,hf,hh] using reciprocal_nonneg p e
      | some upper =>
        rw [hfix hf]
        simpa only [lowInv,hf,hh] using
          reciprocal_antitone (by omega : 0 < p) (hph upper (by simp [hh])) (le_refl box.emin)
  · exact reciprocal_antitone (by omega) hpl hel

abbrev Domain := Fin 4 → Axis

def score (p e : Fin 4 → ℕ) : ℚ :=
  2 * (∏ i, ratio (p i) (e i)) + ∏ i, reciprocal (p i) (e i)

def lowerScore (box : Domain) : ℚ :=
  2 * (∏ i, (box i).lowRatio) + ∏ i, (box i).lowInv

def upperScore (box : Domain) : ℚ :=
  2 * (∏ i, (box i).highRatio) + ∏ i, (box i).highInv

private theorem lowRatio_nonneg (box : Axis) : 0 ≤ box.lowRatio := by
  unfold Axis.lowRatio
  split
  next => exact ratio_nonneg _ _
  next => decide

private theorem lowInv_nonneg (box : Axis) : 0 ≤ box.lowInv := by
  cases h : box.fixed <;> cases k : box.hi <;> simp [Axis.lowInv,h,k,reciprocal_nonneg]

theorem score_bounds {box : Domain} {p e : Fin 4 → ℕ}
    (allowed : ∀ i, 1 < (box i).lo) (inside : ∀ i, (box i).Contains (p i) (e i)) :
    lowerScore box ≤ score p e ∧ score p e ≤ upperScore box := by
  have rb i := Axis.ratio_bounds (allowed i) (inside i)
  have ib i := Axis.reciprocal_bounds (allowed i) (inside i)
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
      (fun i _ => lowRatio_nonneg (box i)) (fun i _ => (rb i).1)) (by decide))
      (Finset.prod_le_prod (fun i _ => lowInv_nonneg (box i)) (fun i _ => (ib i).1))
  · exact add_le_add (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
      (fun i _ => ratio_nonneg _ _) (fun i _ => (rb i).2)) (by decide))
      (Finset.prod_le_prod (fun i _ => reciprocal_nonneg _ _) (fun i _ => (ib i).2))

inductive Tree
  | leaf
  | exp (i : Fin 4) (single larger : Tree)
  | primeCut (cut : ℕ) (smaller larger : Tree)

def freeze (box : Domain) (i : Fin 4) : Domain :=
  Function.update box i {box i with fixed := true}

def raise (box : Domain) (i : Fin 4) : Domain :=
  Function.update box i {box i with emin := (box i).emin+1, fixed := false}

def smallerPrime (box : Domain) (cut : ℕ) : Domain :=
  Function.update box 3 {box 3 with hi := some cut}

def largerPrime (box : Domain) (cut : ℕ) : Domain :=
  Function.update box 3 {box 3 with lo := max (box 3).lo (cut+1)}

def checked (box : Domain) : Tree → Bool
  | .leaf => decide (3 < lowerScore box ∨ upperScore box < 3 ∨
      (box 3).hi = some (box 3).lo ∧ ¬ (box 3).lo.Prime)
  | .exp i left right => checked (freeze box i) left && checked (raise box i) right
  | .primeCut cut left right => checked (smallerPrime box cut) left && checked (largerPrime box cut) right

private theorem update_all {Q : Fin 4 → Axis → Prop} {box : Domain} {i : Fin 4} {b : Axis}
    (before : ∀ j, Q j (box j)) (atIndex : Q i b) :
    ∀ j, Q j (Function.update box i b j) := by
  intro j
  by_cases same : j = i
  · subst j; simpa using atIndex
  · simpa [Function.update_of_ne same] using before j

theorem checked_sound (t : Tree) {p e : Fin 4 → ℕ} (hp : ∀ i, (p i).Prime) {box : Domain}
    (allowed : ∀ i, 1 < (box i).lo) (inside : ∀ i, (box i).Contains (p i) (e i))
    (ok : checked box t = true) : score p e ≠ 3 := by
  induction t generalizing box with
  | leaf =>
    simp only [checked,decide_eq_true_eq] at ok
    obtain ⟨low,high⟩ := score_bounds allowed inside
    rcases ok with lower | upper | ⟨bound,composite⟩
    · exact ne_of_gt (lt_of_lt_of_le lower low)
    · exact ne_of_lt (lt_of_le_of_lt high upper)
    · have up := (inside 3).2.1 (box 3).lo (by simp [bound])
      have eq := Nat.le_antisymm up (inside 3).1
      exact False.elim (composite (eq ▸ hp 3))
  | exp i left right leftIH rightIH =>
    simp only [checked,Bool.and_eq_true] at ok
    rcases le_or_gt (e i) (box i).emin with le | gt
    · apply leftIH (box := freeze box i) ?_ ?_ ok.1
      · exact update_all (Q := fun _ b => 1 < b.lo) allowed (allowed i)
      · apply update_all (Q := fun j b => b.Contains (p j) (e j)) inside
        exact ⟨(inside i).1,(inside i).2.1,(inside i).2.2.1,
          fun _ => Nat.le_antisymm le (inside i).2.2.1⟩
    · apply rightIH (box := raise box i) ?_ ?_ ok.2
      · exact update_all (Q := fun _ b => 1 < b.lo) allowed (allowed i)
      · apply update_all (Q := fun j b => b.Contains (p j) (e j)) inside
        exact ⟨(inside i).1,(inside i).2.1,gt,by simp⟩
  | primeCut cut left right leftIH rightIH =>
    simp only [checked,Bool.and_eq_true] at ok
    rcases le_or_gt (p 3) cut with le | gt
    · apply leftIH (box := smallerPrime box cut) ?_ ?_ ok.1
      · exact update_all (Q := fun _ b => 1 < b.lo) allowed (allowed 3)
      · apply update_all (Q := fun j b => b.Contains (p j) (e j)) inside
        refine ⟨(inside 3).1,?_,(inside 3).2.2⟩
        intro upper hu
        have same : cut = upper := by simpa using hu
        exact same ▸ le
    · apply rightIH (box := largerPrime box cut) ?_ ?_ ok.2
      · exact update_all (Q := fun _ b => 1 < b.lo) allowed
          (lt_of_lt_of_le (allowed 3) (le_max_left _ _))
      · apply update_all (Q := fun j b => b.Contains (p j) (e j)) inside
        exact ⟨max_le (inside 3).1 gt,(inside 3).2⟩

def initial (q r : ℕ) : Domain :=
  ![⟨5,some 5,1,false⟩,⟨q,some q,1,false⟩,⟨r,some r,1,false⟩,⟨r+1,none,1,false⟩]

def lowerDomain (lo : Fin 4 → ℕ) : Domain := fun i => ⟨lo i,none,1,false⟩

theorem four_sigma {p q r s : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (pq : p < q) (qr : q < r) (rs : r < s) (a b c d : ℕ) :
    σ 1 (p^a*q^b*r^c*s^d) = σ 1 (p^a)*σ 1 (q^b)*σ 1 (r^c)*σ 1 (s^d) := by
  have pq' := ((Nat.coprime_primes pp qp).mpr pq.ne).pow a b
  have pr' := ((Nat.coprime_primes pp rp).mpr (pq.trans qr).ne).pow a c
  have qr' := ((Nat.coprime_primes qp rp).mpr qr.ne).pow b c
  have ps' := ((Nat.coprime_primes pp sp).mpr (pq.trans (qr.trans rs)).ne).pow a d
  have qs' := ((Nat.coprime_primes qp sp).mpr (qr.trans rs).ne).pow b d
  have rs' := ((Nat.coprime_primes rp sp).mpr rs.ne).pow c d
  rw [isMultiplicative_sigma.map_mul_of_coprime ((ps'.mul_left qs').mul_left rs'),
    isMultiplicative_sigma.map_mul_of_coprime (pr'.mul_left qr'),
    isMultiplicative_sigma.map_mul_of_coprime pq']

theorem four_score {p q r s : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (pq : p < q) (qr : q < r) (rs : r < s) (a b c d : ℕ)
    (eqn : 2*σ 1 (p^a*q^b*r^c*s^d)+1 = 3*(p^a*q^b*r^c*s^d)) :
    score ![p,q,r,s] ![a,b,c,d] = 3 := by
  rw [four_sigma pp qp rp sp pq qr rs] at eqn
  have eqQ := congrArg (fun n : ℕ => (n : ℚ)) eqn
  push_cast at eqQ
  simp [score,Fin.prod_univ_four,reciprocal,ratio_eq _ _ pp,ratio_eq _ _ qp,
    ratio_eq _ _ rp,ratio_eq _ _ sp]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast qp.ne_zero
  have hr : (r : ℚ) ≠ 0 := by exact_mod_cast rp.ne_zero
  have hs : (s : ℚ) ≠ 0 := by exact_mod_cast sp.ne_zero
  field_simp [hp,hq,hr,hs]
  nlinarith only [eqQ]

private theorem advance_prime {p l u : ℕ} (hp : p.Prime) (bound : l ≤ p)
    (empty : ∀ i : Fin (u-l), ¬ (l+i.val).Prime) : u ≤ p := by
  by_contra! lt
  let i : Fin (u-l) := ⟨p-l,by omega⟩
  apply empty i
  have eq : l+i.val = p := by dsimp [i]; omega
  rwa [eq]

private theorem lower_excludes {p q r s a b c d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (rp : r.Prime) (sp : s.Prime) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (w x y z : ℕ) (pw : w ≤ p) (qx : x ≤ q) (ry : y ≤ r) (sz : z ≤ s)
    (big : ∀ i : Fin 4, 1 < (![w,x,y,z] : Fin 4 → ℕ) i)
    (valid : checked (lowerDomain ![w,x,y,z]) .leaf = true) :
    score ![p,q,r,s] ![a,b,c,d] ≠ 3 := by
  apply checked_sound .leaf (box := lowerDomain ![w,x,y,z]) ?_ big ?_ valid
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simp_all [lowerDomain,Axis.Contains] <;> omega

theorem support_family {p q r s a b c d : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (lo : 5 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (sc : score ![p,q,r,s] ![a,b,c,d] = 3) :
    p=5 ∧ ((q=7 ∧ 7 < r ∧ r < 73) ∨ (q=11 ∧ 11 < r ∧ r < 29) ∨ (q=13 ∧ 13 < r ∧ r < 23)) := by
  have eq5 : p=5 := by
    by_contra neq
    have p7 : 7 ≤ p := advance_prime pp (by omega : 6 ≤ p) (by decide)
    have q11 : 11 ≤ q := advance_prime qp (by omega : 8 ≤ q) (by decide)
    have r13 : 13 ≤ r := advance_prime rp (by omega : 12 ≤ r) (by decide)
    have s17 : 17 ≤ s := advance_prime sp (by omega : 14 ≤ s) (by decide)
    exact lower_excludes pp qp rp sp ha hb hc hd 7 11 13 17 p7 q11 r13 s17
      (by decide) (by decide +kernel) sc
  subst p
  refine ⟨rfl,?_⟩
  have q17 : q < 17 := by
    by_contra! qbound
    have r19 : 19 ≤ r := advance_prime rp (by omega : 18 ≤ r) (by decide)
    have s23 : 23 ≤ s := advance_prime sp (by omega : 20 ≤ s) (by decide)
    exact lower_excludes pp qp rp sp ha hb hc hd 5 17 19 23 le_rfl qbound r19 s23
      (by decide) (by decide +kernel) sc
  have which : q=7 ∨ q=11 ∨ q=13 := by
    interval_cases q <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime _) qp)
  rcases which with rfl|rfl|rfl
  · refine Or.inl ⟨rfl,qr,?_⟩
    by_contra! r73
    have s75 : 75 ≤ s := advance_prime sp (by omega : 74 ≤ s) (by decide)
    exact lower_excludes pp qp rp sp ha hb hc hd 5 7 73 75 le_rfl le_rfl r73 s75
      (by decide) (by decide +kernel) sc
  · refine Or.inr (Or.inl ⟨rfl,qr,?_⟩)
    by_contra! r29
    have s31 : 31 ≤ s := advance_prime sp (by omega : 30 ≤ s) (by decide)
    exact lower_excludes pp qp rp sp ha hb hc hd 5 11 29 31 le_rfl le_rfl r29 s31
      (by decide) (by decide +kernel) sc
  · refine Or.inr (Or.inr ⟨rfl,qr,?_⟩)
    by_contra! r23
    have s25 : 25 ≤ s := advance_prime sp (by omega : 24 ≤ s) (by decide)
    exact lower_excludes pp qp rp sp ha hb hc hd 5 13 23 25 le_rfl le_rfl r23 s25
      (by decide) (by decide +kernel) sc

end GrahamFour

namespace GrahamFour

private def cert7_11 : Tree := (.primeCut 24 .leaf (.exp 0 (.primeCut 50 .leaf (.exp 1 (.primeCut 102 .leaf (.primeCut 206 .leaf (.exp 2 (.primeCut 414 (.primeCut 276 .leaf (.primeCut 331 .leaf (.primeCut 368 .leaf (.primeCut 390 (.primeCut 379 .leaf (.primeCut 384 (.primeCut 381 .leaf (.primeCut 382 .leaf (.exp 3 .leaf .leaf))) (.primeCut 387 (.primeCut 385 .leaf .leaf) .leaf))) .leaf)))) .leaf) .leaf))) .leaf)) .leaf))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_11 : checked (initial 7 11) cert7_11 = true := by
  decide +kernel

private def cert7_13 : Tree := (.primeCut 28 .leaf (.exp 0 (.primeCut 58 .leaf (.exp 1 (.primeCut 118 (.primeCut 78 (.exp 2 (.primeCut 67 (.primeCut 62 .leaf (.primeCut 64 (.exp 3 .leaf .leaf) (.primeCut 65 .leaf .leaf))) .leaf) .leaf) (.exp 2 .leaf (.primeCut 94 .leaf (.primeCut 105 (.primeCut 99 .leaf (.primeCut 102 (.exp 2 (.primeCut 100 .leaf .leaf) .leaf) (.exp 2 .leaf (.primeCut 103 .leaf (.exp 3 (.primeCut 104 .leaf .leaf) (.primeCut 104 .leaf .leaf)))))) .leaf)))) .leaf) .leaf)) .leaf))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_13 : checked (initial 7 13) cert7_13 = true := by
  decide +kernel

private def cert7_17 : Tree := (.primeCut 36 (.exp 0 (.primeCut 24 .leaf (.exp 1 (.primeCut 29 .leaf (.primeCut 32 (.exp 2 (.primeCut 30 .leaf (.exp 3 .leaf (.primeCut 31 .leaf .leaf))) .leaf) (.exp 2 .leaf (.primeCut 34 (.exp 3 (.primeCut 33 .leaf .leaf) .leaf) (.exp 3 .leaf (.primeCut 35 .leaf .leaf)))))) .leaf)) .leaf) (.exp 0 (.primeCut 74 (.exp 1 .leaf (.primeCut 49 .leaf (.primeCut 59 .leaf (.exp 2 (.primeCut 66 .leaf (.exp 1 (.primeCut 70 (.primeCut 68 (.exp 3 (.primeCut 67 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)))) (.exp 1 .leaf (.primeCut 150 (.primeCut 100 (.exp 2 (.primeCut 85 (.exp 1 .leaf (.primeCut 79 .leaf (.primeCut 82 (.exp 1 (.primeCut 80 .leaf (.exp 3 (.primeCut 81 .leaf .leaf) .leaf)) .leaf) (.exp 1 .leaf (.primeCut 83 .leaf (.exp 3 (.primeCut 84 .leaf .leaf) (.primeCut 84 .leaf .leaf))))))) .leaf) (.primeCut 85 .leaf (.exp 1 (.primeCut 92 (.primeCut 88 (.primeCut 86 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 87 .leaf .leaf)) (.exp 3 (.primeCut 87 .leaf .leaf) .leaf))) (.primeCut 90 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 89 (.exp 2 .leaf .leaf) .leaf))) .leaf)) .leaf) .leaf))) (.exp 2 .leaf (.primeCut 120 (.exp 1 .leaf (.primeCut 109 .leaf (.primeCut 114 (.exp 1 (.primeCut 111 (.exp 2 (.exp 3 (.primeCut 110 .leaf .leaf) .leaf) .leaf) (.exp 2 .leaf (.primeCut 112 .leaf (.exp 3 (.primeCut 113 .leaf .leaf) .leaf)))) .leaf) (.exp 1 .leaf (.primeCut 117 (.exp 2 (.primeCut 115 .leaf (.exp 3 (.primeCut 116 .leaf .leaf) (.primeCut 116 .leaf .leaf))) .leaf) (.exp 2 .leaf (.primeCut 118 .leaf (.exp 3 (.primeCut 119 .leaf .leaf) (.primeCut 119 .leaf .leaf))))))))) .leaf))) .leaf))) .leaf))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_17 : checked (initial 7 17) cert7_17 = true := by
  decide +kernel

private def cert7_19 : Tree := (.primeCut 40 (.exp 0 (.primeCut 26 (.exp 1 (.primeCut 22 .leaf (.primeCut 24 .leaf (.exp 2 (.exp 3 (.primeCut 25 .leaf .leaf) .leaf) .leaf))) .leaf) (.exp 1 (.primeCut 32 (.primeCut 29 (.exp 2 .leaf (.primeCut 27 .leaf (.exp 3 .leaf (.primeCut 28 .leaf .leaf)))) .leaf) .leaf) .leaf)) .leaf) (.exp 0 (.primeCut 82 (.exp 1 .leaf (.primeCut 54 (.primeCut 46 .leaf (.exp 1 (.primeCut 50 (.exp 2 (.primeCut 48 (.exp 3 .leaf .leaf) (.exp 3 .leaf (.primeCut 49 .leaf .leaf))) .leaf) (.exp 2 .leaf .leaf)) .leaf)) (.primeCut 65 (.exp 1 (.primeCut 59 (.exp 2 .leaf (.primeCut 56 (.exp 3 (.primeCut 55 .leaf .leaf) .leaf) .leaf)) .leaf) (.primeCut 59 (.exp 2 (.primeCut 56 (.exp 1 (.exp 3 .leaf (.primeCut 55 .leaf .leaf)) (.exp 3 (.primeCut 55 .leaf .leaf) .leaf)) (.primeCut 57 .leaf .leaf)) .leaf) (.exp 2 .leaf (.primeCut 62 .leaf (.primeCut 63 .leaf (.exp 1 (.exp 3 (.primeCut 64 .leaf .leaf) .leaf) .leaf)))))) (.primeCut 73 (.exp 1 .leaf (.exp 2 .leaf (.primeCut 69 (.primeCut 67 (.exp 1 .leaf (.exp 3 (.primeCut 66 .leaf .leaf) (.primeCut 66 .leaf (.exp 2 .leaf .leaf)))) .leaf) .leaf))) .leaf)))) .leaf) (.primeCut 82 .leaf (.exp 1 (.primeCut 166 .leaf (.exp 0 (.primeCut 334 (.primeCut 222 (.exp 2 (.primeCut 190 (.primeCut 177 .leaf (.primeCut 183 (.primeCut 180 .leaf (.primeCut 181 (.exp 3 .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf) (.exp 2 .leaf .leaf)) (.primeCut 670 (.exp 2 .leaf (.primeCut 446 (.primeCut 382 (.primeCut 356 (.primeCut 345 (.exp 2 (.primeCut 339 .leaf (.primeCut 342 .leaf (.primeCut 343 .leaf (.exp 3 (.primeCut 344 .leaf .leaf) .leaf)))) .leaf) (.exp 2 .leaf .leaf)) (.primeCut 369 (.exp 2 .leaf (.primeCut 362 (.primeCut 359 .leaf (.primeCut 360 .leaf (.exp 2 (.exp 3 (.primeCut 361 .leaf .leaf) .leaf) .leaf))) (.primeCut 365 (.primeCut 363 .leaf .leaf) .leaf))) .leaf)) .leaf) .leaf)) .leaf)) .leaf)) .leaf))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_19 : checked (initial 7 19) cert7_19 = true := by
  decide +kernel

private def cert7_23 : Tree := (.primeCut 48 (.exp 0 (.primeCut 32 (.exp 1 .leaf .leaf) (.exp 1 .leaf (.primeCut 39 (.primeCut 35 (.exp 1 (.exp 2 (.primeCut 33 .leaf (.exp 3 .leaf (.primeCut 34 .leaf .leaf))) .leaf) .leaf) (.exp 1 (.primeCut 37 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 36 .leaf .leaf))) .leaf) (.primeCut 37 (.exp 2 (.exp 3 (.primeCut 36 .leaf (.exp 1 .leaf .leaf)) .leaf) .leaf) (.exp 2 (.exp 3 .leaf (.primeCut 38 .leaf .leaf)) .leaf)))) (.primeCut 43 (.exp 1 .leaf (.exp 2 .leaf (.primeCut 41 (.exp 3 (.primeCut 40 .leaf .leaf) (.primeCut 40 .leaf (.exp 1 .leaf (.exp 2 (.exp 1 (.exp 3 .leaf .leaf) .leaf) .leaf)))) .leaf))) .leaf)))) .leaf) (.exp 0 .leaf (.exp 1 (.primeCut 98 (.primeCut 65 .leaf (.exp 0 (.primeCut 78 (.primeCut 71 (.exp 2 (.primeCut 68 .leaf (.primeCut 69 .leaf (.exp 3 .leaf (.primeCut 70 .leaf .leaf)))) .leaf) (.exp 2 .leaf .leaf)) (.primeCut 87 (.exp 2 .leaf (.primeCut 82 (.primeCut 80 (.exp 3 (.primeCut 79 .leaf .leaf) .leaf) (.exp 3 .leaf (.primeCut 81 .leaf .leaf))) .leaf)) .leaf)) .leaf)) (.primeCut 198 (.exp 0 .leaf (.primeCut 132 (.primeCut 113 .leaf (.exp 2 (.exp 0 (.primeCut 122 .leaf (.primeCut 127 .leaf (.primeCut 129 (.exp 3 .leaf (.primeCut 128 .leaf .leaf)) .leaf))) .leaf) .leaf)) (.primeCut 159 (.exp 2 (.exp 0 .leaf (.primeCut 144 .leaf (.primeCut 151 .leaf (.exp 0 (.primeCut 155 (.primeCut 153 (.exp 3 (.primeCut 152 .leaf .leaf) .leaf) .leaf) .leaf) (.primeCut 155 .leaf (.primeCut 157 .leaf (.exp 0 (.exp 3 (.primeCut 158 .leaf .leaf) .leaf) .leaf))))))) .leaf) (.exp 2 (.exp 0 .leaf (.primeCut 176 (.primeCut 167 (.exp 0 .leaf (.primeCut 163 (.primeCut 161 (.exp 0 .leaf (.exp 3 (.primeCut 160 .leaf .leaf) (.primeCut 160 .leaf .leaf))) .leaf) .leaf)) .leaf) .leaf)) (.exp 0 (.primeCut 176 (.primeCut 167 (.primeCut 163 .leaf (.primeCut 165 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 166 .leaf .leaf)) .leaf))) (.primeCut 171 (.primeCut 169 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 168 .leaf .leaf))) .leaf) .leaf)) .leaf) .leaf))))) (.exp 0 .leaf (.primeCut 398 (.primeCut 265 (.exp 2 .leaf (.exp 0 .leaf (.primeCut 227 (.primeCut 212 (.exp 0 (.primeCut 205 .leaf (.primeCut 208 .leaf (.exp 2 (.primeCut 210 .leaf (.exp 3 .leaf (.primeCut 211 .leaf .leaf))) .leaf))) .leaf) (.exp 0 (.primeCut 219 (.primeCut 215 (.exp 2 .leaf (.primeCut 213 .leaf (.exp 3 (.primeCut 214 .leaf .leaf) (.primeCut 214 .leaf .leaf)))) .leaf) .leaf) (.primeCut 219 .leaf (.primeCut 223 (.exp 2 (.exp 0 (.primeCut 221 .leaf (.exp 3 (.primeCut 222 .leaf .leaf) .leaf)) .leaf) .leaf) (.exp 2 (.exp 0 .leaf (.primeCut 225 .leaf (.exp 3 .leaf (.primeCut 226 .leaf .leaf)))) (.exp 0 (.primeCut 225 .leaf (.exp 3 (.primeCut 226 .leaf .leaf) .leaf)) .leaf)))))) (.primeCut 245 (.exp 0 .leaf (.primeCut 236 (.primeCut 231 (.exp 2 .leaf (.exp 0 .leaf (.primeCut 229 .leaf (.exp 3 (.primeCut 230 .leaf .leaf) (.primeCut 230 .leaf .leaf))))) .leaf) .leaf)) .leaf)))) .leaf) .leaf)))) .leaf)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_23 : checked (initial 7 23) cert7_23 = true := by
  decide +kernel

private def cert7_29 : Tree := (.exp 0 (.primeCut 60 (.exp 1 .leaf (.primeCut 40 (.primeCut 34 (.primeCut 31 (.exp 1 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 30 .leaf .leaf)))) .leaf) .leaf) .leaf)) .leaf) (.primeCut 60 (.exp 1 (.primeCut 40 .leaf (.exp 0 (.primeCut 48 (.primeCut 44 (.primeCut 42 .leaf (.exp 2 (.exp 3 (.primeCut 43 .leaf .leaf) .leaf) .leaf)) (.primeCut 46 (.exp 2 .leaf (.exp 3 (.primeCut 45 .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf)) .leaf) (.exp 1 (.primeCut 122 (.primeCut 81 (.exp 0 .leaf (.primeCut 69 (.primeCut 64 (.exp 0 (.exp 2 (.primeCut 62 (.exp 3 .leaf (.primeCut 61 .leaf .leaf)) .leaf) .leaf) .leaf) (.exp 0 (.exp 2 .leaf (.primeCut 66 (.exp 3 .leaf (.primeCut 65 .leaf .leaf)) .leaf)) (.exp 2 (.primeCut 66 (.exp 0 (.exp 3 (.primeCut 65 .leaf .leaf) .leaf) .leaf) (.primeCut 67 (.exp 0 .leaf (.exp 3 .leaf .leaf)) .leaf)) .leaf))) (.primeCut 75 (.exp 0 .leaf (.exp 2 .leaf (.primeCut 72 (.primeCut 70 .leaf (.exp 0 (.exp 3 .leaf (.primeCut 71 .leaf .leaf)) (.exp 3 (.primeCut 71 .leaf .leaf) .leaf))) (.primeCut 73 (.exp 0 .leaf (.exp 3 .leaf (.exp 0 (.exp 2 .leaf .leaf) .leaf))) .leaf)))) .leaf))) .leaf) .leaf) (.primeCut 122 .leaf (.primeCut 246 (.exp 0 (.primeCut 164 .leaf (.exp 1 (.primeCut 197 (.exp 2 (.primeCut 179 .leaf (.primeCut 188 .leaf (.primeCut 192 (.primeCut 190 .leaf (.exp 3 (.primeCut 191 .leaf .leaf) .leaf)) .leaf))) .leaf) (.exp 2 .leaf (.primeCut 219 .leaf (.primeCut 232 .leaf (.primeCut 239 .leaf (.primeCut 242 .leaf (.primeCut 244 .leaf (.exp 2 (.exp 3 (.primeCut 245 .leaf .leaf) .leaf) .leaf)))))))) .leaf)) .leaf) (.exp 0 (.primeCut 494 (.exp 1 (.primeCut 329 (.exp 2 .leaf (.primeCut 282 (.primeCut 263 (.primeCut 254 (.primeCut 250 (.primeCut 248 (.exp 2 .leaf (.exp 3 (.primeCut 247 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.primeCut 329 .leaf (.exp 2 (.primeCut 395 (.primeCut 359 .leaf (.exp 1 (.primeCut 376 (.primeCut 367 .leaf (.primeCut 371 (.primeCut 369 (.exp 3 .leaf (.primeCut 368 .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf)) (.primeCut 439 (.exp 1 .leaf (.primeCut 416 .leaf (.primeCut 427 (.exp 1 (.primeCut 421 .leaf (.primeCut 424 (.primeCut 422 .leaf (.exp 3 (.primeCut 423 .leaf .leaf) .leaf)) .leaf)) .leaf) (.exp 1 .leaf (.primeCut 433 (.primeCut 430 .leaf (.primeCut 431 .leaf (.exp 1 (.exp 3 (.primeCut 432 .leaf .leaf) .leaf) .leaf))) (.primeCut 436 (.primeCut 434 .leaf (.exp 1 .leaf (.exp 3 .leaf (.primeCut 435 .leaf .leaf)))) .leaf)))))) .leaf)) .leaf))) (.exp 1 .leaf (.primeCut 990 (.exp 2 .leaf (.primeCut 660 (.primeCut 565 .leaf (.exp 1 (.primeCut 609 .leaf (.primeCut 634 .leaf (.primeCut 647 (.exp 2 (.primeCut 640 (.primeCut 637 (.primeCut 635 .leaf (.exp 3 (.primeCut 636 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.exp 2 .leaf (.primeCut 653 .leaf (.primeCut 656 (.primeCut 654 .leaf .leaf) .leaf)))))) .leaf)) (.primeCut 792 (.exp 1 .leaf .leaf) (.exp 1 .leaf (.primeCut 880 (.primeCut 834 (.primeCut 812 .leaf (.exp 1 (.exp 2 (.primeCut 823 .leaf (.primeCut 828 (.primeCut 825 (.exp 3 (.primeCut 824 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.primeCut 856 (.exp 1 (.exp 2 .leaf (.primeCut 845 .leaf (.primeCut 850 .leaf (.primeCut 853 (.primeCut 851 .leaf (.exp 2 (.exp 3 (.primeCut 852 .leaf .leaf) .leaf) .leaf)) (.primeCut 854 .leaf .leaf))))) .leaf) (.exp 1 .leaf (.exp 2 (.primeCut 868 (.primeCut 862 (.exp 1 (.primeCut 859 .leaf (.primeCut 860 .leaf (.exp 3 .leaf (.primeCut 861 .leaf .leaf)))) .leaf) (.exp 1 .leaf (.primeCut 865 .leaf (.primeCut 866 .leaf (.exp 3 (.primeCut 867 .leaf .leaf) (.primeCut 867 .leaf .leaf)))))) .leaf) .leaf)))) (.primeCut 932 (.primeCut 905 (.exp 1 .leaf (.exp 2 .leaf (.primeCut 892 (.primeCut 886 .leaf (.exp 1 (.primeCut 889 .leaf (.primeCut 890 .leaf (.exp 2 (.exp 3 (.primeCut 891 .leaf .leaf) .leaf) .leaf))) .leaf)) (.primeCut 898 (.exp 1 (.primeCut 895 (.primeCut 893 .leaf .leaf) .leaf) (.primeCut 895 .leaf (.primeCut 896 .leaf (.exp 2 (.exp 3 (.primeCut 897 .leaf .leaf) (.primeCut 897 .leaf .leaf)) (.exp 3 (.primeCut 897 .leaf .leaf) .leaf))))) (.exp 1 .leaf (.primeCut 901 (.primeCut 899 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 900 .leaf .leaf)))) .leaf)))))) .leaf) .leaf)))))) .leaf))) .leaf))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_29 : checked (initial 7 29) cert7_29 = true := by
  decide +kernel

private def cert7_31 : Tree := (.exp 0 .leaf (.primeCut 64 (.exp 1 (.primeCut 42 (.exp 0 (.primeCut 36 .leaf (.primeCut 39 .leaf (.primeCut 40 .leaf (.exp 2 .leaf (.exp 3 (.primeCut 41 .leaf .leaf) .leaf))))) .leaf) (.exp 0 .leaf (.primeCut 51 .leaf (.primeCut 57 (.primeCut 54 (.exp 0 (.exp 2 (.primeCut 52 .leaf (.exp 3 (.primeCut 53 .leaf .leaf) .leaf)) .leaf) .leaf) (.exp 0 (.exp 2 .leaf (.primeCut 55 .leaf (.exp 3 (.primeCut 56 .leaf .leaf) .leaf))) .leaf)) (.primeCut 60 (.exp 0 .leaf (.exp 2 (.primeCut 58 .leaf (.exp 0 .leaf (.exp 3 .leaf (.primeCut 59 (.exp 0 .leaf .leaf) .leaf)))) .leaf)) (.exp 0 .leaf (.exp 2 .leaf (.primeCut 62 (.exp 0 (.exp 3 .leaf (.primeCut 61 .leaf .leaf)) (.exp 3 (.primeCut 61 .leaf .leaf) .leaf)) (.exp 0 .leaf (.exp 3 .leaf (.primeCut 63 .leaf .leaf))))))))))) .leaf) (.exp 1 .leaf (.primeCut 130 .leaf (.exp 0 (.primeCut 262 (.primeCut 174 (.exp 1 (.primeCut 149 (.exp 2 (.primeCut 139 (.primeCut 134 .leaf (.primeCut 136 (.exp 3 (.primeCut 135 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (.exp 2 .leaf (.primeCut 161 (.primeCut 155 .leaf (.primeCut 158 (.primeCut 156 .leaf (.exp 3 (.primeCut 157 (.exp 2 .leaf .leaf) .leaf) (.primeCut 157 .leaf .leaf))) .leaf)) .leaf))) .leaf) (.exp 1 .leaf (.primeCut 209 (.exp 2 (.primeCut 190 .leaf (.primeCut 199 .leaf (.exp 1 (.primeCut 204 .leaf (.primeCut 206 (.exp 3 .leaf (.primeCut 205 .leaf .leaf)) .leaf)) .leaf))) .leaf) (.exp 2 (.primeCut 233 (.primeCut 220 (.exp 1 .leaf .leaf) (.exp 1 .leaf (.primeCut 226 (.primeCut 223 (.exp 1 (.primeCut 221 .leaf (.exp 3 .leaf (.primeCut 222 .leaf .leaf))) .leaf) (.exp 1 .leaf (.primeCut 224 .leaf (.exp 3 .leaf (.primeCut 225 .leaf .leaf))))) .leaf))) .leaf) (.primeCut 233 .leaf (.primeCut 247 .leaf (.exp 1 (.primeCut 254 .leaf (.primeCut 258 .leaf (.primeCut 260 (.exp 2 (.exp 3 .leaf (.primeCut 259 .leaf .leaf)) .leaf) (.exp 2 .leaf (.exp 3 .leaf (.primeCut 261 .leaf .leaf)))))) .leaf))))))) (.primeCut 526 (.exp 1 .leaf (.primeCut 350 (.exp 2 .leaf (.primeCut 300 (.primeCut 280 (.exp 1 .leaf .leaf) (.exp 1 .leaf (.primeCut 290 (.primeCut 285 (.exp 1 (.primeCut 282 .leaf (.exp 2 (.primeCut 283 .leaf (.exp 3 (.primeCut 284 .leaf .leaf) .leaf)) .leaf)) .leaf) (.exp 1 (.primeCut 287 (.exp 2 .leaf .leaf) (.exp 2 .leaf (.primeCut 288 .leaf .leaf))) (.primeCut 287 .leaf (.exp 2 (.primeCut 288 .leaf (.exp 3 (.primeCut 289 .leaf .leaf) (.primeCut 289 .leaf .leaf))) .leaf)))) (.primeCut 295 (.exp 1 .leaf (.primeCut 292 (.exp 2 .leaf (.exp 3 (.primeCut 291 .leaf .leaf) .leaf)) (.exp 2 .leaf (.primeCut 293 (.exp 3 .leaf (.exp 1 .leaf .leaf)) .leaf)))) .leaf)))) .leaf)) .leaf)) .leaf)) (.primeCut 262 .leaf (.primeCut 526 .leaf (.exp 1 (.primeCut 1054 .leaf (.exp 0 (.exp 2 (.primeCut 2110 (.primeCut 1406 (.primeCut 1205 (.primeCut 1125 (.primeCut 1088 (.primeCut 1071 (.primeCut 1062 (.primeCut 1058 .leaf (.primeCut 1060 (.exp 3 (.primeCut 1059 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_31 : checked (initial 7 31) cert7_31 = true := by
  decide +kernel

private def cert7_37 : Tree := (.exp 0 .leaf (.primeCut 76 (.exp 1 (.primeCut 50 (.exp 0 .leaf (.primeCut 43 (.primeCut 40 .leaf (.exp 0 (.primeCut 41 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 42 .leaf .leaf)) (.exp 3 (.primeCut 42 .leaf .leaf) .leaf))) .leaf)) (.primeCut 46 (.exp 0 .leaf (.primeCut 44 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 45 .leaf .leaf)) (.exp 3 (.primeCut 45 .leaf .leaf) .leaf)))) (.exp 0 .leaf (.primeCut 48 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 47 (.exp 0 .leaf .leaf) .leaf))) .leaf))))) .leaf) .leaf) (.exp 1 .leaf (.primeCut 154 (.exp 0 (.primeCut 102 (.primeCut 87 (.exp 1 (.primeCut 81 (.exp 2 (.primeCut 78 .leaf (.primeCut 79 .leaf (.exp 3 .leaf (.primeCut 80 .leaf .leaf)))) .leaf) (.exp 2 .leaf (.primeCut 84 .leaf (.primeCut 85 .leaf .leaf)))) .leaf) (.exp 1 .leaf (.primeCut 94 .leaf (.exp 2 (.primeCut 98 .leaf (.exp 1 (.primeCut 100 (.exp 3 (.primeCut 99 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)))) (.primeCut 123 (.exp 1 .leaf (.primeCut 112 (.primeCut 107 (.exp 2 (.exp 1 .leaf (.primeCut 104 (.exp 3 (.primeCut 103 .leaf .leaf) .leaf) (.primeCut 105 .leaf .leaf))) .leaf) (.exp 2 .leaf (.exp 1 (.primeCut 109 (.exp 3 .leaf (.primeCut 108 .leaf .leaf)) .leaf) .leaf))) (.exp 2 .leaf (.primeCut 117 (.exp 1 .leaf (.primeCut 114 (.exp 3 (.primeCut 113 (.exp 1 .leaf (.exp 2 .leaf (.exp 1 .leaf .leaf))) .leaf) (.primeCut 113 .leaf .leaf)) .leaf)) .leaf)))) .leaf)) .leaf) (.exp 0 .leaf (.primeCut 310 (.primeCut 206 (.exp 1 (.primeCut 176 (.exp 0 (.primeCut 164 .leaf (.exp 2 (.primeCut 170 (.primeCut 167 (.primeCut 165 .leaf (.exp 3 .leaf (.primeCut 166 .leaf .leaf))) .leaf) .leaf) .leaf)) .leaf) (.exp 0 (.primeCut 190 (.exp 2 .leaf (.primeCut 183 .leaf (.primeCut 186 .leaf (.primeCut 188 (.exp 3 (.primeCut 187 .leaf .leaf) .leaf) (.exp 3 .leaf (.primeCut 189 .leaf .leaf)))))) .leaf) .leaf)) .leaf) (.exp 1 (.primeCut 248 (.exp 0 .leaf (.primeCut 225 (.exp 2 (.primeCut 215 (.exp 0 (.primeCut 210 .leaf (.primeCut 212 (.exp 3 .leaf (.primeCut 211 .leaf .leaf)) .leaf)) .leaf) (.exp 0 .leaf (.primeCut 220 .leaf (.primeCut 222 .leaf (.exp 0 (.primeCut 223 (.exp 3 .leaf .leaf) .leaf) (.primeCut 223 .leaf (.exp 3 (.primeCut 224 .leaf .leaf) .leaf))))))) .leaf) (.exp 2 (.primeCut 236 (.exp 0 .leaf (.primeCut 230 (.primeCut 227 (.exp 0 .leaf (.exp 3 .leaf (.primeCut 226 .leaf .leaf))) .leaf) .leaf)) .leaf) (.primeCut 236 .leaf (.exp 0 (.primeCut 242 .leaf (.primeCut 245 .leaf (.primeCut 246 .leaf (.exp 2 (.exp 3 (.primeCut 247 .leaf .leaf) .leaf) .leaf)))) .leaf))))) (.exp 0 .leaf (.primeCut 276 (.exp 2 .leaf (.primeCut 261 (.exp 0 (.primeCut 254 (.primeCut 251 (.primeCut 249 .leaf .leaf) .leaf) .leaf) .leaf) (.exp 0 .leaf (.primeCut 268 (.primeCut 264 .leaf (.exp 0 (.primeCut 266 (.exp 2 (.exp 3 .leaf (.primeCut 265 .leaf .leaf)) (.exp 3 (.primeCut 265 .leaf .leaf) .leaf)) .leaf) .leaf)) (.primeCut 272 (.exp 0 .leaf (.primeCut 270 (.exp 2 (.exp 3 .leaf (.primeCut 269 .leaf .leaf)) (.exp 3 (.primeCut 269 .leaf .leaf) .leaf)) (.exp 2 .leaf (.exp 3 .leaf (.primeCut 271 (.exp 0 .leaf .leaf) .leaf))))) .leaf))))) .leaf))) (.primeCut 248 .leaf (.exp 0 (.primeCut 276 .leaf (.exp 2 (.exp 1 (.primeCut 292 (.primeCut 284 (.primeCut 280 .leaf (.primeCut 282 .leaf (.exp 3 (.primeCut 283 .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf)) .leaf)))) (.primeCut 622 (.exp 1 .leaf (.primeCut 414 (.exp 0 (.primeCut 355 (.exp 2 (.exp 1 .leaf (.primeCut 331 (.primeCut 320 (.primeCut 315 .leaf (.exp 1 (.primeCut 317 (.exp 3 .leaf (.primeCut 316 .leaf .leaf)) .leaf) .leaf)) (.primeCut 325 (.exp 1 .leaf (.primeCut 322 (.exp 3 (.primeCut 321 .leaf .leaf) (.primeCut 321 .leaf .leaf)) .leaf)) .leaf)) .leaf)) .leaf) (.exp 2 .leaf (.exp 1 (.primeCut 382 (.primeCut 368 (.primeCut 361 (.primeCut 358 (.exp 2 (.primeCut 356 .leaf .leaf) (.primeCut 356 .leaf (.exp 3 (.primeCut 357 .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (.primeCut 382 .leaf (.primeCut 397 .leaf (.primeCut 405 .leaf (.exp 1 (.primeCut 409 (.exp 2 (.primeCut 407 .leaf (.exp 3 .leaf (.primeCut 408 .leaf .leaf))) .leaf) (.primeCut 411 (.exp 2 .leaf (.exp 3 (.primeCut 410 .leaf .leaf) .leaf)) .leaf)) .leaf))))))) .leaf) (.exp 0 (.primeCut 497 (.exp 2 .leaf (.exp 1 .leaf (.primeCut 452 (.primeCut 432 (.primeCut 423 (.exp 1 .leaf (.primeCut 418 (.exp 2 (.primeCut 416 (.exp 1 (.exp 3 (.primeCut 415 .leaf .leaf) .leaf) .leaf) (.exp 1 .leaf (.exp 3 (.primeCut 417 .leaf .leaf) .leaf))) .leaf) (.primeCut 420 (.exp 2 .leaf (.exp 1 (.exp 3 (.primeCut 419 .leaf .leaf) .leaf) .leaf)) (.exp 2 .leaf (.primeCut 421 (.exp 1 .leaf (.exp 3 .leaf .leaf)) .leaf))))) .leaf) .leaf) .leaf))) .leaf) (.primeCut 497 (.exp 2 (.exp 1 (.primeCut 452 (.exp 0 (.primeCut 432 .leaf (.primeCut 442 .leaf (.primeCut 447 (.primeCut 444 .leaf (.primeCut 445 .leaf (.exp 3 (.primeCut 446 .leaf .leaf) .leaf))) .leaf))) .leaf) (.exp 0 .leaf .leaf)) .leaf) .leaf) (.exp 2 (.exp 1 (.primeCut 553 (.exp 0 .leaf (.primeCut 524 (.primeCut 510 (.exp 0 (.primeCut 503 .leaf (.primeCut 506 (.primeCut 504 .leaf .leaf) .leaf)) .leaf) (.exp 0 .leaf (.primeCut 517 .leaf (.primeCut 520 (.exp 0 (.primeCut 518 .leaf .leaf) (.primeCut 518 .leaf (.exp 3 (.primeCut 519 .leaf .leaf) .leaf))) (.exp 0 .leaf (.primeCut 522 (.exp 3 .leaf (.primeCut 521 (.exp 0 .leaf .leaf) .leaf)) .leaf)))))) .leaf)) .leaf) (.primeCut 553 (.exp 0 (.primeCut 524 .leaf (.primeCut 538 (.exp 1 (.primeCut 531 (.primeCut 527 .leaf (.primeCut 529 .leaf (.exp 3 (.primeCut 530 .leaf .leaf) .leaf))) .leaf) .leaf) (.exp 1 .leaf (.primeCut 545 .leaf (.primeCut 549 (.primeCut 547 (.exp 1 (.exp 3 .leaf (.primeCut 546 .leaf .leaf)) .leaf) (.exp 1 .leaf (.exp 3 (.primeCut 548 .leaf .leaf) (.primeCut 548 .leaf .leaf)))) .leaf))))) .leaf) (.exp 0 .leaf (.primeCut 586 .leaf (.primeCut 603 .leaf (.exp 0 (.exp 1 (.primeCut 612 .leaf (.primeCut 617 (.primeCut 614 .leaf (.primeCut 615 .leaf .leaf)) .leaf)) .leaf) .leaf)))))) .leaf))))) (.exp 1 .leaf (.primeCut 1246 (.exp 0 .leaf (.primeCut 830 (.exp 2 (.exp 1 .leaf (.primeCut 711 (.exp 0 .leaf (.primeCut 664 (.primeCut 642 (.exp 0 (.exp 1 .leaf (.primeCut 632 .leaf (.primeCut 637 (.primeCut 634 .leaf (.exp 1 (.primeCut 635 .leaf .leaf) .leaf)) (.primeCut 639 (.exp 1 .leaf (.exp 3 .leaf (.primeCut 638 .leaf .leaf))) .leaf)))) (.exp 1 (.primeCut 632 .leaf (.primeCut 637 (.exp 0 (.primeCut 634 .leaf (.primeCut 635 .leaf .leaf)) .leaf) (.exp 0 .leaf (.primeCut 639 (.exp 0 (.exp 3 (.primeCut 638 .leaf .leaf) .leaf) .leaf) (.primeCut 640 .leaf .leaf))))) .leaf)) (.exp 0 .leaf (.exp 1 .leaf (.primeCut 653 .leaf (.primeCut 658 (.exp 0 (.primeCut 655 .leaf (.exp 1 (.primeCut 656 .leaf .leaf) .leaf)) .leaf) (.exp 0 (.primeCut 661 (.exp 1 .leaf (.primeCut 659 (.exp 3 (.exp 1 .leaf .leaf) .leaf) (.exp 3 .leaf (.primeCut 660 .leaf .leaf)))) .leaf) (.primeCut 661 (.exp 1 (.primeCut 659 .leaf (.exp 0 (.exp 3 (.primeCut 660 .leaf .leaf) .leaf) .leaf)) .leaf) (.exp 1 (.primeCut 662 .leaf .leaf) (.primeCut 662 .leaf (.exp 0 (.exp 3 (.primeCut 663 .leaf .leaf) .leaf) .leaf)))))))))) (.primeCut 687 (.exp 0 .leaf (.exp 1 .leaf (.primeCut 675 (.primeCut 669 (.exp 0 .leaf (.primeCut 666 (.exp 1 .leaf (.exp 0 .leaf (.exp 3 (.primeCut 665 .leaf .leaf) (.primeCut 665 .leaf .leaf)))) .leaf)) .leaf) .leaf))) .leaf))) .leaf)) (.exp 1 (.primeCut 711 (.exp 0 (.primeCut 664 (.primeCut 642 .leaf (.primeCut 653 .leaf (.primeCut 658 (.exp 2 (.primeCut 655 (.exp 3 .leaf (.primeCut 654 .leaf .leaf)) .leaf) .leaf) (.exp 2 .leaf (.primeCut 661 .leaf (.primeCut 662 .leaf (.exp 3 .leaf (.primeCut 663 .leaf .leaf)))))))) .leaf) .leaf) (.exp 0 .leaf (.primeCut 766 .leaf (.primeCut 797 (.exp 0 (.primeCut 781 .leaf (.primeCut 789 (.exp 2 (.primeCut 785 .leaf (.primeCut 787 (.exp 3 .leaf (.primeCut 786 .leaf .leaf)) .leaf)) .leaf) (.exp 2 .leaf .leaf))) .leaf) (.exp 0 (.primeCut 813 (.primeCut 805 (.exp 2 .leaf (.primeCut 801 (.primeCut 799 (.exp 3 .leaf (.primeCut 798 .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) (.primeCut 813 .leaf (.primeCut 821 (.exp 2 (.exp 0 (.primeCut 817 .leaf (.primeCut 819 (.exp 3 (.primeCut 818 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (.exp 2 (.exp 0 .leaf (.primeCut 825 .leaf (.primeCut 827 (.exp 0 (.exp 3 .leaf (.primeCut 826 .leaf .leaf)) (.exp 3 (.primeCut 826 .leaf (.exp 0 .leaf .leaf)) .leaf)) (.primeCut 828 .leaf .leaf)))) .leaf)))))))) .leaf)) (.exp 2 .leaf (.exp 1 (.primeCut 997 (.exp 0 .leaf (.primeCut 906 (.primeCut 866 (.exp 0 .leaf (.primeCut 848 (.primeCut 839 (.exp 2 .leaf (.exp 0 (.primeCut 834 (.primeCut 832 (.exp 3 (.primeCut 831 .leaf .leaf) .leaf) .leaf) .leaf) (.primeCut 834 .leaf (.primeCut 836 .leaf (.primeCut 837 .leaf (.exp 0 (.exp 3 (.primeCut 838 .leaf (.exp 2 .leaf .leaf)) .leaf) .leaf)))))) (.exp 2 .leaf (.exp 0 .leaf (.primeCut 843 (.primeCut 841 (.exp 0 (.exp 3 .leaf (.primeCut 840 .leaf .leaf)) (.exp 3 (.primeCut 840 .leaf .leaf) .leaf)) .leaf) .leaf)))) .leaf)) .leaf) .leaf)) .leaf) (.primeCut 997 (.exp 0 (.primeCut 906 (.primeCut 866 (.exp 1 (.primeCut 848 .leaf (.primeCut 857 (.exp 2 (.primeCut 852 .leaf (.primeCut 854 (.exp 3 (.primeCut 853 .leaf .leaf) .leaf) .leaf)) .leaf) (.exp 2 .leaf .leaf))) .leaf) (.exp 1 (.primeCut 886 (.primeCut 876 (.exp 2 .leaf (.primeCut 871 (.primeCut 868 (.exp 3 (.primeCut 867 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (.primeCut 886 .leaf (.primeCut 896 (.exp 2 (.primeCut 891 .leaf (.exp 1 (.primeCut 893 (.exp 3 (.primeCut 892 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.exp 2 (.primeCut 901 (.exp 1 .leaf (.primeCut 898 .leaf (.primeCut 899 .leaf (.exp 3 .leaf (.primeCut 900 .leaf .leaf))))) .leaf) .leaf))))) (.primeCut 949 (.exp 1 .leaf (.primeCut 927 (.primeCut 916 (.exp 2 .leaf (.primeCut 911 (.exp 1 (.primeCut 908 (.exp 3 (.primeCut 907 .leaf .leaf) .leaf) (.primeCut 909 .leaf .leaf)) .leaf) (.exp 1 .leaf (.primeCut 913 .leaf (.primeCut 914 .leaf (.exp 1 (.exp 3 .leaf (.primeCut 915 .leaf .leaf)) (.exp 3 (.primeCut 915 .leaf .leaf) (.primeCut 915 .leaf .leaf)))))))) .leaf) .leaf)) .leaf)) .leaf) (.exp 0 .leaf (.primeCut 1108 (.primeCut 1050 .leaf (.exp 0 (.exp 1 (.primeCut 1078 .leaf (.primeCut 1093 (.exp 2 (.primeCut 1085 .leaf (.primeCut 1089 .leaf (.primeCut 1091 .leaf (.exp 3 (.primeCut 1092 .leaf .leaf) .leaf)))) .leaf) (.exp 2 .leaf .leaf))) .leaf) .leaf)) (.primeCut 1173 (.exp 0 (.exp 1 (.primeCut 1140 (.primeCut 1124 (.exp 2 .leaf (.primeCut 1116 (.primeCut 1112 .leaf (.primeCut 1114 .leaf (.exp 3 (.primeCut 1115 .leaf .leaf) .leaf))) (.primeCut 1120 (.primeCut 1118 (.exp 3 .leaf (.primeCut 1117 (.exp 2 .leaf .leaf) .leaf)) .leaf) .leaf))) .leaf) .leaf) (.primeCut 1140 .leaf (.primeCut 1156 .leaf (.exp 2 (.primeCut 1164 (.exp 1 (.primeCut 1160 (.primeCut 1158 (.exp 3 .leaf (.primeCut 1157 .leaf .leaf)) .leaf) .leaf) .leaf) (.exp 1 .leaf (.primeCut 1168 (.primeCut 1166 .leaf (.exp 1 (.exp 3 .leaf (.primeCut 1167 .leaf .leaf)) (.exp 3 (.primeCut 1167 .leaf .leaf) .leaf))) (.primeCut 1170 (.exp 1 .leaf (.exp 3 .leaf (.primeCut 1169 .leaf .leaf))) .leaf)))) .leaf)))) (.exp 1 (.primeCut 1140 .leaf (.primeCut 1156 .leaf (.exp 2 (.exp 0 (.primeCut 1164 (.primeCut 1160 (.primeCut 1158 (.exp 3 .leaf (.primeCut 1157 .leaf .leaf)) .leaf) .leaf) .leaf) (.primeCut 1164 .leaf (.primeCut 1168 .leaf (.primeCut 1170 .leaf (.exp 0 (.primeCut 1171 (.exp 3 .leaf .leaf) .leaf) .leaf))))) .leaf))) .leaf)) (.exp 0 (.exp 1 .leaf (.primeCut 1208 (.primeCut 1190 (.exp 2 .leaf (.primeCut 1181 .leaf (.exp 1 (.primeCut 1185 (.primeCut 1183 .leaf (.exp 3 .leaf (.primeCut 1184 .leaf .leaf))) .leaf) .leaf))) (.exp 2 .leaf (.primeCut 1199 (.exp 1 .leaf (.primeCut 1194 (.primeCut 1192 .leaf (.exp 1 (.exp 3 (.primeCut 1193 .leaf .leaf) .leaf) .leaf)) (.primeCut 1196 (.exp 1 (.exp 3 .leaf (.primeCut 1195 .leaf .leaf)) (.exp 3 (.primeCut 1195 .leaf .leaf) (.primeCut 1195 .leaf .leaf))) .leaf))) .leaf))) .leaf)) (.exp 1 (.primeCut 1208 (.primeCut 1190 (.exp 2 (.exp 0 .leaf (.primeCut 1181 (.primeCut 1177 (.exp 0 .leaf (.primeCut 1175 (.exp 3 (.primeCut 1174 .leaf .leaf) (.primeCut 1174 .leaf .leaf)) .leaf)) .leaf) .leaf)) (.exp 0 (.primeCut 1181 .leaf (.primeCut 1185 (.primeCut 1183 .leaf (.exp 3 (.primeCut 1184 .leaf .leaf) (.primeCut 1184 .leaf .leaf))) .leaf)) .leaf)) (.exp 2 .leaf (.exp 0 .leaf (.primeCut 1199 (.primeCut 1194 .leaf (.primeCut 1196 .leaf (.exp 0 (.primeCut 1197 .leaf (.exp 3 (.primeCut 1198 .leaf .leaf) (.primeCut 1198 .leaf .leaf))) .leaf))) (.primeCut 1203 (.exp 0 .leaf (.primeCut 1201 (.exp 3 (.primeCut 1200 .leaf (.exp 2 (.exp 0 .leaf .leaf) .leaf)) .leaf) (.exp 3 (.primeCut 1202 .leaf .leaf) (.primeCut 1202 .leaf .leaf)))) .leaf))))) .leaf) (.primeCut 1208 .leaf (.primeCut 1227 .leaf (.exp 2 (.exp 0 (.primeCut 1236 (.exp 1 (.primeCut 1231 (.primeCut 1229 .leaf (.exp 3 .leaf (.primeCut 1230 .leaf .leaf))) .leaf) .leaf) (.exp 1 .leaf (.primeCut 1241 (.primeCut 1238 .leaf (.primeCut 1239 .leaf (.exp 1 (.exp 3 (.primeCut 1240 .leaf .leaf) .leaf) .leaf))) (.primeCut 1243 (.exp 1 .leaf (.exp 3 (.primeCut 1242 .leaf .leaf) .leaf)) .leaf)))) (.primeCut 1236 .leaf (.exp 1 (.primeCut 1241 .leaf (.primeCut 1243 .leaf (.exp 0 (.primeCut 1244 .leaf (.exp 3 (.primeCut 1245 .leaf .leaf) .leaf)) .leaf))) .leaf))) .leaf))))))))))))) (.exp 0 .leaf (.primeCut 2494 (.exp 2 .leaf (.exp 1 .leaf (.primeCut 1662 (.exp 0 .leaf (.primeCut 1424 (.primeCut 1329 (.exp 0 .leaf (.exp 1 .leaf (.primeCut 1286 (.primeCut 1266 (.exp 2 (.exp 0 .leaf (.primeCut 1256 (.exp 1 (.primeCut 1251 (.primeCut 1248 (.exp 0 .leaf .leaf) (.exp 0 .leaf (.primeCut 1249 (.exp 3 (.exp 0 .leaf .leaf) .leaf) (.exp 3 .leaf (.primeCut 1250 .leaf .leaf))))) .leaf) .leaf) (.exp 1 .leaf (.primeCut 1261 (.exp 0 (.primeCut 1258 (.exp 1 (.exp 3 .leaf (.primeCut 1257 .leaf .leaf)) .leaf) (.primeCut 1259 (.exp 1 .leaf (.exp 3 .leaf .leaf)) .leaf)) (.primeCut 1258 .leaf (.primeCut 1259 .leaf (.exp 1 (.exp 3 (.primeCut 1260 .leaf .leaf) (.primeCut 1260 .leaf .leaf)) .leaf)))) (.exp 0 .leaf (.primeCut 1263 (.exp 1 .leaf (.exp 3 (.primeCut 1262 .leaf .leaf) (.primeCut 1262 .leaf .leaf))) .leaf)))))) (.exp 0 (.primeCut 1256 .leaf (.exp 1 (.primeCut 1261 (.primeCut 1258 .leaf (.primeCut 1259 .leaf (.exp 3 (.primeCut 1260 .leaf .leaf) (.primeCut 1260 .leaf .leaf)))) .leaf) .leaf)) .leaf)) (.exp 2 .leaf (.exp 0 (.primeCut 1276 (.exp 1 .leaf (.primeCut 1271 .leaf (.primeCut 1273 (.exp 1 (.exp 3 .leaf (.primeCut 1272 .leaf .leaf)) (.exp 3 (.primeCut 1272 .leaf .leaf) .leaf)) (.primeCut 1274 .leaf .leaf)))) .leaf) (.primeCut 1276 (.exp 1 (.primeCut 1271 .leaf (.exp 0 (.primeCut 1273 .leaf (.primeCut 1274 .leaf (.exp 3 (.primeCut 1275 .leaf .leaf) .leaf))) .leaf)) .leaf) (.exp 1 (.primeCut 1281 (.exp 0 (.primeCut 1278 (.exp 3 .leaf (.primeCut 1277 (.exp 2 .leaf .leaf) .leaf)) .leaf) (.primeCut 1278 .leaf (.primeCut 1279 .leaf (.exp 3 (.primeCut 1280 .leaf .leaf) (.primeCut 1280 .leaf .leaf))))) .leaf) .leaf))))) (.primeCut 1307 (.exp 2 .leaf (.exp 0 .leaf (.primeCut 1296 (.exp 1 .leaf (.primeCut 1291 (.exp 0 (.primeCut 1288 (.exp 1 (.exp 3 (.primeCut 1287 .leaf .leaf) .leaf) .leaf) (.exp 1 (.primeCut 1289 (.exp 3 .leaf (.exp 2 .leaf .leaf)) .leaf) (.primeCut 1289 .leaf (.exp 3 (.primeCut 1290 .leaf .leaf) (.primeCut 1290 .leaf (.exp 2 .leaf .leaf)))))) .leaf) (.exp 0 .leaf (.primeCut 1293 (.exp 1 (.exp 3 (.primeCut 1292 .leaf .leaf) (.primeCut 1292 .leaf .leaf)) (.exp 3 (.primeCut 1292 .leaf .leaf) .leaf)) (.exp 1 .leaf (.primeCut 1294 .leaf (.exp 3 (.primeCut 1295 .leaf .leaf) (.primeCut 1295 .leaf .leaf)))))))) .leaf))) .leaf)))) .leaf) .leaf)) .leaf))) .leaf)))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_37 : checked (initial 7 37) cert7_37 = true := by
  decide +kernel

private def cert7_41 : Tree := (.exp 0 .leaf (.primeCut 84 (.exp 1 (.primeCut 56 (.exp 0 .leaf (.primeCut 48 (.primeCut 44 (.exp 0 .leaf (.primeCut 42 .leaf .leaf)) .leaf) .leaf)) .leaf) (.primeCut 56 .leaf (.exp 0 (.primeCut 67 (.exp 1 (.primeCut 61 .leaf (.primeCut 64 .leaf (.exp 2 (.primeCut 65 .leaf (.exp 3 (.primeCut 66 .leaf .leaf) .leaf)) .leaf))) .leaf) (.exp 1 (.primeCut 75 (.primeCut 71 (.primeCut 69 (.exp 2 .leaf (.exp 3 (.primeCut 68 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.primeCut 75 .leaf (.primeCut 79 .leaf (.primeCut 81 (.exp 2 (.exp 1 (.exp 3 .leaf (.primeCut 80 .leaf .leaf)) .leaf) .leaf) (.exp 2 (.exp 1 .leaf (.primeCut 82 .leaf (.exp 3 .leaf (.primeCut 83 (.exp 1 .leaf .leaf) .leaf)))) (.exp 1 (.primeCut 82 .leaf (.exp 3 (.primeCut 83 .leaf .leaf) .leaf)) .leaf))))))) .leaf))) (.exp 1 .leaf (.primeCut 170 (.exp 0 (.primeCut 113 (.primeCut 97 (.exp 1 .leaf (.primeCut 90 (.primeCut 87 (.exp 2 .leaf (.exp 1 .leaf (.primeCut 85 .leaf (.exp 3 (.primeCut 86 .leaf .leaf) (.primeCut 86 .leaf .leaf))))) .leaf) .leaf)) .leaf) .leaf) (.primeCut 113 .leaf (.exp 1 (.primeCut 136 (.exp 0 (.primeCut 124 (.primeCut 118 (.exp 2 (.primeCut 115 .leaf (.primeCut 116 .leaf .leaf)) .leaf) (.exp 2 .leaf .leaf)) (.primeCut 130 (.exp 2 .leaf (.primeCut 127 (.primeCut 125 .leaf .leaf) .leaf)) .leaf)) .leaf) (.exp 0 .leaf (.primeCut 151 (.primeCut 143 (.exp 2 (.exp 0 (.primeCut 139 (.primeCut 137 (.exp 3 .leaf .leaf) .leaf) .leaf) (.primeCut 139 .leaf (.primeCut 141 .leaf (.exp 0 (.exp 3 .leaf (.primeCut 142 .leaf .leaf)) (.exp 3 (.primeCut 142 .leaf .leaf) .leaf))))) .leaf) (.exp 2 .leaf (.primeCut 147 .leaf (.exp 0 (.primeCut 149 (.exp 3 (.primeCut 148 .leaf .leaf) .leaf) .leaf) .leaf)))) (.primeCut 160 (.exp 2 .leaf (.primeCut 155 (.exp 0 .leaf (.primeCut 153 .leaf (.exp 0 (.exp 3 (.primeCut 154 .leaf .leaf) (.primeCut 154 .leaf .leaf)) .leaf))) (.exp 0 .leaf (.primeCut 157 (.exp 0 .leaf (.exp 3 .leaf (.primeCut 156 .leaf .leaf))) .leaf)))) .leaf)))) (.primeCut 136 .leaf (.exp 0 (.primeCut 151 .leaf (.primeCut 160 .leaf (.exp 2 (.exp 1 (.primeCut 165 (.primeCut 162 .leaf (.primeCut 163 .leaf (.exp 3 .leaf (.primeCut 164 .leaf .leaf)))) .leaf) .leaf) .leaf))) .leaf))))) (.exp 0 .leaf (.primeCut 342 (.primeCut 228 (.exp 1 .leaf (.exp 0 (.primeCut 195 (.primeCut 182 (.exp 2 (.exp 1 .leaf (.primeCut 176 (.primeCut 173 .leaf (.primeCut 174 .leaf (.exp 1 .leaf (.exp 3 (.primeCut 175 .leaf .leaf) .leaf)))) .leaf)) (.exp 1 (.primeCut 176 .leaf (.primeCut 179 .leaf (.primeCut 180 .leaf (.exp 3 (.primeCut 181 (.exp 2 .leaf .leaf) .leaf) (.primeCut 181 .leaf .leaf))))) .leaf)) (.exp 2 .leaf (.exp 1 .leaf (.primeCut 188 .leaf (.primeCut 191 .leaf (.primeCut 193 .leaf (.exp 1 (.exp 3 (.primeCut 194 .leaf .leaf) (.primeCut 194 .leaf .leaf)) .leaf))))))) (.primeCut 210 (.exp 2 .leaf (.exp 1 .leaf (.primeCut 202 (.primeCut 198 (.exp 1 .leaf (.primeCut 196 .leaf (.exp 3 .leaf (.primeCut 197 (.exp 2 .leaf .leaf) .leaf)))) .leaf) .leaf))) .leaf)) (.primeCut 195 .leaf (.primeCut 210 (.exp 2 (.exp 1 (.primeCut 202 .leaf (.exp 0 (.primeCut 206 .leaf (.primeCut 208 (.exp 3 (.primeCut 207 .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) (.exp 2 (.exp 1 (.primeCut 219 (.exp 0 .leaf .leaf) (.exp 0 .leaf (.primeCut 223 (.exp 0 (.primeCut 221 (.exp 3 .leaf (.primeCut 220 .leaf .leaf)) .leaf) (.primeCut 221 .leaf (.exp 3 (.primeCut 222 .leaf .leaf) (.primeCut 222 .leaf (.exp 0 .leaf .leaf))))) .leaf))) (.primeCut 219 .leaf (.exp 0 (.primeCut 223 .leaf (.primeCut 225 (.exp 1 (.exp 3 (.primeCut 224 .leaf .leaf) .leaf) .leaf) (.exp 1 .leaf (.primeCut 226 .leaf (.exp 3 (.primeCut 227 (.exp 1 .leaf .leaf) .leaf) (.primeCut 227 .leaf .leaf)))))) .leaf))) .leaf))))) (.exp 1 .leaf (.exp 0 .leaf (.primeCut 274 (.primeCut 249 (.exp 2 (.exp 1 .leaf (.primeCut 238 (.exp 0 .leaf (.primeCut 233 .leaf (.primeCut 235 .leaf (.exp 0 (.exp 1 (.primeCut 236 .leaf (.exp 3 (.primeCut 237 .leaf .leaf) .leaf)) .leaf) .leaf)))) (.exp 0 .leaf (.primeCut 243 (.primeCut 240 (.exp 0 (.exp 1 .leaf .leaf) .leaf) (.exp 0 (.exp 1 .leaf (.primeCut 241 (.exp 3 (.exp 1 .leaf .leaf) .leaf) (.exp 3 .leaf (.primeCut 242 .leaf .leaf)))) (.exp 1 (.primeCut 241 (.exp 3 (.exp 0 .leaf .leaf) .leaf) (.exp 3 .leaf (.primeCut 242 .leaf .leaf))) .leaf))) (.primeCut 246 (.exp 0 .leaf (.exp 1 .leaf (.primeCut 244 .leaf (.exp 3 (.primeCut 245 .leaf .leaf) (.primeCut 245 .leaf .leaf))))) .leaf))))) (.exp 1 (.primeCut 238 (.exp 0 (.primeCut 233 .leaf (.primeCut 235 .leaf (.primeCut 236 .leaf (.exp 3 .leaf (.primeCut 237 .leaf .leaf))))) .leaf) (.exp 0 .leaf .leaf)) .leaf)) (.exp 2 .leaf (.exp 1 (.primeCut 261 (.exp 0 .leaf (.primeCut 255 (.primeCut 252 (.exp 0 (.primeCut 250 .leaf (.exp 3 (.primeCut 251 .leaf .leaf) .leaf)) .leaf) (.exp 0 (.primeCut 253 .leaf .leaf) (.primeCut 253 .leaf (.exp 3 (.primeCut 254 .leaf .leaf) .leaf)))) (.primeCut 258 (.exp 0 .leaf (.primeCut 256 .leaf (.exp 3 .leaf (.primeCut 257 (.exp 2 .leaf (.exp 0 .leaf .leaf)) .leaf)))) .leaf))) .leaf) (.primeCut 261 (.exp 0 (.primeCut 255 .leaf (.primeCut 258 (.exp 1 (.primeCut 256 .leaf (.exp 3 (.primeCut 257 .leaf .leaf) .leaf)) .leaf) (.exp 1 (.primeCut 259 .leaf .leaf) .leaf))) .leaf) (.exp 0 (.primeCut 267 (.primeCut 264 (.exp 1 .leaf (.primeCut 262 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 263 .leaf .leaf))))) .leaf) .leaf) .leaf))))) (.primeCut 304 (.exp 2 .leaf (.exp 1 .leaf (.primeCut 288 (.exp 0 .leaf (.primeCut 281 (.primeCut 277 (.exp 0 (.exp 1 (.primeCut 275 .leaf (.exp 2 (.exp 3 (.primeCut 276 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (.exp 0 (.exp 1 (.primeCut 279 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 278 .leaf .leaf))) .leaf) (.primeCut 279 .leaf (.exp 2 (.exp 3 (.primeCut 280 .leaf .leaf) (.primeCut 280 .leaf (.exp 1 .leaf .leaf))) .leaf))) (.exp 1 (.primeCut 279 .leaf (.exp 2 (.exp 0 (.exp 3 .leaf (.primeCut 280 .leaf .leaf)) (.exp 3 (.primeCut 280 .leaf (.exp 0 .leaf (.exp 0 .leaf .leaf))) .leaf)) .leaf)) .leaf))) (.primeCut 284 (.exp 0 (.exp 1 .leaf (.primeCut 282 .leaf .leaf)) (.exp 1 (.primeCut 282 .leaf (.exp 2 .leaf (.exp 0 .leaf (.exp 3 .leaf (.primeCut 283 (.exp 0 .leaf .leaf) .leaf))))) .leaf)) (.exp 0 .leaf (.exp 1 .leaf (.primeCut 286 (.exp 2 (.exp 0 (.exp 3 .leaf (.primeCut 285 .leaf .leaf)) (.exp 3 (.primeCut 285 .leaf .leaf) (.primeCut 285 .leaf .leaf))) (.exp 0 (.exp 3 (.primeCut 285 .leaf .leaf) .leaf) .leaf)) (.exp 2 .leaf (.exp 0 .leaf (.exp 3 (.primeCut 287 .leaf .leaf) (.primeCut 287 .leaf .leaf)))))))))) .leaf))) .leaf))))) .leaf))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_41 : checked (initial 7 41) cert7_41 = true := by
  decide +kernel

private def cert7_43 : Tree := (.exp 0 .leaf (.primeCut 88 (.exp 1 .leaf (.primeCut 58 .leaf (.exp 0 (.primeCut 70 (.exp 1 (.primeCut 64 (.primeCut 61 .leaf (.exp 2 (.primeCut 62 .leaf .leaf) (.primeCut 62 .leaf (.exp 3 (.primeCut 63 .leaf .leaf) .leaf)))) .leaf) .leaf) (.exp 1 .leaf (.primeCut 78 (.primeCut 74 (.primeCut 72 .leaf (.exp 2 (.exp 1 (.exp 3 .leaf (.primeCut 73 .leaf .leaf)) .leaf) .leaf)) (.exp 2 (.primeCut 76 (.exp 1 .leaf (.exp 3 (.primeCut 75 .leaf .leaf) (.primeCut 75 .leaf .leaf))) .leaf) (.primeCut 76 (.exp 1 (.exp 3 (.primeCut 75 .leaf .leaf) .leaf) .leaf) (.exp 1 .leaf (.exp 3 (.primeCut 77 .leaf .leaf) .leaf))))) (.primeCut 83 (.primeCut 80 (.exp 2 .leaf (.exp 1 .leaf (.exp 3 .leaf (.primeCut 79 (.exp 1 (.exp 2 .leaf .leaf) .leaf) .leaf)))) .leaf) .leaf)))) .leaf))) (.exp 1 .leaf (.primeCut 178 (.exp 0 .leaf (.primeCut 118 (.exp 1 (.primeCut 101 .leaf (.exp 0 (.primeCut 109 (.primeCut 105 (.exp 2 (.primeCut 103 (.exp 3 (.primeCut 102 .leaf .leaf) .leaf) .leaf) .leaf) (.exp 2 .leaf (.primeCut 107 .leaf (.exp 3 (.primeCut 108 .leaf .leaf) .leaf)))) .leaf) .leaf)) .leaf) (.exp 1 (.primeCut 142 (.exp 0 .leaf (.primeCut 129 (.primeCut 123 (.exp 2 (.exp 0 (.primeCut 120 (.exp 3 .leaf (.primeCut 119 .leaf .leaf)) .leaf) (.primeCut 120 .leaf (.primeCut 121 .leaf (.exp 3 (.primeCut 122 .leaf .leaf) (.primeCut 122 .leaf .leaf))))) .leaf) (.exp 2 .leaf (.exp 0 (.primeCut 126 .leaf (.primeCut 127 (.exp 3 .leaf .leaf) .leaf)) .leaf))) (.primeCut 135 (.exp 2 .leaf (.exp 0 .leaf (.primeCut 132 (.primeCut 130 .leaf (.exp 0 (.exp 3 .leaf (.primeCut 131 .leaf .leaf)) (.exp 3 (.primeCut 131 .leaf .leaf) .leaf))) .leaf))) .leaf))) .leaf) (.primeCut 142 (.exp 0 (.primeCut 129 .leaf (.primeCut 135 .leaf (.exp 2 (.exp 1 (.primeCut 138 .leaf (.primeCut 140 (.exp 3 .leaf (.primeCut 139 .leaf .leaf)) .leaf)) .leaf) .leaf))) .leaf) (.exp 0 (.primeCut 158 (.primeCut 150 (.exp 2 (.exp 1 .leaf (.primeCut 146 (.primeCut 144 .leaf (.exp 1 (.exp 3 (.primeCut 145 .leaf .leaf) .leaf) .leaf)) (.primeCut 148 (.exp 1 .leaf (.exp 3 .leaf (.primeCut 147 .leaf .leaf))) .leaf))) (.exp 1 (.primeCut 146 .leaf (.primeCut 148 .leaf (.exp 3 (.primeCut 149 .leaf .leaf) .leaf))) .leaf)) (.exp 2 .leaf (.exp 1 .leaf (.primeCut 154 .leaf (.primeCut 156 .leaf (.exp 1 (.exp 3 (.primeCut 157 .leaf .leaf) .leaf) .leaf)))))) (.primeCut 167 (.exp 2 .leaf (.exp 1 .leaf (.primeCut 162 (.primeCut 160 (.exp 1 (.exp 3 .leaf (.primeCut 159 .leaf .leaf)) (.exp 3 (.primeCut 159 .leaf .leaf) .leaf)) .leaf) .leaf))) .leaf)) (.primeCut 158 .leaf (.primeCut 167 .leaf (.exp 2 (.exp 1 (.primeCut 172 (.exp 0 (.primeCut 169 (.exp 3 (.primeCut 168 .leaf .leaf) .leaf) .leaf) .leaf) (.exp 0 .leaf (.primeCut 175 .leaf (.primeCut 176 .leaf (.exp 0 (.exp 3 .leaf (.primeCut 177 .leaf .leaf)) (.exp 3 (.primeCut 177 .leaf .leaf) .leaf)))))) .leaf) .leaf)))))))) (.exp 0 .leaf (.primeCut 358 (.exp 1 .leaf (.primeCut 238 (.exp 0 .leaf (.primeCut 204 (.primeCut 190 (.exp 2 (.exp 1 (.primeCut 184 (.exp 0 .leaf (.primeCut 181 (.exp 0 .leaf (.primeCut 179 (.exp 3 .leaf (.exp 0 .leaf .leaf)) .leaf)) .leaf)) .leaf) (.primeCut 184 (.exp 0 (.primeCut 181 (.primeCut 179 .leaf (.exp 1 (.exp 3 .leaf (.primeCut 180 .leaf .leaf)) (.exp 3 (.primeCut 180 .leaf (.exp 1 .leaf .leaf)) .leaf))) (.primeCut 182 .leaf .leaf)) .leaf) (.exp 0 .leaf (.primeCut 187 .leaf (.exp 0 (.exp 1 (.primeCut 188 .leaf (.exp 3 .leaf (.primeCut 189 .leaf .leaf))) (.primeCut 188 .leaf (.exp 3 (.primeCut 189 .leaf .leaf) .leaf))) (.exp 1 (.primeCut 188 .leaf (.exp 3 (.primeCut 189 .leaf .leaf) .leaf)) .leaf)))))) (.exp 1 (.primeCut 184 .leaf (.exp 0 (.primeCut 187 (.primeCut 185 .leaf (.exp 3 .leaf (.primeCut 186 .leaf .leaf))) .leaf) .leaf)) .leaf)) (.exp 2 (.exp 1 .leaf (.primeCut 197 (.exp 0 .leaf (.primeCut 193 (.exp 0 (.exp 1 .leaf (.primeCut 191 (.exp 3 .leaf (.exp 1 .leaf .leaf)) .leaf)) (.exp 1 (.primeCut 191 (.exp 3 .leaf (.exp 0 .leaf .leaf)) .leaf) (.primeCut 191 .leaf (.exp 3 (.primeCut 192 .leaf .leaf) (.primeCut 192 .leaf (.exp 0 (.exp 1 .leaf (.exp 1 .leaf .leaf)) .leaf)))))) .leaf)) .leaf)) (.exp 1 (.primeCut 197 (.exp 0 .leaf (.primeCut 193 .leaf (.primeCut 195 (.exp 0 (.exp 3 (.primeCut 194 .leaf .leaf) .leaf) .leaf) (.exp 0 .leaf (.exp 3 (.primeCut 196 .leaf (.exp 0 .leaf (.exp 2 .leaf .leaf))) .leaf))))) (.exp 0 .leaf (.primeCut 200 (.exp 0 .leaf (.primeCut 198 .leaf .leaf)) .leaf))) (.primeCut 197 .leaf (.exp 0 (.primeCut 200 (.exp 1 (.primeCut 198 .leaf (.exp 3 .leaf (.primeCut 199 .leaf .leaf))) .leaf) (.primeCut 202 (.exp 1 .leaf (.exp 3 (.primeCut 201 .leaf .leaf) (.primeCut 201 .leaf .leaf))) .leaf)) .leaf))))) (.primeCut 220 (.exp 2 .leaf (.exp 1 .leaf (.primeCut 212 (.exp 0 .leaf (.primeCut 208 .leaf (.primeCut 210 (.exp 0 (.exp 1 (.exp 3 (.primeCut 209 .leaf .leaf) (.primeCut 209 .leaf .leaf)) .leaf) .leaf) (.exp 0 (.exp 1 .leaf (.exp 3 (.primeCut 211 .leaf .leaf) .leaf)) (.exp 1 (.exp 3 (.primeCut 211 .leaf .leaf) .leaf) .leaf))))) (.exp 0 .leaf (.primeCut 216 (.primeCut 214 (.exp 0 (.exp 1 .leaf (.exp 3 .leaf (.primeCut 213 .leaf .leaf))) (.exp 1 (.exp 3 .leaf (.primeCut 213 .leaf .leaf)) (.exp 3 (.primeCut 213 .leaf .leaf) .leaf))) (.exp 0 .leaf (.exp 1 .leaf (.exp 3 (.primeCut 215 .leaf .leaf) (.primeCut 215 .leaf .leaf))))) .leaf))))) .leaf))) .leaf)) .leaf))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_43 : checked (initial 7 43) cert7_43 = true := by
  decide +kernel

private def cert7_47 : Tree := (.exp 0 .leaf (.primeCut 96 (.exp 1 .leaf (.primeCut 64 (.exp 0 (.primeCut 54 .leaf (.exp 1 (.primeCut 59 (.primeCut 56 (.exp 2 (.exp 3 .leaf (.primeCut 55 .leaf .leaf)) .leaf) (.primeCut 57 .leaf .leaf)) .leaf) (.primeCut 59 .leaf (.primeCut 61 .leaf (.primeCut 62 .leaf (.exp 2 (.exp 1 (.exp 3 (.primeCut 63 .leaf .leaf) .leaf) .leaf) .leaf)))))) .leaf) (.exp 0 (.primeCut 77 (.exp 1 .leaf (.primeCut 70 (.primeCut 67 (.primeCut 65 .leaf (.exp 2 (.exp 1 .leaf (.exp 3 .leaf (.primeCut 66 .leaf .leaf))) (.exp 1 (.exp 3 .leaf (.primeCut 66 .leaf .leaf)) .leaf))) (.exp 2 .leaf (.primeCut 68 .leaf .leaf))) .leaf)) .leaf) (.primeCut 77 .leaf (.exp 1 (.primeCut 86 (.exp 0 (.primeCut 81 .leaf (.primeCut 83 .leaf (.exp 2 (.primeCut 84 .leaf (.exp 3 (.primeCut 85 .leaf .leaf) .leaf)) .leaf))) .leaf) (.exp 0 (.primeCut 91 (.primeCut 88 (.exp 2 .leaf .leaf) (.exp 2 .leaf (.primeCut 89 (.exp 3 .leaf .leaf) .leaf))) .leaf) .leaf)) .leaf))))) (.exp 1 .leaf (.primeCut 194 (.exp 0 .leaf (.primeCut 129 (.exp 1 (.primeCut 110 (.exp 0 .leaf (.primeCut 103 (.primeCut 99 (.exp 2 (.exp 0 (.primeCut 97 (.exp 3 .leaf .leaf) .leaf) (.primeCut 97 .leaf (.exp 3 (.primeCut 98 .leaf .leaf) .leaf))) .leaf) (.exp 2 (.exp 0 .leaf (.primeCut 101 (.exp 3 .leaf (.primeCut 100 .leaf .leaf)) .leaf)) (.exp 0 (.primeCut 101 (.exp 3 (.primeCut 100 .leaf .leaf) .leaf) .leaf) .leaf))) (.primeCut 106 (.exp 2 .leaf (.exp 0 .leaf (.primeCut 104 .leaf .leaf))) .leaf))) .leaf) (.primeCut 110 (.exp 0 (.primeCut 103 .leaf (.primeCut 106 .leaf (.exp 2 (.exp 1 (.primeCut 108 .leaf (.exp 3 .leaf (.primeCut 109 .leaf .leaf))) .leaf) .leaf))) .leaf) (.exp 0 (.primeCut 119 (.primeCut 114 (.exp 2 (.exp 1 .leaf (.primeCut 112 .leaf (.exp 3 (.primeCut 113 .leaf .leaf) .leaf))) .leaf) (.exp 2 (.exp 1 .leaf (.primeCut 116 (.exp 3 .leaf (.primeCut 115 .leaf .leaf)) .leaf)) (.exp 1 (.primeCut 116 (.exp 3 .leaf (.primeCut 115 .leaf .leaf)) .leaf) .leaf))) (.primeCut 124 (.exp 2 .leaf (.exp 1 .leaf (.primeCut 121 (.exp 3 (.primeCut 120 .leaf .leaf) (.primeCut 120 .leaf .leaf)) .leaf))) .leaf)) (.primeCut 119 .leaf (.primeCut 124 .leaf (.exp 2 (.exp 1 (.exp 0 (.primeCut 126 .leaf (.primeCut 127 (.exp 3 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)))))) (.exp 1 .leaf (.primeCut 155 (.exp 0 .leaf (.primeCut 141 (.primeCut 135 (.exp 2 (.exp 1 (.exp 0 .leaf (.primeCut 132 (.primeCut 130 .leaf (.exp 0 (.exp 3 (.primeCut 131 .leaf .leaf) .leaf) .leaf)) (.primeCut 133 .leaf .leaf))) (.exp 0 (.primeCut 132 .leaf (.primeCut 133 .leaf (.exp 1 .leaf (.exp 3 .leaf (.primeCut 134 .leaf .leaf))))) .leaf)) (.exp 1 (.exp 0 (.primeCut 132 .leaf (.primeCut 133 .leaf (.exp 3 (.primeCut 134 .leaf .leaf) .leaf))) .leaf) .leaf)) (.exp 2 (.exp 1 .leaf (.exp 0 .leaf (.primeCut 138 (.primeCut 136 .leaf (.exp 0 (.exp 1 (.exp 3 (.primeCut 137 .leaf .leaf) .leaf) .leaf) .leaf)) (.primeCut 139 (.exp 0 (.exp 1 .leaf (.exp 3 .leaf .leaf)) (.exp 1 (.exp 3 .leaf .leaf) .leaf)) (.exp 0 .leaf (.exp 1 .leaf (.exp 3 (.primeCut 140 .leaf .leaf) (.primeCut 140 .leaf .leaf)))))))) (.exp 1 (.exp 0 .leaf (.primeCut 138 .leaf (.primeCut 139 .leaf (.exp 0 (.exp 3 .leaf (.primeCut 140 .leaf .leaf)) (.exp 3 (.primeCut 140 .leaf .leaf) .leaf))))) .leaf))) (.primeCut 148 (.exp 2 .leaf (.exp 1 .leaf (.exp 0 (.primeCut 144 (.primeCut 142 .leaf (.exp 1 .leaf (.exp 3 .leaf (.primeCut 143 .leaf .leaf)))) .leaf) (.primeCut 144 .leaf (.primeCut 146 .leaf (.exp 0 (.exp 1 (.exp 3 .leaf (.primeCut 147 .leaf .leaf)) (.exp 3 (.primeCut 147 .leaf .leaf) .leaf)) (.exp 1 (.exp 3 (.primeCut 147 .leaf .leaf) .leaf) .leaf))))))) (.exp 2 .leaf (.exp 1 .leaf (.exp 0 .leaf (.primeCut 151 (.primeCut 149 (.exp 0 (.exp 1 .leaf (.exp 3 .leaf (.exp 2 .leaf (.exp 1 .leaf .leaf)))) (.exp 1 (.exp 3 .leaf (.exp 0 .leaf (.exp 2 (.exp 0 .leaf (.exp 0 .leaf (.exp 3 .leaf .leaf))) .leaf))) (.exp 3 (.exp 0 (.exp 2 (.exp 1 .leaf .leaf) .leaf) .leaf) .leaf))) (.exp 0 .leaf (.exp 1 .leaf (.exp 3 .leaf (.primeCut 150 .leaf .leaf))))) .leaf))))))) .leaf)))) .leaf))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_47 : checked (initial 7 47) cert7_47 = true := by
  decide +kernel

private def cert7_53 : Tree := (.exp 0 .leaf (.exp 1 .leaf (.primeCut 108 (.primeCut 72 (.exp 0 (.primeCut 61 (.exp 1 .leaf (.primeCut 57 (.primeCut 55 .leaf (.exp 1 (.exp 2 (.exp 3 .leaf (.primeCut 56 .leaf .leaf)) (.exp 3 (.primeCut 56 .leaf .leaf) .leaf)) (.exp 2 (.exp 3 (.primeCut 56 .leaf .leaf) .leaf) .leaf))) (.primeCut 59 (.exp 1 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 58 .leaf .leaf)))) .leaf))) .leaf) (.primeCut 61 .leaf (.exp 1 (.primeCut 66 .leaf (.exp 0 (.primeCut 69 .leaf (.primeCut 70 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 71 .leaf .leaf)) .leaf))) .leaf)) .leaf))) (.exp 0 .leaf (.primeCut 87 (.exp 1 (.primeCut 79 (.exp 0 (.primeCut 75 (.primeCut 73 (.exp 2 .leaf (.exp 3 .leaf .leaf)) .leaf) .leaf) (.primeCut 75 .leaf (.primeCut 77 .leaf (.exp 2 (.exp 0 (.exp 3 (.primeCut 78 .leaf .leaf) .leaf) .leaf) .leaf)))) (.exp 0 .leaf (.primeCut 83 (.primeCut 81 (.exp 2 (.exp 0 .leaf (.exp 3 (.primeCut 80 .leaf .leaf) (.primeCut 80 .leaf .leaf))) (.exp 0 (.exp 3 (.primeCut 80 .leaf .leaf) .leaf) .leaf)) (.exp 2 .leaf (.exp 0 .leaf (.exp 3 (.primeCut 82 .leaf .leaf) .leaf)))) .leaf))) (.primeCut 79 .leaf (.exp 0 (.primeCut 83 .leaf (.exp 1 (.primeCut 85 .leaf (.exp 2 (.exp 3 (.primeCut 86 .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf))) (.exp 1 .leaf (.primeCut 96 (.exp 0 (.primeCut 91 (.exp 1 (.primeCut 89 (.exp 2 .leaf .leaf) (.exp 2 .leaf (.exp 3 .leaf (.primeCut 90 .leaf .leaf)))) (.primeCut 89 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 90 .leaf .leaf)) .leaf))) (.primeCut 93 (.exp 1 .leaf (.exp 2 .leaf (.exp 3 (.primeCut 92 .leaf .leaf) .leaf))) .leaf)) .leaf) (.exp 0 .leaf (.primeCut 102 (.primeCut 99 (.exp 1 (.exp 2 (.exp 0 (.primeCut 97 .leaf (.exp 3 .leaf (.primeCut 98 .leaf .leaf))) .leaf) .leaf) .leaf) (.exp 1 (.exp 2 (.exp 0 .leaf (.primeCut 100 .leaf (.exp 3 .leaf (.primeCut 101 (.exp 0 .leaf .leaf) .leaf)))) (.exp 0 (.primeCut 100 .leaf (.exp 3 .leaf (.primeCut 101 .leaf .leaf))) .leaf)) (.exp 2 (.exp 0 (.primeCut 100 .leaf (.exp 3 (.primeCut 101 (.exp 1 .leaf .leaf) .leaf) (.primeCut 101 .leaf .leaf))) .leaf) .leaf))) (.primeCut 105 (.exp 1 (.exp 2 .leaf (.exp 0 .leaf (.primeCut 103 .leaf (.exp 3 (.primeCut 104 .leaf .leaf) (.primeCut 104 .leaf .leaf))))) (.exp 2 (.exp 0 .leaf (.primeCut 103 .leaf (.exp 3 (.primeCut 104 .leaf .leaf) (.primeCut 104 .leaf .leaf)))) (.exp 0 (.primeCut 103 .leaf (.exp 3 (.primeCut 104 .leaf .leaf) .leaf)) .leaf))) (.exp 1 .leaf (.exp 2 (.exp 0 .leaf (.primeCut 106 .leaf .leaf)) (.exp 0 (.primeCut 106 .leaf .leaf) (.primeCut 106 .leaf (.exp 3 (.primeCut 107 .leaf .leaf) .leaf))))))))))))) (.primeCut 218 (.exp 0 .leaf (.primeCut 145 (.exp 1 .leaf (.primeCut 124 (.exp 0 .leaf (.primeCut 116 (.primeCut 112 (.exp 1 .leaf (.exp 2 .leaf (.exp 0 .leaf (.primeCut 110 (.exp 3 (.primeCut 109 (.exp 0 .leaf (.exp 1 .leaf (.exp 0 .leaf (.exp 1 (.exp 2 .leaf (.exp 0 .leaf .leaf)) (.exp 2 (.exp 0 (.exp 1 .leaf .leaf) .leaf) .leaf))))) .leaf) (.primeCut 109 (.exp 0 (.exp 1 .leaf .leaf) .leaf) .leaf)) .leaf)))) .leaf) .leaf)) .leaf)) .leaf)) .leaf))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_53 : checked (initial 7 53) cert7_53 = true := by
  decide +kernel

private def cert7_59 : Tree := (.exp 0 .leaf (.exp 1 .leaf (.primeCut 120 (.primeCut 80 (.exp 0 .leaf (.primeCut 68 (.exp 1 (.primeCut 63 (.exp 0 (.primeCut 61 .leaf (.exp 2 (.exp 3 (.primeCut 62 .leaf .leaf) .leaf) .leaf)) .leaf) (.exp 0 (.primeCut 65 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 64 .leaf .leaf))) .leaf) (.primeCut 65 .leaf (.primeCut 66 .leaf (.exp 0 (.exp 2 (.exp 3 (.primeCut 67 .leaf .leaf) .leaf) .leaf) .leaf))))) .leaf) (.exp 1 (.primeCut 74 (.exp 0 .leaf (.primeCut 71 (.primeCut 69 .leaf (.exp 0 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 70 .leaf .leaf))) (.exp 2 (.exp 3 .leaf (.primeCut 70 .leaf .leaf)) (.exp 3 (.primeCut 70 .leaf .leaf) .leaf)))) .leaf)) .leaf) (.primeCut 74 .leaf (.exp 0 (.primeCut 77 (.exp 1 (.primeCut 75 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 76 .leaf .leaf)))) (.primeCut 75 .leaf (.exp 2 (.exp 3 (.primeCut 76 .leaf .leaf) .leaf) .leaf))) (.exp 1 .leaf (.primeCut 78 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 79 (.exp 1 (.exp 2 .leaf (.exp 3 .leaf .leaf)) .leaf) .leaf)))))) .leaf))))) (.exp 0 .leaf (.primeCut 96 (.exp 1 .leaf (.primeCut 87 (.exp 0 .leaf (.primeCut 83 (.exp 1 (.exp 0 (.primeCut 81 .leaf (.exp 2 (.exp 3 (.primeCut 82 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (.exp 1 (.primeCut 85 (.exp 0 (.exp 2 .leaf (.exp 3 (.primeCut 84 .leaf .leaf) .leaf)) (.exp 2 (.exp 3 (.primeCut 84 .leaf .leaf) (.primeCut 84 .leaf .leaf)) .leaf)) (.exp 0 .leaf (.exp 2 .leaf (.exp 3 (.primeCut 86 .leaf .leaf) (.primeCut 86 .leaf .leaf))))) (.primeCut 85 (.exp 0 (.exp 2 (.exp 3 (.primeCut 84 .leaf .leaf) .leaf) .leaf) .leaf) (.exp 0 (.exp 2 (.exp 3 .leaf (.primeCut 86 .leaf .leaf)) (.exp 3 (.primeCut 86 .leaf .leaf) .leaf)) (.exp 2 (.exp 3 (.primeCut 86 .leaf .leaf) .leaf) .leaf)))))) (.exp 0 .leaf (.primeCut 91 (.exp 1 .leaf (.primeCut 89 (.exp 0 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 88 .leaf .leaf))) (.exp 2 (.exp 3 .leaf (.primeCut 88 .leaf .leaf)) (.exp 3 (.primeCut 88 .leaf (.exp 0 (.exp 1 .leaf .leaf) .leaf)) .leaf))) (.exp 0 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 90 .leaf .leaf)))))) .leaf)))) .leaf))) .leaf)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_59 : checked (initial 7 59) cert7_59 = true := by
  decide +kernel

private def cert7_61 : Tree := (.exp 0 .leaf (.exp 1 .leaf (.primeCut 124 (.primeCut 82 (.exp 0 .leaf (.primeCut 70 (.exp 1 (.primeCut 65 (.exp 0 (.primeCut 63 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 62 .leaf .leaf))) .leaf) .leaf) (.exp 0 .leaf (.primeCut 67 (.exp 0 (.exp 2 (.exp 3 .leaf (.primeCut 66 .leaf .leaf)) (.exp 3 (.primeCut 66 .leaf .leaf) .leaf)) (.exp 2 (.exp 3 (.primeCut 66 .leaf .leaf) .leaf) .leaf)) (.primeCut 68 .leaf (.exp 0 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 69 .leaf .leaf)))))))) .leaf) (.exp 1 .leaf (.primeCut 76 (.exp 0 (.primeCut 73 (.exp 1 (.primeCut 71 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 72 .leaf .leaf)) (.exp 3 (.primeCut 72 .leaf .leaf) .leaf))) .leaf) (.exp 1 .leaf (.primeCut 74 .leaf (.exp 2 .leaf (.exp 3 (.primeCut 75 .leaf .leaf) (.primeCut 75 .leaf .leaf)))))) .leaf) (.exp 0 .leaf (.primeCut 79 (.exp 1 (.primeCut 77 .leaf (.exp 0 (.exp 2 (.exp 3 (.primeCut 78 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.exp 1 (.exp 0 (.primeCut 80 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 81 .leaf .leaf)))) (.primeCut 80 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 81 .leaf .leaf)) (.exp 3 (.primeCut 81 .leaf .leaf) .leaf)))) (.exp 0 (.primeCut 80 .leaf (.exp 2 (.exp 3 (.primeCut 81 .leaf .leaf) (.primeCut 81 .leaf .leaf)) .leaf)) .leaf)))))))) (.exp 0 .leaf (.primeCut 99 (.exp 1 .leaf (.primeCut 90 (.exp 0 .leaf (.primeCut 86 (.primeCut 84 (.exp 1 (.exp 0 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 83 (.exp 0 .leaf .leaf) .leaf)))) (.exp 0 (.exp 2 .leaf (.exp 3 (.primeCut 83 (.exp 1 .leaf .leaf) .leaf) (.primeCut 83 .leaf .leaf))) (.exp 2 (.exp 3 (.primeCut 83 (.exp 0 (.exp 1 .leaf (.exp 1 .leaf .leaf)) (.exp 1 (.exp 0 .leaf .leaf) .leaf)) .leaf) (.primeCut 83 .leaf .leaf)) .leaf))) (.exp 1 .leaf (.exp 0 .leaf (.exp 2 .leaf (.exp 3 (.primeCut 85 .leaf .leaf) (.primeCut 85 .leaf .leaf)))))) .leaf)) .leaf)) .leaf))) .leaf)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_61 : checked (initial 7 61) cert7_61 = true := by
  decide +kernel

private def cert7_67 : Tree := (.exp 0 .leaf (.exp 1 .leaf (.primeCut 136 (.exp 0 .leaf (.primeCut 90 (.primeCut 77 (.exp 1 .leaf (.primeCut 72 (.exp 0 (.primeCut 69 (.exp 1 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 68 .leaf .leaf)))) .leaf) (.primeCut 69 .leaf (.exp 1 (.primeCut 70 .leaf (.exp 0 (.exp 2 (.exp 3 .leaf (.primeCut 71 .leaf .leaf)) (.exp 3 (.primeCut 71 .leaf .leaf) .leaf)) (.exp 2 (.exp 3 (.primeCut 71 .leaf .leaf) .leaf) .leaf))) .leaf))) (.exp 0 .leaf (.primeCut 74 (.exp 1 (.exp 0 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 73 (.exp 0 .leaf .leaf) .leaf)) (.exp 3 (.primeCut 73 (.exp 0 .leaf .leaf) .leaf) (.primeCut 73 .leaf .leaf)))) (.exp 0 (.exp 2 (.exp 3 .leaf (.primeCut 73 .leaf .leaf)) (.exp 3 (.primeCut 73 .leaf .leaf) .leaf)) (.exp 2 (.exp 3 (.primeCut 73 .leaf .leaf) .leaf) .leaf))) (.exp 1 .leaf (.primeCut 75 .leaf (.exp 0 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 76 .leaf .leaf)))))))))) .leaf) .leaf)) .leaf)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_67 : checked (initial 7 67) cert7_67 = true := by
  decide +kernel

private def cert7_71 : Tree := (.exp 0 .leaf (.exp 1 .leaf (.primeCut 144 (.exp 0 .leaf (.primeCut 96 (.primeCut 82 (.exp 1 .leaf (.primeCut 76 (.exp 0 .leaf (.primeCut 73 (.exp 1 .leaf (.exp 0 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 72 .leaf .leaf))))) .leaf)) .leaf)) .leaf) .leaf)) .leaf)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row7_71 : checked (initial 7 71) cert7_71 = true := by
  decide +kernel

private def cert11_13 : Tree := (.primeCut 28 (.exp 0 (.primeCut 18 (.primeCut 15 .leaf (.exp 1 (.primeCut 16 .leaf (.exp 2 .leaf (.exp 3 (.primeCut 17 .leaf .leaf) .leaf))) (.primeCut 16 .leaf (.exp 2 (.exp 3 (.primeCut 17 .leaf .leaf) .leaf) .leaf)))) (.primeCut 22 (.exp 1 .leaf (.primeCut 20 (.exp 2 (.exp 3 .leaf (.primeCut 19 (.exp 1 .leaf .leaf) .leaf)) (.exp 3 (.primeCut 19 .leaf .leaf) .leaf)) (.exp 2 .leaf (.exp 3 .leaf (.primeCut 21 .leaf .leaf))))) .leaf)) .leaf) (.exp 0 .leaf (.primeCut 58 (.primeCut 38 (.primeCut 32 .leaf (.exp 1 (.exp 0 (.exp 2 (.primeCut 35 (.primeCut 33 .leaf (.exp 3 .leaf (.primeCut 34 .leaf .leaf))) .leaf) .leaf) .leaf) .leaf)) (.primeCut 46 (.exp 1 (.exp 0 (.exp 2 .leaf (.primeCut 42 (.primeCut 40 .leaf (.exp 3 (.primeCut 41 .leaf .leaf) .leaf)) (.primeCut 44 (.exp 3 .leaf (.primeCut 43 (.exp 2 .leaf .leaf) .leaf)) .leaf))) (.exp 2 (.primeCut 42 .leaf (.exp 0 (.primeCut 44 (.exp 3 (.primeCut 43 .leaf .leaf) .leaf) .leaf) (.primeCut 44 .leaf (.exp 3 (.primeCut 45 .leaf .leaf) .leaf)))) .leaf)) (.exp 0 (.exp 2 (.primeCut 42 .leaf (.primeCut 44 .leaf (.exp 1 (.exp 3 (.primeCut 45 .leaf .leaf) .leaf) .leaf))) .leaf) .leaf)) (.exp 1 (.exp 0 .leaf (.exp 2 (.primeCut 51 (.primeCut 48 (.exp 0 .leaf (.exp 3 .leaf (.primeCut 47 (.exp 0 .leaf .leaf) .leaf))) .leaf) .leaf) (.primeCut 51 .leaf (.primeCut 54 .leaf (.exp 0 (.primeCut 56 .leaf (.exp 2 (.exp 3 (.primeCut 57 .leaf .leaf) .leaf) .leaf)) .leaf))))) (.exp 0 (.exp 2 (.primeCut 51 (.primeCut 48 (.exp 1 .leaf (.exp 3 (.primeCut 47 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)))) (.primeCut 118 (.primeCut 78 (.exp 1 (.exp 0 .leaf (.exp 2 .leaf (.primeCut 67 (.primeCut 62 (.exp 0 (.primeCut 60 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 59 .leaf .leaf))) .leaf) (.primeCut 60 .leaf (.exp 2 (.exp 0 (.exp 3 (.primeCut 61 .leaf .leaf) .leaf) .leaf) .leaf))) (.exp 0 .leaf (.primeCut 64 (.exp 2 (.exp 0 .leaf (.exp 3 (.primeCut 63 .leaf .leaf) (.primeCut 63 .leaf .leaf))) (.exp 0 (.exp 3 (.primeCut 63 .leaf .leaf) .leaf) .leaf)) (.primeCut 65 .leaf (.exp 2 .leaf (.exp 0 .leaf (.exp 3 .leaf (.primeCut 66 .leaf .leaf)))))))) .leaf))) (.exp 0 (.exp 2 .leaf (.primeCut 67 (.primeCut 62 (.primeCut 60 .leaf (.exp 1 (.exp 2 (.exp 3 (.primeCut 61 .leaf .leaf) .leaf) .leaf) .leaf)) (.primeCut 64 (.exp 1 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 63 .leaf .leaf))) (.exp 2 (.exp 3 (.primeCut 63 .leaf .leaf) .leaf) .leaf)) (.exp 1 .leaf (.primeCut 65 .leaf (.exp 2 .leaf (.exp 3 (.primeCut 66 .leaf .leaf) (.primeCut 66 .leaf (.exp 1 .leaf (.exp 2 (.exp 1 .leaf (.exp 3 .leaf .leaf)) .leaf))))))))) .leaf)) (.exp 2 (.primeCut 67 (.primeCut 62 .leaf (.exp 0 (.primeCut 64 .leaf (.exp 1 (.primeCut 65 .leaf (.exp 3 .leaf (.primeCut 66 .leaf .leaf))) .leaf)) .leaf)) (.primeCut 72 (.exp 0 (.primeCut 69 (.exp 1 .leaf (.exp 3 (.primeCut 68 .leaf .leaf) .leaf)) .leaf) (.primeCut 69 .leaf (.exp 1 (.primeCut 70 .leaf (.exp 0 (.exp 3 (.primeCut 71 .leaf .leaf) .leaf) .leaf)) .leaf))) (.exp 0 .leaf (.primeCut 75 (.exp 1 (.primeCut 73 (.exp 0 .leaf (.exp 3 .leaf .leaf)) .leaf) (.primeCut 73 .leaf (.exp 0 (.exp 3 (.primeCut 74 .leaf .leaf) .leaf) .leaf))) (.exp 1 .leaf (.primeCut 76 .leaf (.exp 0 .leaf (.exp 3 (.primeCut 77 .leaf .leaf) (.primeCut 77 .leaf .leaf))))))))) .leaf))) (.exp 1 .leaf (.exp 0 .leaf (.exp 2 .leaf (.primeCut 94 .leaf (.primeCut 105 (.exp 0 (.primeCut 99 .leaf (.exp 1 (.primeCut 102 (.exp 2 (.primeCut 100 .leaf (.exp 3 (.primeCut 101 .leaf .leaf) .leaf)) .leaf) (.exp 2 .leaf .leaf)) .leaf)) .leaf) (.exp 0 (.primeCut 111 (.exp 1 (.exp 2 .leaf (.primeCut 108 (.primeCut 106 .leaf (.exp 3 .leaf (.primeCut 107 .leaf .leaf))) .leaf)) (.exp 2 (.primeCut 108 .leaf (.primeCut 109 .leaf (.exp 3 (.primeCut 110 .leaf .leaf) (.primeCut 110 .leaf .leaf)))) .leaf)) (.exp 1 .leaf (.primeCut 114 (.exp 2 .leaf .leaf) (.exp 2 .leaf (.primeCut 116 (.exp 3 (.primeCut 115 .leaf .leaf) (.primeCut 115 .leaf .leaf)) (.exp 3 .leaf (.primeCut 117 .leaf .leaf))))))) (.primeCut 111 .leaf (.exp 1 (.primeCut 114 .leaf (.exp 2 (.exp 0 (.primeCut 116 .leaf (.exp 3 (.primeCut 117 .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf))))))))) (.primeCut 238 (.exp 1 .leaf (.exp 0 .leaf (.exp 2 .leaf (.primeCut 158 (.primeCut 135 (.exp 0 .leaf (.primeCut 126 (.exp 1 (.primeCut 122 (.exp 2 (.exp 0 .leaf (.primeCut 120 .leaf (.exp 3 (.primeCut 121 .leaf .leaf) (.primeCut 121 .leaf .leaf)))) .leaf) (.exp 2 .leaf (.exp 0 (.primeCut 124 (.exp 3 (.primeCut 123 .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) (.exp 1 (.primeCut 130 (.exp 2 .leaf (.exp 0 .leaf (.primeCut 128 (.exp 0 (.exp 3 (.primeCut 127 .leaf .leaf) .leaf) .leaf) (.exp 0 .leaf (.exp 3 (.primeCut 129 .leaf .leaf) (.primeCut 129 .leaf .leaf)))))) .leaf) (.primeCut 130 (.exp 2 (.exp 0 (.primeCut 128 (.exp 1 (.exp 3 (.primeCut 127 .leaf .leaf) .leaf) .leaf) (.exp 1 .leaf (.exp 3 .leaf (.primeCut 129 .leaf .leaf)))) .leaf) .leaf) (.exp 2 (.exp 0 .leaf (.primeCut 132 (.exp 1 (.exp 0 (.exp 3 (.primeCut 131 .leaf .leaf) .leaf) .leaf) .leaf) (.primeCut 133 .leaf (.exp 1 .leaf (.exp 0 (.exp 3 .leaf (.primeCut 134 .leaf .leaf)) (.exp 3 (.primeCut 134 .leaf .leaf) (.primeCut 134 .leaf .leaf))))))) (.exp 0 (.primeCut 132 .leaf (.primeCut 133 .leaf (.exp 1 (.exp 3 (.primeCut 134 .leaf .leaf) .leaf) .leaf))) .leaf)))))) (.exp 0 .leaf (.primeCut 146 (.exp 1 .leaf (.primeCut 140 (.exp 2 .leaf (.exp 0 (.primeCut 137 (.exp 1 (.exp 3 .leaf (.primeCut 136 .leaf .leaf)) (.exp 3 (.primeCut 136 .leaf .leaf) (.primeCut 136 .leaf (.exp 2 (.exp 1 .leaf .leaf) .leaf)))) .leaf) (.primeCut 137 .leaf (.primeCut 138 .leaf (.exp 1 (.exp 0 (.exp 3 (.primeCut 139 .leaf .leaf) .leaf) .leaf) .leaf))))) (.exp 2 .leaf (.exp 0 .leaf (.primeCut 143 (.primeCut 141 .leaf (.exp 1 (.exp 0 .leaf (.exp 3 .leaf (.primeCut 142 .leaf .leaf))) (.exp 0 (.exp 3 .leaf (.primeCut 142 .leaf .leaf)) (.exp 3 (.primeCut 142 .leaf .leaf) (.primeCut 142 .leaf .leaf))))) (.primeCut 144 .leaf .leaf)))))) .leaf))) .leaf)))) .leaf)))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row11_13 : checked (initial 11 13) cert11_13 = true := by
  decide +kernel

private def cert11_17 : Tree := (.primeCut 36 (.exp 0 .leaf (.primeCut 24 (.primeCut 20 .leaf (.exp 1 (.exp 0 (.primeCut 22 (.exp 2 (.exp 3 (.primeCut 21 .leaf .leaf) .leaf) .leaf) (.exp 2 .leaf (.exp 3 .leaf (.primeCut 23 .leaf .leaf)))) .leaf) .leaf)) (.primeCut 29 (.exp 1 (.exp 0 .leaf (.primeCut 26 (.exp 2 (.exp 0 (.exp 3 .leaf (.primeCut 25 .leaf .leaf)) (.exp 3 (.primeCut 25 .leaf .leaf) .leaf)) .leaf) (.exp 2 .leaf (.primeCut 27 .leaf (.exp 0 (.exp 3 .leaf (.primeCut 28 .leaf .leaf)) (.exp 3 (.primeCut 28 .leaf .leaf) (.primeCut 28 .leaf (.exp 0 (.exp 2 .leaf .leaf) .leaf)))))))) (.exp 0 (.primeCut 26 (.exp 2 (.exp 3 (.primeCut 25 .leaf .leaf) .leaf) .leaf) (.exp 2 .leaf (.primeCut 27 .leaf (.exp 3 (.primeCut 28 .leaf .leaf) (.primeCut 28 .leaf (.exp 1 .leaf .leaf)))))) .leaf)) (.exp 1 .leaf (.exp 0 .leaf (.primeCut 32 (.exp 2 (.primeCut 30 .leaf (.exp 0 (.exp 3 (.primeCut 31 (.exp 1 .leaf .leaf) .leaf) (.primeCut 31 .leaf .leaf)) (.exp 3 (.primeCut 31 .leaf .leaf) .leaf))) .leaf) (.exp 2 (.primeCut 34 (.exp 0 .leaf (.exp 3 (.primeCut 33 .leaf .leaf) (.primeCut 33 .leaf .leaf))) .leaf) (.primeCut 34 .leaf (.exp 0 (.exp 3 (.primeCut 35 .leaf .leaf) (.primeCut 35 .leaf .leaf)) (.exp 3 (.primeCut 35 .leaf .leaf) .leaf)))))))))) (.exp 0 .leaf (.primeCut 74 (.primeCut 49 (.exp 1 .leaf (.exp 0 .leaf (.primeCut 42 (.exp 2 .leaf (.primeCut 39 (.exp 0 .leaf (.primeCut 37 (.exp 1 (.exp 3 .leaf (.exp 0 .leaf (.exp 2 (.exp 0 .leaf .leaf) .leaf))) (.exp 3 (.exp 0 .leaf (.exp 2 (.exp 1 (.exp 0 .leaf (.exp 0 .leaf .leaf)) .leaf) .leaf)) .leaf)) (.exp 1 .leaf (.exp 3 .leaf (.primeCut 38 .leaf .leaf))))) .leaf)) .leaf))) .leaf) .leaf)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row11_17 : checked (initial 11 17) cert11_17 = true := by
  decide +kernel

private def cert11_19 : Tree := (.primeCut 40 (.exp 0 .leaf (.primeCut 26 (.primeCut 22 (.exp 1 (.exp 0 (.primeCut 20 .leaf .leaf) (.primeCut 20 .leaf (.exp 2 (.exp 3 (.primeCut 21 .leaf .leaf) .leaf) .leaf))) (.exp 0 (.primeCut 20 .leaf (.exp 2 (.exp 3 (.primeCut 21 .leaf .leaf) .leaf) .leaf)) .leaf)) (.exp 1 (.exp 0 .leaf (.primeCut 24 (.exp 2 (.exp 3 .leaf (.primeCut 23 (.exp 0 .leaf .leaf) .leaf)) (.exp 3 (.primeCut 23 (.exp 0 .leaf .leaf) .leaf) (.primeCut 23 .leaf .leaf))) .leaf)) (.exp 0 (.primeCut 24 (.exp 2 (.exp 3 .leaf (.primeCut 23 (.exp 1 .leaf .leaf) .leaf)) (.exp 3 (.primeCut 23 .leaf .leaf) .leaf)) .leaf) (.primeCut 24 .leaf (.exp 2 (.exp 0 (.exp 3 (.primeCut 25 .leaf .leaf) .leaf) .leaf) .leaf))))) (.primeCut 32 (.exp 1 .leaf (.exp 0 .leaf (.primeCut 29 (.exp 2 (.primeCut 27 .leaf (.exp 0 .leaf (.exp 3 .leaf (.primeCut 28 .leaf .leaf)))) (.primeCut 27 .leaf (.exp 0 (.exp 3 (.primeCut 28 .leaf .leaf) (.primeCut 28 .leaf (.exp 1 .leaf .leaf))) (.exp 3 (.primeCut 28 .leaf (.exp 1 (.exp 0 .leaf (.exp 2 (.exp 0 .leaf .leaf) .leaf)) .leaf)) .leaf)))) (.exp 2 .leaf (.primeCut 30 .leaf .leaf))))) .leaf))) .leaf)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row11_19 : checked (initial 11 19) cert11_19 = true := by
  decide +kernel

private def cert11_23 : Tree := (.primeCut 48 (.exp 0 .leaf (.primeCut 32 (.primeCut 27 (.exp 1 .leaf (.exp 0 .leaf (.primeCut 25 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 24 .leaf .leaf))) .leaf))) .leaf) .leaf)) .leaf)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row11_23 : checked (initial 11 23) cert11_23 = true := by
  decide +kernel

private def cert13_17 : Tree := (.primeCut 36 (.exp 0 .leaf (.primeCut 24 (.primeCut 20 (.exp 0 (.exp 1 (.primeCut 18 .leaf .leaf) (.primeCut 18 .leaf (.exp 2 (.exp 3 .leaf (.primeCut 19 .leaf .leaf)) (.exp 3 (.primeCut 19 .leaf .leaf) .leaf)))) (.exp 1 (.primeCut 18 .leaf (.exp 2 (.exp 3 (.primeCut 19 (.exp 0 .leaf (.exp 0 .leaf .leaf)) .leaf) (.primeCut 19 .leaf .leaf)) (.exp 3 (.primeCut 19 .leaf .leaf) .leaf))) .leaf)) (.exp 0 .leaf (.primeCut 22 (.exp 1 (.exp 2 .leaf (.exp 3 .leaf (.primeCut 21 .leaf .leaf))) (.exp 2 (.exp 3 (.primeCut 21 .leaf .leaf) (.primeCut 21 .leaf .leaf)) .leaf)) (.exp 1 .leaf (.exp 2 .leaf (.exp 3 (.primeCut 23 (.exp 0 .leaf (.exp 1 (.exp 0 (.exp 2 .leaf .leaf) .leaf) .leaf)) .leaf) (.primeCut 23 .leaf .leaf))))))) .leaf)) .leaf)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row13_17 : checked (initial 13 17) cert13_17 = true := by
  decide +kernel

private def cert13_19 : Tree := (.primeCut 40 (.exp 0 .leaf (.primeCut 26 (.primeCut 22 (.exp 0 .leaf (.exp 1 .leaf (.primeCut 20 .leaf (.exp 2 .leaf (.exp 3 .leaf (.primeCut 21 .leaf .leaf)))))) .leaf) .leaf)) .leaf)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem row13_19 : checked (initial 13 19) cert13_19 = true := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem covered_family {q r : ℕ} (rp : r.Prime)
    (pair : (q=7 ∧ 7 < r ∧ r < 73) ∨ (q=11 ∧ 11 < r ∧ r < 29) ∨ (q=13 ∧ 13 < r ∧ r < 23)) :
    ∃ t, checked (initial q r) t = true := by
  rcases pair with ⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩
  · have allowed : r=11 ∨ r=13 ∨ r=17 ∨ r=19 ∨ r=23 ∨ r=29 ∨ r=31 ∨ r=37 ∨ r=41 ∨ r=43 ∨ r=47 ∨ r=53 ∨ r=59 ∨ r=61 ∨ r=67 ∨ r=71 := by
      interval_cases r <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime _) rp)
    rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,row7_11⟩
    · exact ⟨_,row7_13⟩
    · exact ⟨_,row7_17⟩
    · exact ⟨_,row7_19⟩
    · exact ⟨_,row7_23⟩
    · exact ⟨_,row7_29⟩
    · exact ⟨_,row7_31⟩
    · exact ⟨_,row7_37⟩
    · exact ⟨_,row7_41⟩
    · exact ⟨_,row7_43⟩
    · exact ⟨_,row7_47⟩
    · exact ⟨_,row7_53⟩
    · exact ⟨_,row7_59⟩
    · exact ⟨_,row7_61⟩
    · exact ⟨_,row7_67⟩
    · exact ⟨_,row7_71⟩
  · have allowed : r=13 ∨ r=17 ∨ r=19 ∨ r=23 := by
      interval_cases r <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime _) rp)
    rcases allowed with rfl|rfl|rfl|rfl
    · exact ⟨_,row11_13⟩
    · exact ⟨_,row11_17⟩
    · exact ⟨_,row11_19⟩
    · exact ⟨_,row11_23⟩
  · have allowed : r=17 ∨ r=19 := by
      interval_cases r <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime _) rp)
    rcases allowed with rfl|rfl
    · exact ⟨_,row13_17⟩
    · exact ⟨_,row13_19⟩

theorem no_four {p q r s a b c d : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (lo : 5 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    2*ArithmeticFunction.sigma 1 (p^a*q^b*r^c*s^d)+1 ≠ 3*(p^a*q^b*r^c*s^d) := by
  intro eqn
  have sc := four_score pp qp rp sp pq qr rs a b c d eqn
  obtain ⟨rfl,family⟩ := support_family pp qp rp sp lo pq qr rs ha hb hc hd sc
  obtain ⟨t,ok⟩ := covered_family rp family
  apply checked_sound t (box := initial q r) ?_ ?_ ?_ ok sc
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simp [initial] <;> omega
  · intro i; fin_cases i <;> simp_all [initial,Axis.Contains] <;> omega


end GrahamFour

theorem OMA.solution : OMA.R_oeis_a376478_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p q r s a b c d pp qp rp sp lo pq qr rs ha hb hc hd
  exact GrahamFour.no_four pp qp rp sp lo pq qr rs ha hb hc hd
