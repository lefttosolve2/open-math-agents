import OMAReductions.R_oeis_a391791_R3
import Mathlib

/-! Adaptive central openings and a distance bound for any two openings on either parity. Credit: @thesky1231, with OpenAI Codex assistance. The fixed-target greedy observation is due to earlier contributors on the A391791 board. -/


open Finset OMA.S_oeis_a391791
namespace BasketEnvelope

/-- Scaled expected winning purse when every remaining coin has face value t. -/
def flat (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,x,y => max x y
  | k+1,x,y => flat t k (x+t) y + flat t k x (y+t)

private theorem flat_mono (t k : ℕ) {x x' y y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') :
    flat t k x y ≤ flat t k x' y' := by
  induction k generalizing x x' y y' with
  | zero => exact max_le_max hx hy
  | succ k ih => exact Nat.add_le_add (ih (by omega) hy) (ih hx (by omega))

private theorem flat_shift (t k x y d : ℕ) :
    flat t k (x+d) (y+d) = flat t k x y + 2^k*d := by
  induction k generalizing x y with
  | zero => simp [flat, max_add_add_right]
  | succ k ih =>
    simp only [flat]
    rw [show x+d+t = (x+t)+d by omega, show y+d+t = (y+t)+d by omega, ih, ih, pow_succ]
    ring

/-- Charge only the part of each coin above the chosen threshold. The rest of
the game can be bounded by fair tosses of identical coins. -/
theorem threshold_bound (t k : ℕ) (S : Finset ℕ) (x y : ℕ) :
    U k S x y ≤ 2^k*(∑ c ∈ S, (c-t)) + flat t k x y := by
  induction k generalizing S x y with
  | zero => simp [U,flat]
  | succ k ih =>
    rw [U,flat]
    have part (c : ℕ) (hc : c ∈ S) :
        (∑ a ∈ S.erase c, (a-t)) + (c-t) = ∑ a ∈ S, (a-t) := by
      exact sum_erase_add _ _ hc
    have left (c : ℕ) (hc : c ∈ S) :
        U k (S.erase c) (x+c) y ≤ 2^k*(∑ a ∈ S, (a-t)) + flat t k (x+t) y := by
      have h := flat_mono t k (x:=x+c) (x':=(x+t)+(c-t)) (y:=y) (y':=y+(c-t)) (by omega) (by omega)
      rw [flat_shift] at h
      have e := congrArg ((2^k)*·) (part c hc)
      simp only [Nat.mul_add] at e
      have hh := ih (S.erase c) (x+c) y
      omega
    have right (c : ℕ) (hc : c ∈ S) :
        U k (S.erase c) x (y+c) ≤ 2^k*(∑ a ∈ S, (a-t)) + flat t k x (y+t) := by
      have h := flat_mono t k (x:=x) (x':=x+(c-t)) (y:=y+c) (y':=(y+t)+(c-t)) (by omega) (by omega)
      rw [flat_shift] at h
      have e := congrArg ((2^k)*·) (part c hc)
      simp only [Nat.mul_add] at e
      have hh := ih (S.erase c) x (y+c)
      omega
    have h := Nat.add_le_add (Finset.sup_le left) (Finset.sup_le right)
    rw [pow_succ]
    nlinarith only [h]

/-- Explicit evaluation of the equal-coin game by counting the tosses to the first basket. -/
theorem flat_binomial (t k x y : ℕ) : flat t k x y =
    ∑ j ∈ range (k+1), k.choose j * max (x+j*t) (y+(k-j)*t) := by
  induction k generalizing x y with
  | zero => simp [flat]
  | succ k ih =>
    rw [flat, ih, ih]
    let f (j : ℕ) := max (x+j*t) (y+(k+1-j)*t)
    have hleft : ∑ j ∈ range (k+1), k.choose j * max (x+t+j*t) (y+(k-j)*t) =
        ∑ j ∈ range (k+1), k.choose j * f (j+1) := by
      apply sum_congr rfl
      intro j hj
      dsimp [f]
      rw [show k+1-(j+1)=k-j by omega]
      rw [Nat.add_mul]
      congr 2 <;> omega
    have hright : ∑ j ∈ range (k+1), k.choose j * max (x+j*t) (y+t+(k-j)*t) =
        ∑ j ∈ range (k+1), k.choose j * f j := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      dsimp [f]
      rw [show k+1-j = (k-j)+1 by omega, Nat.add_mul]
      congr 2 <;> omega
    rw [hleft,hright]
    change _ = ∑ j ∈ range (k+1+1), (k+1).choose j * f j
    rw [sum_range_succ' (fun j => (k+1).choose j * f j) (k+1)]
    simp only [Nat.choose_succ_succ, Nat.add_mul, sum_add_distrib, Nat.choose_zero_right, one_mul]
    rw [sum_range_succ' (fun j => k.choose j * f j) k, sum_range_succ (fun j => k.choose (j+1) * f (j+1)) k]
    simp [Nat.add_assoc]

/-- A bound on the exact score of every possible first coin in the original game. -/
theorem opening_bound (n c t : ℕ) :
    U (n-1) ((Icc 1 n).erase c) c 0 ≤
      2^(n-1)*(∑ a ∈ (Icc 1 n).erase c, (a-t)) +
      ∑ j ∈ range ((n-1)+1), (n-1).choose j * max (c+j*t) ((n-1-j)*t) := by
  simpa only [flat_binomial,zero_add] using threshold_bound t (n-1) ((Icc 1 n).erase c) c 0

end BasketEnvelope


open Finset OMA.S_oeis_a391791
namespace BasketGuarantee

/-- Sum a function of the number of left choices over all k fair binary outcomes. -/
def paths : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | k+1, f => paths k (fun i => f (i+1)) + paths k f

private theorem congr_paths (k : ℕ) {f g : ℕ → ℕ} (h : ∀ i, i ≤ k → f i = g i) :
    paths k f = paths k g := by
  induction k generalizing f g with
  | zero => exact h 0 (by omega)
  | succ k ih =>
    simp only [paths]
    rw [ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) (fun i hi => h _ (by omega)),
      ih (f:=f) (g:=g) (fun i hi => h _ (by omega))]

private theorem plus_paths (k a : ℕ) (f : ℕ → ℕ) :
    paths k (fun i => a+f i) = 2^k*a + paths k f := by
  induction k generalizing f with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths, ih (fun i => f (i+1)), ih, paths, pow_succ]
    ring

private theorem swap_baskets (k : ℕ) (S : Finset ℕ) (x y : ℕ) : U k S x y = U k S y x := by
  induction k generalizing S x y with
  | zero => exact max_comm _ _
  | succ k ih =>
    simp only [U]
    rw [Nat.add_comm]
    congr 1 <;> apply Finset.sup_congr rfl <;> intro c _ <;> exact ih _ _ _

/-- On each toss to the target use the first coin still available in a fixed
priority list, and on each other toss use the last one. -/
theorem target (k : ℕ) (l : List ℕ) (hl : l.length = k) (hn : l.Nodup) (x y : ℕ) :
    2^k*x + paths k (fun j => (l.take j).sum) ≤ U k l.toFinset x y := by
  induction k generalizing l x y with
  | zero =>
    have e : l=[] := List.length_eq_zero_iff.mp hl
    simp [e,U,paths]
  | succ k ih =>
    obtain ⟨a,s,rfl⟩ := List.exists_cons_of_ne_nil (show l≠[] by intro e; simp [e] at hl)
    let L := a::s
    let b := L.getLast (by simp [L])
    have he : L.dropLast ++ [b] = L := List.dropLast_append_getLast _
    have hdl : L.dropLast.length = k := by simp [L] at hl ⊢; omega
    have hsl : s.length = k := by simpa using hl
    have hnd : (L.dropLast ++ [b]).Nodup := he.symm ▸ hn
    have hd := (List.nodup_append.mp hnd).1
    have hb : b ∉ L.dropLast := by
      have diff : ∀ i ∈ L.dropLast, i ≠ b := by simpa using (List.nodup_append.mp hnd).2.2
      exact fun h => diff b h rfl
    have hset : L.toFinset = insert b L.dropLast.toFinset := by
      calc
        _ = (L.dropLast ++ [b]).toFinset := congrArg List.toFinset he.symm
        _ = _ := by simp
    have erase_b : L.toFinset.erase b = L.dropLast.toFinset := by
      rw [hset, Finset.erase_insert (by simpa using hb)]
    have erase_a : L.toFinset.erase a = s.toFinset := by
      simp [L, Finset.erase_insert (show a ∉ s.toFinset by simpa using (List.nodup_cons.mp hn).1)]
    have am : a ∈ L.toFinset := by simp [L]
    have bm : b ∈ L.toFinset := by simp [hset]
    have left := ih s hsl (List.nodup_cons.mp hn).2 (x+a) y
    have right := ih L.dropLast hdl hd x (y+b)
    rw [← erase_a] at left
    rw [← erase_b] at right
    have hleft := left.trans (Finset.le_sup (f:=fun c => U k (L.toFinset.erase c) (x+c) y) am)
    have hright := right.trans (Finset.le_sup (f:=fun c => U k (L.toFinset.erase c) x (y+c)) bm)
    have t1 : paths k (fun i => ((a::s).take (i+1)).sum) = 2^k*a + paths k (fun i => (s.take i).sum) := by
      simpa using plus_paths k a (fun i => (s.take i).sum)
    have t2 : paths k (fun i => (L.take i).sum) = paths k (fun i => (L.dropLast.take i).sum) := by
      apply congr_paths
      intro i hi
      rw [List.dropLast_eq_take, List.take_take]
      have hk : L.length-1 = k := by simp [L,hsl]
      rw [hk,Nat.min_eq_left hi]
    change 2^(k+1)*x + (paths k (fun i => ((a::s).take (i+1)).sum) + paths k (fun i => (L.take i).sum)) ≤ _
    rw [t1,t2,U,pow_succ]
    change _ ≤ L.toFinset.sup _ + L.toFinset.sup _
    nlinarith only [hleft,hright]

theorem better_basket (l : List ℕ) (hn : l.Nodup) (x y : ℕ) :
    2^l.length*max x y + paths l.length (fun j => (l.take j).sum) ≤ U l.length l.toFinset x y := by
  rcases le_total y x with h|h
  · rw [max_eq_left h]; exact target _ l rfl hn x y
  · rw [max_eq_right h,swap_baskets]; exact target _ l rfl hn y x

/-- Spend the observation coins in their given order, then target the richer basket. -/
def twoStage (outer : List ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], x, y => 2^outer.length*max x y + paths outer.length (fun j => (outer.take j).sum)
  | c::cs, x, y => twoStage outer cs (x+c) y + twoStage outer cs x (y+c)

theorem twoStage_le (outer observations : List ℕ) (hn : (observations++outer).Nodup) (x y : ℕ) :
    twoStage outer observations x y ≤ U (observations++outer).length (observations++outer).toFinset x y := by
  induction observations generalizing x y with
  | nil => simpa [twoStage] using better_basket outer (by simpa using hn) x y
  | cons c cs ih =>
    let T := cs ++ outer
    change (c::T).Nodup at hn
    obtain ⟨hc, hT⟩ := List.nodup_cons.mp hn
    have ha : c ∈ (c::T).toFinset := by simp
    have he : (c::T).toFinset.erase c = T.toFinset := by
      rw [List.toFinset_cons,Finset.erase_insert (by simpa using hc)]
    have l := Finset.le_sup (f:=fun a => U T.length ((c::T).toFinset.erase a) (x+a) y) ha
    have r := Finset.le_sup (f:=fun a => U T.length ((c::T).toFinset.erase a) x (y+a)) ha
    rw [he] at l r
    exact Nat.add_le_add ((ih hT (x+c) y).trans l) ((ih hT x (y+c)).trans r)

/-- Lower bound for exactly the conditional opening payoff in the OEIS statement. -/
theorem for_opening (n c : ℕ) (outer observations : List ℕ) (hn : (observations++outer).Nodup)
    (hs : (observations++outer).toFinset = (Icc 1 n).erase c) (hk : (observations++outer).length = n-1) :
    twoStage outer observations c 0 ≤ U (n-1) ((Icc 1 n).erase c) c 0 := by
  rw [←hs, ←hk]
  exact twoStage_le outer observations hn c 0

end BasketGuarantee


open BasketGuarantee
namespace BasketCredit

/-- The purse selected using only the number of observed tosses to basket one. -/
def credit (chooseLeft : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], j, x, y => if chooseLeft j then x else y
  | c::cs, j, x, y => credit chooseLeft cs (j+1) (x+c) y + credit chooseLeft cs j x (y+c)

def votes (f : ℕ → Bool) (k j : ℕ) : ℕ := paths k (fun i => if f (j+i) then 1 else 0)

private theorem votes_step (f : ℕ → Bool) (k j : ℕ) :
    votes f (k+1) j = votes f k (j+1) + votes f k j := by
  simp [votes,paths,Nat.add_left_comm,Nat.add_comm]

/-- Every observed coin has the same expected contribution after the toss counts are fixed. -/
theorem count_credit (f : ℕ → Bool) (cs : List ℕ) (c j x y : ℕ) :
    credit f (c::cs) j x y =
      x*votes f (cs.length+1) j + y*votes (fun r => !(f r)) (cs.length+1) j +
        (c::cs).sum * (votes f cs.length (j+1) + votes (fun r => !(f r)) cs.length j) := by
  induction cs generalizing c j x y with
  | nil =>
    simp only [List.sum_cons,List.sum_nil,List.length_nil,zero_add,add_zero,credit]
    rw [votes_step,votes_step]
    simp only [votes,paths,add_zero]
    cases f (j+1) <;> cases f j <;> simp_all <;> omega
  | cons a as ih =>
    change credit f (a::as) (j+1) (x+c) y + credit f (a::as) j x (y+c) = _
    rw [ih, ih]
    simp only [List.length_cons,List.sum_cons]
    simp only [votes_step]
    ring

/-- Two-stage play can always keep the basket selected by a threshold on the observed count. -/
theorem credit_le (f : ℕ → Bool) (outer obs : List ℕ) (j x y : ℕ) :
    2^outer.length * credit f obs j x y +
       2^obs.length * paths outer.length (fun i => (outer.take i).sum) ≤
       twoStage outer obs x y := by
  induction obs generalizing j x y with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, credit,twoStage]
    gcongr
    split <;> simp
  | cons c cs ih =>
    have l := ih (j+1) (x+c) y
    have r := ih j x (y+c)
    simp only [twoStage,credit,List.length_cons,pow_succ,Nat.mul_add]
    nlinarith only [l,r]


private theorem paths_formula (k : ℕ) (f : ℕ → ℕ) :
    paths k f = ∑ j ∈ Finset.range (k+1), k.choose j * f j := by
  induction k generalizing f with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths,ih,ih,Finset.sum_range_succ' (fun j => (k+1).choose j * f j) (k+1)]
    simp only [Nat.choose_succ_succ, Nat.add_mul, Finset.sum_add_distrib, Nat.choose_zero_right, one_mul]
    rw [Finset.sum_range_succ' (fun j => k.choose j * f j) k,
      Finset.sum_range_succ (fun j => k.choose (j+1) * f (j+1)) k]
    simp [Nat.add_assoc]

private theorem threshold_votes (k h : ℕ) (hh : h ≤ k) :
    votes (fun i => decide (h+1 ≤ i)) k 1 + votes (fun i => !decide (h+1 ≤ i)) k 0 =
       2^k + k.choose h := by
  simp only [votes,paths_formula,zero_add,decide_eq_true_eq,Bool.not_eq_true']
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range (k+1), (k.choose j + (if j = h then k.choose j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j h with hl | he | hg
      · simp [show ¬h+1≤1+j by omega, show ¬h+1≤j by omega, ne_of_lt hl]
      · subst j; simp [Nat.add_comm]
      · simp [show h+1≤1+j by omega,show h+1≤j by omega,ne_of_gt hg]
    _ = _ := by
      rw [Finset.sum_add_distrib,Nat.sum_range_choose]
      simp [Finset.mem_range,show h<k+1 by omega]

private theorem symmetric (outer obs : List ℕ) (x y : ℕ) :
    twoStage outer obs x y = twoStage outer obs y x := by
  induction obs generalizing x y with
  | nil => simp [twoStage,max_comm]
  | cons c cs ih =>
    rw [twoStage,twoStage,ih (x+c) y,ih x (y+c),Nat.add_comm]

open Finset OMA.S_oeis_a391791
/-- Exact binomial lower bound for the original conditional opening payoff.
The first phase uses c followed by obs. The second uses the two ends of outer. -/
theorem explicit_opening (n c h : ℕ) (outer obs : List ℕ) (hh : h ≤ obs.length)
    (hn : (obs++outer).Nodup) (hs : (obs++outer).toFinset = (Icc 1 n).erase c)
    (hk : (obs++outer).length = n-1) :
    2^outer.length * ((c+obs.sum) * (2^obs.length + obs.length.choose h)) +
      2^(obs.length+1) * (∑ j ∈ range (outer.length+1), outer.length.choose j * (outer.take j).sum) ≤
      2 * U (n-1) ((Icc 1 n).erase c) c 0 := by
  let f := fun i => decide (h+1 ≤ i)
  have cr := credit_le f outer (c::obs) 0 0 0
  rw [count_credit] at cr
  simp only [zero_mul,zero_add,List.sum_cons,List.length_cons, Nat.zero_add, twoStage] at cr
  rw [show votes f obs.length 1 + votes (fun i => !(f i)) obs.length 0 =
       2^obs.length + obs.length.choose h from threshold_votes _ _ hh,
       symmetric outer obs 0 c, paths_formula] at cr
  have cert := for_opening n c outer obs hn hs hk
  omega

end BasketCredit


namespace BasketPolicy

/-- Probability of an equal split in 2s independent fair turns. -/
def tie (s : ℕ) : ℚ := s.centralBinom / (4 : ℚ)^s

private theorem tie_step (s : ℕ) :
    (2*(s:ℚ)+2)*tie (s+1) = (2*s+1)*tie s := by
  have hc : ((s:ℚ)+1) * ((s+1).centralBinom : ℚ) =
      2*(2*(s:ℚ)+1)*(s.centralBinom:ℚ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ s
  unfold tie
  rw [pow_succ]
  field_simp
  linear_combination 2 * hc

theorem tie_upper (s : ℕ) : (2*(s:ℚ)+1)*(tie s)^2 ≤ 1 := by
  induction s with
  | zero => norm_num [tie, Nat.centralBinom]
  | succ s ih =>
    have e := congrArg (fun x:ℚ => x^2) (tie_step s)
    push_cast
    have h := mul_le_mul_of_nonneg_right ih (show 0≤(2*(s:ℚ)+1)*(2*s+3) by positivity)
    apply (le_of_mul_le_mul_left (a:=(2*(s:ℚ)+2)^2) · (by positivity))
    nlinarith [congrArg (fun x:ℚ => (2*s+3)*x) e]

theorem tie_lower (s : ℕ) (hs : 1 ≤ s) : 1 ≤ 4*(s:ℚ)*(tie s)^2 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases s with _ | k
    · norm_num [tie, Nat.centralBinom, Nat.choose]
    · have hprev := ih (by omega)
      let a : ℚ := k+1
      have ha : 0 < a := by dsimp [a]; positivity
      have h := tie_step (k+1)
      change (2*((k+1:ℕ):ℚ)+2)*tie (k+1+1) = _ at h
      push_cast at h hprev ⊢
      change (2*a+2)*tie (k+1+1) = (2*a+1)*tie (k+1) at h
      change 1 ≤ 4*a*tie (k+1)^2 at hprev
      change 1 ≤ 4*(a+1)*tie (k+1+1)^2
      have e := congrArg (fun x:ℚ => x^2) h
      have hh := mul_le_mul_of_nonneg_right hprev (show 0≤a+1 by positivity)
      apply (le_of_mul_le_mul_left (a:=a+1) · (by positivity))
      nlinarith [sq_nonneg (tie (k+1))]

/-- Mean absolute deviation of a fair Binomial(2s,1/2) from its mean. -/
def dev (s : ℕ) : ℚ := s * tie s

theorem dev_sq_bounds (s : ℕ) (hs : 1 ≤ s) : (s:ℚ) ≤ 4*(dev s)^2 ∧ 2*(dev s)^2 ≤ s := by
  have hp := mul_le_mul_of_nonneg_left (tie_lower s hs) (Nat.cast_nonneg (α:=ℚ) s)
  have hq := mul_le_mul_of_nonneg_left (tie_upper s) (Nat.cast_nonneg (α:=ℚ) s)
  unfold dev
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) s) (sq_nonneg (tie s))]

/-- Excess over committing to a basket before the first turn, for 2s central
coins followed by 2h outer coins. -/
def improvement (s h : ℕ) : ℚ :=
  ((2*(s+h:ℚ)+1)*dev s - 2*s*dev h)/2 - (2*s)*(2*s-1)/8

theorem cubic_family (u : ℕ) (hu : 16 ≤ u) :
    (u:ℚ)^4/4 ≤ improvement (u^2) (2*u^3-u^2) := by
  have hp : 0 < u^2 := pow_pos (by omega) _
  have hub := Nat.mul_le_mul_left (u^2) hu
  have hx : u^2 ≤ 2*u^3 := by nlinarith
  have hstrict : u^2 < 2*u^3 := by nlinarith
  have hh : 1 ≤ 2*u^3-u^2 := by omega
  have hs : 1 ≤ u^2 := hp
  have hw : (16:ℚ) ≤ u := by exact_mod_cast hu
  have lower := (dev_sq_bounds (u^2) hs).1
  have upper := (dev_sq_bounds (2*u^3-u^2) hh).2
  have hd (n : ℕ) : 0 ≤ dev n := by unfold dev tie; positivity
  have low : (u:ℚ)/2 ≤ dev (u^2) := by
    push_cast at lower
    by_contra! h
    nlinarith [mul_self_lt_mul_self (hd (u^2)) h]
  have high : dev (2*u^3-u^2) ≤ (u:ℚ)^2/4 := by
    rw [Nat.cast_sub hx] at upper
    push_cast at upper
    have hfour := mul_nonneg (show 0≤(u:ℚ)-16 by linarith) (show 0≤(u:ℚ)^3 by positivity)
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ (u:ℚ)^2/4) h]
  unfold improvement
  rw [Nat.cast_sub hx]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (show 0≤4*(u:ℚ)^3+1 by positivity),
    mul_nonneg (sub_nonneg.mpr high) (show 0≤(u:ℚ)^2 by positivity)]

end BasketPolicy


open Finset
namespace BasketCount

/-- The downward deviations of a fair row telescope to one central coefficient. -/
theorem short_sum (h r : ℕ) (hh : 0 < h) (hr : r ≤ h) :
    ∑ j ∈ range (r+1), (h-j)*(2*h).choose j = h*(2*h-1).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih (by omega)]
    let m := 2*h-1
    have he : m+1=2*h := by dsimp [m]; omega
    have h1 : (2*h).choose (r+1) = m.choose r+m.choose (r+1) := by rw [←he,Nat.choose_succ_succ]
    have h2 := Nat.add_one_mul_choose_eq m r
    rw [he] at h2
    have h3 : (h-(r+1)+(r+1)) * (2*h).choose (r+1) = h*(2*h).choose (r+1) := by rw [Nat.sub_add_cancel hr]
    change h*m.choose r + (h-(r+1))*(2*h).choose (r+1) = h*m.choose (r+1)
    nlinarith [congrArg (h*·) h1]

theorem deviation (h : ℕ) : 2*(∑ j ∈ range (2*h+1), (h-j)*(2*h).choose j) = h*h.centralBinom := by
  rcases h with _|s
  · simp
  have he : (∑ j ∈ range (2*(s+1)+1), (s+1-j)*(2*(s+1)).choose j) =
      ∑ j ∈ range (s+1+1), (s+1-j)*(2*(s+1)).choose j := by
    symm
    apply sum_subset (Finset.range_mono (by omega))
    intro j hj hn
    have h := mem_range.not.mp hn
    simp [show s+1-j=0 by omega]
  rw [he, short_sum _ _ (by omega) le_rfl, Nat.centralBinom]
  have hp : 2*(s+1)=2*s+1+1 := by omega
  have hq : (2*s+1).choose (s+1) = (2*s+1).choose s := by
    simpa only [show 2*s+1-s=s+1 by omega] using Nat.choose_symm (n:=2*s+1) (k:=s) (by omega)
  rw [hp, Nat.choose_succ_succ, hq]
  simp only [Nat.add_sub_cancel, hq]
  ring

end BasketCount


namespace BasketMean

/-- Expectation as a rational average over fair binary histories. -/
def mean : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | n+1, f => (mean n (fun j => f (j+1)) + mean n f)/2

theorem affine (n : ℕ) (a b : ℚ) : mean n (fun j => a+b*j) = a+b*n/2 := by
  induction n generalizing a with
  | zero => simp [mean]
  | succ n ih =>
    rw [mean]
    have eq : (fun j : ℕ => a+b*((j+1:ℕ):ℚ)) = fun j : ℕ => (a+b)+b*j := by
      funext j; push_cast; ring
    rw [eq,ih,ih]; push_cast; ring

theorem quadratic (n : ℕ) (a b c : ℚ) :
    mean n (fun j => a+b*j+c*(j:ℚ)^2) = a + b*n/2 + c*((n:ℚ)^2+n)/4 := by
  induction n generalizing a b with
  | zero => simp [mean]
  | succ n ih =>
    rw [mean]
    have eq : (fun j : ℕ => a+b*((j+1:ℕ):ℚ)+c*((j+1:ℕ):ℚ)^2) =
        fun j : ℕ => (a+b+c)+(b+2*c)*j+c*(j:ℚ)^2 := by funext j; push_cast; ring
    rw [eq,ih,ih]; push_cast; ring

/-- Unconditional expected purse of a fixed target, using its j largest coins. -/
theorem fixed_purse (n : ℕ) :
    mean n (fun j => (j:ℚ)*(2*n+1-j)/2) = (3*(n:ℚ)^2+n)/8 := by
  have he : (fun j : ℕ => (j:ℚ)*(2*n+1-j)/2) =
      fun j : ℕ => (0:ℚ)+((2*n+1)/2)*j+(-1/2)*(j:ℚ)^2 := by funext j; ring
  rw [he,quadratic]; ring

end BasketMean

open Finset
namespace BasketMean

theorem expand (n : ℕ) (f : ℕ → ℚ) : (2:ℚ)^n * mean n f =
    ∑ j ∈ range (n+1), (n.choose j:ℚ)*f j := by
  induction n generalizing f with
  | zero => simp [mean]
  | succ k ih =>
    rw [mean,pow_succ,show ∀ a b c : ℚ, a*2*((b+c)/2) = a*b+a*c by intros; ring,ih,ih,
      sum_range_succ' (fun j => ((k+1).choose j:ℚ)*f j) (k+1)]
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right,Nat.cast_one,one_mul]
    rw [sum_range_succ' (fun j => (k.choose j:ℚ)*f j) k,
      sum_range_succ (fun j => (k.choose (j+1):ℚ)*f (j+1)) k]
    simp [add_assoc]

theorem const_sub (n : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    mean n (fun j => a-f j) = a-mean n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [mean,mean,ih,ih]; ring

theorem short_mean (h : ℕ) :
    mean (2*h) (fun j => ((h-j:ℕ):ℚ)) = BasketPolicy.dev h/2 := by
  have d : 2*(∑ j ∈ range (2*h+1), (((h-j):ℕ):ℚ)*((2*h).choose j:ℚ)) =
      (h:ℚ)*(h.centralBinom:ℚ) := by exact_mod_cast BasketCount.deviation h
  have e := expand (2*h) (fun j => ((h-j:ℕ):ℚ))
  simp only [mul_comm (((2*h).choose _):ℚ)] at e
  rw [←e] at d
  unfold BasketPolicy.dev BasketPolicy.tie
  rw [pow_mul,show (2:ℚ)^2=4 by norm_num] at d
  field_simp
  linarith

theorem min_mean (h : ℕ) :
    mean (2*h) (fun j => (min j h:ℚ)) = h - BasketPolicy.dev h/2 := by
  have e : (fun j : ℕ => (min j h:ℚ)) = fun j => (h:ℚ)-((h-j:ℕ):ℚ) := by
    funext j; rcases le_total j h with h'|h'
    · rw [min_eq_left (by exact_mod_cast h' : (j:ℚ)≤h),Nat.cast_sub h']; ring
    · rw [min_eq_right (by exact_mod_cast h' : (h:ℚ)≤j),Nat.sub_eq_zero_of_le h']; simp
  rw [e,const_sub,short_mean]

end BasketMean
open Finset

namespace BasketLists

def outer (h k : ℕ) := (List.range (2*h)).map (fun i => (2*h-i) + if i<h then k else 0)
def middle (h k : ℕ) := (List.range k).map (fun i => h+1+i)

@[simp] theorem len_outer (h k : ℕ) : (outer h k).length=2*h := by simp [outer]
@[simp] theorem len_middle (h k : ℕ) : (middle h k).length=k := by simp [middle]
theorem nodup_middle (h k : ℕ) : (middle h k).Nodup := by
  apply List.nodup_range.map
  intro x y e; dsimp at e; omega

theorem nodup_outer (h k : ℕ) : (outer h k).Nodup := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro i hi j hj e
  simp only [List.mem_range] at hi hj
  split at e <;> split at e <;> omega

theorem mem_middle (h k a : ℕ) : a ∈ middle h k ↔ h<a ∧ a≤h+k := by
  simp only [middle,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨ha,hb⟩; exact ⟨a-h-1,by omega,by omega⟩

theorem mem_outer (h k a : ℕ) : a ∈ outer h k ↔ (1≤a ∧ a≤h) ∨ (h+k<a ∧ a≤2*h+k) := by
  simp only [outer,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; split <;> omega
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · refine ⟨2*h-a,by omega,?_⟩; split <;> omega
    · refine ⟨2*h+k-a,by omega,?_⟩; split <;> omega

theorem remaining (h k c : ℕ) (hc : c ∈ middle h k) :
    let rest := (middle h k).erase c ++ outer h k
    rest.Nodup ∧ rest.toFinset = (Icc 1 (2*h+k)).erase c ∧ rest.length = 2*h+k-1 := by
  have hc' := (mem_middle ..).mp hc
  dsimp only
  refine ⟨List.nodup_append.mpr ⟨(nodup_middle h k).erase c,nodup_outer h k,?_⟩,?_,?_⟩
  · intro a ha b hb e; subst b
    have a' := (mem_middle h k a).mp (List.erase_subset ha)
    have b' := (mem_outer h k a).mp hb
    omega
  · ext a
    simp only [List.mem_toFinset,List.mem_append,(nodup_middle h k).mem_erase_iff,mem_middle,mem_outer,mem_erase,mem_Icc]
    omega
  · rw [List.length_append,List.length_erase_of_mem hc,len_middle,len_outer]; omega

theorem mid_sum (h k : ℕ) : 2*(middle h k).sum = k*(2*h+k+1) := by
  induction k with
  | zero => simp [middle]
  | succ k ih =>
    simp only [middle,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero] at *
    nlinarith

theorem take_sum (h k j : ℕ) (hj : j≤2*h) :
    2*((outer h k).take j).sum = j*(4*h+1-j)+2*k*(min j h) := by
  unfold outer
  rw [←List.map_take,List.take_range,min_eq_left hj]
  induction j with
  | zero => simp
  | succ j ih =>
    specialize ih (by omega)
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    by_cases e : j<h
    · simp only [if_pos e,min_eq_left (show j+1≤h by omega)]
      rw [min_eq_left (show j≤h by omega)] at ih
      have a : 4*h+1-(j+1)+1=4*h+1-j := by omega
      have b : 2*h-j+j=2*h := by omega
      have d : 4*h+1-j+j=4*h+1 := by omega
      nlinarith [congrArg (j*·) a]
    · simp only [if_neg e,add_zero,min_eq_right (show h≤j+1 by omega)]
      rw [min_eq_right (show h≤j by omega)] at ih
      have a : 4*h+1-(j+1)+1=4*h+1-j := by omega
      have b : 2*h-j+j=2*h := by omega
      have d : 4*h+1-j+j=4*h+1 := by omega
      nlinarith [congrArg (j*·) a]
end BasketLists
open Finset BasketMean BasketPolicy BasketLists
namespace BasketEval

theorem exp_congr (n : ℕ) (f g : ℕ → ℚ) (e : ∀ j≤n, f j=g j) : mean n f=mean n g := by
  apply (mul_left_cancel₀ (a:=(2:ℚ)^n) (by positivity))
  rw [expand,expand]; apply sum_congr rfl
  intro j hj; rw [e _ (by simpa [mem_range] using hj)]

theorem linear (n : ℕ) (f g : ℕ → ℚ) (b : ℚ) :
    mean n (fun j => f j+b*g j) = mean n f + b*mean n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [mean,mean,mean,ih,ih]; ring

theorem expect_outer (h k : ℕ) :
    mean (2*h) (fun j => (((outer h k).take j).sum:ℚ)) =
       (3*(2*(h:ℚ))^2+2*h)/8 + k*(h-dev h/2) := by
  have he := exp_congr (2*h) (fun j => (((outer h k).take j).sum:ℚ))
      (fun j => (j:ℚ)*(2*((2*h:ℕ):ℚ)+1-j)/2 + (k:ℚ)*(min (j:ℚ) h)) ?_
  · rw [he,linear,fixed_purse,min_mean]; push_cast; ring
  · intro j hj
    have d : 2*(((outer h k).take j).sum:ℚ) = (j:ℚ)*((4*h+1-j:ℕ):ℚ) + 2*k*((min j h:ℕ):ℚ) := by
      exact_mod_cast take_sum h k j hj
    rw [Nat.cast_sub (by omega : j≤4*h+1)] at d
    push_cast at d ⊢
    linarith

theorem half_binom (s : ℕ) (hs : 0<s) : 2*(2*s-1).choose (s-1)=s.centralBinom := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have e : 2*(a+1)=2*a+1+1 := by omega
  have f : (2*a+1).choose (a+1) = (2*a+1).choose a := by
    simpa only [show 2*a+1-a=a+1 by omega] using Nat.choose_symm (n:=2*a+1) (k:=a) (by omega)
  rw [Nat.centralBinom,e,Nat.choose_succ_succ]
  rw [f,Nat.add_sub_cancel,show a.succ-1=a by omega,two_mul]

end BasketEval
open Finset BasketLists BasketMean BasketEval BasketPolicy
open OMA.S_oeis_a391791
namespace BasketMain

/-- Expected optimal payoff, conditional on opening with coin c. -/
def opening (n c : ℕ) : ℚ :=
  (U (n-1) ((Icc 1 n).erase c) c 0 : ℚ) / 2^(n-1)

theorem guarantee (h s c : ℕ) (hs : 0<s) (hc : c ∈ middle h (2*s)) :
    (3*(2*(h+s:ℚ))^2+2*(h+s))/8 + improvement s h ≤ opening (2*h+2*s) c := by
  let obs := (middle h (2*s)).erase c
  have lo : obs.length=2*s-1 := by simp [obs,List.length_erase_of_mem hc]
  have ⟨hn,hm,hk⟩ := remaining h (2*s) c hc
  have raw := BasketCredit.explicit_opening (2*h+2*s) c (s-1) (outer h (2*s)) obs
      (by rw [lo]; omega) hn hm hk
  have ms : c + obs.sum = s*(2*h+2*s+1) := by
    rw [show c+obs.sum=(middle h (2*s)).sum from List.sum_erase hc]
    have d := mid_sum h (2*s)
    nlinarith
  rw [lo,len_outer,ms,show 2*s-1+1=2*s by omega] at raw
  have castRaw :
    (2:ℚ)^(2*h) * ((s*(2*h+2*s+1):ℚ)*((2:ℚ)^(2*s-1)+((2*s-1).choose (s-1):ℚ))) +
      (2:ℚ)^(2*s)*(∑ j ∈ range (2*h+1), ((2*h).choose j:ℚ)*(((outer h (2*s)).take j).sum:ℚ)) ≤
      2*(U (2*h+2*s-1) ((Icc 1 (2*h+2*s)).erase c) c 0:ℚ) := by
    exact_mod_cast raw
  have sumOut := expand (2*h) (fun j => (((outer h (2*s)).take j).sum:ℚ))
  rw [expect_outer] at sumOut
  rw [←sumOut] at castRaw
  have b : 2*((2*s-1).choose (s-1):ℚ)=(s.centralBinom:ℚ) := by exact_mod_cast half_binom s hs
  have p : (2:ℚ)^(2*s-1)*2=2^(2*s) := by rw [←pow_succ, show 2*s-1+1=2*s by omega]
  have four : (2:ℚ)^(2*s)=4^s := by rw [pow_mul]; norm_num
  have t : (2:ℚ)^(2*s)*tie s = (s.centralBinom:ℚ) := by rw [four,tie]; field_simp
  have pref : (2:ℚ)^(2*s-1)+((2*s-1).choose (s-1):ℚ) = (2:ℚ)^(2*s)*(1+tie s)/2 := by linarith
  rw [pref] at castRaw
  have npos : 0<2*h+2*s := by omega
  have pp : (2:ℚ)^(2*h+2*s-1)*2=(2:ℚ)^(2*h)*(2:ℚ)^(2*s) := by
    rw [←pow_succ,show 2*h+2*s-1+1=2*h+2*s by omega,pow_add]
  unfold opening
  apply (le_div_iff₀ (by positivity)).mpr
  apply (le_of_mul_le_mul_right (a:=(2:ℚ)) · (by norm_num))
  rw [mul_assoc,pp,mul_comm _ 2]
  unfold improvement dev
  push_cast at castRaw
  dsimp [dev] at castRaw
  apply le_trans (le_of_eq ?_) castRaw
  ring

theorem cubic_opening (u : ℕ) (hu : 16≤u) :
    let n : ℕ := 4*u^3
    (3*(n:ℚ)^2+n)/8 + (u:ℚ)^4/4 ≤ opening n ((n+3)/2) := by
  let h := 2*u^3-u^2
  let s := u^2
  have hp : 0<u^2 := pow_pos (by omega) _
  have hx : u^2 ≤ 2*u^3 := by nlinarith [Nat.mul_le_mul_left (u^2) hu]
  have hn : 2*h+2*s=4*u^3 := by dsimp [h,s]; omega
  have hc : (4*u^3+3)/2 ∈ middle h (2*s) := by
    apply (mem_middle ..).mpr; dsimp [h,s]; omega
  have hb := guarantee h s _ hp hc
  rw [hn] at hb
  have he : (2*((h:ℚ)+s))=((4*u^3:ℕ):ℚ) := by exact_mod_cast (show 2*(h+s)=4*u^3 by omega)
  rw [he] at hb
  dsimp only
  exact le_trans (add_le_add_right (cubic_family u hu) _) hb

end BasketMain

open Finset BasketMean BasketPolicy BasketLists OMA.S_oeis_a391791

namespace BasketUpper

private theorem symmetric (k : ℕ) (S : Finset ℕ) (x y : ℕ) :
    U k S x y = U k S y x := by
  induction k generalizing S x y with
  | zero => exact max_comm x y
  | succ k ih =>
    simp only [U]
    rw [add_comm]
    congr 1 <;> congr 1 <;> funext c <;> apply ih

private theorem opening_le_initial (n c : ℕ) (hn : 0 < n) (hc : c ∈ Icc 1 n) :
    BasketMain.opening n c ≤ (U n (Icc 1 n) 0 0 : ℚ) / 2^n := by
  have h (S : Finset ℕ) :
      S.sup (fun d => U (n-1) (S.erase d) (0+d) 0) =
      S.sup (fun d => U (n-1) (S.erase d) 0 (0+d)) := by
    congr 1; funext d; apply symmetric
  have hx : 2 * U (n-1) ((Icc 1 n).erase c) c 0 ≤ U n (Icc 1 n) 0 0 := by
    conv_rhs => rw [show n = (n-1)+1 by omega]
    rw [U, show n-1+1=n by omega, ←h]
    have hb := le_sup (f := fun d => U (n-1) ((Icc 1 n).erase d) (0+d) 0) hc
    simp only [zero_add] at hb ⊢
    omega
  unfold BasketMain.opening
  have hp : (2:ℚ)^n = 2^(n-1)*2 := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  rw [hp, ←div_div]
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<2)).mpr
  rw [div_mul_eq_mul_div, mul_comm _ 2]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hx) (by positivity)

private theorem upper_excess (v : ℕ) (hv : 0 < v) :
    ((∑ a ∈ Icc 1 (2*v), (a-v) : ℕ):ℚ) = (v:ℚ)*(v+1)/2 := by
  have hsub : Icc v (2*v) ⊆ Icc 1 (2*v) := by
    intro i hi
    have hh := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega, hh.2⟩
  have heq : (∑ a ∈ Icc v (2*v), (a-v)) = ∑ a ∈ Icc 1 (2*v), (a-v) := by
    apply sum_subset hsub
    intro i hi hout
    rw [Nat.sub_eq_zero_of_le]
    have hh := mem_Icc.mp hi
    simp only [mem_Icc, hh.2, and_true] at hout
    omega
  have hi : Icc v (2*v) = (range (v+1)).image (fun j => v+j) := by
    ext i
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨i-v, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [←heq, hi, sum_image (by intro a _ b _ h; dsimp at h; omega)]
  simp only [Nat.add_sub_cancel_left]
  have hh : ((∑ i ∈ range (v+1), i : ℕ):ℚ)*2 = ((v+1:ℕ):ℚ)*v := by
    exact_mod_cast (by simpa using Finset.sum_range_id_mul_two (v+1))
  push_cast at hh ⊢
  nlinarith

private theorem flat_mean (v : ℕ) :
    (BasketEnvelope.flat v (2*v) 0 0 : ℚ) / 2^(2*v) = (v:ℚ)^2+v*dev v := by
  let f := fun j : ℕ => (max (0+j*v) (0+(2*v-j)*v) : ℕ)
  have hexpand : (BasketEnvelope.flat v (2*v) 0 0 : ℚ) = (2:ℚ)^(2*v) *
      mean (2*v) (fun j => (f j:ℚ)) := by
    rw [BasketEnvelope.flat_binomial, expand]
    simp only [f, Nat.cast_sum, Nat.cast_mul]
  rw [hexpand, mul_comm ((2:ℚ)^(2*v)), mul_div_cancel_right₀ _ (by positivity)]
  rw [BasketEval.exp_congr _ _ (fun j => ((2*(v:ℚ)+j)*v) + (-2*(v:ℚ))*min (j:ℚ) v) ?_]
  · rw [BasketEval.linear, min_mean]
    have he : (fun j : ℕ => (2*(v:ℚ)+j)*v) = fun j : ℕ => 2*(v:ℚ)^2 + v*j := by
      funext j; ring
    rw [he, affine]
    push_cast
    ring
  · intro j hj
    dsimp [f]
    simp only [zero_add]
    rcases le_total j v with h | h
    · rw [min_eq_left (by exact_mod_cast h), max_eq_right (Nat.mul_le_mul_right _ (by omega)), Nat.cast_mul,
        Nat.cast_sub hj]
      push_cast
      ring
    · rw [min_eq_right (by exact_mod_cast h), max_eq_left (Nat.mul_le_mul_right _ (by omega)), Nat.cast_mul]
      ring

theorem opening_upper (v c : ℕ) (hv : 0 < v) (hc : c ∈ Icc 1 (2*v)) :
    BasketMain.opening (2*v) c ≤ (3*(v:ℚ)^2+v)/2 + v*dev v := by
  have h := BasketEnvelope.threshold_bound v (2*v) (Icc 1 (2*v)) 0 0
  have hq : (U (2*v) (Icc 1 (2*v)) 0 0 : ℚ) ≤
      (2:ℚ)^(2*v)*((∑ a ∈ Icc 1 (2*v), (a-v) : ℕ):ℚ) +
      BasketEnvelope.flat v (2*v) 0 0 := by exact_mod_cast h
  have d := div_le_div_of_nonneg_right hq (show 0 ≤ (2:ℚ)^(2*v) by positivity)
  rw [add_div, mul_comm ((2:ℚ)^(2*v)), mul_div_cancel_right₀ _ (by positivity), flat_mean,
    upper_excess v hv] at d
  have ho := opening_le_initial (2*v) c (by omega) hc
  linarith

private theorem dev_step (s : ℕ) :
    (2*(s:ℚ))*dev (s+1) = (2*s+1)*dev s := by
  have hc : ((s:ℚ)+1) * ((s+1).centralBinom : ℚ) =
      2*(2*(s:ℚ)+1)*(s.centralBinom:ℚ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ s
  unfold dev tie
  rw [pow_succ]
  push_cast
  field_simp
  linear_combination (2*(s:ℚ)) * hc

private theorem dev_le_quarter (s : ℕ) : dev s ≤ ((s:ℚ)+1)/4 := by
  induction s with
  | zero => norm_num [dev]
  | succ s ih =>
    rcases s with _ | s
    · norm_num [dev, tie, Nat.centralBinom, Nat.choose]
    · have hstep := dev_step (s+1)
      push_cast at hstep ih ⊢
      have hp : (1:ℚ) ≤ (s:ℚ)+1 := by linarith [Nat.cast_nonneg (α:=ℚ) s]
      have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 2*((s:ℚ)+1)+1 by positivity)
      apply (le_of_mul_le_mul_left (a := 2*((s:ℚ)+1)) · (by positivity))
      nlinarith only [hstep, hmul, hp]

theorem central_lower (v : ℕ) (hv : 0 < v) :
    (3*(v:ℚ)^2+v)/2 ≤ BasketMain.opening (2*v) ((2*v+3)/2) := by
  have hm : (2*v+3)/2 ∈ middle (v-1) 2 := by
    rw [mem_middle]
    omega
  have h := BasketMain.guarantee (v-1) 1 ((2*v+3)/2) (by decide) hm
  have hd := dev_le_quarter (v-1)
  have ht : dev 1 = 1/2 := by norm_num [dev, tie, Nat.centralBinom, Nat.choose]
  unfold improvement at h
  rw [ht, show 2*(v-1)+2*1=2*v by omega, Nat.cast_sub (show 1≤v by omega)] at h
  rw [Nat.cast_sub (show 1≤v by omega)] at hd
  push_cast at h hd
  nlinarith only [h, hd]

theorem regret_bound (v c : ℕ) (hv : 0 < v) (hc : c ∈ Icc 1 (2*v)) :
    BasketMain.opening (2*v) c - BasketMain.opening (2*v) ((2*v+3)/2) ≤ v*dev v := by
  linarith [opening_upper v c hv hc, central_lower v hv]

theorem regret_sq (v c : ℕ) (hv : 0 < v) (hc : c ∈ Icc 1 (2*v)) :
    max 0 (BasketMain.opening (2*v) c - BasketMain.opening (2*v) ((2*v+3)/2)) ^ 2 ≤
      (v:ℚ)^3/2 := by
  have hn : 0 ≤ (v:ℚ)*dev v := by unfold dev tie; positivity
  have h := max_le hn (regret_bound v c hv hc)
  have hs := pow_le_pow_left₀ (le_max_left 0 _) h 2
  have hb := mul_le_mul_of_nonneg_left (dev_sq_bounds v hv).2 (show 0 ≤ (v:ℚ)^2 by positivity)
  nlinarith only [hs, hb]

end BasketUpper
namespace BasketCoupling

/-- Match the remaining coins injectively to a relabelled copy. A player can
imitate every choice in the other game. The positive unmatched coin mass
bounds the extra value that can eventually enter either basket. -/
theorem relabel_upper (f : ℕ ↪ ℕ) (k : ℕ) (S : Finset ℕ) (x y x' y' d : ℕ)
    (hx : x + ∑ a ∈ S, (a-f a) ≤ x' + d)
    (hy : y + ∑ a ∈ S, (a-f a) ≤ y' + d) :
    U k S x y ≤ U k (S.map f) x' y' + 2^k*d := by
  induction k generalizing S x y x' y' with
  | zero =>
    simp only [U, pow_zero, one_mul]
    exact max_le (by have := le_max_left x' y'; omega) (by have := le_max_right x' y'; omega)
  | succ k ih =>
    let l := fun a => U k ((S.map f).erase a) (x'+a) y'
    let r := fun a => U k ((S.map f).erase a) x' (y'+a)
    have boundLeft : S.sup (fun a => U k (S.erase a) (x+a) y) ≤ (S.map f).sup l + 2^k*d := by
      apply Finset.sup_le
      intro a ha
      have split := add_sum_erase S (fun a => a-f a) ha
      have h := ih (S.erase a) (x+a) y (x'+f a) y' (by omega) (by omega)
      rw [map_erase] at h
      exact h.trans (Nat.add_le_add_right (le_sup (f := l) (mem_map_of_mem _ ha)) _)
    have boundRight : S.sup (fun a => U k (S.erase a) x (y+a)) ≤ (S.map f).sup r + 2^k*d := by
      apply Finset.sup_le
      intro a ha
      have split := add_sum_erase S (fun a => a-f a) ha
      have h := ih (S.erase a) x (y+a) x' (y'+f a) (by omega) (by omega)
      rw [map_erase] at h
      exact h.trans (Nat.add_le_add_right (le_sup (f := r) (mem_map_of_mem _ ha)) _)
    change _ + _ ≤ (S.map f).sup l + (S.map f).sup r + 2^(k+1)*d
    rw [pow_succ, Nat.mul_right_comm]
    omega

private theorem exchange_map (S : Finset ℕ) (c d : ℕ) (hc : c∈S) (hd : d∈S) :
    S.map (Equiv.swap c d).toEmbedding = S := by
  ext a
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨b,hb,rfl⟩
    by_cases h : b=c
    · simpa [h] using hd
    by_cases h' : b=d
    · simpa [h'] using hc
    simpa [Equiv.swap_apply_of_ne_of_ne h h'] using hb
  · intro ha
    refine ⟨Equiv.swap c d a, ?_, Equiv.swap_apply_self _ _ _⟩
    by_cases h : a=c
    · simpa [h] using hd
    by_cases h' : a=d
    · simpa [h'] using hc
    simpa [Equiv.swap_apply_of_ne_of_ne h h'] using ha

/-- Comparing any two possible first moves loses at most the difference
between their face values, in original coin units. -/
theorem opening_swap (S : Finset ℕ) (k c d : ℕ) (hc : c∈S) (hd : d∈S) :
    U k (S.erase c) c 0 ≤ U k (S.erase d) d 0 + 2^k*Nat.dist c d := by
  classical
  by_cases eq : c=d
  · subst d
    simp
  let f := (Equiv.swap c d).toEmbedding
  have budget : (∑ a ∈ S.erase c, (a-f a)) = d-c := by
    rw [Finset.sum_eq_single d]
    · simp [f]
    · intro a ha had
      have hac := (mem_erase.mp ha).1
      simp [f, Equiv.swap_apply_of_ne_of_ne hac had]
    · simp [hd, Ne.symm eq]
  have h := relabel_upper f k (S.erase c) c 0 d 0 (Nat.dist c d)
    (by rw [budget]; simp [Nat.dist]; omega) (by rw [budget]; simp [Nat.dist])
  simpa [f, exchange_map S c d hc hd] using h


/-- Absolute sensitivity in unscaled expected payoff units for either ordering of the openings. -/
theorem expected_opening_distance (S : Finset ℕ) (k c d : ℕ) (hc : c∈S) (hd : d∈S) :
    |(U k (S.erase c) c 0 : ℚ)/2^k - (U k (S.erase d) d 0 : ℚ)/2^k| ≤ Nat.dist c d := by
  have forward := opening_swap S k c d hc hd
  have backward := opening_swap S k d c hd hc
  rw [Nat.dist_comm d c] at backward
  have h₁ : (U k (S.erase c) c 0 : ℚ) ≤ (U k (S.erase d) d 0 : ℚ) +
      2^k*(Nat.dist c d : ℚ) := by exact_mod_cast forward
  have h₂ : (U k (S.erase d) d 0 : ℚ) ≤ (U k (S.erase c) c 0 : ℚ) +
      2^k*(Nat.dist c d : ℚ) := by exact_mod_cast backward
  have pos : 0 < (2 : ℚ)^k := by positivity
  rw [←sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  exact abs_le.mpr ⟨by nlinarith only [h₂], by nlinarith only [h₁]⟩

/-- On all boards with at least two coins, the designated central opening has
additive regret at most ceil(n/2), uniformly over all competing first coins. -/
theorem all_sizes_opening_distance (n c : ℕ) (hn : 2 ≤ n) (hc : c ∈ Icc 1 n) :
    |(U (n-1) ((Icc 1 n).erase c) c 0 : ℚ)/2^(n-1) -
      (U (n-1) ((Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 : ℚ)/2^(n-1)| ≤
        (((n+1)/2 : ℕ) : ℚ) := by
  have chosen : (n+3)/2∈Icc 1 n := mem_Icc.mpr (by omega)
  apply (expected_opening_distance _ _ _ _ hc chosen).trans
  exact_mod_cast (show Nat.dist c ((n+3)/2) ≤ (n+1)/2 by
    obtain ⟨_, _⟩ := mem_Icc.mp hc
    unfold Nat.dist
    omega)

end BasketCoupling

theorem OMA.solution : OMA.R_oeis_a391791_R3.H1 := by
  intro v c hv hc
  by_cases large : 2 ≤ v
  · let g := BasketMain.opening (2*v) c - BasketMain.opening (2*v) ((2*v+3)/2)
    have hdist := BasketCoupling.all_sizes_opening_distance (2*v) c (by omega) hc
    rw [show (2*v+1)/2=v by omega] at hdist
    have h : |g| ≤ (v : ℚ) := hdist
    have upper : max (0:ℚ) g ≤ v := max_le (by positivity) ((le_abs_self g).trans h)
    have hs := pow_le_pow_left₀ (le_max_left 0 g) upper 2
    have hvq : (2:ℚ) ≤ v := by exact_mod_cast large
    have scale := mul_le_mul_of_nonneg_left hvq (sq_nonneg (v:ℚ))
    change (max 0 g)^2 ≤ (v:ℚ)^3/2
    nlinarith only [hs, scale]
  · exact BasketUpper.regret_sq v c hv hc
