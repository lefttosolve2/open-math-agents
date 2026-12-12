import OMAReductions.R_oeis_a402155_R1_H3_R1
import Mathlib

-- Step oeis-a402155.R1.H3.R1.H1
-- Credit: @Aranduil

/-!
The east frontier by a truncated cubic harmonic function.

If column m has not yet been seen, the diagonal landing property
puts every active site in x+y ≤ m. Put X=x+m. The function
min(0,y*(y^2-1-3X^2)) for X positive, extended by zero to the left,
is superharmonic above the floor. The largest possible rotor cost is
bounded by 3*(X^2-y*(y-1)) on 1 ≤ y ≤ X and zero elsewhere.
The cost on adjacent diagonal pairs telescopes to 3*m^4 in total,
while each completed walk costs 3*m^2.
-/

-- The geometric and energy lemmas through visitedBound are adapted from
-- the merged A402155Work proof, including diagonalLanding and prefixIdentity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/oeis-a402155.R1.H3.lean (via LTS Wiki)
namespace A402155Work

open OMA.S_oeis_a402155

def atAxis (t : ℕ) : Prop := (st t).pos.2 = 0

instance : DecidablePred atAxis := fun t => inferInstanceAs (Decidable ((st t).pos.2 = 0))

private theorem start_x : (st 0).pos.1 = 0 := rfl
end A402155Work


namespace A402155Work
open OMA.S_oeis_a402155

theorem evolution (t : ℕ) : st (t+1) = step (st t) :=
  Function.iterate_succ_apply' step t init

def visited (t : ℕ) (v : ℤ × ℤ) : Prop := ∃ i < t, (st i).pos = v

theorem freshSouth (t : ℕ) (v : ℤ × ℤ) (hf : ¬visited t v) : (st t).rot v = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev : ¬visited t v := fun ⟨i,hi,he⟩ => hf ⟨i, by omega, he⟩
    have ne : v ≠ (st t).pos := fun he => hf ⟨t, by omega, he.symm⟩
    rw [evolution]
    simp only [step]
    split
    · exact ih prev
    · simpa [Function.update_of_ne ne] using ih prev

theorem firstSouth {T : ℕ} {x y : ℤ} (hy : y ≠ 0) (seen : visited T (x,y)) :
    ∃ i < T, (st i).pos = (x,y) ∧ (st (i+1)).pos = (x,y-1) := by
  classical
  let i := Nat.find seen
  have hi : i < T ∧ (st i).pos = (x,y) := Nat.find_spec seen
  have hf : ¬visited i (x,y) := by
    rintro ⟨j,hj,hjv⟩
    exact Nat.find_min seen hj ⟨by omega,hjv⟩
  refine ⟨i, hi.1, hi.2, ?_⟩
  rw [evolution]
  simp [step, hi.2, hy, freshSouth i (x,y) hf, dir, sub_eq_add_neg]

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

theorem altitude (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [evolution]
    simp only [step]
    split
    · exact zero_le_one
    · simp only [Prod.snd_add, dir]
      split_ifs <;> dsimp <;> omega

theorem posStep (t : ℕ) :
    (st (t+1)).pos.1 = 0 ∨ (st (t+1)).pos.1 ≤ (st t).pos.1+1 := by
  rw [evolution]
  simp only [step]
  split
  · exact Or.inl rfl
  · right
    simp only [Prod.fst_add, dir]
    split_ifs <;> dsimp <;> omega

theorem crosses {i : ℕ} {m : ℤ} (hm : 1 ≤ m) (hi : m ≤ (st i).pos.1) :
    ∃ s ≤ i, (st s).pos.1 = m := by
  induction i with
  | zero => change m ≤ (0:ℤ) at hi; omega
  | succ i ih =>
    by_cases he : m ≤ (st i).pos.1
    · obtain ⟨s,hs,ha⟩ := ih he
      exact ⟨s,by omega,ha⟩
    · have := posStep i
      exact ⟨i+1,le_rfl,by omega⟩

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

def atSite (v : ℤ × ℤ) (i : ℕ) : Prop := (st i).pos = v
instance (v : ℤ × ℤ) : DecidablePred (atSite v) := fun _ => inferInstanceAs (Decidable (_ = v))

theorem rotCount (v : ℤ × ℤ) (hy : v.2 ≠ 0) (t : ℕ) :
    (st t).rot v = Nat.count (atSite v) t % 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolution, Nat.count_succ]
    by_cases he : (st t).pos = v
    · simp [step,he,hy,atSite,ih,Nat.add_mod]
    · simp only [step]
      split <;> simp [atSite,he,Function.update_of_ne (Ne.symm he),ih]

theorem secondEast {T : ℕ} {x y : ℤ} (hy : y ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j < T)
    (h1 : atSite (x,y) i) (h2 : atSite (x,y) j) :
    ∃ t < T, atSite (x,y) t ∧ (st (t+1)).pos = (x+1,y) := by
  let p := atSite (x,y)
  let t := Nat.nth p 1
  have ci : Nat.count p i < Nat.count p j := Nat.count_strict_mono h1 hij
  have cj : Nat.count p j < Nat.count p T := Nat.count_strict_mono h2 hj
  have bound : 1 < Nat.count p T := by omega
  have ht : t < T := Nat.nth_lt_of_lt_count bound
  have good : ∀ hf : (Set.ofPred p).Finite, 1 < hf.toFinset.card := by
    intro hf
    have := Nat.count_le_card hf T
    omega
  have hp : p t := Nat.nth_mem 1 good
  have ct : Nat.count p t = 1 := Nat.count_nth good
  have hs : (st t).pos = (x,y) := hp
  have hr : (st t).rot (x,y) = 1 := by rw [rotCount (x,y) hy,show Nat.count _ t = 1 from ct]
  exact ⟨t, ht, hp,by rw [evolution]; simp [step,hs,hy,hr,dir]⟩

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

def sendsEast (T : ℕ) (x y : ℤ) : Prop :=
  ∃ t < T, atSite (x,y) t ∧ (st (t+1)).pos = (x+1,y)

theorem beforeAxis {T j : ℕ} {x y : ℤ} (done : atAxis T) (hj : j ≤ T)
    (hs : (st j).pos = (x,y)) (hy : y ≠ 0) : j < T := by
  change (st T).pos.2 = 0 at done
  by_contra! h
  have e : j = T := by omega
  subst j
  rw [hs] at done
  exact hy done

theorem downLevels {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 1 ≤ b) (k : ℕ)
    (seen : visited T (x,b+(k:ℤ))) : visited T (x,b) := by
  induction k with
  | zero => simpa using seen
  | succ k ih =>
    obtain ⟨i,hi,_,hn⟩ := firstSouth (by omega : b + (k.succ:ℤ) ≠ 0) seen
    have hs : (st (i+1)).pos = (x,b+(k:ℤ)) := by convert hn using 2 <;> omega
    exact ih ⟨_,beforeAxis done (by omega) hs (by omega),hs⟩

theorem floorSeen {T t : ℕ} {b : ℤ} (done : atAxis T) (hb : 1 ≤ b)
    (ht : t < T) (hh : b ≤ (st t).pos.2) : visited T ((st t).pos.1,b) := by
  apply downLevels done hb ((st t).pos.2-b).toNat
  exact ⟨t,ht,Prod.ext rfl (by omega)⟩

theorem higherStep {t : ℕ} {b : ℤ} (hb : 2 ≤ b)
    (ho : (st t).pos.2 < b) (hn : b ≤ (st (t+1)).pos.2) :
    (st t).pos.2 = b-1 ∧ (st (t+1)).pos.1 = (st t).pos.1 ∧
    (st t).rot (st t).pos % 4 = 2 := by
  rw [evolution] at hn ⊢
  simp only [step] at hn ⊢
  split at hn
  · change b ≤ 1 at hn
    omega
  · rename_i h
    simp only [h,if_false,Prod.snd_add,Prod.fst_add,dir] at hn ⊢
    split_ifs at hn ⊢ <;> simp_all <;> omega

theorem horizontalStep (t : ℕ) (hp : (st t).pos.2 ≠ 0) :
    (st t).pos.1 - 1 ≤ (st (t+1)).pos.1 ∧ (st (t+1)).pos.1 ≤ (st t).pos.1 + 1 := by
  rw [evolution]
  simp only [step,hp,if_false,Prod.fst_add,dir]
  split_ifs <;> dsimp <;> omega

theorem eastBeforeNorth {T t : ℕ} {x y : ℤ} (hy : y ≠ 0) (ht : t < T)
    (hp : (st t).pos = (x,y)) (hr : (st t).rot (st t).pos % 4 = 2) : sendsEast T x y := by
  rw [hp,rotCount (x,y) hy,Nat.mod_mod] at hr
  let p := atSite (x,y)
  have hc : 1 < Nat.count p t := by change 1 < Nat.count (atSite (x,y)) t; omega
  have h0 : Nat.nth p 0 < t := Nat.nth_lt_of_lt_count (by omega : 0 < Nat.count p t)
  have nz : p (Nat.nth p 0) := Nat.nth_mem 0 (by
    intro hf
    have := Nat.count_le_card hf t
    omega)
  exact secondEast hy h0 ht nz hp

theorem entryChain {T : ℕ} {b : ℤ} (done : atAxis T) (hb : 2 ≤ b) (t : ℕ)
    (ht : t < T) (high : b ≤ (st t).pos.2) :
    ∃ j : ℤ, sendsEast T j (b-1) ∧
      ∀ k : ℤ, min j (st t).pos.1 ≤ k → k ≤ max j (st t).pos.1 → visited T (k,b) := by
  induction t with
  | zero => change b ≤ 1 at high; omega
  | succ t ih =>
    have cur := floorSeen done (by omega : 1 ≤ b) ht high
    by_cases prev : b ≤ (st t).pos.2
    · obtain ⟨j,he,hspan⟩ := ih (by omega) prev
      obtain ⟨hl,hr⟩ := horizontalStep t (by omega)
      refine ⟨j,he,fun k hk hk' => ?_⟩
      by_cases atCur : k = (st (t+1)).pos.1
      · simpa [atCur] using cur
      · exact hspan k (by omega) (by omega)
    · obtain ⟨hy,hx,hr⟩ := higherStep hb (by omega) high
      refine ⟨(st t).pos.1,eastBeforeNorth (by omega) (by omega) (Prod.ext rfl hy) hr,?_⟩
      intro k hl hh
      rw [hx,min_self] at hl
      rw [hx,max_self] at hh
      have hk : k = (st (t+1)).pos.1 := by omega
      simpa [hk] using cur

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

theorem walkEast {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (fromWest : sendsEast T (x-1) (b-1)) (fromNorth : visited T (x,b)) :
    sendsEast T x (b-1) := by
  obtain ⟨w,hw,pw,qw⟩ := fromWest
  obtain ⟨n,hn,pn,qn⟩ := firstSouth (by omega : b ≠ 0) fromNorth
  have qw' : (st (w+1)).pos = (x,b-1) := by simpa using qw
  have wlt := beforeAxis done (by omega : w+1 ≤ T) qw' (by omega)
  have nlt := beforeAxis done (by omega : n+1 ≤ T) qn (by omega)
  have ne : w ≠ n := by
    intro he
    subst w
    change (st n).pos = (x-1,b-1) at pw
    have bad := congrArg Prod.fst (pw.symm.trans pn)
    simp only at bad
    omega
  rcases lt_or_gt_of_ne ne with hl | hl
  · exact secondEast (by omega) (by omega : w+1 < n+1) nlt qw' qn
  · exact secondEast (by omega) (by omega : n+1 < w+1) wlt qn qw'

theorem rowForward {T : ℕ} {j b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (origin : sendsEast T j (b-1)) (d : ℕ)
    (occupied : ∀ k, j ≤ k → k ≤ j+(d:ℤ) → visited T (k,b)) :
    sendsEast T (j+(d:ℤ)) (b-1) := by
  induction d with
  | zero => simpa using origin
  | succ d ih =>
    apply walkEast done hb
    · convert ih (fun k h₁ h₂ => occupied k h₁ (by omega)) using 1 <;> omega
    · exact occupied _ (by omega) le_rfl

theorem southeast {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (seen : visited T (x,b)) : visited T (x+1,b-1) := by
  obtain ⟨t,ht,hp⟩ := seen
  have hy : (st t).pos.2 = b := congrArg Prod.snd hp
  obtain ⟨j,hj,interval⟩ := entryChain done hb t ht (by omega)
  rw [hp] at interval
  simp only at interval
  by_cases h : j ≤ x
  · have e : j + ((x-j).toNat:ℤ) = x := by omega
    have he := rowForward done hb hj (x-j).toNat (fun k h₁ h₂ => interval k (by omega) (by omega))
    rw [e] at he
    obtain ⟨s,hs,_,hse⟩ := he
    exact ⟨_,beforeAxis done (by omega) hse (by omega),hse⟩
  · have upper := interval (x+1) (by omega) (by omega)
    obtain ⟨s,hs,_,hse⟩ := firstSouth (by omega : b ≠ 0) upper
    exact ⟨_,beforeAxis done (by omega) hse (by omega),hse⟩

theorem diagonalFoot {T : ℕ} {x : ℤ} (done : atAxis T) (h : ℕ)
    (seen : visited T (x,(h:ℤ)+1)) : visited T (x+(h:ℤ),1) := by
  induction h generalizing x with
  | zero => simpa using seen
  | succ h ih =>
    have hs := southeast done (by omega : 2 ≤ (h.succ:ℤ)+1) seen
    have hs' : visited T (x+1,(h:ℤ)+1) := by convert hs using 2 <;> omega
    convert ih hs' using 2 <;> omega

theorem diagonalLanding {T : ℕ} {x : ℤ} (done : atAxis T) (h : ℕ)
    (seen : visited T (x,(h:ℤ)+1)) : ∃ i ≤ T, (st i).pos = (x+(h:ℤ),0) := by
  obtain ⟨s,hs,_,dest⟩ := firstSouth (by decide : (1:ℤ) ≠ 0) (diagonalFoot done h seen)
  exact ⟨s+1,by omega,by simpa using dest⟩

end A402155Work
namespace A402155Work.Energy
open OMA.S_oeis_a402155

abbrev Site := ℤ × ℤ

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sum of four neighbour differences from the central value. -/
def lap (f : Site → K) (v : Site) : K :=
  f (v + (0,-1)) + f (v + (1,0)) + f (v + (0,1)) + f (v + (-1,0)) - 4*f v

/-- Potential carried by the rotor in each of its four positions. The north
move is the one on which a full discrete Laplacian is charged. -/
def phase (f : Site → K) (v : Site) (k : ℕ) : K :=
  if k%4=0 then 0 else if k%4=1 then f (v+(0,-1))-f v
  else if k%4=2 then f (v+(0,-1))+f (v+(1,0))-2*f v
  else f v-f (v+(-1,0))

def allowance (f : Site → K) (v : Site) : K :=
  max (max (max 0 (f (v+(0,-1))-f v)) (f (v+(0,-1))+f (v+(1,0))-2*f v))
    (f v-f (v+(-1,0)))

theorem phase_le (f : Site → K) (v : Site) (k : ℕ) : phase f v k ≤ allowance f v := by
  unfold phase allowance
  split_ifs <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rotorIncrement (f : Site → K) (v : Site) (k : ℕ) :
    f (v+dir k)-f v =
      phase f v ((k+1)%4) - phase f v k + (if k%4=2 then lap f v else 0) := by
  have bound := Nat.mod_lt k (by decide : 0<4)
  rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with h|h|h|h
  all_goals
    have hn : (k+1)%4=(k%4+1)%4 := by omega
    simp [phase, lap, dir, hn, h] <;> ring

def floorTimes (t : ℕ) : Finset ℕ := (Finset.range t).filter atAxis

def rotorSum (f : Site → K) (D : Finset Site) (t : ℕ) : K :=
  ∑ v ∈ D, phase f v ((st t).rot v)

def defects (f : Site → K) (t : ℕ) : K :=
  ∑ i ∈ Finset.range t,
    (if ¬atAxis i ∧ (st i).rot (st i).pos % 4 = 2 then lap f (st i).pos else 0)

def beforeRestart (f : Site → K) (t : ℕ) : K :=
  ∑ i ∈ floorTimes t, (f (st i).pos - f (0,1))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem beforeRestart_succ (f : Site → K) (t : ℕ) :
    beforeRestart f (t+1) = beforeRestart f t +
      (if atAxis t then f (st t).pos - f (0,1) else 0) := by
  classical
  simp only [beforeRestart, floorTimes, Finset.sum_filter, Finset.sum_range_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem defects_succ (f : Site → K) (t : ℕ) :
    defects f (t+1) = defects f t +
      (if ¬atAxis t ∧ (st t).rot (st t).pos % 4 = 2 then lap f (st t).pos else 0) := by
  simp [defects, Finset.sum_range_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rotorSum_stays (f : Site → K) (D : Finset Site) {t : ℕ} (h : atAxis t) :
    rotorSum f D (t+1)=rotorSum f D t := by
  change (st t).pos.2=0 at h
  simp [rotorSum,evolution,step,h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rotorSum_moves (f : Site → K) (D : Finset Site) {t : ℕ}
    (h : ¬atAxis t) (mem : (st t).pos ∈ D) :
    rotorSum f D (t+1)=rotorSum f D t +
      (phase f (st t).pos ((((st t).rot (st t).pos)+1)%4) -
       phase f (st t).pos ((st t).rot (st t).pos)) := by
  classical
  change (st t).pos.2≠0 at h
  let v := (st t).pos
  let delta := phase f v ((((st t).rot v)+1)%4) - phase f v ((st t).rot v)
  change rotorSum f D (t+1) = rotorSum f D t + delta
  calc
    rotorSum f D (t+1) = ∑ w ∈ D, (phase f w ((st t).rot w) + if w=v then delta else 0) := by
      apply Finset.sum_congr rfl
      intro w hw
      by_cases e : w=v
      · subst w
        simp [v,delta,evolution,step,h]
      · have ne : w ≠ (st t).pos := e
        simp [v,evolution,step,h,ne]
    _ = rotorSum f D t + delta := by
      simp [rotorSum,Finset.sum_add_distrib,v,mem]

/-- At an arbitrary time, the completed walks plus the current walk telescope
to the rotor phases and the Laplacians paid at north turns. -/
theorem prefixIdentity (f : Site → K) (D : Finset Site) (T : ℕ)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D) :
    beforeRestart f T + (f (st T).pos-f (0,1)) = rotorSum f D T + defects f T := by
  induction T with
  | zero =>
    change beforeRestart f 0 + (f (0,1)-f (0,1)) = (∑ v ∈ D, phase f v 0) + defects f 0
    simp [beforeRestart,floorTimes,phase,defects]
  | succ t ih =>
    have prev := ih (fun i hi ha => contains i (by omega) ha)
    rw [beforeRestart_succ,defects_succ]
    by_cases h : atAxis t
    · rw [rotorSum_stays f D h]
      have restart : (st (t+1)).pos=(0,1) := by
        change (st t).pos.2=0 at h
        simp [evolution,step,h]
      simpa [h,restart] using prev
    · rw [rotorSum_moves f D h (contains t (by omega) h)]
      have move : (st (t+1)).pos=(st t).pos+dir ((st t).rot (st t).pos) := by
        change (st t).pos.2≠0 at h
        simp [evolution,step,h]
      have incr := rotorIncrement f (st t).pos ((st t).rot (st t).pos)
      simp only [h,if_false,not_false_eq_true,true_and,add_zero,move]
      linarith only [prev,incr]

/-- The finite discrepancy on all landings through a completed time T,
including the landing at T itself. -/
theorem completedIdentity (f : Site → K) (D : Finset Site) (T : ℕ) (done : atAxis T)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) -
        ((floorTimes (T+1)).card : K)*f (0,1) = rotorSum f D T + defects f T := by
  have eqn := prefixIdentity f D T contains
  have full : beforeRestart f (T+1) = rotorSum f D T + defects f T := by
    simpa [beforeRestart_succ,done] using eqn
  simpa [beforeRestart,Finset.sum_sub_distrib,nsmul_eq_mul] using full

theorem completedBound (f : Site → K) (D : Finset Site) (T : ℕ) (done : atAxis T)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D)
    (superharmonic : ∀ v ∈ D, lap f v ≤ 0) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) -
        ((floorTimes (T+1)).card : K)*f (0,1) ≤ ∑ v ∈ D, allowance f v := by
  rw [completedIdentity f D T done contains]
  have cost : defects f T ≤ 0 := by
    apply Finset.sum_nonpos
    intro t ht
    split_ifs with h
    · exact superharmonic _ (contains t (Finset.mem_range.mp ht) h.1)
    · exact le_rfl
  exact (add_le_of_nonpos_right cost).trans (Finset.sum_le_sum (fun v _ => phase_le f v _))

/-- The actual finite support of the off-axis moves of a completed prefix. -/
def activeSites (T : ℕ) : Finset Site :=
  ((Finset.range T).filter (fun t => ¬atAxis t)).image (fun t => (st t).pos)

theorem visitedBound (f : Site → K) (T : ℕ) (done : atAxis T)
    (superharmonic : ∀ v ∈ activeSites T, lap f v ≤ 0) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) - ((floorTimes (T+1)).card : K)*f (0,1)
      ≤ ∑ v ∈ activeSites T, allowance f v := by
  apply completedBound f _ T done _ superharmonic
  intro t ht ha
  exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,ha⟩,rfl⟩

end A402155Work.Energy

-- The cubic and the ensuing estimate are specific to the quantitative east bound.
namespace A402155East
open OMA.S_oeis_a402155 A402155Work A402155Work.Energy Finset

def raw (X y : ℤ) := y * (y^2 - 1 - 3*X^2)

def f (X y : ℤ) := if 0 < X then min 0 (raw X y) else 0

def potential (m : ℤ) (p : Site) := f (p.1+m) p.2

def cost (m : ℤ) (p : Site) :=
  if 1 ≤ p.2 ∧ p.2 ≤ p.1 + m then 3 * ((p.1+m)^2 - p.2 * (p.2-1)) else 0

lemma nonpos (X y : ℤ) : f X y ≤ 0 := by
  unfold f
  split
  · exact min_le_left _ _
  · exact le_rfl

lemma le_raw {X y : ℤ} (hx : 0 ≤ X) (hy : 0 ≤ y) : f X y ≤ raw X y := by
  unfold f
  split
  · exact min_le_right _ _
  · rename_i h
    have hz : X = 0 := by omega
    by_cases h0 : y = 0
    · simp [raw,h0]
    rw [hz,raw]
    apply mul_nonneg hy
    nlinarith [show 1 ≤ y by omega]

lemma step_down (X : ℤ) {y : ℤ} (hy : 0 ≤ y) : f (X+1) y ≤ f X y := by
  by_cases hx : 0 < X
  · rw [f, if_pos (by omega : 0 < X+1),f,if_pos hx]
    apply min_le_min le_rfl
    unfold raw
    exact mul_le_mul_of_nonneg_left (by nlinarith) hy
  · rw [show f X y = 0 by simp [f,hx]]
    exact nonpos _ _

lemma harmonic_le (X y : ℤ) (hy : 1 ≤ y) :
    f X (y-1) + f (X+1) y + f X (y+1) + f (X-1) y - 4 * f X y ≤ 0 := by
  by_cases h : f X y = 0
  · rw [h]
    linarith [nonpos X (y-1),nonpos (X+1) y,nonpos X (y+1),nonpos (X-1) y]
  · have hx : 0 < X := by by_contra hn; exact h (by rw [f,if_neg hn])
    have he : f X y = raw X y := by
      rw [f, if_pos hx] at *
      omega
    rw [he]
    have h₁ := le_raw (X:=X) (y:=y-1) (by omega) (by omega)
    have h₂ := le_raw (X:=X+1) (y:=y) (by omega) (by omega)
    have h₃ := le_raw (X:=X) (y:=y+1) (by omega) (by omega)
    have h₄ := le_raw (X:=X-1) (y:=y) (by omega) (by omega)
    unfold raw at *
    linarith only [h₁,h₂,h₃,h₄]

lemma super_lap (m x y : ℤ) (hy : 1 ≤ y) : lap (potential m) (x,y) ≤ 0 := by
  simpa [lap,potential,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using
    harmonic_le (x+m) y hy

lemma cost_pos (m : ℤ) (p : Site) : 0 ≤ cost m p := by
  unfold cost
  split
  · rename_i h
    nlinarith [sq_le_sq₀ (by omega : 0 ≤ p.2) (by omega : 0 ≤ p.1 + m) |>.mpr h.2]
  · exact le_rfl

lemma south_cost (m x y : ℤ) (hy : 1 ≤ y) :
    f (x+m) (y-1) - f (x+m) y ≤ cost m (x,y) := by
  by_cases hz : f (x+m) y = 0
  · rw [hz,sub_zero]
    exact (nonpos _ _).trans (cost_pos _ _)
  have hx : 0 < x+m := by by_contra hn; exact hz (by rw [f,if_neg hn])
  have hdrop : f (x+m) (y-1) - f (x+m) y ≤ 3*((x+m)^2-y*(y-1)) := by
    have he : f (x+m) (y-1) ≤ raw (x+m) (y-1) := le_raw (by omega) (by omega)
    have hr : f (x+m) y = raw (x+m) y := by rw [f,if_pos hx] at *; omega
    rw [hr]
    unfold raw at *
    linarith only [he]
  simp only [cost]
  split
  · exact hdrop
  · have he : x+m ≤ y-1 := by omega
    nlinarith [(sq_le_sq₀ hx.le (by omega : 0 ≤ y-1)).mpr he]

lemma cost_bound (m x y : ℤ) (hy : 1 ≤ y) :
    allowance (potential m) (x,y) ≤ cost m (x,y) := by
  have he := step_down (x+m) (show 0 ≤ y by omega)
  have hw := step_down (x+m-1) (show 0 ≤ y by omega)
  rw [sub_add_cancel] at hw
  have hd := south_cost m x y hy
  have hp := cost_pos m (x,y)
  simp only [allowance,potential,Prod.fst_add,Prod.snd_add,add_zero, max_le_iff,
    show y + -1 = y-1 by omega, show x+1+m = x+m+1 by omega, show x+ -1+m = x+m-1 by omega]
  exact ⟨⟨⟨hp,hd⟩,by linarith⟩,by linarith⟩

def diagonal (m : ℤ) (d : ℕ) : Finset Site :=
  (range (d/2)).image fun i : ℕ => ((d:ℤ)-(i+1:ℤ)-m,(i+1:ℤ))

def triangleCost (m : ℤ) : ℕ → Finset Site
  | 0 => ∅
  | k+1 => triangleCost m k ∪ diagonal m (2*k+1) ∪ diagonal m (2*k+2)

lemma covers (m : ℤ) (k : ℕ) (x y : ℤ) (hy : 1 ≤ y) (hx : y ≤ x+m)
    (ht : x+m+y ≤ 2*(k:ℤ)) : (x,y) ∈ triangleCost m k := by
  have hd (d : ℕ) (he : x+m+y = d) : (x,y) ∈ diagonal m d := by
    exact mem_image.mpr ⟨(y-1).toNat,mem_range.mpr (by omega),Prod.ext (by dsimp;omega) (by dsimp;omega)⟩
  induction k with
  | zero => omega
  | succ k ih =>
    rw [triangleCost,mem_union,mem_union]
    by_cases h : x+m+y ≤ 2*(k:ℤ)
    · exact Or.inl (Or.inl (ih h))
    by_cases h' : x+m+y = ↑(2*k+1)
    · exact Or.inl (Or.inr (hd _ h'))
    · exact Or.inr (hd _ (by omega))

lemma sum_diag (m : ℤ) (d : ℕ) :
    2 * ∑ p ∈ diagonal m d, cost m p =
      3 * ((d/2:ℕ) : ℤ) * (2*(d:ℤ)^2 - (2*(d:ℤ)-1)*(((d/2:ℕ):ℤ)+1)) := by
  have hi : Set.InjOn (fun i : ℕ => ((d:ℤ)-(i+1:ℤ)-m,(i+1:ℤ))) ↑(range (d/2)) := by
    intro i _ j _ he
    have := congrArg Prod.snd he
    dsimp at this
    omega
  have he (i : ℕ) (h : i ∈ range (d/2)) :
      cost m ((d:ℤ)-(i+1:ℤ)-m,(i+1:ℤ)) =
        3*(d:ℤ)^2 - 3*(2*(d:ℤ)-1)*((i:ℤ)+1) := by
    have := mem_range.mp h
    simp only [cost]
    rw [if_pos (by omega)]
    ring
  rw [diagonal,sum_image hi,sum_congr rfl he,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,← Finset.mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hs (k : ℕ) : (∑ i ∈ range k, (i:ℤ))*2 = (k:ℤ)*((k:ℤ)-1) := by
    cases k with
    | zero => simp
    | succ k =>
      have h := congrArg (Nat.cast : ℕ → ℤ) (sum_range_id_mul_two (k+1))
      rw [Nat.cast_mul, Nat.cast_mul,Nat.cast_sub (by omega)] at h
      push_cast at h ⊢
      exact h
  linear_combination -3 * (2*(d:ℤ)-1) * hs (d/2)

lemma union_le (m : ℤ) (A B : Finset Site) :
    ∑ p ∈ A ∪ B, cost m p ≤ ∑ p ∈ A, cost m p + ∑ p ∈ B, cost m p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => cost_pos m p)

lemma total_cost (m : ℤ) (k : ℕ) :
    ∑ p ∈ triangleCost m k, cost m p ≤ 3*(k:ℤ)^4 := by
  induction k with
  | zero => simp [triangleCost]
  | succ k ih =>
    rw [triangleCost]
    apply (union_le _ _ _).trans
    apply (add_le_add_left (union_le _ _ _) _).trans
    have h₁ := sum_diag m (2*k+1)
    have h₂ := sum_diag m (2*k+2)
    rw [show (2*k+1)/2=k by omega] at h₁
    rw [show (2*k+2)/2=k+1 by omega] at h₂
    have ha :
        (∑ p ∈ diagonal m (2*k+1), cost m p) + (∑ p ∈ diagonal m (2*k+2), cost m p) =
          3*(k.succ:ℤ)^4 - 3*(k:ℤ)^4 := by
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      rw [mul_add,h₁,h₂]
      push_cast
      ring
    linarith

lemma geometry {m T : ℕ} (hm : 0 < m) (done : atAxis T)
    (avoid : ∀ i ≤ T, (st i).pos.1 ≠ (m : ℤ)) {x y : ℤ}
    (h : (x,y) ∈ activeSites T) : 1 ≤ y ∧ x+y ≤ m := by
  obtain ⟨i,hi,hp⟩ := mem_image.mp h
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  have hh := altitude i
  change ¬ (st i).pos.2 = 0 at ha
  have hy : (st i).pos.2 = y := congrArg Prod.snd hp
  have hy' : y = ((y-1).toNat : ℤ) + 1 := by omega
  have seen : visited T (x, ((y-1).toNat : ℤ)+1) := ⟨i,mem_range.mp hi,by rw [hp,← hy']⟩
  obtain ⟨j,hj,hpos⟩ := diagonalLanding done _ seen
  have hlt : (st j).pos.1 < (m:ℤ) := by
    by_contra! hge
    obtain ⟨k,hk,hkm⟩ := crosses (by omega : 1 ≤ (m : ℤ)) hge
    exact avoid k (by omega) hkm
  rw [hpos] at hlt
  dsimp at hlt
  omega

lemma budget {m T : ℕ} (hm : 0 < m) (done : atAxis T)
    (avoid : ∀ i ≤ T, (st i).pos.1 ≠ (m : ℤ)) :
    ∑ p ∈ activeSites T, allowance (potential m) p ≤ 3 * (m:ℤ)^4 := by
  have hg := @geometry m T hm done avoid
  calc
    _ ≤ ∑ p ∈ activeSites T, cost m p := by
      apply sum_le_sum
      rintro ⟨x,y⟩ hp
      exact cost_bound _ _ _ (hg hp).1
    _ = ∑ p ∈ (activeSites T).filter (fun p => p.2 ≤ p.1 + (m:ℤ)), cost m p := by
      symm
      apply sum_subset (filter_subset _ _)
      intro p hp hnot
      simp only [mem_filter,hp,true_and] at hnot
      simp [cost,hnot]
    _ ≤ ∑ p ∈ triangleCost m m, cost m p := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => cost_pos _ _)
      rintro ⟨x,y⟩ hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      have ⟨hy,hxy⟩ := hg ha
      exact covers _ _ _ _ hy hb (by omega)
    _ ≤ _ := total_cost _ _

lemma completed {m T : ℕ} (hm : 0 < m) (done : atAxis T)
    (avoid : ∀ i ≤ T, (st i).pos.1 ≠ (m : ℤ)) :
    Nat.count atAxis (T+1) ≤ m^2 := by
  have hb := visitedBound (potential m) T done (by
    rintro ⟨x,y⟩ hp
    exact super_lap _ _ _ (geometry hm done avoid hp).1)
  have hc := hb.trans (budget hm done avoid)
  have hz : ∑ i ∈ floorTimes (T+1), potential m (st i).pos = 0 := by
    apply sum_eq_zero
    intro i hi
    have ha : (st i).pos.2 = 0 := (mem_filter.mp hi).2
    simp [potential,ha,f,raw]
  have hstart : potential m (0,1) = -3*(m:ℤ)^2 := by
    have hm' : (0:ℤ) < m := by omega
    simp [potential, f, raw, hm']
    <;> nlinarith
  have hcard : (floorTimes (T+1)).card = Nat.count atAxis (T+1) :=
    (Nat.count_eq_card_filter_range _ _).symm
  rw [hz,hcard,hstart] at hc
  have hr : (Nat.count atAxis (T+1) : ℤ) ≤ (m:ℤ)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 3*(m:ℤ)^2)
    linarith only [hc]
  exact_mod_cast hr

/-- At most m^2 complete landings can precede the first visit to column m. -/
theorem before_east (m : ℕ) (hm : 0 < m) (t : ℕ)
    (avoid : ∀ i < t, (st i).pos.1 ≠ (m : ℤ)) : Nat.count atAxis t ≤ m^2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : atAxis t
    · exact completed hm h (fun i hi => avoid i (by omega))
    · rw [Nat.count_succ, if_neg h, add_zero]
      exact ih (fun i hi => avoid i (by omega))

end A402155East

theorem OMA.solution : OMA.R_oeis_a402155_R1_H3_R1.H1 := by
  intro m hm t h
  by_contra! ha
  have hb := A402155East.before_east m hm t ha
  change m * (m+1) ≤ Nat.count A402155Work.atAxis t at h
  nlinarith

