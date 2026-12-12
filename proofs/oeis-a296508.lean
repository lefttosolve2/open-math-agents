import OMAStatements.S_oeis_a296508

/-!
# Ordered charges for A296508

Credit: @SML1988. The source problem is https://oeis.org/A296508.

At a diagonal cut, the layer width is the signed count of retained legs up to
the cut. A rising step pushes an odd label. At the first return to the old
depth, the stack has exactly the previous labels below that push, so the
return identifies the numerical partner. The cells in between form an
interval. Its reflected wings contribute first at the corresponding peaks,
with a single central cell when the interval reaches zero.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/oeis-a351824.lean (via LTS Wiki)
-- The width and layer interval arguments are adapted to the definitions here.
-- The floor-difference argument originally used the A249351 formalization
-- (PR 64042). The version below applies Nat.succ_div directly.
namespace OMA.S_oeis_a296508

def cut (n q : ℕ) := Nat.findGreatest (fun j => q<side n j) n

/-- Advancing the row index by one creates a cell precisely on a retained leg.
The successor-division identity handles both possible remainders. -/
lemma side_delta (n j : ℕ) (hn : 1 ≤ n) :
    (side n j : ℤ) - (side (n - 1) j : ℤ) = ((if retained n j then 1 else 0 : ℕ) : ℤ) := by
  unfold side retained
  set t := j*(j+1)/2
  rcases lt_trichotomy t n with h | rfl | h
  · rw [if_pos h.le, if_pos (show t ≤ n-1 by omega)]
    simp only [h.le, true_and,
      show n-t = n-1-t+1 by omega, Nat.succ_div]
    split <;> omega
  · simp [show ¬ t ≤ t-1 by omega]
  · simp [h.not_ge, show ¬ t ≤ n-1 by omega]

def eps (i : ℕ) : ℤ := if i%2=0 then 1 else -1
def extent (n j q : ℕ) : ℤ := (side n j-q : ℕ)

theorem path_eq (n M q : ℕ) :
  pathX n M q=(∑ i ∈ Finset.range M, eps i*extent n (i+1) q)-
    (if M%2=1 then extent n (M+1) q else 0) := by
  induction M with
  | zero => simp [pathX]
  | succ i ih =>
    change (∑ k ∈ Finset.range (i+1), if k%2=0 then extent n (k+1) q-extent n (k+2) q else 0)=_
    simp only [Finset.sum_range_succ]
    change pathX n i q + _ = _
    rw [ih]
    by_cases e : i%2=0
    · simp [e,eps,show (i+1)%2=1 by omega]; ring
    · simp [eps,show i%2=1 by omega,show (i+1)%2=0 by omega]; ring

theorem tri_next (j : ℕ) : tri (j+1)=tri j+j+1 := by
  unfold tri
  have e : (j+1)*(j+1+1)=j*(j+1)+2*(j+1) := by ring
  rw [e]; omega

theorem tri_ge (j : ℕ) : j ≤ tri j := by
  induction j with
  | zero => decide
  | succ j ih => rw [tri_next]; omega

theorem side_tail {m n : ℕ} (h : m ≤ n) : side m (n+1)=0 := by
  have hi := tri_ge (n+1)
  exact if_neg (show ¬tri (n+1) ≤ m by omega)

theorem coord (n q : ℕ) (hn : 1 ≤ n) :
    width n q=∑ i ∈ Finset.range n,
      if retained n (i+1) ∧ q<side n (i+1) then eps i else 0 := by
  rw [width,path_eq,path_eq]
  simp only [extent,side_tail (le_refl n),side_tail (Nat.sub_le n 1),Nat.zero_sub,Nat.cast_zero,
    ite_self,sub_zero,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd := side_delta n (i+1) hn
  by_cases h : retained n (i+1)
  · rw [if_pos h] at hd
    by_cases hh : q<side n (i+1)
    · rw [if_pos ⟨h,hh⟩,←mul_sub]
      have eql : (((side n (i+1)-q : ℕ) : ℤ)-((side (n-1) (i+1)-q : ℕ) : ℤ))=1 := by omega
      rw [eql,mul_one]
    · simp [hh,show side n (i+1)-q=0 by omega,show side (n-1) (i+1)-q=0 by omega]
  · rw [if_neg h] at hd
    have eq : side n (i+1)=side (n-1) (i+1) := by omega
    rw [if_neg (fun t => h t.1),eq,sub_self]

theorem side_strict {n j : ℕ} (hj : 0<j) (ht : tri j ≤ n) : side n (j+1)<side n j := by
  by_cases h : tri (j+1) ≤ n
  · simp [side,ht,h]
    let v := (n-tri (j+1))/(j+1)
    have bound : (j+1)*v ≤ n-tri (j+1) := Nat.mul_div_le _ _
    have lo : v+1 ≤ (n-tri j)/j := by
      apply (Nat.le_div_iff_mul_le hj).2
      rw [tri_next] at bound h
      nlinarith [Nat.sub_add_cancel h,Nat.sub_add_cancel ht]
    change (n-tri (j+1))/(j+1) < (n-tri j)/j
    exact lo
  · simp [side,ht,h]

theorem side_compare {j k n : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : side n k ≤ side n j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    by_cases ht : tri k ≤ n
    · exact (side_strict (hj.trans h) ht).le.trans ih
    · rw [show side n (k+1) = 0 from if_neg (show ¬ tri (k+1) ≤ n by rw [tri_next]; omega)]
      exact Nat.zero_le _

def increment (n j : ℕ) : ℤ := if retained n j then eps (j-1) else 0
def depth (n t : ℕ) : ℤ := ∑ i ∈ Finset.range t, increment n (i+1)
theorem cut_le (n q : ℕ) : cut n q ≤ n := Nat.findGreatest_le n

theorem in_cut {n j q : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) : j ≤ cut n q ↔ q < side n j := by
  constructor
  · intro h
    have z : cut n q≠0 := by omega
    have hit : q<side n (cut n q) := Nat.findGreatest_of_ne_zero (P:=fun j=>q<side n j) (n:=n) rfl z
    exact lt_of_lt_of_le hit (side_compare hj h)
  · exact Nat.le_findGreatest (P:=fun j=>q<side n j) hn

theorem width_cut (n q : ℕ) (hn : 1 ≤ n) : width n q=depth n (cut n q) := by
  rw [coord _ _ hn,depth]
  have hsub : Finset.range (cut n q) ⊆ Finset.range n := Finset.range_mono (cut_le _ _)
  have small : (∑ i ∈ Finset.range (cut n q), if retained n (i+1) ∧ q<side n (i+1) then eps i else 0)
      =∑ i ∈ Finset.range (cut n q),increment n (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hh : i < cut n q := Finset.mem_range.1 hi
    have ok := (in_cut (n:=n) (q:=q) (j:=i+1) (by omega) (by have h:=cut_le n q;omega)).mp (by omega)
    simp only [ok,and_true,increment,Nat.add_sub_cancel]
  rw [←small]
  symm
  apply Finset.sum_subset hsub
  intro i hi ho
  simp only [Finset.mem_range] at hi ho
  have bad : ¬q<side n (i+1) := fun h=>ho (show i< cut n q from (in_cut (by omega) (by omega)).2 h)
  simp [bad]

theorem cut_outer {n j : ℕ} (hj : 1 ≤ j) (ht : tri j ≤ n) : cut n (side n j)=j-1 := by
  have hi := tri_ge j
  have up : ¬j ≤ cut n (side n j) := fun e=>(lt_irrefl _) ((in_cut hj (by omega)).1 e)
  by_cases hj₁ : 1<j
  · have hh : tri (j-1) ≤ n := by have ex := tri_next (j-1); rw [Nat.sub_add_cancel hj] at ex; omega
    have hlt := side_strict (n:=n) (j:=j-1) (by omega) hh
    rw [Nat.sub_add_cancel hj] at hlt
    have lo := (in_cut (by omega : 1 ≤ j-1) (by omega)).2 hlt
    omega
  · omega

/-- Each column in leg j has the same cut index, from the inner column to the last occupied one. -/
theorem cut_at {n j q : ℕ} (hj : 1 ≤ j) (lo : side n (j+1) ≤ q) (hi : q < side n j)
    (hn : j ≤ n) : cut n q = j := by
  have le := (in_cut hj hn).2 hi
  by_contra! ne
  have bound := cut_le n q
  exact (not_lt_of_ge lo) ((in_cut (n:=n) (j:=j+1) (q:=q) (by omega) (by omega)).1 (by omega))

theorem depth_next (n j : ℕ) : depth n (j+1)=depth n j+increment n (j+1) :=
  Finset.sum_range_succ _ j

def hit (n j : ℕ) : ℤ := if j∣n then 1 else 0

theorem odd_ret (n k : ℕ) (h : tri (2*k+1) ≤ n) : retained n (2*k+1) ↔ (2*k+1)∣n := by
  have t : tri (2*k+1)=(2*k+1)*(k+1) := by
    unfold tri
    have eq : (2*k+1)*(2*k+1+1)=2*((2*k+1)*(k+1)) := by ring
    rw [eq]; omega
  change (_ ∧ (2*k+1)∣n-tri (2*k+1)) ↔ _
  rw [and_iff_right h, Nat.dvd_sub_iff_left h (t ▸ dvd_mul_right (2*k+1) (k+1))]

theorem even_ret (n k : ℕ) (hk : 0<k) (h : tri (2*k) ≤ n) :
    retained n (2*k) ↔ k∣n ∧ ¬2*k∣n := by
  have t : tri (2*k)=k*(2*k+1) := by
    unfold tri; rw [show 2*k*(2*k+1)=2*(k*(2*k+1)) by ring]; omega
  change (_ ∧ (2*k)∣n-tri (2*k)) ↔ _
  rw [and_iff_right h,t]
  by_cases hd : k∣n
  · obtain ⟨m,rfl⟩ := hd
    have le : 2*k+1 ≤ m := (Nat.le_of_mul_le_mul_left (t ▸ h) hk)
    rw [←Nat.mul_sub,show 2*k=k*2 by ring]
    simp only [Nat.mul_dvd_mul_iff_left hk,dvd_mul_right]
    change (2 ∣ m-(k*2+1)) ↔ (True ∧ ¬2 ∣ m)
    have hx := Nat.sub_add_cancel (by omega : k*2+1 ≤ m)
    generalize m-(k*2+1)=z at hx ⊢
    simp only [true_and, Nat.dvd_iff_mod_eq_zero]
    omega
  · simp only [hd,false_and,iff_false]
    intro e
    have ee := dvd_trans (dvd_mul_left k 2) e
    exact hd ((Nat.dvd_sub_iff_left (t ▸ h) (dvd_mul_right k (2*k+1))).mp ee)

theorem increment_repr (n j : ℕ) (hj : 1 ≤ j) (ht : tri j ≤ n) :
    increment n j=hit n j-(if j%2=0 then hit n (j/2) else 0) := by
  rcases Nat.even_or_odd j with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [show k+k=2*k by omega] at *
    rw [increment,if_congr (even_ret n k (by omega) ht) rfl rfl]
    simp only [eps,show (2*k-1)%2=1 by omega,show (2*k)%2=0 by omega,
      show 2*k/2=k by omega,hit]
    have imp : 2*k∣n → k∣n := dvd_trans (dvd_mul_left k 2)
    split_ifs <;> first | omega | tauto
  · rw [increment,if_congr (odd_ret n k ht) rfl rfl]
    simp [eps,hit,show (2*k+1)%2=1 by omega]

def divcount (n t : ℕ) : ℤ := ∑ i ∈ Finset.range t, hit n (i+1)
theorem divstep (n t : ℕ) : divcount n (t+1)=divcount n t+hit n (t+1) := Finset.sum_range_succ _ _

/-- The signed count up to t counts exactly the divisors in (t/2, t]. -/
theorem depthFormula {n t : ℕ} (h : tri t ≤ n) : depth n t=divcount n t-divcount n (t/2) := by
  induction t with
  | zero => simp [depth,divcount]
  | succ t ih =>
    have ih' := ih (by rw [tri_next] at h; omega)
    rw [depth_next,divstep,ih']
    rw [increment_repr _ _ (by omega) h]
    by_cases e : (t+1)%2=0
    · rw [if_pos e,show (t+1)/2=t/2+1 by omega,divstep]; ring
    · rw [if_neg e,show (t+1)/2=t/2 by omega]; ring

theorem divmono (n : ℕ) : Monotone (divcount n) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [divstep]
  dsimp [hit]; split <;> omega

theorem depthNN (n t : ℕ) : 0 ≤ depth n t := by
  induction t with
  | zero => simp [depth]
  | succ t ih =>
    by_cases h : tri (t+1) ≤ n
    · rw [depthFormula h]
      exact sub_nonneg.2 (divmono n (by omega))
    · have bad : ¬retained n (t+1) := fun h' => h h'.1
      simpa [depth_next,increment,bad] using ih

/-- The next index at which the birth level has disappeared, with n+1
for a layer passing through the center. -/
noncomputable def stop (n j : ℕ) := sInf {e : ℕ | j<e ∧ (e=n+1 ∨ depth n e ≤ depth n (j-1))}

theorem stopSpec {n j : ℕ} (hj : j ≤ n) :
    j< stop n j ∧ stop n j ≤ n+1 ∧
    (stop n j=n+1 ∨ depth n (stop n j) ≤ depth n (j-1)) := by
  let s : Set ℕ := {e | j<e ∧ (e=n+1 ∨ depth n e ≤ depth n (j-1))}
  have he : n+1∈s := ⟨by omega,Or.inl rfl⟩
  have hs := Nat.sInf_mem (⟨n+1,he⟩ : s.Nonempty)
  exact ⟨hs.1,Nat.sInf_le he,hs.2⟩

theorem beforeStop {n j t : ℕ} (h : j<t) (he : t< stop n j) : depth n (j-1)< depth n t := by
  by_contra! bad
  have early : stop n j ≤ t := Nat.sInf_le (show t∈{e : ℕ | j<e ∧
    (e=n+1 ∨ depth n e ≤ depth n (j-1))} from ⟨h,Or.inr bad⟩)
  omega

theorem cutOuterWidth {n j : ℕ} (h : 1 ≤ j) (ht : tri j ≤ n) :
    width n (side n j)=depth n (j-1) := by
  have hi := tri_ge j
  rw [width_cut _ _ (by omega),cut_outer h ht]

theorem cutInnerWidth {n j : ℕ} (h : 1 ≤ j) (ht : tri j ≤ n) :
    width n (side n j-1)=depth n j := by
  have le := (tri_ge j).trans ht
  have hs := side_strict h ht
  rw [width_cut _ _ (by omega), cut_at h (by omega) (by omega) le]

theorem oddDepth {n j : ℕ} (hj : 1 ≤ j) (odd : j%2=1) (h : retained n j) :
    depth n j=depth n (j-1)+1 := by
  have eq := depth_next n (j-1)
  rw [Nat.sub_add_cancel hj] at eq
  simpa only [increment,if_pos h,eps,if_pos (show (j-1)%2=0 by omega)] using eq

theorem stopDrops {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) (ho : j%2=1) (act : retained n j)
    (hreal : stop n j ≤ n) : retained n (stop n j) ∧ stop n j%2=0 ∧
    depth n (stop n j-1) = depth n j := by
  obtain ⟨lo,_,e|drop⟩ := stopSpec hn
  · omega
  have hp : depth n (j-1)< depth n (stop n j-1) := by
    rcases eq_or_lt_of_le (by omega : j ≤ stop n j-1) with eq|lt
    · rw [←eq,oddDepth hj ho act]; omega
    · exact beforeStop lt (by omega)
  have hh := depth_next n (stop n j-1)
  rw [Nat.sub_add_cancel (by omega)] at hh
  by_cases live : retained n (stop n j)
  · refine ⟨live,?_⟩
    rw [oddDepth hj ho act]
    simp only [increment,if_pos live,eps] at hh
    split at hh <;> omega
  · simp [increment,live] at hh; omega

theorem run_eq {n j : ℕ} (hj : 1 ≤ j) (odd : j%2=1) (act : retained n j) :
    runCells n j=Finset.Ico (side n (stop n j)) (side n j) := by
  have ht : tri j ≤ n := act.1
  have hi := tri_ge j
  have hn : j ≤ n := by omega
  have npos : 1 ≤ n := by omega
  obtain ⟨se,sb,sd⟩ := stopSpec hn
  have positive := side_strict hj ht
  ext q
  rw [runCells,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨hq,all⟩
    refine ⟨?_,hq⟩
    by_contra! small
    rcases sd with e | hd
    · rw [e,side_tail (le_refl n)] at small; omega
    · have real : stop n j ≤ n := by
        by_contra! h
        have e : stop n j=n+1 := by omega
        rw [e,side_tail (le_refl n)] at small; omega
      obtain ⟨ret,_⟩ := stopDrops hj hn odd act real
      have le := side_compare (n:=n) hj se.le
      have h := all (side n (stop n j)-1) (Finset.mem_Ico.2 ⟨by omega,by omega⟩)
      rw [cutOuterWidth hj ht,cutInnerWidth (by omega) ret.1] at h
      omega
  · rintro ⟨hlo,hhi⟩
    refine ⟨hhi,?_⟩
    intro z hz
    obtain ⟨hzq,hzj⟩ := Finset.mem_Ico.1 hz
    rw [cutOuterWidth hj ht,width_cut n z npos]
    have dj := (in_cut hj hn).2 hzj
    have lt : cut n z< stop n j := by
      by_contra! ee
      have cn := cut_le n z
      have bad := (in_cut (q:=z) (n:=n) (j:=stop n j) (by omega) (by omega)).1 ee
      omega
    rcases eq_or_lt_of_le dj with e|e
    · rw [←e,oddDepth hj odd act]; omega
    · exact beforeStop e lt

/-- Each live odd label contributes one unit to the current layer depth. -/
theorem open_length (n t : ℕ) : ((openLabels n t).length : ℤ) = depth n t := by
  induction t with
  | zero => simp [openLabels,depth]
  | succ t ih =>
    have pos := depthNN n (t+1)
    rw [depth_next] at pos ⊢
    rw [openLabels]
    simp only [increment,eps,Nat.add_sub_cancel] at pos ⊢
    split_ifs at pos ⊢ <;> (try simp only [List.length_cons,List.length_tail]) <;> omega

theorem time_bound {n t x : ℕ} (hx : x ∈ openLabels n t) : x ≤ t := by
  induction t with
  | zero => simp [openLabels] at hx
  | succ t ih =>
    rw [openLabels] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | old
      · exact le_rfl
      · exact Nat.le_succ_of_le (ih old)
    · exact Nat.le_succ_of_le (ih (List.mem_of_mem_tail hx))
    · exact Nat.le_succ_of_le (ih hx)

/-- Before the first return, j and all older labels remain a suffix of the stack. -/
theorem live_suffix {n j t : ℕ} (hj : 1 ≤ j) (ho : j%2=1) (a : retained n j)
    (jt : j ≤ t) (before : t < stop n j) :
    ∃ xs, openLabels n t = xs ++ j :: openLabels n (j-1) := by
  induction t, jt using Nat.le_induction with
  | base =>
    have push := openLabels.eq_2 n (j-1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at push
    rw [if_pos a, if_pos (show (j-1)%2=0 by omega)] at push
    exact ⟨[], push⟩
  | succ t le ih =>
    obtain ⟨xs,hx⟩ := ih (by omega)
    rw [openLabels,hx]
    split_ifs with live odd
    · exact ⟨(t+1)::xs,rfl⟩
    · cases xs with
      | cons x ys => exact ⟨ys,rfl⟩
      | nil =>
        have len := open_length n t
        rw [hx, List.nil_append, List.length_cons, Nat.cast_add,
          open_length] at len
        have high := beforeStop (Nat.lt_succ_of_le le) before
        rw [depth_next] at high
        rw [increment,if_pos live,Nat.add_sub_cancel,eps,if_neg odd] at high
        omega
    · exact ⟨xs,rfl⟩

/-- At a real return the suffix fills the whole stack. The next pop therefore
removes precisely j, which identifies the numerical partner with the geometric stop. -/
theorem partner_eq {n j : ℕ} (hj : 1 ≤ j) (ho : j%2=1) (a : retained n j) :
    partner n j=stop n j := by
  have jn := (tri_ge j).trans a.1
  obtain ⟨lo,hi,_⟩ := stopSpec jn
  let S : Set ℕ := {e : ℕ | j<e ∧ (e=n+1 ∨ j∉openLabels n e)}
  have ends : stop n j∈S := by
    refine ⟨lo,?_⟩
    rcases eq_or_lt_of_le hi with e|r
    · exact Or.inl e
    right
    obtain ⟨act,even,height⟩ := stopDrops hj jn ho a (by omega)
    obtain ⟨xs,hx⟩ := live_suffix hj ho a
      (show j ≤ stop n j-1 by omega) (by omega)
    have len := open_length n (stop n j-1)
    rw [hx,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,
      open_length,height,oddDepth hj ho a] at len
    have emp : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have pop := openLabels.eq_2 n (stop n j-1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),if_pos act,
      if_neg (show (stop n j-1)%2 ≠ 0 by omega),hx,emp] at pop
    rw [pop]
    exact fun h => (show ¬ j ≤ j-1 by omega) (time_bound (n:=n) (t:=j-1) h)
  have pe : partner n j∈S := Nat.sInf_mem (⟨_,ends⟩ : S.Nonempty)
  have upper : partner n j ≤ stop n j := Nat.sInf_le ends
  by_contra! e
  obtain ⟨xs,hx⟩ := live_suffix hj ho a pe.1.le (by omega)
  rcases pe.2 with h|h
  · omega
  · simp [hx] at h

def leftPeak (n j : ℕ) : ℤ := -(side n (j+1) : ℤ)
def rightPeak (n j : ℕ) : ℤ := (side n j : ℤ)

theorem mem_legList {n j : ℕ} : j ∈ legList n ↔ 1 ≤ j ∧ tri j ≤ n := by
  unfold legList
  rw [List.mem_range'_1]
  have mt : Monotone tri := monotone_nat_of_le_succ (fun k => by rw [tri_next]; omega)
  have hi : tri (legs n) ≤ n :=
    Nat.findGreatest_spec (P := fun i => tri i ≤ n) (m:=0) (Nat.zero_le n) (by simp [tri])
  constructor
  · rintro ⟨lo,up⟩
    exact ⟨lo, (mt (by omega : j ≤ legs n)).trans hi⟩
  · rintro ⟨lo,h⟩
    have h' : j ≤ legs n := Nat.le_findGreatest ((tri_ge j).trans h) h
    exact ⟨lo,by omega⟩

theorem mem_oddLegs {n j : ℕ} :
    j ∈ oddLegs n ↔ (1 ≤ j ∧ tri j ≤ n) ∧ j%2=1 := by
  simp [oddLegs, mem_legList]

theorem mem_evenLegs {n j : ℕ} :
    j ∈ evenLegs n ↔ (1 ≤ j ∧ tri j ≤ n) ∧ j%2=0 := by
  simp [evenLegs, mem_legList]

theorem peaks_eq (n : ℕ) : peaks n =
    (oddLegs n).map (leftPeak n) ++ ((evenLegs n).map (rightPeak n)).reverse := by
  have pl : (legList n).filter (fun j => decide (0 < (leftEdge n j).rise)) = oddLegs n := by
    apply List.filter_congr
    intro j hj
    obtain ⟨jp,ht⟩ := mem_legList.mp hj
    have h := side_strict jp ht
    by_cases ho : j%2=1 <;> simp [leftEdge,ho] <;> omega
  have pr : (legList n).filter (fun j => decide (0 < (mirrorEdge (leftEdge n j)).rise)) =
      evenLegs n := by
    apply List.filter_congr
    intro j hj
    obtain ⟨jp,ht⟩ := mem_legList.mp hj
    have h := side_strict jp ht
    by_cases ho : j%2=1
    · simp [leftEdge,mirrorEdge,ho]
      omega
    · simp [leftEdge,mirrorEdge,show j%2=0 by omega]
      omega
  simp only [peaks,boundaryEdges,List.filter_append,List.map_append,List.filter_map,
    List.filter_reverse,List.map_reverse,List.map_map,Function.comp_def]
  rw [pl,pr]
  simp only [leftEdge,mirrorEdge,neg_neg]
  rfl

theorem peak_cases {n : ℕ} {z : ℤ} :
    z ∈ peaks n ↔ (∃ j ∈ oddLegs n, leftPeak n j = z) ∨
      (∃ j ∈ evenLegs n, rightPeak n j = z) := by
  simp [peaks_eq]

theorem left_strict {n i j : ℕ} (ij : i<j) (hj : j ∈ oddLegs n) :
    leftPeak n i < leftPeak n j := by
  obtain ⟨⟨jp,jt⟩,_⟩ := mem_oddLegs.mp hj
  have h := side_strict jp jt
  have h' := side_compare (n:=n) (j:=i+1) (k:=j) (by omega) (by omega)
  unfold leftPeak
  omega

theorem right_strict {n i j : ℕ} (ij : i<j) (hi : i ∈ evenLegs n) :
    rightPeak n j < rightPeak n i := by
  obtain ⟨⟨ip,it⟩,_⟩ := mem_evenLegs.mp hi
  have h := side_strict ip it
  have h' := side_compare (n:=n) (j:=i+1) (k:=j) (by omega) (by omega)
  unfold rightPeak
  omega

theorem peak_order (n : ℕ) : (peaks n).Pairwise (· < ·) := by
  rw [peaks_eq,List.pairwise_append]
  have pw : (legList n).Pairwise (· < ·) := List.pairwise_lt_range' 1 (by decide)
  refine ⟨List.pairwise_map.mpr ?_, List.pairwise_reverse.mpr (List.pairwise_map.mpr ?_), ?_⟩
  · apply (pw.filter (fun j => decide (j%2=1))).imp_of_mem
    exact fun _ hj ij => left_strict ij hj
  · apply (pw.filter (fun j => decide (j%2=0))).imp_of_mem
    exact fun hi _ ij => right_strict ij hi
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    obtain ⟨⟨jp,jt⟩,_⟩ := mem_evenLegs.mp hj
    have h := side_strict jp jt
    unfold leftPeak rightPeak
    omega

theorem leftPeak_mem {n j : ℕ} (h : j ∈ oddLegs n) : leftPeak n j ∈ peaks n :=
  peak_cases.mpr (.inl ⟨j,h,rfl⟩)

theorem rightPeak_mem {n j : ℕ} (h : j ∈ evenLegs n) : rightPeak n j ∈ peaks n :=
  peak_cases.mpr (.inr ⟨j,h,rfl⟩)

/-- Before this odd leg's peak, the path has no peak in its open horizontal extent. -/
theorem before_leftPeak {n j : ℕ} {w : ℤ} (_hj : j ∈ oddLegs n)
    (hw : w ∈ peaks n) (hlt : w < leftPeak n j) : w ≤ -(side n j : ℤ) := by
  rcases peak_cases.mp hw with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · have lt : i < j := by
      by_contra! bad
      have h := side_compare (n:=n) (j:=j+1) (k:=i+1) (by omega) (by omega)
      unfold leftPeak at hlt
      omega
    have h := side_compare (n:=n) (j:=i+1) (k:=j) (by omega) (by omega)
    unfold leftPeak
    omega
  · unfold leftPeak rightPeak at hlt
    omega

theorem leftPeak_width {n j : ℕ} (hj : 1 ≤ j) (ht : tri j ≤ n) :
    width n (side n (j+1)) = depth n j := by
  have le := (tri_ge j).trans ht
  rw [width_cut _ _ (by omega), cut_at hj le_rfl (side_strict hj ht) le]

open Finset

theorem births_eq_labels (n : ℕ) : geometricBirths n = labels n := by
  ext j
  simp only [geometricBirths,labels,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨jp,jn⟩,rise⟩
    have ht : tri j ≤ n := by
      by_contra! bad
      have z : side n j = 0 := if_neg (not_le.mpr bad)
      simp [z] at rise
    rw [cutOuterWidth jp ht,cutInnerWidth jp ht] at rise
    have step := depth_next n (j-1)
    rw [Nat.sub_add_cancel jp] at step
    by_cases act : retained n j
    · refine ⟨⟨jp,jn⟩,?_,act⟩
      simp only [increment,if_pos act,eps] at step
      split at step <;> omega
    · simp [increment,act] at step
      omega
  · rintro ⟨⟨jp,jn⟩,ho,act⟩
    refine ⟨⟨jp,jn⟩,?_⟩
    rw [cutOuterWidth jp act.1,cutInnerWidth jp act.1,oddDepth jp ho act]
    omega

theorem touch_of_width {n : ℕ} {z h : ℤ} {s : Finset ℤ} (mem : z ∈ s)
    (height : h = width n z.natAbs) : touches n h s z := by
  refine ⟨mem,?_⟩
  unfold layerCell cornerCell
  congr 1
  unfold width at height
  omega

theorem first_contribution {n : ℕ} {ps : List ℤ} {z z₀ h : ℤ} {s : Finset ℤ}
    (iz : z ∈ ps) (i₀ : z₀ ∈ ps) (t₀ : touches n h s z₀)
    (early : ∀ w ∈ ps, w < z₀ → ¬touches n h s w) :
    contribution n ps z h s = if z = z₀ then s.card else 0 := by
  classical
  by_cases eq : z = z₀
  · subst z
    rw [contribution,if_pos ⟨t₀,early⟩,if_pos rfl]
  · rw [contribution,if_neg ?_,if_neg eq]
    rintro ⟨hz,first⟩
    rcases lt_or_gt_of_ne eq with lt | gt
    · exact early z iz lt hz
    · exact first z₀ i₀ gt t₀

theorem left_first {n j : ℕ} {s : Finset ℤ} {z : ℤ} (hj : j ∈ oddLegs n)
    (hz : z ∈ peaks n) (mem : leftPeak n j ∈ s)
    (lo : ∀ w ∈ s, -(side n j : ℤ) < w) :
    contribution n (peaks n) z (width n (side n j-1)) s =
      if z = leftPeak n j then s.card else 0 := by
  obtain ⟨⟨jp,ht⟩,_⟩ := mem_oddLegs.mp hj
  apply first_contribution hz (leftPeak_mem hj) (touch_of_width mem ?_)
  · intro w hw lt touch
    have := lo w touch.1
    have := before_leftPeak hj hw lt
    omega
  · simpa only [leftPeak,Int.natAbs_neg,Int.natAbs_natCast] using
      (cutInnerWidth jp ht).trans (leftPeak_width jp ht).symm

theorem card_leftWing (s : Finset ℕ) : (leftWing s).card = s.card := by
  apply Finset.card_image_of_injective
  intro x y eq
  change -(x : ℤ) = -(y : ℤ) at eq
  omega

theorem card_rightWing (s : Finset ℕ) : (rightWing s).card = s.card := by
  apply Finset.card_image_of_injective
  intro x y eq
  change (x : ℤ) = (y : ℤ) at eq
  omega

theorem card_whole {s : Finset ℕ} (h₀ : 0 ∈ s) :
    (leftWing s ∪ rightWing s).card = 2 * s.card - 1 := by
  have inter : leftWing s ∩ rightWing s = {0} := by
    ext x
    simp only [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hleft,hright⟩
      obtain ⟨u,hu,eu⟩ := mem_image.mp hleft
      obtain ⟨v,hv,ev⟩ := mem_image.mp hright
      change -(u : ℤ) = x at eu
      change (v : ℤ) = x at ev
      omega
    · rintro rfl
      exact ⟨mem_image.mpr ⟨0,h₀,by simp⟩,mem_image.mpr ⟨0,h₀,by simp⟩⟩
  have h := card_union_add_card_inter (leftWing s) (rightWing s)
  rw [inter,card_singleton,card_leftWing,card_rightWing] at h
  omega

theorem right_first {n j : ℕ} {z : ℤ} (hj : 1 ≤ j) (ho : j%2=1) (act : retained n j)
    (real : stop n j ≤ n) (hz : z ∈ peaks n) :
    contribution n (peaks n) z (width n (side n j-1)) (rightWing (runCells n j)) =
      if z=rightPeak n (stop n j) then (runCells n j).card else 0 := by
  have jn := (tri_ge j).trans act.1
  have lo := (stopSpec (n:=n) (j:=j) jn).1
  obtain ⟨ea,eo,height_eq⟩ := stopDrops hj jn ho act real
  have peak : stop n j ∈ evenLegs n := mem_evenLegs.mpr ⟨⟨by omega,ea.1⟩,eo⟩
  have wl : side n (stop n j) < side n j :=
    (side_compare (n:=n) (j:=j+1) (by omega) (by omega)).trans_lt (side_strict hj act.1)
  have mem : rightPeak n (stop n j) ∈ rightWing (runCells n j) := by
    apply mem_image.mpr
    refine ⟨side n (stop n j),?_,rfl⟩
    rw [run_eq hj ho act]
    exact mem_Ico.mpr ⟨le_rfl,wl⟩
  have height : width n (side n j-1) = width n (rightPeak n (stop n j)).natAbs := by
    rw [cutInnerWidth hj act.1]
    simpa only [rightPeak,Int.natAbs_natCast] using
      height_eq.symm.trans (cutOuterWidth (by omega) ea.1).symm
  rw [←card_rightWing (runCells n j)]
  apply first_contribution hz (rightPeak_mem peak) (touch_of_width mem height)
  intro w hw lt touch
  obtain ⟨q,hq,eq⟩ := mem_image.mp touch.1
  rw [run_eq hj ho act,mem_Ico] at hq
  change (q : ℤ) = w at eq
  unfold rightPeak at lt
  omega

/-- Split the contribution of one birth between its first adjacent peaks.
A layer reaching the center contributes only to the peak on the left. -/
theorem label_charge {n j : ℕ} {z : ℤ} (lab : j ∈ labels n) (hz : z ∈ peaks n) :
    pieceCharge n (peaks n) z j =
      (if z=leftPeak n j then
        (if partner n j ≤ n then pairValue n j (partner n j) else stairs n j) else 0) +
      (if partner n j ≤ n ∧ z=rightPeak n (partner n j) then pairValue n j (partner n j) else 0) := by
  obtain ⟨bounds,ho,act⟩ := mem_filter.mp lab
  obtain ⟨jp,jn⟩ := mem_Icc.mp bounds
  have oil : j ∈ oddLegs n := mem_oddLegs.mpr ⟨⟨jp,act.1⟩,ho⟩
  have lt := (stopSpec (n:=n) (j:=j) jn).1
  have upper := (stopSpec (n:=n) (j:=j) jn).2.1
  have sm := side_strict jp act.1
  have se := side_compare (n:=n) (j:=j+1) (k:=stop n j) (by omega) (by omega)
  have lm : leftPeak n j ∈ leftWing (runCells n j) := by
    apply mem_image.mpr
    refine ⟨side n (j+1),?_,rfl⟩
    rw [run_eq jp ho act]
    exact mem_Ico.mpr ⟨se,sm⟩
  have lower : ∀ w ∈ leftWing (runCells n j), -(side n j : ℤ) < w := by
    intro w hw
    obtain ⟨q,hq,eq⟩ := mem_image.mp hw
    rw [run_eq jp ho act,mem_Ico] at hq
    change -(q : ℤ) = w at eq
    omega
  rw [partner_eq jp ho act]
  unfold pieceCharge
  by_cases real : stop n j ≤ n
  · obtain ⟨ea,_,_⟩ := stopDrops jp jn ho act real
    have ep := side_strict (n:=n) (j:=stop n j) (by omega) ea.1
    have nz : 0 ∉ runCells n j := by rw [run_eq jp ho act,mem_Ico]; omega
    have card : (runCells n j).card = pairValue n j (stop n j) := by
      rw [run_eq jp ho act,Nat.card_Ico,pairValue,stairs,stairs,if_pos act,if_pos ea]
      omega
    rw [pieces,if_neg nz]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [left_first oil hz lm lower,card_leftWing,right_first jp ho act real hz,card]
    simp [real]
  · have tail : stop n j = n+1 := by omega
    have run : runCells n j = Ico 0 (side n j) := by
      rw [run_eq jp ho act,tail,side_tail (le_refl n)]
    have zero : 0 ∈ runCells n j := by rw [run,mem_Ico]; omega
    have whole : ∀ w ∈ leftWing (runCells n j) ∪ rightWing (runCells n j),
        -(side n j : ℤ) < w := by
      intro w hw
      rcases mem_union.mp hw with hl | hr
      · exact lower w hl
      · obtain ⟨q,hq,eq⟩ := mem_image.mp hr
        change (q : ℤ) = w at eq
        omega
    rw [pieces,if_pos zero]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [left_first oil hz (mem_union_left _ lm) whole,card_whole zero,run,Nat.card_Ico]
    simp [real,stairs]
    rw [if_pos act]

theorem label_iff {n i : ℕ} : i ∈ labels n ↔ i ∈ oddLegs n ∧ retained n i := by
  simp only [labels,mem_filter,mem_Icc,mem_oddLegs]
  have le := tri_ge i
  constructor
  · rintro ⟨⟨ip,il⟩,io,ia⟩
    exact ⟨⟨⟨ip,ia.1⟩,io⟩,ia⟩
  · rintro ⟨⟨⟨ip,it⟩,io⟩,ia⟩
    exact ⟨⟨ip,le.trans it⟩,io,ia⟩

theorem partner_even {n j : ℕ} (hj : j ∈ labels n) (real : partner n j ≤ n) :
    partner n j ∈ evenLegs n := by
  obtain ⟨jl,ja⟩ := label_iff.mp hj
  obtain ⟨⟨jp,jt⟩,jo⟩ := mem_oddLegs.mp jl
  rw [partner_eq jp jo ja] at real ⊢
  have jn := (tri_ge j).trans jt
  have hpos := (stopSpec (n:=n) (j:=j) jn).1
  obtain ⟨ha,ho,_⟩ := stopDrops jp jn jo ja real
  exact mem_evenLegs.mpr ⟨⟨by omega,ha.1⟩,ho⟩

theorem left_eq_iff {n i j : ℕ} (hi : i ∈ oddLegs n) (hj : j ∈ oddLegs n) :
    leftPeak n i = leftPeak n j ↔ i=j := by
  constructor
  · intro eq
    rcases lt_trichotomy i j with h | h | h
    · have := left_strict h hj; omega
    · exact h
    · have := left_strict h hi; omega
  · rintro rfl; rfl

theorem right_eq_iff {n i j : ℕ} (hi : i ∈ evenLegs n) (hj : j ∈ evenLegs n) :
    rightPeak n i = rightPeak n j ↔ i=j := by
  constructor
  · intro eq
    rcases lt_trichotomy i j with h | h | h
    · have := right_strict h hi; omega
    · exact h
    · have := right_strict h hj; omega
  · rintro rfl; rfl

theorem left_ne_right {n j e : ℕ} (he : e ∈ evenLegs n) : leftPeak n j ≠ rightPeak n e := by
  obtain ⟨⟨ep,et⟩,_⟩ := mem_evenLegs.mp he
  have := side_strict ep et
  unfold leftPeak rightPeak
  omega

/-- A retained even leg is a downstep, whose matching push immediately follows
the last visit to its finishing height strictly before the downstep. -/
theorem even_has_mate {n e : ℕ} (he : e ∈ evenLegs n) (ha : retained n e) :
    (mates n e).Nonempty := by
  obtain ⟨⟨ep,et⟩,eo⟩ := mem_evenLegs.mp he
  have en := (tri_ge e).trans et
  have dn : depth n e = depth n (e-1) - 1 := by
    have step := depth_next n (e-1)
    rw [Nat.sub_add_cancel ep] at step
    rw [increment,if_pos ha] at step
    simpa only [eps,if_neg (show (e-1)%2≠0 by omega),sub_eq_add_neg] using step
  let i := Nat.findGreatest (fun t => depth n t ≤ depth n e) (e-1)
  have low : depth n i ≤ depth n e := Nat.findGreatest_spec (P:=fun t => depth n t ≤ depth n e)
    (m:=0) (Nat.zero_le _) (by simpa [depth] using depthNN n e)
  have ie : i ≤ e-1 := Nat.findGreatest_le _
  have il : i < e-1 := by
    rcases lt_or_eq_of_le ie with h | h
    · exact h
    · rw [h] at low; omega
  have above (k : ℕ) (ik : i<k) (ke : k≤e-1) : depth n e < depth n k := by
    by_contra! h
    have hk : k ≤ i := Nat.le_findGreatest ke h
    omega
  have rise := above (i+1) (by omega) (by omega)
  have shi : depth n (i+1) ≤ depth n i + 1 := by
    rw [depth_next]
    unfold increment eps
    split_ifs <;> omega
  have eq : depth n i = depth n e := by omega
  have step := depth_next n i
  have ia : retained n (i+1) := by
    by_contra inactive
    simp [increment,inactive] at step
    omega
  have io : (i+1)%2=1 := by
    simp only [increment,if_pos ia,Nat.add_sub_cancel,eps] at step
    split at step <;> omega
  have ib : i+1 ≤ n := by omega
  have hit : stop n (i+1) ≤ e :=
    Nat.sInf_le (show e∈{k : ℕ | i+1<k ∧ (k=n+1 ∨ depth n k ≤ depth n ((i+1)-1))}
      from ⟨by omega,Or.inr (by simpa using eq.ge)⟩)
  obtain ⟨start,upper,ending⟩ := stopSpec (n:=n) (j:=i+1) ib
  have stop_e : stop n (i+1)=e := by
    by_contra bad
    have early := above (stop n (i+1)) (by omega) (by omega)
    rcases ending with tail | drop
    · omega
    · simp only [Nat.add_sub_cancel] at drop
      omega
  refine ⟨i+1,mem_filter.mpr ⟨label_iff.mpr ⟨?_,ia⟩,(partner_eq (by omega) io ia).trans stop_e⟩⟩
  exact mem_oddLegs.mpr ⟨⟨by omega,ia.1⟩,io⟩

theorem odd_charge {n i : ℕ} (hi : i ∈ oddLegs n) :
    charge n (peaks n) (leftPeak n i) = numEntry n i := by
  classical
  obtain ⟨⟨ip,it⟩,io⟩ := mem_oddLegs.mp hi
  let value := if partner n i≤n then pairValue n i (partner n i) else stairs n i
  have terms (j : ℕ) (hj : j ∈ labels n) : pieceCharge n (peaks n) (leftPeak n i) j =
      if j=i then value else 0 := by
    rw [label_charge hj (leftPeak_mem hi)]
    have jl := (label_iff.mp hj).1
    have no : ¬(partner n j≤n ∧ leftPeak n i=rightPeak n (partner n j)) := by
      rintro ⟨p,h⟩
      exact left_ne_right (partner_even hj p) h
    rw [if_neg no,add_zero]
    by_cases ji : j=i
    · subst j; simp [value]
    · simp [ji,show leftPeak n i ≠ leftPeak n j from
        fun eq => ji ((left_eq_iff hi jl).mp eq).symm]
  unfold charge
  rw [births_eq_labels,Finset.sum_congr rfl terms]
  by_cases ha : retained n i
  · have lab := label_iff.mpr ⟨hi,ha⟩
    simp [lab,numEntry,io,value]
    by_cases real : partner n i≤n
    · rw [if_pos real,if_pos ⟨ha,real⟩]
    · rw [if_neg real,if_neg (fun h => real h.2)]
  · have nolab : i ∉ labels n := fun h => ha (label_iff.mp h).2
    simp [nolab,numEntry,io,ha,stairs]

theorem even_charge {n e : ℕ} (he : e ∈ evenLegs n) :
    charge n (peaks n) (rightPeak n e) = numEntry n e := by
  classical
  obtain ⟨⟨ep,et⟩,eo⟩ := mem_evenLegs.mp he
  have en := (tri_ge e).trans et
  have terms (j : ℕ) (hj : j ∈ labels n) : pieceCharge n (peaks n) (rightPeak n e) j =
      if partner n j=e then pairValue n j e else 0 := by
    rw [label_charge hj (rightPeak_mem he)]
    rw [if_neg (left_ne_right (j:=j) he).symm,zero_add]
    by_cases p : partner n j=e
    · simp [p,en]
    · have no : ¬(partner n j≤n ∧ rightPeak n e=rightPeak n (partner n j)) := by
        rintro ⟨b,eq⟩
        exact p ((right_eq_iff he (partner_even hj b)).mp eq).symm
      simp only [if_neg no,if_neg p]
  unfold charge
  rw [births_eq_labels,Finset.sum_congr rfl terms]
  have values : (∑ j ∈ labels n, if partner n j=e then pairValue n j e else 0) =
      ∑ j ∈ mates n e, pairValue n j e := by
    classical
    simp [mates,Finset.sum_filter]
  rw [values]
  have noodd : e%2≠1 := by omega
  by_cases hm : (mates n e).Nonempty
  · simp [numEntry,noodd,hm]
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hm
    have noact : ¬retained n e := fun a => hm (even_has_mate he a)
    simp [numEntry,noodd,empty,stairs,noact]

end OMA.S_oeis_a296508

open OMA.S_oeis_a296508 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296508.main := by
  intro n _
  refine ⟨peak_order n,?_⟩
  let f := charge n (peaks n)
  change (peaks n).map f = _
  rw [peaks_eq,List.map_append,List.map_map,List.map_reverse,List.map_map]
  have left : (oddLegs n).map (f ∘ leftPeak n) = (oddLegs n).map (numEntry n) :=
    List.map_congr_left (fun i hi => odd_charge hi)
  have right : (evenLegs n).map (f ∘ rightPeak n) = (evenLegs n).map (numEntry n) :=
    List.map_congr_left (fun i hi => even_charge hi)
  rw [left,right]
