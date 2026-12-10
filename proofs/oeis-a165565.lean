import OMAStatements.S_oeis_a165565
import Mathlib

namespace OMA.S_oeis_a165565

theorem q0 (d n : ℕ) : seq d n ≤ n := (bounded d n).property

theorem q1 (d n : ℕ) (h : n < d+1) : seq d n = 0 := by
  unfold seq
  rw [bounded, dif_pos h]

theorem q2 (d n : ℕ) (h : d+1 ≤ n) :
    seq d n=n-seq d (seq d (seq d (n-(d+1)))) := by
  change (bounded d n).val = _
  rw [bounded, dif_neg (by omega)]
  rfl

theorem q3 : F 0=0 := q1 0 0 (by decide)

theorem q4 (n : ℕ) : F (n+1)=n+1-F (F (F n)) := by
  simpa [F] using q2 0 (n+1) (by omega)

theorem f_le (n : ℕ) : F n ≤ n := q0 _ _

private theorem adjacent {f : ℕ → ℕ} {a b : ℕ}
    (step : f a ≤ f (a+1) ∧ f (a+1) ≤ f a+1)
    (le : a ≤ b) (up : b ≤ a+1) : f a ≤ f b ∧ f b ≤ f a+1 := by
  rcases eq_or_lt_of_le le with rfl | lt
  · omega
  · obtain rfl : b = a+1 := by omega
    exact step

theorem q5 (n : ℕ) : F n ≤ F (n+1) ∧ F (n+1) ≤ F n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [q4,q3]
    | succ n =>
      obtain ⟨a,b⟩ := ih n (by omega)
      obtain ⟨c,d⟩ := adjacent (ih (F n) (Nat.lt_succ_of_le (f_le _))) a b
      obtain ⟨e,g⟩ := adjacent (ih (F (F n)) (Nat.lt_succ_of_le ((f_le _).trans (f_le _)))) c d
      have u : F (F (F n))≤n := (f_le _).trans ((f_le _).trans (f_le _))
      have v : F (F (F (n+1)))≤n+1 := (f_le _).trans ((f_le _).trans (f_le _))
      have one := q4 n
      have two := q4 (n+1)
      omega

theorem q6 (q : ℕ) : delta q=0 ∨ delta q=1 := by
  cases q with
  | zero => exact Or.inl (by simp [delta])
  | succ q => simp only [delta, Nat.add_sub_cancel]; have := q5 q; omega

theorem q7 : delta 0=0 := by simp [delta]

theorem q8 (q : ℕ) : delta q=1 ↔ Rising F q := by
  have := q6 q
  unfold delta Rising at *
  omega

private theorem q9 {a b e : ℕ} (v : e=0 ∨ e=1) (eq : a=b+e) :
    F a=F b+e*delta a := by
  rcases v with rfl | rfl
  · simp_all
  · subst a
    have := q5 b
    simp [delta]; omega

theorem qa (q : ℕ) : delta (q+1) +
    delta q * delta (F q) * delta (F (F q))=1 := by
  cases q with
  | zero => simp [delta, q4, q3]
  | succ q =>
    let t := q+1
    have a : F t=F q+delta t := by
      have := q5 q
      simp [delta,t]; omega
    have b := q9 (q6 t) a
    have pair : delta t*delta (F t)=0 ∨ delta t*delta (F t)=1 := by
      rcases q6 t with h | h <;> simp [h,q6]
    have c := q9 pair b
    have before := q4 q
    have after := q4 t
    have bounds : F (F (F q))≤q := (f_le _).trans ((f_le _).trans (f_le _))
    have bounds' : F (F (F t))≤t := (f_le _).trans ((f_le _).trans (f_le _))
    change delta (t+1) + delta t * delta (F t) * delta (F (F t)) = 1
    rw [delta, Nat.add_sub_cancel]
    change F t=t-F (F (F q)) at before
    rcases q6 t with d | d <;>
      rcases q6 (F t) with e | e <;> rcases q6 (F (F t)) with g | g <;>
      simp [d,e,g] at c ⊢ <;> omega

private def qb (k n : ℕ) := k*F (n/k)+(n%k)*delta (n/k)

private theorem qc {k q r : ℕ} (hr : r<k) :
    qb k (k*q+r)=k*F q+r*delta q := by
  have hk : 0<k := by omega
  rw [qb, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]

private theorem qd {k r e : ℕ} (hr : r<k) (v : e=0 ∨ e=1) : r*e<k := by
  rcases v with rfl | rfl
  · simp; omega
  · simpa using hr

private theorem qe {k q r : ℕ} (hr : r<k) :
    qb k (qb k (qb k (k*q+r))) =
    k*F (F (F q))+r*(delta q*delta (F q)*delta (F (F q))) := by
  rw [qc hr, qc (qd hr (q6 q)),
    qc (qd (qd hr (q6 q)) (q6 _))]
  ac_rfl

private theorem qf (k n : ℕ) (hk : 0<k) (hn : k≤n) :
    qb k n=n-qb k (qb k (qb k (n-k))) := by
  let q := (n-k)/k
  let r := (n-k)%k
  have split : k*q+r=n-k := Nat.div_add_mod _ _
  have hr : r<k := Nat.mod_lt _ hk
  have eq : k*(q+1)+r=n := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [← split,← eq,qc hr,qe hr]
  have rule := qa q
  have eqf : F (q+1)+F (F (F q))=q+1 := by
    have le : F (F (F q))≤q := (f_le _).trans ((f_le _).trans (f_le _))
    rw [q4]; omega
  have a := congrArg (k*·) eqf
  have b := congrArg (r*·) rule
  simp only [Nat.mul_add,Nat.mul_one] at a b ⊢
  omega

theorem qg (d q r : ℕ) (hr : r<d+1) :
    seq d ((d+1)*q+r)=(d+1)*F q+r*delta q := by
  have allEq (n : ℕ) : seq d n=qb (d+1) n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n<d+1
      · rw [q1 _ _ small]
        simp [qb,Nat.div_eq_of_lt small,q3,q7]
      · have h₀ : n-(d+1)<n := by omega
        have h₁ := (q0 d _).trans_lt h₀
        have h₂ := (q0 d _).trans_lt h₁
        rw [q2 d n (by omega), qf _ n (by omega) (by omega),
          ih _ h₂, ih _ h₁, ih _ h₀]
  exact (allEq _).trans (qc hr)

open scoped Classical

section
variable (f : ℕ → ℕ) (zero : f 0=0)
variable (step : ∀ n, f (n+1)=n+1-f (f (f n)))
variable (slow : ∀ n, f n ≤ f (n+1) ∧ f (n+1) ≤ f n+1)

include slow in
private theorem monoF : Monotone f := monotone_nat_of_le_succ fun n => (slow n).1

include zero slow in
private theorem qh (n : ℕ) : f n ≤ n := by
  induction n with
  | zero => omega
  | succ n ih => have := (slow n).2; omega

include zero step slow

theorem qi (m : ℕ) :
    f (upper f m) = m ∧ f (upper f m+1) = m+1 := by
  have exists_gt : ∃ t, m < f t := by
    let n := 2*m+1
    have a := qh f zero slow (f (f n))
    have b := qh f zero slow (f n)
    have c := (slow n).1
    have s := step n
    exact ⟨n+1,by dsimp [n] at *; omega⟩
  classical
  let q := Nat.find exists_gt
  have after : m < f q := Nat.find_spec exists_gt
  have pos : 0 < q := by
    by_contra! hh
    have e : q=0 := by omega
    simp [e,zero] at after
  have before : f (q-1) ≤ m := Nat.le_of_not_gt (Nat.find_min exists_gt (show q-1<q by omega))
  have one : q-1+1=q := by omega
  have d := (slow (q-1)).2
  rw [one] at d
  have old : f (q-1) = m := by omega
  have newv : f q = m+1 := by omega
  have it := step (q-1)
  rw [one,old,newv] at it
  have loc : upper f m = q-1 := by unfold upper; omega
  simpa [loc,one] using And.intro old newv

theorem qj {m : ℕ} (hm : 0 < m) : f (lower f m) = m := by
  have h := (qi f zero step slow (m-1)).2
  simpa only [lower, show m-1+1=m by omega] using h

theorem qk {m : ℕ} (_hm : 0 < m) : Rising f (lower f m) := by
  have h := qi f zero step slow (m-1)
  simp only [Rising,lower,Nat.add_sub_cancel]
  omega

omit zero step in
private theorem qm {m : ℕ} (hm : 0 < m) :
    upper f m = lower f m + (if Branching f m then 1 else 0) := by
  classical
  have hm' : m-1+1=m := by omega
  have d := slow (m-1)
  rw [hm'] at d
  unfold lower upper
  by_cases yes : f (m-1) < f m
  · have eq : f m-1 = f (m-1) := by omega
    have dd := slow (f (m-1))
    rw [show f (m-1)+1=f m by omega] at dd
    by_cases h : Branching f m
    · rw [if_pos h]
      have inc : f (f m-1) < f (f m) := h.2
      rw [eq] at inc
      omega
    · rw [if_neg h]
      have flat : ¬ f (f m-1) < f (f m) := fun h' => h ⟨yes,h'⟩
      rw [eq] at flat
      omega
  · have eq : f (m-1)=f m := by omega
    have hb : ¬ Branching f m := fun h => yes h.1
    rw [if_neg hb,eq]
    omega

theorem qn {m q : ℕ} (hm : 0 < m) :
    f q = m ↔ q = lower f m ∨ Branching f m ∧ q = lower f m+1 := by
  classical
  have prev := qi f zero step slow (m-1)
  have ends := qi f zero step slow m
  have inc := qm f slow hm
  have low := qj f zero step slow hm
  have mono := monoF f slow
  constructor
  · intro eq
    have a : lower f m ≤ q := by
      by_contra! hh
      have k : q ≤ upper f (m-1) := by unfold lower at hh; omega
      have := mono k; omega
    have b : q ≤ upper f m := by
      by_contra! hh
      have := mono (show upper f m+1 ≤ q by omega); omega
    by_cases h : Branching f m <;> simp [h] at inc ⊢ <;> omega
  · rintro (rfl | ⟨h,rfl⟩)
    · exact low
    · simp only [if_pos h] at inc
      rw [←inc]; exact ends.1

theorem qo {m : ℕ} (hm : 0 < m) (h : Branching f m) :
    ¬ Rising f (lower f m+1) := by
  have v := (qn f zero step slow (q:=lower f m+1) hm).2 (Or.inr ⟨h,rfl⟩)
  simp [Rising,v,qj f zero step slow hm]

theorem qp {m : ℕ} (hm : 0 < m) (h : Branching f m) :
    Branching f (lower f m) := by
  exact ⟨qk f zero step slow hm,by rw [qj f zero step slow hm]; exact h.1⟩

theorem qr {m : ℕ} (hm : 0 < m) (h : Branching f m) :
    let y := lower f m+1
    ¬ Branching f y ∧ ¬ Branching f (lower f y) ∧
      Branching f (lower f (lower f y)) := by
  dsimp only
  let y := lower f m+1
  change ¬ Branching f y ∧ ¬ Branching f (lower f y) ∧ Branching f (lower f (lower f y))
  have py : 0 < y := Nat.zero_lt_succ _
  have ply : 0 < lower f y := Nat.zero_lt_succ _
  have flat : ¬ Rising f y := qo f zero step slow hm h
  refine ⟨fun b => flat b.1, fun b => flat ?_, ?_⟩
  · simpa only [qj f zero step slow py] using b.2
  · refine ⟨qk f zero step slow ply, ?_⟩
    rw [qj f zero step slow ply]
    exact qk f zero step slow py

omit slow in
theorem qs : Branching f 1 := by
  have one : f 1 = 1 := by simpa [zero] using step 0
  simp [Branching,Rising,one,zero]
end

private theorem qt {m : ℕ} (hm : 0 < m) : delta (lower F m)=1 :=
  (q8 _).2 (qk F q3 q4 q5 hm)

private theorem qu {m : ℕ} (hm : 0 < m) (br : Branching F m) :
    delta (lower F m+1)=0 := by
  have nh := qo F q3 q4 q5 hm br
  rcases q6 (lower F m+1) with eq | eq
  · exact eq
  · exact (nh ((q8 _).1 eq)).elim

private theorem qw {k r : ℕ} (q : ℕ) (hr : r < k) : r*delta q < k := by
  rcases q6 q with h | h <;> simp [h] <;> omega

private theorem qx {k x y u v : ℕ} (hu : u < k) (hv : v < k) :
    k*x+u=k*y+v ↔ x=y ∧ u=v := by
  constructor
  · intro h
    have eq := congrArg (·/k) h
    simp [Nat.mul_add_div (by omega : 0 < k),Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hv] at eq
    exact ⟨eq,by rw [eq] at h; omega⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem qy (d m r i : ℕ) (hm : 0 < m) (hr : r < d+1) :
    seq d i=(d+1)*m+r ↔ i=(d+1)*lower F m+r ∨
      r=0 ∧ Branching F m ∧ ∃ s < d+1, i=(d+1)*(lower F m+1)+s := by
  let q := i/(d+1)
  let s := i%(d+1)
  have hs : s < d+1 := Nat.mod_lt _ (by omega)
  have eq : (d+1)*q+s=i := Nat.div_add_mod _ _
  have low := qj F q3 q4 q5 hm
  have rise := qt hm
  have fi := qn F q3 q4 q5 (q:=q) hm
  constructor
  · intro h
    rw [← eq,qg _ _ _ hs] at h
    obtain ⟨qv,tv⟩ := (qx (qw _ hs) hr).mp h
    rcases fi.mp qv with ql | ⟨br,ql⟩
    · rw [ql,rise,Nat.mul_one] at tv
      exact Or.inl (by rw [←eq,ql,tv])
    · rw [ql,qu hm br,Nat.mul_zero] at tv
      exact Or.inr ⟨tv.symm,br,s,hs,by rw [←eq,ql]⟩
  · rintro (eq' | ⟨rfl,br,s',hs',eq'⟩)
    · rw [eq',qg _ _ _ hr,low,rise,Nat.mul_one]
    · have high := (qn F q3 q4 q5 hm).2 (Or.inr ⟨br,rfl⟩)
      rw [eq',qg _ _ _ hs',high,qu hm br,Nat.mul_zero]

private theorem qz {k x y u v : ℕ} (hu : u < k) (hv : v < k) :
    k*x+u < k*y+v ↔ x < y ∨ x=y ∧ u < v := by
  have before {a b r s : ℕ} (rsmall : r < k) (lt : a < b) : k*a+r < k*b+s := by
    have := Nat.mul_le_mul_left k (show a+1 ≤ b by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  rcases lt_trichotomy x y with h | rfl | h
  · exact ⟨fun _=>Or.inl h,fun _=>before hu h⟩
  · simp
  · have := before (s:=u) hv h
    omega

theorem qA (d m r j : ℕ) (hm : 0 < m) (rp : 0 < r) (hr : r < d+1) :
    Crosses (seq d) ((d+1)*lower F m+r) j ↔
    Branching F m ∧ ∃ s < d+1, j=(d+1)*(lower F m+1)+s := by
  let q := j/(d+1)
  let s := j%(d+1)
  have hs : s < d+1 := Nat.mod_lt _ (by omega)
  have eq : (d+1)*q+s=j := Nat.div_add_mod _ _
  have low := qj F q3 q4 q5 hm
  have rise := qt hm
  have mono : Monotone F := monotone_nat_of_le_succ fun n => (q5 n).1
  have fi := qn F q3 q4 q5 (q:=q) hm
  have lex := qz (x:=lower F m) (y:=q) hr hs
  have lex' := qz (x:=q) (y:=lower F m) hs hr
  have slt := qw q hs
  have computed : seq d j=(d+1)*F q+s*delta q := by rw [←eq,qg _ _ _ hs]
  have parent : seq d ((d+1)*lower F m+r)=(d+1)*m+r := by rw [qg _ _ _ hr,low,rise,Nat.mul_one]
  unfold Crosses
  rw [computed,parent,←eq,lex,lex',qz slt hr,qz hr slt]
  constructor
  · rintro (⟨ord,rev⟩ | ⟨ord,rev⟩)
    · rcases ord with lt | ⟨same,lt⟩
      · have le := mono lt.le
        rw [low] at le
        have fq : F q=m := by omega
        obtain eqq | ⟨br,eqq⟩ := fi.mp fq
        · omega
        · exact ⟨br,s,hs,by rw [eqq]⟩
      · rw [← same,low,rise,Nat.mul_one] at rev
        omega
    · rcases ord with lt | ⟨same,lt⟩
      · have le := mono lt.le
        rw [low] at le
        have fq : F q=m := by omega
        rcases fi.mp fq with qq | ⟨_,qq⟩ <;> omega
      · rw [same,low,rise,Nat.mul_one] at rev
        omega
  · rintro ⟨br,s',hs',same⟩
    obtain ⟨qq,ss⟩ := (qx hs hs').mp same
    have fq := fi.mpr (Or.inr ⟨br,qq⟩)
    rw [fq,qq,qu hm br,Nat.mul_zero]
    omega

open scoped Classical

private def qB (a k : ℕ) : Set ℕ := (fun s : ℕ => a+s) '' (Finset.range k : Set ℕ)

private theorem qC (i a k : ℕ) : i ∈ qB a k ↔ ∃ s < k, i=a+s := by
  simp only [qB,Set.mem_image,Finset.mem_coe,Finset.mem_range]
  constructor <;> rintro ⟨s,hs,eq⟩ <;> exact ⟨s,hs,eq.symm⟩

private theorem qD (a k : ℕ) : (qB a k).ncard=k := by
  unfold qB
  rw [Set.ncard_image_of_injective _ (fun x y (h : a+x=a+y) => Nat.add_left_cancel h)]
  simp

private theorem qE (a k : ℕ) : (qB a k).Finite :=
  (Finset.range k).finite_toSet.image _

theorem qF (d m r : ℕ) (hm : 0 < m) (hr : r < d+1) :
    {i | seq d i=(d+1)*m+r}.ncard =
    (if r=0 ∧ Branching F m then d+2 else 1) := by
  classical
  by_cases yes : r=0 ∧ Branching F m
  · obtain ⟨rfl,br⟩ := yes
    let a := (d+1)*lower F m
    let b := (d+1)*(lower F m+1)
    have seteq : {i | seq d i=(d+1)*m+0}=insert a (qB b (d+1)) := by
      ext i
      simpa [a,b,br,qC] using qy d m 0 i hm hr
    have miss : a ∉ qB b (d+1) := by
      intro hh
      obtain ⟨s,_,eq⟩ := (qC _ _ _).mp hh
      dsimp [a,b] at eq
      rw [Nat.mul_add,Nat.mul_one] at eq
      omega
    rw [seteq,Set.ncard_insert_of_notMem miss (qE _ _),qD]
    simp [br]
  · have seteq : {i | seq d i=(d+1)*m+r}={((d+1)*lower F m+r)} := by
      ext i
      rw [Set.mem_ofPred_eq, qy d m r i hm hr, Set.mem_singleton_iff]
      exact or_iff_left (fun h => yes ⟨h.1,h.2.1⟩)
    simp [seteq,yes]

theorem qG (d m r : ℕ) (hm : 0 < m) (rp : 0 < r) (hr : r < d+1) :
    {j | Crosses (seq d) ((d+1)*lower F m+r) j}.ncard =
    (if Branching F m then d+1 else 0) := by
  classical
  by_cases br : Branching F m
  · have seteq : {j | Crosses (seq d) ((d+1)*lower F m+r) j} =
        qB ((d+1)*(lower F m+1)) (d+1) := by
      ext j
      simpa [br,qC] using qA d m r j hm rp hr
    simp [seteq,qD,br]
  · have seteq : {j | Crosses (seq d) ((d+1)*lower F m+r) j} = ∅ := by
      ext j
      simpa [br] using qA d m r j hm rp hr
    simp [seteq,br]

theorem qH (d n : ℕ) (hn : d+1 ≤ n) : d+1 ≤ seq d n := by
  have v : seq d (seq d (seq d (n-(d+1)))) ≤ n-(d+1) :=
    (q0 _ _).trans ((q0 _ _).trans (q0 _ _))
  rw [q2 d n hn]; omega

theorem qI (d n : ℕ) : seq d n=0 ↔ n < d+1 := by
  constructor
  · intro eq
    by_contra! le
    have := qH d n le
    omega
  · exact q1 _ _

theorem qJ (d n : ℕ) (hn : 2*(d+1) ≤ n) : seq d n < n := by
  have le : d+1 ≤ n-(d+1) := by omega
  have one := qH d _ le
  have two := qH d _ one
  have three := qH d _ two
  rw [q2 d n (by omega)]; omega

theorem qK (d n : ℕ) (lo : d+1 ≤ n) (hi : n < 2*(d+1)) : seq d n=n := by
  rw [q2 d n lo,q1 d (n-(d+1)) (by omega),q1 d 0 (by omega),q1 d 0 (by omega),
    Nat.sub_zero]

theorem qL (d v : ℕ) : (∃ i,seq d i=v) ↔ v=0 ∨ d+1 ≤ v := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i < d+1
    · exact Or.inl (q1 d i h)
    · exact Or.inr (qH _ _ (by omega))
  · rintro (rfl | hv)
    · exact ⟨0,q1 _ _ (by omega)⟩
    · let k := d+1
      let m := v/k
      let r := v%k
      have wk : 0 < k := Nat.zero_lt_succ _
      have eq : k*m+r=v := Nat.div_add_mod _ _
      have hm : 0 < m := Nat.div_pos hv wk
      have hr : r < k := Nat.mod_lt _ wk
      exact ⟨k*lower F m+r, eq ▸ (qy _ _ _ _ hm hr).mpr (Or.inl rfl)⟩

theorem qM : lower F 1=1 := by simp [lower,upper,q3]

theorem qN (d i : ℕ) (hi : 2*(d+1) ≤ i) : ∃ t : ℕ,(seq d)^[t] i=d+1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let k := d+1
    let j := seq d i
    have low : k ≤ j := qH d i (by omega)
    have strict : j < i := qJ d i hi
    have nex : j=k ∨ 2*k ≤ j := by
      by_contra! hh
      let r := j-k
      have hr : r < k := by dsimp [r]; omega
      have rp : 0 < r := by dsimp [r]; omega
      have eq : seq d i=k*1+r := by dsimp [j,r] at *; omega
      rcases (qy d 1 r i (by decide) hr).mp eq with here | ⟨zero,_,_⟩
      · rw [qM,Nat.mul_one] at here
        change 2*k ≤ i at hi
        omega
      · omega
    rcases nex with base | more
    · exact ⟨1,by simpa only [Function.iterate_one] using base⟩
    · obtain ⟨t,ht⟩ := ih j strict more
      exact ⟨t+1,by rw [Function.iterate_succ_apply]; exact ht⟩

theorem qO (d i : ℕ) :
    (seq d i=d+1 ∧ i≠d+1) ↔ 2*(d+1) ≤ i ∧ i < 3*(d+1) := by
  have f := qy d 1 0 i (by decide) (by omega)
  have h := qs F q3 q4
  simp [h,qM,Nat.mul_two] at f
  constructor
  · rintro ⟨eq,ne⟩
    rcases f.mp eq with miss | ⟨s,hs,hit⟩
    · omega
    · omega
  · rintro ⟨lo,hi⟩
    refine ⟨f.mpr (Or.inr ⟨i-2*(d+1),by omega,by omega⟩),by omega⟩

theorem qP : ¬ Branching F 2 ∧ ¬ Branching F 3 ∧ Branching F 4 := by
  have one : F 1=1 := by simpa [q3] using q4 0
  have two : F 2=1 := by simpa [one] using q4 1
  have h := qr F q3 q4 q5 (m:=1) (by decide) (qs F q3 q4)
  simpa [lower,upper,q3,one,two] using h

theorem qQ (d s : ℕ) (hs : s < d+1) :
    seq d ((d+1)*2+s)=d+1 ∧ seq d ((d+1)*3+s)=(d+1)*2+s ∧
      seq d ((d+1)*4+s)=(d+1)*3+s := by
  have one : F 1=1 := by simpa [q3] using q4 0
  have two : F 2=1 := by simpa [one] using q4 1
  have three : F 3=2 := by simpa [two,one] using q4 2
  have four : F 4=3 := by simpa [three,two,one] using q4 3
  rw [qg d 2 s hs,qg d 3 s hs,qg d 4 s hs]
  norm_num [delta,two,three,four,one]

theorem diagram_all (d : ℕ) : Diagram d :=
  ⟨qI d,qL d,qK d,qJ d,qN d,
   qg d,qy d,qF d,qA d,qG d,
   qO d,qQ d,qP,qs F q3 q4,fun _ => qp F q3 q4 q5,
   fun _ => qr F q3 q4 q5⟩

end OMA.S_oeis_a165565

theorem OMA.solution : type_of% @OMA.S_oeis_a165565.main := OMA.S_oeis_a165565.diagram_all
