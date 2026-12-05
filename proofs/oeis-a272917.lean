import OMAStatements.S_oeis_a272917
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace OpenMath.A272917

open OMA.S_oeis_a272917 (L Mem FProduct Consecutive Both ConsecutiveBoth)

theorem ls (n : ℕ) : L (n+2) = L n + L (n+1) := rfl

theorem ze (n : ℕ) : 0 < L n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    rw [ls]
    exact add_pos (ih k (by omega)) (ih (k+1) (by omega))

theorem zw (a : ℕ) (ha : 1 ≤ a) : L a < L (a+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
  change L (k+1) < L (k+2)
  rw [ls]
  have h := ze k
  omega

theorem lle {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : L a ≤ L b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (zw n (by omega)).le

theorem lfar {a b : ℕ} (h : a+2 ≤ b) : L a < L b := by
  have h0 : L a < L (a+2) := by rw [ls]; have hp := ze (a+1); omega
  exact h0.trans_le (lle (by omega) h)

theorem zm (i j : ℕ) (hij : i ≤ j) :
    L i * L j = L (i+j) + (-1 : ℤ)^i * L (j-i) := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases hi : i < 2
    · interval_cases i
      · simp [L, two_mul]
      · have h : j-1+2=j+1 := by omega
        have hs := ls (j-1)
        rw [h, show j-1+1=j by omega] at hs
        norm_num [L]
        rw [Nat.add_comm 1 j]
        omega
    obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
    have h1 := ih k (by omega) j (by omega)
    have h2 := ih (k+1) (by omega) j (by omega)
    have hsum := ls (k+j)
    rw [show k+j+2=k+2+j by omega, show k+j+1=k+1+j by omega] at hsum
    have hdiff := ls (j-(k+2))
    rw [show j-(k+2)+2=j-k by omega, show j-(k+2)+1=j-(k+1) by omega] at hdiff
    rw [ls, add_mul, h1, h2, hsum]
    rw [show (-1 : ℤ) ^ (k+2) = (-1)^k by rw [pow_add]; norm_num,
      pow_succ (-1 : ℤ) k, hdiff]
    ring

theorem zx (d : ℕ) :
    L (d+4) - L d = 5 * (Nat.fib (d+2) : ℤ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d < 2
    · interval_cases d <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2, by omega⟩
    have h1 := ih k (by omega)
    have h2 := ih (k+1) (by omega)
    have hL0 := ls k
    have hL4 := ls (k+4)
    have hF : Nat.fib (k+4) = Nat.fib (k+2) + Nat.fib (k+3) := Nat.fib_add_two
    simp only [Nat.add_assoc, Nat.reduceAdd] at h2 hL4
    change L (k+6) - L (k+2) = 5 * (Nat.fib (k+4) : ℤ)
    rw [hL4, hL0, hF, Nat.cast_add]
    linarith only [h1,h2]

def q3 (s i : ℕ) : ℤ := L i * L (s-i)

def qj (s : ℕ) (x : ℤ) : Prop :=
  1 ≤ s ∧ (x = L s ∨ ∃ i : ℕ, 2 ≤ i ∧ 2*i ≤ s ∧ x = q3 s i)

theorem q2 (s i : ℕ) (hi : 2*i ≤ s) :
    q3 s i = if i % 2 = 0 then L s + L (s-2*i) else L s - L (s-2*i) := by
  unfold q3
  rw [zm i (s-i) (by omega), show i+(s-i)=s by omega,
    show s-i-i=s-2*i by omega]
  by_cases h : i % 2 = 0
  · have hi' : Even i := ⟨i/2, by omega⟩
    simp [h, hi'.neg_one_pow]
  · have hi' : Odd i := ⟨i/2, by omega⟩
    simp [h, hi'.neg_one_pow]
    ring

theorem q5 {s : ℕ} {x : ℤ} (hx : qj s x) : Mem x := by
  rcases hx with ⟨hs,rfl | ⟨i,hi,his,rfl⟩⟩
  · exact ⟨1,s,by decide,hs,by simp [L]⟩
  · exact ⟨i,s-i,by omega,by omega,rfl⟩

theorem zs {x : ℤ} (hx : Mem x) : ∃ s, qj s x := by
  obtain ⟨i,j,hi,hj,rfl⟩ := hx
  by_cases h : i ≤ j
  · by_cases h1 : i = 1
    · subst i
      exact ⟨j,hj,Or.inl (by simp [L])⟩
    · exact ⟨i+j,by omega,Or.inr ⟨i,by omega,by omega,by simp [q3]⟩⟩
  · by_cases h1 : j = 1
    · subst j
      exact ⟨i,hi,Or.inl (by simp [L])⟩
    · exact ⟨j+i,by omega,Or.inr ⟨j,by omega,by omega,by simp [q3, mul_comm]⟩⟩


theorem q6 (s i j : ℕ) (his : 2*i ≤ s) (hjs : 2*j ≤ s)
    (hpar : i%2 = j%2) (hij : i<j) :
    if i%2=0 then q3 s j < q3 s i else q3 s i < q3 s j := by
  have hl : L (s-2*j) < L (s-2*i) := lfar (by omega)
  rw [q2 s i his, q2 s j hjs, ←hpar]
  split
  next _ => omega
  next _ => omega

theorem qh (s i : ℕ) (his : 2*i ≤ s) (hpar : i%2 ≠ 0) :
    q3 s i < L s := by
  rw [q2 s i his, if_neg hpar]
  have h := ze (s-2*i)
  omega

theorem q9 (s i : ℕ) (his : 2*i ≤ s) (hpar : i%2 = 0) :
    L s < q3 s i := by
  rw [q2 s i his, if_pos hpar]
  have h := ze (s-2*i)
  omega

def qa (s : ℕ) := if 4 ≤ s then q3 s 2 else L s
def qb (s : ℕ) := if 6 ≤ s then q3 s 3 else L s

theorem max_mem {s : ℕ} (hs : 1 ≤ s) : qj s (qa s) := by
  refine ⟨hs, ?_⟩
  unfold qa
  split
  next h => exact Or.inr ⟨2, by decide, h, rfl⟩
  next _ => exact Or.inl rfl

theorem min_mem {s : ℕ} (hs : 1 ≤ s) : qj s (qb s) := by
  refine ⟨hs, ?_⟩
  unfold qb
  split
  next h => exact Or.inr ⟨3, by decide, h, rfl⟩
  next _ => exact Or.inl rfl

theorem zt {s : ℕ} {x : ℤ} (hx : qj s x) : x ≤ qa s := by
  by_cases h : 4 ≤ s
  · have hC := q9 s 2 h (by decide)
    rw [qa, if_pos h]
    rcases hx.2 with rfl | ⟨i,hi,his,rfl⟩
    · exact hC.le
    by_cases hi2 : i=2
    · subst i
      exact le_rfl
    by_cases hip : i%2=0
    · have horder := q6 s 2 i h his (by simpa using hip.symm) (by omega)
      norm_num at horder
      exact horder.le
    · exact (qh s i his hip).le.trans hC.le
  · rw [qa, if_neg h]
    rcases hx.2 with rfl | ⟨i,hi,his,_⟩
    · exact le_rfl
    · omega

theorem zu {s : ℕ} {x : ℤ} (hx : qj s x) : qb s ≤ x := by
  by_cases h : 6 ≤ s
  · have hC := qh s 3 h (by decide)
    rw [qb, if_pos h]
    rcases hx.2 with rfl | ⟨i,hi,his,rfl⟩
    · exact hC.le
    by_cases hi3 : i=3
    · subst i
      exact le_rfl
    by_cases hip : i%2=0
    · exact hC.le.trans (q9 s i his hip).le
    · have horder := q6 s 3 i h his (by simp; omega) (by omega)
      norm_num at horder
      exact horder.le
  · rw [qb, if_neg h]
    rcases hx.2 with rfl | ⟨i,hi,his,rfl⟩
    · exact le_rfl
    · have hi2 : i=2 := by omega
      subst i
      exact (q9 s 2 his (by decide)).le

theorem qx (d : ℕ) : Mem (L d) ∨ FProduct (L d) := by
  by_cases h : 1 ≤ d
  · exact Or.inl ⟨1,d,by decide,h,by simp [L]⟩
  · have hd : d=0 := by omega
    subst d
    exact Or.inr ⟨1,3,by decide,by decide,by decide⟩

theorem zf (s i : ℕ) (his : 2*(i+2) ≤ s) :
    if i%2=0 then q3 s i - q3 s (i+2) = 5 * (Nat.fib (s-2*i-2) : ℤ)
    else q3 s (i+2) - q3 s i = 5 * (Nat.fib (s-2*i-2) : ℤ) := by
  have hi : 2*i ≤ s := by omega
  have hf := zx (s-2*(i+2))
  rw [show s-2*(i+2)+4=s-2*i by omega,
    show s-2*(i+2)+2=s-2*i-2 by omega] at hf
  rw [q2 s i hi, q2 s (i+2) his, show (i+2)%2=i%2 by omega]
  split
  next _ => omega
  next _ => omega

theorem zn (i : ℕ) (hi : 1 ≤ i) : FProduct (5 * (Nat.fib i : ℤ)) :=
  ⟨5,i,by decide,hi,rfl⟩


theorem zy {s i j : ℕ} (his : 2*i ≤ s) (hjs : 2*j ≤ s)
    (hip : i%2=0) (hjp : j%2=0) (hc : Consecutive (q3 s i) (q3 s j)) :
    FProduct (q3 s j - q3 s i) := by
  have hji : j<i := by
    by_contra! hh
    have hp := hc.1
    by_cases he : i=j
    · subst j
      omega
    · have hIn := q6 s i j his hjs (hip.trans hjp.symm) (by omega)
      simp only [if_pos hip] at hIn
      omega
  have h2 : j+2 ≤ i := by omega
  have hj2 : i=j+2 := by
    by_contra hn
    have hz : Mem (q3 s (j+2)) :=
      q5 ⟨by omega,Or.inr ⟨j+2,by omega,by omega,rfl⟩⟩
    have hl := q6 s (j+2) i (by omega) his (by omega) (by omega)
    have hu := q6 s j (j+2) hjs (by omega) (by omega) (by omega)
    have hjp2 : (j+2)%2=0 := by omega
    simp only [if_pos hjp2] at hl
    simp only [if_pos hjp] at hu
    exact hc.2.2.2 _ hl hu hz
  subst i
  have hd := zf s j his
  simp only [if_pos hjp] at hd
  rw [hd]
  exact zn _ (by omega)

theorem odd_gap {s i j : ℕ} (his : 2*i ≤ s) (hjs : 2*j ≤ s)
    (hip : i%2≠0) (hjp : j%2≠0) (hc : Consecutive (q3 s i) (q3 s j)) :
    FProduct (q3 s j - q3 s i) := by
  have hij : i<j := by
    by_contra! hh
    have hp := hc.1
    by_cases he : i=j
    · subst j
      omega
    · have hIn := q6 s j i hjs his (by omega) (by omega)
      simp only [if_neg hjp] at hIn
      omega
  have h2 : i+2 ≤ j := by omega
  have hi2 : j=i+2 := by
    by_contra hn
    have hz : Mem (q3 s (i+2)) :=
      q5 ⟨by omega,Or.inr ⟨i+2,by omega,by omega,rfl⟩⟩
    have hl := q6 s i (i+2) his (by omega) (by omega) (by omega)
    have hu := q6 s (i+2) j (by omega) hjs (by omega) (by omega)
    have hip2 : (i+2)%2≠0 := by omega
    simp only [if_neg hip] at hl
    simp only [if_neg hip2] at hu
    exact hc.2.2.2 _ hl hu hz
  subst j
  have hd := zf s i hjs
  simp only [if_neg hip] at hd
  rw [hd]
  exact zn _ (by omega)

theorem zg {s : ℕ} {x y : ℤ} (hx : qj s x) (hy : qj s y)
    (hc : Consecutive x y) : Mem (y-x) ∨ FProduct (y-x) := by
  have hs := hx.1
  rcases hx.2 with rfl | ⟨i,hi,his,rfl⟩
  · rcases hy.2 with rfl | ⟨j,hj,hjs,rfl⟩
    · have h := hc.1
      omega
    · by_cases hjp : j%2=0
      · rw [q2 s j hjs,if_pos hjp,add_sub_cancel_left]
        exact qx (s-2*j)
      · have h := qh s j hjs hjp
        have h' := hc.1
        omega
  · rcases hy.2 with rfl | ⟨j,hj,hjs,rfl⟩
    · by_cases hip : i%2=0
      · have h := q9 s i his hip
        have h' := hc.1
        omega
      · rw [q2 s i his,if_neg hip,sub_sub_cancel]
        exact qx (s-2*i)
    · by_cases hip : i%2=0
      · by_cases hjp : j%2=0
        · exact Or.inr (zy his hjs hip hjp hc)
        · have h1 := q9 s i his hip
          have h2 := qh s j hjs hjp
          have h := hc.1
          omega
      · by_cases hjp : j%2=0
        · have h1 := qh s i his hip
          have h2 := q9 s j hjs hjp
          exact (hc.2.2.2 (L s) h1 h2 (q5 ⟨hs,Or.inl rfl⟩)).elim
        · exact Or.inr (odd_gap his hjs hip hjp hc)

abbrev F (n : ℕ) : ℤ := Nat.fib n

theorem fs (n : ℕ) : F (n+2) = F n + F (n+1) := by
  exact_mod_cast (show Nat.fib (n+2)=Nat.fib n+Nat.fib (n+1) from Nat.fib_add_two)

theorem fp (i : ℕ) (hi : 1 ≤ i) : 0 < F i := by
  exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < i)

theorem zh (n : ℕ) : L (n+1) = F n + F (n+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have h1 := ih k (by omega)
    have h2 := ih (k+1) (by omega)
    have hL := ls (k+1)
    have hF := fs (k+2)
    have hF0 := fs k
    simp only [Nat.add_assoc,Nat.reduceAdd] at h2 hL hF ⊢
    linarith only [h1,h2,hL,hF,hF0]

theorem five_F (j : ℕ) (hj : 1 ≤ j) : L (j+1)+L (j-1)=5*F j := by
  by_cases h : j=1
  · subst j
    decide
  obtain ⟨k,rfl⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  change L (k+3)+L (k+2-1)=5*F (k+2)
  rw [show k+2-1=k+1 by omega, show k+3=k+2+1 by omega, zh, zh]
  have h1 := fs k
  have h2 := fs (k+1)
  have h3 := fs (k+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3
  linarith

theorem qy (i j : ℕ) (hij : i ≤ j) :
    5*(F i*F j) = L (i+j) - (-1 : ℤ)^i * L (j-i) := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases hi : i < 2
    · interval_cases i
      · simp
      · have h := five_F j hij
        have h0 : F 1=1 := rfl
        rw [h0,one_mul]
        norm_num
        rw [Nat.add_comm 1 j]
        omega
    obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
    have h1 := ih k (by omega) j (by omega)
    have h2 := ih (k+1) (by omega) j (by omega)
    have hsum := ls (k+j)
    rw [show k+j+2=k+2+j by omega, show k+j+1=k+1+j by omega] at hsum
    have hdiff := ls (j-(k+2))
    rw [show j-(k+2)+2=j-k by omega, show j-(k+2)+1=j-(k+1) by omega] at hdiff
    rw [fs,add_mul,mul_add,h1,h2,hsum]
    rw [show (-1 : ℤ) ^ (k+2) = (-1)^k by rw [pow_add]; norm_num,
      pow_succ (-1 : ℤ) k, hdiff]
    ring

def q0 (s i : ℕ) : ℤ := F i * F (s-i)
def qe (s : ℕ) (x : ℤ) : Prop :=
  4 ≤ s ∧ ∃ i : ℕ, 2 ≤ i ∧ 2*i ≤ s ∧ x = q0 s i

theorem q1 (s i : ℕ) (hi : 2*i ≤ s) :
    5*q0 s i = if i%2=0 then L s - L (s-2*i) else L s + L (s-2*i) := by
  unfold q0
  rw [qy i (s-i) (by omega), show i+(s-i)=s by omega,
    show s-i-i=s-2*i by omega]
  by_cases h : i%2=0
  · have hi' : Even i := ⟨i/2, by omega⟩
    simp [h,hi'.neg_one_pow]
  · have hi' : Odd i := ⟨i/2, by omega⟩
    simp [h,hi'.neg_one_pow]

theorem q7 {s : ℕ} {x : ℤ} (hx : qe s x) : FProduct x := by
  obtain ⟨hs,i,hi,his,rfl⟩ := hx
  exact ⟨i,s-i,by omega,by omega,rfl⟩

theorem zo {x : ℤ} (hx : FProduct x) : ∃ s, qe s x := by
  obtain ⟨i,j,hi,hj,he⟩ := hx
  let p := max i 2
  let q := max j 2
  have hF (m : ℕ) (hm : 1 ≤ m) : F (max m 2) = F m := by
    by_cases h : 2 ≤ m
    · rw [max_eq_left h]
    · have hm1 : m=1 := by omega
      subst m
      decide
  have he' : x = F p * F q := by rw [hF i hi,hF j hj]; exact he
  have hp : 2 ≤ p := le_max_right i 2
  have hq : 2 ≤ q := le_max_right j 2
  by_cases h : p ≤ q
  · exact ⟨p+q,by omega,p,hp,by omega,by simpa [q0] using he'⟩
  · exact ⟨q+p,by omega,q,hq,by omega,by simpa [q0,mul_comm] using he'⟩

theorem q4 (s i j : ℕ) (his : 2*i ≤ s) (hjs : 2*j ≤ s)
    (hpar : i%2=j%2) (hij : i<j) :
    if i%2=0 then q0 s i < q0 s j else q0 s j < q0 s i := by
  have hl : L (s-2*j) < L (s-2*i) := lfar (by omega)
  have h1 := q1 s i his
  have h2 := q1 s j hjs
  rw [←hpar] at h2
  split
  next h =>
    simp only [if_pos h] at h1 h2
    omega
  next h =>
    simp only [if_neg h] at h1 h2
    omega

theorem qo (s i : ℕ) (his : 2*i ≤ s) (hip : i%2=0) :
    5*q0 s i < L s := by
  rw [q1 s i his,if_pos hip]
  have h := ze (s-2*i)
  omega

theorem qp (s i : ℕ) (his : 2*i ≤ s) (hip : i%2≠0) :
    L s < 5*q0 s i := by
  rw [q1 s i his,if_neg hip]
  have h := ze (s-2*i)
  omega

def qz (s : ℕ) := q0 s 2
def qv (s : ℕ) := if 6 ≤ s then q0 s 3 else q0 s 2

theorem zz {s : ℕ} (hs : 4 ≤ s) : qe s (qz s) :=
  ⟨hs,2,by decide,hs,rfl⟩

theorem fmax_mem {s : ℕ} (hs : 4 ≤ s) : qe s (qv s) := by
  refine ⟨hs,?_⟩
  unfold qv
  split
  next h => exact ⟨3,by decide,h,rfl⟩
  next _ => exact ⟨2,by decide,hs,rfl⟩

theorem zp {s : ℕ} {x : ℤ} (hx : qe s x) : qz s ≤ x := by
  obtain ⟨hs,i,hi,his,rfl⟩ := hx
  by_cases hi2 : i=2
  · subst i
    exact le_rfl
  by_cases hip : i%2=0
  · have h := q4 s 2 i hs his (by simpa using hip.symm) (by omega)
    norm_num at h
    exact h.le
  · have h1 := qo s 2 hs (by decide)
    have h2 := qp s i his hip
    unfold qz
    omega

theorem zq {s : ℕ} {x : ℤ} (hx : qe s x) : x ≤ qv s := by
  obtain ⟨hs,i,hi,his,rfl⟩ := hx
  by_cases h : 6 ≤ s
  · rw [qv,if_pos h]
    by_cases hi3 : i=3
    · subst i
      exact le_rfl
    by_cases hip : i%2=0
    · have h1 := qo s i his hip
      have h2 := qp s 3 h (by decide)
      omega
    · have h := q4 s 3 i h his (by simp; omega) (by omega)
      norm_num at h
      exact h.le
  · have hi2 : i=2 := by omega
    subst i
    rw [qv,if_neg h]


theorem za (s i : ℕ) (his : 2*(i+2) ≤ s) :
    if i%2=0 then q0 s (i+2) - q0 s i = F (s-2*i-2)
    else q0 s i - q0 s (i+2) = F (s-2*i-2) := by
  have hi : 2*i ≤ s := by omega
  have hf := zx (s-2*(i+2))
  rw [show s-2*(i+2)+4=s-2*i by omega,
    show s-2*(i+2)+2=s-2*i-2 by omega] at hf
  change L (s-2*i) - L (s-2*(i+2)) = 5 * F (s-2*i-2) at hf
  have h1 := q1 s i hi
  have h2 := q1 s (i+2) his
  rw [show (i+2)%2=i%2 by omega] at h2
  split
  next hp =>
    simp only [if_pos hp] at h1 h2
    omega
  next hp =>
    simp only [if_neg hp] at h1 h2
    omega

theorem ql (i : ℕ) (hi : 1 ≤ i) : FProduct (F i) :=
  ⟨1,i,by decide,hi,by norm_num⟩

theorem qq (s i j : ℕ) (his : 2*i ≤ s) (hjs : 2*j ≤ s)
    (hpar : i%2=j%2) (hij : i<j)
    (hc : ∀ z : ℤ, FProduct z →
      ¬((q0 s i < z ∧ z < q0 s j) ∨ (q0 s j < z ∧ z < q0 s i))) :
    j=i+2 := by
  have h2 : i+2 ≤ j := by omega
  by_contra hne
  have hz : FProduct (q0 s (i+2)) :=
    q7 ⟨by omega,i+2,by omega,by omega,rfl⟩
  have hl := q4 s i (i+2) his (by omega) (by omega) (by omega)
  have hu := q4 s (i+2) j (by omega) hjs (by omega) (by omega)
  rw [show (i+2)%2=i%2 by omega] at hu
  by_cases h : i%2=0
  · simp only [if_pos h] at hl hu
    exact hc _ hz (Or.inl ⟨hl,hu⟩)
  · simp only [if_neg h] at hl hu
    exact hc _ hz (Or.inr ⟨hu,hl⟩)

theorem zr {s : ℕ} {x y : ℤ} (hx : qe s x) (hy : qe s y)
    (hlt : x<y) (hc : ∀ z : ℤ, x<z → z<y → ¬FProduct z) : FProduct (y-x) := by
  obtain ⟨hs,i,hi,his,rfl⟩ := hx
  obtain ⟨_,j,hj,hjs,rfl⟩ := hy
  have hnc : i ≠ j := by intro h; subst j; omega
  have hl (z : ℤ) (hz : FProduct z) :
      ¬((q0 s i < z ∧ z < q0 s j) ∨ (q0 s j < z ∧ z < q0 s i)) := by
    rintro (⟨hl,hu⟩ | ⟨hl,hu⟩)
    · exact hc _ hl hu hz
    · omega
  by_cases hip : i%2=0
  · by_cases hjp : j%2=0
    · have hin : i<j := by
        by_contra! h
        have he := q4 s j i hjs his (hjp.trans hip.symm) (by omega)
        simp only [if_pos hjp] at he
        omega
      have hj' : j=i+2 := qq s i j his hjs (hip.trans hjp.symm) hin hl
      subst j
      have he := za s i hjs
      simp only [if_pos hip] at he
      rw [he]
      exact ql _ (by omega)
    · have hid : s-2*i ≤ 3 := by
        by_contra! hbad
        have hi2 : 2*(i+2) ≤ s := by omega
        have hOrd := q4 s i (i+2) his hi2 (by omega) (by omega)
        simp only [if_pos hip] at hOrd
        have hBelow := qo s (i+2) hi2 (by omega)
        have hAbove := qp s j hjs hjp
        have hmid : FProduct (q0 s (i+2)) :=
          q7 ⟨hs,i+2,by omega,hi2,rfl⟩
        exact hc _ hOrd (by omega) hmid
      have hjd : s-2*j ≤ 3 := by
        by_contra! hbad
        have hj2 : 2*(j+2) ≤ s := by omega
        have hOrd := q4 s j (j+2) hjs hj2 (by omega) (by omega)
        simp only [if_neg hjp] at hOrd
        have hBelow := qo s i his hip
        have hAbove := qp s (j+2) hj2 (by omega)
        have hmid : FProduct (q0 s (j+2)) :=
          q7 ⟨hs,j+2,by omega,hj2,rfl⟩
        exact hc _ (by omega) hOrd hmid
      have hpair : (s-2*i=0 ∧ s-2*j=2) ∨ (s-2*i=1 ∧ s-2*j=3) ∨
          (s-2*i=2 ∧ s-2*j=0) ∨ (s-2*i=3 ∧ s-2*j=1) := by omega
      have hSum : L (s-2*i)+L (s-2*j)=5 := by
        rcases hpair with h|h|h|h <;> rw [h.1,h.2] <;> decide
      have hI := q1 s i his
      have hJ := q1 s j hjs
      simp only [if_pos hip] at hI
      simp only [if_neg hjp] at hJ
      have hg : q0 s j-q0 s i=1 := by omega
      rw [hg]
      exact ⟨1,1,by decide,by decide,by decide⟩
  · by_cases hjp : j%2=0
    · have h1 := qp s i his hip
      have h2 := qo s j hjs hjp
      omega
    · have hin : j<i := by
        by_contra! h
        have he := q4 s i j his hjs (by omega) (by omega)
        simp only [if_neg hip] at he
        omega
      have hi' : i=j+2 := qq s j i hjs his (by omega) hin
        (by intro z hz; simpa [or_comm] using hl z hz)
      subst i
      have he := za s j his
      simp only [if_neg hjp] at he
      rw [he]
      exact ql _ (by omega)


theorem zl (s : ℕ) (hs : 6 ≤ s) :
    qb s - qv (s+3) = 2 * F (s-6) := by
  obtain ⟨d,rfl⟩ : ∃ d, s=d+6 := ⟨s-6,by omega⟩
  rw [qb,if_pos (by omega),qv,if_pos (by omega)]
  change 4*L (d+3)-2*F (d+6)=2*F (d+6-6)
  rw [show d+6-6=d by omega,show d+3=d+2+1 by omega,zh]
  have h1 := fs d
  have h2 := fs (d+1)
  have h3 := fs (d+2)
  have h4 := fs (d+3)
  have h5 := fs (d+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 h4 h5 ⊢
  linarith only [h1,h2,h3,h4,h5]

theorem zi (s : ℕ) (hs : 6 ≤ s) :
    qz (s+4) - qa s = F (s-6) := by
  obtain ⟨d,rfl⟩ : ∃ d, s=d+6 := ⟨s-6,by omega⟩
  have hfm : qz ((d+6)+4)=F (d+8) := by
    unfold qz q0
    rw [show F 2=1 from rfl,one_mul,show d+6+4-2=d+8 by omega]
  rw [hfm,qa,if_pos (by omega)]
  change F (d+8)-3*L (d+4)=F (d+6-6)
  rw [show d+6-6=d by omega,show d+4=d+3+1 by omega,zh]
  have h1 := fs d
  have h2 := fs (d+1)
  have h3 := fs (d+2)
  have h4 := fs (d+3)
  have h5 := fs (d+4)
  have h6 := fs (d+5)
  have h7 := fs (d+6)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 h4 h5 h6 h7 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7]

def qg (s : ℕ) (x : ℤ) : Prop :=
  14 ≤ s ∧ (if s%2=0 then qj (s/2) x else qe (s/2+4) x)

def qi (s : ℕ) := if s%2=0 then qb (s/2) else qz (s/2+4)
def qr (s : ℕ) := if s%2=0 then qa (s/2) else qv (s/2+4)

theorem qt {s : ℕ} (hs : 14 ≤ s) : qg s (qi s) := by
  refine ⟨hs,?_⟩
  unfold qi
  by_cases h : s%2=0
  · simp only [if_pos h]
    exact min_mem (by omega)
  · simp only [if_neg h]
    exact zz (by omega)

theorem umax_mem {s : ℕ} (hs : 14 ≤ s) : qg s (qr s) := by
  refine ⟨hs,?_⟩
  unfold qr
  by_cases h : s%2=0
  · simp only [if_pos h]
    exact max_mem (by omega)
  · simp only [if_neg h]
    exact fmax_mem (by omega)

theorem q8 {s : ℕ} {x : ℤ} (hx : qg s x) : Both x := by
  obtain ⟨_,h⟩ := hx
  split at h
  · exact Or.inl (q5 h)
  · exact Or.inr (q7 h)

theorem qm {s : ℕ} {x : ℤ} (hx : qg s x) : qi s ≤ x := by
  obtain ⟨_,h⟩ := hx
  unfold qi
  split at h
  next hp => simp only [if_pos hp]; exact zu h
  next hp => simp only [if_neg hp]; exact zp h

theorem qn {s : ℕ} {x : ℤ} (hx : qg s x) : x ≤ qr s := by
  obtain ⟨_,h⟩ := hx
  unfold qr
  split at h
  next hp => simp only [if_pos hp]; exact zt h
  next hp => simp only [if_neg hp]; exact zq h

theorem zb (s : ℕ) (hs : 14 ≤ s) :
    qi (s+1) - qr s =
      if s%2=0 then F (s/2-6) else 2*F ((s+1)/2-6) := by
  unfold qi qr
  by_cases h : s%2=0
  · have h1 : (s+1)%2 ≠ 0 := by omega
    have h2 : (s+1)/2=s/2 := by omega
    simp only [if_pos h,if_neg h1,h2]
    exact zi (s/2) (by omega)
  · have h1 : (s+1)%2=0 := by omega
    have h2 : s/2+4=(s+1)/2+3 := by omega
    simp only [if_pos h1,if_neg h,h2]
    exact zl ((s+1)/2) (by omega)

theorem zc {s : ℕ} (hs : 14 ≤ s) : qr s < qi (s+1) := by
  have h := zb s hs
  split at h
  · have hF := fp (s/2-6) (by omega)
    omega
  · have hF := fp ((s+1)/2-6) (by omega)
    omega

theorem zd {s t : ℕ} (hs : 14 ≤ s) (hst : s ≤ t) : qi s ≤ qi t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have h0 : qi t ≤ qr t := qn (qt (by omega))
    have h1 : qr t < qi (t+1) := zc (by omega)
    exact ih.trans (h0.trans h1.le)

theorem qc {s t : ℕ} {x y : ℤ}
    (hx : qg s x) (hy : qg t y) (hst : s<t) : x<y := by
  have h1 := qn hx
  have h2 := zc hx.1
  have h3 : qi (s+1) ≤ qi t := zd (by have := hx.1; omega) (by omega)
  have h4 := qm hy
  omega

theorem zv {s t : ℕ} {x y : ℤ} (hx : qg s x) (hy : qg t y)
    (hc : ConsecutiveBoth x y) : Both (y-x) := by
  by_cases he : s=t
  · subst t
    have hS := hx.2
    have hT := hy.2
    split at hS
    next h =>
      simp only [if_pos h] at hT
      have hl : Consecutive x y := ⟨hc.1,q5 hS,q5 hT,
        fun z h0 h1 hz => hc.2.2.2 z h0 h1 (Or.inl hz)⟩
      exact zg hS hT hl
    next h =>
      simp only [if_neg h] at hT
      exact Or.inr (zr hS hT hc.1 (fun z h0 h1 hz =>
        hc.2.2.2 z h0 h1 (Or.inr hz)))
  have hs := hx.1
  have ht := hy.1
  have hst : s<t := by
    by_contra! h
    have hl := qc hy hx (by omega)
    have hu := hc.1
    omega
  have hsucc : t=s+1 := by
    by_contra h
    have hm := qt (s:=s+1) (by omega)
    exact hc.2.2.2 _ (qc hx hm (by omega)) (qc hm hy (by omega))
      (q8 hm)
  have hmax : x=qr s := by
    have hh := qn hx
    by_contra h
    have hm := umax_mem hs
    exact hc.2.2.2 _ (by omega) (qc hm hy hst) (q8 hm)
  have hmin : y=qi t := by
    have hh := qm hy
    by_contra h
    have hm := qt ht
    exact hc.2.2.2 _ (qc hx hm hst) (by omega) (q8 hm)
  rw [hmax,hmin,hsucc,zb s hs]
  split
  · exact Or.inr (ql _ (by omega))
  · exact Or.inr ⟨3,(s+1)/2-6,by decide,by omega,rfl⟩


def qd (x : ℤ) : Prop :=
    x ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,18,21,24,25,26} : Finset ℤ)

instance (x : ℤ) : Decidable (qd x) := by unfold qd; infer_instance

theorem qf {x : ℤ} (h : qd x) : 1 ≤ x ∧ x ≤ 26 := by
  simp only [qd,Finset.mem_insert,Finset.mem_singleton] at h
  omega

theorem qk {x : ℤ} (h : Both x) : qd x ∨ ∃ s, qg s x := by
  rcases h with hL|hF
  · obtain ⟨s,hs⟩ := zs hL
    by_cases hs' : 7 ≤ s
    · refine Or.inr ⟨2*s,by omega,?_⟩
      simp only [show 2*s%2=0 by omega,if_pos,show 2*s/2=s by omega]
      exact hs
    · left
      obtain ⟨hs0,rfl | ⟨i,hi,his,rfl⟩⟩ := hs
      · interval_cases s <;> decide
      · have htop : i ≤ 3 := by omega
        interval_cases s <;> interval_cases i <;> first | omega | decide
  · obtain ⟨s,hs⟩ := zo hF
    by_cases hs' : 11 ≤ s
    · refine Or.inr ⟨2*(s-4)+1,by omega,?_⟩
      simp only [if_neg (show (2*(s-4)+1)%2≠0 by omega),
        show (2*(s-4)+1)/2+4=s by omega]
      exact hs
    · left
      obtain ⟨hs0,i,hi,his,rfl⟩ := hs
      have htop : i ≤ 5 := by omega
      interval_cases s <;> interval_cases i <;> first | omega | decide

theorem qs {x : ℤ} (hx : qd x) : Both x := by
  simp only [qd,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨1,1,by decide,by decide,by decide⟩
  · exact Or.inr ⟨1,3,by decide,by decide,by decide⟩
  · exact Or.inl ⟨1,2,by decide,by decide,by decide⟩
  · exact Or.inl ⟨1,3,by decide,by decide,by decide⟩
  · exact Or.inr ⟨1,5,by decide,by decide,by decide⟩
  · exact Or.inr ⟨3,4,by decide,by decide,by decide⟩
  · exact Or.inl ⟨1,4,by decide,by decide,by decide⟩
  · exact Or.inr ⟨1,6,by decide,by decide,by decide⟩
  · exact Or.inl ⟨2,2,by decide,by decide,by decide⟩
  · exact Or.inr ⟨3,5,by decide,by decide,by decide⟩
  · exact Or.inl ⟨1,5,by decide,by decide,by decide⟩
  · exact Or.inl ⟨2,3,by decide,by decide,by decide⟩
  · exact Or.inr ⟨1,7,by decide,by decide,by decide⟩
  · exact Or.inr ⟨4,5,by decide,by decide,by decide⟩
  · exact Or.inl ⟨3,3,by decide,by decide,by decide⟩
  · exact Or.inl ⟨1,6,by decide,by decide,by decide⟩
  · exact Or.inl ⟨2,4,by decide,by decide,by decide⟩
  · exact Or.inr ⟨4,6,by decide,by decide,by decide⟩
  · exact Or.inr ⟨5,5,by decide,by decide,by decide⟩
  · exact Or.inr ⟨3,7,by decide,by decide,by decide⟩

theorem qw :
    ∀ x y : Fin 27, qd (x.val : ℤ) → qd (y.val : ℤ) → x < y →
      (∀ z : Fin 27, x < z → z < y → ¬ qd (z.val : ℤ)) →
      (1 ≤ (y.val : ℤ)-(x.val : ℤ) ∧ (y.val : ℤ)-(x.val : ℤ) ≤ 3) := by
  decide +kernel

theorem zj {x y : ℤ} (hx : qd x) (hy : qd y)
    (hc : ConsecutiveBoth x y) : Both (y-x) := by
  have hxRange := qf hx
  have hyRange := qf hy
  let a : Fin 27 := ⟨x.toNat,by omega⟩
  let b : Fin 27 := ⟨y.toNat,by omega⟩
  have ha : (a.val : ℤ)=x := Int.toNat_of_nonneg (by omega)
  have hb : (b.val : ℤ)=y := Int.toNat_of_nonneg (by omega)
  have hab : a<b := by
    have hxy := hc.1
    rw [←ha,←hb] at hxy
    exact_mod_cast hxy
  have hmid (z : Fin 27) (haz : a<z) (hzb : z<b) : ¬qd (z.val : ℤ) := by
    intro hz
    have hz1 : (a.val : ℤ) < (z.val : ℤ) := by exact_mod_cast haz
    have hz2 : (z.val : ℤ) < (b.val : ℤ) := by exact_mod_cast hzb
    rw [ha] at hz1
    rw [hb] at hz2
    exact hc.2.2.2 _ hz1 hz2 (qs hz)
  have hg := qw a b (ha.symm ▸ hx) (hb.symm ▸ hy) hab hmid
  rw [ha,hb] at hg
  have hi : y-x=1 ∨ y-x=2 ∨ y-x=3 := by omega
  rcases hi with h|h|h <;> rw [h]
  · exact Or.inr ⟨1,1,by decide,by decide,by decide⟩
  · exact Or.inr ⟨1,3,by decide,by decide,by decide⟩
  · exact Or.inr ⟨1,4,by decide,by decide,by decide⟩

theorem qu {s : ℕ} {x : ℤ} (h : qg s x) : 28 ≤ x := by
  have hmin : qi 14 ≤ qi s := zd (by decide) h.1
  have hu : qi 14=28 := by decide
  rw [hu] at hmin
  exact hmin.trans (qm h)

theorem zk {x y : ℤ} {s : ℕ} (hx : qd x) (hy : qg s y)
    (hc : ConsecutiveBoth x y) : Both (y-x) := by
  have hsmall := qf hx
  have hy28 := qu hy
  have x26 : x=26 := by
    by_contra h
    exact hc.2.2.2 26 (by omega) (by omega) (qs (by decide))
  have y28 : y=28 := by
    by_contra h
    have h28 : qg 14 28 := by
      change 14≤14 ∧ (if 14%2=0 then qj 7 28 else qe 11 28)
      refine ⟨by decide,?_⟩
      norm_num
      exact ⟨by decide,Or.inr ⟨3,by decide,by decide,by decide⟩⟩
    exact hc.2.2.2 28 (by omega) (by omega) (q8 h28)
  rw [x26,y28]
  exact Or.inr ⟨1,3,by decide,by decide,by decide⟩

theorem main : ∀ x y : ℤ, ConsecutiveBoth x y → Both (y-x) := by
  intro x y hc
  obtain hx|⟨s,hx⟩ := qk hc.2.1
  · obtain hy|⟨t,hy⟩ := qk hc.2.2.1
    · exact zj hx hy hc
    · exact zk hx hy hc
  · obtain hy|⟨t,hy⟩ := qk hc.2.2.1
    · have h1 := qu hx
      have h2 := qf hy
      have := hc.1
      omega
    · exact zv hx hy hc

end OpenMath.A272917

theorem OMA.solution : type_of% @OMA.S_oeis_a272917.main :=
  OpenMath.A272917.main
