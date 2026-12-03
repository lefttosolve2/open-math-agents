import OMAStatements.S_oeis_a182868

namespace P
open OMA.S_oeis_a182868

lemma d4 (m q : ℕ) :
    dir (4*m+q)=dir q := by
  simp only [dir,show (4*m+q) % 4=q % 4 by omega]

lemma l4 (m q : ℕ) (_hq : q < 4) :
    legLength (4*m+q)=2*m+q / 2+1 := by
  simp only [legLength]
  omega

def c4 (m : ℕ) (q : Fin 4) : ℕ × (ℤ × ℤ) :=
  match q with
  | 0 => (4*m ^ 2+2*m,(-(m : ℤ),(m : ℤ)))
  | 1 => (4*m ^ 2+4*m+1,((m : ℤ)+1,(m : ℤ)))
  | 2 => (4*m ^ 2+6*m+2,((m : ℤ)+1,-(m : ℤ) - 1))
  | 3 => (4*m ^ 2+8*m+4,(-(m : ℤ) - 1,-(m : ℤ) - 1))

lemma cm (m : ℕ) : corner (4*m)=c4 m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h0 : 4*(m+1)=4*m+3+1 := by omega
      have h3 : 4*m+3=(4*m+2)+1 := by omega
      have h2 : 4*m+2=(4*m+1)+1 := by omega
      have h1 : 4*m+1=(4*m+0)+1 := by omega
      rw [h0,corner,h3,corner,h2,corner,h1,corner,
        show 4*m+0=4*m by omega,ih]
      rw [l4 m 3 (by decide),d4 m 3,
        l4 m 2 (by decide),d4 m 2,
        l4 m 1 (by decide),d4 m 1,
        show 4*m=4*m+0 by omega,
        l4 m 0 (by decide),d4 m 0]
      have hd0 : dir 0=(1,0) := by decide
      have hd1 : dir 1=(0,-1) := by decide
      have hd2 : dir 2=(-1,0) := by decide
      have hd3 : dir 3=(0,1) := by decide
      simp only [c4,hd0,hd1,hd2,hd3]
      ext <;> push_cast <;> ring

lemma ce (m : ℕ) (q : Fin 4) :
    corner (4*m+q.val)=c4 m q := by
  fin_cases q <;> dsimp
  · simpa using cm m
  · rw [corner,cm,show 4*m=4*m+0 by omega,
      l4 m 0 (by decide),d4 m 0]
    have hd0 : dir 0=(1,0) := by decide
    simp only [c4,hd0]
    ext <;> push_cast <;> ring
  · rw [show 4*m+2=(4*m+1)+1 by omega,corner,corner,cm,
      l4 m 1 (by decide),d4 m 1,
      show 4*m=4*m+0 by omega,
      l4 m 0 (by decide),d4 m 0]
    have hd0 : dir 0=(1,0) := by decide
    have hd1 : dir 1=(0,-1) := by decide
    simp only [c4,hd0,hd1]
    ext <;> push_cast <;> ring
  · rw [show 4*m+3=(4*m+2)+1 by omega,corner,
      show 4*m+2=(4*m+1)+1 by omega,corner,corner,cm,
      l4 m 2 (by decide),d4 m 2,
      l4 m 1 (by decide),d4 m 1,
      show 4*m=4*m+0 by omega,
      l4 m 0 (by decide),d4 m 0]
    have hd0 : dir 0=(1,0) := by decide
    have hd1 : dir 1=(0,-1) := by decide
    have hd2 : dir 2=(-1,0) := by decide
    simp only [c4,hd0,hd1,hd2]
    ext <;> push_cast <;> ring

lemma g4 (r a b : ℕ) :
    ((4*r+a)*(4*r+b)).gcd 4=(a*b).gcd 4 := by
  rw [Nat.gcd_comm,Nat.gcd_rec,Nat.mul_mod,Nat.add_mod (4*r) a 4,
    Nat.add_mod (4*r) b 4]
  simp only [Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  rw [← Nat.mul_mod,← Nat.gcd_rec,Nat.gcd_comm]

def cv : Fin 4 → ℕ
  | 0 => 1 | 1 => 3 | 2 => 1 | 3 => 5

lemma cve (f : Fin 4) : (![1,3,1,5] : Fin 4 → ℕ) f=cv f := by
  fin_cases f <;> decide

def fs : Fin 4 → ℤ
  | 2 => 4 | _ => 0

lemma fse (f : Fin 4) : (if f=2 then (4 : ℤ) else 0)=fs f := by
  fin_cases f <;> decide

def gv : Fin 4 → Fin 4 → ℤ
  | 0,0 => 4 | 0,1 => 2 | 0,2 => 2 | 0,3 => 4
  | 1,0 => 4 | 1,1 => 4 | 1,2 => 2 | 1,3 => 2
  | 2,0 => 4 | 2,1 => 2 | 2,2 => 2 | 2,3 => 4
  | 3,0 => 4 | 3,1 => 2 | 3,2 => 2 | 3,3 => 4

lemma gve (f j : Fin 4) :
    ((j.val*(j.val+cv f)).gcd 4 : ℤ)=gv f j := by
  fin_cases f <;> fin_cases j <;> decide

def sv : Fin 4 → Fin 4 → ℤ
  | 0,1 => 2 | 0,2 => 2
  | 1,2 => 2 | 1,3 => 2
  | 2,1 => 2 | 2,2 => 2
  | 3,1 => 2 | 3,2 => 2
  | _,_ => 1

lemma sve (f j : Fin 4) : stride f j=sv f j := by
  fin_cases f <;> fin_cases j <;> decide

def nv : Fin 4 → Fin 4 → ℤ
  | 0,0 => 0  | 0,1 => 1  | 0,2 => 1  | 0,3 => 0
  | 1,0 => 0  | 1,1 => 0  | 1,2 => -1 | 1,3 => -1
  | 2,0 => -1 | 2,1 => -1 | 2,2 => -1 | 2,3 => -1
  | 3,0 => -1 | 3,1 => -3 | 3,2 => -3 | 3,3 => -1

lemma nve (f j : Fin 4) : center f j=nv f j := by
  fin_cases f <;> fin_cases j <;> decide

def dv : Fin 4 → ℤ × ℤ
  | 0 => (1,0) | 1 => (0,-1) | 2 => (-1,0) | 3 => (0,1)

lemma dve (q : Fin 4) : dir q.val=dv q := by
  fin_cases q <;> decide

def ss (f j : Fin 4) (r' : ℕ) : ℤ × ℤ :=
  let R1 : ℤ := (r'+1 : ℕ)
  let R2 : ℤ := (r'+2 : ℕ)
  match f,j with
  | 0,0 => (-R1,0) | 0,1 => (0,R1)  | 0,2 => (R2,0)  | 0,3 => (0,-R2)
  | 1,0 => (0,R1)  | 1,1 => (R2,0)  | 1,2 => (0,-R2) | 1,3 => (-R2,0)
  | 2,0 => (-R1,0) | 2,1 => (0,R1)  | 2,2 => (R2,0)  | 2,3 => (0,-R2)
  | 3,0 => (R2,0)  | 3,1 => (0,-R2) | 3,2 => (-R2,0) | 3,3 => (0,R2)

lemma sse (f j : Fin 4) (r' : ℕ) :
    site f j (r'+1)=ss f j r' := by
  fin_cases f <;> fin_cases j <;> rfl

def fx (f j : Fin 4) (r' : ℕ) : ℤ × ℤ :=
  let t : ℤ := (r'+1 : ℕ)
  let R : ℤ := (r'+2 : ℕ)
  match f,j with
  | 0,0 => (-t,1) | 0,1 => (1,t)  | 0,2 => (R,-1)  | 0,3 => (-1,-R)
  | 1,0 => (1,t)  | 1,1 => (R,-1) | 1,2 => (0,-R)  | 1,3 => (-R,0)
  | 2,0 => (-t,0) | 2,1 => (0,t)  | 2,2 => (R,0)   | 2,3 => (0,-R)
  | 3,0 => (R,0)  | 3,1 => (1,-R) | 3,2 => (-R,-1) | 3,3 => (0,R)

lemma fxe (f j : Fin 4) (r' : ℕ) :
    fixedSite f j (r'+1)=fx f j r' := by
  fin_cases f <;> fin_cases j <;> rfl

def s0 : Fin 4 → Fin 4 → ℕ × ℕ
  | 0,0 => (0,0) | 0,1 => (0,0) | 0,2 => (1,0) | 0,3 => (2,1)
  | 1,0 => (0,0) | 1,1 => (1,0) | 1,2 => (2,1) | 1,3 => (3,1)
  | 2,0 => (0,0) | 2,1 => (0,0) | 2,2 => (1,0) | 2,3 => (2,1)
  | 3,0 => (1,0) | 3,1 => (2,1) | 3,2 => (3,1) | 3,3 => (4,1)

def x0 : Fin 4 → Fin 4 → ℕ × ℕ
  | 0,0 => (1,0) | 0,1 => (1,0) | 0,2 => (2,0) | 0,3 => (3,0)
  | 1,0 => (1,0) | 1,1 => (2,0) | 1,2 => (2,1) | 1,3 => (3,1)
  | 2,0 => (0,0) | 2,1 => (0,0) | 2,2 => (1,0) | 2,3 => (2,1)
  | 3,0 => (1,0) | 3,1 => (2,0) | 3,2 => (3,0) | 3,3 => (4,1)

def s1 : Fin 4 → Fin 4 → ℕ × Fin 4 × ℕ
  | 0,0 => (0,3,1) | 0,1 => (1,0,1) | 0,2 => (1,1,1) | 0,3 => (1,2,2)
  | 1,0 => (1,0,1) | 1,1 => (1,1,1) | 1,2 => (1,2,2) | 1,3 => (1,3,2)
  | 2,0 => (0,3,1) | 2,1 => (1,0,1) | 2,2 => (1,1,1) | 2,3 => (1,2,2)
  | 3,0 => (1,1,1) | 3,1 => (1,2,2) | 3,2 => (1,3,2) | 3,3 => (2,0,2)

def x1 : Fin 4 → Fin 4 → ℕ × Fin 4 × ℕ
  | 0,0 => (0,3,2) | 0,1 => (1,0,2) | 0,2 => (1,1,2) | 0,3 => (1,2,3)
  | 1,0 => (1,0,2) | 1,1 => (1,1,2) | 1,2 => (1,2,2) | 1,3 => (1,3,2)
  | 2,0 => (0,3,1) | 2,1 => (1,0,1) | 2,2 => (1,1,1) | 2,3 => (1,2,2)
  | 3,0 => (1,1,1) | 3,1 => (1,2,1) | 3,2 => (1,3,1) | 3,3 => (2,0,2)

lemma aw (f j : Fin 4) (r' : ℕ) (org st : ℤ) (pos : ℤ × ℤ)
    (m_add : ℕ) (q : Fin 4) (k_off : ℕ)
    (hlen : r'+k_off ≤ 2*(r'+m_add)+q.val / 2+1)
    (hlbl : ((((4*(r'+1)+j.val)*(4*(r'+1)+j.val+cv f) : ℕ) : ℤ) -
        fs f) =
      gv f j*(org+st*((c4 (r'+m_add) q).1+(r'+k_off) : ℕ)))
    (hpos : pos=((c4 (r'+m_add) q).2.1+(r'+k_off : ℕ)*(dv q).1,
        (c4 (r'+m_add) q).2.2+(r'+k_off : ℕ)*(dv q).2)) :
    At org st (row f (4*(r'+1)+j.val)) pos := by
  refine ⟨4*(r'+m_add)+q.val,r'+k_off,?_,?_,?_⟩
  · rw [l4 _ _ q.isLt]
    exact hlen
  · dsimp only [row]
    rw [cve,fse]
    have hadd : 4*(r'+1)+j.val+cv f=4*(r'+1)+(j.val+cv f) := by omega
    have hgcd : ((4*(r'+1)+j.val)*(4*(r'+1)+j.val+cv f)).gcd 4 =
        (j.val*(j.val+cv f)).gcd 4 := by
      rw [hadd,g4]
    have hgpos : 0 < (j.val*(j.val+cv f)).gcd 4 :=
      Nat.gcd_pos_of_pos_right _ (by decide)
    rw [hgcd,gve,ce]
    have hne : gv f j ≠ 0 := by
      rw [← gve]
      exact Nat.cast_ne_zero.mpr hgpos.ne'
    refine Int.ediv_eq_of_eq_mul_left hne ?_
    rw [hlbl,mul_comm]
  · rw [ce,d4,dve]
    exact hpos

end P
open P in

theorem OMA.solution : type_of% @OMA.S_oeis_a182868.main := by
  intro f j r
  cases r with
  | zero =>
      constructor
      · refine ⟨(s0 f j).1,
          (s0 f j).2,?_,?_,?_⟩ <;>
          fin_cases f <;> fin_cases j <;> decide
      · refine ⟨(x0 f j).1,
          (x0 f j).2,?_,?_,?_⟩ <;>
          fin_cases f <;> fin_cases j <;> decide
  | succ r' =>
      constructor
      · rw [nve,
          sve,
          sse]
        refine aw f j r' _ _ _
          (s1 f j).1
          (s1 f j).2.1
          (s1 f j).2.2 ?_ ?_ ?_
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [s1]; omega)
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [s1,cv,
              fs,gv,
              nv,sv,
              c4];
             push_cast; ring)
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [s1,ss,
              c4,dv];
             ext <;> push_cast <;> ring)
      · rw [sve,
          fxe]
        refine aw f j r' _ _ _
          (x1 f j).1
          (x1 f j).2.1
          (x1 f j).2.2 ?_ ?_ ?_
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [x1]; omega)
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [x1,cv,
              fs,gv,
              sv,c4];
             push_cast; ring)
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [x1,fx,
              c4,dv];
             ext <;> push_cast <;> ring)
