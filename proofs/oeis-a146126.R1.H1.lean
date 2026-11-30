import OMAReductions.R_oeis_a146126_R1
/- The Northwest encoding lemmas below are reproduced from the accepted reduction
   under a local namespace because the source declarations are private. -/
namespace A146126NW
open Finset OMA.S_oeis_a146126
abbrev Grid (r c:ℕ):=Finset (Fin r × Fin c)
def window (n r c:ℕ):Grid n n :=
  univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-2)
def Wu {n:ℕ} (s:Grid n n):Prop :=
  ∀ p,∃ q,Adj p q ∧ (q ∈ s ↔ p ∈ s)
def validMask {n:ℕ} (s:Grid n n):Prop :=
  (∀ r ≤ 2,∀ c ≤ 2,(window n r c ∩ s).card=5) ∧ Wu s
def keep {n:ℕ} (s:Fin 3) (i:Fin n):Prop:=s.val ≤ i.val ∧ i.val + (2-s.val)<n
instance {n} (s:Fin 3) (i:Fin n):Decidable (keep s i):=by unfold keep; infer_instance
def Blocks {r c:ℕ} (S:Grid r c):Prop:=∀ u v:Fin 3,
  (S.filter (fun p => keep u p.1 ∧ keep v p.2)).card=5
instance {r c} (S:Grid r c):Decidable (Blocks S):=by unfold Blocks; infer_instance
theorem block_iff {n:ℕ} (hn:4≤n) (s:Grid n n):Blocks s ↔
    ∀ r ≤ 2,∀ c ≤ 2,((window n r c) ∩ s).card=5:=by
  have eq (u v:Fin 3):s.filter (fun p => keep u p.1 ∧ keep v p.2) =
      window n u.val v.val ∩ s:=by
    ext p
    simp only [mem_filter,window,mem_inter,mem_univ,true_and,keep]
    have:=u.isLt; have:=v.isLt
    grind
  constructor
  · intro hb r hr c hc
    exact (congrArg card (eq ⟨r,by omega⟩ ⟨c,by omega⟩)).symm.trans (hb _ _)
  · intro hb r c
    rw [eq]
    exact hb _ (by omega) _ (by omega)
def near (r:ℕ) (j:Fin 2):Fin (r+4):=⟨j.val,by omega⟩
def far (r:ℕ) (j:Fin 2):Fin (r+4):=⟨r+2+j.val,by omega⟩
def cell {r c} (S:Grid r c) (i:Fin r) (j:Fin c):ℤ :=
  if (i,j) ∈ S then 1 else 0
def scan {r:ℕ} (u:Fin 3) (f:Fin (r+4)→ℤ):ℤ :=
  ∑ i,if keep u i then f i else 0
def block {r c} (S:Grid (r+4) (c+4)) (u v:Fin 3):ℤ :=
  scan u (fun i => scan v (cell S i))
theorem Zr {r c} (S:Grid (r+4) (c+4)) (u v:Fin 3) :
    block S u v=((S.filter (fun p => keep u p.1 ∧ keep v p.2)).card:ℤ):=by
  classical
  let P (p:Fin (r+4) × Fin (c+4)):=p ∈ S ∧ keep u p.1 ∧ keep v p.2
  have he:univ.filter P=S.filter (fun p => keep u p.1 ∧ keep v p.2):=by ext p; simp [P]
  rw [←he,←sum_boole,Fintype.sum_prod_type]
  unfold block scan cell
  apply sum_congr rfl
  intro i _
  by_cases hi:keep u i
  · simp only [hi,if_true]
    apply sum_congr rfl
    intro j _
    by_cases hj:keep v j <;> by_cases hm:(i,j)∈S <;> simp [hj,hm]
  · simp [hi]
theorem scan_sub {r} (u:Fin 3) (f g:Fin (r+4)→ℤ) :
    scan u f - scan u g=scan u (fun i => f i-g i):=by
  unfold scan
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp_all
theorem scan_step {r} (v:Fin 2) (f:Fin (r+4)→ℤ) :
    scan v.succ f - scan v.castSucc f=f (far r v) - f (near r v):=by
  unfold scan
  rw [←sum_sub_distrib]
  calc
    _=∑ i,((if i=far r v then f i else 0) - (if i=near r v then f i else 0)):=by
      apply sum_congr rfl
      intro i _
      simp only [keep,near,far,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> omega
    _=_:=by simp [sum_sub_distrib]
def Yb {r c} (S:Grid (r+4) (c+4)):Prop :=
  block S 0 0=5 ∧
  (∀ j:Fin 2,scan 0 (fun i => cell S i (far c j))=scan 0 (fun i => cell S i (near c j))) ∧
  (∀ i:Fin 2,scan 0 (cell S (far r i))=scan 0 (cell S (near r i))) ∧
  ∀ i j:Fin 2,cell S (far r i) (far c j) + cell S (near r i) (near c j) =
    cell S (far r i) (near c j) + cell S (near r i) (far c j)
theorem col_step {r c} (S:Grid (r+4) (c+4)) (u:Fin 3) (j:Fin 2) :
    block S u j.succ - block S u j.castSucc =
      scan u (fun i => cell S i (far c j)) - scan u (fun i => cell S i (near c j)):=by
  unfold block
  rw [scan_sub,scan_sub]
  simp only [scan_step]
theorem row_step {r c} (S:Grid (r+4) (c+4)) (v:Fin 3) (i:Fin 2) :
    block S i.succ v - block S i.castSucc v =
      scan v (cell S (far r i)) - scan v (cell S (near r i)):=scan_step i _
theorem WV {r c} (S:Grid (r+4) (c+4)) (i j:Fin 2) :
    (block S i.succ j.succ - block S i.succ j.castSucc) -
      (block S i.castSucc j.succ - block S i.castSucc j.castSucc) =
    (cell S (far r i) (far c j) - cell S (near r i) (far c j)) -
      (cell S (far r i) (near c j) - cell S (near r i) (near c j)):=by
  rw [col_step,col_step,sub_sub_sub_comm,scan_step,scan_step]
theorem Zt {r c} (S:Grid (r+4) (c+4)):Blocks S ↔ Yb S:=by
  have hb:Blocks S ↔ ∀ u v,block S u v=5:=by
    unfold Blocks
    simp only [Zr]
    norm_cast
  rw [hb]
  constructor
  · intro h
    refine ⟨h 0 0,?_,?_,?_⟩
    · intro j
      have ht:=col_step S 0 j
      rw [h,h] at ht
      omega
    · intro i
      have ht:=row_step S 0 i
      rw [h,h] at ht
      omega
    · intro i j
      have ht:=WV S i j
      rw [h,h,h,h] at ht
      omega
  · rintro ⟨h0,hE,hS,hC⟩
    have col0 (j:Fin 2):block S 0 j.succ=block S 0 j.castSucc:=by
      have ht:=col_step S 0 j
      rw [hE] at ht
      omega
    have row0 (i:Fin 2):block S i.succ 0=block S i.castSucc 0:=by
      have ht:=row_step S 0 i
      rw [hS] at ht
      omega
    have step (u:Fin 3) (j:Fin 2):block S u j.succ=block S u j.castSucc:=by
      induction u using Fin.induction with
      | zero => exact col0 j
      | succ i ih =>
        have ht:=WV S i j
        have hc:=hC i j
        omega
    intro u v
    have root (i:Fin 3):block S i 0=5:=by
      induction i using Fin.induction with
      | zero => exact h0
      | succ i ih => exact (row0 i).trans ih
    induction v using Fin.induction with
    | zero => exact root u
    | succ j ih => exact (step u j).trans ih
abbrev lead {r:ℕ} (i:Fin (r+2)):Fin (r+4):=i.castAdd 2
abbrev headIndex (r:ℕ) (i:Fin 2):Fin (r+2):=⟨i.val,by omega⟩
theorem scan_zero {r:ℕ} (f:Fin (r+4)→ℤ):scan 0 f=∑ i:Fin (r+2),f (lead i):=by
  unfold scan
  rw [Fin.sum_univ_add (a:=r+2) (b:=2)]
  have hl (i:Fin (r+2)):keep (0:Fin 3) (i.castAdd 2):=by
    simp only [keep,Fin.val_zero,zero_le,Fin.val_castAdd,Nat.sub_zero,true_and]; omega
  have hr (i:Fin 2):¬keep (0:Fin 3) (i.natAdd (r+2)):=by
    simp only [keep,Fin.val_zero,zero_le,Fin.val_natAdd,Nat.sub_zero,true_and]; omega
  simp [hl,hr]
structure Data (r c:ℕ) where
  core:Grid (r+2) (c+2)
  east:Fin 2→Finset (Fin (r+2))
  south:Fin 2→Finset (Fin (c+2))
  deriving DecidableEq
def encode {r c} (S:Grid (r+4) (c+4)):Data r c where
  core:=univ.filter (fun p => (lead p.1,lead p.2) ∈ S)
  east j:=univ.filter (fun i => (lead i,far c j) ∈ S)
  south i:=univ.filter (fun j => (far r i,lead j) ∈ S)
def bit {α:Type*} [DecidableEq α] (s:Finset α) (i:α):ℤ :=
  if i ∈ s then 1 else 0
def corner {r c} (d:Data r c) (i j:Fin 2):ℤ :=
  bit (d.south i) (headIndex c j) + bit (d.east j) (headIndex r i) -
    bit d.core (headIndex r i,headIndex c j)
def entry {r c} (d:Data r c) (i:Fin (r+4)) (j:Fin (c+4)):ℤ :=
  Fin.addCases (m:=r+2) (n:=2)
    (fun i => Fin.addCases (m:=c+2) (n:=2) (fun j => bit d.core (i,j)) (fun j => bit (d.east j) i) j)
    (fun i => Fin.addCases (m:=c+2) (n:=2) (bit (d.south i)) (corner d i) j) i
def decode {r c} (d:Data r c):Grid (r+4) (c+4) :=
  univ.filter (fun p => entry d p.1 p.2=1)
theorem XM {r} (i:Fin 2):far r i=i.natAdd (r+2):=rfl
theorem near_lead {r} (i:Fin 2):near r i=lead (headIndex r i):=rfl
theorem Zo {α:Type*} [DecidableEq α] (s:Finset α) (i:α) :
    bit s i=1 ↔ i ∈ s:=by simp [bit]
theorem WM {r c} (d:Data r c) (x:Fin (r+4)) (y:Fin (c+4)) :
    (x,y) ∈ decode d ↔ entry d x y=1:=by
  exact mem_filter.trans (and_iff_right (mem_univ _))
theorem XD {r c} (d:Data r c):encode (decode d)=d:=by
  cases d with
  | mk core east south =>
    unfold encode
    congr 1
    · apply Finset.ext
      rintro ⟨x,y⟩
      rw [mem_filter,and_iff_right (mem_univ _),WM]
      simpa only [entry,lead,Fin.addCases_left] using Zo core (x,y)
    · funext j
      apply Finset.ext
      intro i
      rw [mem_filter,and_iff_right (mem_univ _),WM]
      simpa only [entry,lead,XM,Fin.addCases_left,Fin.addCases_right] using Zo (east j) i
    · funext i
      apply Finset.ext
      intro j
      rw [mem_filter,and_iff_right (mem_univ _),WM]
      simpa only [entry,lead,XM,Fin.addCases_left,Fin.addCases_right] using Zo (south i) j
theorem read_core {r c} (S:Grid (r+4) (c+4)) (i:Fin (r+2)) (j:Fin (c+2)) :
    bit (encode S).core (i,j)=cell S (lead i) (lead j):=by simp [encode,bit,cell]
theorem read_east {r c} (S:Grid (r+4) (c+4)) (i:Fin (r+2)) (j:Fin 2) :
    bit ((encode S).east j) i=cell S (lead i) (far c j):=by simp [encode,bit,cell]
theorem Vq {r c} (S:Grid (r+4) (c+4)) (i:Fin 2) (j:Fin (c+2)) :
    bit ((encode S).south i) j=cell S (far r i) (lead j):=by simp [encode,bit,cell]
theorem ZH {r c} (S:Grid r c) (i:Fin r) (j:Fin c) :
    cell S i j=0 ∨ cell S i j=1:=by unfold cell; split <;> simp
theorem Xy {r c} (S:Grid (r+4) (c+4)) (h:Blocks S) (i j:Fin 2) :
    corner (encode S) i j=cell S (far r i) (far c j):=by
  have hc:=((Zt S).mp h).2.2.2 i j
  simp only [corner,read_east,Vq,read_core,←near_lead]
  omega
theorem Xz {r c} (S:Grid (r+4) (c+4)) (h:Blocks S):decode (encode S)=S:=by
  ext ⟨x,y⟩
  have eq:entry (encode S) x y=cell S x y:=by
    induction x using Fin.addCases (m:=r+2) (n:=2) with
    | left i =>
      induction y using Fin.addCases (m:=c+2) (n:=2) with
      | left j => simpa only [entry,Fin.addCases_left] using read_core S i j
      | right j => simpa only [entry,Fin.addCases_left,Fin.addCases_right] using (XM j ▸ read_east S i j)
    | right i =>
      induction y using Fin.addCases (m:=c+2) (n:=2) with
      | left j => simpa only [entry,Fin.addCases_left,Fin.addCases_right] using (XM i ▸ Vq S i j)
      | right j => simpa only [entry,Fin.addCases_right] using (by simpa only [XM] using Xy S h i j:corner (encode S) i j=cell S (i.natAdd (r+2)) (j.natAdd (c+2)))
  simp [decode,eq,cell]
def Yc {r c} (d:Data r c) (j:Fin 2):Finset (Fin (r+2)) :=
  univ.filter (fun i => (i,headIndex c j) ∈ d.core)
def coreRow {r c} (d:Data r c) (i:Fin 2):Finset (Fin (c+2)) :=
  univ.filter (fun j => (headIndex r i,j) ∈ d.core)
/-- The finite choices are a core of exactly five cells; each boundary strip
is chosen among subsets with the prescribed popcount. Only the four forced
corner values need to be checked after those choices. -/
def Za {r c} (d:Data r c):Prop :=
  d.core ∈ univ.powersetCard 5 ∧
  (∀ j,d.east j ∈ univ.powersetCard (Yc d j).card) ∧
  (∀ i,d.south i ∈ univ.powersetCard (coreRow d i).card) ∧
  ∀ i j,corner d i j=0 ∨ corner d i j=1
theorem sum_bits {α:Type*} [Fintype α] [DecidableEq α] (s:Finset α) :
    ∑ i,bit s i=(s.card:ℤ):=by simp [bit]
theorem nw_core {r c} (S:Grid (r+4) (c+4)) :
    block S 0 0=((encode S).core.card:ℤ):=by
  rw [block,scan_zero]
  simp_rw [scan_zero,←read_core]
  rw [← Fintype.sum_prod_type (fun p => bit (encode S).core p),sum_bits]
theorem east_edge {r c} (S:Grid (r+4) (c+4)) (j:Fin 2) :
    scan 0 (fun i => cell S i (far c j))=((encode S).east j).card ∧
    scan 0 (fun i => cell S i (near c j))=(Yc (encode S) j).card:=by
  constructor
  · rw [scan_zero]; simp_rw [←read_east]; exact sum_bits _
  · rw [scan_zero,near_lead]; simp_rw [←read_core]
    simp [bit,Yc]
theorem Vy {r c} (S:Grid (r+4) (c+4)) (i:Fin 2) :
    scan 0 (cell S (far r i))=((encode S).south i).card ∧
    scan 0 (cell S (near r i))=(coreRow (encode S) i).card:=by
  constructor
  · rw [scan_zero]; simp_rw [←Vq]; exact sum_bits _
  · rw [scan_zero,near_lead]; simp_rw [←read_core]
    simp [bit,coreRow]
theorem Zj {r c} (S:Grid (r+4) (c+4)) (h:Blocks S):Za (encode S):=by
  obtain ⟨hn,he,hs,_⟩:=(Zt S).mp h
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_,?_,?_⟩
  · rw [nw_core] at hn
    exact_mod_cast hn
  · intro j
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    have hx:=he j
    rw [(east_edge S j).1,(east_edge S j).2] at hx
    exact_mod_cast hx
  · intro i
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    have hx:=hs i
    rw [(Vy S i).1,(Vy S i).2] at hx
    exact_mod_cast hx
  · intro i j
    rw [Xy S h]
    exact ZH _ _ _
theorem Zs {r c} (d:Data r c) (h:Za d):Blocks (decode d):=by
  obtain ⟨hn,he,hs,hc⟩:=h
  apply (Zt _).mpr
  refine ⟨?_,?_,?_,?_⟩
  · rw [nw_core,XD]
    exact_mod_cast (mem_powersetCard.mp hn).2
  · intro j
    rw [(east_edge _ _).1,(east_edge _ _).2,XD]
    exact_mod_cast (mem_powersetCard.mp (he j)).2
  · intro i
    rw [(Vy _ _).1,(Vy _ _).2,XD]
    exact_mod_cast (mem_powersetCard.mp (hs i)).2
  · intro i j
    have hval:cell (decode d) (far r i) (far c j)=corner d i j:=by
      simp only [cell,WM,XM]
      simp only [entry,Fin.addCases_right]
      rcases hc i j with h | h <;> simp [h]
    have corner_read:=congrArg (fun t => corner t i j) (XD d)
    change corner (encode (decode d)) i j=corner d i j at corner_read
    simp only [corner,Vq,read_east,read_core,←near_lead] at corner_read
    rw [hval]
    unfold corner
    linarith
end A146126NW
namespace A146126
open Finset A146126NW
abbrev Mask (m:ℕ):=Fin (2^m)
def slice {m:ℕ} (v:Mask m):Finset (Fin m) :=
  univ.filter fun j => v.val.testBit j.val=true
@[simp] theorem mem_slice {m:ℕ} (v:Mask m) (j:Fin m) :
    j ∈ slice v ↔ v.val.testBit j.val=true:=by simp [slice]
theorem Vw (m:ℕ):Function.Injective (@slice m):=by
  intro v w h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj:j < m
  · apply Bool.eq_iff_iff.mpr
    simpa using (show (⟨j,hj⟩:Fin m) ∈ slice v ↔ (⟨j,hj⟩:Fin m) ∈ slice w by rw [h])
  · have hv:v.val < 2^j:=lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hw:w.val < 2^j:=lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hv,Nat.testBit_lt_two_pow hw]
theorem Vu (m:ℕ):Function.Bijective (@slice m):=by
  refine ⟨Vw m,?_⟩
  apply (Vw m).surjective_of_finite
  apply Fintype.equivOfCardEq
  simp
abbrev Raw (r:ℕ) :=
  (Fin (r+2)→Mask (r+2)) × (Fin 2→Mask (r+2)) × (Fin 2→Mask (r+2))
def pack {r:ℕ} (A:Fin (r+2)→Mask (r+2))
    (e s:Fin 2→Mask (r+2)):Data r r where
  core:=univ.filter fun p => p.2 ∈ slice (A p.1)
  east j:=slice (e j)
  south i:=slice (s i)
def toData {r:ℕ} (X:Raw r):Data r r:=pack X.1 X.2.1 X.2.2
theorem W5 {r:ℕ} {A B:Fin (r+2)→Mask (r+2)}
    {e f g h:Fin 2→Mask (r+2)}
    (hp:pack A e g=pack B f h):A=B ∧ e=f ∧ g=h:=by
  have hcore:=congrArg Data.core hp
  have he:=congrArg Data.east hp
  have hg:=congrArg Data.south hp
  refine ⟨?_,funext (fun i => (Vu (r+2)).1 (congrFun he i)),
    funext (fun i => (Vu (r+2)).1 (congrFun hg i))⟩
  funext i
  apply (Vu (r+2)).1
  ext j
  have eq:(i,j) ∈ (pack A e g).core ↔ (i,j) ∈ (pack B f h).core:=by rw [hcore]
  simpa [pack] using eq
theorem V7 (r:ℕ):Function.Bijective (@toData r):=by
  constructor
  · rintro ⟨A,e,s⟩ ⟨B,f,t⟩ h
    obtain ⟨rfl,rfl,rfl⟩:=W5 h
    rfl
  · intro D
    let row (i:Fin (r+2)):=univ.filter fun j => (i,j) ∈ D.core
    choose A hA using fun i => (Vu (r+2)).2 (row i)
    choose E hE using fun j => (Vu (r+2)).2 (D.east j)
    choose S hS using fun i => (Vu (r+2)).2 (D.south i)
    refine ⟨(A,E,S),?_⟩
    change pack A E S=D
    cases D with
    | mk core east south =>
      unfold pack
      congr 1
      · ext p; simp [hA,row]
      · exact funext hE
      · exact funext hS
def Win {r:ℕ} (X:Raw r):Prop :=
  Za (toData X) ∧ Wu (decode (toData X))
theorem source_raw_count (r:ℕ) :
    OMA.S_oeis_a146126.a (r+4)=Nat.card {X:Raw r // Win X}:=by
  rw [SquareWindows.source_binary_count (by omega:4 ≤ r+4)]
  let equiv:=Equiv.ofBijective (@toData r) (V7 r)
  let e:{d:Data r r // Za d ∧ Wu (decode d)} ≃
      {S:Grid (r+4) (r+4) // validMask S} :=
    { toFun:=fun d => ⟨decode d.val,(block_iff (by omega) _).mp (Zs _ d.prop.1),d.prop.2⟩
      invFun:=fun S =>
        have hb:Blocks S.val:=(block_iff (by omega) _).mpr S.prop.1
        ⟨encode S.val,Zj _ hb,by rw [Xz _ hb]; exact S.prop.2⟩
      left_inv:=fun d => Subtype.ext (XD d.val)
      right_inv:=fun S => Subtype.ext (Xz _ ((block_iff (by omega) _).mpr S.prop.1)) }
  exact Nat.card_congr (e.symm.trans ((equiv.subtypeEquiv (fun X => (Iff.rfl :
    Win X ↔ Za (toData X) ∧ Wu (decode (toData X))))).symm))
def gridSlice (m:ℕ) (b:Mask (m*m)):Grid m m :=
  (slice b).map (finProdFinEquiv.symm.toEmbedding)
@[simp] theorem mem_gridSlice (m:ℕ) (b:Mask (m*m)) (i j:Fin m) :
    (i,j) ∈ gridSlice m b ↔ b.val.testBit (i.val*m+j.val)=true:=by
  rw [gridSlice,Finset.mem_map_equiv,mem_slice]
  simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
theorem Wv (m:ℕ):Function.Bijective (gridSlice m) :=
  (Equiv.finsetCongr finProdFinEquiv.symm).bijective.comp (Vu (m*m))
abbrev RawFlat (r:ℕ):=Mask ((r+2)*(r+2)) ×
  (Mask (r+2) × Mask (r+2)) × (Mask (r+2) × Mask (r+2))
def flatData {r:ℕ} (X:RawFlat r):Data r r where
  core:=gridSlice (r+2) X.1
  east:=![slice X.2.1.1,slice X.2.1.2]
  south:=![slice X.2.2.1,slice X.2.2.2]
theorem X0 (r:ℕ):Function.Bijective (@flatData r):=by
  constructor
  · rintro ⟨b,⟨e,f⟩,⟨s,t⟩⟩ ⟨b',⟨e',f'⟩,⟨s',t'⟩⟩ h
    have hb:=(Wv (r+2)).1 (congrArg Data.core h)
    have he:=congrFun (congrArg Data.east h) 0
    have hf:=congrFun (congrArg Data.east h) 1
    have hs:=congrFun (congrArg Data.south h) 0
    have ht:=congrFun (congrArg Data.south h) 1
    simp only [flatData,Matrix.cons_val_zero,Matrix.cons_val_one] at he hf hs ht
    obtain rfl:=hb
    obtain rfl:=(Vu (r+2)).1 he
    obtain rfl:=(Vu (r+2)).1 hf
    obtain rfl:=(Vu (r+2)).1 hs
    obtain rfl:=(Vu (r+2)).1 ht
    rfl
  · intro D
    obtain ⟨b,hb⟩:=(Wv (r+2)).2 D.core
    obtain ⟨e,he⟩:=(Vu (r+2)).2 (D.east 0)
    obtain ⟨f,hf⟩:=(Vu (r+2)).2 (D.east 1)
    obtain ⟨s,hs⟩:=(Vu (r+2)).2 (D.south 0)
    obtain ⟨t,ht⟩:=(Vu (r+2)).2 (D.south 1)
    refine ⟨(b,(e,f),(s,t)),?_⟩
    cases D with
    | mk core east south =>
      unfold flatData
      congr 1
      · funext j; fin_cases j <;> simp_all
      · funext j; fin_cases j <;> simp_all
def FlatWin {r:ℕ} (X:RawFlat r):Prop :=
  Za (flatData X) ∧ Wu (decode (flatData X))
theorem source_flat_count (r:ℕ) :
    OMA.S_oeis_a146126.a (r+4)=Nat.card {X:RawFlat r // FlatWin X}:=by
  rw [source_raw_count]
  let e:=(Equiv.ofBijective (@toData r) (V7 r)).trans
    (Equiv.ofBijective (@flatData r) (X0 r)).symm
  apply Nat.card_congr
  exact e.subtypeEquiv (fun X => by
    have h:flatData (e X)=toData X :=
      (Equiv.ofBijective (@flatData r) (X0 r)).apply_symm_apply (toData X)
    simp only [FlatWin,Win,h])
open Classical in
theorem source_flat_sum (r:ℕ) :
    OMA.S_oeis_a146126.a (r+4)=∑ X:RawFlat r,if FlatWin X then 1 else 0:=by
  classical
  rw [source_flat_count,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
end A146126
namespace A146126Cert
def one (v j:ℕ):ℕ:=(v >>> j) &&& 1
def weight:ℕ→ℕ→ℕ
  | 0,_ => 0
  | k+1,v => one v k + weight k v
def row (m b i:ℕ):ℕ:=(b >>> (i*m)) &&& ((1 <<< m)-1)
def colWeight:ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,_,_ => 0
  | k+1,m,b,j => one b (k*m+j) + colWeight k m b j
theorem one_eq (v j:ℕ):one v j=if v.testBit j then 1 else 0:=by
  have h:(v >>> j) &&& 1 ≤ 1:=Nat.and_le_right
  unfold one Nat.testBit
  rw [Nat.and_comm 1]
  split <;> simp_all
theorem UI (m v:ℕ) :
    weight m v=∑ j ∈ Finset.range m,if v.testBit j then 1 else 0:=by
  induction m with
  | zero => simp [weight]
  | succ m ih => rw [weight,ih,Finset.sum_range_succ,one_eq]; omega
theorem ZJ (k m b j:ℕ) :
    colWeight k m b j=∑ i ∈ Finset.range k,if b.testBit (i*m+j) then 1 else 0:=by
  induction k with
  | zero => simp [colWeight]
  | succ k ih => rw [colWeight,ih,Finset.sum_range_succ,one_eq]; omega
@[simp] theorem row_bit {m b i j:ℕ} (hj:j < m) :
    (row m b i).testBit j=b.testBit (i*m+j):=by
  simp [row,Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,
    Nat.testBit_two_pow_sub_one,hj]
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem Vv {m:ℕ} (b:Mask m):(slice b).card=weight m b.val:=by
  rw [UI,← Fin.sum_univ_eq_sum_range]
  simp only [slice,Finset.card_filter]
theorem Ww (m:ℕ) (b:Mask (m*m)) :
    (gridSlice m b).card=weight (m*m) b.val:=by
  simp only [gridSlice,Finset.card_map,Vv]
theorem Wa {r:ℕ} (X:RawFlat r) :
    (flatData X).core.card=weight ((r+2)*(r+2)) X.1.val:=Ww _ _
theorem X8 {r:ℕ} (X:RawFlat r) (j:Fin 2) :
    (Yc (flatData X) j).card=colWeight (r+2) (r+2) X.1.val j.val:=by
  rw [ZJ,← Fin.sum_univ_eq_sum_range]
  simp only [Yc,flatData,Finset.card_filter,mem_gridSlice,headIndex]
theorem X9 {r:ℕ} (X:RawFlat r) (i:Fin 2) :
    (coreRow (flatData X) i).card=weight (r+2) (row (r+2) X.1.val i.val):=by
  rw [UI,← Fin.sum_univ_eq_sum_range]
  unfold coreRow
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [flatData,mem_gridSlice,headIndex,row_bit j.isLt]
end A146126
namespace A146126Cert
def cornerOK (core east south:ℕ):Bool :=
  ((((east ^^^ south) ^^^ 3) &&& (south ^^^ core)) &&& 3) == 0
def lowerRow (m core east south:ℕ):ℕ :=
  south + (((core ^^^ east ^^^ south) &&& 3) <<< m)
def pair (e f i:ℕ):ℕ:=one e i + 2*one f i
theorem WL (a:ℕ):a &&& 3=0 ↔ ∀ j:Fin 2,a.testBit j.val=false:=by
  constructor
  · intro h j
    have hh:=congrArg (fun x => x.testBit j.val) h
    have h3:(3:ℕ).testBit j.val=true:=by fin_cases j <;> decide
    simpa only [Nat.testBit_and,h3,Bool.and_true,Nat.zero_testBit] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj:j < 2
    · simp only [Nat.testBit_and,h ⟨j,hj⟩,Bool.false_and,Nat.zero_testBit]
    · have h3:(3:ℕ).testBit j=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le
        (by decide:3 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [Nat.testBit_and,h3,Bool.and_false,Nat.zero_testBit]
theorem Xw (a e s:ℕ):cornerOK a e s=true ↔
    ∀ j:Fin 2,(one s j.val:ℤ) + one e j.val - one a j.val=0 ∨
      (one s j.val:ℤ) + one e j.val - one a j.val=1:=by
  simp only [cornerOK,beq_iff_eq,WL]
  apply forall_congr'
  intro j
  have h3:(3:ℕ).testBit j.val=true:=by fin_cases j <;> decide
  simp only [Nat.testBit_and,Nat.testBit_xor,h3,one_eq]
  cases ha:a.testBit j.val <;> cases he:e.testBit j.val <;>
    cases hs:s.testBit j.val <;> simp
theorem pair_one (e f i:ℕ) (j:Fin 2) :
    one (pair e f i) j.val=if j.val=0 then one e i else one f i:=by
  have he:one e i ≤ 1:=Nat.and_le_right
  have hf:one f i ≤ 1:=Nat.and_le_right
  unfold pair
  generalize one e i=x at *
  generalize one f i=y at *
  interval_cases x <;> interval_cases y <;> fin_cases j <;> decide
theorem WE {m a e s j:ℕ} (hs:s < 2^m) (hj:j < m) :
    (lowerRow m a e s).testBit j=s.testBit j:=by
  unfold lowerRow
  rw [Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm]
  rw [Nat.testBit_two_pow_mul_add _ hs]
  simp [hj]
theorem WF {m a e s:ℕ} (hs:s < 2^m) (j:Fin 2)
    (h:cornerOK a e s=true) :
    (lowerRow m a e s).testBit (m+j.val)=true ↔
      (one s j.val:ℤ) + one e j.val - one a j.val=1:=by
  unfold lowerRow
  rw [Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm]
  rw [Nat.testBit_two_pow_mul_add _ hs]
  simp only [show ¬m+j.val < m by omega,↓reduceIte,Nat.add_sub_cancel_left,
    Nat.testBit_and,Nat.testBit_xor]
  have h3:(3:ℕ).testBit j.val=true:=by fin_cases j <;> decide
  have hc:=(Xw a e s).mp h j
  simp only [h3,Bool.and_true,one_eq] at *
  cases ha:a.testBit j.val <;> cases he:e.testBit j.val <;>
    cases hs':s.testBit j.val <;> simp_all
end A146126Cert
namespace A146126Cert
def fullRow (m b e f i:ℕ):ℕ:=row m b i + (one e i <<< m) + (one f i <<< (m+1))
theorem row_lt (m b i:ℕ):row m b i < 2^m:=by
  apply Nat.and_lt_two_pow
  rw [Nat.shiftLeft_eq,Nat.one_mul]
  have:=Nat.two_pow_pos m
  omega
theorem Wk (m b e f i:ℕ) :
    fullRow m b e f i=2^m * pair e f i + row m b i:=by
  simp only [fullRow,pair,Nat.shiftLeft_eq,pow_succ]
  ring
theorem Wg {m b e f i j:ℕ} (hj:j < m) :
    (fullRow m b e f i).testBit j=b.testBit (i*m+j):=by
  rw [Wk,Nat.testBit_two_pow_mul_add _ (row_lt m b i)]
  simp [hj,row_bit hj]
theorem Wi (m b e f i:ℕ) (j:Fin 2) :
    (fullRow m b e f i).testBit (m+j.val)=true ↔
      (if j.val=0 then one e i else one f i)=1:=by
  rw [Wk,Nat.testBit_two_pow_mul_add _ (row_lt m b i)]
  simp only [show ¬m+j.val < m by omega,↓reduceIte,Nat.add_sub_cancel_left]
  rw [← pair_one e f i j,one_eq]
  cases h:(pair e f i).testBit j.val <;> simp
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
def east {r:ℕ} (X:RawFlat r):Fin 2→Mask (r+2):=![X.2.1.1,X.2.1.2]
def south {r:ℕ} (X:RawFlat r):Fin 2→Mask (r+2):=![X.2.2.1,X.2.2.2]
def pairAt {r:ℕ} (X:RawFlat r) (i:ℕ):ℕ:=pair X.2.1.1.val X.2.1.2.val i
theorem W6 {r:ℕ} (X:RawFlat r) (i:ℕ) (j:Fin 2) :
    one (pairAt X i) j.val=one (east X j).val i:=by
  rw [pairAt,pair_one]
  fin_cases j <;> rfl
theorem bit_slice {m:ℕ} (b:Mask m) (j:Fin m) :
    bit (slice b) j=(one b.val j.val:ℤ):=by
  simp only [bit,mem_slice,one_eq]
  split <;> rfl
theorem Zp (m:ℕ) (b:Mask (m*m)) (i j:Fin m) :
    bit (gridSlice m b) (i,j)=(one b.val (i.val*m+j.val):ℤ):=by
  simp only [bit,mem_gridSlice,one_eq]
  split <;> rfl
theorem Wb {r:ℕ} (X:RawFlat r) (i j:Fin (r+2)) :
    bit (flatData X).core (i,j)=(one (row (r+2) X.1.val i.val) j.val:ℤ):=by
  simp only [flatData,Zp,one_eq,row_bit j.isLt]
theorem flat_east {r:ℕ} (X:RawFlat r) (j:Fin 2) :
    (flatData X).east j=slice (east X j):=by
  fin_cases j <;> rfl
theorem We {r:ℕ} (X:RawFlat r) (i:Fin 2) :
    (flatData X).south i=slice (south X i):=by
  fin_cases i <;> rfl
theorem Wc {r:ℕ} (X:RawFlat r) (i j:Fin 2) :
    corner (flatData X) i j =
      (one (south X i).val j.val:ℤ) + one (pairAt X i.val) j.val -
        one (row (r+2) X.1.val i.val) j.val:=by
  simp only [corner,We,flat_east,bit_slice,Wb,
    W6,headIndex]
def Zb {r:ℕ} (X:RawFlat r):Prop :=
  weight ((r+2)*(r+2)) X.1.val=5 ∧
  (∀ j:Fin 2,weight (r+2) (east X j).val=colWeight (r+2) (r+2) X.1.val j.val) ∧
  (∀ i:Fin 2,weight (r+2) (south X i).val=weight (r+2) (row (r+2) X.1.val i.val)) ∧
  ∀ i:Fin 2,cornerOK (row (r+2) X.1.val i.val) (pairAt X i.val) (south X i).val=true
theorem X6 {r:ℕ} (X:RawFlat r) :
    Za (flatData X) ↔ Zb X:=by
  simp only [Za,Zb,mem_powersetCard,subset_univ,true_and,
    Wa,X8,X9,We,flat_east,
    Vv,Wc,Xw]
def rowMasks {r:ℕ} (X:RawFlat r):Fin (r+4)→ℕ :=
  Fin.addCases (m:=r+2) (n:=2)
    (fun i:Fin (r+2) => fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val i.val)
    (fun i:Fin 2 => lowerRow (r+2) (row (r+2) X.1.val i.val) (pairAt X i.val) (south X i).val)
theorem XA {r:ℕ} (X:RawFlat r) (h:Zb X) (i j:Fin (r+4)) :
    (i,j) ∈ decode (flatData X) ↔ (rowMasks X i).testBit j.val=true:=by
  rw [WM]
  induction i using Fin.addCases (m:=r+2) (n:=2) with
  | left i =>
    induction j using Fin.addCases (m:=r+2) (n:=2) with
    | left j =>
      simp only [entry,rowMasks,Fin.addCases_left,Fin.val_castAdd,
        Wb,one_eq,row_bit j.isLt,Wg j.isLt]
      cases hh:X.1.val.testBit (i.val*(r+2)+j.val) <;> simp
    | right j =>
      simp only [entry,rowMasks,Fin.addCases_left,Fin.addCases_right,
        Fin.val_natAdd,Wi,flat_east,bit_slice]
      fin_cases j <;> simp [east]
  | right i =>
    induction j using Fin.addCases (m:=r+2) (n:=2) with
    | left j =>
      simp only [entry,rowMasks,Fin.addCases_left,Fin.addCases_right,
        Fin.val_castAdd,WE (south X i).isLt j.isLt,We,bit_slice,one_eq]
      cases hh:(south X i).val.testBit j.val <;> simp
    | right j =>
      simp only [entry,rowMasks,Fin.addCases_right,Fin.val_natAdd,
        WF (south X i).isLt j (h.2.2.2 i),Wc]
end A146126
namespace A146126Cert
def bad (n v:ℕ):=((v ^^^ (v <<< 1)) ||| 1) &&&
  ((v ^^^ (v >>> 1)) ||| (1 <<< (n-1))) &&& ((1 <<< n)-1)
def edgeOK (n x y:ℕ):Bool:=(bad n x &&& (x ^^^ y)) == 0
def middleOK (n x y z:ℕ):Bool:=(bad n y &&& (y ^^^ x) &&& (y ^^^ z)) == 0
def Horiz (n x:ℕ) (j:Fin n):Prop :=
  ∃ k:Fin n,(k.val+1=j.val ∨ j.val+1=k.val) ∧ x.testBit k=x.testBit j
theorem horiz_iff (n x:ℕ) (j:Fin n):Horiz n x j ↔
    (0 < j.val ∧ x.testBit (j.val-1)=x.testBit j.val) ∨
    (j.val+1 < n ∧ x.testBit (j.val+1)=x.testBit j.val):=by
  constructor
  · rintro ⟨k,hk,he⟩
    rcases hk with hk | hk
    · left
      have hj:0 < j.val:=by omega
      have hkj:k.val=j.val - 1:=by omega
      exact ⟨hj,hkj ▸ he⟩
    · right
      exact ⟨by omega,hk ▸ he⟩
  · rintro (⟨hj,he⟩ | ⟨hj,he⟩)
    · exact ⟨⟨j.val-1,by omega⟩,Or.inl (by simp; omega),he⟩
    · exact ⟨⟨j.val+1,hj⟩,Or.inr rfl,he⟩
theorem bad_ok (n x:ℕ) (j:Fin n) :
    (bad n x).testBit j=false ↔ Horiz n x j:=by
  rw [horiz_iff]
  have hn:0 < n:=by have:=j.isLt; omega
  have hj:=j.isLt
  have one_shift (k:ℕ):1 <<< k=2^k:=by simp [Nat.shiftLeft_eq]
  have one_bit (k:ℕ):Nat.testBit 1 k=decide (k=0):=by
    calc
      Nat.testBit 1 k=Nat.testBit (2^0) k:=rfl
      _=decide (0=k):=Nat.testBit_two_pow
      _=decide (k=0):=by simp only [eq_comm]
  simp only [bad,one_shift,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow]
  simp only [one_bit,Nat.testBit_two_pow_sub_one,
    hj,decide_true,Bool.and_true]
  by_cases h0:j.val=0
  · simp only [h0]
    by_cases h1:n=1
    · simp [h1]
    · have h1':1 < n:=by omega
      have h2:n-1 ≠ 0:=by omega
      cases x.testBit 0 <;> cases x.testBit 1 <;> simp_all
  · have hpos:1 ≤ j.val:=by omega
    by_cases hl:j.val+1 < n
    · have hneq:n-1 ≠ j.val:=by omega
      have hpos':0 < j.val:=by omega
      cases hb:x.testBit j.val <;> cases hp:x.testBit (j.val-1) <;>
        cases hs:x.testBit (j.val+1) <;> simp_all [Nat.add_comm]
    · have heq:n-1=j.val:=by omega
      have hpos':0 < j.val:=by omega
      cases hb:x.testBit j.val <;> cases hp:x.testBit (j.val-1) <;>
        simp_all [Nat.add_comm]
theorem Vx (n v:ℕ) (hv:v < 2^n) :
    v=0 ↔ ∀ j:Fin n,v.testBit j=false:=by
  constructor
  · rintro rfl; simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hj:j<n
    · exact h ⟨j,hj⟩
    · apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
theorem bad_lt (n x:ℕ):bad n x < 2^n:=by
  have hn:0 < 2^n:=Nat.two_pow_pos n
  have hs:(1:ℕ) <<< n=2^n:=by simp [Nat.shiftLeft_eq]
  exact lt_of_le_of_lt Nat.and_le_right (by rw [hs]; omega)
theorem WN (n x y z:ℕ):middleOK n x y z=true ↔
    ∀ j:Fin n,Horiz n y j ∨ y.testBit j=x.testBit j ∨
      y.testBit j=z.testBit j:=by
  rw [middleOK,beq_iff_eq,Vx n _ (lt_of_le_of_lt Nat.and_le_left
    (lt_of_le_of_lt Nat.and_le_left (bad_lt n y)))]
  apply forall_congr'; intro j
  rw [←bad_ok]
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases (bad n y).testBit j <;> cases y.testBit j <;> cases x.testBit j <;>
    cases z.testBit j <;> decide
theorem edge_iff (n x y:ℕ):edgeOK n x y=true ↔
    ∀ j:Fin n,Horiz n x j ∨ x.testBit j=y.testBit j:=by
  rw [edgeOK,beq_iff_eq,Vx n _ (lt_of_le_of_lt Nat.and_le_left (bad_lt n x))]
  apply forall_congr'; intro j
  rw [←bad_ok]
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases (bad n x).testBit j <;> cases x.testBit j <;> cases y.testBit j <;> decide
def rowsOK (n:ℕ) (w:ℕ→ℕ):Bool :=
  edgeOK n (w 0) (w 1) &&
    (List.range (n-2)).all (fun i => middleOK n (w i) (w (i+1)) (w (i+2))) &&
    edgeOK n (w (n-1)) (w (n-2))
def GoodRows (n:ℕ) (w:ℕ→ℕ):Prop :=
  ∀ i j:Fin n,Horiz n (w i.val) j ∨
    ∃ k:Fin n,(i.val+1=k.val ∨ k.val+1=i.val) ∧
      (w i.val).testBit j.val=(w k.val).testBit j.val
theorem Vr (n:ℕ) (hn:2 ≤ n) (w:ℕ→ℕ) :
    rowsOK n w=true ↔ GoodRows n w:=by
  simp only [rowsOK,Bool.and_eq_true,List.all_eq_true,List.mem_range,WN,edge_iff]
  constructor
  · rintro ⟨⟨hfirst,hmid⟩,hlast⟩ i j
    by_cases hi:i.val=0
    · have h:=hfirst j
      rcases h with h | h
      · left; simpa [hi] using h
      · right; exact ⟨⟨1,by omega⟩,Or.inl (by simpa [hi]),by simpa [hi] using h⟩
    · by_cases hilast:i.val=n-1
      · have h:=hlast j
        rcases h with h | h
        · left; simpa [hilast] using h
        · right
          refine ⟨⟨n-2,by omega⟩,Or.inr (by simp; omega),?_⟩
          simpa [hilast] using h
      · have h:=hmid (i.val-1) (by have:=i.isLt; omega) j
        have hm:i.val-1+1=i.val:=by omega
        have hp:i.val-1+2=i.val+1:=by omega
        simp only [hm,hp] at h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr ⟨⟨i.val-1,by omega⟩,Or.inr (by simp; omega),h⟩
        · exact Or.inr ⟨⟨i.val+1,by omega⟩,Or.inl rfl,h⟩
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j
      rcases h ⟨0,by omega⟩ j with h | ⟨k,hk,heq⟩
      · exact Or.inl h
      · have hk1:k.val=1:=by rcases hk with hk | hk <;> simp at hk <;> omega
        exact Or.inr (by simpa [hk1] using heq)
    · intro i hi j
      rcases h ⟨i+1,by omega⟩ j with h | ⟨k,hk,heq⟩
      · exact Or.inl h
      · rcases hk with hk | hk
        · have hk2:k.val=i+2:=by simp at hk; omega
          exact Or.inr (Or.inr (by simpa [hk2] using heq))
        · have hk0:k.val=i:=by simp at hk; omega
          exact Or.inr (Or.inl (by simpa [hk0] using heq))
    · intro j
      rcases h ⟨n-1,by omega⟩ j with h | ⟨k,hk,heq⟩
      · exact Or.inl h
      · have hk0:k.val=n-2:=by have:=k.isLt; rcases hk with hk | hk <;> simp at hk <;> omega
        exact Or.inr (by simpa [hk0] using heq)
theorem Vs (n:ℕ) (hn:2 ≤ n) (w:ℕ→ℕ)
    (S:Finset (Fin n × Fin n))
    (mem:∀ i j:Fin n,((i,j)∈S) ↔ (w i.val).testBit j.val=true) :
    rowsOK n w=true ↔ ∀ p:Fin n × Fin n,∃ q,
      OMA.S_oeis_a146126.Adj p q ∧ (q∈S ↔ p∈S):=by
  have eqv (i k:Fin n) (j:Fin n) :
      ((w i.val).testBit j.val=(w k.val).testBit j.val) ↔
        ((k,j)∈S ↔ (i,j)∈S):=by
    rw [mem,mem]
    cases (w i.val).testBit j.val <;> cases (w k.val).testBit j.val <;> decide
  have hrow (i j:Fin n) :
      (∃ q,OMA.S_oeis_a146126.Adj (i,j) q ∧ (q∈S ↔ (i,j)∈S)) ↔
        Horiz n (w i.val) j ∨ (∃ k:Fin n,
          (i.val+1=k.val ∨ k.val+1=i.val) ∧
          (w i.val).testBit j.val=(w k.val).testBit j.val):=by
    constructor
    · rintro ⟨⟨u,v⟩,h,hh⟩
      rcases h with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
      · left
        refine ⟨v,ha.symm,?_⟩
        rw [mem,mem] at hh
        simpa using hh
      · exact Or.inr ⟨u,ha,(eqv _ _ _).mpr hh⟩
    · rintro (⟨v,ha,heq⟩ | ⟨k,ha,heq⟩)
      · refine ⟨(i,v),Or.inl ⟨rfl,ha.symm⟩,?_⟩
        rw [mem,mem,heq]
      · exact ⟨(k,j),Or.inr ⟨rfl,ha⟩,(eqv _ _ _).mp heq⟩
  rw [Vr n hn]
  simp only [GoodRows,Prod.forall,hrow]
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
def natRows {r:ℕ} (X:RawFlat r) (i:ℕ):ℕ :=
  if i < r+2 then fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val i
  else lowerRow (r+2) (row (r+2) X.1.val (i-(r+2))) (pairAt X (i-(r+2)))
    (if i=r+2 then X.2.2.1.val else X.2.2.2.val)
theorem WY {r:ℕ} (X:RawFlat r) (i:Fin (r+4)) :
    natRows X i.val=rowMasks X i:=by
  induction i using Fin.addCases (m:=r+2) (n:=2) with
  | left i => simp [natRows,rowMasks,i.isLt]
  | right i => fin_cases i <;> simp [natRows,rowMasks,south]
theorem X2 {r:ℕ} (X:RawFlat r) :
    FlatWin X ↔ Zb X ∧ rowsOK (r+4) (natRows X)=true:=by
  unfold FlatWin
  rw [X6]
  apply and_congr_right
  intro h
  exact (Vs (r+4) (by omega) (natRows X) (decode (flatData X))
    (fun i j => by rw [WY]; exact XA X h i j)).symm
end A146126
namespace A146126Cert
def masks (m k:ℕ):List ℕ:=(List.range (1 <<< m)).filter (fun v => weight m v == k)
def sumList (s:List ℕ) (f:ℕ→ℕ):ℕ:=s.foldl (fun acc x => acc + f x) 0
def topOK (n m b e f:ℕ):Bool :=
  let x:=fullRow m b e f
  edgeOK n (x 0) (x 1) && (List.range (m-2)).all (fun i => middleOK n (x i) (x (i+1)) (x (i+2)))
def complete (n m b e f:ℕ) (table:List (List ℕ)):ℕ :=
  let a:=row m b 0
  let b₁:=row m b 1
  let e₀:=one e 0 + 2*one f 0
  let e₁:=one e 1 + 2*one f 1
  let x:=fullRow m b e f (m-2)
  let y:=fullRow m b e f (m-1)
  sumList (table.getD (weight m a) []) fun s =>
    if cornerOK a e₀ s then
      let z:=lowerRow m a e₀ s
      if middleOK n x y z then
        sumList (table.getD (weight m b₁) []) fun t =>
          if cornerOK b₁ e₁ t then
            let w:=lowerRow m b₁ e₁ t
            (middleOK n y z w && edgeOK n w z).toNat
          else 0
      else 0
    else 0
end A146126Cert
namespace A146126Cert
theorem VE (s:List ℕ) (f:ℕ→ℕ):sumList s f=(s.map f).sum:=by
  have h (s:List ℕ) (a:ℕ):s.foldl (fun acc x => acc + f x) a=a + (s.map f).sum:=by
    induction s generalizing a with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,Nat.add_assoc]
  simpa [sumList] using h s 0
theorem masks_sum (m k:ℕ) (f:ℕ→ℕ) :
    sumList (masks m k) f=∑ i:Fin (2^m),if weight m i.val=k then f i.val else 0:=by
  rw [VE]
  unfold masks
  rw [←List.sum_toFinset f (List.Nodup.filter _ List.nodup_range)]
  simp only [masks,List.toFinset_filter,List.toFinset_range,Finset.sum_filter,
    beq_iff_eq,Nat.shiftLeft_eq,Nat.one_mul]
  exact (Fin.sum_univ_eq_sum_range (fun i => if weight m i=k then f i else 0) (2^m)).symm
theorem table_get (m k:ℕ) (hk:k ≤ 5) :
    ((List.range 6).map (masks m)).getD k []=masks m k:=by
  interval_cases k <;> rfl
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem WZ {r:ℕ} (X:RawFlat r) (i:ℕ) (hi:i < r+2) :
    natRows X i=fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val i:=by
  simp [natRows,hi]
theorem WW {r:ℕ} (X:RawFlat r) :
    natRows X (r+2)=lowerRow (r+2) (row (r+2) X.1.val 0) (pairAt X 0) X.2.2.1.val:=by
  simp [natRows]
theorem WX {r:ℕ} (X:RawFlat r) :
    natRows X (r+3)=lowerRow (r+2) (row (r+2) X.1.val 1) (pairAt X 1) X.2.2.2.val:=by
  simp [natRows,show ¬r+3<r+2 by omega,show r+3≠r+2 by omega]
theorem Vt {r:ℕ} (X:RawFlat r) :
    rowsOK (r+4) (natRows X) =
      (topOK (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val &&
      middleOK (r+4) (natRows X r) (natRows X (r+1)) (natRows X (r+2)) &&
      middleOK (r+4) (natRows X (r+1)) (natRows X (r+2)) (natRows X (r+3)) &&
      edgeOK (r+4) (natRows X (r+3)) (natRows X (r+2))):=by
  have htop:(List.range r).all (fun i => middleOK (r+4) (natRows X i)
      (natRows X (i+1)) (natRows X (i+2))) =
    (List.range r).all (fun i => middleOK (r+4)
      (fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val i)
      (fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val (i+1))
      (fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val (i+2))):=by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    rw [WZ X i (by omega),WZ X (i+1) (by omega),WZ X (i+2) (by omega)]
  unfold rowsOK topOK
  simp only [show r+4-2=r+2 by omega,show r+2-2=r by omega,
    show r+4-1=r+3 by omega,List.range_add (n:=r) (m:=2),List.all_append,
    List.all_map,List.range_succ,List.range_zero,List.map_nil,List.nil_append,
    List.all_cons,List.all_nil,Bool.and_true,Nat.add_zero,htop,
    WZ X 0 (by omega),WZ X 1 (by omega)]
  simp only [Function.comp_apply,Nat.add_zero,Nat.add_assoc,Bool.and_assoc]
end A146126
namespace A146126NW
open Finset
theorem Yd {r c:ℕ} (d:Data r c) (j:Fin 2) :
    (Yc d j).card ≤ d.core.card:=by
  apply card_le_card_of_injOn (fun i => (i,headIndex c j))
  · intro i hi; exact (mem_filter.mp hi).2
  · intro i hi k hk h; exact congrArg Prod.fst h
theorem YW {r c:ℕ} (d:Data r c) (i:Fin 2) :
    (coreRow d i).card ≤ d.core.card:=by
  apply card_le_card_of_injOn (fun j => (headIndex r i,j))
  · intro j hj; exact (mem_filter.mp hj).2
  · intro j hj k hk h; exact congrArg Prod.snd h
end A146126NW
namespace A146126
open Finset A146126NW A146126Cert
theorem X7 {r:ℕ} (X:RawFlat r)
    (h:weight ((r+2)*(r+2)) X.1.val=5) (j:Fin 2) :
    colWeight (r+2) (r+2) X.1.val j.val ≤ 5:=by
  rw [←X8 X j,←h,←Wa X]
  exact Yd _ _
theorem Wd {r:ℕ} (X:RawFlat r)
    (h:weight ((r+2)*(r+2)) X.1.val=5) (i:Fin 2) :
    weight (r+2) (row (r+2) X.1.val i.val) ≤ 5:=by
  rw [←X9 X i,←h,←Wa X]
  exact YW _ _
end A146126
namespace A146126Cert
def endCount (n m b e f s t:ℕ):ℕ :=
  let a:=row m b 0
  let b₁:=row m b 1
  let e₀:=pair e f 0
  let e₁:=pair e f 1
  let x:=fullRow m b e f (m-2)
  let y:=fullRow m b e f (m-1)
  if cornerOK a e₀ s then
    let z:=lowerRow m a e₀ s
    if middleOK n x y z then
      if cornerOK b₁ e₁ t then
        let w:=lowerRow m b₁ e₁ t
        (middleOK n y z w && edgeOK n w z).toNat
      else 0
    else 0
  else 0
def Xr (n m b:ℕ) (table:List (List ℕ)):ℕ :=
  sumList (table.getD (colWeight m m b 0) []) fun e =>
    sumList (table.getD (colWeight m m b 1) []) fun f =>
      if topOK n m b e f then complete n m b e f table else 0
theorem XE (n m b e f s t:ℕ) :
    endCount n m b e f s t=0 ∨ endCount n m b e f s t=1:=by
  have generic:∀ b:Bool,b.toNat=0 ∨ b.toNat=1:=by decide
  dsimp only [endCount]
  split_ifs <;> first | exact generic _ | simp
end A146126Cert
namespace A146126Cert
theorem XF (n m b e f s t:ℕ) :
    endCount n m b e f s t=1 ↔
    cornerOK (row m b 0) (pair e f 0) s=true ∧
    middleOK n (fullRow m b e f (m-2)) (fullRow m b e f (m-1))
      (lowerRow m (row m b 0) (pair e f 0) s)=true ∧
    cornerOK (row m b 1) (pair e f 1) t=true ∧
    middleOK n (fullRow m b e f (m-1)) (lowerRow m (row m b 0) (pair e f 0) s)
      (lowerRow m (row m b 1) (pair e f 1) t)=true ∧
    edgeOK n (lowerRow m (row m b 1) (pair e f 1) t)
      (lowerRow m (row m b 0) (pair e f 0) s)=true:=by
  dsimp only [endCount]
  split_ifs <;> simp_all [Bool.and_eq_true]
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem all_two (p:Fin 2→Prop):(∀ i,p i) ↔ p 0 ∧ p 1:=by
  constructor
  · intro h; exact ⟨h 0,h 1⟩
  · intro h i; fin_cases i; exact h.1; exact h.2
def Success {r:ℕ} (X:RawFlat r):Prop :=
  weight ((r+2)*(r+2)) X.1.val=5 ∧
  weight (r+2) X.2.1.1.val=colWeight (r+2) (r+2) X.1.val 0 ∧
  weight (r+2) X.2.1.2.val=colWeight (r+2) (r+2) X.1.val 1 ∧
  topOK (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val=true ∧
  weight (r+2) X.2.2.1.val=weight (r+2) (row (r+2) X.1.val 0) ∧
  weight (r+2) X.2.2.2.val=weight (r+2) (row (r+2) X.1.val 1) ∧
  endCount (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val X.2.2.1.val X.2.2.2.val=1
theorem X4 {r:ℕ} (X:RawFlat r):FlatWin X ↔ Success X:=by
  rw [X2]
  simp only [Zb,all_two,east,south,Matrix.cons_val_zero,
    Matrix.cons_val_one,Fin.val_zero,Fin.val_one,Vt,Bool.and_eq_true,
    WZ X r (by omega),WZ X (r+1) (by omega),
    WW,WX,Success,XF,
    show r+2-2=r by omega,show r+2-1=r+1 by omega,pairAt]
  tauto
open Classical in
theorem eachCell {r:ℕ} (X:RawFlat r) :
    (if FlatWin X then 1 else 0) =
    (if weight ((r+2)*(r+2)) X.1.val=5 then
    if weight (r+2) X.2.1.1.val=colWeight (r+2) (r+2) X.1.val 0 then
    if weight (r+2) X.2.1.2.val=colWeight (r+2) (r+2) X.1.val 1 then
    if topOK (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val then
    if weight (r+2) X.2.2.1.val=weight (r+2) (row (r+2) X.1.val 0) then
    if weight (r+2) X.2.2.2.val=weight (r+2) (row (r+2) X.1.val 1) then
      endCount (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val X.2.2.1.val X.2.2.2.val
    else 0 else 0 else 0 else 0 else 0 else 0):=by
  rw [X4]
  have h:=XE (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val X.2.2.1.val X.2.2.2.val
  unfold Success
  split_ifs <;> tauto
end A146126
namespace A146126Cert
open Finset
theorem push {ι:Type*} [Fintype ι] (p:Prop) [Decidable p] (f:ι→ℕ) :
    (if p then ∑ i,f i else 0)=∑ i,if p then f i else 0:=by
  by_cases h:p <;> simp [h]
theorem Z7 (n m b e f:ℕ)
    (ha:weight m (row m b 0) ≤ 5) (hb:weight m (row m b 1) ≤ 5) :
    complete n m b e f ((List.range 6).map (masks m)) =
      ∑ s:Fin (2^m),∑ t:Fin (2^m),
        if weight m s.val=weight m (row m b 0) then
        if weight m t.val=weight m (row m b 1) then endCount n m b e f s.val t.val else 0 else 0:=by
  simp only [complete,table_get m _ ha,table_get m _ hb,masks_sum,push]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [endCount,pair]
  split_ifs <;> simp_all [pair]
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem Xt (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) =
      ∑ e:Mask (r+2),∑ f:Mask (r+2),∑ s:Mask (r+2),∑ t:Mask (r+2),
        if weight (r+2) e.val=colWeight (r+2) (r+2) b.val 0 then
        if weight (r+2) f.val=colWeight (r+2) (r+2) b.val 1 then
        if topOK (r+4) (r+2) b.val e.val f.val then
        if weight (r+2) s.val=weight (r+2) (row (r+2) b.val 0) then
        if weight (r+2) t.val=weight (r+2) (row (r+2) b.val 1) then
          endCount (r+4) (r+2) b.val e.val f.val s.val t.val
        else 0 else 0 else 0 else 0 else 0:=by
  let X:RawFlat r:=(b,(0,0),(0,0))
  have h0:=X7 X hc 0
  have h1:=X7 X hc 1
  have hr0:=Wd X hc 0
  have hr1:=Wd X hc 1
  change colWeight (r+2) (r+2) b.val 0 ≤ 5 at h0
  change colWeight (r+2) (r+2) b.val 1 ≤ 5 at h1
  change weight (r+2) (row (r+2) b.val 0) ≤ 5 at hr0
  change weight (r+2) (row (r+2) b.val 1) ≤ 5 at hr1
  simp only [Xr,table_get (r+2) _ h0,table_get (r+2) _ h1,
    masks_sum,Z7 _ _ _ _ _ hr0 hr1,push]
open Classical in
theorem source_unpruned_sum (r:ℕ) :
    OMA.S_oeis_a146126.a (r+4) =
    ∑ b:Mask ((r+2)*(r+2)),if weight ((r+2)*(r+2)) b.val=5 then
      Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) else 0:=by
  rw [source_flat_sum]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hc:weight ((r+2)*(r+2)) b.val=5
  · rw [if_pos hc,Xt r b hc]
    iterate 4 (apply Finset.sum_congr rfl; intro _ _)
    rw [eachCell]
    simp only [hc,↓reduceIte]
  · simp_rw [eachCell]
    simp [hc]
end A146126
namespace A146126Cert
def sumRange:ℕ→ℕ→(ℕ→ℕ)→ℕ
  | 0,_,_ => 0
  | k+1,i,f => f i + sumRange k (i+1) f
def XX (m:ℕ):ℕ:=sumRange m 0 (fun i => 1 <<< (i*m))
def pruneMask (m:ℕ):ℕ:=sumRange (m-1) 0 (fun i => ((1 <<< (m-1))-1) <<< (i*m))
def W1 (m b:ℕ):Bool :=
  let all:=(1 <<< (m*m))-1
  let left:=(b <<< 1) &&& (all ^^^ XX m)
  let right:=(b >>> 1) &&& (all ^^^ (XX m <<< (m-1)))
  let adjacent:=left ||| right ||| (b <<< m) ||| (b >>> m)
  (b &&& pruneMask m &&& (all ^^^ (adjacent &&& all))) == 0
def Zg (m b p:ℕ):Bool :=
  (p % m != 0 && b.testBit (p-1)) || (p % m + 1 < m && b.testBit (p+1)) ||
  (m ≤ p && b.testBit (p-m)) || b.testBit (p+m)
def Vb (m b:ℕ) (ps:List ℕ) (upper:ℕ):ℕ :=
  ps.foldl (fun bound p =>
    if p / m + 1 < m && p % m + 1 < m && !Zg m b p then min bound (p+m+1)
    else bound) upper
-- Only these six fixed widths occur in the target. This certificate concerns
-- fixed masks,not the variable core or its enumeration.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem XZ:∀ w:Fin 6,let m:=w.val + 5;
    pruneMask m < 2^(m*m) ∧ ∀ p:Fin 100,
      (pruneMask m).testBit p.val=decide (p.val / m + 1 < m ∧ p.val % m + 1 < m) ∧
      (XX m).testBit p.val=decide (p.val < m*m ∧ p.val % m=0) ∧
      (XX m <<< (m-1)).testBit p.val =
        decide (p.val < m*m ∧ p.val % m=m-1):=by decide +kernel
theorem mask_spec (m p:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) (hp:p < m*m) :
    (pruneMask m).testBit p=decide (p / m + 1 < m ∧ p % m + 1 < m) ∧
    (XX m).testBit p=decide (p % m=0) ∧
    (XX m <<< (m-1)).testBit p=decide (p % m=m-1):=by
  have hh:=(XZ ⟨m-5,by omega⟩).2 ⟨p,by nlinarith⟩
  have he:m-5+5=m:=by omega
  simpa only [he,hp,true_and] using hh
theorem Vo (m:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    pruneMask m < 2^(m*m):=by
  have hh:=(XZ ⟨m-5,by omega⟩).1
  have he:m-5+5=m:=by omega
  simpa only [he] using hh
theorem Zi (m b p:ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hp:p < m*m) (hcol:p % m + 1 < m) :
    (((b <<< 1) &&& (((1 <<< (m*m))-1) ^^^ XX m)) |||
      ((b >>> 1) &&& (((1 <<< (m*m))-1) ^^^ (XX m <<< (m-1)))) |||
       (b <<< m) ||| (b >>> m)).testBit p=Zg m b p:=by
  have hs:=mask_spec m p hm hm' hp
  have hlast:p % m ≠ m-1:=by omega
  have hshift (k:ℕ):1 <<< k=2^k:=by simp [Nat.shiftLeft_eq]
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,hshift,
    Nat.testBit_two_pow_sub_one,hp,decide_true,hs.2.1,hs.2.2,
    hlast,decide_false,Bool.xor_false,Bool.and_true,Zg,
    hcol,Nat.add_comm]
  by_cases hz:p % m=0
  · simp [hz]
  · have hp1:1 ≤ p:=by
      by_contra hh
      apply hz
      have he:p=0:=by omega
      simp [he]
    have hz':(p % m == 0)=false:=by simpa using hz
    simp [bne,hz,hz',hp1]
def Zc (m b:ℕ):Prop :=
  ∀ p,p < m*m→p / m + 1 < m→p % m + 1 < m →
    b.testBit p=true→Zg m b p=true
theorem W2 (m b:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    W1 m b=true ↔ Zc m b:=by
  have hs (p:ℕ) (hp:p < m*m):=mask_spec m p hm hm' hp
  have allbit (p:ℕ) (hp:p < m*m) :
      (((1:ℕ) <<< (m*m))-1).testBit p=true:=by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hp]
  constructor
  · intro h p hp hr hc hb
    rw [W1,beq_iff_eq] at h
    have hh:=congrArg (fun v:ℕ => v.testBit p) h
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hh
    rw [allbit p hp,(hs p hp).1,
      Zi m b p hm hm' hp hc] at hh
    simpa [hr,hc,hb] using hh
  · intro h
    rw [W1,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    by_cases hp:p < m*m
    · rw [allbit p hp,(hs p hp).1]
      by_cases hr:p / m + 1 < m
      · by_cases hc:p % m + 1 < m
        · rw [Zi m b p hm hm' hp hc]
          by_cases hb:b.testBit p=true
          · simp [hr,hc,hb,h p hp hr hc hb]
          · simp [hr,hc,hb]
        · simp [hc]
      · simp [hr]
    · have he:(pruneMask m).testBit p=false:=by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (Vo m hm hm')
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp [he]
theorem Vc (m b q upper:ℕ) (ps:List ℕ) :
    q < Vb m b ps upper ↔ q < upper ∧
      ∀ p ∈ ps,p / m + 1 < m→p % m + 1 < m →
        Zg m b p=false→q < p+m+1:=by
  induction ps generalizing upper with
  | nil => simp [Vb]
  | cons p ps ih =>
    change q < Vb m b ps
      (if p / m + 1 < m && p % m + 1 < m && !Zg m b p
       then min upper (p+m+1) else upper) ↔ _
    rw [ih]
    by_cases hr:p / m + 1 < m
    · by_cases hc:p % m + 1 < m
      · cases ha:Zg m b p <;> simp [hr,hc,ha,lt_min_iff,and_assoc,and_left_comm]
      · simp [hr,hc]
    · simp [hr]
theorem Zh (m b B p q:ℕ) (hm:0 < m)
    (hp:p+m < q) (hbits:∀ j < q,B.testBit j=b.testBit j) :
    Zg m B p=Zg m b p:=by
  simp only [Zg,hbits (p-1) (by omega),hbits (p+1) (by omega),
    hbits (p-m) (by omega),hbits (p+m) hp]
theorem Ve (m b B q upper:ℕ) (ps:List ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10)
    (hB:W1 m B=true)
    (hbits:∀ j < q,B.testBit j=b.testBit j)
    (hps:∀ p ∈ ps,p < m*m ∧ b.testBit p=true)
    (hq:q < upper):q < Vb m b ps upper:=by
  apply (Vc m b q upper ps).mpr
  refine ⟨hq,?_⟩
  intro p hp hr hc ha
  by_contra hh
  have hpm:p+m < q:=by omega
  have hb:B.testBit p=true:=by rw [hbits p (by omega)]; exact (hps p hp).2
  have hf:=(W2 m B hm hm').mp hB p (hps p hp).1 hr hc hb
  rw [Zh m b B p q (by omega) hpm hbits,ha] at hf
  contradiction
end A146126Cert
namespace A146126Cert
theorem WB (m b:ℕ) (hm:2 ≤ m) (w:ℕ→ℕ)
    (hgood:GoodRows (m+2) w)
    (hcore:∀ i < m,∀ j < m,(w i).testBit j=b.testBit (i*m+j)) :
    Zc m b:=by
  intro p hp hr hc hb
  have hi:p / m < m:=by omega
  have hj:p % m < m:=by omega
  have hbase:p / m * m + p % m=p:=by simpa [Nat.mul_comm] using Nat.div_add_mod p m
  have hcur:(w (p / m)).testBit (p % m)=true:=by
    rw [hcore _ hi _ hj,hbase,hb]
  have hh:=hgood ⟨p/m,by omega⟩ ⟨p%m,by omega⟩
  simp only [Zg,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    bne_iff_ne]
  rcases hh with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
  · have hkm:k.val < m:=by rcases hk with hk | hk <;> dsimp at hk <;> omega
    have hn:b.testBit (p/m*m+k.val)=true:=by
      rw [← hcore _ hi _ hkm]
      exact he.trans hcur
    rcases hk with hk | hk
    · have hzero:p % m ≠ 0:=by dsimp at hk; omega
      have hind:p/m*m+k.val=p-1:=by dsimp at hk; omega
      rw [hind] at hn
      exact Or.inl (Or.inl (Or.inl ⟨hzero,hn⟩))
    · have hind:p/m*m+k.val=p+1:=by dsimp at hk; omega
      rw [hind] at hn
      exact Or.inl (Or.inl (Or.inr ⟨hc,hn⟩))
  · have hkm:k.val < m:=by rcases hk with hk | hk <;> dsimp at hk <;> omega
    have hn:b.testBit (k.val*m+p%m)=true:=by
      rw [← hcore _ hkm _ hj]
      exact he.symm.trans hcur
    rcases hk with hk | hk
    · have hind:k.val*m+p%m=p+m:=by dsimp at hk; nlinarith
      rw [hind] at hn
      exact Or.inr hn
    · have hpos:m ≤ p:=by
        dsimp at hk
        have hh:1 ≤ p/m:=by omega
        calc
          m=1*m:=by simp
          _ ≤ p/m*m:=Nat.mul_le_mul_right m hh
          _ ≤ p/m*m+p%m:=Nat.le_add_right _ _
          _=p:=hbase
      have hadd:k.val*m+p%m+m=p:=by dsimp at hk; nlinarith
      have hind:k.val*m+p%m=p-m:=by omega
      rw [hind] at hn
      exact Or.inl (Or.inr ⟨hpos,hn⟩)
end A146126Cert
namespace A146126
open A146126Cert
theorem X3 {r:ℕ} (X:RawFlat r)
    (hr:3 ≤ r) (hr':r ≤ 8) (h:FlatWin X) :
    W1 (r+2) X.1.val=true:=by
  apply (W2 (r+2) X.1.val (by omega) (by omega)).mpr
  apply WB (r+2) X.1.val (by omega) (natRows X)
  · exact (Vr (r+4) (by omega) (natRows X)).mp ((X2 X).mp h).2
  · intro i hi j hj
    simp only [natRows,hi,↓reduceIte]
    exact Wg hj
end A146126
namespace A146126Cert
def Ye (n m b:ℕ) (table:List (List ℕ)):ℕ :=
  if W1 m b then Xr n m b table else 0
end A146126Cert
namespace A146126
open Finset A146126Cert
open Classical in
theorem Xv (r:ℕ)
    (b:Mask ((r+2)*(r+2))) (hr:3 ≤ r) (hr':r ≤ 8)
    (hc:weight ((r+2)*(r+2)) b.val=5)
    (hn:W1 (r+2) b.val ≠ true) :
    Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2)))=0:=by
  rw [Xt r b hc]
  iterate 4 (apply Finset.sum_eq_zero; intro _ _)
  rename_i e he f hf s hs t ht
  let X:RawFlat r:=(b,(e,f),(s,t))
  have hwin:¬ FlatWin X:=by
    intro hh
    exact hn (X3 X hr hr' hh)
  have hh:=eachCell X
  simp only [X,hc,↓reduceIte,hwin] at hh
  exact hh.symm
theorem YE (r:ℕ)
    (b:Mask ((r+2)*(r+2))) (hr:3 ≤ r) (hr':r ≤ 8)
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) =
    Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  unfold Ye
  by_cases hn:W1 (r+2) b.val=true
  · simp [hn]
  · rw [if_neg hn,Xv r b hr hr' hc hn]
open Classical in
theorem source_pruned_sum (r:ℕ) (hr:3 ≤ r) (hr':r ≤ 8) :
    OMA.S_oeis_a146126.a (r+4) =
    ∑ b:Mask ((r+2)*(r+2)),if weight ((r+2)*(r+2)) b.val=5 then
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) else 0:=by
  rw [source_unpruned_sum]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hc:weight ((r+2)*(r+2)) b.val=5
  · simp only [hc,↓reduceIte,YE r b hr hr' hc]
  · simp [hc]
end A146126
-- COLUMN OPTIMIZATION START
namespace A146126Cert
def ZL (m b j:ℕ):ℕ:=sumRange m 0 (fun i => one b (i*m+j) <<< i)
def innerOK (m b:ℕ):Bool :=
  W1 m b && W1 m (((1 <<< (m*m))-1) ^^^ b)
def V8 (m h g e f:ℕ):Bool :=
  let L:=(1 <<< (m-1))-1
  ((bad m g &&& (g ^^^ h) &&& (g ^^^ e) &&& L) == 0) &&
  ((bad m e &&& (e ^^^ g) &&& (e ^^^ f) &&& L) == 0) &&
  ((bad m f &&& (f ^^^ e) &&& L) == 0)
end A146126Cert
namespace A146126Cert
theorem WK (k v:ℕ) :
    v &&& (2^k-1)=0 ↔ ∀ j:Fin k,v.testBit j.val=false:=by
  rw [Vx k _ (Nat.and_lt_two_pow _ (by have:=Nat.two_pow_pos k; omega))]
  apply forall_congr'; intro j
  simp [Nat.testBit_and,Nat.testBit_two_pow_sub_one,j.isLt]
theorem WO (n k x y z:ℕ) (hk:k ≤ n) :
    (bad n y &&& (y ^^^ x) &&& (y ^^^ z) &&& (2^k-1))=0 ↔
      ∀ j:Fin k,Horiz n y (j.castLE hk) ∨ y.testBit j.val=x.testBit j.val ∨
        y.testBit j.val=z.testBit j.val:=by
  rw [WK]
  apply forall_congr'; intro j
  rw [←bad_ok]
  simp only [Fin.coe_castLE,Nat.testBit_and,Nat.testBit_xor]
  cases (bad n y).testBit j.val <;> cases y.testBit j.val <;>
    cases x.testBit j.val <;> cases z.testBit j.val <;> decide
theorem XC (n k x y:ℕ) (hk:k ≤ n) :
    (bad n x &&& (x ^^^ y) &&& (2^k-1))=0 ↔
      ∀ j:Fin k,Horiz n x (j.castLE hk) ∨ x.testBit j.val=y.testBit j.val:=by
  rw [WK]
  apply forall_congr'; intro j
  rw [←bad_ok]
  simp only [Fin.coe_castLE,Nat.testBit_and,Nat.testBit_xor]
  cases (bad n x).testBit j.val <;> cases x.testBit j.val <;>
    cases y.testBit j.val <;> decide
end A146126Cert
namespace A146126Cert
open Finset
theorem VN (len start:ℕ) (f:ℕ→ℕ) :
    sumRange len start f=∑ p ∈ Ico start (start+len),f p:=by
  induction len generalizing start with
  | zero => simp [sumRange]
  | succ len ih =>
    rw [sumRange,ih]
    simpa only [Nat.add_assoc,Nat.add_comm 1 len] using
      (Finset.sum_eq_sum_Ico_succ_bot (by omega:start  <  start+(len+1)) f).symm
end A146126Cert
namespace A146126Cert
open Finset
theorem ZS (m b j:ℕ) :
    ZL m b j=∑ i ∈ (range m).filter (fun i => b.testBit (i*m+j)=true),2^i:=by
  rw [ZL,VN]
  simp only [Nat.zero_add,Nat.Ico_zero_eq_range,Finset.sum_filter,one_eq,Nat.shiftLeft_eq]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all
theorem ZO (m b j i:ℕ) :
    (ZL m b j).testBit i=(decide (i  <  m) && b.testBit (i*m+j)):=by
  apply Bool.eq_iff_iff.mpr
  rw [ZS]
  rw [←Nat.mem_bitIndices,←List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow]
  simp
theorem ZP {m b j i:ℕ} (hi:i  <  m) :
    (ZL m b j).testBit i=b.testBit (i*m+j):=by
  simp [ZO,hi]
def Ze (m b p:ℕ):Prop :=
  (p % m ≠ 0 ∧ b.testBit (p-1)=b.testBit p) ∨
  (p % m + 1  <  m ∧ b.testBit (p+1)=b.testBit p) ∨
  (m ≤ p ∧ b.testBit (p-m)=b.testBit p) ∨ b.testBit (p+m)=b.testBit p
def Zd (m b:ℕ):Prop :=
  ∀ p,p  <  m*m→p / m + 1  <  m→p % m + 1  <  m→Ze m b p
theorem W8 (m b:ℕ) (hm:0  <  m) :
    (Zc m b ∧ Zc m (((1 <<< (m*m))-1) ^^^ b)) ↔ Zd m b:=by
  have allbit (p:ℕ) (hp:p  <  m*m) :
      (((1:ℕ) <<< (m*m))-1).testBit p=true:=by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hp]
  have hpadd (p:ℕ) (hp:p  <  m*m) (hr:p / m + 1  <  m):p+m  <  m*m:=by
    have he:=Nat.mod_add_div p m
    have hlo:=Nat.mod_lt p hm
    have hmul:=Nat.mul_le_mul_left m (show p/m+2 ≤ m by omega)
    simp only [Nat.mul_add,Nat.mul_two] at hmul
    omega
  have pointwise (p:ℕ) (hp:p  <  m*m) (hr:p / m + 1  <  m) :
      ((b.testBit p=true→Zg m b p=true) ∧
      ((((1 <<< (m*m))-1) ^^^ b).testBit p=true →
        Zg m (((1 <<< (m*m))-1) ^^^ b) p=true)) ↔ Ze m b p:=by
    have hp':=hpadd p hp hr
    simp only [Zg,Nat.testBit_xor,allbit p hp,allbit (p-1) (by omega),
      allbit (p+1) (by omega),allbit (p-m) (by omega),allbit (p+m) hp',Ze]
    cases b.testBit p <;> cases b.testBit (p-1) <;> cases b.testBit (p+1) <;>
      cases b.testBit (p-m) <;> cases b.testBit (p+m) <;> simp [Bool.or_eq_true,Bool.and_eq_true] <;> tauto
  constructor
  · intro h p hp hr hc
    exact (pointwise p hp hr).mp ⟨h.1 p hp hr hc,h.2 p hp hr hc⟩
  · intro h
    constructor <;> intro p hp hr hc
    · exact ((pointwise p hp hr).mpr (h p hp hr hc)).1
    · exact ((pointwise p hp hr).mpr (h p hp hr hc)).2
theorem Wy (m b:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    innerOK m b=true ↔ Zd m b:=by
  simp only [innerOK,Bool.and_eq_true,W2 m b hm hm',
    W2 m (((1 <<< (m*m))-1) ^^^ b) hm hm',W8 m b (by omega)]
end A146126Cert
namespace A146126Cert
theorem Ui (n m:ℕ) (hm:2 ≤ m) (w:ℕ→ℕ) :
    (edgeOK n (w 0) (w 1) &&
      (List.range (m-2)).all (fun i => middleOK n (w i) (w (i+1)) (w (i+2))))=true ↔
    ∀ i:Fin (m-1),∀ j:Fin n,Horiz n (w i.val) j ∨
      (0  <  i.val ∧ (w i.val).testBit j.val=(w (i.val-1)).testBit j.val) ∨
      (w i.val).testBit j.val=(w (i.val+1)).testBit j.val:=by
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,edge_iff,WN]
  constructor
  · rintro ⟨hfirst,hmid⟩ i j
    by_cases hi:i.val=0
    · rcases hfirst j with h | h
      · left; simpa [hi] using h
      · right; right; simpa [hi] using h
    · have h:=hmid (i.val-1) (by have:=i.isLt; omega) j
      have h1:i.val-1+1=i.val:=by omega
      have h2:i.val-1+2=i.val+1:=by omega
      simp only [h1,h2] at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨by omega,h⟩)
      · exact Or.inr (Or.inr h)
  · intro h
    constructor
    · intro j
      have h0:=h ⟨0,by omega⟩ j
      simpa using h0
    · intro i hi j
      have hs:=h ⟨i+1,by omega⟩ j
      simpa [Nat.add_assoc] using hs
end A146126Cert
namespace A146126Cert
def TopPoint (m b e f i j:ℕ):Prop :=
  (0  <  j ∧ (fullRow m b e f i).testBit (j-1)=(fullRow m b e f i).testBit j) ∨
  (j+1  <  m+2 ∧ (fullRow m b e f i).testBit (j+1)=(fullRow m b e f i).testBit j) ∨
  (0  <  i ∧ (fullRow m b e f (i-1)).testBit j=(fullRow m b e f i).testBit j) ∨
  (fullRow m b e f (i+1)).testBit j=(fullRow m b e f i).testBit j
theorem Uc (m b e f:ℕ) (hm:2 ≤ m) :
    topOK (m+2) m b e f=true ↔
      ∀ i:Fin (m-1),∀ j:Fin (m+2),TopPoint m b e f i.val j.val:=by
  rw [topOK,Ui (m+2) m hm]
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  rw [horiz_iff]
  simp only [TopPoint]
  tauto
theorem Uf (m b e f i j:ℕ) (hm:0  <  m) (hi:i+1  <  m) (hj:j+1  <  m) :
    TopPoint m b e f i j ↔ Ze m b (i*m+j):=by
  have hjlt:j  <  m:=by omega
  have hmod:(i*m+j)%m=j:=by simp [Nat.add_mod,Nat.mod_eq_of_lt hjlt]
  have hbound:m ≤ i*m+j ↔ 0  <  i:=by
    constructor
    · intro h
      by_contra h'
      have hi0:i=0:=by omega
      simp only [hi0,Nat.zero_mul,Nat.zero_add] at h
      omega
    · intro h; have hh:=Nat.mul_le_mul_right m h; omega
  have hd:(i+1)*m+j=i*m+j+m:=by ring
  simp only [TopPoint,Ze,Wg hjlt,
    Wg (show j - 1  <  m by omega),Wg (show j + 1  <  m by omega),
    hmod,hbound,hj,show j + 1  <  m + 2 by omega,true_and,hd]
  by_cases hi0:i=0
  · subst i
    simp only [Nat.zero_mul,Nat.zero_add,lt_self_iff_false,false_and,false_or]
    by_cases hj0:j=0
    · subst j; simp
    · have hjpos:0 < j:=by omega
      simp [hj0,hjpos]
  · have hipos:0 < i:=by omega
    have hu:(i-1)*m+j=i*m+j-m:=by
      have he:(i-1)*m+m=i*m:=by
        conv_rhs => rw [show i=(i-1)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
    by_cases hj0:j=0
    · subst j
      simp [hipos,hu]
    · have hjpos:0 < j:=by omega
      have hl:i*m+(j-1)=i*m+j-1:=by omega
      simp [hipos,hjpos,hj0,hu,hl,Nat.add_assoc]
end A146126Cert
namespace A146126Cert
theorem Wh (m b e f i:ℕ):(fullRow m b e f i).testBit m=e.testBit i:=by
  apply Bool.eq_iff_iff.mpr
  simpa [one_eq] using Wi m b e f i (0:Fin 2)
theorem Wj (m b e f i:ℕ):(fullRow m b e f i).testBit (m+1)=f.testBit i:=by
  apply Bool.eq_iff_iff.mpr
  simpa [one_eq] using Wi m b e f i (1:Fin 2)
theorem Ug (m b e f:ℕ) (hm:2 ≤ m) (i:Fin (m-1)) :
    TopPoint m b e f i.val (m-1) ↔
      Horiz m (ZL m b (m-1)) (i.castLT (by omega)) ∨
      (ZL m b (m-1)).testBit i.val=(ZL m b (m-2)).testBit i.val ∨
      (ZL m b (m-1)).testBit i.val=e.testBit i.val:=by
  have hi:=i.isLt
  rw [horiz_iff]
  simp only [TopPoint,Fin.val_castLT,Wg (show m-1  <  m by omega),
    Wg (show m-2 < m by omega),show m-1+1=m by omega,
    Wh,ZP (show i.val  <  m by omega),
    ZP (show i.val-1  <  m by omega),
    ZP (show i.val+1  <  m by omega),
    show 0 < m-1 by omega,show m < m+2 by omega,show i.val+1 < m by omega,
    true_and,show m-1-1=m-2 by omega]
  tauto
theorem Ud (m b e f:ℕ) (hm:2 ≤ m) (i:Fin (m-1)) :
    TopPoint m b e f i.val m ↔
      Horiz m e (i.castLT (by omega)) ∨ e.testBit i.val=(ZL m b (m-1)).testBit i.val ∨
      e.testBit i.val=f.testBit i.val:=by
  have hi:=i.isLt
  rw [horiz_iff]
  simp only [TopPoint,Fin.val_castLT,Wh,Wj,
    Wg (show m-1  <  m by omega),
    ZP (show i.val  <  m by omega),
    show 0 < m by omega,show m+1 < m+2 by omega,show i.val+1 < m by omega,true_and]
  tauto
theorem Ue (m b e f:ℕ) (hm:2 ≤ m) (i:Fin (m-1)) :
    TopPoint m b e f i.val (m+1) ↔
      Horiz m f (i.castLT (by omega)) ∨ f.testBit i.val=e.testBit i.val:=by
  have hi:=i.isLt
  rw [horiz_iff]
  simp only [TopPoint,Fin.val_castLT,Wj,show m+1-1=m by omega,Wh,
    show 0 < m+1 by omega,show ¬m+1+1 < m+2 by omega,show i.val+1 < m by omega,
    true_and,false_and,false_or]
  tauto
end A146126Cert
namespace A146126Cert
theorem Wz (m b e f:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    innerOK m b=true ↔ ∀ i j:Fin (m-1),TopPoint m b e f i.val j.val:=by
  rw [Wy m b hm hm']
  constructor
  · intro h i j
    have hi:=i.isLt
    have hj:=j.isLt
    have hml:=Nat.mul_le_mul_right m (show i.val+1 ≤ m by omega)
    simp only [Nat.add_mul,Nat.one_mul] at hml
    have hp:i.val*m+j.val < m*m:=by omega
    have hdiv:(i.val*m+j.val)/m=i.val:=by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega:0 < m),
        Nat.div_eq_of_lt (by omega:j.val < m),Nat.zero_add]
    have hmod:(i.val*m+j.val)%m=j.val:=by
      simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega:j.val < m)]
    apply (Uf m b e f i.val j.val (by omega) (by omega) (by omega)).mpr
    exact h _ hp (by rw [hdiv]; omega) (by rw [hmod]; omega)
  · intro h p hp hr hc
    have hi:p/m < m-1:=by omega
    have hj:p%m < m-1:=by omega
    have hh:=h ⟨p/m,hi⟩ ⟨p%m,hj⟩
    have he:p/m*m+p%m=p:=by simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div p m
    have hs:=(Uf m b e f (p/m) (p%m) (by omega) hr hc).mp hh
    rwa [he] at hs
theorem Ub (m b e f:ℕ) (hm:2 ≤ m) :
    V8 m (ZL m b (m-2)) (ZL m b (m-1)) e f=true ↔
      (∀ i:Fin (m-1),TopPoint m b e f i.val (m-1)) ∧
      (∀ i:Fin (m-1),TopPoint m b e f i.val m) ∧
      (∀ i:Fin (m-1),TopPoint m b e f i.val (m+1)):=by
  dsimp only [V8]
  simp only [Bool.and_eq_true,beq_iff_eq,Nat.shiftLeft_eq,Nat.one_mul]
  rw [WO m (m-1) _ _ _ (by omega),
    WO m (m-1) _ _ _ (by omega),XC m (m-1) _ _ (by omega)]
  have h0:(∀ j:Fin (m-1),
      Horiz m (ZL m b (m-1)) (j.castLE (by omega)) ∨
      (ZL m b (m-1)).testBit j.val=(ZL m b (m-2)).testBit j.val ∨
      (ZL m b (m-1)).testBit j.val=e.testBit j.val) ↔
      ∀ i:Fin (m-1),TopPoint m b e f i.val (m-1):=by
    apply forall_congr'; intro i
    exact (Ug m b e f hm i).symm
  have h1:(∀ j:Fin (m-1),Horiz m e (j.castLE (by omega)) ∨
      e.testBit j.val=(ZL m b (m-1)).testBit j.val ∨ e.testBit j.val=f.testBit j.val) ↔
      ∀ i:Fin (m-1),TopPoint m b e f i.val m:=by
    apply forall_congr'; intro i
    exact (Ud m b e f hm i).symm
  have h2:(∀ j:Fin (m-1),Horiz m f (j.castLE (by omega)) ∨ f.testBit j.val=e.testBit j.val) ↔
      ∀ i:Fin (m-1),TopPoint m b e f i.val (m+1):=by
    apply forall_congr'; intro i
    exact (Ue m b e f hm i).symm
  rw [h0,h1,h2]
  tauto
theorem V9 (m b e f:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    topOK (m+2) m b e f =
      (innerOK m b && V8 m (ZL m b (m-2)) (ZL m b (m-1)) e f):=by
  apply Bool.eq_iff_iff.mpr
  rw [Uc m b e f (by omega),Bool.and_eq_true,
    Wz m b e f hm hm',Ub m b e f (by omega)]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i j; exact h i ⟨j.val,by have:=j.isLt; omega⟩
    · intro i; exact h i ⟨m-1,by omega⟩
    · intro i; exact h i ⟨m,by omega⟩
    · intro i; exact h i ⟨m+1,by omega⟩
  · rintro ⟨h,h0,h1,h2⟩ i j
    by_cases hj:j.val < m-1
    · exact h i ⟨j.val,hj⟩
    · have hjcases:j.val=m-1 ∨ j.val=m ∨ j.val=m+1:=by have:=j.isLt; omega
      rcases hjcases with hj | hj | hj
      · simpa only [hj] using h0 i
      · simpa only [hj] using h1 i
      · simpa only [hj] using h2 i
end A146126Cert
-- MEMOIZATION CORRECTNESS START
namespace A146126Cert
def Z9 (n m b e f:ℕ):ℕ :=
  fullRow m b e f (m-2) + (fullRow m b e f (m-1) <<< n) +
  (weight m (row m b 0) <<< (2*n)) + (weight m (row m b 1) <<< (2*n+3)) +
  ((row m b 0 &&& 3) <<< (2*n+6)) + ((row m b 1 &&& 3) <<< (2*n+8)) +
  ((e &&& 3) <<< (2*n+10)) + ((f &&& 3) <<< (2*n+12))
def ZY (n m aLow bLow c₀ c₁ e₀ e₁ x y:ℕ) (table:List (List ℕ)):ℕ :=
  sumList (table.getD c₀ []) fun s =>
    if cornerOK aLow e₀ s then
      let z:=lowerRow m aLow e₀ s
      if middleOK n x y z then
        sumList (table.getD c₁ []) fun t =>
          if cornerOK bLow e₁ t then
            let w:=lowerRow m bLow e₁ t
            (middleOK n y z w && edgeOK n w z).toNat
          else 0
      else 0
    else 0
def ZU (n key:ℕ) (table:List (List ℕ)):ℕ :=
  let m:=n-2
  let mask:=(1 <<< n)-1
  let eraw:=(key >>> (2*n+10)) &&& 3
  let fraw:=(key >>> (2*n+12)) &&& 3
  ZY n m ((key >>> (2*n+6)) &&& 3) ((key >>> (2*n+8)) &&& 3)
    ((key >>> (2*n)) &&& 7) ((key >>> (2*n+3)) &&& 7)
    (one eraw 0 + 2*one fraw 0) (one eraw 1 + 2*one fraw 1)
    (key &&& mask) ((key >>> n) &&& mask) table
end A146126Cert
namespace A146126Cert
def field (key off width:ℕ):ℕ:=(key >>> off) &&& ((1 <<< width)-1)
def keyPack (n x y c0 c1 a b e f:ℕ):ℕ :=
  x + (y <<< n) + (c0 <<< (2*n)) + (c1 <<< (2*n+3)) +
  (a <<< (2*n+6)) + (b <<< (2*n+8)) + (e <<< (2*n+10)) + (f <<< (2*n+12))
theorem field_eq (key off width:ℕ) :
    field key off width=key / 2^off % 2^width:=by
  simp [field,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod]
theorem XO (n x y c0 c1 a b e f:ℕ) (hn0:7 ≤ n) (hn1:n ≤ 12)
    (hx:x < 2^n) (hy:y < 2^n) (hc0:c0 ≤ 5) (hc1:c1 ≤ 5)
    (ha:a < 4) (hb:b < 4) (he:e < 4) (hf:f < 4) :
    let key:=keyPack n x y c0 c1 a b e f
    field key 0 n=x ∧ field key n n=y ∧
    field key (2*n) 3=c0 ∧ field key (2*n+3) 3=c1 ∧
    field key (2*n+6) 2=a ∧ field key (2*n+8) 2=b ∧
    field key (2*n+10) 2=e ∧ field key (2*n+12) 2=f:=by
  dsimp only
  simp only [field_eq,keyPack,Nat.shiftLeft_eq]
  interval_cases n <;> norm_num at * <;> omega
theorem Wl (m b e f i:ℕ):fullRow m b e f i < 2^(m+2):=by
  have hr:=row_lt m b i
  have he:one e i ≤ 1:=Nat.and_le_right
  have hf:one f i ≤ 1:=Nat.and_le_right
  rw [Wk]
  simp only [pair,pow_add]
  norm_num
  nlinarith
theorem one_mask3 (v:ℕ) (j:Fin 2):one (v &&& 3) j.val=one v j.val:=by
  have h3:(3:ℕ).testBit j.val=true:=by fin_cases j <;> decide
  simp only [one_eq,Nat.testBit_and,h3,Bool.and_true]
theorem Xx (a e s:ℕ):cornerOK (a &&& 3) e s=cornerOK a e s:=by
  apply Bool.eq_iff_iff.mpr
  simp only [Xw,one_mask3]
theorem WD (m a e s:ℕ):lowerRow m (a &&& 3) e s=lowerRow m a e s:=by
  have h:(((a &&& 3) ^^^ e ^^^ s) &&& 3)=((a ^^^ e ^^^ s) &&& 3):=by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,Nat.testBit_xor]
    cases a.testBit j <;> cases e.testBit j <;> cases s.testBit j <;> cases (3:ℕ).testBit j <;> decide
  simp only [lowerRow,h]
theorem W7 (e f:ℕ) (j:Fin 2):pair (e &&& 3) (f &&& 3) j.val=pair e f j.val:=by
  simp only [pair,one_mask3]
end A146126Cert
namespace A146126Cert
theorem ZX (n x y c0 c1 a b e f:ℕ) (table:List (List ℕ))
    (hn0:7 ≤ n) (hn1:n ≤ 12)
    (hx:x < 2^n) (hy:y < 2^n) (hc0:c0 ≤ 5) (hc1:c1 ≤ 5)
    (ha:a < 4) (hb:b < 4) (he:e < 4) (hf:f < 4) :
    ZU n (keyPack n x y c0 c1 a b e f) table =
    ZY n (n-2) a b c0 c1 (pair e f 0) (pair e f 1) x y table:=by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=XO n x y c0 c1 a b e f hn0 hn1
    hx hy hc0 hc1 ha hb he hf
  let key:=keyPack n x y c0 c1 a b e f
  change ZY n (n-2) (field key (2*n+6) 2) (field key (2*n+8) 2)
    (field key (2*n) 3) (field key (2*n+3) 3)
    (pair (field key (2*n+10) 2) (field key (2*n+12) 2) 0)
    (pair (field key (2*n+10) 2) (field key (2*n+12) 2) 1)
    (field key 0 n) (field key n n) table=_
  dsimp only [key]
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
theorem ZW (n b e f:ℕ) (table:List (List ℕ))
    (hn0:7 ≤ n) (hn1:n ≤ 12)
    (ha:weight (n-2) (row (n-2) b 0) ≤ 5)
    (hb:weight (n-2) (row (n-2) b 1) ≤ 5) :
    ZU n (Z9 n (n-2) b e f) table=complete n (n-2) b e f table:=by
  have hm:n-2+2=n:=by omega
  have hx:fullRow (n-2) b e f (n-2-2) < 2^n:=by
    simpa only [hm] using Wl (n-2) b e f (n-2-2)
  have hy:fullRow (n-2) b e f (n-2-1) < 2^n:=by
    simpa only [hm] using Wl (n-2) b e f (n-2-1)
  have low (v:ℕ):v &&& 3 < 4:=lt_of_le_of_lt Nat.and_le_right (by decide)
  change ZU n (keyPack n
    (fullRow (n-2) b e f (n-2-2)) (fullRow (n-2) b e f (n-2-1))
    (weight (n-2) (row (n-2) b 0)) (weight (n-2) (row (n-2) b 1))
    (row (n-2) b 0 &&& 3) (row (n-2) b 1 &&& 3) (e &&& 3) (f &&& 3)) table=_
  rw [ZX _ _ _ _ _ _ _ _ _ table hn0 hn1 hx hy ha hb (low _) (low _) (low e) (low f)]
  have h0:pair (e &&& 3) (f &&& 3) 0=pair e f 0:=by simpa using W7 e f (0:Fin 2)
  have h1:pair (e &&& 3) (f &&& 3) 1=pair e f 1:=by simpa using W7 e f (1:Fin 2)
  rw [h0,h1]
  simp only [ZY,complete,Xx,WD,pair]
end A146126Cert
namespace A146126Cert
inductive Cache where
  | nil:Cache
  | nd:ℕ→ℕ→Cache→Cache→Cache
def Cache.lookup:Cache→ℕ→Option ℕ
  | .nil,_ => none
  | .nd k v l r,key => if key=k then some v else if key < k then l.lookup key else r.lookup key
def Cache.Valid (f:ℕ→ℕ):Cache→Prop
  | .nil => True
  | .nd k v l r => f k=v ∧ l.Valid f ∧ r.Valid f
def Cache.check (f:ℕ→ℕ):Cache→Bool
  | .nil => true
  | .nd k v l r => (f k == v) && l.check f && r.check f
theorem Cache.check_iff (f:ℕ→ℕ) (cache:Cache) :
    cache.check f=true ↔ cache.Valid f:=by
  induction cache with
  | nil => simp [check,Valid]
  | nd k v l r hl hr => simp [check,Valid,hl,hr,and_assoc]
theorem Cache.WC (f:ℕ→ℕ) (cache:Cache) (h:cache.Valid f)
    {key v:ℕ} (hv:cache.lookup key=some v):f key=v:=by
  induction cache with
  | nil => simp [lookup] at hv
  | nd k w l r hl hr =>
    obtain ⟨hk,hleft,hright⟩:=h
    simp only [lookup] at hv
    split at hv
    · rename_i hkey
      simpa [hkey,Option.some.inj hv] using hk
    · split at hv
      · exact hl hleft hv
      · exact hr hright hv
end A146126Cert
namespace A146126Cert
def Yf (n m b:ℕ) (table:List (List ℕ)):ℕ :=
  if innerOK m b then
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    sumList (table.getD (colWeight m m b 0) []) fun e =>
      sumList (table.getD (colWeight m m b 1) []) fun f =>
        if V8 m h g e f then complete n m b e f table else 0
  else 0
def YY (n m:ℕ) (table:List (List ℕ)):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yf n m b table
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      YY n m table k (p+1) (b + (1 <<< p)) (p::ps)
def maskData (m:ℕ) (table:List (List ℕ)):List (List (ℕ × ℕ)) :=
  table.map (fun vs => vs.map (fun v => (v,bad m v &&& ((1 <<< (m-1))-1))))
def VG (s:List (ℕ × ℕ)) (f:ℕ × ℕ→ℕ):ℕ :=
  s.foldl (fun acc x => acc + f x) 0
def Yl (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))):ℕ :=
  if innerOK m b then
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VG (data.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2 &&& (e ^^^ g)
        VG (data.getD (colWeight m m b 1) []) fun fv =>
          if ((qe ||| fv.2) &&& (e ^^^ fv.1)) == 0 then
            complete n m b e fv.1 table
          else 0
      else 0
  else 0
def Y2 (n m:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yl n m b table data
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Y2 n m table data k (p+1) (b + (1 <<< p)) (p::ps)
theorem Ua (m h g e f:ℕ) :
    V8 m h g e f =
      ((((bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)) &&& (g ^^^ e)) == 0) &&
      (((((bad m e &&& ((1 <<< (m-1))-1)) &&& (e ^^^ g)) |||
        (bad m f &&& ((1 <<< (m-1))-1))) &&& (e ^^^ f)) == 0)):=by
  apply Bool.eq_iff_iff.mpr
  simp only [V8,Bool.and_eq_true,beq_iff_eq,
    Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
  have h0:bad m g &&& (g ^^^ h) &&& (g ^^^ e) &&& ((1 <<< (m-1))-1) =
      bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1) &&& (g ^^^ e):=by ac_rfl
  have h1:bad m e &&& (e ^^^ g) &&& (e ^^^ f) &&& ((1 <<< (m-1))-1) =
      bad m e &&& ((1 <<< (m-1))-1) &&& (e ^^^ g) &&& (e ^^^ f):=by ac_rfl
  have h2:bad m f &&& (f ^^^ e) &&& ((1 <<< (m-1))-1) =
      bad m f &&& ((1 <<< (m-1))-1) &&& (e ^^^ f):=by rw [Nat.xor_comm f e]; ac_rfl
  constructor
  · rintro ⟨⟨h0',h1'⟩,h2'⟩
    exact ⟨h0 ▸ h0',h1 ▸ h1',h2 ▸ h2'⟩
  · rintro ⟨h0',h1',h2'⟩
    exact ⟨⟨h0.symm ▸ h0',h1.symm ▸ h1'⟩,h2.symm ▸ h2'⟩
theorem VK (s:List ℕ) (g:ℕ→ℕ × ℕ) (F:ℕ × ℕ→ℕ) :
    VG (s.map g) F=sumList s (fun v => F (g v)):=by
  simp only [VG,sumList,List.foldl_map]
theorem WH (m:ℕ) (table:List (List ℕ)) (k:ℕ) :
    (maskData m table).getD k [] =
      (table.getD k []).map (fun v => (v,bad m v &&& ((1 <<< (m-1))-1))):=by
  simpa only [maskData,List.map_nil] using
    (List.getD_map (l:=table) (d:=[]) (n:=k)
      (fun vs:List ℕ => vs.map (fun v => (v,bad m v &&& ((1 <<< (m-1))-1)))))
theorem VF (s:List ℕ):sumList s (fun _ => 0)=0:=by
  simp [sumList]
theorem Yq (n m b:ℕ) (table:List (List ℕ)) :
    Yl n m b table (maskData m table) =
      Yf n m b table:=by
  simp only [Yl,Yf,WH,VK]
  split
  · apply congrArg (sumList (table.getD (colWeight m m b 0) []))
    funext e
    simp only [Ua]
    split_ifs with he
    · congr 1
      funext f
      simp [he]
    · simp [he,VF]
  · rfl
end A146126Cert
namespace A146126Cert
def Ym (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache):ℕ :=
  if innerOK m b then
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VG (data.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2 &&& (e ^^^ g)
        VG (data.getD (colWeight m m b 1) []) fun fv =>
          if ((qe ||| fv.2) &&& (e ^^^ fv.1)) == 0 then
            match cache.lookup (Z9 n m b e fv.1) with
            | some value => value
            | none => complete n m b e fv.1 table
          else 0
      else 0
  else 0
end A146126Cert
namespace A146126Cert
theorem Yk (m b:ℕ) (table:List (List ℕ))
    (hm:5 ≤ m) (hm':m ≤ 10) :
    Yf (m+2) m b table=Ye (m+2) m b table:=by
  simp only [Yf,Ye,Xr,V9 m b _ _ hm hm']
  by_cases hn:W1 m b=true
  · by_cases hc:W1 m (((1 <<< (m*m))-1) ^^^ b)=true
    · simp [innerOK,hn,hc]
    · simp [innerOK,hn,hc,VF]
  · simp [innerOK,hn]
theorem Yp (m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (hd:data=maskData m table)
    (hm:5 ≤ m) (hm':m ≤ 10) :
    Yl (m+2) m b table data=Ye (m+2) m b table:=by
  subst data
  rw [Yq]
  exact Yk m b table hm hm'
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem Yo (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr0:3 ≤ r) (hr1:r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ))) (cache:Cache)
    (hcache:cache.Valid (fun key => ZU (r+4) key table)) :
    Ym (r+4) (r+2) b.val table data cache =
      Yl (r+4) (r+2) b.val table data:=by
  let X:RawFlat r:=(b,(0,0),(0,0))
  have ha0:weight (r+2) (row (r+2) b.val 0) ≤ 5:=Wd X hb 0
  have ha1:weight (r+2) (row (r+2) b.val 1) ≤ 5:=Wd X hb 1
  have heq (e f:ℕ):ZU (r+4) (Z9 (r+4) (r+2) b.val e f) table =
      complete (r+4) (r+2) b.val e f table:=by
    have hm:r+4-2=r+2:=by omega
    simpa only [hm] using ZW (r+4) b.val e f table (by omega) (by omega)
      (by simpa only [hm] using ha0) (by simpa only [hm] using ha1)
  dsimp only [Ym,Yl]
  split
  · apply congrArg (VG _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      split
      · cases hl:cache.lookup (Z9 (r+4) (r+2) b.val ev.1 fv.1) with
        | none => rfl
        | some v =>
          have hv:=Cache.WC (fun key => ZU (r+4) key table) cache hcache hl
          exact hv.symm.trans (heq ev.1 fv.1)
      · rfl
    · rfl
  · rfl
theorem Yn (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr0:3 ≤ r) (hr1:r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ))) (cache:Cache)
    (hd:data=maskData (r+2) table)
    (hcache:cache.Valid (fun key => ZU (r+4) key table)) :
    Ym (r+4) (r+2) b.val table data cache =
      Ye (r+4) (r+2) b.val table:=by
  rw [Yo r b hr0 hr1 hb table data cache hcache]
  exact Yp (r+2) b.val table data hd (by omega) (by omega)
end A146126
namespace A146126Cert
open Finset
theorem VS (M start k:ℕ) (F:Finset ℕ→ℕ) :
    (∑ s ∈ (Ico start M).powersetCard (k+1),F s) =
      ∑ p ∈ Ico start M,∑ s ∈ (Ico (p+1) M).powersetCard k,F (insert p s):=by
  symm
  rw [Finset.sum_sigma' (Ico start M)
    (fun p => (Ico (p+1) M).powersetCard k) (fun p s => F (insert p s))]
  apply Finset.sum_bij (fun p _ => insert p.1 p.2)
  · rintro ⟨p,s⟩ hp
    obtain ⟨hp,hs⟩:=mem_sigma.mp hp
    dsimp only at hp hs
    obtain ⟨hs,hcard⟩:=mem_powersetCard.mp hs
    have hn:p ∉ s:=by
      intro h
      have:=mem_Ico.mp (hs h)
      omega
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hp (fun x hx => ?_),?_⟩
    · have:=mem_Ico.mp (hs hx)
      have:=mem_Ico.mp hp
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · rw [card_insert_of_notMem hn,hcard]
  · rintro ⟨p,s⟩ hp ⟨q,t⟩ hq heq
    obtain ⟨hp,hs⟩:=mem_sigma.mp hp
    obtain ⟨hq,ht⟩:=mem_sigma.mp hq
    dsimp only at hp hs hq ht heq
    have hs':=(mem_powersetCard.mp hs).1
    have ht':=(mem_powersetCard.mp ht).1
    have hpq:p=q:=by
      have hp_in:p ∈ insert q t:=heq ▸ mem_insert_self p s
      have hq_in:q ∈ insert p s:=heq.symm ▸ mem_insert_self q t
      simp only [mem_insert] at hp_in hq_in
      rcases hp_in with hpq | hpq
      · exact hpq
      · have h1:=(mem_Ico.mp (ht' hpq)).1
        rcases hq_in with hqp | hqp
        · exact hqp.symm
        · have h2:=(mem_Ico.mp (hs' hqp)).1
          omega
    subst q
    have hps:p ∉ s:=by intro h; have:=(mem_Ico.mp (hs' h)).1; omega
    have hpt:p ∉ t:=by intro h; have:=(mem_Ico.mp (ht' h)).1; omega
    have hst:s=t:=by
      have h:=congrArg (fun S:Finset ℕ => S.erase p) heq
      simpa [hps,hpt] using h
    subst t
    rfl
  · intro s hs
    obtain ⟨hsub,hcard⟩:=mem_powersetCard.mp hs
    have hne:s.Nonempty:=by rw [← card_pos,hcard]; omega
    let p:=s.min' hne
    have hp:p∈s:=min'_mem s hne
    refine ⟨⟨p,s.erase p⟩,?_,?_⟩
    · apply mem_sigma.mpr
      dsimp only
      refine ⟨hsub hp,mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro x hx
        obtain ⟨hxp,hxs⟩:=mem_erase.mp hx
        have hle:p≤x:=min'_le s x hxs
        have hxM:=(mem_Ico.mp (hsub hxs)).2
        exact mem_Ico.mpr ⟨by omega,hxM⟩
      · rw [card_erase_of_mem hp,hcard]; omega
    · exact insert_erase hp
  · intros; rfl
theorem VL (M start:ℕ) (F:ℕ→ℕ) :
    sumRange (M-start) start F=∑ p ∈ Ico start M,F p:=by
  by_cases h:start ≤ M
  · simpa [Nat.add_sub_of_le h] using VN (M-start) start F
  · have h':M ≤ start:=by omega
    simp [Nat.sub_eq_zero_of_le h',sumRange,Finset.Ico_eq_empty_of_le h']
def enumSum (M:ℕ):ℕ→ℕ→ℕ→(ℕ→ℕ)→ℕ
  | 0,_,b,F => F b
  | k+1,start,b,F =>
    sumRange (M-start) start fun p => enumSum M k (p+1) (b+2^p) F
theorem XH (M k start b:ℕ) (F:ℕ→ℕ) :
    enumSum M k start b F =
      ∑ s ∈ (Ico start M).powersetCard k,F (b+∑p∈s,2^p):=by
  induction k generalizing start b with
  | zero => simp [enumSum]
  | succ k ih =>
    rw [enumSum,VL,VS]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ih]
    apply Finset.sum_congr rfl
    intro s hs
    have hn:p ∉ s:=by
      intro h
      have h':=(Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hs).1 h)).1
      omega
    rw [Finset.sum_insert hn]
    congr 1
    omega
theorem XJ (M k:ℕ) (F:ℕ→ℕ) :
    enumSum M k 0 0 F=∑ s ∈ (range M).powersetCard k,F (∑p∈s,2^p):=by
  simpa using XH M k 0 0 F
theorem Zn {M b:ℕ} (hb:b < 2^M) :
    b.bitIndices.toFinset ⊆ range M:=by
  intro p hp
  have hp':b.testBit p=true:=by simpa using hp
  apply Finset.mem_range.mpr
  by_contra h
  have hpow:2^M ≤ 2^p:=Nat.pow_le_pow_right (by decide) (by omega)
  have he:=Nat.testBit_lt_two_pow (hb.trans_le hpow)
  rw [hp'] at he
  contradiction
theorem Zm {M b:ℕ} (hb:b < 2^M) :
    b.bitIndices.toFinset=(range M).filter (fun p => b.testBit p=true):=by
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨Zn hb hp,by simpa using hp⟩
  · intro hp
    simpa using (mem_filter.mp hp).2
theorem Zl {M b:ℕ} (hb:b < 2^M) :
    b.bitIndices.toFinset.card=weight M b:=by
  rw [Zm hb,Finset.card_filter,UI]
theorem VT {M:ℕ} {s:Finset ℕ} (hs:s ⊆ range M) :
    (∑p∈s,2^p) < 2^M :=
  Nat.geomSum_lt (by decide) (fun p hp => mem_range.mp (hs hp))
theorem XI (M k:ℕ) (F:ℕ→ℕ) :
    enumSum M k 0 0 F =
      ∑ b:Fin (2^M),if weight M b.val=k then F b.val else 0:=by
  rw [XJ]
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun b _ => b.val.bitIndices.toFinset)
  · intro b hb
    obtain ⟨_,hb⟩:=mem_filter.mp hb
    apply mem_powersetCard.mpr
    exact ⟨Zn b.isLt,(Zl b.isLt).trans hb⟩
  · intro b hb c hc he
    apply Fin.ext
    simpa only [Finset.sum_toFinset_bitIndices_two_pow] using
      congrArg (fun s:Finset ℕ => ∑p∈s,(2:ℕ)^p) he
  · intro s hs
    obtain ⟨hsub,hcard⟩:=mem_powersetCard.mp hs
    let b:Fin (2^M):=⟨∑p∈s,2^p,VT hsub⟩
    refine ⟨b,?_,?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [←Zl b.isLt]
      simpa [b] using hcard
    · simp [b]
  · intro b hb
    simp
end A146126Cert
open Finset
namespace A146126Cert
def YZ (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => F b
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      YZ m F k (p+1) (b + (1 <<< p)) (p::ps)
theorem Vd (m b upper:ℕ) (ps:List ℕ) :
    Vb m b ps upper ≤ upper:=by
  by_contra h
  have hh:=(Vc m b upper upper ps).mp (by omega)
  omega
theorem VX (s:Finset ℕ) (j:ℕ) :
    (∑ p ∈ s,2^p).testBit j=decide (j ∈ s):=by
  apply Bool.eq_iff_iff.mpr
  have hh:=congrArg (fun t:Finset ℕ => j ∈ t)
    (Finset.toFinset_bitIndices_sum_two_pow s)
  simpa only [List.mem_toFinset,Nat.mem_bitIndices,decide_eq_true_eq] using Iff.of_eq hh
theorem Zq (P T:Finset ℕ) (q:ℕ)
    (hT:∀ t ∈ T,q ≤ t) :
    ∀ j < q,(∑p ∈ P ∪ T,2^p).testBit j=(∑p ∈ P,2^p).testBit j:=by
  intro j hj
  have hn:j ∉ T:=by intro ht; have:=hT j ht; omega
  simp [VX,hn]
theorem W3 (m k start q:ℕ) (P:Finset ℕ) (ps:List ℕ)
    (F:ℕ→ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hps:∀ p ∈ ps,p ∈ P)
    (hq:q ∈ Ico start (m*m))
    (hout:Vb m (∑p∈P,2^p) ps (m*m-k) ≤ q) :
    enumSum (m*m) k (q+1) ((∑p∈P,2^p)+2^q) F=0:=by
  rw [XH]
  apply sum_eq_zero
  intro T hT
  obtain ⟨hT,hc⟩:=mem_powersetCard.mp hT
  have hq':=mem_Ico.mp hq
  have hfuture:∀ t ∈ insert q T,q ≤ t:=by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact le_rfl
    · have:=(mem_Ico.mp (hT ht)).1; omega
  have hqT:q ∉ T:=by
    intro ht
    have:=(mem_Ico.mp (hT ht)).1
    omega
  have hdis:Disjoint P (insert q T):=by
    apply disjoint_left.mpr
    intro t ht ht'
    have hlt:=mem_range.mp (hP ht)
    have hle:=hfuture t ht'
    omega
  have hsum:(∑p∈P,2^p)+2^q+(∑p∈T,2^p)=∑p∈P ∪ insert q T,2^p:=by
    rw [sum_union hdis,sum_insert hqT]
    omega
  rw [hsum]
  by_contra hf
  have hfinal:=hF _ hf
  have hcard:=card_le_card hT
  rw [Nat.card_Ico,hc] at hcard
  have hqmax:q < m*m-k:=by omega
  have hprefix:=Ve m (∑p∈P,2^p) (∑p∈P ∪ insert q T,2^p)
    q (m*m-k) ps hm hm' hfinal (Zq P (insert q T) q hfuture)
    (fun p hp => ⟨mem_range.mp (hPM (hps p hp)),by
      simp [VX,hps p hp]⟩) hqmax
  omega
theorem Y0 (m k start:ℕ) (P:Finset ℕ) (ps:List ℕ)
    (F:ℕ→ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hps:∀ p ∈ ps,p ∈ P) :
    YZ m F k start (∑p∈P,2^p) ps =
      enumSum (m*m) k start (∑p∈P,2^p) F:=by
  induction k generalizing start P ps with
  | zero => rfl
  | succ k ih =>
    let bound:=Vb m (∑p∈P,2^p) ps (m*m-k)
    have hbound:bound ≤ m*m:=(Vd m _ _ ps).trans (Nat.sub_le _ _)
    change (sumRange (bound-start) start fun q =>
      YZ m F k (q+1) ((∑p∈P,2^p)+(1 <<< q)) (q::ps)) =
      sumRange (m*m-start) start (fun q => enumSum (m*m) k (q+1) ((∑p∈P,2^p)+2^q) F)
    rw [VL,VL]
    calc
      (∑ q ∈ Ico start bound,
          YZ m F k (q+1) ((∑p∈P,2^p)+(1 <<< q)) (q::ps)) =
          ∑ q ∈ Ico start bound,enumSum (m*m) k (q+1) ((∑p∈P,2^p)+2^q) F:=by
        apply sum_congr rfl
        intro q hq
        have hq':=mem_Ico.mp hq
        have hqM:q < m*m:=by omega
        have hn:q ∉ P:=by intro hp; have:=mem_range.mp (hP hp); omega
        have hsum:(∑p∈insert q P,2^p)=(∑p∈P,2^p)+2^q:=by
          rw [sum_insert hn]; omega
        simp only [Nat.shiftLeft_eq,Nat.one_mul]
        rw [← hsum]
        apply ih
        · intro p hp
          rcases mem_insert.mp hp with rfl | hp
          · exact mem_range.mpr (by omega)
          · have:=mem_range.mp (hP hp)
            exact mem_range.mpr (by omega)
        · exact insert_subset (mem_range.mpr hqM) hPM
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (hps p hp)
      _=∑ q ∈ Ico start (m*m),enumSum (m*m) k (q+1) ((∑p∈P,2^p)+2^q) F:=by
        apply sum_subset
        · intro q hq
          have:=mem_Ico.mp hq
          exact mem_Ico.mpr ⟨by omega,by omega⟩
        · intro q hq hout
          apply W3 m k start q P ps F hm hm' hF hP hPM hps hq
          have:=mem_Ico.mp hq
          have hb:¬ q < bound:=by intro hh; exact hout (mem_Ico.mpr ⟨this.1,hh⟩)
          exact le_of_not_gt hb
theorem Y1 (m k:ℕ) (F:ℕ→ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true) :
    YZ m F k 0 0 []=enumSum (m*m) k 0 0 F:=by
  simpa using Y0 m k 0 ∅ [] F hm hm' hF
    (empty_subset _) (empty_subset _) (by simp)
def YX (n m:ℕ) (table:List (List ℕ)):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Ye n m b table
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      YX n m table k (p+1) (b + (1 <<< p)) (p::ps)
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126
open Finset A146126Cert
end A146126
namespace A146126Cert
def Y3 (n m:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Ym n m b table data cache
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Y3 n m table data cache k (p+1) (b + (1 <<< p)) (p::ps)
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Zw (n m a e:ℕ) (vs:List ℕ):List (ℕ × ℕ) :=
  (vs.filter (fun s => cornerOK a e s)).map (fun s =>
    let w:=lowerRow m a e s
    (w,bad n w))
def Zu (n m:ℕ) (table:List (List ℕ)):List (List (List (ℕ × ℕ))) :=
  table.map (fun vs => (List.range 16).map (fun ae => Zw n m (ae % 4) (ae / 4) vs))
def ZZ (n aLow bLow c₀ c₁ e₀ e₁ x y:ℕ)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  let qy:=bad n y &&& (y ^^^ x)
  VG ((bottom.getD c₀ []).getD (aLow+4*e₀) []) fun zv =>
    let z:=zv.1
    if (qy &&& (y ^^^ z)) == 0 then
      let qz:=zv.2 &&& (z ^^^ y)
      VG ((bottom.getD c₁ []).getD (bLow+4*e₁) []) fun wv =>
        (((qz ||| wv.2) &&& (z ^^^ wv.1)) == 0).toNat
    else 0
def ckr (n key:ℕ) (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  let mask:=(1 <<< n)-1
  let eraw:=(key >>> (2*n+10)) &&& 3
  let fraw:=(key >>> (2*n+12)) &&& 3
  ZZ n ((key >>> (2*n+6)) &&& 3) ((key >>> (2*n+8)) &&& 3)
    ((key >>> (2*n)) &&& 7) ((key >>> (2*n+3)) &&& 7)
    (one eraw 0 + 2*one fraw 0) (one eraw 1 + 2*one fraw 1)
    (key &&& mask) ((key >>> n) &&& mask) bottom
def Yt (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VG (data.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2 &&& (e ^^^ g)
        VG (data.getD (colWeight m m b 1) []) fun fv =>
          if ((qe ||| fv.2) &&& (e ^^^ fv.1)) == 0 then
            let key:=Z9 n m b e fv.1
            match cache.lookup key with
            | some value => value
            | none => ckr n key bottom
          else 0
      else 0
  else 0
def Xn (n m:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yt n m b table data cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Xn n m table data cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
theorem Zv (n m c a e:ℕ) (table:List (List ℕ))
    (ha:a<4) (he:e<4) :
    ((Zu n m table).getD c []).getD (a+4*e) [] =
      Zw n m a e (table.getD c []):=by
  have hi:a+4*e<16:=by omega
  have ha':(a+4*e)%4=a:=by omega
  have he':(a+4*e)/4=e:=by omega
  induction table generalizing c with
  | nil => simp [Zu,Zw]
  | cons vs table ih =>
    cases c with
    | zero =>
      simp [Zu,List.getD,hi,ha',he']
    | succ c => simpa [Zu,List.getD] using ih c
theorem VH (n m a e:ℕ) (vs:List ℕ) (F:ℕ × ℕ→ℕ) :
    VG (Zw n m a e vs) F =
      sumList vs (fun s => if cornerOK a e s then
        F (lowerRow m a e s,bad n (lowerRow m a e s)) else 0):=by
  rw [Zw,VK]
  rw [VE,VE]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases h:cornerOK a e v <;> simp [h,ih]
theorem Zx (n y z w:ℕ) :
    (middleOK n y z w && edgeOK n w z) =
      ((((bad n z &&& (z ^^^ y)) ||| bad n w) &&& (z ^^^ w)) == 0):=by
  apply Bool.eq_iff_iff.mpr
  simp only [middleOK,edgeOK,Bool.and_eq_true,beq_iff_eq,
    Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
  rw [Nat.xor_comm w z]
theorem Z0 (n m a b c₀ c₁ e₀ e₁ x y:ℕ)
    (table:List (List ℕ)) (ha:a<4) (hb:b<4) (he₀:e₀<4) (he₁:e₁<4) :
    ZZ n a b c₀ c₁ e₀ e₁ x y (Zu n m table) =
      ZY n m a b c₀ c₁ e₀ e₁ x y table:=by
  simp only [ZZ,Zv n m c₀ a e₀ table ha he₀,
    Zv n m c₁ b e₁ table hb he₁,VH,ZY]
  apply congrArg (sumList _)
  funext s
  split
  · change (if middleOK n x y (lowerRow m a e₀ s) then _ else _)=_
    split
    · apply congrArg (sumList _)
      funext t
      split
      · simp only [Zx]
      · rfl
    · rfl
  · rfl
theorem ZV (n key:ℕ) (table:List (List ℕ)) :
    ckr n key (Zu n (n-2) table)=ZU n key table:=by
  unfold ckr ZU
  apply Z0
  · exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · have h0:one ((key >>> (2*n+10)) &&& 3) 0 ≤ 1:=Nat.and_le_right
    have h1:one ((key >>> (2*n+12)) &&& 3) 0 ≤ 1:=Nat.and_le_right
    omega
  · have h0:one ((key >>> (2*n+10)) &&& 3) 1 ≤ 1:=Nat.and_le_right
    have h1:one ((key >>> (2*n+12)) &&& 3) 1 ≤ 1:=Nat.and_le_right
    omega
end A146126Cert
namespace A146126
open A146126Cert
theorem Yw (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr:3 ≤ r) (hr':r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (hd:bottom=Zu (r+4) (r+2) table) :
    Yt (r+4) (r+2) b.val table data cache bottom =
      Ym (r+4) (r+2) b.val table data cache:=by
  subst bottom
  let X:RawFlat r:=(b,(0,0),(0,0))
  have ha0:weight (r+2) (row (r+2) b.val 0) ≤ 5:=Wd X hb 0
  have ha1:weight (r+2) (row (r+2) b.val 1) ≤ 5:=Wd X hb 1
  have heq (e f:ℕ):ckr (r+4) (Z9 (r+4) (r+2) b.val e f)
      (Zu (r+4) (r+2) table)=complete (r+4) (r+2) b.val e f table:=by
    have hm:r+4-2=r+2:=by omega
    have hrows:=ZV (r+4) (Z9 (r+4) (r+2) b.val e f) table
    simp only [hm] at hrows
    rw [hrows]
    simpa only [hm] using ZW (r+4) b.val e f table (by omega) (by omega)
      (by simpa only [hm] using ha0) (by simpa only [hm] using ha1)
  dsimp only [Yt,Ym]
  split
  · apply congrArg (VG _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      split
      · cases hl:cache.lookup (Z9 (r+4) (r+2) b.val ev.1 fv.1) with
        | none => exact heq ev.1 fv.1
        | some v => rfl
      · rfl
    · rfl
  · rfl
end A146126
namespace A146126Cert
def coreKey (n m b:ℕ):ℕ :=
  row m b (m-2) + (row m b (m-1) <<< n) +
  (weight m (row m b 0) <<< (2*n)) + (weight m (row m b 1) <<< (2*n+3)) +
  ((row m b 0 &&& 3) <<< (2*n+6)) + ((row m b 1 &&& 3) <<< (2*n+8))
def XL (n m e f:ℕ):ℕ :=
  (one e (m-2) <<< m) + (one f (m-2) <<< (m+1)) +
  (((one e (m-1) <<< m) + (one f (m-1) <<< (m+1))) <<< n) +
  ((e &&& 3) <<< (2*n+10)) + ((f &&& 3) <<< (2*n+12))
def Yu (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=coreKey n m b
    let cheap:=weight m (row m b 0) + weight m (row m b 1) <= 1
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VG (data.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2 &&& (e ^^^ g)
        VG (data.getD (colWeight m m b 1) []) fun fv =>
          if ((qe ||| fv.2) &&& (e ^^^ fv.1)) == 0 then
            let key:=base + XL n m e fv.1
            if cheap then ckr n key bottom else
              match cache.lookup key with
              | some value => value
              | none => ckr n key bottom
          else 0
      else 0
  else 0
def Xo (n m:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yu n m b table data cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Xo n m table data cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
theorem Ya (n m b e f:ℕ) :
    Z9 n m b e f=coreKey n m b + XL n m e f:=by
  unfold Z9 coreKey XL fullRow
  simp only [Nat.shiftLeft_eq]
  ring
theorem Yv (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ))))
    (hc:cache.Valid (fun key => ckr n key bottom)) :
    Yu n m b table data cache bottom =
      Yt n m b table data cache bottom:=by
  simp only [Yu,Yt,←Ya]
  split
  · apply congrArg (VG _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      split
      · split
        · cases hl:cache.lookup (Z9 n m b ev.1 fv.1) with
          | none => rfl
          | some v => exact Cache.WC _ cache hc hl
        · rfl
      · rfl
    · rfl
  · rfl
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Uk (data:List (List (ℕ × ℕ))):List (List (ℕ × ℕ × List (List (ℕ × ℕ)))) :=
  data.map (fun es => es.map (fun ev =>
    (ev.1,ev.2,data.map (fun fs => fs.filter (fun fv => (fv.2 &&& (ev.1 ^^^ fv.1)) == 0)))))
def VP (s:List (ℕ × ℕ × List (List (ℕ × ℕ))))
    (f:ℕ × ℕ × List (List (ℕ × ℕ))→ℕ):ℕ :=
  s.foldl (fun acc x => acc + f x) 0
def YA (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=coreKey n m b
    let cheap:=weight m (row m b 0) + weight m (row m b 1) <= 1
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VP (trans.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD (colWeight m m b 1) []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            let key:=base + XL n m e fv.1
            if cheap then ckr n key bottom else
              match cache.lookup key with
              | some value => value
              | none => ckr n key bottom
          else 0
      else 0
  else 0
def Xp (n m:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => YA n m b table trans cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Xp n m table trans cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
theorem VQ (s:List (ℕ × ℕ))
    (g:ℕ × ℕ→ℕ × ℕ × List (List (ℕ × ℕ)))
    (F:ℕ × ℕ × List (List (ℕ × ℕ))→ℕ) :
    VP (s.map g) F=VG s (fun v => F (g v)):=by
  simp only [VP,VG,List.foldl_map]
theorem VI (s:List (ℕ × ℕ)) (F:ℕ × ℕ→ℕ) :
    VG s F=(s.map F).sum:=by
  have h (xs:List (ℕ × ℕ)) (a:ℕ) :
      xs.foldl (fun acc x => acc+F x) a=a+(xs.map F).sum:=by
    induction xs generalizing a with
    | nil => simp
    | cons v xs ih => simp [ih,Nat.add_assoc]
  simpa only [VG,Nat.zero_add] using h s 0
theorem VJ (s:List (ℕ × ℕ)) (P:ℕ × ℕ→Bool) (F:ℕ × ℕ→ℕ) :
    VG (s.filter P) F=VG s (fun v => if P v then F v else 0):=by
  rw [VI,VI]
  induction s with
  | nil => rfl
  | cons v s ih => cases hp:P v <;> simp [hp,ih]
theorem Ul (data:List (List (ℕ × ℕ))) (k:ℕ) :
    (Uk data).getD k [] =
      (data.getD k []).map (fun ev =>
        (ev.1,ev.2,data.map (fun fs => fs.filter (fun fv => (fv.2 &&& (ev.1 ^^^ fv.1)) == 0)))):=by
  simpa only [Uk,List.map_nil] using
    (List.getD_map (l:=data) (d:=[]) (n:=k) (fun es:List (ℕ × ℕ) => es.map
      (fun ev => (ev.1,ev.2,data.map (fun fs => fs.filter (fun fv => (fv.2 &&& (ev.1 ^^^ fv.1)) == 0))))))
theorem XP (data:List (List (ℕ × ℕ))) (k e:ℕ) :
    (data.map (fun fs => fs.filter (fun fv => (fv.2 &&& (e ^^^ fv.1)) == 0))).getD k [] =
      (data.getD k []).filter (fun fv => (fv.2 &&& (e ^^^ fv.1)) == 0):=by
  simpa only [List.filter_nil] using
    (List.getD_map (l:=data) (d:=[]) (n:=k)
      (fun fs:List (ℕ × ℕ) => fs.filter (fun fv => (fv.2 &&& (e ^^^ fv.1)) == 0)))
theorem YB (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) :
    YA n m b table (Uk data) cache bottom =
      Yu n m b table data cache bottom:=by
  simp only [YA,Yu,Ul,
    VQ,XP,VJ]
  split
  · apply congrArg (VG _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      simp only [Nat.and_or_distrib_right,beq_iff_eq,Nat.or_eq_zero_iff]
      split_ifs <;> simp_all <;> rfl
    · rfl
  · rfl
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
open Finset
def gatherC:ℕ→ℕ
  | 5 => 33825 | 6 => 17043521 | 7 => 34630287489
  | 8 => 282578800148737 | 9 => 9241421688590303745 | 10 => 1210107565283851686118401
  | _ => 0
def gatherP:ℕ→ℕ
  | 5 => 4369 | 6 => 1082401 | 7 => 1090785345
  | 8 => 4432676798593 | 9 => 72340172838076673 | 10 => 4731607904558235517441
  | _ => 0
def Vz (m q:ℕ):ℕ :=
  sumRange (m-1) 0 (fun i => one q i <<< (i*m))
def gatherLow (m x:ℕ):ℕ :=
  ((x * gatherP m) >>> ((m-2)*(m-1))) &&& ((1 <<< (m-1))-1)
def ZM (m b j:ℕ):ℕ :=
  gatherLow m ((b >>> j) &&& gatherC m) + (one b ((m-1)*m+j) <<< (m-1))
theorem VC (m q:ℕ) (hm:0 < m) :
    Vz m q=∑ p ∈ ((range (m-1)).filter (fun i => q.testBit i)).image (fun i => i*m),2^p:=by
  rw [Finset.sum_image]
  · rw [Vz,VN]
    simp only [Nat.zero_add,Nat.Ico_zero_eq_range,Finset.sum_filter,one_eq,Nat.shiftLeft_eq]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hm h
theorem VA (m q p:ℕ) (hm:0 < m) :
    (Vz m q).testBit p=decide (∃ i < m-1,q.testBit i=true ∧ i*m=p):=by
  rw [VC m q hm,VX]
  congr 1
  simp [Finset.mem_image,Finset.mem_filter,and_assoc]
theorem Wm (m p:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    (gatherC m).testBit p=decide (∃ i < m-1,i*m=p):=by
  have h:gatherC m=∑ i ∈ (range (m-1)).image (fun i => i*m),2^i:=by
    interval_cases m <;> decide +kernel
  rw [h,VX]
  congr 1
  simp [Finset.mem_image]
theorem VB (m b j:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    Vz m (ZL m b j % 2^(m-1))=(b >>> j) &&& gatherC m:=by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [VA m _ p (by omega),Nat.testBit_and,Nat.testBit_shiftRight,Wm m p hm hm']
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true,Nat.testBit_mod_two_pow,ZO,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,⟨hi',him,hb⟩,he⟩
    subst p
    exact ⟨by simpa [Nat.add_comm] using hb,i,hi,rfl⟩
  · rintro ⟨hb,i,hi,rfl⟩
    exact ⟨i,hi,⟨hi,by omega,by simpa [Nat.add_comm] using hb⟩,rfl⟩
private theorem Wo:∀ q:Fin 16,gatherLow 5 (Vz 5 q.val)=q.val:=by decide +kernel
private theorem Wp:∀ q:Fin 32,gatherLow 6 (Vz 6 q.val)=q.val:=by decide +kernel
private theorem Wq:∀ q:Fin 64,gatherLow 7 (Vz 7 q.val)=q.val:=by decide +kernel
private theorem Wr:∀ q:Fin 128,gatherLow 8 (Vz 8 q.val)=q.val:=by decide +kernel
private theorem Ws:∀ q:Fin 256,gatherLow 9 (Vz 9 q.val)=q.val:=by decide +kernel
private theorem Wn:∀ q:Fin 512,gatherLow 10 (Vz 10 q.val)=q.val:=by decide +kernel
theorem Wt (m q:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) (hq:q < 2^(m-1)) :
    gatherLow m (Vz m q)=q:=by
  interval_cases m
  · exact Wo ⟨q,hq⟩
  · exact Wp ⟨q,hq⟩
  · exact Wq ⟨q,hq⟩
  · exact Wr ⟨q,hq⟩
  · exact Ws ⟨q,hq⟩
  · exact Wn ⟨q,hq⟩
theorem ZQ (m b j:ℕ) (hm:0 < m) :
    ZL m b j >>> (m-1)=one b ((m-1)*m+j):=by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,ZO,one_eq]
  cases i with
  | zero =>
    simp only [Nat.add_zero,show m-1 < m by omega,decide_true,Bool.true_and]
    cases b.testBit ((m-1)*m+j) <;> decide
  | succ i =>
    have hi:¬m-1+(i+1) < m:=by omega
    simp only [hi,decide_false,Bool.false_and]
    cases b.testBit ((m-1)*m+j) <;> simp
    exact Nat.testBit_two_pow_of_ne (by omega:0 ≠ i+1)
theorem ZN (m b j:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    ZM m b j=ZL m b j:=by
  unfold ZM
  rw [← VB m b j hm hm',
    Wt m _ hm hm' (Nat.mod_lt _ (by positivity))]
  have h:=Nat.mod_add_div (ZL m b j) (2^(m-1))
  rw [← Nat.shiftRight_eq_div_pow,ZQ m b j (by omega)] at h
  simpa only [Nat.shiftLeft_eq,Nat.mul_comm] using h
end A146126Cert
namespace A146126Cert
open Finset
def popWord:ℕ→ℕ
  | 5 => 0x54434332433232214332322132212110
  | 6 => 0x6554544354434332544343324332322154434332433232214332322132212110
  | 7 => 0x76656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  | 8 => 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  | 9 => 0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  | 10 => 0xa998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343328776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322198878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  | _ => 0
def popFast (m v:ℕ):ℕ:=(popWord m >>> (4*v)) &&& 15
set_option maxRecDepth 10000 in
private def popFast_5:∀ v:Fin 32,popFast 5 v=weight 5 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def popFast_6:∀ v:Fin 64,popFast 6 v=weight 6 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def popFast_7:∀ v:Fin 128,popFast 7 v=weight 7 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def popFast_8:∀ v:Fin 256,popFast 8 v=weight 8 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def popFast_9:∀ v:Fin 512,popFast 9 v=weight 9 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def W9:∀ v:Fin 1024,popFast 10 v=weight 10 v:=by decide +kernel
theorem Va (m v:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) (hv:v < 2^m) :
    popFast m v=weight m v:=by
  interval_cases m
  · exact popFast_5 ⟨v,hv⟩
  · exact popFast_6 ⟨v,hv⟩
  · exact popFast_7 ⟨v,hv⟩
  · exact popFast_8 ⟨v,hv⟩
  · exact popFast_9 ⟨v,hv⟩
  · exact W9 ⟨v,hv⟩
theorem ZK (m b j:ℕ) :
    colWeight m m b j=weight m (ZL m b j):=by
  rw [ZJ,UI]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ZO]
  simp only [Finset.mem_range.mp hi,decide_true,Bool.true_and]
theorem ZR (m b j:ℕ):ZL m b j < 2^m:=by
  rw [ZS]
  apply Nat.geomSum_lt (by decide)
  intro i hi
  exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
end A146126Cert
namespace A146126Cert
def YG (n m b:ℕ):ℕ :=
  row m b (m-2) + (row m b (m-1) <<< n) +
  (popFast m (row m b 0) <<< (2*n)) + (popFast m (row m b 1) <<< (2*n+3)) +
  ((row m b 0 &&& 3) <<< (2*n+6)) + ((row m b 1 &&& 3) <<< (2*n+8))
def Yr (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=YG n m b
    let cheap:=popFast m (row m b 0) + popFast m (row m b 1) <= 1
    let g:=ZM m b (m-1)
    let h:=ZM m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VP (trans.getD (popFast m (ZM m b 0)) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD (popFast m (ZM m b 1)) []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            let key:=base + XL n m e fv.1
            if cheap then ckr n key bottom else
              match cache.lookup key with
              | some value => value
              | none => ckr n key bottom
          else 0
      else 0
  else 0
def Y4 (n m:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yr n m b table trans cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Y4 n m table trans cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
end A146126Cert
namespace A146126Cert
theorem YH (n m b:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    YG n m b=coreKey n m b:=by
  have hp (i:ℕ):=Va m (row m b i) hm hm' (row_lt m b i)
  simp only [YG,coreKey,hp]
theorem Ys (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (hm:5 ≤ m) (hm':m ≤ 10) :
    Yr n m b table trans cache bottom =
      YA n m b table trans cache bottom:=by
  have hp (i:ℕ):=Va m (row m b i) hm hm' (row_lt m b i)
  have hg (j:ℕ):=ZN m b j hm hm'
  have hc (j:ℕ):popFast m (ZL m b j)=colWeight m m b j:=by
    rw [Va m _ hm hm' (ZR m b j),ZK]
  simp only [Yr,YA,YH n m b hm hm',
    hc,hg,hp]
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Z2 (n m e₀ e₁ x y:ℕ):ℕ :=
  let z:=e₀ <<< m
  let w:=e₁ <<< m
  let qy:=bad n y &&& (y ^^^ x)
  let qz:=bad n z &&& (z ^^^ y)
  (((qy &&& (y ^^^ z)) == 0) && (((qz ||| bad n w) &&& (z ^^^ w)) == 0)).toNat
theorem Z6 (n m e₀ e₁ x y:ℕ) :
    Z2 n m e₀ e₁ x y =
      (middleOK n x y (e₀ <<< m) &&
        (middleOK n y (e₀ <<< m) (e₁ <<< m) && edgeOK n (e₁ <<< m) (e₀ <<< m))).toNat:=by
  rw [Zx]
  rfl
theorem Z1 (n m e₀ e₁ x y:ℕ) (table:List (List ℕ))
    (ht:table.getD 0 []=[0]) (he₀:e₀ < 4) (he₁:e₁ < 4) :
    ZY n m 0 0 0 0 e₀ e₁ x y table=Z2 n m e₀ e₁ x y:=by
  have h₀:e₀ &&& 3=e₀:=by
    simpa using (Nat.and_two_pow_sub_one_eq_mod e₀ 2).trans (Nat.mod_eq_of_lt he₀)
  have h₁:e₁ &&& 3=e₁:=by
    simpa using (Nat.and_two_pow_sub_one_eq_mod e₁ 2).trans (Nat.mod_eq_of_lt he₁)
  rw [Z6]
  simp only [ZY,ht,sumList,List.foldl_cons,List.foldl_nil,Nat.zero_add,
    cornerOK,Nat.zero_xor,Nat.xor_zero,Nat.and_zero,beq_self_eq_true,↓reduceIte,
    lowerRow,h₀,h₁]
  cases middleOK n x y (e₀ <<< m) <;> rfl
theorem Z8 (n m b e f:ℕ) (table:List (List ℕ))
    (ht:table.getD 0 []=[0]) (h₀:row m b 0=0) (h₁:row m b 1=0) :
    complete n m b e f table =
      Z2 n m (one e 0 + 2*one f 0) (one e 1 + 2*one f 1)
        (fullRow m b e f (m-2)) (fullRow m b e f (m-1)):=by
  have hw:weight m 0=0:=by simp [UI]
  change ZY n m (row m b 0) (row m b 1)
    (weight m (row m b 0)) (weight m (row m b 1))
    (one e 0 + 2*one f 0) (one e 1 + 2*one f 1)
    (fullRow m b e f (m-2)) (fullRow m b e f (m-1)) table=_
  rw [h₀,h₁,hw]
  apply Z1 _ _ _ _ _ _ table ht
  · have h0:one e 0 ≤ 1:=Nat.and_le_right
    have h1:one f 0 ≤ 1:=Nat.and_le_right
    omega
  · have h0:one e 1 ≤ 1:=Nat.and_le_right
    have h1:one f 1 ≤ 1:=Nat.and_le_right
    omega
theorem ZG (m:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    ((List.range 6).map (masks m)).getD 0 []=[0]:=by
  change masks m 0=[0]
  interval_cases m <;> decide +kernel
end A146126Cert
namespace A146126Cert
def Z3 (n m b e f:ℕ):ℕ :=
  Z2 n m (one e 0 + 2*one f 0) (one e 1 + 2*one f 1)
    (fullRow m b e f (m-2)) (fullRow m b e f (m-1))
def YC (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=YG n m b
    let zero:=popFast m (row m b 0) + popFast m (row m b 1) == 0
    let cheap:=popFast m (row m b 0) + popFast m (row m b 1) <= 1
    let g:=ZM m b (m-1)
    let h:=ZM m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VP (trans.getD (popFast m (ZM m b 0)) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD (popFast m (ZM m b 1)) []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            if zero then Z3 n m b e fv.1 else
              let key:=base + XL n m e fv.1
              if cheap then ckr n key bottom else
                match cache.lookup key with
                | some value => value
                | none => ckr n key bottom
          else 0
      else 0
  else 0
def Xq (n m:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => YC n m b table trans cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Xq n m table trans cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
end A146126Cert
namespace A146126Cert
theorem XK {m v:ℕ} (hv:v < 2^m) (h:weight m v=0):v=0:=by
  have hs:=Finset.card_eq_zero.mp ((Zl hv).trans h)
  apply Nat.zero_of_testBit_eq_false
  intro i
  have hi:i ∉ v.bitIndices.toFinset:=by rw [hs]; simp
  simpa using hi
theorem Z4 (n b e f:ℕ) (table:List (List ℕ))
    (hn:7 ≤ n) (hn':n ≤ 12) (ht:table.getD 0 []=[0])
    (h₀:row (n-2) b 0=0) (h₁:row (n-2) b 1=0) :
    Z3 n (n-2) b e f =
      ckr n (YG n (n-2) b + XL n (n-2) e f)
        (Zu n (n-2) table):=by
  have ha:weight (n-2) (row (n-2) b 0) ≤ 5:=by simp [h₀,UI]
  have hb:weight (n-2) (row (n-2) b 1) ≤ 5:=by simp [h₁,UI]
  rw [YH _ _ _ (by omega) (by omega),←Ya,
    ZV,ZW n b e f table hn hn' ha hb]
  exact (Z8 n (n-2) b e f table ht h₀ h₁).symm
theorem YD (n b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (hn:7 ≤ n) (hn':n ≤ 12) (ht:table.getD 0 []=[0]) :
    YC n (n-2) b table trans cache (Zu n (n-2) table) =
      Yr n (n-2) b table trans cache (Zu n (n-2) table):=by
  simp only [YC,Yr]
  split
  · apply congrArg (VP _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      split
      · split
        · rename_i hz
          have hsum:popFast (n-2) (row (n-2) b 0) + popFast (n-2) (row (n-2) b 1)=0:=by
            simpa using hz
          have hw:=hsum
          rw [Va _ _ (by omega) (by omega) (row_lt _ _ _),
            Va _ _ (by omega) (by omega) (row_lt _ _ _)] at hw
          have h₀:=XK (row_lt (n-2) b 0) (show weight (n-2) (row (n-2) b 0)=0 by omega)
          have h₁:=XK (row_lt (n-2) b 1) (show weight (n-2) (row (n-2) b 1)=0 by omega)
          simp only [hsum,Nat.zero_le,↓reduceIte]
          exact Z4 n b ev.1 fv.1 table hn hn' ht h₀ h₁
        · rfl
      · rfl
    · rfl
  · rfl
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
open Finset
def firstNeed (m b:ℕ):List ℕ→Option ℕ
  | [] => none
  | p :: ps =>
    if p / m + 1 < m && p % m + 1 < m && !Zg m b p
    then some p else firstNeed m b ps
theorem XY (m b:ℕ) (ps:List ℕ) (p:ℕ)
    (h:firstNeed m b ps=some p) :
    p ∈ ps ∧ p / m + 1 < m ∧ p % m + 1 < m ∧ Zg m b p=false:=by
  induction ps with
  | nil => simp [firstNeed] at h
  | cons a ps ih =>
    simp only [firstNeed] at h
    split at h
    · rename_i ha
      have he:a=p:=Option.some.inj h
      subst a
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ha
      exact ⟨by simp,ha.1.1,ha.1.2,ha.2⟩
    · obtain ⟨hp,hr,hc,hn⟩:=ih h
      exact ⟨by simp [hp],hr,hc,hn⟩
def finalTwo (m:ℕ) (F:ℕ→ℕ) (start bound b:ℕ) (ps:List ℕ):ℕ :=
  match firstNeed m b ps with
  | none => sumRange (bound-start) start (fun q => F (b+(1 <<< q)))
  | some p =>
    (if start ≤ p+1 ∧ p+1 < bound then F (b+(1 <<< (p+1))) else 0) +
    (if start ≤ p+m ∧ p+m < bound then F (b+(1 <<< (p+m))) else 0)
theorem XW (m start q p:ℕ) (P:Finset ℕ) (F:ℕ→ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hp:p ∈ P) (hpM:p < m*m)
    (hr:p/m+1 < m) (hc:p%m+1 < m)
    (ha:Zg m (∑i∈P,2^i) p=false)
    (hq:start ≤ q) (hv:F ((∑i∈P,2^i)+2^q) ≠ 0) :
    q=p+1 ∨ q=p+m:=by
  have hpq:p<q:=lt_of_lt_of_le (mem_range.mp (hP hp)) hq
  have hn:q ∉ P:=by intro h; have:=mem_range.mp (hP h); omega
  have hsum:(∑i∈insert q P,2^i)=(∑i∈P,2^i)+2^q:=by
    rw [sum_insert hn]; omega
  have hagree (j:ℕ) (hj:j ≠ q) :
      ((∑i∈P,2^i)+2^q).testBit j=(∑i∈P,2^i).testBit j:=by
    rw [←hsum,VX,VX]
    simp [hj]
  have hpbit:((∑i∈P,2^i)+2^q).testBit p=true:=by
    rw [hagree p (by omega)]
    simp [VX,hp]
  have hnew:=(W2 m _ hm hm').mp (hF _ hv) p hpM hr hc hpbit
  by_contra h
  have hright:p+1 ≠ q:=by omega
  have hdown:p+m ≠ q:=by omega
  have he:Zg m ((∑i∈P,2^i)+2^q) p=Zg m (∑i∈P,2^i) p:=by
    simp only [Zg,hagree (p-1) (by omega),hagree (p+1) hright,
      hagree (p-m) (by omega),hagree (p+m) hdown]
  rw [he,ha] at hnew
  contradiction
theorem VO (start bound u v:ℕ) (G:ℕ→ℕ) (huv:u ≠ v)
    (hG:∀ q ∈ Ico start bound,q ≠ u→q ≠ v→G q=0) :
    sumRange (bound-start) start G =
      (if start ≤ u ∧ u < bound then G u else 0) +
      (if start ≤ v ∧ v < bound then G v else 0):=by
  rw [VL]
  calc
    (∑ q ∈ Ico start bound,G q) =
      ∑ q ∈ Ico start bound,
        ((if q=u then G u else 0) + (if q=v then G v else 0)):=by
      apply sum_congr rfl
      intro q hq
      by_cases hu:q=u
      · subst q; simp [huv]
      · by_cases hv:q=v
        · subst q; simp [huv.symm]
        · simp [hu,hv,hG q hq hu hv]
    _=_:=by rw [sum_add_distrib]; simp
theorem XV (m start bound:ℕ) (P:Finset ℕ) (ps:List ℕ)
    (F:ℕ→ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hps:∀ p ∈ ps,p ∈ P) :
    finalTwo m F start bound (∑i∈P,2^i) ps =
      sumRange (bound-start) start (fun q => F ((∑i∈P,2^i)+(1 <<< q))):=by
  unfold finalTwo
  cases he:firstNeed m (∑i∈P,2^i) ps with
  | none => rfl
  | some p =>
    obtain ⟨hp,hr,hc,ha⟩:=XY m _ ps p he
    have hh:=VO start bound (p+1) (p+m)
      (fun q => F ((∑i∈P,2^i)+2^q)) (by omega)
      (fun q hq hqu hqv => by
        by_contra hv
        have hchoice:=XW m start q p P F hm hm' hF hP (hps p hp)
          (mem_range.mp (hPM (hps p hp))) hr hc ha (mem_Ico.mp hq).1 hv
        tauto)
    simpa only [Nat.shiftLeft_eq,Nat.one_mul] using hh.symm
def Y5 (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => F b
  | 1,start,b,ps => finalTwo m F start (Vb m b ps (m*m)) b ps
  | k+2,start,b,ps =>
    let bound:=Vb m b ps (m*m-(k+1))
    sumRange (bound-start) start fun q =>
      Y5 m F (k+1) (q+1) (b+(1 <<< q)) (q::ps)
theorem Y6 (m k start:ℕ) (P:Finset ℕ) (ps:List ℕ)
    (F:ℕ→ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hps:∀ p ∈ ps,p ∈ P) :
    Y5 m F k start (∑i∈P,2^i) ps =
      YZ m F k start (∑i∈P,2^i) ps:=by
  induction k generalizing start P ps with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      simpa only [Y5,YZ,Nat.sub_zero] using
        XV m start (Vb m (∑i∈P,2^i) ps (m*m)) P ps F
          hm hm' hF hP hPM hps
    | succ k =>
      let bound:=Vb m (∑i∈P,2^i) ps (m*m-(k+1))
      have hbound:bound ≤ m*m:=(Vd m _ _ ps).trans (Nat.sub_le _ _)
      change (sumRange (bound-start) start fun q =>
        Y5 m F (k+1) (q+1) ((∑i∈P,2^i)+(1 <<< q)) (q::ps)) =
        sumRange (bound-start) start (fun q =>
          YZ m F (k+1) (q+1) ((∑i∈P,2^i)+(1 <<< q)) (q::ps))
      rw [VL,VL]
      apply sum_congr rfl
      intro q hq
      have hq':=mem_Ico.mp hq
      have hqM:q < m*m:=by omega
      have hn:q ∉ P:=by intro hp; have:=mem_range.mp (hP hp); omega
      have hsum:(∑i∈insert q P,2^i)=(∑i∈P,2^i)+(1 <<< q):=by
        rw [sum_insert hn]
        simp only [Nat.shiftLeft_eq,Nat.one_mul]
        omega
      rw [←hsum]
      apply ih
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_range.mpr (by omega)
        · have:=mem_range.mp (hP hp)
          exact mem_range.mpr (by omega)
      · exact insert_subset (mem_range.mpr hqM) hPM
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hps p hp)
theorem Y7 (m k:ℕ) (F:ℕ→ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true) :
    Y5 m F k 0 0 []=YZ m F k 0 0 []:=by
  simpa using Y6 m k 0 ∅ [] F hm hm' hF
    (empty_subset _) (empty_subset _) (by simp)
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Yg (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=YG n m b
    let zero:=popFast m (row m b 0) + popFast m (row m b 1) == 0
    let cheap:=popFast m (row m b 0) + popFast m (row m b 1) <= 1
    let g:=ZM m b (m-1)
    let h:=ZM m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    let c₀:=popFast m (ZM m b 0)
    let c₁:=popFast m (ZM m b 1)
    if c₀+c₁ == 0 then
      if (qg &&& g) == 0 then
        if zero then Z3 n m b 0 0 else
          if cheap then ckr n base bottom else
            match cache.lookup base with
            | some value => value
            | none => ckr n base bottom
      else 0
    else
      VP (trans.getD c₀ []) fun ev =>
        let e:=ev.1
        if (qg &&& (g ^^^ e)) == 0 then
          let qe:=ev.2.1 &&& (e ^^^ g)
          VG (ev.2.2.getD c₁ []) fun fv =>
            if (qe &&& (e ^^^ fv.1)) == 0 then
              if zero then Z3 n m b e fv.1 else
                let key:=base + XL n m e fv.1
                if cheap then ckr n key bottom else
                  match cache.lookup key with
                  | some value => value
                  | none => ckr n key bottom
            else 0
        else 0
  else 0
theorem ZF (m:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    (maskData m ((List.range 6).map (masks m))).getD 0 []=[(0,0)]:=by
  rw [WH,ZG m hm hm']
  have hb:bad m 0=0:=by interval_cases m <;> decide
  simp [hb]
theorem Yh (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ))))
    (hdata:data.getD 0 []=[(0,0)]) (htrans:trans=Uk data) :
    Yg n m b table trans cache bottom =
      YC n m b table trans cache bottom:=by
  simp only [Yg,YC]
  split
  · split
    · rename_i hz
      have hcols:popFast m (ZM m b 0)=0 ∧
          popFast m (ZM m b 1)=0:=by
        simpa only [beq_iff_eq,Nat.add_eq_zero_iff] using hz
      rw [hcols.1,hcols.2,htrans,Ul,hdata]
      simp only [List.map_cons,List.map_nil,VP,List.foldl_cons,
        List.foldl_nil,Nat.zero_add]
      rw [XP,hdata]
      simp [VG,XL,one] <;> rfl
    · rfl
  · rfl
theorem Yi (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (hm:5 ≤ m) (hm':m ≤ 10)
    (ht:table=(List.range 6).map (masks m))
    (hd:data=maskData m table) (htrans:trans=Uk data) :
    Yg n m b table trans cache bottom =
      YC n m b table trans cache bottom:=by
  apply Yh n m b table data trans cache bottom _ htrans
  rw [hd,ht]
  exact ZF m hm hm'
end A146126Cert
namespace A146126NW
open Finset OMA.S_oeis_a146126
def Un {r c:ℕ} (S:Grid r c):Grid c r :=
  S.map (Equiv.prodComm (Fin r) (Fin c)).toEmbedding
@[simp] theorem mem_transposeGrid {r c:ℕ} (S:Grid r c) (i:Fin c) (j:Fin r) :
    (i,j) ∈ Un S ↔ (j,i) ∈ S:=by
  simp [Un]
@[simp] theorem transposeGrid_invol {r c:ℕ} (S:Grid r c) :
    Un (Un S)=S:=by
  ext ⟨i,j⟩
  simp
def Um {r c:ℕ} (d:Data r c):Data c r where
  core:=Un d.core
  east:=d.south
  south:=d.east
@[simp] theorem corner_transpose {r c:ℕ} (d:Data r c) (i j:Fin 2) :
    corner (Um d) i j=corner d j i:=by
  simp [corner,Um,bit,Int.add_comm]
  rfl
@[simp] theorem coreColumn_transpose {r c:ℕ} (d:Data r c) (j:Fin 2) :
    Yc (Um d) j=coreRow d j:=by
  ext i
  simp [Yc,coreRow,Um]
@[simp] theorem coreRow_transpose {r c:ℕ} (d:Data r c) (i:Fin 2) :
    coreRow (Um d) i=Yc d i:=by
  ext j
  simp [Yc,coreRow,Um]
theorem Zk {r c:ℕ} (d:Data r c) :
    Za (Um d) ↔ Za d:=by
  simp only [Za]
  simp only [coreColumn_transpose,coreRow_transpose,corner_transpose]
  simp only [Um,mem_powersetCard,subset_univ,true_and,Un,card_map]
  constructor
  · rintro ⟨hcore,hs,he,hcorn⟩
    exact ⟨hcore,he,hs,fun i j => hcorn j i⟩
  · rintro ⟨hcore,he,hs,hcorn⟩
    exact ⟨hcore,hs,he,fun i j => hcorn j i⟩
theorem XG {r c:ℕ} (d:Data r c) (i:Fin (c+4)) (j:Fin (r+4)) :
    entry (Um d) i j=entry d j i:=by
  induction i using (Fin.addCases (m:=c+2) (n:=2)) with
  | left i =>
    induction j using (Fin.addCases (m:=r+2) (n:=2)) with
    | left j => simp [entry,Um,bit]
    | right j => simp [entry,Um]
  | right i =>
    induction j using (Fin.addCases (m:=r+2) (n:=2)) with
    | left j => simp [entry,Um]
    | right j => simp [entry,corner_transpose]
theorem XB {r c:ℕ} (d:Data r c) :
    decode (Um d)=Un (decode d):=by
  ext ⟨i,j⟩
  simp only [mem_transposeGrid,WM,XG]
theorem Zf {n:ℕ} (p q:Fin n × Fin n) :
    Adj p.swap q.swap ↔ Adj p q:=by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  simp only [Adj,Prod.swap_prod_mk]
  tauto
theorem W0 {n:ℕ} (S:Grid n n) :
    Wu (Un S) ↔ Wu S:=by
  have forward (T:Grid n n) (h:Wu T):Wu (Un T):=by
    rintro ⟨i,j⟩
    obtain ⟨⟨u,v⟩,ha,hq⟩:=h (j,i)
    refine ⟨(v,u),(Zf (i,j) (v,u)).mp ha,?_⟩
    simpa using hq
  constructor
  · intro h
    simpa using forward (Un S) h
  · exact forward S
theorem UH {r:ℕ} (d:Data r r) :
    (Za (Um d) ∧ Wu (decode (Um d))) ↔
      (Za d ∧ Wu (decode d)):=by
  rw [Zk,XB,W0]
end A146126NW
namespace A146126NW
open A146126 A146126Cert
noncomputable def Uv (m:ℕ) (b:Mask (m*m)):Mask (m*m) :=
  Classical.choose ((Wv m).2 (Un (gridSlice m b)))
theorem Wx (m:ℕ) (b:Mask (m*m)) :
    gridSlice m (Uv m b)=Un (gridSlice m b) :=
  Classical.choose_spec ((Wv m).2 (Un (gridSlice m b)))
theorem UE {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (i j:ℕ) (hi:i < m) (hj:j < m) :
    t.val.testBit (i*m+j)=b.val.testBit (j*m+i):=by
  apply Bool.eq_iff_iff.mpr
  change t.val.testBit ((⟨i,hi⟩:Fin m).val*m+(⟨j,hj⟩:Fin m).val)=true ↔ _
  rw [←mem_gridSlice,ht,mem_transposeGrid,mem_gridSlice]
theorem UG {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b)) (i:ℕ) (hi:i < m) :
    row m t.val i=ZL m b.val i:=by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj:j < m
  · rw [row_bit hj,ZP hj]
    exact UE b t ht i j hi hj
  · have hr:(row m t.val i).testBit j=false:=by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (row_lt m t.val i)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hr,ZO,hj]
theorem UB {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b)) (j:ℕ) (hj:j < m) :
    ZL m t.val j=row m b.val j:=by
  have he:gridSlice m b=Un (gridSlice m t):=by rw [ht,transposeGrid_invol]
  exact (UG t b he j hj).symm
theorem UD {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (hm:5 ≤ m) (hm':m ≤ 10) (i:ℕ) (hi:i < m) :
    row m t.val i=ZM m b.val i:=by
  rw [ZN m b.val i hm hm']
  exact UG b t ht i hi
theorem UC {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (hm:5 ≤ m) (hm':m ≤ 10) (j:ℕ) (hj:j < m) :
    ZM m t.val j=row m b.val j:=by
  rw [ZN m t.val j hm hm']
  exact UB b t ht j hj
end A146126NW
namespace A146126
open Finset A146126NW A146126Cert
theorem UF {m:ℕ} (b t:Mask (m*m))
    (h:gridSlice m t=Un (gridSlice m b)) :
    weight (m*m) t.val=weight (m*m) b.val:=by
  rw [← Ww m t,h,Un,Finset.card_map,Ww]
theorem X1 {r:ℕ} (b t:Mask ((r+2)*(r+2)))
    (h:gridSlice (r+2) t=Un (gridSlice (r+2) b))
    (ef st:Mask (r+2) × Mask (r+2)) :
    flatData (t,st,ef)=Um (flatData (b,ef,st)):=by
  simp only [flatData,Um,h]
theorem X5 {r:ℕ} (b t:Mask ((r+2)*(r+2)))
    (h:gridSlice (r+2) t=Un (gridSlice (r+2) b))
    (ef st:Mask (r+2) × Mask (r+2)) :
    FlatWin (t,st,ef) ↔ FlatWin (b,ef,st):=by
  unfold FlatWin
  rw [X1 b t h ef st,UH]
open Classical in
theorem Xs (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) =
      ∑ ef:Mask (r+2) × Mask (r+2),∑ st:Mask (r+2) × Mask (r+2),
        if FlatWin (b,ef,st) then 1 else 0:=by
  rw [Xt r b hc]
  simp only [Fintype.sum_prod_type]
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  rw [eachCell]
  simp only [hc,↓reduceIte]
open Classical in
theorem Xu {r:ℕ} (b t:Mask ((r+2)*(r+2)))
    (h:gridSlice (r+2) t=Un (gridSlice (r+2) b))
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Xr (r+4) (r+2) t.val ((List.range 6).map (masks (r+2))) =
      Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  have ht:weight ((r+2)*(r+2)) t.val=5:=(UF b t h).trans hc
  rw [Xs r t ht,Xs r b hc,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ef _
  apply Finset.sum_congr rfl
  intro st _
  rw [X5 b t h]
theorem YF {r:ℕ} (b t:Mask ((r+2)*(r+2)))
    (hr:3 ≤ r) (hr':r ≤ 8)
    (h:gridSlice (r+2) t=Un (gridSlice (r+2) b))
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Ye (r+4) (r+2) t.val ((List.range 6).map (masks (r+2))) =
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  rw [YE r t hr hr' ((UF b t h).trans hc),
    YE r b hr hr' hc,Xu b t h hc]
end A146126
namespace A146126
open Finset A146126NW A146126Cert
theorem Uh {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (i j:ℕ) (hi:i+1 < m) (hj:j+1 < m) :
    TopPoint m t.val 0 0 i j ↔ TopPoint m b.val 0 0 j i:=by
  simp only [TopPoint,
    Wg (show j-1 < m by omega),
    Wg (show j < m by omega),
    Wg (show j+1 < m by omega),
    Wg (show i-1 < m by omega),
    Wg (show i < m by omega),
    Wg (show i+1 < m by omega),
    show j+1 < m+2 by omega,show i+1 < m+2 by omega,true_and]
  rw [UE b t ht i (j-1) (by omega) (by omega),
    UE b t ht i j (by omega) (by omega),
    UE b t ht i (j+1) (by omega) (by omega),
    UE b t ht (i-1) j (by omega) (by omega),
    UE b t ht (i+1) j (by omega) (by omega)]
  tauto
theorem WA {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (hm:5 ≤ m) (hm':m ≤ 10) :
    innerOK m t.val=innerOK m b.val:=by
  apply Bool.eq_iff_iff.mpr
  rw [Wz m t.val 0 0 hm hm',Wz m b.val 0 0 hm hm']
  constructor
  · intro h i j
    exact (Uh b t ht j.val i.val (by omega) (by omega)).mp (h j i)
  · intro h i j
    exact (Uh b t ht i.val j.val (by omega) (by omega)).mpr (h j i)
end A146126
namespace A146126Cert
def Z5 (n m x y e f:ℕ):ℕ :=
  Z2 n m (one e 0 + 2*one f 0) (one e 1 + 2*one f 1)
    (x + (one e (m-2) <<< m) + (one f (m-2) <<< (m+1)))
    (y + (one e (m-1) <<< m) + (one f (m-1) <<< (m+1)))
def YI (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  let base:=x + (y <<< n) + (ca <<< (2*n)) + (cb <<< (2*n+3)) +
    (aLow <<< (2*n+6)) + (bLow <<< (2*n+8))
  let zero:=ca+cb == 0
  let cheap:=ca+cb <= 1
  let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
  if c₀+c₁ == 0 then
    if (qg &&& g) == 0 then
      if zero then Z5 n m x y 0 0 else
        if cheap then ckr n base bottom else
          match cache.lookup base with
          | some value => value
          | none => ckr n base bottom
    else 0
  else
    VP (trans.getD c₀ []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD c₁ []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            if zero then Z5 n m x y e fv.1 else
              let key:=base + XL n m e fv.1
              if cheap then ckr n key bottom else
                match cache.lookup key with
                | some value => value
                | none => ckr n key bottom
          else 0
      else 0
def YP (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  YI n m (row m b 0 &&& 3) (row m b 1 &&& 3)
    (popFast m (row m b 0)) (popFast m (row m b 1))
    (popFast m (ZM m b 0)) (popFast m (ZM m b 1))
    (row m b (m-2)) (row m b (m-1))
    (ZM m b (m-2)) (ZM m b (m-1)) table trans cache bottom
theorem Yj (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) :
    Yg n m b table trans cache bottom =
      if innerOK m b then YP n m b table trans cache bottom else 0:=by
  rfl
theorem YQ (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (hb:innerOK m b=true) :
    YP n m b table trans cache bottom =
      Yg n m b table trans cache bottom:=by
  rw [Yj,hb]
  rfl
end A146126Cert
namespace A146126Cert
def WG:ℕ→ℕ
  | 5 => 0x1050a0a0501
  | 6 => 0x60f140f0601
  | 7 => 0x152323150701
  | 8 => 0x3846381c0801
  | 9 => 0x7e7e54240901
  | 10 => 0xfcd2782d0a01
  | _ => 0
def maskCount (m k:ℕ):ℕ:=(WG m >>> (8*k)) &&& 255
end A146126Cert
namespace A146126
open A146126Cert A146126NW
theorem ZT (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr:3 ≤ r) (hr':r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ))))
    (ht:table=(List.range 6).map (masks (r+2))) (hd:data=maskData (r+2) table)
    (htrans:trans=Uk data) (hbottom:bottom=Zu (r+4) (r+2) table)
    (hc:cache.check (fun key => ckr (r+4) key bottom)=true) :
    Yg (r+4) (r+2) b.val table trans cache bottom =
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  have hm:r+4-2=r+2:=by omega
  have hv:=(Cache.check_iff _ _).mp hc
  have htab:table.getD 0 []=[0]:=by rw [ht]; exact ZG _ (by omega) (by omega)
  rw [Yi _ _ _ table data trans cache bottom
    (by omega) (by omega) ht hd htrans]
  have hz:=YD (r+4) b.val table trans cache (by omega) (by omega) htab
  simp only [hm,←hbottom] at hz
  rw [hz,Ys _ _ _ _ _ _ _ (by omega) (by omega),htrans,
    YB,Yv _ _ _ _ _ _ _ hv]
  rw [Yw r b hr hr' hb table data cache bottom hbottom]
  have heq (key:ℕ):ckr (r+4) key bottom=ZU (r+4) key table:=by
    rw [hbottom]
    simpa only [hm] using ZV (r+4) key table
  have hcache:cache.Valid (fun key => ZU (r+4) key table):=by simpa only [heq] using hv
  simpa only [ht] using Yn r b hr hr' hb table data cache hd hcache
theorem YR (n m:ℕ) (b t:Mask (m*m))
    (htr:gridSlice m t=Un (gridSlice m b)) (hm:5 ≤ m) (hm':m ≤ 10)
    (table:List (List ℕ)) (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ)))))
    (cache:Cache) (bottom:List (List (List (ℕ × ℕ)))) :
    YP n m t.val table trans cache bottom =
      YI n m (ZM m b.val 0 &&& 3) (ZM m b.val 1 &&& 3)
        (popFast m (ZM m b.val 0)) (popFast m (ZM m b.val 1))
        (popFast m (row m b.val 0)) (popFast m (row m b.val 1))
        (ZM m b.val (m-2)) (ZM m b.val (m-1))
        (row m b.val (m-2)) (row m b.val (m-1)) table trans cache bottom:=by
  simp only [YP,
    UD b t htr hm hm' 0 (by omega),
    UD b t htr hm hm' 1 (by omega),
    UD b t htr hm hm' (m-2) (by omega),
    UD b t htr hm hm' (m-1) (by omega),
    UC b t htr hm hm' 0 (by omega),
    UC b t htr hm hm' 1 (by omega),
    UC b t htr hm hm' (m-2) (by omega),
    UC b t htr hm hm' (m-1) (by omega)]
end A146126
namespace A146126Cert
def forceNat (v:ℕ) (f:ℕ→ℕ):ℕ :=
  match v with
  | 0 => f 0
  | k+1 => f (k+1)
def YN (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  let base:=x + (y <<< n) + (ca <<< (2*n)) + (cb <<< (2*n+3)) +
    (aLow <<< (2*n+6)) + (bLow <<< (2*n+8))
  let zero:=ca+cb == 0
  let cheap:=ca+cb <= 1
  let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
  if c₀+c₁ == 0 then
    if (qg &&& g) == 0 then
      if zero then Z5 n m x y 0 0 else
        forceNat base fun key =>
          if cheap then ckr n key bottom else
            match cache.lookup key with
            | some value => value
            | none => ckr n key bottom
    else 0
  else
    VP (trans.getD c₀ []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD c₁ []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            if zero then Z5 n m x y e fv.1 else
              forceNat (base + XL n m e fv.1) fun key =>
                if cheap then ckr n key bottom else
                  match cache.lookup key with
                  | some value => value
                  | none => ckr n key bottom
          else 0
      else 0
def YU (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  forceNat aLow fun aLow =>
  forceNat bLow fun bLow =>
  forceNat ca fun ca =>
  forceNat cb fun cb =>
  forceNat c₀ fun c₀ =>
  forceNat c₁ fun c₁ =>
  forceNat x fun x =>
  forceNat y fun y =>
  forceNat h fun h =>
  forceNat g fun g =>
    YN n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom
end A146126Cert
namespace A146126Cert
end A146126Cert
namespace A146126Cert
theorem Wf (v:ℕ) (f:ℕ→ℕ):forceNat v f=f v:=by
  cases v <;> rfl
theorem YO (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ)) (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ)))))
    (cache:Cache) (bottom:List (List (List (ℕ × ℕ)))) :
    YN n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom =
      YI n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom:=by
  simp only [YN,YI,Wf]
  all_goals rfl
theorem YV (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ)) (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ)))))
    (cache:Cache) (bottom:List (List (List (ℕ × ℕ)))) :
    YU n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom =
      YI n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom:=by
  simp only [YU,Wf,YO]
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Zy (m a b ca cb c₀ c₁ x y h g:ℕ):ℕ :=
  a + (b <<< 2) + (ca <<< 4) + (cb <<< 8) + (c₀ <<< 12) + (c₁ <<< 16) +
  (x <<< 20) + (y <<< (20+m)) + (h <<< (20+2*m)) + (g <<< (20+3*m))
theorem XN (m a b ca cb c₀ c₁ x y h g:ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10) (ha:a < 4) (hb:b < 4)
    (hca:ca < 16) (hcb:cb < 16) (hc₀:c₀ < 16) (hc₁:c₁ < 16)
    (hx:x < 2^m) (hy:y < 2^m) (hh:h < 2^m) (hg:g < 2^m) :
    let key:=Zy m a b ca cb c₀ c₁ x y h g
    field key 0 2=a ∧ field key 2 2=b ∧
    field key 4 4=ca ∧ field key 8 4=cb ∧
    field key 12 4=c₀ ∧ field key 16 4=c₁ ∧
    field key 20 m=x ∧ field key (20+m) m=y ∧
    field key (20+2*m) m=h ∧ field key (20+3*m) m=g:=by
  dsimp only
  simp only [field_eq,Zy,Nat.shiftLeft_eq]
  interval_cases m <;> norm_num at * <;> omega
def YS (n m key:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  YU n m (field key 0 2) (field key 2 2)
    (field key 4 4) (field key 8 4) (field key 12 4) (field key 16 4)
    (field key 20 m) (field key (20+m) m)
    (field key (20+2*m) m) (field key (20+3*m) m) table trans cache bottom
theorem YT (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ))))
    (hm:5 ≤ m) (hm':m ≤ 10) (ha:a < 4) (hb:b < 4)
    (hca:ca < 16) (hcb:cb < 16) (hc₀:c₀ < 16) (hc₁:c₁ < 16)
    (hx:x < 2^m) (hy:y < 2^m) (hh:h < 2^m) (hg:g < 2^m) :
    YS n m (Zy m a b ca cb c₀ c₁ x y h g) table trans cache bottom =
    YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom:=by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    XN m a b ca cb c₀ c₁ x y h g hm hm' ha hb hca hcb hc₀ hc₁ hx hy hh hg
  simp only [YS,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
def YL (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache):ℕ :=
  forceNat (Zy m a b ca cb c₀ c₁ x y h g) fun key =>
    match boundaryCache.lookup key with
    | some v => v
    | none => YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom
theorem YM (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache)
    (hcache:boundaryCache.Valid (fun key => YS n m key table trans cache bottom))
    (hm:5 ≤ m) (hm':m ≤ 10) (ha:a < 4) (hb:b < 4)
    (hca:ca < 16) (hcb:cb < 16) (hc₀:c₀ < 16) (hc₁:c₁ < 16)
    (hx:x < 2^m) (hy:y < 2^m) (hh:h < 2^m) (hg:g < 2^m) :
    YL n m a b ca cb c₀ c₁ x y h g table trans cache bottom boundaryCache =
    YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom:=by
  simp only [YL,Wf]
  cases he:boundaryCache.lookup (Zy m a b ca cb c₀ c₁ x y h g) with
  | none => rfl
  | some v =>
    have hv:=boundaryCache.WC _ hcache he
    rw [YT n m a b ca cb c₀ c₁ x y h g table trans cache bottom
      hm hm' ha hb hca hcb hc₀ hc₁ hx hy hh hg] at hv
    exact hv.symm
end A146126Cert
namespace A146126Cert
def YJ (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache):ℕ :=
  if c₀+c₁ == 0 || ca+cb <= 1 then
    YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom
  else YL n m a b ca cb c₀ c₁ x y h g table trans cache bottom boundaryCache
theorem YK (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache)
    (hcache:boundaryCache.Valid (fun key => YS n m key table trans cache bottom))
    (hm:5 ≤ m) (hm':m ≤ 10) (ha:a < 4) (hb:b < 4)
    (hca:ca < 16) (hcb:cb < 16) (hc₀:c₀ < 16) (hc₁:c₁ < 16)
    (hx:x < 2^m) (hy:y < 2^m) (hh:h < 2^m) (hg:g < 2^m) :
    YJ n m a b ca cb c₀ c₁ x y h g table trans cache bottom boundaryCache =
    YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom:=by
  simp only [YJ]
  split
  · rfl
  · exact YM n m a b ca cb c₀ c₁ x y h g table trans cache bottom
      boundaryCache hcache hm hm' ha hb hca hcb hc₀ hc₁ hx hy hh hg
theorem UJ (m v:ℕ):weight m v ≤ m:=by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h:one v m ≤ 1:=Nat.and_le_right
    simp only [weight]
    omega
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Yx (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache):ℕ :=
  if innerOK m b then
    let a:=row m b 0
    let b₁:=row m b 1
    let u:=ZM m b 0
    let v:=ZM m b 1
    let ca:=popFast m a
    let cb:=popFast m b₁
    let c₀:=popFast m u
    let c₁:=popFast m v
    let x:=row m b (m-2)
    let y:=row m b (m-1)
    let h:=ZM m b (m-2)
    let g:=ZM m b (m-1)
    let rowCost:=maskCount m ca * maskCount m cb
    let colCost:=maskCount m c₀ * maskCount m c₁
    if rowCost < colCost ||
        (rowCost == colCost && 1 < ca+cb && 1 < c₀+c₁ &&
          Zy m (a &&& 3) (b₁ &&& 3) ca cb c₀ c₁ x y h g <
          Zy m (u &&& 3) (v &&& 3) c₀ c₁ ca cb h g x y) then
      YJ n m (u &&& 3) (v &&& 3) c₀ c₁ ca cb h g x y table trans cache bottom boundaryCache
    else
      YJ n m (a &&& 3) (b₁ &&& 3) ca cb c₀ c₁ x y h g table trans cache bottom boundaryCache
  else 0
end A146126Cert
namespace A146126
open A146126Cert A146126NW
theorem Yy (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr:3 ≤ r) (hr':r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache)
    (ht:table=(List.range 6).map (masks (r+2))) (hd:data=maskData (r+2) table)
    (htrans:trans=Uk data) (hbottom:bottom=Zu (r+4) (r+2) table)
    (hc:cache.check (fun key => ckr (r+4) key bottom)=true)
    (hboundary:boundaryCache.check
      (fun key => YS (r+4) (r+2) key table trans cache bottom)=true) :
    Yx (r+4) (r+2) b.val table trans cache bottom boundaryCache =
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  have hv:=(Cache.check_iff _ _).mp hboundary
  have hm:5 ≤ r+2:=by omega
  have hm':r+2 ≤ 10:=by omega
  have hrow (i:ℕ):row (r+2) b.val i < 2^(r+2):=row_lt _ _ _
  have hcol (i:ℕ):ZM (r+2) b.val i < 2^(r+2):=by
    rw [ZN _ _ _ hm hm']
    exact ZR _ _ _
  have hp (v:ℕ) (hv:v < 2^(r+2)):popFast (r+2) v < 16:=by
    rw [Va _ _ hm hm' hv]
    have:=UJ (r+2) v
    omega
  have low (v:ℕ):v &&& 3 < 4:=Nat.lt_succ_of_le Nat.and_le_right
  have hbcore:=ZT r b hr hr' hb table data trans cache bottom ht hd htrans hbottom hc
  by_cases hi:innerOK (r+2) b.val=true
  · simp only [Yx,hi,↓reduceIte]
    split
    · rw [YK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hm hm'
        (low _) (low _) (hp _ (hcol _)) (hp _ (hcol _)) (hp _ (hrow _)) (hp _ (hrow _))
        (hcol _) (hcol _) (hrow _) (hrow _),YV]
      let t:=Uv (r+2) b
      have htr:gridSlice (r+2) t=Un (gridSlice (r+2) b):=Wx _ b
      rw [←YR (r+4) (r+2) b t htr hm hm']
      have hti:innerOK (r+2) t.val=true:=(WA b t htr hm hm').trans hi
      rw [YQ _ _ _ _ _ _ _ hti]
      have htw:weight ((r+2)*(r+2)) t.val=5:=(UF b t htr).trans hb
      rw [ZT r t hr hr' htw table data trans cache bottom ht hd htrans hbottom hc]
      exact YF b t hr hr' htr hb
    · rw [YK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hm hm'
        (low _) (low _) (hp _ (hrow _)) (hp _ (hrow _)) (hp _ (hcol _)) (hp _ (hcol _))
        (hrow _) (hrow _) (hcol _) (hcol _),YV]
      change YP (r+4) (r+2) b.val table trans cache bottom=_
      rw [YQ _ _ _ _ _ _ _ hi]
      exact hbcore
  · rw [←hbcore,Yj]
    simp only [Yx,hi,↓reduceIte]
    rfl
theorem Yz (n m:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache) :
    ∀ b,Yx n m b table trans cache bottom boundaryCache ≠ 0→W1 m b=true:=by
  intro b hb
  unfold Yx at hb
  split at hb
  · rename_i hi
    simp only [innerOK,Bool.and_eq_true] at hi
    exact hi.1
  · exact False.elim (hb rfl)
end A146126
namespace A146126Cert
open Finset A146126 A146126NW
def Uq (m p:ℕ):ℕ:=p%m*m+p/m
def W4 (F:ℕ→ℕ) (b t:ℕ):ℕ :=
  if b < t then 2*F b else if b=t then F b else 0
theorem Uw (m:ℕ):Function.Involutive (Uv m):=by
  intro b
  apply (Wv m).injective
  simp only [Wx,transposeGrid_invol]
theorem Uu {m p:ℕ} (hm:0 < m) (hp:p < m*m) :
    Uq m p < m*m:=by
  have hq:p/m < m:=(Nat.div_lt_iff_lt_mul hm).mpr hp
  have hr:=Nat.mod_lt p hm
  unfold Uq
  nlinarith
theorem Ut {m p:ℕ} (hm:0 < m) (hp:p < m*m) :
    Uq m (Uq m p)=p:=by
  have hq:p/m < m:=(Nat.div_lt_iff_lt_mul hm).mpr hp
  have hr:=Nat.mod_lt p hm
  have hd:(p%m*m+p/m)/m=p%m:=by
    rw [Nat.mul_comm (p%m) m,Nat.mul_add_div hm,Nat.div_eq_of_lt hq,Nat.add_zero]
  simp only [Uq,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,
    Nat.mod_eq_of_lt hq,hd]
  exact Nat.div_add_mod' p m
theorem Us {m p q:ℕ} (hm:0 < m) (hp:p < m*m) (hq:q < m*m)
    (h:Uq m p=Uq m q):p=q:=by
  have:=congrArg (Uq m) h
  simpa only [Ut hm hp,Ut hm hq] using this
def Ux (m:ℕ) (P:Finset ℕ):ℕ:=∑p∈P,2^(Uq m p)
theorem Uy (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) :
    Ux m P=∑p∈P.image (Uq m),2^p:=by
  unfold Ux
  symm
  apply sum_image
  intro p hp q hq h
  exact Us hm (mem_range.mp (hP hp)) (mem_range.mp (hP hq)) h
theorem Up (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)):P.image (Uq m) ⊆ range (m*m):=by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
  exact mem_range.mpr (Uu hm (mem_range.mp (hP hq)))
theorem Uz (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)):Ux m P < 2^(m*m):=by
  rw [Uy m P hm hP]
  exact VT (Up m P hm hP)
theorem Ur {m i j:ℕ} (hm:0 < m) (_hi:i < m) (hj:j < m) :
    Uq m (i*m+j)=j*m+i:=by
  have hd:(i*m+j)/m=i:=by
    rw [Nat.mul_comm i m,Nat.mul_add_div hm,Nat.div_eq_of_lt hj,Nat.add_zero]
  simp only [Uq,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,
    Nat.mod_eq_of_lt hj,hd]
theorem Uo (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) (p:ℕ) (hp:p < m*m) :
    p ∈ P.image (Uq m) ↔ Uq m p ∈ P:=by
  constructor
  · intro h
    obtain ⟨q,hq,h⟩:=mem_image.mp h
    rw [←h,Ut hm (mem_range.mp (hP hq))]
    exact hq
  · intro h
    exact mem_image.mpr ⟨Uq m p,h,Ut hm hp⟩
theorem UA (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) :
    (Uv m ⟨∑p∈P,2^p,VT hP⟩).val=Ux m P:=by
  let b:Mask (m*m):=⟨∑p∈P,2^p,VT hP⟩
  let t:Mask (m*m):=⟨Ux m P,Uz m P hm hP⟩
  have hg:gridSlice m t=Un (gridSlice m b):=by
    ext ⟨i,j⟩
    simp only [mem_gridSlice,mem_transposeGrid]
    change (Ux m P).testBit (i.val*m+j.val)=true ↔
      (∑p∈P,2^p).testBit (j.val*m+i.val)=true
    rw [Uy m P hm hP,VX,VX]
    simp only [decide_eq_true_eq]
    rw [Uo m P hm hP _ (by nlinarith [i.isLt,j.isLt]),
      Ur hm i.isLt j.isLt]
  have he:Uv m b=t:=(Wv m).injective (by
    rw [Wx,hg])
  exact congrArg Fin.val he
def Vn (m:ℕ):List ℕ→ℕ
  | [] => 0
  | p::ps => Vn m ps+(1 <<< Uq m p)
end A146126Cert
namespace A146126Cert
def WT (F:ℕ→ℕ) (b t lo hi:ℕ):ℕ :=
  if lo < hi then 2*F b else if hi < lo then 0 else W4 F b t
def XQ (m:ℕ) (F:ℕ→ℕ) (start bound b t lo hi:ℕ) (ps:List ℕ):ℕ :=
  let value:=fun q => WT F (b+(1 <<< q)) (t+(1 <<< Uq m q))
    (min q lo) (min (Uq m q) hi)
  match firstNeed m b ps with
  | none => sumRange (bound-start) start value
  | some p =>
    (if start ≤ p+1 ∧ p+1 < bound then value (p+1) else 0) +
    (if start ≤ p+m ∧ p+m < bound then value (p+m) else 0)
def Xe (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,t,lo,hi,_ => WT F b t lo hi
  | 1,start,b,t,lo,hi,ps =>
    if lo ≤ start && hi < lo then 0 else
      XQ m F start (Vb m b ps (m*m)) b t lo hi ps
  | k+2,start,b,t,lo,hi,ps =>
    if lo ≤ start && hi < lo then 0 else
      let bound:=Vb m b ps (m*m-(k+1))
      sumRange (bound-start) start fun q =>
        Xe m F (k+1) (q+1) (b+(1 <<< q))
          (t+(1 <<< Uq m q)) (min q lo) (min (Uq m q) hi) (q::ps)
def prefixMin (m:ℕ) (ps:List ℕ):ℕ:=ps.foldr min (m*m)
def Vl (m:ℕ) (ps:List ℕ):ℕ :=
  ps.foldr (fun p acc => min (Uq m p) acc) (m*m)
def Xf (m:ℕ) (F:ℕ→ℕ) (k start b:ℕ) (ps:List ℕ):ℕ :=
  Xe m F k start b (Vn m ps) (prefixMin m ps) (Vl m ps) ps
end A146126Cert
namespace A146126Cert
open Finset A146126 A146126NW
def minSet (M:ℕ) (P:Finset ℕ):ℕ:=P.fold min M id
def Uj (m:ℕ) (P:Finset ℕ):ℕ:=P.fold min (m*m) (Uq m)
def maskRank (M b:ℕ):ℕ:=minSet M b.bitIndices.toFinset
theorem WI (M:ℕ) (P:Finset ℕ) :
    maskRank M (∑p∈P,2^p)=minSet M P:=by
  simp only [maskRank,toFinset_bitIndices_sum_two_pow]
theorem WJ (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) :
    maskRank (m*m) (Ux m P)=Uj m P:=by
  rw [Uy m P hm hP,WI]
  simp only [minSet,fold_image_idem,Uj,Function.id_comp]
noncomputable def WP (m:ℕ) (F:ℕ→ℕ) (b:ℕ):ℕ :=
  if hb:b < 2^(m*m) then
    WT F b (Uv m ⟨b,hb⟩).val
      (maskRank (m*m) b) (maskRank (m*m) (Uv m ⟨b,hb⟩).val)
  else 0
theorem WR (m:ℕ) (F:ℕ→ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) :
    WP m F (∑p∈P,2^p)=WT F (∑p∈P,2^p) (Ux m P)
      (minSet (m*m) P) (Uj m P):=by
  simp only [WP,dif_pos (VT hP),UA m P hm hP,
    WI,WJ m P hm hP]
theorem WS (m:ℕ) (F:ℕ→ℕ)
    (hF:∀b,F b≠0→W1 m b=true) :
    ∀b,WP m F b≠0→W1 m b=true:=by
  intro b hb
  apply hF b
  intro hz
  simp [WP,WT,W4,hz] at hb
def Y8 (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,t,lo,hi,_ => WT F b t lo hi
  | 1,start,b,t,lo,hi,ps =>
      XQ m F start (Vb m b ps (m*m)) b t lo hi ps
  | k+2,start,b,t,lo,hi,ps =>
      let bound:=Vb m b ps (m*m-(k+1))
      sumRange (bound-start) start fun q =>
        Y8 m F (k+1) (q+1) (b+(1 <<< q))
          (t+(1 <<< Uq m q)) (min q lo) (min (Uq m q) hi) (q::ps)
theorem WU (F:ℕ→ℕ) (b t lo hi:ℕ) (hh:hi < lo) :
    WT F b t lo hi=0:=by
  simp [WT,hh,not_lt.mpr (le_of_lt hh)]
theorem XS (m:ℕ) (F:ℕ→ℕ) (start bound b t lo hi:ℕ)
    (ps:List ℕ) (hl:lo ≤ start) (hh:hi < lo) :
    XQ m F start bound b t lo hi ps=0:=by
  have hz (q:ℕ) (hq:start ≤ q) :
      WT F (b+(1 <<< q)) (t+(1 <<< Uq m q))
        (min q lo) (min (Uq m q) hi)=0:=by
    apply WU
    rw [min_eq_right (hl.trans hq)]
    exact lt_of_le_of_lt (min_le_right _ _) hh
  unfold XQ
  cases h:firstNeed m b ps with
  | none =>
    dsimp only
    rw [VL]
    apply sum_eq_zero
    intro q hq
    exact hz q (mem_Ico.mp hq).1
  | some p =>
    dsimp only
    have h1:(if start ≤ p+1 ∧ p+1 < bound then
      WT F (b+(1 <<< (p+1))) (t+(1 <<< Uq m (p+1)))
        (min (p+1) lo) (min (Uq m (p+1)) hi) else 0)=0:=by
      split <;> rename_i hq
      · exact hz (p+1) hq.1
      · rfl
    have h2:(if start ≤ p+m ∧ p+m < bound then
      WT F (b+(1 <<< (p+m))) (t+(1 <<< Uq m (p+m)))
        (min (p+m) lo) (min (Uq m (p+m)) hi) else 0)=0:=by
      split <;> rename_i hq
      · exact hz (p+m) hq.1
      · rfl
    rw [h1,h2]
theorem Xa (m k:ℕ) (F:ℕ→ℕ) (start b t lo hi:ℕ)
    (ps:List ℕ) (hl:lo ≤ start) (hh:hi < lo) :
    Y8 m F k start b t lo hi ps=0:=by
  induction k generalizing start b t lo hi ps with
  | zero => exact WU F b t lo hi hh
  | succ k ih =>
    cases k with
    | zero => exact XS m F start _ b t lo hi ps hl hh
    | succ k =>
      simp only [Y8]
      rw [VL]
      apply sum_eq_zero
      intro q hq
      apply ih
      · exact (min_le_left _ _).trans (Nat.le_succ q)
      · rw [min_eq_right (hl.trans (mem_Ico.mp hq).1)]
        exact lt_of_le_of_lt (min_le_right _ _) hh
theorem Xh (m k:ℕ) (F:ℕ→ℕ) (start b t lo hi:ℕ)
    (ps:List ℕ) :
    Xe m F k start b t lo hi ps=Y8 m F k start b t lo hi ps:=by
  induction k generalizing start b t lo hi ps with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      unfold Xe
      split
      · rename_i h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        exact (Xa m 1 F start b t lo hi ps h.1 h.2).symm
      · rfl
    | succ k =>
      unfold Xe
      split
      · rename_i h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        exact (Xa m (k+2) F start b t lo hi ps h.1 h.2).symm
      · simp only [Y8]
        rw [VL,VL]
        apply sum_congr rfl
        intro q _
        exact ih _ _ _ _ _ _
theorem Xi (m:ℕ) (F:ℕ→ℕ) (k start b t lo hi:ℕ) (ps:List ℕ) :
    Xe m F (k+2) start b t lo hi ps=
      sumRange (Vb m b ps (m*m-(k+1))-start) start
        (fun q => Xe m F (k+1) (q+1) (b+(1 <<< q))
          (t+(1 <<< Uq m q)) (min q lo) (min (Uq m q) hi) (q::ps)):=by
  rw [Xh,Y8,VL,VL]
  apply sum_congr rfl
  intro q _
  exact (Xh _ _ _ _ _ _ _ _ _).symm
theorem Xg (m:ℕ) (F:ℕ→ℕ)
    (k start b:ℕ) (ps:List ℕ) :
    Xf m F (k+2) start b ps=
      sumRange (Vb m b ps (m*m-(k+1))-start) start
        (fun q => Xf m F (k+1) (q+1) (b+(1 <<< q)) (q::ps)):=by
  exact Xi m F k start b (Vn m ps)
    (prefixMin m ps) (Vl m ps) ps
theorem WQ (m start q:ℕ) (F:ℕ→ℕ) (P:Finset ℕ)
    (hm:0 < m) (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hq:start ≤ q) (hqM:q < m*m) :
    WP m F ((∑p∈P,2^p)+(1 <<< q))=
      WT F ((∑p∈P,2^p)+(1 <<< q))
        (Ux m P+(1 <<< Uq m q))
        (min q (minSet (m*m) P)) (min (Uq m q) (Uj m P)):=by
  have hn:q ∉ P:=by intro hp; have:=mem_range.mp (hP hp); omega
  have hsum:(∑p∈insert q P,2^p)=(∑p∈P,2^p)+(1 <<< q):=by
    simp only [sum_insert hn,Nat.shiftLeft_eq,Nat.one_mul]; omega
  have htrans:Ux m (insert q P)=Ux m P+(1 <<< Uq m q):=by
    simp only [Ux,sum_insert hn,Nat.shiftLeft_eq,Nat.one_mul]; omega
  have hlo:minSet (m*m) (insert q P)=min q (minSet (m*m) P):=fold_insert_idem
  have hhi:Uj m (insert q P)=min (Uq m q) (Uj m P):=fold_insert_idem
  rw [←hsum,←htrans,←hlo,←hhi]
  exact WR m F (insert q P) hm (insert_subset (mem_range.mpr hqM) hPM)
theorem XR (m start bound:ℕ) (F:ℕ→ℕ) (P:Finset ℕ) (ps:List ℕ)
    (hm:0 < m) (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hbound:bound ≤ m*m) :
    XQ m F start bound (∑p∈P,2^p) (Ux m P)
      (minSet (m*m) P) (Uj m P) ps=
      finalTwo m (WP m F) start bound (∑p∈P,2^p) ps:=by
  unfold XQ finalTwo
  cases h:firstNeed m (∑p∈P,2^p) ps with
  | none =>
    dsimp only
    rw [VL,VL]
    apply sum_congr rfl
    intro q hq
    exact (WQ m start q F P hm hP hPM (mem_Ico.mp hq).1
      (lt_of_lt_of_le (mem_Ico.mp hq).2 hbound)).symm
  | some p =>
    dsimp only
    congr 1
    · split
      · rename_i hq
        exact (WQ m start (p+1) F P hm hP hPM hq.1
          (lt_of_lt_of_le hq.2 hbound)).symm
      · rfl
    · split
      · rename_i hq
        exact (WQ m start (p+m) F P hm hP hPM hq.1
          (lt_of_lt_of_le hq.2 hbound)).symm
      · rfl
theorem Y9 (m k start:ℕ) (F:ℕ→ℕ) (P:Finset ℕ) (ps:List ℕ)
    (hm:0 < m) (hP:P ⊆ range start) (hPM:P ⊆ range (m*m)) :
    Y8 m F k start (∑p∈P,2^p) (Ux m P)
      (minSet (m*m) P) (Uj m P) ps=
      Y5 m (WP m F) k start (∑p∈P,2^p) ps:=by
  induction k generalizing start P ps with
  | zero => exact (WR m F P hm hPM).symm
  | succ k ih =>
    cases k with
    | zero => exact XR m start _ F P ps hm hP hPM (Vd _ _ _ _)
    | succ k =>
      let bound:=Vb m (∑p∈P,2^p) ps (m*m-(k+1))
      have hbound:bound ≤ m*m:=(Vd m _ _ ps).trans (Nat.sub_le _ _)
      change (sumRange (bound-start) start fun q =>
        Y8 m F (k+1) (q+1) ((∑p∈P,2^p)+(1 <<< q))
          (Ux m P+(1 <<< Uq m q))
          (min q (minSet (m*m) P)) (min (Uq m q) (Uj m P)) (q::ps))=
        sumRange (bound-start) start (fun q =>
          Y5 m (WP m F) (k+1) (q+1) ((∑p∈P,2^p)+(1 <<< q)) (q::ps))
      rw [VL,VL]
      apply sum_congr rfl
      intro q hq
      have hq':=mem_Ico.mp hq
      have hqM:q < m*m:=by omega
      have hn:q ∉ P:=by intro hp; have:=mem_range.mp (hP hp); omega
      have hsum:(∑p∈insert q P,2^p)=(∑p∈P,2^p)+(1 <<< q):=by
        simp only [sum_insert hn,Nat.shiftLeft_eq,Nat.one_mul]; omega
      have htrans:Ux m (insert q P)=Ux m P+(1 <<< Uq m q):=by
        simp only [Ux,sum_insert hn,Nat.shiftLeft_eq,Nat.one_mul]; omega
      have hlo:minSet (m*m) (insert q P)=min q (minSet (m*m) P):=fold_insert_idem
      have hhi:Uj m (insert q P)=min (Uq m q) (Uj m P):=fold_insert_idem
      rw [←hsum,←htrans,←hlo,←hhi]
      apply ih
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_range.mpr (by omega)
        · have:=mem_range.mp (hP hp)
          exact mem_range.mpr (by omega)
      · exact insert_subset (mem_range.mpr hqM) hPM
theorem Xk (m k:ℕ) (F:ℕ→ℕ) (hm:0 < m) :
    Xf m F k 0 0 []=Y5 m (WP m F) k 0 0 []:=by
  unfold Xf
  rw [Xh]
  simpa [Ux,minSet,Uj,prefixMin,Vl,Vn]
    using Y9 m k 0 F ∅ [] hm (empty_subset _) (empty_subset _)
theorem VR {α:Type*} [Fintype α] [LinearOrder α]
    (τ:α→α) (hτ:Function.Involutive τ) (F:α→ℕ)
    (hF:∀ b,F (τ b)=F b) (R:α→ℕ) :
    (∑ b,if R b < R (τ b) then 2*F b else if R (τ b) < R b then 0 else
      if b < τ b then 2*F b else if b=τ b then F b else 0)=∑ b,F b:=by
  classical
  let G:=fun b => if R b < R (τ b) then 2*F b else if R (τ b) < R b then 0 else
    if b < τ b then 2*F b else if b=τ b then F b else 0
  have he (b:α):G b+G (τ b)=2*F b:=by
    dsimp [G]
    rw [hτ b,hF b]
    rcases lt_trichotomy (R b) (R (τ b)) with h | h | h
    · simp [h,not_lt.mpr (le_of_lt h)]
    · simp only [←h,lt_self_iff_false,↓reduceIte]
      rcases lt_trichotomy b (τ b) with hb | hb | hb
      · simp [hb,not_lt.mpr (le_of_lt hb),ne_of_gt hb]
      · simp only [←hb,lt_self_iff_false,↓reduceIte]
        omega
      · simp [hb,not_lt.mpr (le_of_lt hb),ne_of_gt hb]
    · simp [h,not_lt.mpr (le_of_lt h)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun b _ => he b)
  rw [Finset.sum_add_distrib,hτ.bijective.sum_comp G,←Finset.mul_sum] at hs
  change ∑b,G b=∑b,F b
  omega
end A146126Cert
namespace A146126
open Finset A146126Cert A146126NW
theorem source_searchMinOrbit_of_core_eq (r:ℕ) (hr:3 ≤ r) (hr':r ≤ 8)
    (F:ℕ→ℕ)
    (hF:∀ b,F b≠0→W1 (r+2) b=true)
    (hcore:∀b:Mask ((r+2)*(r+2)),weight ((r+2)*(r+2)) b.val=5 →
      F b.val=Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2)))) :
    OMA.S_oeis_a146126.a (r+4)=Xf (r+2) F 5 0 0 []:=by
  classical
  let τ:=Uv (r+2)
  let G:Mask ((r+2)*(r+2))→ℕ:=fun b =>
    if weight ((r+2)*(r+2)) b.val=5 then F b.val else 0
  have hw (b:Mask ((r+2)*(r+2))) :
      weight ((r+2)*(r+2)) (τ b).val=weight ((r+2)*(r+2)) b.val :=
    UF b (τ b) (Wx (r+2) b)
  have hG (b:Mask ((r+2)*(r+2))):G (τ b)=G b:=by
    unfold G
    rw [hw b]
    by_cases hc:weight ((r+2)*(r+2)) b.val=5
    · simp only [hc,↓reduceIte]
      rw [hcore b hc,hcore (τ b) ((hw b).trans hc)]
      exact YF b (τ b) hr hr' (Wx (r+2) b) hc
    · simp [hc]
  have hs:=VR τ (Uw (r+2)) G hG (fun b => maskRank ((r+2)*(r+2)) b.val)
  rw [Xk (r+2) 5 F (by omega),
    Y7 (r+2) 5 _ (by omega) (by omega) (WS (r+2) F hF),
    Y1 (r+2) 5 _ (by omega) (by omega) (WS (r+2) F hF),
    XI,source_pruned_sum r hr hr']
  calc
    (∑ b:Mask ((r+2)*(r+2)),if weight ((r+2)*(r+2)) b.val=5 then
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) else 0)=∑b,G b:=by
      apply sum_congr rfl
      intro b _
      by_cases hc:weight ((r+2)*(r+2)) b.val=5
      · simp only [hc,↓reduceIte,G,hcore b hc]
      · simp [G,hc]
    _=∑b,if maskRank ((r+2)*(r+2)) b.val < maskRank ((r+2)*(r+2)) (τ b).val then 2*G b else
      if maskRank ((r+2)*(r+2)) (τ b).val < maskRank ((r+2)*(r+2)) b.val then 0 else
      if b < τ b then 2*G b else if b=τ b then G b else 0:=hs.symm
    _=_:=by
      apply sum_congr rfl
      intro b _
      by_cases hc:weight ((r+2)*(r+2)) b.val=5
      · simp only [G,hc,↓reduceIte,WP,dif_pos b.isLt,WT,W4]
        simp only [Fin.lt_def,Fin.ext_iff,τ]
      · simp [G,hc]
end A146126
namespace A146126Cert
def XU (m:ℕ) (F:ℕ→ℕ) (start bound b t:ℕ) (ps:List ℕ):ℕ :=
  let value:=fun q => W4 F (b+(1 <<< q)) (t+(1 <<< Uq m q))
  match firstNeed m b ps with
  | none => sumRange (bound-start) start value
  | some p =>
    (if start ≤ p+1 ∧ p+1 < bound then value (p+1) else 0) +
    (if start ≤ p+m ∧ p+m < bound then value (p+m) else 0)
def Xl (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,t,_ => W4 F b t
  | 1,start,b,t,ps => XU m F start (Vb m b ps (m*m)) b t ps
  | k+2,start,b,t,ps =>
    let bound:=Vb m b ps (m*m-(k+1))
    sumRange (bound-start) start fun q =>
      Xl m F (k+1) (q+1) (b+(1 <<< q))
        (t+(1 <<< Uq m q)) (q::ps)
def Xm (m:ℕ) (F:ℕ→ℕ) (k start b:ℕ) (ps:List ℕ):ℕ :=
  Xl m F k start b (Vn m ps) ps
end A146126Cert
namespace A146126Cert
def Xb (m:ℕ) (F:ℕ→ℕ) (k start b:ℕ) (ps:List ℕ):ℕ :=
  if 0 ∈ ps then Xm m F k start b ps
  else Xf m F k start b ps
end A146126Cert
namespace A146126Cert
open Finset A146126 A146126NW
theorem XT (m:ℕ) (F:ℕ→ℕ) (start bound b t:ℕ) (ps:List ℕ) :
    XQ m F start bound b t 0 0 ps=XU m F start bound b t ps:=by
  simp only [XQ,XU,WT,Nat.min_zero,lt_self_iff_false,↓reduceIte]
  all_goals rfl
theorem Xj (m k:ℕ) (F:ℕ→ℕ) (start b t:ℕ) (ps:List ℕ) :
    Xe m F k start b t 0 0 ps=Xl m F k start b t ps:=by
  induction k generalizing start b t ps with
  | zero => simp [Xe,Xl,WT]
  | succ k ih =>
    cases k with
    | zero => simp [Xe,Xl,XT]
    | succ k =>
      simp only [Xe,Xl,Nat.min_zero,Nat.not_lt_zero,
        decide_false,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      rw [VL,VL]
      apply sum_congr rfl
      intro q _
      exact ih _ _ _ _
theorem Vg (m:ℕ) (ps:List ℕ) (h:0 ∈ ps):prefixMin m ps=0:=by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with h | h
    · subst p
      simp [prefixMin]
    · change min p (prefixMin m ps)=0
      simp [ih h]
theorem Vm (m:ℕ) (ps:List ℕ) (h:0 ∈ ps):Vl m ps=0:=by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with h | h
    · subst p
      simp [Vl,Uq]
    · change min (Uq m p) (Vl m ps)=0
      simp [ih h]
theorem Xc (m:ℕ) (F:ℕ→ℕ)
    (k start b:ℕ) (ps:List ℕ) :
    Xb m F k start b ps=Xf m F k start b ps:=by
  unfold Xb
  split
  · rename_i h
    unfold Xm Xf
    rw [Vg m ps h,Vm m ps h,Xj]
  · rfl
theorem Xd (m:ℕ) (F:ℕ→ℕ)
    (k start b:ℕ) (ps:List ℕ) :
    Xb m F (k+2) start b ps=
      sumRange (Vb m b ps (m*m-(k+1))-start) start
        (fun q => Xb m F (k+1) (q+1) (b+(1 <<< q)) (q::ps)):=by
  simp only [Xc]
  exact Xg m F k start b ps
end A146126Cert
namespace A146126
open Finset A146126Cert A146126NW
theorem source_searchMinFastOrbit_of_core_eq (r:ℕ) (hr:3 ≤ r) (hr':r ≤ 8)
    (F:ℕ→ℕ)
    (hF:∀ b,F b≠0→W1 (r+2) b=true)
    (hcore:∀b:Mask ((r+2)*(r+2)),weight ((r+2)*(r+2)) b.val=5 →
      F b.val=Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2)))) :
    OMA.S_oeis_a146126.a (r+4)=Xb (r+2) F 5 0 0 []:=by
  rw [Xc]
  exact source_searchMinOrbit_of_core_eq r hr hr' F hF hcore
end A146126
namespace A146126
open A146126Cert
theorem source_tieMinFastOrbit (r:ℕ) (hr:3 ≤ r) (hr':r ≤ 8)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache)
    (ht:table=(List.range 6).map (masks (r+2))) (hd:data=maskData (r+2) table)
    (htrans:trans=Uk data) (hbottom:bottom=Zu (r+4) (r+2) table)
    (hc:cache.check (fun key => ckr (r+4) key bottom)=true)
    (hboundary:boundaryCache.check
      (fun key => YS (r+4) (r+2) key table trans cache bottom)=true) :
    OMA.S_oeis_a146126.a (r+4) =
      Xb (r+2)
        (fun b => Yx (r+4) (r+2) b table trans cache bottom boundaryCache)
        5 0 0 []:=by
  apply source_searchMinFastOrbit_of_core_eq r hr hr'
  · exact Yz _ _ _ _ _ _ _
  · intro b hb
    exact Yy r b hr hr' hb table data trans cache bottom boundaryCache
      ht hd htrans hbottom hc hboundary
end A146126
namespace A146126Cert
def bcb:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Cache
  | 0,_,_,_,_,_ => .nil
  | fuel+1,bits,valueBits,base,count,packed =>
    if count == 0 then .nil else
    let mid:=count / 2
    let shift:=bits * mid
    let kv:=(packed >>> shift) &&& ((1 <<< bits)-1)
    .nd (base + (kv >>> valueBits)) (kv &&& ((1 <<< valueBits)-1))
      (bcb fuel bits valueBits base mid (packed &&& ((1 <<< shift)-1)))
      (bcb fuel bits valueBits base (count-mid-1) (packed >>> (shift+bits)))
def table7:List (List ℕ):=[[0],[1,2,4,8,16],[3,5,6,9,10,12,17,18,20,24],[7,11,13,14,19,21,22,25,26,28],[15,23,27,29,30],[31]]
def data7:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,1),(18,3),(20,12),(24,0)],[(7,0),(11,12),(13,3),(14,1),(19,0),(21,15),(22,9),(25,1),(26,7),(28,0)],[(15,0),(23,8),(27,4),(29,3),(30,1)],[(31,0)]]
def bottom7:=Zu 7 5 table7
def c7_1:Cache:=bcb 9 29 5 32776 235 0x52301c1e9100e0f4842704a42038252001c128f80e034780701861ff82c2f01c22177fe050b80706842038342001c0e0f84e0307c074383e0381c1e01c0a0800e00ac203055600182aae80c095700604a8a03055440182aa0c0c115042608a82050454101822a0014115000608a7a030053c018022e80c0d170060288203054400181a1ec0c050f40a0287a032143d0180a1e7fc010f00a02878030142001811a37fc20d101610687ff08342ff821a002c10cfffe0864dff033240581991ffc0cc80160063fff002421383920ffc009004e1044e0f05226138411209c2089036064480f032221382110ffc008804e084400f0105fff8e02dffc3810ffe320841f0c04107860203fc28100fe180803f0a03fff8901f8bc280fbfece07dff0703e2f8201f09d240f83e0807c074703dffe101effc080f61e0807a132903d078201e80ca00f2fe16079010a03c7f8181e2fc2c0f100120787f0303c1fc501e0fc0c0f0760e0782f0703c13a401e054080f0264e0780f0203c05b401e02c200f00e90078032803c010401e004200f00110078000803bffc401dffda00effe100717f03038808181c2fc0c0e100060703f83038010181c0040c0e001060700003037ffc181307c280941e14048ff070243f840120fc1c08ffe140462f0c022ffb38117fc1c08a3e040449f020222f8201109d240883e080440747021ffe1010ffc080861e080428f02021278101084ca40841e080420326020bf850104fc080820210040ff050205f8501020020080fe0c0403f880201f828100ec1c0805e0e04027460200a8101004c9c0801e040400b66020058301001d18080064c0400206020008301000218080000c03fff8601fffb300fffc1807bfe0a03c674501e13e280f09d140783e0203c07c501e03a280efff04077fe0203b132501d819280e85494074264a03a0f0101d029280e80c940737e0a039810501cc00280e5fc14072040a039010501c7f8080e300140717f0a038bf0501c410280e20214071000a0387f0101c33a280e102140707f0a0383f0101c178280e09f140704e8a038152501c0a8080e04c940701e020380b0501c03e280e01d140700a4a038032501c014280e00814070020a038008501c000280dffe1406ffeca037ff050020f8100083c08001fe020007f020001f808000080c00001060000003
def c7_2:Cache:=bcb 9 33 5 10903616 234 0x38407f001c1cbf800e0e1fc006ff1020174407f039a1cbf819d0e1fc096070fe00b0007f0397ffbf80ebfe5fc0cdff206032ff8ff0137fc6080cbfe27c055ff11e032ff8870157fc41807bfe1fc095ff006012ff79f0077fbc7803bfde1c01dfeefe822ff77f2117fbbf808bfc5fc055fe0fe01afef7f60b7f7bf985bfbdfc82dfdefe016f7f7f0117bc3f805bddffc235eeefe10af777f0056f8c1809b7c20c025aef06116d777f08b6b841845b5c1fc22dae006112d6f8b0896b7c18c4b5be0c225adefe312d6f7f089443bf80ea201fc0e50fefe03a8790301943c7f809a1e3040650f17e01e8789f01543c4780ca1e21c0550f10601e8788101343c3f812a0e5fc024ff10200a77f8100339cbf80398e5fc034c70fe00a6317f0093183f80197c604024aef0a0265777f0cb2bbbf80595c214064ae0fe19e5707f00f03c3f80380e5fc044070fe0120007f010fffbf8027fe5fc06bff108021ff88000affc3f8057fddfc00befefe039f788300efbc3f8127dde00243eeefe021f708008cfb83f80677c60c013be106005d7783086ebbbf84175c20c22bae0fe10dd6f8b082eb7c204175be0c60badf06105d6f7f182eb7bf8417301fc003680fe071b397f032d9c3f8125201fc02a8fefe011439ff00aa1c7f8034ce6fc04a6717e0112397f03291c8180c48e3040624713e0292388f01891c4380a48e1fc092464fe0212319f00e918c780848c61c03a462fe0292309f00a9184780648c21c02a460fe019177850108bbbf86845ddfc0422e10a0151707f0ca8b83f80545bdfc019981fe014ac07f03855fbf80e2ae5fc0c957206030ab8c101855c5f8072ae27c0515711e030ab88701455c408092ae1fc09156f82010ab79f00655bc78032ade1c01956efe420ab77f11055bbf8082ac5fc051560fe018aaf7f60a557bf9852abdfc82955efe014a7f7f01053c3f80d29defc1414eefe094a777f00a4bbc082925ddfc1492e10209c9707f04e4b7e082425be041212defe0908787f00639cbf8081b01fc040d7efe00c6b97f00a35c40c061ae1fe010d70fe0086b7bf00035bbf80219fdfc070cf17e01c6787f02433bbfc2819ddfc040ce0ff0986707f00c2bc4080515de04140aef020085777f04c2b84082615c1fc118adf8208456f818462b7c082315bdfc110901fe0102b9bf01215c5f8040ac2fc0104f17e008277bf0020bbe082705defc1402ef020001710500a0b87f86305c3fc0182e1820a0170bf0500b7e082405befc1202df020000813f018040404070201fc038100be0180803f00a03fff80101fe030180ff0100c07f7f00603c7f80201e202020002000240008001200000003
def c7_0:Cache:=.nd 10895424 3 c7_1 c7_2
def cache7:=c7_0
def table8:List (List ℕ):=[[0],[1,2,4,8,16,32],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60],[31,47,55,59,61,62]]
def data8:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,1),(34,3),(36,4),(40,24),(48,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,0),(37,7),(38,1),(41,25),(42,31),(44,16),(49,1),(50,3),(52,12),(56,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,0),(43,28),(45,19),(46,17),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0)],[(31,0),(47,16),(55,8),(59,4),(61,3),(62,1)]]
def bottom8:=Zu 8 6 table8
def c8_2:Cache:=bcb 9 25 5 131072 202 0x3c00415e0018af00085780022bc000d5e0004af00015780002ba08001d00000e410007101013880001c20204e100007040413820001c08084e040007008003800c09c00404e001827000813800309c00104e00042700001280002930400f941007c90002e44001b21000d904005c80004a30c0211800698c0004c51000a248005114002886002c41413220800b101049880804c40030a2000050c2005851001424800a11400508282c841002c2020a210101106000e828001412000a08081704000681800740a000a04041702000780c007404042e02000f00808b804003401e02600c013005048802024400b00a00505300202980100140061a200301100104880080440020a20010110006088002044000c2200041100018880008440002220000d10000488000144000021f8000cf800067868233c14319e0a08cf05001782000bc04319e0208cf01006780060bc00005d8504cec08267604033a0b099d0504ce82021741000ba03099d0180ce808267404033a00085d00002e700067302033980819cc000ce406067202033900005c7000ce3020671808338c0019c40c0ce203067101033880005c3020ce1808670c0033840c19c2030ce10106708000b838019c1a08ce0c0467040c33820219c10002e060067028633814119c0a002e040c67020233810005c0584ce02c017014133808099c04002e01c06700c033804319c0208ce010067006133803019c0104ce008067003833801819c0080ce003867001833800819c0030ce001067000733800319c0010ce000667000233800099c0000c2000040820010400008104004040001010001004000801000200200200030200010100006080002040000c20000410000108000004
def c8_3:Cache:=bcb 9 32 6 1114144 202 0x9e1ff8009e0818009e0418009e0218009e01f8009e0118009e00f8009e0098019e0018019dfff801841ff803825ff8098220180a821ff803820038028200180781fff80781e0180281dff80081c0180281bff802809ff809806018088040380180401804803ff80480201803801ff80180003801800018027ffff8027fe7f8007fe3f8007fe1f8007fe0f8007fe018017fdff8007fc018017fbff8017e6018017e5ff8017e4018007e3ff800707ff8036e4ff8006e3ff8015250080752400807523ff807521008035200080351fff8035090080750800807507ff80750500805504ff8005040780150400805503ff80550100800500ff800500008004ffff8004e8ff8004e8008034e7ff8034e1808014e1408004e1208004e1108004e1048014e1038004e1010014e1008014e0ff8004e0808004e07f8004e0408004e03f8004e0208004e01f8004e0108004e00f8004e0048014e0010014e0008014dfff801421008044200080141fff80141d0080041c0080041bff8004050080640400803403ff80340100801400ff800400008013ffff8013e4ff8023e4008023e3ff80230aff80b3080280b307ff80b303ff8052eeff8082ec028082ebff8082eaff8042e9ff8002e87f8012e83f8012e81f8012e80f8012e8078042e8038042e8028042e7ff8042e6ff8002e5ff8002e4028002e3ff8002060980a2040980b2040780b204038021ea0980b1e80980b1e80780b1e8038031e5ff8001e4038011e3ff8021c9ff8001c67f8001c63f8001c61f8001c60f8001c5ff80003fff81c023ff83402207807021038070207f8050203f8050201f8050200f80501fff81601bff804007ff83200607811005038110047f80e0043f8100041f8100040f80e003ff81d0030b80e002ff8c9002ff809002178050020988c002078050020188900201809001ff982001ff802001838050010484c001038050010084a0010080a000bf80f0008000d0007f8040005f80e0003fc0c0003f8040002f80f0001fa0c0001f8040000f90d0000f8040000e8090000b8090000988a0000788a00005002000048490000384900003802000028ca0000280a0000188a0000180a0000084a0000080a0000040a0000000a
def c8_1:Cache:=.nd 1114136 10 c8_2 c8_3
def c8_5:Cache:=bcb 9 35 6 42566272 202 0x230efb065c61df600b8c04040111807d8322300fb00445fdf60046687ec012cc87d80115aefb00e2b41f6034567bec02cac97d80c9591ff008ab22fa0115645ec012ac89d80395911b0082b221601056440c01cac87e8031590fb00eab1dfa002563bec014ac27d8051583ff007ab06fa00f560dec00eac19d802d5831b006ab061600d560c0c016ac17e802d582fb0092b01f600855fdf608cabfbe800557f7b000aafe7600155fc6c002abf85800557f03000aafdfa00155fbed00cabf7d901957efb1032afdf6006547bec018a8e7d8009510fb00a2a1ef600b543bec00ca867d8005502fb0082a02f600b5403ec00ea7f7d800930efd026a61df604d4c3bec01a9807e812d300fb025a601f600b4bfbf408a97f7d81152fefb002a341f6001467bec002890fd802511efb003a221f60043a4bec0167487d8014da0fb0051b3df6003364bec00e6c87e8020d90fb0011b1ef6000363bec0046c17e8018d82fb0001afefa00035fdec0006bf9d8000d7f1b0001afe1600035fc0c0006bf7e8000d7efb0001a3df60163473ec008688bd8024d10fb00e9a1df600a3433ec0086817d8048d00fb0041905fa0022c7bf40065887e8024b0ffb001161dfa04a2c3bf40065877d811cb0efb0039619fa0002c0bf4012580fd8004b00fd0241601f60442c03ec00857f7e810cafefd00095fdf60422bfbec0044d07d8028990fb0029243f6005247bec006487fd80045a17b0058b26f600d1645ec00a2c87d800c5817b0010b01f60021445ec00427fbd800030ffb001061efa04a0c3dec096187bd802c301fb0018602fa04b0c05ec096180bd802c2fefd00005e1fa0000683ec0080cfbd800019efb000831df600104c1ec01c0977e402012efb0040244f60110483f20140907d802811fff000823ff6001047df400208fbd800411f3b001023e36002047c2c00408f81800411eff000023dfa000047bf200808f7d8010112fb0028223fe0020447ec004088be80081117b00102227600204446c004088858008111030008221fe0010443f40040887e4014110fb0028125f60000247ec0000487e0000090fb0000101f60000087f001a0107e0034020fb006803ff8004007bf000800f7d8010013fc0058025f800b004bec016008fe0014010fd0008021f80050043ec00a007fe000400efc000801df60010007f00020007e0004000fb00080007800000007000000006000000004000000000001
def c8_6:Cache:=bcb 9 36 6 348782592 202 0xac4000034ac2400032993c0000a992000007984000000982400000982000000980000000972004009893c0000488400003488240003288200001d880000008851c0000b80200800b80040800d782000002780400000775c0001c774000034773c0001677240003277220801177220000c77210401177208000e77204001077202001077201000e77200800977200001d771e00002771c0000a77080001477060800f77060000b77050400f77048000b77044000d77042000d77041000b77040800777040001277000000876fe0a08676fe0800176fe0000176fc8000176fc4000176fc2000176fc1000176fc0800176fc0040676fc0020676fc0010676fc00006753c0000a753800003752000007751e00008751c000027518000027502000067500000006f200800b6f040800d6f00080056f00000036ee0080026d1c080876d1c000876d1c000076d00080876d00000876d00000076cfc080856cfc080006cfc000856cfc000055a400000a5a3c000035a2400007595c0001c594000034593c0001659240003259220801159220000c59210401159210000959208000e59204001059202001059201000e59200800959200400c59200001d582400005552004009551c0000754240000450240000a5020000035008000095004000055000000014f04040054d1c0c00e4d1c000c84d1c000084d000c0114d00000ca4d000000a4cfc00004393c0000139200000338240000b38200000537400000c373c0000237240001437200800b372000006371c0000137080001037040800b37040000737000000236fe0800036fe0000036fc8000036fc4000036fc2000036fc1000036fc0800036fc00000353c0001635380000435200800935200001d351c0000a3518000043504000123500000082f04080022d1c080842d1c000812d1c000012d00080862d00000832d00000032cfc080812cfc080002cfc000812cfc000012a40000002a3c000002a1c00000293c0000524400003424240003224200001d2400000082020040092004040090c2400005095c0000a094000009093c00005091c0000108420000908260000908220000408020000104410000b04250000d04210000504040000304010000200400003400240003200220801100210401100208000e00204001000202001000201000e00200001d00080001400060800f00050400f00048000b00044000d00042000d00041000b000400012000080006000040007000020007000010006000000008
def c8_4:Cache:=.nd 336659200 11 c8_5 c8_6
def c8_0:Cache:=.nd 42565760 1 c8_1 c8_4
def cache8:=c8_0
def table9:List (List ℕ):=[[0],[1,2,4,8,16,32,64],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120],[31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124]]
def data9:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,32),(64,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,33),(34,35),(36,36),(40,56),(48,0),(65,1),(66,3),(68,4),(72,8),(80,48),(96,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,32),(37,39),(38,33),(41,57),(42,63),(44,48),(49,1),(50,3),(52,12),(56,0),(67,0),(69,7),(70,1),(73,9),(74,15),(76,0),(81,49),(82,51),(84,60),(88,32),(97,1),(98,3),(100,4),(104,24),(112,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,32),(43,60),(45,51),(46,49),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0),(71,0),(75,12),(77,3),(78,1),(83,48),(85,63),(86,57),(89,33),(90,39),(92,32),(99,0),(101,7),(102,1),(105,25),(106,31),(108,16),(113,1),(114,3),(116,12),(120,0)],[(31,0),(47,48),(55,8),(59,4),(61,3),(62,1),(79,0),(87,56),(91,36),(93,35),(94,33),(103,0),(107,28),(109,19),(110,17),(115,0),(117,15),(118,9),(121,1),(122,7),(124,0)]]
def bottom9:=Zu 9 7 table9
def c9_3:Cache:=bcb 9 24 3 524288 156 0xe70007e60207e60107e60007e42011e41009e41000e40801e40401e40307e40207e40011e40009e40001e38007e30107e30087e30007e22011e21009e21000e20801e20401e20307e20187e20107e20011e20009e20001e1c007e18087e18047e18007e12011e11009e11000e10801e10401e10187e100c7e10087e10011e10009e10001e0c047e0c027e0c007e0a011e09009e09000e08801e08401e080c7e08067e08047e08011e08009e08001e07007e06817e06017e05009e05000e04801e04401e04067e04027e04011e04009e04001e03007e02837e02817e02801e02037e02017e02001e0160fe01601e0140fe01401e0100fe01001e00e07e00c07e00837e00817e00807e0060fe00607e0040fe00407e00387e00307e00207e001c7e00187e00107e000e7e000c7e00087e00067e00047e0003fe00037e00027e0001fe00017e0000fe0000730080630000328040520201520100e20100320080520040520001520000d20000514000012000011000010800010400110200210080610000208100208000104100104000102100002000201100001000200900000800200500000400100200100100e0010020008050003050002050001850001050000c500008500006500004500002500000d000005
def c9_4:Cache:=bcb 9 27 6 2424833 155 0x1d00ff179fffe07007fc0e003f8bbbfff177007e2edfffc0dafff8bb401f1767ffe06cbffc5d90078bb1fff0362ffe2ec401c5d87ff81b08031760ffe06c10045d81000bb01ff03601fe2ec01fc5d802f8bb003f176005e2ec007c5d800b8bb000f17600162ec001c5d80018bb000117600002ebfffc557fffcc903ff51003fea1dfffcf39fffa471fff48e1ffe91c1ffcf37fffb8605ff50c0004597fffcb2c1ff84543ff08a47fe1144ffc2285ff8c505013ca07fe3140404b2807f9650005089fffe11207fc6220ff84421ff08823fe11027fc2201401e401ff188010051001fca1dfffa439fff0871ffe10e1ffc21c01f9c37fff1c6bffe90d3ffc21a3ff843401f3867ffe40cbffd2193ff843200f3863ffe40c5ffd2188039c30fff206100670c1ffc7183bf96305ff2c60a0250c1004a1815f84302802c6040058c07fc2180c1143017f286020250c03fca18040143007f28600be50c00fca18017943001f286002e50c003ca180059430007286000650c0008a180009430000285fffe509fffc70ffff8e180ff042fffe00503fc109fff80120ff0423ffe00443fc1087ff8010d011c211fe0841ffc0082828e105011c209fe08410041081ff82101051c2020238403fc7080028210001041fffe0820a007040400e0807f1c080fe08081fc10083f820087f04005803800a0070013f820020004003fe080030070005f8e000801c000fe38000001
def c9_2:Cache:=.nd 2424832 1 c9_3 c9_4
def c9_6:Cache:=bcb 9 33 7 4456448 155 0x61000003b0700000d82020006c100800360803001b0400000d7780000bbb006005dd800002eeb00000b75020000ba8000005d2040002e880000374200001ba080000dd0200006e808000374020005ba008002dd0030016e800000b73800000b98000005c9000002e440000172100000b90400005c8100002e4018001720000008280000040c0a00360405001d0202000e810080013dc000001eb02000ef502800e7a0140073d0080039e8038006f4010003798140033cc020009e6000000f2028006790100033c8040005e4010004f200000273010003b94000001c8000004e34000007190000038c400001c6100000e304000071814000b8c000001c4050002e202000110000018078000020240000ac110200090840800484100001c2040000e101000060804000384010001c200000400f0200000780400283a0400001d00800a0e400000071000000384000001c1000000e040000070100828380402141c01000a0e004005070000828380002141c00000a040000550181000b00a04005804800024022000150108000a008200054040800240200002b00c1800900600062c030000160106000600814087804080018020102160100800b008001810040000080182000c0081408f00408003002010230010080180060001300201008001000014006000240020100f001000028006000480020101e001000050006000980020103c0010000a00040210000200028000f002c000600160002810c00010086000058008000281160001008b00008001000030630000180180000810c00004006000010230000080180000300c000010060000060300000201800000c0c00000406000001830000008180000020c000000c6000000430000001180000000c
def c9_7:Cache:=bcb 9 31 4 55508992 155 0x14440000a7f80006cfb0100a9f2080013e4080067c80802cf9000059ee080033dc0400e7b80000cf6000019eb000033d5000067a90000cf5100019ea100033d4080067a808014f5000029e7000013cd0000279900004f3100009e6100013cc0400679800004f1040009e2020033c4000066e800004db040019b60200336c000066cc00004d9400009b240001364400026c840004d9020009b202001364000020c80001bfe000007fa00008fe800001fc800003e2000007c200008f7400005ed800003da000007b203002f64000050d00404a190080943200012858020110b000002150400042a0100885400010ff004049fd008093fa000127ec10004fd020001fa008063f4000007e600004fca00009f9200013f2200027e420004fc820009f9008063f20000c7d802000fb000001f5008003ea000007840000cef820009de040003bc0000077600004eea00011dd200023ba2000477420004ee820001dd008043ba0000875a02004eb204001d6208003ac2100075822000eb014009d6020003ac0180275802004eb000001d5808003ab0000075502000eaa00001d5208003aa4000075442000ea880001d5088003aa100007540a004ea810009d500c013aa01002754000048b004029150080122a0000244802000890000011100800222000003e80201c7c804018f9000031ed010023d8080007b006008f6008011ec000003d6000007aa00000f5200001ea200003d4200007a820008f500c011ea010023d40000478800000dd000031b404004368000086cc00008d9400001b240000364400006c840000d9040011b201004364000080c800030000000e
def c9_5:Cache:=.nd 55312768 14 c9_6 c9_7
def c9_1:Cache:=.nd 4326400 0 c9_2 c9_5
def c9_10:Cache:=bcb 9 33 5 140640256 155 0x5e3000002f0c00001784000007e6020003f2000009f8c0805afc60002e7e3000073e5010001f201800ef90000637c800001be38100b9f1c0005cf8e0000e7c3020133e1800099f0c0000cf84040227c2020003e1000089f0800004f56000077a60200029100001141c00000a0c0000550400000281800001408000029d6000004ea0000227200000138c000009c4030014e200000a1280004d088060168440000b4090000b20300c0350180001a8080800140400000a0181000500c0000280500002402400012011000090084000480410001402040002010100010080600a804000053ea000031f4020008fa0080027d0000023e7040009f3810008f9c000047cd000023e6400011f3100008f98400047cc100013e6040009f3010008f980600c7cc0000630600000976000000ba8000005d0000002e601000173000000b400000059c000002c800000163800000b180400058c00000222000039040080448180402240c00011204010029010100008080400a404000051ec010078f500803c7a80001e3d0040001e8010030f381000479a000043cc800021e6200010f3080008798200023cc040011e6010030f3000018790040023c8000001e2010008f10000047380000a398040001cb020000e540000872900006394400031ca100010e504000472808000390020011c6010008e300000471204000388820001c4210000e2088000710240003880a0011c4040000e200800471000000385020001c2800000e120800070900000384420001c2200000e108800070840000384120001c2080000e102800470810002384020011c2000008120000140780000a0100000d004010060020000100081000000404002002010040010000200000400400000000
def c9_11:Cache:=bcb 9 36 6 340328448 155 0x839000009838e0000f838d00012838c80012838c40012838c2000f838c0800e838c0001c83800200a837c0804b837c08002837c0200a837c0004a837c0000a837008001837000001836e00001836d00001836c80001836c40001836c20001836c0a047836c08047836c08001836c03007836c02047836c00047836c00007806c00010805c000027ffc0001b7ff00000e7fec000077fdc000017f8c000167f800000e7f7c000087f6c00002705c000076fec080516fec000516fec000116fdc000056f7c0804f6f7c0004f6f7c0000f6f6e000016f6d000026f6c800026f6c400026f6c200026f6c080466f6c000466f6c000066f0c0000564ec00002647c00001646c00001640c0000063ec0000060840000d606c000085ffc000054c7c000064c0c0000e4bfc000064b9c0000b4b7c00000447c0000c446c00003440c0000943fc1000143fc0800a43fc0000243f00000043ec0800643ec00002439c00000438c08008438c00000437008000437000000436e00000436d00000436c80000436c40000436c20000436c08000436c00000406c00020405c0000540000000b3ffc0002b3fec0000c3fdc000053f8c0001c3f80080063f80000013f7e000073f7d000083f7c800083f7c400083f7c200073f7c080023f7c0000a3b8c080023b8400000377c00003306c08005305c000052ffc0800d2ff4000022ff0000002fec0804c2fec080042fec000482fec000082fdc080002fdc000022f8c0800d2f84000012f80000002f7c0804a2f7c000452f7c000052f70080012f6e000012f6d000012f6c800012f6c400012f6c200012f6c080432f6c080012f6c000422f6c000022f0c00000247c0000d24040000223fc00006208400006206c000031ff4000011c0c0000f0fec000030c0c000010b9c0000204800000f04100001104000000603fc00003038c00003038000002037c00002007000001000000002
def c9_9:Cache:=.nd 340000768 1 c9_10 c9_11
def c9_13:Cache:=bcb 9 38 7 892208128 155 0x2afcfe0000aa73f80042a9afe0002aa3bf8006ea8d00000eaa33f8001ea8afe0001aa03f8005aa7f00000ea9fbf80022a7cfe0002a9f0000002a7bfe0000a9ecf80002a7b1e0000a9ec380002a7b060000a9ec080002a7b000000a9ebf8000299afe0020a663f8001698d00000ba633f800ae98afe000ca623f8001697efe001ca5f800001a97dfe0002a5f4f8001e97d1e0008a5f438002297d060008a5f408001e97d000001a5f3f8002a68d00000199fc00000a67cfe000199b400000258b000105962bf8040658afe00019623f8000257d00010795f3f8040e57cfe000395f000000257b3e000095ec78000257b0e000095ec18000257b04010195ec08000257b00030195ec00040657b00000095ebf80c0657afe010195ebf8000656efe000395b3f8000a42afe00009073f8000241afe0000903bf8000240afe00008e6bf8001a38cfe00058473f8015a10efe00558433f800ae100fe002683f3f80029f0cff000d7bfbfc003551cfe000d543bf8001940cfe0001502df800053aafe000e4e73f8003539afe00064e2bf8000531dfe000d4c3ff8003530dfe00054c07f800152fdfe00014475f8003d10f7e00114435f800191017e000a43fbf8000d0fd7e00023c73f80158f0efe00553c38000058f0d7f00163c34f80048f0d1e00153c34380050f0d0600153c34080048f0cfe002b3c03f80098f000000143bfdfc0050eff3e000f3bfc780048eff0e00123bfc180048eff02000f3bfbf80070efd3e00073bf4780020efd0e00083bf4180020efd0200073bf3f80028d8b01000e362bf80638d8afe000e35f404002cd7cfe018b35f3f8002cd7afe00051473f8004450efe000f1077f8003441afe0008103ff8003440cfe0005102ff8000410cfe000703fbf8002002afe00300073f8015801afe0020003bf8015400e0000160035fc005800d7e000b0034f8004800d1e0015003438005000d060015003408004800cff000f0033f800ac00b7e0002002bfc000800afe000c0003f80098000000014
def c9_14:Cache:=bcb 9 38 7 2336751616 155 0x3a10000056e80800015721000000cc238000033080000009c040000003002000000c000000002ff4000000bfc0000002f8001000dbdc8040036e7e000001adc000003688e000005a200000012810000056a00800015680000002b9fd000009a7f000000a99f800003a40002000f8fc80800460000000027fc8000001f9e0000307e40000159f8e0000207e08000155f810200167e0400003df808100167e01000049f802000157e00400051f800800157e00100049f8002000b7e000000adf7f0000027df8080009f7e00000c7dd0000099f730200147dcc000039f728100147dc900003df722000127dc8400049f720800127dc810003df720200097dc8000071f710000027dc0080429f7000800a7dc0000429f7000000a7dbc080005f6f0081077dbc02001df6f0000017db9000005f6e2000017db8400005f6e0800017db8100005f6e0200017db802041df6e0080077db8000c1df6e0000077a38000031e8c0000037a00000025e7f00000a79f8000009e7c00000279c8000001e7100000879c0000001b8002000f6dc8080045b700200066dc000000db620000036d80080009a7e02010969f8000425a7e00000969f0000011a7002010969c0000425a7000000969b9000005a6e20000169b8400005a6e08000169b8100005a6e02010669b8080001a6e00010669b8000019a620000036980000011210000006480800003911000000c443800000d10200000943f800000909e000030424000015908e0000204208000155081020016420400003d080810016420200002d08040001242008000550801000144200200055080040012420008002d08001000f42000000ad0020000064000000004ff40000053fc0000004e8001000d39f8000020e020000053800000004df400000437c0000004c0200000e3000000010bf400000d2fc8000018bf00000012dc8040018a7e03001329f800062ca7e00000b29c00c0058a7000018d29c0000034a6e00000502380000040800000030008000038000000006
def c9_12:Cache:=.nd 2335178752 11 c9_13 c9_14
def c9_8:Cache:=.nd 892142080 20 c9_9 c9_12
def c9_0:Cache:=.nd 140509440 2 c9_1 c9_8
def cache9:=c9_0
def table10:List (List ℕ):=[[0],[1,2,4,8,16,32,64,128],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240],[31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248]]
def data10:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,32),(64,64),(128,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,33),(34,35),(36,36),(40,56),(48,0),(65,65),(66,67),(68,68),(72,72),(80,112),(96,0),(129,1),(130,3),(132,4),(136,8),(144,16),(160,96),(192,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,32),(37,39),(38,33),(41,57),(42,63),(44,48),(49,1),(50,3),(52,12),(56,0),(67,64),(69,71),(70,65),(73,73),(74,79),(76,64),(81,113),(82,115),(84,124),(88,96),(97,1),(98,3),(100,4),(104,24),(112,0),(131,0),(133,7),(134,1),(137,9),(138,15),(140,0),(145,17),(146,19),(148,28),(152,0),(161,97),(162,99),(164,100),(168,120),(176,64),(193,1),(194,3),(196,4),(200,8),(208,48),(224,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,32),(43,60),(45,51),(46,49),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0),(71,64),(75,76),(77,67),(78,65),(83,112),(85,127),(86,121),(89,97),(90,103),(92,96),(99,0),(101,7),(102,1),(105,25),(106,31),(108,16),(113,1),(114,3),(116,12),(120,0),(135,0),(139,12),(141,3),(142,1),(147,16),(149,31),(150,25),(153,1),(154,7),(156,0),(163,96),(165,103),(166,97),(169,121),(170,127),(172,112),(177,65),(178,67),(180,76),(184,64),(195,0),(197,7),(198,1),(201,9),(202,15),(204,0),(209,49),(210,51),(212,60),(216,32),(225,1),(226,3),(228,4),(232,24),(240,0)],[(31,0),(47,48),(55,8),(59,4),(61,3),(62,1),(79,64),(87,120),(91,100),(93,99),(94,97),(103,0),(107,28),(109,19),(110,17),(115,0),(117,15),(118,9),(121,1),(122,7),(124,0),(143,0),(151,24),(155,4),(157,3),(158,1),(167,96),(171,124),(173,115),(174,113),(179,64),(181,79),(182,73),(185,65),(186,71),(188,64),(199,0),(203,12),(205,3),(206,1),(211,48),(213,63),(214,57),(217,33),(218,39),(220,32),(227,0),(229,7),(230,1),(233,25),(234,31),(236,16),(241,1),(242,3),(244,12),(248,0)]]
def bottom10:=Zu 10 8 table10
def c10_3:Cache:=bcb 9 27 4 2097152 203 0x1c2018238401847080208e100063c200087840008f080001e0e0011c1804238300447060008e098003c120087822008f044000e086003c108007820800f040308e080311c100423820018f040021e080023c1000078180447030048e060011c0b0007814010f024011e048001c08c007811000f021001e040311c0803238100447020031e040043c080047810000f01c008e034051c0600a380a008f014000e026003c048007808800f0100c8e020091c0400c7808010f010011e020003c030023805034700a028e014003c0201a38040147008001e00e003c016063802c00f005018e00a003c01018780200c7004001e007011c00c0238010347002028e004011c006063800c047001018e002011c0038238006047000808e000e11c0018238002047000388e000611c0008238000e47000188e000211c0003238000447000078e0000d1c00012380001c7000028e000031c000021800007280800d480801a880001d080004a08000840800108080025008003980a02b300404e600801cc00001940501b280202c5004018980006120080923000164401024860005108020820c001641004208180061020089202009240280988040131005017200802e401000c8010131002006200202c400401880060310008062000c0c40010188001831000206200030c40004188000631000086200008c400009880000b1000006140000024000004400000840000104000020400044050010808002100400e200000830080304040120808004100601820000884000010408002080000408200001000020108000020000802200000400020048000008000800c0130014000002000200280040040330008001000802e00100080010030001806000200c00030180004030000606000080c0000c180001030000186000020c00003180000430000066000008c000009800000b0000006
def c10_4:Cache:=bcb 9 29 6 9470464 202 0x37bf300dbdf9006defc6036f7e201b7bf0c0dbdf8406defc1836f7e081b7bf020dbdf8086defc0236f7e00197bf007c9e18019470400ca17e004d03f002e7ff80173f7c00b9f9e005cfc700267df8028371400c1b7e0334dbf001a6618002310c00118060008be300045e980022f2c00397880248bc3000e5e0008d2f00006977e0608bbf000456080072904001140200089e100044e880022724001138301489c1000e4dfc04c26fe006127e00588ff000446f8002233c001118e00088bf402245f800821fc00b10be000884f0004423800220fc808907e002481f002c4078002201c0010ffe20447ff00123f780161f9c0010fbe10447df00123eb80161f3c1088f9e00247c702223e380081f1a0068f8a00347c401183e1808c1f070010f8301347c1009a3e080021f020660f8100307c001183e0000c1efe0260f7f00307bf60183dfa00c1efcc060f7e40307bf18183df880c1efc3060f7e10307bf06183df820c1efc0860f7e03307bf01183df804c1efc0060d7e002063f00022ff8001177c0008b9e00045c700022e0800116fc004098000044bf0000220000110fc000080000043ff00001f000010f7c00007a000043cf00001e600880f20000878e00003c500021e201880f10044078800043c301021e180010f000c4078002203c000101dfe0010efc0c0877e03043bf01021df80010b06024057f01202bf801011fc00107fe00083bf00041cf80020e3c0010707024038301201c180020e080410704000837f81201bfc0100dfc04806fe004037e01041bf00020bf800804fd004027e402013f00100628001030c040818201040c1000006040010300000817f00040bf601005fa00802fc060817e02040bf008205f8001027c00400fe402007f101003f80080114000808602040410082020800001020008080000403f800201fb00800fcc04007e402003f018201f808100fc020807e000402f001000f8808007c204003e00200050002001808100040208002000000080020000001
def c10_2:Cache:=.nd 9470208 1 c10_3 c10_4
def c10_6:Cache:=bcb 9 36 8 16777408 203 0xbb01f4001bb00f4001bb0074006bb0034006bb0024006bafff4006babff4000ba7ff4000ba1ff4000ba0ff4000ba07f4000ba03f4000ba01f4000ba00f4000ba0074000ba0034000ba0024000b9fff4000b47ff4000b41ff4002b40ff4003b407f4003b403f4003b401f4002b400f4001b3fff4005837ff40008280940108200940118200740118200340027c7ff40007bc0340087b80940117b00940117b00740117b00640037b00340037a80940077a80140027a7ff40007a00940077a00740077a00340017a001400279fff4002740074009740034002737ff400072fff4002729ff4000728ff40007287f40007283f40007281f40007280f4000728094001727ff400072009400172007400171fff400110fff404a0ffff400c09fff408209807400b09403400b091ff4009090ff40090907f40080903f40080901f40090900f400908fff402c088074000088014006084034000084004006081ff4000080ff40000807f40000803f40000801f40000800f400008007420608003410608001400608000400607fff420607fff410607fff400602fff408202807401b02403401b021ff4016020ff401a0207f40190203f40190201f401a0200f401601fff403c01c0b401601bff430d01bff400d01817400701809421201807400701801420d01801400d017ff4602017ff400201603400701404411201403400701400410e01400400e012ff4017011ffc013011ff40060117f4016010ff8012010ff4006010bf40160107f60120107f40060105f40160103f50120103f40060102f40170101f48120101f40060100f44130100f40060100e400d0100b400d01009420e01007420e01004c00201004410d01003410d01003400201002430e01002400e01001420e01001400e01000410e01000400e01000000e00fffc00e00fffa00e00fff800e00fff700e00fff600e00fff580e00fff500e00fff4c0e00fff480e00fff440e00fff430e00fff420e00fff410e00fff400e009ff4000008ff40000087f40000083f40000081f40000080f4000008074000008014006007ff4000004034000004004006003ff4000002ff4006002034000001ffc006001ff40000017f4006001034000000ff8006000ff4000000bf40060008340000007f60060007f40000005f40060004340000003f50060003f40000002f40060002340000001f48060001f40000001340000000f44060000f4000000074206000074000000034106000034000000014006000004006000000006
def c10_7:Cache:=bcb 9 34 5 212893696 202 0xa2fc800068bf10000a2fc200068bf06002a2fc1000a8bf00002a2cc000028b100000a2c0000028af80000a2bd000028af20000a2bc100068af00000a27c4000289f04001a27c0000680f040059ffc100027ff000009fbc400067ef080009fbc100067ef000019f8c000027e1000009f80000027df800009f7d000027df200009f7c400027df080009f7c100027df00000879c000021df00004843c000021070000083fc000160e700000837c0000202f00000809c0000201f000057ffc00005fef000007f9c00001fdf060017f7c000052bf00004479c0802d1df0200b477c0002d1c710000471c080151c70000046fc400011bf0200546fc000151070200b43fc0802d0ff0000b43bc400050eb02007439c400010e70a007439c200010e703007439c0801d0e700000438c000050e1000014380000050df80001437d000050df20001437c400050df0a007437c2001d0df03007437c0801d0df00007431c080010c70000042fc080010bf00000407c0001100f10001401c4000100708000401c0000100300001400400009000000023ffe00008fff400023ffc80004fff100003ffc20014fff020053ffc00014fcb020013f2408000fc8020003f1e08000fc7420003f1c88000fc70a0013f1c20000fc7030013f1c08004fc7000003f0c08000fc3000003f0408000fc1000003f0008000fc0000003efe08000fbf800003efd08000fbf400003efc88000fbf200003efc28004fbf080013efc0c004fbf020013efc00004a9f00000271c080189bf0200126fc000049a702000269c0000099f02000267c000008e702008237c0800c8df00003232c080048c708000231c0c0048c702001231c000008c3000002304000008c00000022fe000008bf4000022fc800008bf1000122fc0c0048bf0200122fc0000489f00000201c0801c7ff020031ffc0000c7e7100011f9c200087e7000021f8c000047e1000001f80000007df800001f7d000007df200001f7c400047df080021f7c080087df00002077c0001c1170001103fc180440ff0001103dc0001c0ef1000003bc000000e708000038c000000e1000000380000000df80000037d000000df20000037c4001c0df08007037c1801c0df0000700dc0003801f0600e007c0003801700006003c4000000f08000003c0000000710000001c200000030000100040000400000001
def c10_5:Cache:=.nd 212877312 1 c10_6 c10_7
def c10_1:Cache:=.nd 16777344 6 c10_2 c10_5
def c10_10:Cache:=bcb 9 34 5 554713088 203 0x29ff80005a4be0000692780000a47e0001a90f80000a41e000028ff80001a13e0000684780000a0fe0001680f80000a01e000027ff860019ffe000062178001887fe1803a1ff8000e87de000161ef80000877e180161df8000584de0006e11f86010847e0004211b80009845e1002211782008845e0002210f90001843e2000210f86007843e0000610790000841e2000610780001840e0000a1018000284020000a1000000283ff0000a0ffa000183fe400020ff8800083fe1c01a0ff8600683fe1001a0ff8200683fe0001a0578001080fe1801e03f8000780be4000a02f8800180be0000a02790001809e2000a02780002808e0000a0218000280820000a02000002807f0000a01fa0001807e4000601f88002807e1801e01f80007647e0000584f80000611e0000183f8000060be0000182780000607e0000176f800005d9e0000175f800005cfe0000172f800005c9e0000171f840005c7e000011ff8000944be1005511f84015447e0005510f88000443e100190ff8800043fe100190ff80006413e1004d03f8401340fe0004d02f9400740be4000102f8800040be1001d02f80000409e20005023800024086000090208000240800000901fc0002407e8000501f94007407e4001d01f88001407e1001d01f80007403e4000100f84001403e000010038000040060000100080000400000000fffc00003ffe80000fff880003ffe10004fff800013dbe1001cf5f840073d7e0001cf4f900003d3e20000f4f800003d1e20000f43800023d060000cf40800033d000000cf3fc00023cfe80004f3f900053cfe20000f3f800053cbe10004f2f800003c7e10004f1f800013c4e10000f11840003c4210000f10040003c3f10000f0fa40003c3e50004f0f900003c3e10004f0f800003c0e10000f03800003c0610000f01800003c0210000f00800003c0010000f00000003bff10000effc00003bfe90000effa00003bfe50004eff900013bfe10004eff80001083e0001c1df8000604be0004410f8400e043e000140ff9000003fe200080ff8400903fe000240ef8400203be000000df90000037e100080df80002013e000440378800100be5001802f8400c00be0001801f94000007e4000001f8e001007e2000401f84006007e0001800f90001003e2000000f84003003e0000400780001000e000040018000100020000400000001
def c10_11:Cache:=bcb 9 38 6 1077149696 202 0x9460000006517800001945d000006517200001945c400006517080001945c100006517010048945c040006517004008945c00012251700000891cc00001a457000014914c00000a43b00002290e000004643700000890cc00000641f00001c907000004641b000009905c00000a05300000980dc04015603700005580dc000056033000006806c04014e01b000053806c00004e0180100478060040002018000047806000001e017800001805d00000a017200002805c40000a017080002805c10000a017010047805c040002017000047805c00001dfff0100477ffc00011dfff0000077d6c000005d77000002756c000005d5700000174fc000001d370000007174000045c57010002715c000025c3d00000670ec040005c3b0000065d6c00001d73f0000115cec00001d72300000e5c6c00000157700000a556c000039557010007555c00000d53f00000b54ec08000553b01000c54ec00000953800000054dc04001d537000002548c00000151f01000a547c0000015180100005460000001517800000545d000001517200000545c400001517080000545c100001517010000545c00000147300000c516000001d45700002c514c00001943c00000d50ec0000f143701000250dc000039433000006507c0000a141c010007507000000541b800008506d00002541b200009506c40002541b080009506c10002141b010002506c00003131f0100024c7400000121b000003415c04001d05300000640ec04004503900000240e000000103701004e40dc04001503700004940dc00002503301004240cc04000103300004240cc00000901f01001140740c000501d0000c1407400000501c010046407000010101c000000406c04013101b010006406c00011901b0000064060040005018000000405e000005017400001405c800005017100001405c200005017040001405c04010d017010001405c0001090170000023ffc040114fff0000403ffc000000ffb000000356c000040d3f00000734f4000008d3b000007317400001cc5700000330e4000004b3f0000132c8c00001c8370000031cfc000004723000002157000004c54000001514f000001c53b000003149000003451f000003147000000851b010002146c00000845800000110f000000843800000110dc00000441b00000010600000004170000000c7c08004403b01000000e400000803801005000e0000144038000011007c04000001d030008007400030c01d000003007004014401c0000510070000044019000001006004011c018000047006000001c017010042005c040000017000042005c000008000000009
def c10_9:Cache:=.nd 1075840000 0 c10_10 c10_11
def c10_13:Cache:=bcb 9 41 8 3566470144 202 0x2a937f80045548c040011aa45fe0004551eff00006a857f80039541c040011aa0dfe0004d502ff0000aa8080800015403fc0000a9fefe000054ff3f00002a7f8f8000153fc3c0000a9fe0e000054ff0300002a7f808000153fbfc0000a6b5fe0006533f010001e99f7f800594cebfc0006a646020006d322ff000f29907f800054c7bfc000ea635fe00035306ff000a2982808000f4c13fc0002a606fe000453033f000269818f800134c0c3c0009a6060e0004d303030002298180800034c0bfc000c9a46020000cd07010000a6818080003340bfc000199c60200004b3aff0000258f808040d2c7bfc0201963dfe0000cb1aff0000258180804112c0bfc02039605fe0001cb01010000257fbf800012bfcfc000095fe3e00004aff0f0000257f83800012bfc14020195fe0600004aff010180657f80804032bfc04000095fdfe0300cafeff0080657f7f800032b9c04020795cdfe0101cae6ff0000e57180800052b8bfc000290bdfe00004842ff0000241f7f80001209bfc0000903dfe0000473eff0001e3917f8000d090bfc0082844dfe00414222ff000f21057f8007d080bfc000c803dfe00013f1eff00045f118000022f81c0000117a05fe0009aa42ff000415137f8000ea10ffc0007507dfe0000a822ff0000540fff800029d7bfc00124eb5fe0002a742ff0004539f7f8000e9c7bfc00014c89fe0008a628ff000453127f8000c988bfc00064c19fe0003a604ff00005121ff80026889ffc00154447fe0003a20bff000351037f80006880ffc00023c85fe00411e26ff00208f128080036789000001b3c46fe000b1e233f00068f118f80032788c3c00193c460e000d1e230300058f117f80078782bfc003e3c1202000c9e080000064f03bf80026781cfc00173c0e3e000b9e070f0005cf03838002e781c0c00133c0dfe00141e037f00020f019f80012780c7c00093c061e00049e030700024f018180010780bfc000c3bd6fe00039deb3f00024ef58f8001077ac3c00083bd60e00049deb030001cd8f81000226c7bfc0311363dfe00089b030200038d817f8061c6c0bfc000e35fdfe00030a42ff000545137f800262113fc0011107dfe00048828ff000444117f8000c2083fc00010445fe00040206ff000241027f80000017bfc004a0085fe0041003eff000b00137f80104009404001b004800000d8023ff00034011bf8002c008cfc001a00463e000c80230f000640118380034008c0c001600460000090022ff000f000fffa001c007ffc0002003e000086801f000000800f7fa001c007bfc010e003dfe0007000aff000f800480800320020000019000ffe000580077f0004c0039f8002e001c7c0017000e1e000b8007070005c0038180026001c000011000dfe00140003ff40030001800021a000c0000020005fe80060002ff004300017f800180000000001
def c10_14:Cache:=bcb 9 41 8 9288286208 202 0x3a800000105d390000082ca0000000761fc000003b0f000000178400000000c1c800000060e0000000306400000018300000000bfc0020008dfc40100046eee00000036310080007af8000000851fc000001a8f0000000b4400000082a1c800004150e000000f2864000007d430000000c9bb8000008c8e0020004e462010002b140000000b89c8000005c0e0000000a06200000010304000000803800002540000000209ffe0000058ff900000827fc404000dbfe20000049ff08080036ff820000167fc080000d3fe02000065ff00800032ff8020001a7fc008000b3fe00200035ff00000078ff7802000d7fbc0000013fdc0200839fee0100004ff7002000e7fb80001073fdc0000039fe4000007cff180800197f8c000008bfc50100065fe24000026ff110000177f8840000bbfc4100005dfe2040002eff101000137f88040005bfc400000a1fe1004001aff080000027f800401063fc00080031fe00000418ff0000000c7f7c040000bfbe0080021fdf0000002fef20000017f78800000bfbc2000005fde0800002fef02000017f78080000bfbc0200821fde0100002fef00200087f780001043fbc0000021f0c0000014f7f000000e7bf0000001bde0000002deef0000018f7700000027bb00000013dc40000001ee10000014f7000000006fc0040009b7c40200055be0010000edf000000036f50040006b7a4000000dbd00100004d7e00000046bb8040105b5dc000082daee0000016d7600000056b80040105b5c0000082dae00000016d6f80802076b7c04000035be000081dadf000000ed6f20000016b78800000b5bc2000005ade0800002d6f02000016b780c0103b5bc0400005ade0100c0ed6f00802076b7804000035bc000181dade000040ed6f00000076b4800000235a00000015280000000e939000001146380000052300000003917e00000068b9000000b45b8000001221c000012910c0000018880000008243fc040005a1fe000001d0fe808001687f400000743f9000004a1fc40000250fe100001087f040000843f8100004a1fc04000250fe010000e87f004000743f800001621e400002090f10100036878800001243c202000da1e100000350f0400002c878100001a43c040000ca1e010000650f00400034878010001643c0040006a1e001000490f00000078839000000741c0000000a0c80000019060000000277800400113bb80000049dc00000018e72000000c738000000139900000029cc00000004cee0000002670000000331c800000918e00000014c6400000226310000007318000000097c4010001cbe0000000657700c00182bb800018715dc0000038ae0018003657000003102b8000000815bc00000180fe0000002078400000703c004000101e0000000c07200000220380000007019000000700c0000000000e000000c0000000014
def c10_12:Cache:=.nd 9287237632 2 c10_13 c10_14
def c10_8:Cache:=.nd 3566469376 8 c10_9 c10_12
def c10_0:Cache:=.nd 554704896 1 c10_1 c10_8
def cache10:=c10_0
def table11:List (List ℕ):=[[0],[1,2,4,8,16,32,64,128,256],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480],[31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458,460,465,466,468,472,481,482,484,488,496]]
def data11:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,32),(64,64),(128,128),(256,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,33),(34,35),(36,36),(40,56),(48,0),(65,65),(66,67),(68,68),(72,72),(80,112),(96,0),(129,129),(130,131),(132,132),(136,136),(144,144),(160,224),(192,0),(257,1),(258,3),(260,4),(264,8),(272,16),(288,32),(320,192),(384,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,32),(37,39),(38,33),(41,57),(42,63),(44,48),(49,1),(50,3),(52,12),(56,0),(67,64),(69,71),(70,65),(73,73),(74,79),(76,64),(81,113),(82,115),(84,124),(88,96),(97,1),(98,3),(100,4),(104,24),(112,0),(131,128),(133,135),(134,129),(137,137),(138,143),(140,128),(145,145),(146,147),(148,156),(152,128),(161,225),(162,227),(164,228),(168,248),(176,192),(193,1),(194,3),(196,4),(200,8),(208,48),(224,0),(259,0),(261,7),(262,1),(265,9),(266,15),(268,0),(273,17),(274,19),(276,28),(280,0),(289,33),(290,35),(292,36),(296,56),(304,0),(321,193),(322,195),(324,196),(328,200),(336,240),(352,128),(385,1),(386,3),(388,4),(392,8),(400,16),(416,96),(448,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,32),(43,60),(45,51),(46,49),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0),(71,64),(75,76),(77,67),(78,65),(83,112),(85,127),(86,121),(89,97),(90,103),(92,96),(99,0),(101,7),(102,1),(105,25),(106,31),(108,16),(113,1),(114,3),(116,12),(120,0),(135,128),(139,140),(141,131),(142,129),(147,144),(149,159),(150,153),(153,129),(154,135),(156,128),(163,224),(165,231),(166,225),(169,249),(170,255),(172,240),(177,193),(178,195),(180,204),(184,192),(195,0),(197,7),(198,1),(201,9),(202,15),(204,0),(209,49),(210,51),(212,60),(216,32),(225,1),(226,3),(228,4),(232,24),(240,0),(263,0),(267,12),(269,3),(270,1),(275,16),(277,31),(278,25),(281,1),(282,7),(284,0),(291,32),(293,39),(294,33),(297,57),(298,63),(300,48),(305,1),(306,3),(308,12),(312,0),(323,192),(325,199),(326,193),(329,201),(330,207),(332,192),(337,241),(338,243),(340,252),(344,224),(353,129),(354,131),(356,132),(360,152),(368,128),(387,0),(389,7),(390,1),(393,9),(394,15),(396,0),(401,17),(402,19),(404,28),(408,0),(417,97),(418,99),(420,100),(424,120),(432,64),(449,1),(450,3),(452,4),(456,8),(464,48),(480,0)],[(31,0),(47,48),(55,8),(59,4),(61,3),(62,1),(79,64),(87,120),(91,100),(93,99),(94,97),(103,0),(107,28),(109,19),(110,17),(115,0),(117,15),(118,9),(121,1),(122,7),(124,0),(143,128),(151,152),(155,132),(157,131),(158,129),(167,224),(171,252),(173,243),(174,241),(179,192),(181,207),(182,201),(185,193),(186,199),(188,192),(199,0),(203,12),(205,3),(206,1),(211,48),(213,63),(214,57),(217,33),(218,39),(220,32),(227,0),(229,7),(230,1),(233,25),(234,31),(236,16),(241,1),(242,3),(244,12),(248,0),(271,0),(279,24),(283,4),(285,3),(286,1),(295,32),(299,60),(301,51),(302,49),(307,0),(309,15),(310,9),(313,1),(314,7),(316,0),(327,192),(331,204),(333,195),(334,193),(339,240),(341,255),(342,249),(345,225),(346,231),(348,224),(355,128),(357,135),(358,129),(361,153),(362,159),(364,144),(369,129),(370,131),(372,140),(376,128),(391,0),(395,12),(397,3),(398,1),(403,16),(405,31),(406,25),(409,1),(410,7),(412,0),(419,96),(421,103),(422,97),(425,121),(426,127),(428,112),(433,65),(434,67),(436,76),(440,64),(451,0),(453,7),(454,1),(457,9),(458,15),(460,0),(465,49),(466,51),(468,60),(472,32),(481,1),(482,3),(484,4),(488,24),(496,0)]]
def bottom11:=Zu 11 9 table11
def c11_4:Cache:=bcb 9 23 4 8388608 179 0x100040a0006140008280008500008a00009400002700010d0001190001b0040760040eb0001140201a801034c000890100d20041a20402440086840089058002080124100008100090100120180240200480301d0040120060740080e800c090010120018240020480030900041200042400044800049000011c000834000660081cc008396000428040650020c9010112004322004442c0008400910800020800440800880c011010022018044020088030390040220060e40081c800c110010220018440020880021100022200024400008700040c010718010e280408500218900221160002200484400008400210400420600840801080c021010042018084020108030710040420061c400838800c21001042001084001108001210000418021c300238500220960001200482400004400208400410600820801040c020810041018082020104030208040410061c200810400c708010e100108200110400120800040c009c158000280110500000900041100082180104200208300410400820601040802080c041010082018104020208031c10040820047040042080044100008140010200ce04000405c0100b0020120040200600400100400700600e00801c00e0380180700200e00381c00603800807000e0e00181c0020380038700060e00081c000e380018700020e00031c0004380006700008e00009c0000b800007
def c11_5:Cache:=bcb 9 26 4 8650784 178 0xefff85fbffe07a03f81242fe01904380e403e018fff9823ffe00883f81202fe01804180e003e027fff981fffe007c3f811e2fe01784080de03e0277ff981dffe00763f811d2fe01744000dd03e0273ff981cffe00733f811cafe01723fc0dc83e0271ff981c7fe0071bf80dc4fe83710f809c3fe6070ff801c2fe42708f809c1fe62707f805c13e027045809c10e027042809c106027041009c102027040409c10002703fe09c0ff02703fb09c0fe82703f909c0fe02700f821bffee26fff989bffe426fff809807e03581f805507e01521f805447e01509f805408e02500781d207e04402180d001e023c1f810e082033807808d87e04342000cd01e02331f810c87f033207808c67e04311fa0cc41e02309f90cc21e013025808c08e023022808c086023021008c082023020408c08002301fe08c07f02301fb08c07e82301f908c07e12301f808c02e072fff844bffe0127ff8208ffe0421ff81083fe04207f80c800e07200181c6ffe03180380c60020215ff80c500e0314000084bfe03120380c47ff02117f80c440e0310ffa08420e02107f90840fe21102b808407e12101f804403e011007804401607100381c400a011001804400401100080440010110000043fff810fffc043ffec10fffa043ffe410fff8843ffe110fff8042ffe0809ff81023fe04087f80c200607080081c17fe04040180c10000302ff81008060301ffc0c05fe04010180c03fe83008180801fe43003f88800ae00001f848007e00000f808001e02000581c000e02000281c00060700010080002020000408000002
def c11_3:Cache:=.nd 8650776 2 c11_4 c11_5
def c11_7:Cache:=bcb 9 30 5 12582915 178 0xc03fff8700fffc1c03ffe8700c00a9c03000a700bffa9c02bfe87009ffe1c023ff07008ffa0c022fe870087fa1c020fe8700802a9c02004a700800a9c0200007007ffe1c01fff07007ffa1c01efea7006ffa9c019ffa7005ffe9c013ff07004ffa0c012fe870047fa1c010fe870040129c01000a70040001c00fff87003ffc1c00ffe87003dfa9c00efea7002ffa9c00a01a70027fe9c009fe870020069c007ffa7001ffa1c006fe870015fc9c0057e870013fc9c0040187000ffc9c003fe87000e009c0037ea7000c089c0030027000bfa9c00201a70007fe9c001fea70005fc9c0017ea70003fc9c000fea700037a9c000bea70001fa9c0006ea700017a9c0003ea70000da9c0002ea700007a9c0001aa700005a9c0000ea70000329c0000aa700001a9c00004a700000a9c00002270000069c00000a70000009bfffffa6fffffc9bffffea4fffffb63007fec0a00ffb023fffea487fffac20fffeac81fffaa203ffeac807ffac200ffea4602ffb3180000205ffffa81407fe8c481ffa41107fe90421ffa41047fe90409ffa31017fea04027fed1001ffa04007fa81000018c3ffffa30c03fea0280ffa30903fe90220ffa40843fe90208ffa40813fe8c2013fcd0800ff1c2003fa705fffebc13fffa2047ffe8c10fffa3041ffe8c103ffa204007eac0bfffae027ffe8c08fffa4021ffe90083ffa302003eac05fffad013ffe8c047ffa4010ffe8c04007aa00bffeb4027ffa3008ffe8c02003aa005ffeb8013ffa2004006a800bffaf002002ac004002b000efea0002ffa80009ff9c001ffe700057e8c0013fc80003ff20000ffa30003001c000bfa70001ff9c0007fa70000ff1c0003fa70000be9c0001fa700005e9c0000fa700002e9c00007a70000169c00003a700000a9c00001a70000049c00000a70000009c0000007
def c11_8:Cache:=bcb 9 26 4 37781520 178 0xfe7fc27f9df0ffe5fc3ff93f2efe3fcbbf8af02fe27c7ff87f1ffe1fc0bf85f3efe17c3bf83f2efe0fc3bf81f1efe07c3bf8170efe03c3bf80b0efe01c3bf8050efe00c3bf8020efe0043bf8008efe0003bf7ffcefdffe3bf7ff4efdffcfbf7ff2efdffc7bf7ff0ede5fc2777ff39ddffc2737ff01c5ffc0707ff01bfffc06fbff01bedfc26f9ff01be5fc26f87f01bdffde6f7ff39bdffc26783f019dffc02383f018dffc02183f0185ffc02083f0181ffc02003f017fffc01fc3f017effc01fb3f297e8fc05f9ff007e5fc05f93f697e4fca5f93f017e3fc05f83f697e0fca5f83f097e0bc05f7ff617dffcc5f7ff015e27c65781f195e07c25381f014607c05081f014007c04fc1f013e87c04f8af193e27c64f87f113e1fc04f82f193e0bc24f81f193e07c24f7ff113dffc04d7ff092e03c24b807092dffc24797f011e3fc84787f111e1fc00785f011e0fc04781f011e05c24780f091dffcc477ff211dffc4477ff0119ffc245807091600c2457ff090e5fc0438ff210e1fc44387f000e17c04383f010e07c043817090e02c243807090dffcc437ff210dffc4437ff010bffc242803090a0042427ff09065fc0418ff21061fc44187f000617c04183f010607c04180b09060142418030905ffcc417ff2105ffc4417ff0104ffc2410010904000240fff09025fc0408ff21021fc44087f000217c04083f010207c04080509020082408010901ffcc407ff2101ffc4407ff01017fc2404000900ffe2403ff09005fc0400ff21001fc44007f000017c04003f010007c040002090000224000009
def c11_6:Cache:=.nd 37781507 1 c11_7 c11_8
def c11_2:Cache:=.nd 12582914 7 c11_3 c11_6
def c11_11:Cache:=bcb 9 32 7 41959424 179 0xdfe00210dfe00190dfe00110dfe00090dfe00010d3e00000d1e00000d0e00000d0600000d0200000d0000000cff00000cfe80000cfe20107cfe20007cfe00300cfe00000cbe10007c7e40000c7e18007c7e10007c7e00000c5e00007c3e40000c3e08007c3e00000c2e02007c2e00007c1e40000c1e0c007c1e06007c1e04007c1e00000c1a00007c1602007c1601007c1600007c0e40000c0e06007c0e03007c0e02007c0e00000c0c00007c0a01007c0a00807c0a00007c0640000c0603007c0601807c0601007c0600000c0500007c0400807c0400407c0400007c0240000c0201807c0200c07c0200807c0200000c0100407c0100207c0100007c0040000c0000c07c0000607c0000407c0000000bff80107bff40000bff00607bff00207bff00000bfea0107bfe80307bfe80107bfe80000bfe58000bfe50087bfe40087bfe40000bfe20107bfe20007bfe18007bfe10087bfe10007bfe0e007bfe0c007bfe08007bfe07007bfe06007bfe04007bfe03807bfe03007bfe02007bfe01c07bfe01807bfe01007bfe00e07bfe00c07bfe00807bfe00607bfe00407bfe00307bfe00207bfe00107bfe00087bfe000073fe0005c2fe8001e27e4001e23e0001721e0001c20e0001c2060001c2020001c2000001c1ff000171fe0003617ec001c17e0018f17e0000f13e8000211e8000210e800021068000210280002100800020ff800080fea01150fe800080fe2010f0fe2000f0fe003020fe000020be4000809e4000208e4000208640002082400020804000207f4000207e5009507e4000807e1008e07e1000e05e0001a04e0000204600002042000020400000203f0000203e0801403e0000902e0001a02600002022000020200000201f0000201e0401401e0000a0160001a012000020100000200f0000200e0201400e0000a00a0001a0080000200700002006010140060000a0040001a00300002002008140020000a0010001a000004140000000a
def c11_12:Cache:=bcb 9 37 8 71303180 178 0x38bfffe801c4013f401e2007fa00f0ffffd004b7fffe82c3fffff46a1dffffa0888ffffd2e04401fe81a21007f40d103fffa05880fffd02c403ffe814200fff40a1003ffa050800ffd02c4003fe8161fffff43a0f80bfa0387bfffdc1c3dfffe80e1e013f6070f007fa0007800fd81c3c007e80e1dffff4000e804fa8387401fd0003a003ea0e1d001f4070e5fffa03872003d01c38fffe8001c5fff4070e2003a03870fffd000385ffe80e1c20034070e0fffa000705ffd01c38200280e1c0fff4000e05ffa03870200101c380ffe8001c05ff4070e01ffe038700ffd0003803ff00e1c01ff4000e00efa0387005fd01c38027ec0e1c00ff6070e004fa8387001fd41c3800fe8001c005f7070e002fa0387000fd81c38007e80e1c001f5070e000fa03870005d01c38001e80e1c000b4070e0003a03870001501c38000680e1c00024070e0000a03870000301c38000080e1c00000070dffffe0386ffffe01c37fffee0e1bffff6070dffffa8386ffffd01c0ffffe9720600ff42002803fa10011fffd068087ffe83e041fff41e0207ffa0f0101ffd0780807fe83e0401ff41a01ffffa2800c05fd06805fffee1e02ffff40f01407fa0000903fd0000441fe8000210ff40001047fa0000813fd0000405fe81002013f61501007fa0400800fd83c04007e81e01ffffa0200ffffa0100601fd0200280fe80001207f40000883fa0000421fd0000208fe80001027f40000804fa8a80401fd02002003ea2001001f410005fffa0d8027ffd000011ffe8000087ff4000041ffa0000207fd00001001e82c007fff407002fffa0d0013ffd000008ffe8000043ff4000020ffa00001001d054007ffe80e002fff41a0013ffa000008ffd0000043fe800002003415000fffa038005ffd0680027fe8000011ff400000800a0a8003ffd01c0017fe8340009ff40000040020a8001ffd01c000bfe8360003ffc150001ffa0380007fe0580003fe80e0001df40f0000bfa0780004fd8400001fec200000af40200004fa8780001fd43c0000fe80400005f71000002fa0800000fd84000007e82000001f51000000fa08000005d04000001e82000000b410000003a080000015040000006820000002410000000a080000003040000000820000000010
def c11_10:Cache:=.nd 71303176 16 c11_11 c11_12
def c11_14:Cache:=bcb 9 35 5 547364864 178 0x21fff0000c3ffc000187df880050f9f100061f1e2000c3e1c400187c1880030f81100061f002000c3dfe000187bfa80050f7f4000a1efe300143dfc400287bf800050f3f100061e7e0000c3c7c4000878f800010f0f100021e1e000043c1c40008783800010f03100021e06000043c0440008780800010f00100021e00000043bfe0001877fa80050eff4000a1dfe300143bfc4002877f80004b07f000215dfe60042bbfc0008513f80028a0ff3005141fe000a281fc00084fffc00009fff400013ffe000027dfe00004fbfa00009f3f000013e3e000027c3c00004f83800009f03000013e02000027c0000004f7fc00109eff400213dfe600427bfc00084a3f8002292ff3004525fe0008a4afc0007493fd000e927f5001d24fe0003a47fec00748ffc000091ff4000123fe0000245fe000048bfb800e917f40001227e0000a447c000148878000291070000522060000a4404000148800000290ffb001d21ff4003a43fe0007487fb800e90ff5001d21fe8003a43fce007487f9800e90ff0001d20fe000023ffe000047ff800008f7f400011e7e000023c7c00004787800008f07000011e06000023c0400004780000008eff800011dfe800023bfcc000477f80000867f0002509fe6004a13fc0009425f8000e83ff00001067e000120c7c000341878000683070000d06060001a0c04000241800000282ff3801905fe0003209fc000140ff8000080ff3000501fe0000887fc0000103fa000e1fffa004c3ffe000007bfe80140f7fc00281eff700083dfe800104ffc0000093fa001211ffa005023fe0000043fe8014087fc002810ff7000c21fe800183ffe800807ff900040fff000001efe000083c020008077fe00100effa00201dff000403bfd0022077fa00020eff300081dfe400103bfc00c2077f800c40eff000881dfe0001017fc0000023fa000e043f00000083e00000103c00000203800000403000000802000001000000001ffd001602ffa002c05ff000580bfdc002017fa000401ff2000803fe0000003fc8002007f80004003f00000003e00000003c000000038000000030000000020000000000000
def c11_15:Cache:=bcb 9 34 4 1119879680 178 0xbfc000006fe000000bf7ff8002fd004001bf3ff8002fc004001bf0000006fbffe0015640000155800000555fff80153d00000d4f00000353bffe00d4e80380013900e0004e4018001390000064e3ff8001387fe0004e0ff8001381fe0004e03f80013807e0004e00f80013801e0004e0038001380060064e000001937ffe0064840000352000000d47fff80351e00e0014760000211d00e0004740200211d0060004740040211d000008473ff80011c7fe001470ff80051c1fe0014703f80051c07e0014700f80051c01e0014700380051c0080084700180211c0010084700000211bffe0084640380011900600046400000118ffe000461ff8001183fe0004607f8001180fe0004601f80011803e0004600780011800e0004600180011800000045fff80010500000541000001503ffe00540803800501800006404038001010080064040180010100100640400001900ffe000401ff8005003fe0024007f8009000fe0024001f80090003e0024000780050000e00040002001900006006400004019000000063ffff8018f98000013e5000000f92000003e4400000f90800003e4100000f90200003e4004004f90000013e3ff8000f88000003e1ff8000f84000003e0ff8000f82000003e07f8000f81000003e03f8000f80800003e01f8000f80400003e00f8000f80200003e0078000f80010013e0000004f7fff8013dfffc004f7ffec013dfffa004f7ffe6013dfff9004f7ffe3013dfff8804f7ffe1813dfff8404f7ffe0c13dfff8204f7ffe0413dfff80045500000015000000053ffe0000e400001c380000010dfff8004350000000d3ff8000347fe0000d0ff8000341fe0000d03f80003407e0000d00f80003401e0000d000000033ffe0000740000241c00000306fff800c1a00e001067ff8004198000010640380001900600006400400419000001063ff8000187fe000060ff8000181fe0000603f80001807e0000600f80001801e000060038004180060000600040041800000105fff800414ffe00005000000013ffe00000400002000000003
def c11_13:Cache:=.nd 1119879168 3 c11_14 c11_15
def c11_9:Cache:=.nd 547361792 1 c11_10 c11_13
def c11_1:Cache:=.nd 41951236 20 c11_2 c11_9
def c11_19:Cache:=bcb 9 35 5 1929379840 179 0x17d0000002f8004000df0000001bda0100017b2020002f62040005ec208000bd82100017b0220002f60240005ec008001bd20100017a4000002f44040005e8800000bd08100017a1000002f41040005e8200000bd02100017a0400002f40440005e8080000bd00900017a0100002f4004000de8000001558000012a9002001d520000002a0020000540020000a8002001d50000003a740000154dc0200049b00a00193600400826c0000064d00500009a00800013400e0012680100024d00100149a0000029320040012640000004c2000000982000001302000002602000004c0200000980200001300200002600200004c00200009800200093000000123c00001546c0200028d40000091a4000012344000024684000048d04000091a04000123404000146805000e8d00200391a000003a300280004600400008c007000518008000a3000800746000000e8b802000d16010000a2c0100004580180068b002000d16000000a2a0100014540000028a400000514400000a284000014504000028a040000514040000a280600024500800028a00c0009140100002280100224500200028a0030009140040012280000c24500000c48a0000089140000012250000004490000008910000011210000022410000044810000089010000112014000224008001448000000884000001104000002204000004404000008804000011004000022004000044005000088008000110004000a200000013f801000c7e0020000fc0000001f50080013e90100027d1020004fa1040009f41080013e81100027d0120004fa0140009f40200013e80200007d0020004fa0000009f20100003e40000007c4020000f88000001f08080003e10000007c1020000f82000001f02080003e04000007c0420000f80800001f00880003e01000007c0120000f80200001f00280003e00400007c0040000f80040001f00000000e80000001c80000003800000283e0040060780000000e80300181d00000003800c00607000800c0e00000181a0000000320000000600000000180100180200000000200c00600400000000003001800002003000000006
def c11_20:Cache:=bcb 9 35 5 2730491904 178 0x238007003c7000c0078e001000f1c001001e38000003c6e0000018d80000011a4000002344000004684000008d04000011a0400002340400004680400008d00180031a000000623000009c4000c0088800000110fc00002a1f40000243e40000487c4000090f84000121f04000243e04000387c0500050f805000a1f004004c3e0040098780580050f008000a1e008000c3c00c00987800c0050f001000a1e00000143a0200018740380030e804000a1d006003c3a0080018740000050e403000a1c80000143880c0028710000050e103000a1c20000143820c0028704000050e043000a1c08000143808c0028701000050e01300061c020000c3802c0018700500030e00800061c00e0014380140028700200050e00380221c0060044380080088700080110e00000213e00000027a0000004f000000291802000122006000244000000484000000900030001200040002400000004780000008e80000011c0100002380080004700000008380200010600600020c000000414000000820030001040040002080000004000000007f8020000fe0060001fc0000003f40100007e8000000fc0060001f80080003f00000002d002002c580040058b000000b0f80100321e00200643c00000c8740200000e80200001d002001c3a0000000720100000e20000001c2000000382000000702000000e02000001c0200000380200000700200070e00200001c002001c3800000384400801708001002e10000005c1e01400403c0200000780200000f00200201e00000003a0100010720000040e20000081c2000010382000020702000040e02000081c0200008380280080700400100e00400041c0040040380000080680400000d00400001a0040008340000000620000000c2000000182000000302000000602000000c0200000180200000300200010600200000c00200041800000080c008009010010012020000024020140030040200000080200000100200180200000000201000000200000400200000c002000018002000030002000060002000080002000080002800600004000c00004000000004003000000006
def c11_18:Cache:=.nd 2728395776 1 c11_19 c11_20
def c11_22:Cache:=bcb 9 39 6 3326087168 178 0x27481e00004e901c00009d201800013a40100002747fe00004b9ffc00078837f80041103ff6004e207fe0009c39ffc0008872ff800050e4ff0000a1c7ff0001438ffc0008810ff8000d005ff00021ffffe0001bfa7fc00077f1ff80006fe1ff00005fbffe00013ba7fd0017773ffa002eee7ff0005dd97fe0004af7ffc0003573ff80002acbff0000958ffe0000a413fc00174747f800328e4ff000211c8000001238ffe0002471ff800068ccff00041190000001231ffe0003463ff800068c4ff80009189fe40012313fc00024623f800028c43f000011883e000023103c000046203800008c40300001188020000230ffe0002461ff900048c3ff00009001fe00009f93fc00023f07f800027dfff00004f91fe00001f0ffc00003e07f800007bfff00000d9bfe00001b20000014363ffc00066b1ff00000d53fe00000f8ffe00001f1004000e3e1ff003087c3fe00010f83fe00531f07f800a83e0ff000507bfff00000f1ffe00001e300400123c5ff0030c78bfe00018f13fe00541e27f800a83c4ff00050787ff00000f07fc00011e0bf800103c0ff80120781fe00240f03fc00081dfffc00843bfff8000077ffe60010efffc00421dfff800043abff800007540100038ea7fc00c21d4ff800043a8ff8012c751fe00258ea3fc000b1d43fc00003a83f800007503f00000ea03e00001d403c00003a803800007500300000e8ffe00001d1ff80004303ff000045cffe00008b8ffc0001090ff80000120ff0000023ffe0003041bfc8008082ff80002104ff6001c209fe0000040ffd8007081ff9000e103ff0001c203fe00000403fc000007fffb00020ffff000041d5fe400383a7fc00010747f800000e7ff600181cffe4003039ffc00060717f900020e1ff200001c3fe00000383fd80010707f800000dfff600041bffe4000837ffc000101f7f8001203bff60024077fe0004808bfc001d00fffb002201fff0004403dfe00030077fc000000e3f8000001c3f000000383e000000703c000000e038000001c0300000038020000006ffd800600dff8000c006ff00080007fec009800ffc0013001bf80014002ff40024005fe4004800bfc00090010000002001ff80000003fec0040007fc00010008000000000ff80004001fec0040003fc00010003f800040003f000080003e000100003c0002000038000400003000080000200008000000000
def c11_23:Cache:=bcb 9 40 7 8598585344 178 0x801e000009800200000180000000027fff0000037ffe8000037ffe4000037ffe2000037ffe1000027afe0000016bde0000026afe0000016ade0400016ade0000016a2e0000006a1e00000069ee00000069de00000063ee000009630e00001562ee00000662de04000262de00000a62ce000000620e040000620e00000761fe04000161fe0000075afe0000005a1e00000041de0000003afe0000083a360000143a1e0300143a1e00001439fe04000839fe000008393e000011390e00000038fe0000002bde00000c2afe0000102ade0400082ade0000032a1e00000d2a0e0800072a020000022a0000000229ff00000229fe80000229fe40000229fe20000229fe10000229fe08000129fe04000e29fe00000229e601000229e600000029de04000829de01000229de000002293e000000292e08000729220000002920000000291f000000291e800000291e400000291e200000291e100000291e080000291e04000c291e00000028e200000028e000000028df00000028de80000028de40000028de20000028de10000028de00000023be00001122e600000822de00003a22be000007220600000f21fe00005021e604000821e600000221e200000721e000000721df00000721de80000721de40000721de20000721de10000721de08000221de04000221de00001021c600000021be000007211e000036210e080008210e000002210604000821060000012102000009210000000a20ff00000a20fe80000a20fe40000a20fe20000a20fe10000920fe08000120fe04000220fe00000e19fe040001191e080002191e040002190e00000010fe00000302de04000902ce00000002c600000002be04008702be04000002be00008702be00000701fe04001501ee0c000201ee00018201ee00000201e604008601e600008001e600000001de04009001de04000601de00008a01de00000a01be04008201be04000001be00008201be000002011e040015010e0c0001010e000181010e0000010106040087010600008001060000000102040001010004000200ff04000200fe84000200fe44000200fe24000200fe14000200fe04008e00fe04000700fe00008700fe00000700ea00000200e200000100e000000100df00000100de80000100de40000100de20000100de10000100de04008300de04000100de01800200de00008200de000002001e040086001e000080001e00000000020000000000000000
def c11_21:Cache:=.nd 8598454272 0 c11_22 c11_23
def c11_17:Cache:=.nd 3326085120 0 c11_18 c11_21
def c11_26:Cache:=bcb 9 42 8 12897486849 179 0x231c017ff098c6ffdffc3a307ff7ff168c11fdffc263043f7ff0c8c107dffc2e3040f7ff0a8c101dffc2e304037ff0c8c1005ffc262ffff7ff07887fffffc0221cff7ff14880fffffc0205400fff08814ffe00822053ff7ff0880e003ffc52037ff8021480dffdffc5201c00fff11806ffe0084601bff7ff118061fdffc060183f7ff0180607dffc060180f7ff0180601dffc06018037ff01806005ffc0601800fff07805fffffc02017ff80207805ffdffc1e00000fff097ffffe00825fffff7ff093d77feffc64f5bffbff193d6ffdffc64f41ffbff173cfffeffc5cf3fff7ff1735e7fdffc24d5dff7ff153567fdffc18d57ff7ff0a3507fdffc54d3bfffff0134effdffc1cd39ff7ff013167fdffc18c3dff7ff081d07fdffc0073c007ff141ceffdffc24725ff7ff001c7fffffc0c71fff7ff0a1c77fdffc00577ff7ff6a156ffdffee055a007ff0d1563ffffc34558ff7ff081561fdffc2c5583f7ff0b15607dffc285580f7ff0a15601dffc28558037ff0b156005ffc2c557fffff08155ffdffce853fff7ffb914f801ffc8053cfffff2014f3fdffc3c53c7f7ff1a14f0fdffc7c53c1f7ff1e14f03dffc7853c077ff1e14f00dffc7c53c017ff1a14efffffc5453bff7ff5014e3ffffc20538ff9ff1014e3fdffc085387f7ff0714e0fdffc1c5381f7ff0714e03dffc1c538077ff0714e00dffc1c538017ff0714e0000003c537fffff0214dffe7fc40537ff8001014dffdffc40523ff7ff5c148801ffc78520fffff1e1483fdffc345207f7ff171480fdffc705201f7ff1c14803dffc70520077ff1c14800dffc70520017ff17147fffffc5051fff7ff361473fe7fc3851cff7ff011470000003c51bfffff02146ffe7fc3851bff8000e146ffdffc385187f7ff011460fdffc045181f7ff0114603dffc04518077ff0114600dffc04518017ff01145ffdffc24473ff7ff07115ffdffc60453ff7ff0210effdffca4438ff7ff1410e1fdffc1c4383f7ff0110e07dffc044380f7ff0110e01dffc04438037ff0110e005ffc04437ff7ff0910cffdffc0441fff7ff221073fdffc5041c7f7ff081070fdffc0c41c1f7ff0310703dffc0c41c077ff0310700dffc0c41c017ff04106ffdffc28417ff7ff020c87ffffc00054000000b014ffe0002c053ff7ff0b00e00000064037ff8001900dffdffc64034000000700cffe0001c033ff7ff070070000005c01bff80017006ffdffc5c0187f7ff010060fdffc080181f7ff0200603dffc08018077ff0200600dffc08018017ff0200600000020017ff80008005ffdffc200000000009
def c11_27:Cache:=bcb 9 42 8 22322118656 178 0xd4dfe00001f51ff90000fd47fe00014351df900008d477e00000b51cf800002d471e00001f51c3800007d470600001f51c0800007d470000001f51bfc00007d46fe80001f51bf900002d46fe000043517f900000d45fe00001f503f800036d407e400023501f800002d403e200023500f800001d401e000027500380000ad400600002b500080000ad400000002b4fffc0000ad3ffe8000274fff900001d3ffe20000b4fff80000ec00fe400006f1ff900001bc0fe40000aefff900001bbffe000006ee7f900000bb8fe000002edff900000b4dfe400802d37f800200b4dfe000002d1bf900207b46fe000806d1bf800001b45fe000802d17f800000b3ffe400826cfff800203b3ffe00000ecfc7800000b3f0e000002cfc1800000b3f02000002cfc0000000b3eff000002cfbfb00201b3efe800002cfbf900601b3efe400806cfbf900000b3efe001806cfbf800201b3efe000006ce3f900208b38fe00080ece3f800003b381e000002ce03800000b3806000002ce00800000b3800000002cdffc00000b37fe800006cdff900002b37fe00000ac41f800015b097e000056a5bf800000a8ffe000002a3bf800000a88fe000002a1bf800000a4efe00002291ff80000790ffe0002e2423f8000b9907fe000142407f80005c9011e00005e404380001c90106000072404080001c90100000072403fc0001c900fe80005e403f8000368fffe00003a21bf800002880fe4000021fff800000846fe0000520fff800011807fe200056003f8800157fffe20001defff80001730ffe00004cc23f8000082903e000020a3bf8000012893e000018a1ff8000012873e000004977f800009256fe000058957f80000624ffe00005493df80000824f3e00002093bf80000824dfe000004923f8000092487e000018920f800006246fe000004841f8000152097e000054821f800007207fe40000081ff8000072027e000024803f900000200fe000000801f8000011c87e200000705f8800001477e000008440f8000171093e000064420f8000081023e000040403f880003100fe00000c400f8000020fffe000008204f90000000ffe0002e0023f8000b90087e400080020f8800200081e000068020380001f00806000078020080001e0080000007801ffc0001f007fe80006801ff800050001fe000170005f90001e0013e20007800478000170010e000070004180001c00102000070004000001c000ff000070003fa00017000fe0000d8001f9000080003e20002000078000090000e000028000180000a00002000028000000000a
def c11_25:Cache:=.nd 22322102272 10 c11_26 c11_27
def c11_29:Cache:=bcb 9 42 8 36612083712 178 0xdf0004000077c00000608df0000008237c00000000defffc018237bfff00208defffc000237a80000205de9ffc008177a7ff00005de91fc000077a43f00002de907c0000b7a40f00002de901c0000b7a40300002de9004000077a40000000de8ffc0001a703ff000089b9ffc0005251fff0000c940ffc000424ffff8000893fffc0000e4e7ff0000d9383fc000024dfff0000290effc0005a41fff0006a906ffc00046403ff000b890080000036401ff000089003fe00036400ff000089001fc0002e4003f0000b90007c0002a4000f0000a90001c0002a400030000b9000040002e40000000088ffffe000223ffff0003a8feffc0001e3e7ff000b98f9800000823e5ff000158f93fe000823e4ff0000f8f91fc0006a3e43f0001f8f907c0007a3e40f0001e8f901c0007a3e4030001f8f90040006a3e4000000f8f8ffe000563e3ff000508c0ffc000162e7ff000088b9000000062e3ff000018b2ffc0001e2c5ff000008b0ffc000061e3ff80006871ffe00021fffff800097f8ffe00055fdfff0000a7f0ffc0001df03ff000057b9ffc0001dee3ff000017b2ffc00019ec7ff000017b13fc00001ec3ff000017390000001dcc800000086f7ffc00005bc3ff000036c0ffc00025ae7ff000166b8ffc00019acbff000156b200000021ac7ff800086b1ffc00021ac3ff000016abffc00025aa7ff00001678ffe000199c7ff80008670ffc0000d9abff800075ff002000257fbff003095feffc000257e0008001d5f7ffc00c457dfff000115f1002000817c3ff003135f0ffc0004d7c07f000015f00fc000097c01f000025f003c000097c007000025f000c000097c001000025efffe000057bfff000075ea0020004d7a7ff003085e9ffc00020400ff00006100000000043ffff000010f9400000043e4ff000080f9000000083e3ff000030c0ffc000202e7ff000140b8ffc000202cbff000110b1ffc0001c2c4ff000000b0ffc0000021fff00007080ffc00060200000000707fffc000081e7ff000290793fe000201e47f000010790fc000041e41f0000107903c000041e4070000107900c000041e40100007079000000501e3ff80002078ffc000241e00000007077ffc000041cbff000220723fe000241c87f000040720fc0000c1c81f0000307203c0000c1c8070000307200c0000c1c80100008072000000501c7ff80003071ffc000281c5ff40002070ffd000081c3ff000020701fc000001c03f0000007007c000001c00f0000007001c000001c00300000070004000001bfff00000006ffc000440000000008
def c11_30:Cache:=bcb 9 42 8 51577372672 178 0xfd0ff0002e3f27fc000b9bd0ff000042f27fc0000dbc8ff00000ac3ffc00010b08ff000036b43fc00000ac9ff000002b23fc00000ac2ff000002b03fc00000a8fff200026a23fc80015a81ff20005681ffc00001a00ff000002307fd00008880ff00004df28fc000197c8ff00000dc3ffc00007708ff000019b43fc000b86c9ff0002e5b23fc000506c2ff000171b087c000176c20f000071b081c0001c6c203000071b08040001c6c200000071b07fe000176c1ff0000d9b03fc0000e688ff200001a07fc80000607ff000051803fc000114c8ff40005d307fd000194c0ff400021203fc000013d0ff000034f27fc0000d3c8ff000020c40fc000073093f000020b23fc8000e2c8ff000008b0cfc000002c1ff000000b04fc000002c0ff000000a5ffc0006a290ff0002e0a41fd0000d2907f000020a40fc8000d2901f00002ca403c0000b29007000028a400c0000a29001000028a40000000b28fff80002ca3ffd0000828fff0000e8a27fc000b92897f400080a25fc000152893f200080a247c0001a2890f00007ca241c0001e28903000078a24040001e2890000007ca23fe0001a288ff40003ca23fc000502887f400020a21fc4000f2887f000008a207c000072880f00001ca201c000072880300001ca2004000072880000001ca1ffe00007287ff400840a1ffd00002287ff100040a1ffc00210287ff000040a0bfc0005c2827f400078a09fc000142823f200078a087c000172820f000070a081c0001c28203000070a08040001c28200000070a07fe00017281ff400034a07fc000362817f10003ca05fc00002280ff400838a03fd00001280ff100038a03fc0020e280ff000038a007c000012800f000004a001c0000128003000004a000400001280000000049fffe0000127fff00002485bfc0000c20fff00004083dfc0000820eff00000c823fc0000d2087f000038820fc000012081f0000088203c00002208070000088200c00002208010000088200000002207ff80000881ffc00002206ff40000081bfc00002201ff000000805fc0000c2011f0000008043c00000201070000008040c00000201010000008040000000200ff800000803fc00000088ff40005c207fd000190817f000008203fd00008080ff00000c1ebfd00010079ff00000c1e3fd00002078ff00000803bfd0020500eff00081403bfc00005007ff40083401ffc0020d007ff00003401bfc00206006ff000018003fd0020d000ff000834003fc0000d0001f0000040003c00001000070000040000c00001000010000040000000001
def c11_28:Cache:=.nd 51577368578 8 c11_29 c11_30
def c11_24:Cache:=.nd 36612079616 58 c11_25 c11_28
def c11_16:Cache:=.nd 12897484801 9 c11_17 c11_24
def c11_0:Cache:=.nd 1925185536 1 c11_1 c11_16
def cache11:=c11_0
def table12:List (List ℕ):=[[0],[1,2,4,8,16,32,64,128,256,512],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448,515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,656,672,704,769,770,772,776,784,800,832,896],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480,519,523,525,526,531,533,534,537,538,540,547,549,550,553,554,556,561,562,564,568,579,581,582,585,586,588,593,594,596,600,609,610,612,616,624,643,645,646,649,650,652,657,658,660,664,673,674,676,680,688,705,706,708,712,720,736,771,773,774,777,778,780,785,786,788,792,801,802,804,808,816,833,834,836,840,848,864,897,898,900,904,912,928,960],[31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458,460,465,466,468,472,481,482,484,488,496,527,535,539,541,542,551,555,557,558,563,565,566,569,570,572,583,587,589,590,595,597,598,601,602,604,611,613,614,617,618,620,625,626,628,632,647,651,653,654,659,661,662,665,666,668,675,677,678,681,682,684,689,690,692,696,707,709,710,713,714,716,721,722,724,728,737,738,740,744,752,775,779,781,782,787,789,790,793,794,796,803,805,806,809,810,812,817,818,820,824,835,837,838,841,842,844,849,850,852,856,865,866,868,872,880,899,901,902,905,906,908,913,914,916,920,929,930,932,936,944,961,962,964,968,976,992]]
def data12:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,32),(64,64),(128,128),(256,256),(512,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,33),(34,35),(36,36),(40,56),(48,0),(65,65),(66,67),(68,68),(72,72),(80,112),(96,0),(129,129),(130,131),(132,132),(136,136),(144,144),(160,224),(192,0),(257,257),(258,259),(260,260),(264,264),(272,272),(288,288),(320,448),(384,0),(513,1),(514,3),(516,4),(520,8),(528,16),(544,32),(576,64),(640,384),(768,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,32),(37,39),(38,33),(41,57),(42,63),(44,48),(49,1),(50,3),(52,12),(56,0),(67,64),(69,71),(70,65),(73,73),(74,79),(76,64),(81,113),(82,115),(84,124),(88,96),(97,1),(98,3),(100,4),(104,24),(112,0),(131,128),(133,135),(134,129),(137,137),(138,143),(140,128),(145,145),(146,147),(148,156),(152,128),(161,225),(162,227),(164,228),(168,248),(176,192),(193,1),(194,3),(196,4),(200,8),(208,48),(224,0),(259,256),(261,263),(262,257),(265,265),(266,271),(268,256),(273,273),(274,275),(276,284),(280,256),(289,289),(290,291),(292,292),(296,312),(304,256),(321,449),(322,451),(324,452),(328,456),(336,496),(352,384),(385,1),(386,3),(388,4),(392,8),(400,16),(416,96),(448,0),(515,0),(517,7),(518,1),(521,9),(522,15),(524,0),(529,17),(530,19),(532,28),(536,0),(545,33),(546,35),(548,36),(552,56),(560,0),(577,65),(578,67),(580,68),(584,72),(592,112),(608,0),(641,385),(642,387),(644,388),(648,392),(656,400),(672,480),(704,256),(769,1),(770,3),(772,4),(776,8),(784,16),(800,32),(832,192),(896,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,32),(43,60),(45,51),(46,49),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0),(71,64),(75,76),(77,67),(78,65),(83,112),(85,127),(86,121),(89,97),(90,103),(92,96),(99,0),(101,7),(102,1),(105,25),(106,31),(108,16),(113,1),(114,3),(116,12),(120,0),(135,128),(139,140),(141,131),(142,129),(147,144),(149,159),(150,153),(153,129),(154,135),(156,128),(163,224),(165,231),(166,225),(169,249),(170,255),(172,240),(177,193),(178,195),(180,204),(184,192),(195,0),(197,7),(198,1),(201,9),(202,15),(204,0),(209,49),(210,51),(212,60),(216,32),(225,1),(226,3),(228,4),(232,24),(240,0),(263,256),(267,268),(269,259),(270,257),(275,272),(277,287),(278,281),(281,257),(282,263),(284,256),(291,288),(293,295),(294,289),(297,313),(298,319),(300,304),(305,257),(306,259),(308,268),(312,256),(323,448),(325,455),(326,449),(329,457),(330,463),(332,448),(337,497),(338,499),(340,508),(344,480),(353,385),(354,387),(356,388),(360,408),(368,384),(387,0),(389,7),(390,1),(393,9),(394,15),(396,0),(401,17),(402,19),(404,28),(408,0),(417,97),(418,99),(420,100),(424,120),(432,64),(449,1),(450,3),(452,4),(456,8),(464,48),(480,0),(519,0),(523,12),(525,3),(526,1),(531,16),(533,31),(534,25),(537,1),(538,7),(540,0),(547,32),(549,39),(550,33),(553,57),(554,63),(556,48),(561,1),(562,3),(564,12),(568,0),(579,64),(581,71),(582,65),(585,73),(586,79),(588,64),(593,113),(594,115),(596,124),(600,96),(609,1),(610,3),(612,4),(616,24),(624,0),(643,384),(645,391),(646,385),(649,393),(650,399),(652,384),(657,401),(658,403),(660,412),(664,384),(673,481),(674,483),(676,484),(680,504),(688,448),(705,257),(706,259),(708,260),(712,264),(720,304),(736,256),(771,0),(773,7),(774,1),(777,9),(778,15),(780,0),(785,17),(786,19),(788,28),(792,0),(801,33),(802,35),(804,36),(808,56),(816,0),(833,193),(834,195),(836,196),(840,200),(848,240),(864,128),(897,1),(898,3),(900,4),(904,8),(912,16),(928,96),(960,0)],[(31,0),(47,48),(55,8),(59,4),(61,3),(62,1),(79,64),(87,120),(91,100),(93,99),(94,97),(103,0),(107,28),(109,19),(110,17),(115,0),(117,15),(118,9),(121,1),(122,7),(124,0),(143,128),(151,152),(155,132),(157,131),(158,129),(167,224),(171,252),(173,243),(174,241),(179,192),(181,207),(182,201),(185,193),(186,199),(188,192),(199,0),(203,12),(205,3),(206,1),(211,48),(213,63),(214,57),(217,33),(218,39),(220,32),(227,0),(229,7),(230,1),(233,25),(234,31),(236,16),(241,1),(242,3),(244,12),(248,0),(271,256),(279,280),(283,260),(285,259),(286,257),(295,288),(299,316),(301,307),(302,305),(307,256),(309,271),(310,265),(313,257),(314,263),(316,256),(327,448),(331,460),(333,451),(334,449),(339,496),(341,511),(342,505),(345,481),(346,487),(348,480),(355,384),(357,391),(358,385),(361,409),(362,415),(364,400),(369,385),(370,387),(372,396),(376,384),(391,0),(395,12),(397,3),(398,1),(403,16),(405,31),(406,25),(409,1),(410,7),(412,0),(419,96),(421,103),(422,97),(425,121),(426,127),(428,112),(433,65),(434,67),(436,76),(440,64),(451,0),(453,7),(454,1),(457,9),(458,15),(460,0),(465,49),(466,51),(468,60),(472,32),(481,1),(482,3),(484,4),(488,24),(496,0),(527,0),(535,24),(539,4),(541,3),(542,1),(551,32),(555,60),(557,51),(558,49),(563,0),(565,15),(566,9),(569,1),(570,7),(572,0),(583,64),(587,76),(589,67),(590,65),(595,112),(597,127),(598,121),(601,97),(602,103),(604,96),(611,0),(613,7),(614,1),(617,25),(618,31),(620,16),(625,1),(626,3),(628,12),(632,0),(647,384),(651,396),(653,387),(654,385),(659,400),(661,415),(662,409),(665,385),(666,391),(668,384),(675,480),(677,487),(678,481),(681,505),(682,511),(684,496),(689,449),(690,451),(692,460),(696,448),(707,256),(709,263),(710,257),(713,265),(714,271),(716,256),(721,305),(722,307),(724,316),(728,288),(737,257),(738,259),(740,260),(744,280),(752,256),(775,0),(779,12),(781,3),(782,1),(787,16),(789,31),(790,25),(793,1),(794,7),(796,0),(803,32),(805,39),(806,33),(809,57),(810,63),(812,48),(817,1),(818,3),(820,12),(824,0),(835,192),(837,199),(838,193),(841,201),(842,207),(844,192),(849,241),(850,243),(852,252),(856,224),(865,129),(866,131),(868,132),(872,152),(880,128),(899,0),(901,7),(902,1),(905,9),(906,15),(908,0),(913,17),(914,19),(916,28),(920,0),(929,97),(930,99),(932,100),(936,120),(944,64),(961,1),(962,3),(964,4),(968,8),(976,48),(992,0)]]
def bottom12:=Zu 12 10 table12
def c12_4:Cache:=bcb 9 25 4 33554432 254 0x2003011001008800601400200a000c05000402800181400080a000305000102800061400020a0000850000228000094000009c00012d00004640002310000d801010c004085800022a00001480000a00803500101a600011280000900803480081a300011101006880083420401210010d040044816000408009204000101000480400240180120080090030108010024006042002021000c04800402400181200080900030480010240006120002090000848000224000092000008e000126800043200019801020c004105800042a0000140100ca002064c0004240201920020c88080444004321001110580008200244100002040011010008806004402002200c01100400880181040080220030410010208006044002022000c1100040880018440008220002110000888000244000021c00048d0000c6004103001081600020a0080c500106240202120021888008842c00021001210800008200084080042030021010010806008402004200c02100401080182040080420030810010408006084002042000c2100041080010840004420001210000107000243002101800880a0081050010c240044116000088009044000021000410400208180104080082030041010020806010402008200c041004020801840400808200310100108080061040020820008410002208000904000081801100c004805001102580001200240900000440010210008106004082002040c01020400810180408080204030102010081006040802020400c40200408100190080088040021020008810002408000203401401800a00ac00005001102800001200040880020430010210008106004082002040c01020400810180408080204030102010081006040802020400c8020040810012008004204001102000080a01a0050002020068010000805c00802c03201600200a00c804800802003201000200403400200a001001000601800300400100600080100038080018040008020003810001808000804000382000181000080800038400018200008100003880001840000820000390000188000084000032000011000006800002400000a0000030000008
def c12_5:Cache:=bcb 9 28 4 34603776 254 0xeffd0c8effd088effd048effd038effd028effd018effd008a01d004981d000941d000921d000911d000909d000905d001901f00390050018ffd0608ffd000881d004841d000821d000811d000809d000805d001801e00380050027ffd0607ffd0007c1d0047a1d000791d000789d000785d001781d803780500277fd06077fd000761d004751d000749d000745d001741d403740500273fd06073fd000731d004729d000725d001721d203720500271fd06071fd000719d004715d001711d103710500270fd06070fd00070dd003709d0837085002707d060707d0007065029705d0427045002703d062703d001702506970250027020002701f002701e802701e002701dc02701d802701d602701d402701d302701d202701d182701d102701d0c2701d082701d042701d0027005069700502970050096ffd0e26ffd0626ffd0426ffd002600d003580d001540d001520d001510d001508d001504d0015011019500f00250010185001008480d004440d000420d000410d000408d000404d000400e00340010023c0d0043a0d000390d000388d000384d000380d8033801002360d004350d000348d000344d000340d4033401002330d004328d000324d000320d2033201002318d004314d000310d103310100230cd004308d0833081002304d043304100130130193010002300f002300e802300e002300dc02300d802300d602300d402300d302300d202300d182300d102300d0c2300d082300d042300d012300d002300301830030082ffd0112ffd00127fd00923fd00421fd00420fd004207d004203d0031fff0081ffe0081bfd00319fd00018fd000187d000183d00017ff00317fd80215fd00314fd000147d000143d00013ff00313fd40212fd003127d000123d00011ff00311fd202117d003113d00010ff00310fd10210bd003107f003107d082103f002103d042101d0211013002100d012100d0011005001100100110000080fff0080ffe8010ffe0010ffdc010ffd8010ffd6010ffd4010ffd3010ffd2010ffd1810ffd1010ffd0c10ffd0810ffd0410ffd0210ffd0110ffd0010bfd00909fd00408fd004087d004083d00307fe00807fd80805fd00404fd000047d000043d00003fe00303fd40302fd004027d000023d00001fe00301fd203017d004013d00000fe00300fd10300bd004007e003007d083003e002003d043001d0220013000000d012000d000000500200010020000008
def c12_3:Cache:=.nd 34603520 2 c12_4 c12_5
def c12_7:Cache:=bcb 9 33 6 50331672 254 0x300bff815805ffa0ac027ff00e013fec070097f4038049fa81c023fd40e0113e9070087f4838043fa00c0217d00e0107ea070083f4038040fa41c0207d00e0102e8070080f40380405a01c0201d00e0100a8070080340380401201c0200500e0100182b008004038040000ac01fff05600fff407007ff803803ffb01c01ffd60e00ffea07007ff483803ffa01c017fe05600bfec2b005ff415802bfa01c014fd40e009fea070049f4838023fa41c011fd006008be8070043f5038021fa01c0107d20e0083e8070041740380207a01c0102d00e0080e8070040540380201a01c0100900e0080280700400c0380200201c01000056007ff807003ffa15801ffc0ac00ffd80e007feb07003ff503801ffa41c00ffd00e007be82b0037f4158019fa8ac00bfd4560053e9070027f4838013fa00c0097d00e0047ea070023f4038010fa41c0087d00e0042e8070020f40380105a01c0081d00e0040a8070020340380101201c0080500e004018070020040380100001c007ff00e003ff42b001ff803800ffb0ac007fd60e003fea07001ff483800ffa01c007bd056003be82b0017f4158009fb8ac004fd4560027e807000ff7158007fa8ac003fd00e001be807000b740380057a4ac002bd00e0013e92b0008f4038003fb81c001fd256000fe8070006f59580037a0ac0017de56000beb2b0005f4158001fb8ac000fd4560007e82b0002f49580017a0ac0007d2560003e82b0001b4158000ba0ac0003d0560001a82b0000b41580003a0ac000190560000a82b000034158000160ac000090560000282b000010158000060ac000010560000042b000000157ffffe0abffffe855fffff02afffff7957ffffb8abffffd855ffffeb2afffff5157ffffa4abffffd051ffffe880c00ff4265003fa1323fffd0590fffe83c83fff41c40fffa0d203ffd06900ffe838803ff41e400ffa0b1805fd0b0bfffeb245ffff4122807fa031203fd020881fe810420ff4082087fa041023fd020809fe80c402ff4122009fa8f1000fd4488007e8243ffff7061ffffa030c01fd048500fe80c2407f4081103fa040841fd020410fe8102047f4081013fa0308027d2784003e9202001f4100bfffa1204fffd01023ffe80c10fff406083ffa03040ffd018203fe8081000f41a05fffa11027ffd01811ffe810087ff408041ffa040207fd0181000e83405fff420027ffa03011ffd020087fe810041ff40602001a0c00bffd08004ffe80c023ff408010ffa0300800506002ffe840013ff406008ffa03004001060017fe844009ff404003ffe0c0017fd090007ff034001ff61a000efa090005fd0480027ea20000ff51000057a0300027d248000fe9240007f4060002fac800017d0400007ea200003f4100000fa4800007d0400002e8200000f41000005a0800001d0400000a8200000341000001208000005040000018200000041000000008
def c12_8:Cache:=bcb 9 26 4 151109632 253 0x3e500c1f940207e50041f940047e50001f91806be4600af91006be4400af900047e40001d90002b240001c100006f40001bb00006e80001b90802ae4100ab90002aa4000199080066408019100006242001890100614000181080060402017f00005f420017d00405f000017b08005ec00817a08005e8004179c0005e680217980085e560017950045e500117940001e4c0017920085e480017910045e44001790c029e4200a7906005e410017903005e408017901805e404017900c05e402017900605e401017900305e400817900105e400317900085e400117900005a4000a61000057400015b00005680001590402964080a5900029440001490400524040145000050410014100804fc00013d04004f401013c00004ec10013b00204e810013a00104e7000139a0084e600213950044e500113940000e4c0013920084e480013910044e44001390c028e420013906028e4100a3903004e408013901804e404013900c04e402013900604e401013900304e400813900104e400313900084e400113900004c4000a2d00004ac00012a00004a4080a2901028a4000a250000484080121008047c00011d020047401011c000046c08011b002046808011a0010467000119a00846600211950044650011194000064c00119200846480011910044644001190c0046420011906028641001190302864080a19018046404011900c046402011900604640101190030464008119001046400311900084640011190000454000a1300004480001110102844020a11000283c00010d010043401010c000042c04010b002042804010a0010427000109a00842600210950044250011094000024c00109200842480010910044244001090c00424200109060042410010903028240801090182824040a0900c04240201090060424010109003042400810900104240031090008424001109000041c000a060000414020a050042814000a04000040c02010300204080201020010407000101a00840600210150044050011014000004c00101200840480010110044044001010c0040420010106004041001010300404080101018280404010100c2804020a0100604040101010030404008101001040400310100084040011010000400000a
def c12_6:Cache:=.nd 151093264 10 c12_7 c12_8
def c12_2:Cache:=.nd 50331664 8 c12_3 c12_6
def c12_11:Cache:=bcb 9 32 7 155193368 254 0xdff7f446c00ff420bff7f591bff7f411b007f402a807f402a407f402a207f402a107f402a087f402a047f402a027f409a00bf518a007f4099ffbf5119ffbf4119ff7f7029ff7f4028ffff40987fff40283fff40281fff40280fff402807ff402803ff402801ff4028001f4987ffff4097ff9f4907ff9f41077f7f41e73f7f40271f7f40270f7f4027077f4027037f4027017f4026ff8f4176ff7f40a6bf7f41e69f7f40268f7f4026877f4026837f4026817f40267f8741767f7f40b65f7f41e64f7f4026477f4026437f4026417f40263f8341763f7f40b62f7f41e6277f4026237f4026217f40261f8141761f7f40b6177f41e6137f4026117f40260f8041760f7f40b60b7f41e6097f4026077fc176077f40b6057f41e6037f8176037f40b6017f6176017f40a6015f411600ff411600bf5106007f5106002f4026001f4915ffff4915ffff4025ffdf5905ffdf4105ffbf5105ffbf4105ff9f4905ff9f4105ff974105ff8f4105ff8b4105ff874105ff854105ff834105ff824105ff814105ff80c105ff804105ff800105ff7fc105ff7fa105ff7f8105ff7f6105ff7f5905ff7f5105ff7f4905ff7f410500ff40a4ff7f58a4ff7f40a47f7f40143f7f40141f7f40140f7f4014077f4014037f401402ff40a4017f401400ff40a3ffff4013ff7f78a3ff7f58a3ff7f40a3807f401300bf5013008f4012ffbf5012ffbf4012ff7f4002c07f401280bf5012808740127fbf50127fbf40127f7f4002607f401240bf5012408340123fbf50123fbf40123f7f4002307f401220bf5012208140121fbf50121fbf40121f7f4002187f401210bf5012108040120fbf50120fbf40120f7f40020c7f401208bf5012087fc01207bf501207bf4012077f4002067f401204bf5012047f801203bf501203bf4012037f400202bf50a2027f6012027f401201bf501201bf4012017f7012017f400200ff401200bf70a200bf50a200bf401200974012008f4012008b401200874012008540120083401200824012008140120080c0120080401200800012007fc012007fa012007f8012007f6012007f4011ffbf70a1ffbf50a1ffbf40a1ffaf4011ff7fb011ff7f7011ff7f6011ff7f5811ff7f40117fff4011001f48a1000f4010ffff4010ff9f48a0ff9f40a0bfff4010801f4810800740107f9f48107f9f40105fff4010401f4810400340103f9f48103f9f40102fff4010201f4810200140101f9f48101f9f401017ff4010101f4810100040100f9f48100f9f40100bff4010081f481007ffc010079f4810079f401005ff4010041f481003ff8010039f4810039f4010021f481001ff6010019f4810019f4010002f48a0001f48a000174010000f4010000b401000074010000540100003401000024010000140100000c010000040100000001
def c12_12:Cache:=bcb 9 35 8 184582144 254 0x302c0000f604800000c0800000180f00000301c0200c603800008c0500003d80800000300e00000601802018c0300001180400007b00600000600801018c0100001180100007f0000040c600000008bff8008337ff000022ffde0008dffb00011bff5004257fe80084affcb00015ff940111bff2002237fe40000affc601895ff8c0012bff1004257fe20004affc200895ff840012bff0600257fe08004affc0c0095ff810012bff0180257fe02004affc030095ff804012bff0060257fe00804affc00c095ff801012bff0018257fe00204affc002095ff800312bff0004257fe00044affc0000959f880000b3f00000163e200002c7c00000587880000b0f00000160e200002c1c00000581880000b03000001602200002c0400000580080000b000000015ff200002bfe0000057fa80208aff5000015fe800002bfc4010457f880008aff000c015fe000002afc2000454f840000a8f08000150e100002a0c20000540840000a800800014ff1000029fca008453f900100a7f2000014fe1800229fc2008453f840008a7f0002014fe0000029bc0000452f820008a5f0200114be0000228fd0010051f900100a3f20000147e2000028fc2000051f830008a3f04001147e0008028fc0008051f800000a3700001145e0400228bc04004517800008a1f40040143e40040287c8000050f880000a1f08000143e0c002287c0c00450f810008a1f00040143e00040287c0000050d800008a1701001142e01002285c00004507a00200a0f20020141e40000283c40000507840000a0f03001141e03002283c04004507800200a0f00020141e00000283400004505804008a0b00401141600002281d00100503900100a0720000140e20000281c2000050380c008a0700c01140e01002281c00100503800100a0700000140c00002281401004502801008a0500001140680080280c80080501900000a0310000140610000280c03004501803008a0300401140600080280c00080501800000a0280001140400402280800404501000008a0140040140240040280480000500880000a0108000140200c02280400c04500801008a0100040140200040280400000500400808a0080081140100002280100100500100100a0020000140020000280020000500001808a0000181140000202280000100500000100a000000013ff8008227fe800804ffd000009ff9000013ff1000027fe006044ffc004089ff8004013ff0004027fe000004ffa802089ff5000013fe8018227fd001044ffa000009ff2c00013fe5004227fc800844ff9000009ff1004113fe2000227fc300044ff8401089ff0800113fe0e00227fc180044ff8200089ff0380113fe0600227fc080044ff80e0089ff0180113fe0200227fc038044ff8060089ff0080113fe00e0227fc018044ff8020089ff0038113fe0060227fc008044ff800c089ff0010113fe0018227fc002044ff8002089ff0002113fe0000207fc0004007fa0002307f20004607e00006c07c0001080780002100700004200600008400400010800000021
def c12_10:Cache:=.nd 184565760 27 c12_11 c12_12
def c12_14:Cache:=bcb 9 40 8 285737088 254 0x8277ff800081b80f800881782780168177ff800080f827801780f81f801780f81b800280f80f80027b77ff80007ab80f800a7a97ff80007a87ff80007a7fff80007a7bff80007a79ff80007a78ff80007a787f80007a783f80007a782780177a77ff800079f827801779f81f801779f81b800379f80f800379b80f800179b8078002797827800979780b800279780780027977ff80007937ff800178f85f800978f82f800978f827800978f81f820978f81f800978f81b800178f80f810278f80f800178f80b800278f807800278f7ff860278f7ff830278f7ff820278f7ff810278f7ff80027477ff800073b80f80087397ff80007387ff8000737fff8000737bff80007379ff80007378ff800073787f800073783f8000737827800d72f827800d72f81f800d72f81b800272f80f800272780f800072780780027277ff800072180f800172080f800072000f800071fc0f800071fa0f800071f90f800071f88f800071f85f800871f84f800071f80f800171f807800271f7ff860271f7ff80027197ff80007187ff8000717fff8000717bff80007179ff80007178ff800071787f800071783f800071782780017177ff80007117ff80007107ff800070ffff800070fbff800070f9ff800070f8ff800070f87f800070f83f800170f827800170f81f800170f7ff800116f7ff80200ff7ff80900f781f80000f380f80000f17ff80000f07ff80000effff80000efbff80000ef9ff80000ef8ff80000ef87f80000ef83f80000ef7ff801708f7ff80f808781f800f08380f800f0817ff800d0807ff800d07ffff800c07fbff800c07f9ff800c07f8ff800c07f87f800d07f83f800d07f7ff804a07b82f800807b7ff830807b7ff8008077827820807781f8000077807820807780780080777ff8000073813810807380f8000073803810807380380080727ff800807180180080717ff8000070fff800807080080080707ff80000703ff8008070000000806ffff800006fdff800806fbffc00806fbff800006faff800806f9ffa00806f9ff800006f97f800806f8ff900806f8ff800006f8bf800806f87f880806f87f800006f83f840806f83f800006f83b800806f82f800806f827820806f81f820806f813810806f80f810806f80f800006f80b830806f80b800806f807820806f807800806f803810806f803800806f802800806f801800806f801000806f800800806f800400806f800000806f7ffe00806f7ffc00806f7ffb00806f7ffa00806f7ff980806f7ff900806f7ff8c0806f7ff880806f7ff840806f7ff830806f7ff820806f7ff810806f7ff800801f7ff80fa01781f802501380f80250117ff801e0107ff802400ffff802300fbff802300f9ff802300f8ff802300f87f802400f83f801e00f7ff806700b82f801e00b7ff831100b7ff801100981f800000881f800000801f8000007c1f8000007a1f800000791f800000789f800000785f8009007827821800781f8009007807821100780780110077ff86020077ff800200580f800900480f800000400f8000003c0f8000003a0f800000390f800000388f800000384f8000003813811800380f8009003803811200380380120027ff801f001fff8000001bff80000019ff80000018ff800000187f800000183f800000180180190017ff8008000fff801e000bff80000009ff80000008ff800000087f800000083f800000080080180007ff80080003ff801e0001ff80000000ff800000007f800000003f80000000000018
def c12_15:Cache:=bcb 9 37 5 3271557120 253 0x10c040000086010400043008008061804000010c0108000860080080c3004000021801100010c008008186004000043000300061800100030c0006001860002000c30000c0061800040030c0001801860000800c3000030061800010030c0000601860000200c300000c061800004030c0000181860000080c300000206180000002ba80080005d00040002e80000001590010010ac0008001560000000aab0020001550040000aa800c0005540040002aa0000001548000000aa20000005508000002a82000001540800000aa02000005500800002a80200001540018000aa000800055000000027a00200293c00100069e00000034ec004000a7401000053a00000029cc0080014e402000027200800013900300009c800c0014e4004000a7200000013880000009c20000004e080000027020000013808000009c02000004e008000027002200013801000009c00400014e001400027000800013800300029c000c0014e0004000a7000000053500100009a80000004d200000026880000013420000009a08000004d020000026808000013402000009a00800004d00040002680000001210010012900008003480000001a3e00200091e00800028f000000147600400123a80200051d20100028e8808001474204000a3a08200051d02100028e8088001474020000a3a00a00091d00400048e801800147400600123a00200091d00000048e4008001472000000a3880200011c40000008e100800047080000023820200011c10000008e040800047020000023808200011c04000008e010800047008000023802200011c01000008e004000147001400123800800091c00300048e000c00247000400123800000085f00000122e0018009170000004886000005c40003002e2000000170fe00000487e01400243f00500121f80000090f802c00487c01000003e00400001f00000000f402000007a00e00243d00400001e40000000f100000007840000003c10000001e04000000f010000007804000003c01000001e00580090f002800487801000243c00700121e00280090f001000487800700243c00300121e000000909c00000a048006005024000002811c00000808c02800404600a0020230000010110058008088020000044008000022000000010804000008401c0040420080000208000002102000001080800000840200000420080000210020000108008000084002000042000b001010005000808002000404000e002020005001010002000808000e00404000600202000000100f800000007802000003c00800001e00000000e804000007401000003900000001c40000000e100000007040000003810000001c04000000e010000007004000003801000001c00400000e0018000070000000016000002c08003001604000000b01e00000400e800000c07200000603880000301c20000180e080000c07020000403808000101800600000c000000004803000402400000201100c001808800000c04203000602100000301040c001808200000c04083000602040000301010c001808080000c04023000402010000201004c000808020000404003800e02000000700c0000008040000000000030002000000001
def c12_13:Cache:=.nd 2592079872 0 c12_14 c12_15
def c12_9:Cache:=.nd 285736960 8 c12_10 c12_13
def c12_1:Cache:=.nd 155193360 1 c12_2 c12_9
def c12_19:Cache:=bcb 9 36 4 5519836160 254 0xc781fc000c77ffc000c77efc000c77e7c000c77e3c000c77e24000c77e04001c77dfc000c71dfc000c70dfc000c705fc000c701fc000c6fffc000c6fefc000c6fe7c000c6fe3c000c6fe24000c6fe1c000c6fe04001c6fdfc001c27e04007c1fe04000c1fdfc000c1be04001c19e04001c18e04001c18604001c18204001c18004001c17f04001c17e84001c17e44001c17e24001c17e1c001c17e0c000c17e08001c17e04001c17dfc001c13e0c000c13dfc000c11e04000c11dfc000c10e04000c10dfc000c10604000c105fc000c10204000c101fc000c10004000c0fffc000c0ff04000c0fefc000c0fe84000c0fe7c000c0fe44000c0fe3c000c0fe24000c0fe1c000c0fe0c000c0fe08000c0fe04000c0fdfc00091be00006917dfc000913e08006913dfc00090fe0800690fe0000690fdfc0068abe000078a7dfc0008a3e080078a3dfc00089fe0800789fe0000789fdfc007897dfc000893dfc00088fdfc00083be00007837e00000837dfc000833e08007833dfc00082fe0800782fe0000782fdfc007827dfc000823dfc00081fe0c00181fdfc00181be00001817e00000817dfc000813e08001813dfc000811dfc000810dfc0008105fc0008101fc00080fffc00080fefc00080fe7c00080fe3c00080fe0800180fe0000180fdfc001183e0000617fe0000617fdfc006113e0000f10fe0000f10fdfc00f107e1c000105e00007103e1c000103e10007103e0c000103e02007103e00007103dfc000101dfc000100dfc0001005fc0001001fc0000ffffc0000ffefc0000ffe7c0000ffe3c0000ffe1c0000ffe100070ffe0c0070ffe020070ffe000070ffdfc0070a3e0000f09fe0000f09fdfc00f097e1c001095e00009093e1c000093e10009093e0c000093e02009093e00009093dfc000091dfc001090dfc0010905fc0010901fc00108fffc00108fefc00108fe7c00108fe3c00108fe1c00108fe1000908fe0c00908fe0200908fe0000908fdfc009087e1c000083e1c000083e0c000083e00000083dfc000081dfc000080dfc0000805fc0000801fc00007fffc00007fefc00007fe7c00007fe3c00007fe1c00007fe0c00007fe0000007fdfc000033e0000602fe0000602fdfc00602be20001027e20001027e1c001025e00007024e00002024600002024200002024000002023f00002023e80002023e40001023e28000023e1c000023e10007023e0c000023e02007023e00007023dfc000021e00001021dfc001020e00002020dfc0020206000020205fc0020202000020201fc00202000000201fffc00201ff0000201fefc00201fe8000201fe7c00201fe4000101fe3c00101fe2800001fe2000001fe1c00001fe1000701fe0c00701fe0200701fe0000701fdfc007005e00001005dfc001004e00000004dfc0000046000000045fc0000042000000041fc000004000000003ffc000003f00000003efc000003e80000003e7c000003e40000003e3c000003e02001003e00001003dfc000001e00000001dfe001001dfc000000e00000000dfd001000dfc0000006000000005fc8010005fc0000002000000001fc4010001fc000000000000
def c12_20:Cache:=bcb 9 37 5 8867807232 254 0x2edc00000175e010000baf0000005d38100002e9c02000174e000000ba30080005cf8060002e7c000001736010000b9b0000005cc8000002e6000000172f000000b974000005cb9000002e5c40000172e100000b970400005cb8060002e5c02000172e00000090f008006c83804003641c00001b13e01001d89700800ec4b800007623c0a001111e04000088f010000447804002223c000001116020000889000000444000000221e00000110e800000887200000443880000221c20000110e080000887028004443810002221c04000110e010008887000004417804006e09c02003704e00001b81f028004c0f810000207c04000103e01000981f00000040d808000606400000503000000281780000140ba00000a05c80000502e20000281708000140b820000605c0a001302e040009817010000c0b804002605c00001301e05000180f020000407808000203c02000301e00000080b010000404800000202000000100f000000807400000403900000201c40000100e100000807040000403814000601c08000300e020000807008000c038000005efc020016f6e01000b7b7000005bd980c0001ec4020004f600100037af808001bd7a04000debc820006f5e2100037af0880013d78240005ebc0a000ef5e0400007af01c0003d78080001ebc02000ef5e0000007ab0180003d58080001ea4020004f520000027a8008001bd4000000de9e020006f4f0000037a7408001bd3a00000de9c820006f4e4000037a7108001bd3880000de9c220004f4e1000027a7048000bd38200005e9c0a000ef4e0400077a701c0003d380c0001e9c040000f4e0100077a7000003bcf8040005e7c000000f2e020000797008000bcb8000005e44020000f2001000078f8080003c7a040001e3c820000f1e21000078f0880003c78240001e3c020002f120100007890000003c40040001e20000000f0f0100007878000003c3a040001e1d000000f0e4100007872000003c38840001e1c400000f0e1100007870800003c38240001e1c100000f0e010001787001000bc38004005e1c001002f0e000401787000100bc38000405e1c00000221e00000b0ff00800407f80000003dc0800001ee0200000f700800407b800002027c00003212602000208f028003847804004823c00000e10e05000008702000004380e000821c04000410e01000b08700000583f81000001fc0200040fe00000007900000003c00000001de0000000ee80000007720000003b88000001dc2000000ee08000007702000003b80800001dc0200040ee00000202f00000c811808000408400000404000000201f80000100fa00000807c80000403e20000201f08000100f820000407c0a001003e01001001f00000400b814000005c08000002e03800101701000080b804002005c00001002601000300f028000807810000403c04000001e01800300f008001807800000402c040002016000001009000000804000000401e00000200e800001007200000803880000401c20000200e0c0002007040000803818000801c0a000000e040042007020000003808008801c04000200e018002007008001003800030801c0000c400e0000420070000110038000008004000000000000000
def c12_18:Cache:=.nd 8867282944 0 c12_19 c12_20
def c12_22:Cache:=bcb 9 39 6 12012489728 254 0x28b0048004515ffd00c2a2bffa0005454004015a8a7fe802bd14ffd0017a2800200013f000400027d00480054f9ffd00c39f3ffa00073e4004015e7c7fe802bcf8ffd00179f100200013e100400027c10080004f810100009f010200013e010400027c01080004f801100009f000200013d7ff400067abfe8004cf500100499e9ffa00933d3ff400267a00080214f400100009e7ffd00053cfff4010a79ffe80014e000100009bc0120011377ff4030a6effe80014dd001004d9b9ffa009b373ff400366e40080004dc40100009b8402000137040400026e04080004dc04100009b8042000137004400026c00080004d7ffd000286fffa000306fff400060cffe8000418ffd0000830ffa0001060ff400020c0fe80004180fd00008300fa00010600f400020c00e800041800d000082fffa000295bff8001d2affe800025500000074a9ffa0000950000001d29fff0003a53ffd0007475ffc00128e7ff400051c8000004238ffd000047000000108dfff800211bffe8004235ffd0000469ffa00008d000400051a0000000a33ffe0001467ffa000287bff800210efff0000a1dffd000143a000000e873ff400010e0000003a1bffe0007437ffa000e85bff800050afff0000215ffd000042a0000002853ff400010a3fe80002143fd00004283fa00008503f400010a03e800021403d000042803a000085003400010a0000000a13ffe0001427ffa00025cbff4002cb8000000596fffd000b2adffa00445500000050a9ffe800a1537fd00072a5ffa000e547ff40000a83fe80001503fd00002a03fa00005403f40000a803e800015003d00002a003a00005400340000a80004003950000000729fffa000e4ebff400949c000000b137ffd001626effa00164dbffc00289b7ff0005136ffd000a26c00a00024d800400009b0000004935ffd000126a00a00004d400400049a8000004934ffd0001268ffa00044d0ff400089a0fe80011340fd00022680fa00044d00f400089a00e800113400d000126800a00004d000400009a00040041340000008267ffe00104cfff8002099ffe8004132ffd0001263ffa00004c1ff40000981fe80001301fd00002601fa00004c01f400009801e800013001d000026001a00004c0000000497ffe800091effd0016238000001246fff400248dbfe800591b3fd00042363fa000846c3f400108d83e800211b03d000423603a000846c034000c8d803800111b0020002235ffe001446bff800288d004000111a0050002234004000246800400048d0000005119ffe8002233ffc0004467ff400088c80380001190050001232008000246400400088c8000004118fff0001231ffa000446200000088c3fe800111840000022307fa000446080000088c0fe800111810000022301fa000446020000088c03e8001118040000223007a000446008000088c00e8001118010000123001a000246002000048c00380009180050001230008000446000800088c00080011180008009230000001245fffc00248bfff0004917ffd0009075ffe00020e800000041cffe8000038ffd000007000000020dfffc00041bffe800081efff000003c0000000077ff400000e7fe800001c0000000037ffe000006fff400000cfff8000019ffd0000031ffa000006001400000c0008000018000000002fffe000005fff40000017ff80000020000000003ffa0000003ffc0000007fe80000000000000
def c12_23:Cache:=bcb 9 42 7 17599303680 253 0x29bfff80082a6fffe0000a997ff80000a65002000229920000000a647fe00002990ff80000a641fe000029903f80000a6407e000029900f80000a6401e000029900380000a64006000029900080000a640000003a98fff80000a603fe000029807f80000a600fe000029801f80000a6003e000029800780000a6000e000029800180000a5fffe00002837ff80017a007fe000267ffff8004a9fdffe000227c9ff800119f1ffe0019e7c200000099f07fe0000a7c0ff800089f01fe000227c03f800089f007e000227c00f800089f001e000227c003800089f0006000227c000800029f00000000a7bfff800129ee7fe000027b7ff800089e3ffe0011a78c00800099e2ffe0000a78a00000099e27fe00006788ff8000a9e21fe0002e7883f8000b9e207e0002e7880f8000b9e201e0002e788038000b9e20060002a78800800019e20000000a787ff800109720000000659bff800009640020000a5900000002962ffe00002587ff800018e20000020e387ff800838e1ffe0000e000000000b7feffe00001ff9ff800007fe00000221ff800000007fdffe00221ff7ff800087f200000065fc401000027f0ffe00609fc3ff800027f08000021dfc1ff800807f07fe00001fc000000927f00000001dfbfff8008b7efffe0002dfb9ff800007ee3fe00001fb87f800007ee0fe00001fb81f800007ee03e00001fb807800007ee00e00001fb801800007ee00000209fb800000007edffe00209fb7ff800027e400000065f8c01000017e2ffe00605f8bff800017e280000221f89ff800807e27fe00001f8900000017e220000009f8840000027e208000009f8810000027e202000009f8804000027e200800009f8800000907e200000021f87ff800887e1ffe00021f82ff800027e03fe00005f807f800017e00fe00005f801f800017e003e00005f8007800017e000e00005f8001800017e00000020df8000000017dfffec0009f7fff800827dfffe00009f5000000877d3ffe00201f4fff800007d23fe00001f487f800007d20fe00001f481f800007d203e00001f4807800007d200e00001f4801800007d200000205f47ff800807d1ffe00001dd3ff80000773ffe00021a0dff80025681fff80059a07ff80016673ffe000259cc0000001672ffe000099ca00000026727fe000099c8ff800026721fe000099c83f8000267207e000099c80f8000267201e000099c80380002672006000059c80080001672000000099c7ff80009610ffe0001d80bff800096000020000580000000005ffffe0000d7d3ff800085f2000000017c7ff800035f0ffe000057bfff80002574fff0006d5cfffc001b573ffe0006d597ff8000b4e400000000fc3ffc00033effff0000cfbfff80003373ffe00004d97ff80002364ffe00000d90ff800013641fe00000d903f8000036407e00000d900f8000036401e00000d90038000036400600000d8fff800012827fe0006c9d1ff8001d2727fe000249c80080002272000000089c7ff800032667fe0004c99000800022640000000c98fff800032628000020898a00000022627fe80008989ff800822627fe0000898900000012623fe0000498880000002621fe0000098840000002620fe00000988200000026207e00000988100000026203e00000988080000026201e00000988040000026200e00000988020000026200600000988000008226200000008987ffa0002261ffe00208987ff800022007fe000047c9ff800021f07fe000047bfff800011e47fe00000787ff800001e07fe0000077fff80000174ffe0000059bff80000164ffe0000059000800171640000000c563ff80000154ffe000000000000000
def c12_21:Cache:=.nd 17481863168 0 c12_22 c12_23
def c12_17:Cache:=.nd 12012488704 0 c12_18 c12_21
def c12_26:Cache:=bcb 9 43 8 40013664256 254 0x3447ffc000ee88fff0001dd04fff00037a07ffe0006f40fff8000de107ff0000bc12ffe00033821ffc0001f0400000001607fff0000bc04ffe0003380400000007007ff800046007ff00001b90ffe0000f70600000002e0bff80004c827ff000009020020002f2040000000a407ff8000547b7ff000008f4000000071e7ffc0002e3cbff8000040ffff00090811ffe001f10220040003e0420000007c083ff000098103fe0001b0203fc000360403f8000640803f0000c81003e0001902003c000320400380006c080030000d8100000001301fffc0012a00fff8007d401801000258028000004b004ffc00046008ff8000f4010ff000248020fe000470040fc0008e0080f80011c0100f0002380200e0004900400c0007a008000000c400fff0006780080000013000ffd0004a001ff800014001ff000088001fe000110001fc000220001f8000440001f0000880001e0001100001c0002200001800044000000011180000000004fffffd00049fffff800893fffff000127f5ffe00100fea0040008dfd20000011bfa3ff0000f7f43fe00036fe83fc00085fd03f80010bfa03f000217f403e00042fe803c00085fd00380010bfa0030001b7f40000002efe7ffc00119fcbff800013f93ff400107f27fe00002fe400000445fc800000013f8fff400107f1ffe00220fe3ffc00041fc0ff80000bf80ff000017f00fe00002fe00fc00005fc00f80000bf800f000017f000e00002fe000c00005fbfff880053f7fff0800a7efffe08014fdfffc08029fbfff808053f7fff0080a7efffe00014f3bffc00021e3fff8000e3c73ff0000878dffe00004f03ffc000c1e01ff8000bbc01ff000087801fe00002f001fc00005e001f80000bc001f0000178001e00002f0001c00005e000180000bbffff0000a77dffe00002ee7ffc000a1dcc00800053b97ff0000377280000000ee4ffc0005ddc8ff80004bb90ff000037720fe00006ee40fc0000ddc80f80001bb900f0000377200e00006ee400c00011dc800000003b8fff0000b76fffe00004dea000000016380000086ac6fff0010d58dffe0001ab00000004755ffff8008eabffff0001d57e3fe00000afc3fc000015f83f800002bf03f0000057e03e00000afc03c000015f803800002bf0030000057e00000210afbffc004215f7ff800042b90000011b571ffe00236ae3ffc0006d5c0ff80000ab80ff000025700fe00004ae00fc000095c00f800012b800f0000257000e00004ae000c000095c00000084ab7fff0010956fffe00012ac80000042d58fff80085ab1fff0000b5623fe00002ac43fc000095883f80001ab103f0000356203e00006ac403c0000d5880380001ab100300002511ffe00002a07ffc0000107fff800012097ff00000411ffe00002821ffc000010400000000a07fff00001404ffe00000807ffc00001003ff800001fffff000003a0ffe00016725ffc00064e43ff800039c8001000003900000000471fffc0002ce3bff800001c180000000382ffe0001070400000004e07ff80004188fff00000303ffe00000504000000005ffff80000088fff000091057fe0002e207fff0005c40fff8000b8817ff000001020020001220400000024407ff8000487b7ff000000f5ffe000281e7ffc000203cbff80000078fff0000001fffe0001c023ffc00048041ff800000080000000900fffe00006008ffc0000000fff80007801801000080023fe000040043fc000080083f8000100103f0000200203e0000400403c000080080380001001003000020020020000200400000040007ff80001000400000000007fe80004000ffc00000000ff800000000ff000000000fe000000000fc000000000f8000000000f0000000000e0000000000c00000000000008480000000009
def c12_27:Cache:=bcb 9 44 8 85949677568 253 0xc0d01000000c0d00800000c0d00400000c0d00200200c0d00200000c0d00000200c0d00000000c070020020ac0700000203c0700000003c0620000000c0610000000c0608000000c0604000000c0602000000c0601000000c0600800000c0600600201c0600400000c0600200601c0600200201c0600200000c0600000601c0600000201c0600000001c0000200209c0000000203c0000000003bff20000000bff10000000bff08000000bff04000000bff02000000bff01000000bff00800000bff00600202bff00400001bff00200602bff00200002bff00000602bff00000202bff00000002bd780000019bd080000019b5e00000000b5700000000b5600000000b5000000000b4e00000000b1600000009b0f00100000b0f00000008a0e000000009d7000000f89d0000000fa9cf000000679c9000000809c82000001b9c8100000219c8080000219c8040000219c8020000219c8010000219c8008000219c80040001b9c8000000469c70000001094f0020000094e00000002948002000009470000000090e00000017907000000148cf001000198c8001000198c7001000088870000001b3d7000000163d0c00000163d0000c00093d00000000935e4000000735740000009356000000013504000000734f0000000134e400000013250000000b31e0000001a31d00000007317000000193168000000931640000009316200000023161000000231608000002316040000023160200000231601000002316008000023160040000131600000009315000000013100000000b30f8020000030f8000000730f4010000030f4000000730f2000000130f1000000230f0800000330f0400000330f0200000330f0100000330f0080000330f0040000230e000000012d7800000192d0800000192cf800000082cf002000002cf001000012cf000000082c98000000b2c8002000002c8000000002c78000000128f801000002888010000020f0010000020e8000000220e400000021d74000001b1d04000001d1cf400000091c9400000131c8600000091c8001000031c8000600031c8000000031c7400000021c70000000214f402000001484020000010e400000010d7000000f80d0000000fa0cf802000250cf401000250cf2000001e0cf100000240cf080000230cf040000230cf020000230cf010000230cf008000240cf0040001e0cf000000670c9000000800c8802000230c8401000230c82000001b0c8100000210c8080000210c8040000210c8020000210c8010000210c8008000210c80040001b0c8000000460c7802000090c7401000090c72000000a0c71000000b0c70800000b0c70400000b0c70200000b0c70100000b0c70080000b0c70040000a0c7000000100c2000000200c12000000b0c11000000f0c10800000e0c10400000d0c10200000d0c10100000e0c10080000f0c10040000b0c0300000120c02002000d0c0180000110c01001000d0c00c0000100c00800800c0c0060000100c00400400c0c0030000100c00200200c0c0018000110c00100100c0c000c000120c00080080d0c00040040d0c0000300080c0000200080c0000180080c0000100080c00000c0080c0000080080c0000060080c0000040080c0000030080c0000020080c0000018080c0000010080c000000c080c0000008080c0000004080c00000000808f00100000088001000000878000000308740000017087001000000810010000001500300009015000003090150000000900e0030001700e0000031700e0000001700700300014007000003140070000001400620000001006100000010060800000100604000001006020000010060100000100600800001006007000080060040000100600300008006001000000060000070800600000308006000000080000030000b0000000030b0000000000b
def c12_25:Cache:=.nd 68090333184 29 c12_26 c12_27
def c12_29:Cache:=bcb 9 44 8 137707651072 254 0xb10fc000090b0ffc000017b09fc0000f8b097c20000fb097c000009b093c10000fb093c000009b091c00000db090c00000db090400000cb090000000cb08fe00000cb08fd00000cb08fc80000db08fc40000db08fc200009b08fc100009b08fc00004ab07fc000008b02fc0000fab027c200025b027c000018b023c100025b023c000011b021c00001eb020c000024b0204000023b0200000023b01fe000023b01fd000023b01fc800024b01fc40001eb01fc200011b01fc100018b01fc000067ac9fc000006ac2fc000009ac1fc200001ac1fc100001ac1fc000001abc7c000000abbfc000008aba7c000000ab9fc000001a81fc100007a7b7c100000a7afc100009a08fc10000ba01fc100019a017c000002a00fc100007a00fc00000b9fa7c0000019f9fc1000089f9fc0000089c9fc0000069c2fc0000089c1fc0000019bc3c0000009bbfc0000079bafc0000019ba3c0000009b9fc000001941fc20000893b3c20000093afc200009900fc0000018fa3c0000028f9fc2000098f9fc0000038c9fc00000b8c2fc00001a8c1fc2000078c1fc1000078c1fc0000078bbfc0000198bb1c0000018bb0c0000028bb040000028bb000000028bafe0000028bafd0000028bafc8000028bafc4000028bafc2000098bafc1000098bafc0000098b9fc0000018b4fc00000b8b41c0000028b40c0000038b4040000038b4000000038b3fe0000038b3fd0000038b3fc8000028b3fc4000018b2fc000001881fc10000787afc100009879fc000003873fc100008807fc30000b807fc00030b807fc00000b800fc300022800fc000314800fc0000147f9fc3000257f9fc0003167f9fc0000167f91c0000017f90c0000027f9040000027f9000000027f8fe0000027f8fd0000027f8fc8000027f8fc70000b7f8fc4000027f8fc30000a7f8fc1000017f8fc0007087f8fc0003087f8fc0000087f2fc3000167f2fc0003097f2fc0000093c2fc0000073093c000007308fc200001308fc0000013023c2000013023c000009301fc200002301fc0000032c9fc0000092c2fc0000172c1fc2000092c1fc0000092bc3c0000002bbfc0000142bafc0000082ba3c0000002b9fc000000290fc000008289fc00001c288fc200008288fc000002282fc0000302823c1000092821c0000012820c0000012820400000128200000001281fe000001281fd000001281fc800001281fc400008281fc200017281fc100002281fc00000a2817c0800012817c000000280fc200008280fc080001280fc00000127bfc00002827b7c20000027b7c00000027b3c10000a27b1c00000427b0c00000327b0400000327b0000000327afe00000327afd00000327afc80000327afc40000927afc20001727afc10000327afc00000b27a7c08000227a7c000000279fc200209279fc200009279fc080002279fc000202279fc0000022791c0000002790c0000002790400000027900000000278fe000000278fd000000278fc800000278fc400000278fc00000020ffc000017208fc200009208fc00004a207fc000008201fc200011201fc0000672017c2000092017c0000022013c0000022011c0000082010c0000082010400000820100000008200fe000008200fd000008200fc800008200fc400008200fc200002200fc0000121fffc2000001fffc0000081fafc0000461fa7c2000091fa7c0000021fa3c1000091fa3c0000011fa1c00000a1fa0c00000b1fa0400000b1fa0000000b1f9fe00000b1f9fd00000b1f9fc80000b1f9fc40000a1f9fc2000011f9fc1000021f9fc0000100c1fc2000010bafc200001081fc20000107afc200002079fc200001079fc000001073fc200000072fc000000071fc200000007fc200200007fc000200007fc000000000fc200208000fc000201000fc0000010001c0000000000c0000000000400000000000000000
def c12_30:Cache:=bcb 9 45 8 186042548224 253 0x1489000000f8a410000007d42240000004a1040000001f081000000027e4000000093f0400800001f820000001ef89000000007c1000000003e0400000001ef600000000f79000000007a400080005bd0400400065e7400200032ec00000000175c800800003ae400000001b020040000ed7a002000096bc80000000b4e4000000599048000003ac81000000035e4000000042f04008000017820000000eb89000000f85c10000007d2e040000019d6f600000100b7a2000001b5bd08000010ade8200000856f408000042b7a020000215bd00800010ade8020000856f400800036b7a000000465bc800000082d040040000167400200000ac00000001755c8000000a26040080006d2f40040003a9790020000949c80000000a2240000003d1040000001e881000000093e4200000041f0500800000f8280000012782400000003c0801000009e0400400040f020000000477b400000003bd001000001de800000000ef280000000779000000003a8000000481d24000003e0e910040001e748800000093a4200800079d2080000034e902000001a7480800000c3a4020000061d2008000030e90020000187480080000d3a4002000069d2000800024e9000000094742000000fa3a0c01000129d0600000060e828020004a7412000001e3a0880000121d042000008ce8208000046741020000233a0808000119d0402000090e820080003c741002000113a0800000339d0200800024e8100100022740800000023a0100000041d0040000020e8010000010740040000083a0010000041d0004000020e8001000010740004000083a0001001091d0000800008e8000100024740000002123a0000000091cec00000200e750040004673a8000001739d200800119ce88000006ce742000004273a0800002139d020000109ce808000084e740200004273a0080002139d0020000d9ce80080003ce740000008c7398008001139cc00000011ce400800840e72004000027390010000239c800400081ce400000840e72000000207382000000139c080000009ce020000004e70080000027380200000139c008000009ce002000004e70008000027380001000a39c000040051ce000010028e70000040147380000100a39c000004051ce000000028d9e0000001c6c800000012363c00000049b1c0000000cd82004000006c10000000f360400000081b0100000004d80400000046c010000002360040000011b0010000008d80040000046c001000002360004000011b0001000008d80000000046bf0020000035f800000011ae800000000d73004000006b98000000e35ca00800041ae500000000d72400000006b91000000035c840000001ae410000000d72040000006b90100000035c804000001ae401000000d72004000006b9000000002bd2010000015040080006ca740040003a5398000000229ca000000114e400800024a7200000006533002000132994000000194c80000000ca62004000045310000000226380100103131c0000081898e0000000c4c00020020f2600000010793000000003c97e400000004bf1000000025f8400000012fc1000000097e040000004bf0100000025f8040000012fc0100000097e0040040e4bf0020000025f8000010392fc0000001c9720040041e4b90000020f25c8000000792e080000004970200000024b80800000125c0200000092e008000004970020000024b80080000125c0030010492e00100000497000400c124b80020020925c0010000012e000001824970000004124b8000000092590010010312c8000008189640000000c4b1200000012588800000112c420000008962080000044b1020000022588080000112c402000008962008000024b100200000258800000038224000000241040000002e081000000090080000000700240000004801000200012008000000030012000000000080000003c0008000000000000000002
def c12_28:Cache:=.nd 185354682368 32 c12_29 c12_30
def c12_24:Cache:=.nd 137707520000 0 c12_25 c12_28
def c12_16:Cache:=.nd 40013661184 2 c12_17 c12_24
def c12_0:Cache:=.nd 5519835168 1 c12_1 c12_16
def cache12:=c12_0
end A146126Cert
namespace A146126Cert
theorem Cache.ZI {f:ℕ→ℕ} {k v:ℕ} {l r:Cache}
    (hv:(f k == v)=true) (hl:l.check f=true) (hr:r.check f=true) :
    (Cache.nd k v l r).check f=true:=by simp only [Cache.check,hv,hl,hr,Bool.and_self]
private def table7_eq:table7=(List.range 6).map (masks 5):=by decide +kernel
private def data7_eq:data7=maskData 5 table7:=by decide +kernel
private def v7_1:c7_1.check (fun key => ckr 7 key bottom7)=true:=by decide +kernel
private def v7_2:c7_2.check (fun key => ckr 7 key bottom7)=true:=by decide +kernel
private def v7_0:c7_0.check (fun key => ckr 7 key bottom7)=true:=by
  exact Cache.ZI (by decide +kernel) v7_1 v7_2
private def ZC:cache7.check (fun key => ckr 7 key bottom7)=true:=v7_0
private def table8_eq:table8=(List.range 6).map (masks 6):=by decide +kernel
private def data8_eq:data8=maskData 6 table8:=by decide +kernel
private def v8_2:c8_2.check (fun key => ckr 8 key bottom8)=true:=by decide +kernel
private def v8_3:c8_3.check (fun key => ckr 8 key bottom8)=true:=by decide +kernel
private def v8_1:c8_1.check (fun key => ckr 8 key bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) v8_2 v8_3
private def v8_5:c8_5.check (fun key => ckr 8 key bottom8)=true:=by decide +kernel
private def v8_6:c8_6.check (fun key => ckr 8 key bottom8)=true:=by decide +kernel
private def v8_4:c8_4.check (fun key => ckr 8 key bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) v8_5 v8_6
private def v8_0:c8_0.check (fun key => ckr 8 key bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) v8_1 v8_4
private def ZD:cache8.check (fun key => ckr 8 key bottom8)=true:=v8_0
private def table9_eq:table9=(List.range 6).map (masks 7):=by decide +kernel
private def data9_eq:data9=maskData 7 table9:=by decide +kernel
private def v9_3:c9_3.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_4:c9_4.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_2:c9_2.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_3 v9_4
private def v9_6:c9_6.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_7:c9_7.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_5:c9_5.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_6 v9_7
private def v9_1:c9_1.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_2 v9_5
private def v9_10:c9_10.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_11:c9_11.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_9:c9_9.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_10 v9_11
private def v9_13:c9_13.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_14:c9_14.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_12:c9_12.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_13 v9_14
private def v9_8:c9_8.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_9 v9_12
private def v9_0:c9_0.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_1 v9_8
private def ZE:cache9.check (fun key => ckr 9 key bottom9)=true:=v9_0
private def VU:table10=(List.range 6).map (masks 8):=by decide +kernel
private def data10_eq:data10=maskData 8 table10:=by decide +kernel
private def v10_3:c10_3.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_4:c10_4.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_2:c10_2.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_3 v10_4
private def v10_6:c10_6.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_7:c10_7.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_5:c10_5.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_6 v10_7
private def v10_1:c10_1.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_2 v10_5
private def v10_10:c10_10.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_11:c10_11.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_9:c10_9.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_10 v10_11
private def v10_13:c10_13.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_14:c10_14.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_12:c10_12.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_13 v10_14
private def v10_8:c10_8.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_9 v10_12
private def v10_0:c10_0.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_1 v10_8
private def Zz:cache10.check (fun key => ckr 10 key bottom10)=true:=v10_0
private def VV:table11=(List.range 6).map (masks 9):=by decide +kernel
private def data11_eq:data11=maskData 9 table11:=by decide +kernel
private def v11_4:c11_4.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_5:c11_5.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_3:c11_3.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_4 v11_5
private def v11_7:c11_7.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_8:c11_8.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_6:c11_6.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_7 v11_8
private def v11_2:c11_2.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_3 v11_6
private def v11_11:c11_11.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_12:c11_12.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_10:c11_10.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_11 v11_12
private def v11_14:c11_14.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_15:c11_15.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_13:c11_13.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_14 v11_15
private def v11_9:c11_9.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_10 v11_13
private def v11_1:c11_1.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_2 v11_9
private def v11_19:c11_19.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_20:c11_20.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_18:c11_18.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_19 v11_20
private def v11_22:c11_22.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_23:c11_23.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_21:c11_21.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_22 v11_23
private def v11_17:c11_17.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_18 v11_21
private def v11_26:c11_26.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_27:c11_27.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_25:c11_25.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_26 v11_27
private def v11_29:c11_29.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_30:c11_30.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_28:c11_28.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_29 v11_30
private def v11_24:c11_24.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_25 v11_28
private def v11_16:c11_16.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_17 v11_24
private def v11_0:c11_0.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_1 v11_16
private def ZA:cache11.check (fun key => ckr 11 key bottom11)=true:=v11_0
private def VW:table12=(List.range 6).map (masks 10):=by decide +kernel
private def data12_eq:data12=maskData 10 table12:=by decide +kernel
private def v12_4:c12_4.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_5:c12_5.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_3:c12_3.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_4 v12_5
private def v12_7:c12_7.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_8:c12_8.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_6:c12_6.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_7 v12_8
private def v12_2:c12_2.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_3 v12_6
private def v12_11:c12_11.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_12:c12_12.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_10:c12_10.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_11 v12_12
private def v12_14:c12_14.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_15:c12_15.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_13:c12_13.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_14 v12_15
private def v12_9:c12_9.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_10 v12_13
private def v12_1:c12_1.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_2 v12_9
private def v12_19:c12_19.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_20:c12_20.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_18:c12_18.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_19 v12_20
private def v12_22:c12_22.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_23:c12_23.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_21:c12_21.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_22 v12_23
private def v12_17:c12_17.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_18 v12_21
private def v12_26:c12_26.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_27:c12_27.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_25:c12_25.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_26 v12_27
private def v12_29:c12_29.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_30:c12_30.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_28:c12_28.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_29 v12_30
private def v12_24:c12_24.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_25 v12_28
private def v12_16:c12_16.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_17 v12_24
private def v12_0:c12_0.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_1 v12_16
private def ZB:cache12.check (fun key => ckr 12 key bottom12)=true:=v12_0
end A146126Cert
namespace A146126Cert
end A146126Cert
namespace A146126Cert
def Vk:List ℕ→ℕ
  | [] => 0
  | p::_ => p+1
def Vf (ps:List ℕ):ℕ:=sumList ps (fun p => 1 <<< p)
theorem VD (p:ℕ) (ps:List ℕ) (f:ℕ→ℕ) :
    sumList (p::ps) f=f p + sumList ps f:=by
  have h (xs:List ℕ) (a:ℕ):xs.foldl (fun acc x => acc + f x) a =
      a + (xs.map f).sum:=by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  simp only [sumList,h,List.map_cons,List.sum_cons,Nat.zero_add]
end A146126Cert
namespace A146126Cert
def prefixRun (S:ℕ→ℕ→ℕ→List ℕ→ℕ) (ps:List ℕ):ℕ :=
  S (5-ps.length) (Vk ps) (Vf ps) ps
theorem Vi (S:ℕ→ℕ→ℕ→List ℕ→ℕ) (ps:List ℕ) (p:ℕ) :
    prefixRun S (p::ps)=S (4-ps.length) (p+1) (Vf ps+(1 <<< p)) (p::ps):=by
  simp only [prefixRun,Vk,Vf,VD,List.length_cons]
  rw [show 5-(ps.length+1)=4-ps.length by omega,Nat.add_comm (1 <<< p)]
end A146126Cert
namespace A146126Cert
theorem VM (a b start:ℕ) (f:ℕ→ℕ) :
    sumRange (a+b) start f=sumRange a start f + sumRange b (start+a) f:=by
  induction a generalizing start with
  | zero => simp only [Nat.zero_add,sumRange,Nat.add_zero]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,sumRange,sumRange,ih]
    rw [show start+1+a=start+(a+1) by omega,Nat.add_assoc]
def Vh (S:ℕ→ℕ→ℕ→List ℕ→ℕ) (ps:List ℕ) (start len:ℕ):ℕ :=
  sumRange len start (fun p => prefixRun S (p::ps))
theorem rangeJoin {S:ℕ→ℕ→ℕ→List ℕ→ℕ} {ps:List ℕ}
    {start a b x y:ℕ} (ha:Vh S ps start a=x)
    (hb:Vh S ps (start+a) b=y):Vh S ps start (a+b)=x+y:=by
  unfold Vh at *
  rw [VM,ha,hb]
theorem Vp {S:ℕ→ℕ→ℕ→List ℕ→ℕ} {ps:List ℕ} {p v:ℕ}
    (h:prefixRun S (p::ps)=v):Vh S ps p 1=v:=by
  simpa only [Vh,sumRange,Nat.add_zero] using h
end A146126Cert
namespace A146126Cert
theorem Vj (m:ℕ) (S:ℕ→ℕ→ℕ→List ℕ→ℕ)
    (step:∀ k start b ps,S (k+2) start b ps =
      sumRange (Vb m b ps (m*m-(k+1))-start) start
        (fun p => S (k+1) (p+1) (b+(1 <<< p)) (p::ps)))
    (ps:List ℕ) (hp:ps.length < 4) :
    prefixRun S ps=Vh S ps (Vk ps)
      (Vb m (Vf ps) ps (m*m-(4-ps.length))-Vk ps):=by
  conv_lhs => rw [prefixRun,show 5-ps.length=(3-ps.length)+2 by omega,step]
  simp only [show 3-ps.length+1=4-ps.length by omega,Vh,Vi]
end A146126Cert
namespace A146126Cert
def trans7:=Uk data7
def trans8:=Uk data8
def trans9:=Uk data9
def trans10:=Uk data10
def trans11:=Uk data11
def trans12:=Uk data12
end A146126Cert
namespace A146126Cert
def tc7_1:Cache:=bcb 8 43 7 131362 104 0x841ff210a41083fe220c22107f8c04cfc20ff1801088402100061b0801c60045e100040060d420000885458400000161907ffe4236960fffc842a341fff90011f83fff111a5907ffc6026620fff8808c741fff10091b807ff210b0f0041c80065a007fcc42c7c00ff20018c8005f2003130006220103a000bcc00d0c0007987d1b8000f20f6190001c80063e000044064b4000088040e80000210b5cffffe621695ffffcc00d0bffff9105a37ffff21fa2affffe40062513ff8804c6227ff10010a4100011091c700fe20021cc0200402441803f907d88180001109342fffe43f62c400004024407fff907d880c3ff21032e184002210783000047e9c06000088caa0bfff220b4017ffe43f4d42fffc83c8d842000880a8081ff210148100002412a811ff8804c4823ff10010a0440100183208800221478107fc84290020ff888308041fe301330083fc60042010084001868200718011704001001834080002215100fffc8429e01fff90011f03ffe301322018020010440300003d890060000000f00800110916008442012540108803e0c002110004170042100f62e0084200003801008402458020100040d00401110952007fe42065c0083d03ec98010008841e001ff40fb16000c200102c0018003d87800300000080003f10010e000442012440008803e0900011000411000210000100001e81f644000044425d00000887c38000011019480000220122c000044021a80000088caa0000011093400000200220000004000d80000000008
def tc7_2:Cache:=bcb 8 47 7 35467170106 104 0xc7defe10db217fbdfc1fd632df7bffffc45dbef7f88718eb7defe1fdb211fc01c1fac3e3f78bbff584c7ef0707eb0e8fddfeffd6131fbbfc21d66a3f77f84368943eeff88f18487ddfe20db23003bfc1ff63a0077f83fa863feeff88798d7fddfe1feb20f7dbfc3fb62de077f83fec53c0eff07f50c77de00fff10eefbc0001e24ddf78000004733df7f7ff48767befe10db18bf7dfc1fd6315efbffffc442bdf7f88718d57befe1fdb189f7dfc21d634fefbf87fac51cdfbffff88839bf7f10e3166f81fe41c638defbfc838c617df177feb182fbe0e0fd62e5f7bfc21d68c9f07ffffa4713e0ff886d8427c00000e0104f7ffe1fd2349ef80003c4e13deff88f18f18bdfffff110317bfe21c6285efffc838c50bdeff90718a17bdff11e310279bfc21b41040f7fc0b89507feff80049c0fc5fe10da081f840003c4443f07ffffe5c07e0ff8875a10fc1ff10da321f801c3fac683f000003c0c87dfff88f1120fbfff0ff9601f7ffc41d6ac3efff88368507df377feb170fbe0e20da441f7c0003c5103ef8000405c07df00006f2f0fbdff11f3781f7bfe23c5383ef7fc4369687deff81712a0fbdff0009381f7bfc41d6a421080003a550420ff88ed8508400001e00c107ffe21d29820f80007c55041eff80f4a907c00f1fe9320f801e1fd0501f0038c36cc03e00008788b07bfff21e3260f7ffe1ff23c1ef97c436c583df17fff41007be2f20db500f7c1e3fd24c1ef83c3fa0a03df07186d9407bdffffe8200f7bfe43c6841ef7fc836d403deff886d8b040dfe0ffb1e081bfc1fd4280f37fc43cc58002ff07fd8c0005fe0fea14000401e0006400080003c91000000000016
def tc7_0:Cache:=.nd 35467170088 12 tc7_1 tc7_2
def tieCache7:=tc7_0
def tc8_3:Cache:=bcb 8 35 8 8464 79 0x104000006a00f90505401f11a2c803e0544d00408304a00808e17c0101133c80200466f003c8202e00788c06c00120517800222a5f00044143200088203c0010252680020281b00040001460f085070c1e01a0d180200a1220784283840f00d06863e00a140c5c2141e18b80683830f08409861e0120a0c3c000301877c882420f08507041e01a0d080200a120c3c400e812700509823e10a22047c0344008f8028501170840e022e0120a045c00030040c0144c0808000c803f01b20007c2144400f80688001f0050a002f11b5b005e0567400b84207001700905002df220a004025fbe007c86d2800f9062a801f12b4b003e238d4007c46c9c00f8841b001f03b23003e03614007c04c2000f80911801df2209003be2024004805ce000810e9a001020d0e0020418a2004049d8000808e3000100142b001e4185a003c040cc0008820f80010142100004085000004104c00008019000000019
def tc8_4:Cache:=bcb 8 36 7 68170000 78 0xe38e80d13e38000289e08e80004e00080283df9680d0adf8f08d92df8f01591df8e88409df8e80c08df8e80004df8790680df8781399df871060fdf8080283df7f88205df7f81293df7f80a0bdf7f80006a09e80514a08e800189f9e805149f96885189f9680d179f8e884179f8e809179f8e791118180002848000802837fff800067f8080280618e88511618e80d10618000289608e800046000802835f9680d0b5f8f08d8f5f8f0158e5f8e884095f8e80c075f8e800045f87906805f87813965f871060a5f80802835f7f882055f7f8128e5f7f80a0b5f7f80006229e80514228e80018209e8852e209e80d2c20968841f2096809162096800181f9e885171f9e80d171f9708dbc1f96905181f96884091f9680c081f96800031f8f106111f8f08e2a1f8f089c11f8f011bf1f8e904081f8e88c0d1f8e809151f8e800031f87902871f8788aa11f878129b05800028403800028401800028400000001b
def tc8_2:Cache:=.nd 68166160 53 tc8_3 tc8_4
def tc8_6:Cache:=bcb 8 41 7 603996437 79 0x7b801c2102afbffe0ff0b75fff07f85b900b040c4dc803a40e46e401d01e7f7200708821b803fbfecddc003a22ab2e000e207257000700f37b7fffc4417dbfffe1fe1edfffeffb0b6e07f7fd99b7007481eadb803a24d2edc01d1036d6e00710c34b7003881e8db801c24582dc00e0ff476e00687dbab70033fed03c805840a61e401d10e82f2007100077803f87acabc003a40a29e000e10e78effff900177703f87acabb81fc1d649dc01d21694ee0071842077003483a5bb7ffc5de24fc01c013107dfff010133efff803c59d80380261cebffe0201c75fff0078b39086fc6cb1c805802620e401d117547200e0898d390038080d9c01fbe365ce001d0254c7000708baf38003444c69bfffe04098dffff00f1a6e10df8d923703f7c6c79b803a22fa8dc01d036466e00e8099a37007008ca9b8037e3648dc01bf0b246e0070942837003845f01b801c064e0dc00e00f566e006893ce36fffc03d09b7ffc06068dbffe01f5a07fff80004030070414981803802a580bfff000120210dffd84001ffc00020002000000c000fdffb0c0000000000
def tc8_7:Cache:=bcb 8 46 8 25769878301 78 0xe83ffff8683fa0fff0e0808e8103c7820a7a040f1df70ee810003c4063a03ff1e0814e802fbf8202ba007efe080ae8017ff8202fa003efe080ae800c3bbec5ba000ffefb0fe8003c78207fa000f1df70ee80007b8789ba0000ff229fe80003fc4137a0000ef1e5ce80003bbec5ba0000ee2e20e800003c4107a000000103de7fffffffc739fffffefb0fe7fffff8a8979fffffe080be7fffc78207ea44ff0df804a904037bf442a4100de0d13a903fc37e025d3ffefef7056d0003782c21b3ffefe18136cfffbf81c2da63ff0df8046980037bf449a6000de0d19697ffc37e025a4820ddf30469103c77e00da440efdf306690ffc77e001a4020ddf30469003c77e00da4001de0d0a690003bc3849a4000ee1e126900037bec25a4000de0b0869000377cc11a400000000068fffff86861a3fffefff0f68fffc77e00da3ffefef70568fffbf8604da3ffefe070b68fffbf7cc19204ff0df804480403b8382920100defd0e480403783435200ffff000a2815fc37e010a0180defd0e280603783434a017f0df809180003b838285ffffff000a080003b838281ffffff000a03ffffb7cc8000800de0515000ffc3be0300000efee312000003bc389c0000000000e
def tc8_5:Cache:=.nd 17180004651 10 tc8_6 tc8_7
def tc8_1:Cache:=.nd 545391130 16 tc8_2 tc8_5
def tc8_10:Cache:=bcb 8 45 7 275146477883 79 0x7fe0fc21b433ff05f10da1bff81f086d0cffc0bfff9cb7fe01e1fce6fff00e30da4dff807186496ffc038431437fe00201e00ffefffffe72dff7ff90f133ffbffc83b35ffdffe25c447fefff10fcc5ff7ff886d0dffbffc3f9cdffdffc61b49bfeffe11d94fff7ff086286c0c3f83fa87425fffdfda2212ffe0ffa2d097ff07f48b813ff83fa894067fc3fd41203000000033017ff88790d80bffc3ff08c05ffc3fd4257f0fe0fea147f8bf07f50a0bbffbff95b021fffdfda2010ffe0ffa2e087ff07f48b03ffffbfb4381fffc1ff4440fffe0fe91607c0ff77a9603e003bfb4401f00001e2c00f7fff0ed1a07bff87fd2303d0383bd4e01e7fffffe740f3ffffed1e079ff8878af03cffc03b4681e7fc3ff4c40f3fe1fe91a0782ff7729203c07fbbd4901e03fddca480f00000f1d80780000082c03bfffffb5001dfffdffa540efffeef524077fff7729203bffc440a081dffe21e3b80efff100c84077ff87f4ab03bffc0406901dffc3ff4a80effe1fe942077ff08052103bff83fe5681dffc1dea5001ffe0fea24009ff0ff5040041f83fa8700200000005400fff10f21a007ff87fe12003ff87fa848007fc3fd4100003e0fea1c0000000000f
def tc8_11:Cache:=bcb 8 47 8 549822939669 78 0x207e0067859bc0200fdefb0780381fbdf60f007003441c3e00dfff0080b401bffdfff058037ffbdf60f00403f7bec1e00607ef7d83c00c00d1070a8017ffc02029002fff7ffc16005ffef7d83c00402c00309800803a20e2f0010073c798600200700817c00400dfff2380001fddf65500000740548e0000070838c400000df1e4c8000019e3a28ffffffc04121ffffff7ff873fffffeefb077fffffa01634fff1c33bec89ffe07f77d933ffc01d1076c7ff803a04cd8fff007400cf9ffe00708c333ffc00e107787ff801c0450efff0037ffd11ffe00677d913ffbfff010427ff7ffdffe6cc0f3ff80003902dfff00008203c00e108002ff9ffc000183ff5ff80003030007eff58905fc0fdfeb12040805820a300810074039101020070800382000fe0eb15040003a20a140800038038fc0fffff8801081fffff0ef0003f81fc1d62a07f0074459280fe0071041301fc00d10e4b03f7ffe2005407efffc3bc480fdfff0f78481fbffe0eb150057ffc000220071ff80003800e00708400000c3fe0000f001801c2100000100b40580c00200e78f08000010df0d1b00002000006400003fffbc5800007eff583000001e01611000001e2103e000003c04948000006f8f0b00000000001d
def tc8_9:Cache:=.nd 549768405525 12 tc8_10 tc8_11
def tc8_13:Cache:=bcb 8 49 6 833223664404 79 0x53e06000e011a9f02fff6fe074f80807b85caa7c0403be0c753e0201de16369f01007f84a54f80800380557fc03fffe227bfe01ffff0035e7017fff809cef808003c05071c05fffc22637e06000e1119bf0100070898d381c003804569c0dffdbf8134e0301ee1729a70180ef831cd380c077858d69c0601fe12734e03000e013d9f070076fe0ecf818407805367c0461dbf83b3e02101e014d9f0100f78b8ecf80807b89c467c040200124b3e0200fe23259f01000f00a6cf807fffc00247c0003dc2e523e0000ff0944bf8007fe86165f810003844828c0003dc2e51460000ff09389f08007f84804f810407804e27c0803dc2c193e00101e01389f00008004924f80003f88c91fc081ffbf918fe0030edfc8c7f0007fefe423f80003c02321fc0001dbf918fdffffff005c7efffffefe42300103ffbb12180001ffdd890bffffffeec485f0400f707a22f820077839517c1001fe0228be0401ef06285f02007f07a02f810003c05617c0003de2f48be00010009505f00000780a41fc003ff43070fc08001c2230420001ee17282100007f849a0f810407804807c0803dc2c183e00101e01201f00008004920f80003f88cc03c881ffbf8381e400ffdfc1c0f200078041e078fffffc45603c7ffffe00281e3ffffdfc1c000000777e7c00000000002e
def tc8_14:Cache:=bcb 8 49 6 6871981236517 78 0x3e03ffffff815902000003c13c01000000007dc084000ff01ae041fff7f5857020007c018eb810003c1ea8dc08001e0054ee04000807c2570200003fc15780fc0201f013407e0000f019603f00807c04a02083fffad2500fc61dfd65a807e0fffeb45403f0078fba8a01f803c0393500fc01dfd65a807e00010085403f000077aea01f7ffffad14c17c0001e09a427e0001f02d2041007fff06902080043c0f480fc0203f022407e0010f055105f00000022805f83ffbecb402fc03c0063a017e00f1077500bf0000082a805f7fffffcf402fbfffdf65a00820010002d003f00f80b26801f80404210400fc0201ee3a007e01001255003f0008002a801f8003fbc63c184001fe029e0be01e0f54cf05f00f002b2782f8003fc0f386fc01dfd659c37e0001005ce1bf00007792705f807800c7382fc00002081c17dffffff3ce0beffff7d8e70278003fc013811c001fe009c08621dfeb10e041080ff81e702083fffaca38104003fe019c07e21dfeb10e03f080ff81e701f80b80149380fc03e20cc1c07e01f0164ce03f00f07992701f807800c7380fc03bfd621c07e0101f820e03f00800940701f803c7dd4380fc003fe079c07e0001005ce03f00007792701f80000410380fbfffffe79c07dffffeb2820000000782000000000000e
def tc8_12:Cache:=.nd 6665839583509 9 tc8_13 tc8_14
def tc8_8:Cache:=.nd 829130084640 75 tc8_9 tc8_12
def tc8_0:Cache:=.nd 275146416685 8 tc8_1 tc8_8
def tieCache8:=tc8_0
def tc9_4:Cache:=bcb 8 30 9 8464 78 0x80000091ffe40191f0850dc7c034341788da0c5e056541708d14c5c21023170150f85c03017170000905be440c10097db43e436740f9061e03e256760f88e25c3e236370f8841083e0763b0f80d8303e030210f8098203e0242b0f1041403c2344a0f08405c3c200390f0140803c020350f00008c3be24060ef8806c2061a330810e9302041a11081061cc2025a3e08093a64202388b0801b97c2002837079861f41e438ad079099e41e41841078961fc1e20054078118ec1e0260b0780812c1e0002d018028980240a350088a9280220a10008820980204a310080a0ac0200a0b008000940060a440017a0340042a86001028cc0040838000fa01c003e02000092a080022a450008a1580020a0e0008205c00200490001a8c800048410000282c0000024
def tc9_5:Cache:=bcb 8 35 7 1057296 77 0x40000004d7ffff1092ffffe0095ffff88123f8f8850e7f1f01a74fe3de54c5fc40430b3f8800e3e7f10013b0fe1fe4745fc3c4207bf8780c127f0f01222fe05e0a21fc044150bf8080ac17f010051cfe0200821fc03c95b3f8078a127f00f050afe01e001c6bffc1458b96f850b171e00a222e3be34405c03c1458b7ff828b0f2df0a161e3c014443c77c688078ef850b0f00f05161dffe0a2c34b7c2858596f850b0b1e00a22163be34402c77c28585807828b0afff05160e5be142c1c780288838ef8d10071df0a160e01e0a2c1bffc145829ef8520052e00a240a5be34441478020b828ef890c051df00460a3bc442c0cb7c285818f00511031df1a200601e0a2c0bffc145810780054020ef1096029be149804f8029b809ef8d34013df0a40025c0108c04b7c4860096f8024011e0f02e023c000e40477c011808ef101b0002f054c0001e009400003c10000000049
def tc9_3:Cache:=.nd 1057056 60 tc9_4 tc9_5
def tc9_7:Cache:=bcb 8 36 7 135278864 77 0xc08e80005c00080284bfff80007bf9e80504bf9680d0dbf8f08d93bf8f01592bf8e88d1bbf8e8840bbf8e81519bf8e80c08bf8e80005bf8790680bf878139cbf871060dbf8708e1bbf8080284bf7f90287bf7f8fa00bf7f88a98bf7f88285bf7f88206bf7f81293bf7f80a0cbf7f80281bf7f800077f870805f7f8700861429e80520428e8002340a680526409e8854b409e80d48409688427409680920409680024408e8f817408e88041408e80023408e790213fa6805083f9e885243f9e80d243f9e805083f9708dd13f96905233f9688d413f96885103f968840b3f96815373f9680c0a3f96805053f96800053f8f106153f8f08e363f8f089de3f8f011da3f8e9040a3f8e88c103f8e800043f8e799263f87902893f8788aab3f87812a30b80002850b7f000010b7ef8802078000285077f00001077ef8802058000285038000285037f00001037ef88020180002850001002a6000000027
def tc9_8:Cache:=bcb 8 37 6 541073685 77 0x13f0b8014b8f8020002c04000002e000000016ff0b8014b7f83c20ac3fc1e01571fe0080016bf8f801445fc3bff62afc3e005017e1700a8ebf077c74b508020002a83feffb0541ff785869f40800044f9ffff63a7c02000010a000001682000000b4085c00a5a041e10551020f00ab081004000b4080000059fe3e00510ff0effd8a7f40800043f9ffff639fc3e00510fe1700a987f07c45973f83e04cb1fc1e11578fe0f0828a7f07840cb3f83c04ae9fc1e01324fe0f002827f077fec53f82041001fc1002280fe07903a67f03c45e43f81e03cc9fc0f00e20fe01000087f00080073f8003de01fc001106cfe000800a7f0003fc63f800040d1fc0000f30fe00000027effffec72005c00a58fe3e005807f0effdc63f0f801601f85c20af0fc2e015747e0f081b83f07803611f83be3ad08001000143e81000081f3fffec70f8040000008000002c011700296000b8014b0003c20aa8001e0155000008001600000000b
def tc9_6:Cache:=.nd 539230490 4 tc9_7 tc9_8
def tc9_2:Cache:=.nd 135275264 32 tc9_3 tc9_6
def tc9_11:Cache:=bcb 8 42 8 2147492117 77 0x3800fff1b19e000b8094fb8001f11797e0007c0d8ef8001f01321e000780d5438001e02320e000404a0fb800101178be000400c97f8001000f37e0003c49dff8000f00b4be00004080c78000100f2be000000c0cb8000001f41e0000002cf0600000000b1200040001447ffeffb0111fffbc2c10410000000b1020000002c4002e0050b1000784145c4001e015201000040002c2800100000080004000001023e00504040877fec141003e005000400b80541c1001df1d100240040001408ffeffb01023ffbc2c0c08102000040203fffec1c08002000000060000002c0102e0050b004078414500101e015180040040002c010000000b0008f8014100021dffb0500040800010000ffffb070000f8014100002e0150c00007c458580001f02617000078454740001e1050500007840c2c0001e0252100007804c240001e00501000077fec140001020800000040088800000f2071200003c45c8c0000f01e1900003c03820000020000400000080018000001ef000000004406800000100050000003fc18000000201a00000003c300000000001
def tc9_12:Cache:=bcb 8 44 8 17314099492 77 0x80800f1012b8000fffec2780001e1063a80000f1f81680000f00f5180000e1f40f800000101418000000f0087ffffffec077f80fffec257f801e1f8787f801e117767f801e0f4427f801d116ac7f800f2094c7f800f1f8737f800f113997f800f0f02b7f800e0ec547f800e01f6a7f800dffc4b7f800dfec2d7f80001014a7f80000f0267f7ffffec257f7fff0ec497f7ffeffc3c477fff1f106437fff1f107417fff1f10740821d1dc1740802d1f62340801e0ff5e40800f1f1094000ff1dc2040001e1f60e40000f0ff5840000e0fe114000001f1213f821d1dc173f80ff1dc203f80ff0dc1b3f801e207743f801d206aa3f800f2f9333f800e1ff793f800e10fa93f800e0ec543f80001f1353f80001e00c3f7fff2f1443f7fff2e00d3f7fff1dc203f7fff0ec493f7fff0dc1b07801d00409077fff0111a077fff0000c03801d00409037fff0111a037fff0000c01801d00408017fff01113017fff0000c00821cf0c2100802d0163700802d0040a00801e1083600801d1041000801cf1e2600800f011230000fef0c2400001e0163100000f1083e00000e104120000000113600000000012
def tc9_10:Cache:=.nd 17182097456 27 tc9_11 tc9_12
def tc9_14:Cache:=bcb 8 47 7 51808178483 77 0x7a77ff07f101f4effe0fdd0fa7e3fc1fc42ecfe7f87f882d9fcfeffee81b3f9fdfeed0567e5fc1fc42ecfc803bf9c5d9f8fffffc0cb3f1fff0e72367e3ffdfee42cfc7fc43a8659f8ff0ff10bb3f1fe0fe216e8e5fc1fc42dcfebf87f882b9fd7effee8173fafdfeed04e7e6fc1fc42dcfcc03bf9c5b9f97ff8739173f2ffeff720e7e5fc3fc42dcfcbf83f885a9fbff0ff10553effffff818a7dffe21d4314fbff87f88599fbff0ff10533f0fe0fe21667dffffff030cfbfffbf9c599f7ff88750c33effe1fe21667dffc1fc42c8fdff87f88291f7fffffc0c23efff10ea1847dffc3fc42c4fdff87f88289f7fffffc0c13efff10ea1827dffc3fc42c3fbffbff75687f7ff07eea40c0000f0e72017effc41c4382fc0384334d85f800007c370befff11ea2217dffc41c4402fbff84334d81fbff0ff10503effffff81807dffe21d4300fbff87f885803c0707ee8700700e0fdd0e00dffc21e46801bff8438430037ff07ee8700380e0fdd0e00601c1fba1c00bff843c8d8017ff087086002ffe0fdd0e00301c1fba1c0040383f7438007ff80f48d000ffe10f230001ffc21c218003ff83f743800000787bc1000000f0e516000001dfba1400000007a4a80000000005a
def tc9_15:Cache:=bcb 8 46 6 1103806603573 77 0x3fc0003ffc0dff0000f1072bfc0003bfaceff00001ff0cffc00007f7d2ff000000ef77fc0000037c8ff00000010c3fbfffffffd6c001ffffe02e0207ffff80b800a000fe0160027ffbf6c18009ffeeeb0e000bffff80b800202dfe52e00080783954800201dff5620008003f80b0c080fffdb1c30003fff6c70c000000f06c300000037c60bffffffdb1c20000007807040001dff3241000000001a03ffffffef3002ffffff80b0088000fe014021fffbf6c10087ffeeeb100203ffff80b008002dfe52c02000783957008001dff5800200003f80b0048000fe0000100003f8000028000fe0000080003f800001023dfe5100040877f6c5001003dfe50000400b7fd47001001defd400020407f80400080fffdb1c0020007f800000023dfe5100000877f6c50000101fe01000003fff6c7000003dfe51000000b7fd4c000001f0f65c000007c0197000001e0f57800000783945000001e0e32c00000780161000001dff3240000077f941000001dfdb1400000407a0000000100027c000003c79d3000000f0f78c000003bff99000000efee200000007f80400000001e01c000000073c000000000f06c0000000380500000000df180000000001a
def tc9_13:Cache:=.nd 1103806603556 12 tc9_14 tc9_15
def tc9_9:Cache:=.nd 51808174352 4 tc9_10 tc9_13
def tc9_1:Cache:=.nd 2147492112 7 tc9_2 tc9_9
def tc9_19:Cache:=bcb 8 44 9 2199023329816 77 0x80041bc301b80041bc101b80003be443e80001e0289a80001de664f80001de202980001be645080001be402080000004a638000000289d7fffffe5e6c7fffffe18377ffffe048847fffe1e3a407fffe1e182b7fffdfe5a3c7fffdfe38417fffdfc302017ffdfe1a1610ffe1e1a0410ffe1df800101fdfe1a1110001de462110000002a0f0fffffe3e170fffe1e1a0a0fffe1df8010bffdfe1a1608ffe1e1a0408ffe1df800080fdfe1a1108001de461c08000002a0f07ffffe3e1707ffe1e1a0a07ffe1df80104ffe1e1a0404ffe1df8000407dfe1a1104001de461404000002a0903ffffe3e1303ffe1e1a0903ffe1df8010101e3e1a400101e3df8120101dfe101d0101dfc300c01000202a210100002080000ffe3e1a1c00ffe3df800002fdfe1a0c001fdfe1a0c0017dfe1a0c000fdfe1a0c000c1e0080a000bffe1a0d0007dfe1a0c00061e0001c000200000120001e3e1a330001e3df8120001dfc300c00003de463a00002004f0300002002a7200001e2081700001e0469e00001e0080a00001e0001c00001de663f00000202a63000001e3e7000000022a5d0000002082300000000012
def tc9_20:Cache:=bcb 8 49 8 2216337346624 77 0x1fbf90011d50efdfc6008ea877efe20047543bf7f0c223aa1ffbf84011d50efdfc1900710e7efe0c4074037f7f06201c01dfbf81110e222fdfc0818ea9e7efe0404b0033f7f02023a033fbf81011c007fdfc0808700a7efe00c07ac13f7f00403f60dfbf80200e21cfdfc00916ea3fefe004879e8bf7f00227ba2ffbf80111f7a0fdfc0088ea87fefe00443888bf7f00207b86bfbf80031d53cfdfc0009ea9c7efe0004f1037f7f00025a86dfbf80012c00cfdfc0008faaf7efe000479147f7f00023a033fbf80011c007be7d00087288c03e007c3a02601f00203d84900f80010f51d807c000872063f5e000439459fa000041ca08fd000020d4007e7c01007d90bf3e00447b43df9f00221ee2cfcf80020e50a7e7c00106a00aefe800439430f7f60021ca1807f80100e04e03fc00087025001e007c3a02400f00203d84800780010f51e003c00087206000e007c3a02400700203d84a00380010f51e001c000872060006007c3a02000300203d83800180010f516000c000872060002087bfc084001005e1f46e000802f0e80a00040100f61f0002007c7a040001003e0044c00080110f52d00000807f815800000803e89000000401d02400000111ec3e00000080f409000000083d51400000041c82400000000000a
def tc9_18:Cache:=.nd 2216209547296 27 tc9_19 tc9_20
def tc9_22:Cache:=bcb 8 49 8 4398180745749 77 0x1fff800e1189afffc007083d57ffe003808b67fff001bffebffff800cefb2ffffbfff808307ffdfffbffd3bffefffddf66f80f9ffe00011847bfff08003c05dfff80005201ffffe0000100f800e10800807bfff80002affe7ff800038fff5ffc0001c18000fdfeb1b0bfc07eff58d85fdfff7fac6c17f0019ff6900bf7ffdffb38043bfff08003020dfff84001c102fffc2000e080821c0eb1704040160829182020074039881010037fd600080800e10009040007f075900200007441438100001c01cb8080000d00d1103fffff8801981fffffc3bc000fffffa1d60007f861bfeb1803fc07f0759001fe0074459d00ff003840aa207f801c0eb1703fc0071041d81fe0034439e40fefffe2007c07f7fff0ef1b03fbfff1002201fdfff87bc340fefffc1d64000b7ffe00014003ffff80000001e3ff80004400f001c210000077fff00005002bfff0000a800ffffc000000070ffc00022003800e10800001bfff800028007fffc0000000307fc00024001800e10800000bfff8000280040033fec540020019e162e000802d01604000400e78f0a00000437c34880000200000a800000fe0eb0c000007effd90800003f7fac1c00001fbe163c000001e016170000007884168000003c049e0000001be3c3a000000000030
def tc9_23:Cache:=bcb 8 50 8 6597069902395 77 0x20ffffffef00c83ffffc3f88420ffffe1eda0d80ffff837941a0087fe1eda008011ff87b68020027fe1eda008002038bb682e00080e0fc50780020383b542e00080e0de5098001ffffbbc0e0007fe2eda058000038bb682e00000e0fc50780000383b542a00000e0de5067fffffffc0015ffffff10e20a7fffffc3bf039fffffe2eda0b7fffff83f6435fffffe0fc5077fffff83ba439fffffe0ed50a40420383b542101000e0ed508403fffc03844d00fffe0fea1c403fff83f641900fffe0ed50801ffffbff556007fffe10d93f01ffff83f555c04000e0ee54a00ffffbfb953c03fffe0ee54a00220383b542000800e0ed508001fffc038448007ffe0fea1b001fff83f6418007ffe0ed50800120383b542000400e0ed508000fffc03844c003ffe0fea1c000fff83f6418003ffe0ed508000a0383b542000200e0ed5080007ffc038434001ffe0fea190007ff83f6418001ffe0ed5080004003bfbd04001000efdd0b0004003bb541400100000e11d0003ffffbe250000fffeed5040003ffc3fa8f4000fff0fd92d000217bfb541800080e1ed53c0001fffffbcb40007ff10e11e0001ffc3be1b00007fefed5060001ff87fa9ac0007fe1fd9120001ff87b54280007fdffe52300001bbfb54bc00000e1ed53700000000386700000000000b2
def tc9_21:Cache:=.nd 6597069902360 77 tc9_22 tc9_23
def tc9_17:Cache:=.nd 4398071685653 14 tc9_18 tc9_21
def tc9_26:Cache:=bcb 8 52 7 9900033847573 77 0xb7f8000080006b7f7c08080018b7f7c07f8758ab7f7c07f7fd8fb7f7c07f7858bb7f7c00f01305b7f7c0079040ab7f7c0078110ab7f7c00080018b7f7bfff87f82b7f7bfff87780b7f7bfff8758ab7f7bfff80786b7f7bfff7fd8f97f7bfff8778b77f800000000977f7fffeffd8377f7c00f00b0c77f7c0078841577f7c0000001567f7bfff7fd935837bfff8758c4817bfff7858d47f8000000808400000000000038f800000000738f7c00f00b0c38f7c0078841138f7c0000001337fc00000000037fa00000000037f900000000037f8c0078840037f800808001237f8007f7fd8f37f8007f7858e37f8000f00a8337f800008000637f7c0808001237f7c07f7fd8f37f7c07f7858b37f7c00f0130537f7c0079040a37f7c0078110a37f7c0008001237f7bfff87f8237f7bfff8758a37f7bfff8078637f7bfff7fd8f27f7c186ffdb027f7c007103c727f7c006ffdb027f7bfff87f9b27f7bfff7fdad1fffbfff880051838007f8759b1837c07f8759b1837bfff8759b17fbbfff8800517f9bfff8800517f8bfff8800517f840168829017f8400f0071417f840078800617f8000f0828c17f800078071317f800070068617f800000802017f7ffff07d8c17f7ffff0758017f7ffff0058d17f7c00f08b3917f7c0079041917f7c000080160817c07f785880817bfff785880000000000000
def tc9_27:Cache:=bcb 8 51 5 35184507363360 77 0x4407f8000000c880fefc004557101fdf8008212203fbf000006440007e0220a687ffefc4083530fffdf8808b921fffbf01105743fff7e021e828603f7c003d5705ffef8007aae08005f010f53c1000bdfe1e02820017bfc000903fff78007aae07ffdf2e0fa5c0fffbe3e216c81fff7c787ea303ffef8f0854207ffdf101fd8c0fffbe021eb3801fefc007815001fdf800002a0007bf101fd0400077e203fa080006fc407f4100009f8787822000040020f5c4000080003c0a8000100003c1d000020000003200003f1f10a1c00007e041ea67ffff083c3c10ffffe00107ae1ffffc0001e053ffff80001e0e7ffff00000014ffffdf8f905a1ffffbf1f11b2bffff7e205faa7fffefc4045d4ffffdf8797e19ffffbf0f20c43ffff7e041eb87fffefc00bd50ffffdf8017201ffffbf0020563ffff7e003ea07fffefc007d04ffffdf800f201ffffbf001e053ffff7e0022a87fffefc004108ffffdf8007838ffffff010f541fffffdfe1e033fffdfc7c42d87fffbf880fed8ffff7f010f5d0bffefe001e13101fdfc007818101fc00000034203f7f00000683ffffe0220a802ffe7c003d5601ffff8087a9803ff7f1f10b6007fefe203fb100ffdfc043d64001fbf800002c00037f101fd000002fe203fa00000000083d70000000000f028000000000f07800000000000e
def tc9_25:Cache:=.nd 35184506442026 3 tc9_26 tc9_27
def tc9_29:Cache:=bcb 8 52 6 74766857810453 77 0xf017efffbc3d2f017efffb82c9f00a0ffffc000f009effffc001f0090ffffc000f008effffc001f0088ffffc000f0086ffffc001f008308f3c144f00830873bec5f008300f3c140f008300b3c547f00830073874ff00810403c014f008103fbbeccf00810003c005f0080fff7bec1f007f08f3c144f007f0873bec5f007f0403c014f007f03fbbeccf007f00f3c144f007f00b3c54bf007f0078059df007f0077c998f007f0074055bf007f00740145f007f007400cbf007f0073c95bf007f0073c4c8f007f0073c141f007f0073bec5f007f00738340f007f007382c5f007f003c4209f007f003bc8a9f007f003841d9f007f003805e3f007f0037c799f007f0037c387f007f0037becdf007f0003c014f007efffc400bf007efffc3bc0f007efffc041df007efffc0005f007efffbffcbf007efffbc816f007efffbc3d2f007efffbc002f007efffbbeccf007efffb82c9afffffffbc00c7fffffffc00127fffffffbfbd077ffffffbc41077ffffffbbfc2720007ffbc00b70ffffffbc00b70001ffffc00870001fff7bec370001fff782c67000000b3c14b700000077c58c7000000740151700000073c55070000003c02166ffffffffc01a0800203fbbed30800003fbbed207ffffffc041107ffffffbffcf07ffffffbbed2020007ffc0010001fffffbfacc00002000000140000000000012
def tc9_30:Cache:=bcb 8 53 6 140763258229292 77 0x17ff00ffc3ba4c87f807fe1fd2b43fc03ff0fd8420fe01ff877ca503f40ffc3ba4b80f80bfe1dd25bffc0bff1ee925ffe05ff7f7204fff02ffbf7d047ff80803dddc5bffc0400feff45ffe020077f72afff01003bbf987ff808001fe2b3ffc03ff1ee96cffe000007f8843ff01ffc7ba431ff800001fe210bfbffff0fe91c5fdffff87ec0a1ff01ffc7ba420ff800001fe2105fc080f0ee4542fe0017ff721a17f0003c3b9140bf8000001e0c85fbffffff07642fdffffff721a17effffc3fe680bf7fffe1fd0e05fbffff0ee45027e7fff87f4ae1010203c3f5070808001e1fa838403ffff10e938201ffff886c0a100ffffc3f50707f810001dee183fc07ff1fe9481fe00000878880feffffc7fa5905f9fffe1df2a82000020edf414100000786fa1c08000003bbf0804000001dbe82820000000000900ffffff8784b807fffffc3be1203fffffe1be8701fc07ff1ef9340fe03ff8f740007f00003fc3d903f800002002981fc00000ff0200fe00000785b607effffc7be5a03f7fffe3dd03817d01ff0ee92c07ebfff87749603f41ffc7ba4701fa0ffdfdc8080fd07fefdf40c07e8000f7771603f40003bfb9801fa0001ddfd000fcffff1ee94c0040000007832001ffffffb90d000ffffe1ff2e8007ffff0fe82c003ffff877218000ffffc43a4b0007fffe1fa8280000000eefc20000000076fa0a0000000000023
def tc9_28:Cache:=.nd 140763258167605 22 tc9_29 tc9_30
def tc9_24:Cache:=.nd 73117623918885 14 tc9_25 tc9_28
def tc9_16:Cache:=.nd 8864946729237 7 tc9_17 tc9_24
def tc9_0:Cache:=.nd 2199023329607 61 tc9_1 tc9_16
def tieCache9:=tc9_0
def tc10_4:Cache:=bcb 8 33 10 8240 118 0x3070000070b83a80d83c3d40a41e0fa04e06ff80050043940d8001ca06b0f1e01c9878780ce9383a83f47c3d428a3e0fa135170f40548b83c80e45c1c01921e2d00890f0f00a28783c04b43c1c01821e0000988187287e404380332005a0169001e0190800780aa400380312000001284e0ea0fc1f0f50a20f83e84d05e3f65902f10b1c81717509a0b87e87205c3d01502e10a1581707c0380b83c80e05c1d40682e0e00c81700101c08083e1e03e5f65401f2ec2840f90595607c7f0cb03e3f62501f1e81380f88d8b207c3ec0e03e1f01401f0f30200f879066078be8ff03c5d03601e20a40c0f0fd0ce0787e06b03c3d00d81e1e01440f08d0fa0783e00d03c1e02581e0e00c00f00101a0780002603bfe40381dff0098081f6894040bf4680205da0a0102ec26c081068b004081ce00203f85e8101172400807a08603cfb0ba01e7b81780f2fc3f80797996603cbb05901e4185e00f2033e8078f98d603c7807201e2265180f10314c0787981a03c3c06701e1c01e0030e50fc009728940047d4670023ca090011e40b40088288e0043d0350021ca068010e00cc001f28d0000f50120005ea638002e512000172094000b402d00040a620001f5184000fa0e4000794100003c80d8001e01900008a8a4000410570001e02a8000e50340007006200000025
def tc10_5:Cache:=bcb 8 36 7 6422800 118 0xfe0000030fdfff902efd180050efd1008534fd1000d34fd0888de8fd0810530fd0808d55fd0808513fd080840dfd0801549fd0800c0cfd0800506fd0800007fd0090619fd0088e42fd00889fffd00811f9fd001040cfd0008c13fd0000005fcfff993afcf91028bfcf908ab5fcf9012ab94f18028694f08000194f0788028cf1802868cf0800018cf07880288f18028688f08000188f07880284f18028684f08000184f07880282f18028682f08000182f07880280f18028680f08000180f0788027ef1802867ef0800017ef0788027d72802bf7d71800357d710f82d7d71080697d71008657d71000327d70f90337d00905127d0088d487d008153c7cf91061a7cf908e4d7cf9089f87cf9011ef7cf8904137cf888c177cf8889157cf8799167cf28028e7cf1902ad7cf188ad57cf1882907cf1882097cf1812c87cf180a177cf1802867cf1800097cf09000b7cf08881b7cf0880077cf0800017cf07880218f10028d15080050d150008514150000d1314f18028d14f10028d0d080050d0d00085140d0000d130cf18028d0cf10028d0af10028d09080050d090008514090000d1308f18028d08f10028d05080050d050008514050000d1304f18028d04f10028d04080050d03080050d030008514030000d1302f18028d02f10028d01080050d010008514010000d1300f18028d00f10028d000808515000800d1400080050d00000fc1300000841b00000090e000000030
def tc10_3:Cache:=.nd 6422578 13 tc10_4 tc10_5
def tc10_7:Cache:=bcb 8 39 8 539099664 118 0x382f070801efee1f0008dfbe1e2401bf784000037ef0780006fde0e2004c5bc3e0a0387787c14070af0f8286e0de1f0501c13c3e0a1b8183fc283703000050c605fff1a1dc0bc5e0a1b81787c143700f0f8280dfffff0006bfdc3e00117f83fc683aff07f8500dfe0101b1cbfc01e56377f80006896ff0000406dfdfff2a24bfbffe30157f7ffc001afef9086805fdf1f2727bfbe23f8017f7c44305efef880e15dfdf10131abfbe1e463f7f7c3c4c26fef87198bdfde210509bfbc402a437f7880141afef100203dfde1f2521bfbc3e281b7f787c1406fef0f80044020ff0a0d7ffffe0060ff84002891ff07f8d11bfe000f8137fc0001042ff7ffc48b5fefff1112bfdefe2007603c5e0a0cc0783c000580f070801afee1f00085fbe1e2400bf784000017ef0780002fde0e200345bc3e0a0287787c14050af0f8280a0de1f0501413c3e0a1a81787c14050207f8506a020ff0a0d4040001432807ffc686100f178286a01e1f050d3ffffe000c7fb87c0020ff07f8d079fe0ff0a013fc020362e7f803cac58ff0000d109fe000080d3fbffe543e7f7ffc6024fefff80031fdf210d003fbe3e4e447f7c47f000fef8886081fdf101c203fbe20262c7f7c3c8c6cfef8789841fdf0e330e3fbc420a127f78805474fef1002831fde2004073fbc3e4a307f787c5034fef0f82809fde1f00081fbe2001003f7c3c420816f7f080101defe100202bdfc2004037bf8400802f7f0801003fff00300005fe147e00080029bc000ff8d35800100082f0001fe24580003fc00c8000007811000000005b
def tc10_8:Cache:=bcb 8 39 6 2424320277 118 0x2e1ffe0000dc1ffc0001b81ff800036ffff00006df7fe0000dbe873fec6b7c7f7fd916f82d0153adf05a00a0dbe078459bb7c0f013396f81d11592df03a2066dbe0740969b7c0e809956f81cffb1adf01e41005be03c08a7b7c0717b816f80e2075adf01c22f55be0384399b7c0700f3f6f80e00e26df01be5cedbdffc8008b7bff888416f7ff1001adeffe1fe3dbdffc0821b7bff8079b6f7ff00006deffdff644bdffc000d87c0678588ff80000019feffbff60bfdff7c2c4783ff8001aeffff00035df05a00a6bbe074415c77c0e80aceef800000357f00000002fdff7fec05fbfef8580b07ff000055f7fe0000abe000000048406785868fa1cffb191f05a02a423e074034647c0e78ea6808000001900ffbff60a01ff7c2c33fc7f7fd907f80e00d00feffc1f601fdff7fec03fbfef8d88727ff00034e2ffe00009c3ffc000d384168029a7081d10560e103a02ae9c2000000d383ff8001a703ff00004dfffe00009beffc000137d0e7fd8c6f8feffb20df05a02a71be0b4014137c0f08b366f81e02670df03a22b21be07440cd37c0e812d26f81d01328df039ff631be03c820037c078114e6f80e2f700df01c40eb1be03845ea37c07087326f80e01e7cdf01c01c49be037cb9d37bff900106f7ff11080deffe20031bdffc3fc737bff810426f7ff00f34deffe00009bdffbfec827c168029a3f800000187effbff608fdff7c2c417fff8001a2fbff000345f05a00a68be074415d17c0e80ac42f8000003420019e16183e873fec607c1680a900f81d00d181f039e3a68000000006
def tc10_6:Cache:=.nd 2424312080 1 tc10_7 tc10_8
def tc10_2:Cache:=.nd 539099424 85 tc10_3 tc10_6
def tc10_11:Cache:=bcb 8 45 8 8623501589 118 0x3c3c01e40017e0e0ff1eb2df0700f10289783803c439e3c1c01c21a2be0e0002002df06fff0fd85f7f88747ac8bbfc1fe3d65bdfe0ff0eb26eff016902a6f7f807885aa3bfc03a42bffdfe01d0fb51eff00e87591f7f803cc212bbfc01c41d67dfe00e11efaeff00707db977f80008012bbfc0003de1ddfdfff30068efefff9778977f7ffc7acb7bfbffe1f6c9dfdfff0eb267ff00e81294bff807404c29ffc01c22e54ffdfff020217fefff80786bbf8074094a5dfc03a02614efe00e1172a77efff81010bbf7ffc03c35cfc03a04a48e7e01d0130a73f00708b95b9f7ffc08085cfbffe01e1ae3e01d0251f71f00e80984b8f803845c81c7bffe04030e3dfff00f0d70f016812a4b8780b404c31c3c03c22e84e1e01cf2d3a70f00781015b838078094f1c1c01e22e9ae0e00df2d1670700001024383800003c5dbfc05a04aacdfe01e117cb6ff00f01b2cb7f807804ca1bfc03a06afadfe01d00b4b6ff00e78d9337f8073c2c99bfc01e250b0dfe00f117bd6ff0078194837f803c03d0dbfc01c42ffcdfe00e00b676ff00001023b7f800003cd5bfbffe060a4dfdfff00b556fefff78d9285f7ffc0003427bffe0000211e00cf0b04087000000030437ff7fec0421bffbe16080fffff0000d07f7ff8000683f80b4014341fc03a20a380fe01d0152707f0000000682f7ffc0000411c0000000008dffdffb00046ffef858001ffffc000040fcffe0000207e00000000027000000000137ff7fec0009bffbe160003ffff0000101f1ff8000080f800000000040019e160601e21cffb0600f01680a8400780740341803c039e3a2601000000006007ffeffd80803fff7c2c0c01c1fdff61000e00e00d00006fff07d800037ff7fec0001bffbe3608000fff0000d0000168028680000744146000003a02a3a0000000000d
def tc10_12:Cache:=bcb 8 50 9 137976021786 118 0xefeffe8efd836bfdffa5bf606aff7fe86fb006bfbffe1c220eafefff0f8183abfbffc3c1a19afeffe96fd835bfdffa5bf6066ff7fe86fb005bfbffe1c220e6fefff0f81839bfbffa5bf60d6feffe8efd8353fdffa5bf6064ff7fe86fb0053fbffe1c220e4fefff0f818393fbffc3c1a194feffe96fd834bfdffa5bf6062ff7fe86fb004bfbffe1c220e2fefff0f81838bfbffa5bf60d2feffe8efd8349fbffdfbec3027efff06fb0f09fbffa3bec3120effe8f7d81881bffa3df606202ffe8f7d818803ffa3df6061fffffff8004c7fdffa5df6101ff7fe877b01c7fdffa1dcc001ff0068f730987fbffe1e224a1fefff7f7308c7fbffc4006141fefff0f8692c7fbffc21e42f1feffe977d8487fbffa3dcc260ff7fe96fd8183fdffa1bec010fefff87088383fbffc3e060e0feffe96fd8343fbffa3bf60d08f8068efb02023c01a3bec0808efff7efb01823bffa3e162008effe8f7d01c23bffa3bec080878068efb02021c01a3bec08086fff7efb01821bffa3e1620086ffe8f7d01c21bffa3bec080838068efb02020c01a3bec08082fff7efb01820bffa3e1621082ffe8f7d01c20bffa3bec080818068efb02020401a3bec08080fff7efb018203ffa3e161d080ffe8f7d01c203ffa3bec0807ffffff7f0341ffffffbec0707ffff88010641ffffe1c327907ffff7efb0141ffffc3e163507f80696fb0d41fdffe1e204807f7ff10010681fdffc3c326f07f7ff07ff04c1fdffa5e165507f7fe977d0241fdffa5bec0907f7fe878306c1fc01a5bec3307effffefb0c81fbffe2004a107efff8790aac1fbffe1dfc4e07efff7f9040c1fbffdfdec5107efff7f0312c1fbffdfbec3007efff10099a01fbffc40049b07efff0f8eb801fbffc3df43307efff08812e81fbffc1dec7207efff0714a8c1fbffc1c0c6707efff06fb0f01fbffa5e166707effe977d0b41fbffa5bec3307effe8f7b1901fbffa3c0c5500effe8ffd82001bffa3ff608002ffe8ffd824003ffa3ff60900000f7ff3088000000000030
def tc10_10:Cache:=.nd 137975960099 127 tc10_11 tc10_12
def tc10_14:Cache:=bcb 8 49 6 2199023329821 118 0x309ffff7f8c4384ffffbfc1cdc0dfffdfdf06e067ffefef807031fff7f7c038187fff780c4c0c1ffe1df036060ffeeef3070307ff77018981807fbfbe0dc0c0003bdfa6e060000dffd730300006f86cf817fffc3be0dc0afffdfdf00e050fff0ef8030287ff7779818143ffbb80c0c0a01fdfdf00e04ffff0ef803025fff7f7c038123ffc3be00c091ffddde606048ffeee030302403f7f7c03811fffc3be00c089ffe1df006044ffeeef3030227ff77018181100fbfbe01c087ffe1df006042020def31b021000ef869181080037c146c084001bc2a9e04100efef3230207fff782818103ffbbfcc0c081ffddde606040ffeee130f02017f7f7c0381007fbfbe01c0802fdfdf00e0400fefef80702005f7f7c0381001fbfbe01c08007dfdf00e040020def31b0200077f799181000077c34ec080003bdfa0e040000f00e73020000778f39810000380365c080001bff66e040000df1da70200006f859581000037bcc6c08000002000603ffffff1a9b01fffff8f78180fffffc3fd7c07ffffe01f5603fffff0066b01fffff78b3f80fffffbc189c07ffffdc4cf603ffff00f82701ffff80044380ffffbffe06c07fffdffee3e03fffeff188701ffff7f839b80ffffbfbe01c07fffdfde6450003fefef8360101ff7f7c030040ffbfbe0180107fdfdf00c0043fefef8060011ffef01850004ffc3be0680027fddde60c0013feee030a0002ff7f7c1b00010077bf4d8000801de1c74000400dffd520002006f86a700010000000e80007fffe14cc0003ff0ef8360001ff7f7c1a80817fbfbe0d4020bfdfdf00a0085fefef8050022ff7f7c0280097ff780c24002bfe1df0320015feeef305000aff7701848001bfbfbe0d4000c03bdfa6a000600dffd510003006f86a680017fc3be0d4000bfdfdf069000fff0ef8188007ff7779824000003bc38e2000000000070ffffffff0a647fffff877c1a0003ffc3be060001ffddde6080001fefef83400000077871c00000000000e
def tc10_15:Cache:=bcb 8 52 9 8881992499496 117 0xfdc03fc3ffa14fdc0000202629fdbfffe420a11fdbfffe401e1cfdbfffc5ffa0bfdbfffc5fd801fdafffc3ffa1afda1ffc5ffa04fda1ffc5fd800fda1ffc1ff000fda1ffc1e1000fda01fc3ffa14fda0000202629fd9fffe420a11fd9fffe401e1cfd9fffc5ffa0bfd9fffc5fd801fd97ffc3ffa1afd91ffc5ffa04fd91ffc5fd800fd91ffc1ff000fd91ffc1e1000fd900fc3ffa14fd90000202623fd8fffe420a11fd8fffe401e1cfd8fffc5ffa0bfd8fffc5fd801fd89ffc5ffa04fd89ffc5fd800fd89ffc1ff000fd89ffc1e1000fd8807c3ffa14fd88000202619fd87ffe420a0afd87ffe401e17fd87ffc5ffa0afd87ffc5fd801fd8201c7ffa5bfd8201c3ff024fd8201c3e1010fd82000202400fd81ffe620a2afd81ffe43e800fd81ffc7ffa24fd81ffc1ff000fd81ffc1e3000fd805fc3ffa0efd803fc3ffa0efd802fc3ffa0efd801fc3ffa0efd8017c3ffa0efd800fc3ffa0efd800c021e80cfd800be3ffa0ffd8007c3ffa0efd8006021e022fd8005e1fd007fd8001e41e015fd8001c7ffa4bfd8001c3ff024fd8001c3fd00efd8001c3e1010fd80002202652fd80000422f7ffd80000420a9dfd8000023e81cfd800002226f2fd8000021e80cfd8000021e022fd80000204668fd7fffe620a8bfd7fffe601e95fd7fffe440a83fd7fffe43e82afd7fffe41e015fd7fffe403e5bfd7fffe3ffa0ffd7fffe240818fd7fffe22280dfd7fffe21d013fd7fffe20363efd7fffe1ff011fd7fffe1fd007fd7fffc7ffa4bfd7fffc421a97fd7fffc41fa43fd7fffc41f824fd7fffc41d026fd7fffc40181cfd7fffc3ffa0efd7fffc3ff024fd7fffc3fd00ebe007fc3fda0d7e407fc3fda0d7e207fc3fda017e107fc3fda017e087fc3fda017e047fdfdf0037e027fc5fda067e027fc1fd0017e027fc1df0037e00bfc3fda0d7e00801ffe40d7e0080001e4187e0080000041d7e007fc5fda0d09ffffc41da06040201c3fd008040001c3fd00803fffffffd00603ffffc41fa2103ffffc41d80703ffffc3fd00801ffffc43da090000000002429000000000000a
def tc10_13:Cache:=.nd 8881992438316 42 tc10_14 tc10_15
def tc10_9:Cache:=.nd 2199023268117 13 tc10_10 tc10_13
def tc10_1:Cache:=.nd 8623497493 13 tc10_2 tc10_9
def tc10_19:Cache:=bcb 8 52 8 17601044418848 118 0xffdf01011e00fffdf01010f01effdf01010e008ffdf010100019ffdf003010b05ffdf002020b04ffdf002011b07ffdf002000307ffdf002000222ffdf00121fd5dffdf0012107e4ffdf00112fd1dffdf0011117eeffdf00110f511ffdf001100229ffdf00102fc51ffdf001020307ffdf001000011ffdf00030f556ffdf000120590ffdf00011f52fffdf00011f447ffdf00011e408ffdf00011e00fffdf00011158dffdf00011046bffdf00010f510ffdf00010f01effdf00010e407ffdf00010e008ffdf000100019c01f400100514811f001f01a29811f001f0080a811f001010c2b811f000ff231e811f000101524811f00010040d803f00010051a802000020050480200001ff4008020000000000801ffffff1000801f002001b29801f001110d11801f00110171b801f00020050b801f0001ff4015fdf40010050e3fdf60010050e05df0000ff00e02df001f0004b02df00100006a02df00010006601df00010f02600ff001f01a2900ff001f0080a00ff001010c2b00ff000ff231d00ff00010152500ff00010040d00ef001f01a2900ef001f0080a00ef001010c2b00ef000ff231d00ef00010152500ef00010040d00e7001f01a2400e7001f0080a00e7001010c2c00e7000ff231700e700010152500e700010040d00e3001f01a1f00e3001f0080900e3001010c2100e3000ff230e00e300010151b00e300010040d00e1002f01a4900e1002f0080c00e1002010c4c00e1001ef223a00e100110153700e00100f103c00e0002001a2b00e000200081500e0001110c4d00e0000ff221600e000020155b00e000020041700e000000101900e000000000700dffffff200d00df061ef002600df021ef002600df0100f102e00df002f01a5600df002010ccf00df002002b7c00df00200083200df001f02a7d00df001ef102600df001ef002600df001111d8b00df001110cd300df0011027a000df00110044300df001011cc200df00020155a00df00020043500df00010255f00df00010145700df0000f102e000f00010051a000000020050400000001ff4000000000000000
def tc10_20:Cache:=bcb 8 53 9 35184373211426 118 0x3fffffc37fb861fffffe00416d8ffffff001fa727fffff8008acfffffffc003c8fdfffffdfe5f4c6fffffefefee1f7fffff78881a0ffffffbc43c8d5fffffde1fdc4ac0403ef00f30a411fff780f9826017ffbc03cc310081fde21e6008040feef0ee0040207f777ff00a00fffc007ec01007ffe0020a1a803ffef10f30330001f7807984100017bc03cc200c01ffe01bc2605fffff00de1302ffff8706f08c17fffbc03784c05fffe1c1dc5102fffeff0ee31817fff7807713c087ffbc07cc10041ffde03e6080207fef01f3048101ff780f982408080438778440403fe3c3f0300201ff0f101420100ff8706f0000807fc007cc160401ffe03bc2d0200ff0f1f80901007f800809f40803fbfc4002a0401fde23e6490200fef11e20001007f7796f0000803fbbc7b8240401fdde3bc000200feef0fe160100028706f08c07ffffc07785a03fffe3c3f04d01ffff0f2095400ffff870ef08807fffc383784603fffe005f65401ffff002057580ffff7f900acc07fffbc47ccac03fffde23c42601fffef02f33400ffff7817104807fffbc07785a01fffddfffc06002ffef00f30c00107f788798000083fbbc3b8000041fdddffc0200201ef00f30a000fff800fd800007ffbc43cc0c002ffde01e6180010fef10f30000087f778770000043fbbbff80400201de01e614000fff001fb000007ff78879818002ffbc03cc320011fde21e6000008feef0ee0000047f777ff00800201bc03cc28000ffe003f6000007fef10f30300027f788798000013fbbc3b8000009fdddffc02000402f00f30a8001ff800fd800000ffbc43cc0c0005fdfe1dc1a0001ff1f109028000ff8780886000040000000520001ffe41e67e0000fff01de0780007ff80770a00003ffc0378100001ffdfffc250000ff101090e80007f878840580003fc047ec7a0001fe0220aa40000ff000111200007f7907991c0003fbbc7b80e0001fdde1dc0500002ef00f30800000f7807984000005bc03cc2000001de01e61000000af00f308000003780798400000143c0040e00000a001e611000002f00f30800000107800088000007fc3b8200000000000029
def tc10_18:Cache:=.nd 35184373154325 86 tc10_19 tc10_20
def tc10_22:Cache:=bcb 8 54 9 52776558268987 118 0x81fffffff7803a07ffffe1fc41381fffff877607e07ffffc3db410817ffff076a82e03ffffc1f8a08807ffff06f281e0041ffc3db40080107feff6a802003fffc3db40180087ff0f6d0020021ffbfdaa008007fff0f6d0060011ffc3db4008003fff0f6d0060009ffc3db4008001fff0f6d006000201c1f8a088000807076a832000201c1bca0a80007ffff7780e0001ffbffaa0280007feff6a806000001c1f8a088000007076a82e000001c1bca077ffffffff80019ffffffe21c40b7ffffff877e041ffffffe01c2077ffffff086d021ffffffc1fd4097ffffff07ed009ffffffc1fb20f7ffffff07e4819ffffffc1f8a087ffffff077d015ffffffc1dd2107ffffff076d005ffffffc1daa0b7ffffff06f281d008201c1daa094020007076a825007ffffddaa06401ffff807085d007fffdfdf01f401ffff07f5089007fffc1fb207401ffff076a8240405ffdffaa88010080707ea9f8040005dffaa76010000707ea9d403fffffdfaa5100fffff80f0b1803ffffdffaa7600fffff07ea9d401fffffddca4b007ffff7f729ac01ffffc1ff4d9007ffff0772998004201c1daa090010007076a824003ffffddaa06000ffff8070858003fffdfdf01f000ffff07f5084003fffc1fb207000ffff076a824002201c1daa090008007076a824001ffffddaa060007fff8070858001fffdfdf01f0007fff07f5084001fffc1fb2070007fff076a824001201c1daa090004007076a824000ffffddaa060003fff807085c000fffdfdf01f0003fff07f5088000fffc1fb2070003fff076a824000a01c1daa090002007076a8240007fffddaa060001fff80708400007ffdfdf01b0001fff07f50780007ffc1fb2070001fff076a8240004001dfba0d0001000776a81c000400001c2230000fffff7c3440003fffddaa050000fff87f512c0003ffe1fb237000082f7f6a81c000201c3daa5000007fffff78dc0001ffe21c22400007ff877c2400001ffdfdee1e00007ff7f6a81c0001ffc3fd49400007ff0fec8580001ffc3daa0d00007fefff28b00001ffbffaa0c00007feff7a8a800000ddfdaa3e00000070f6a9280000001ddaa3200000000070b50000000000010a
def tc10_23:Cache:=bcb 8 55 7 70643890524432 118 0x2feffc00040008dfdff80007880d9fbff0001105253f7fe00021e8361f0fc00040140bfe0f8000802817fc0f000100502ff80e000200a05ff00c00040140bfe0000010028c7fc0000000f000ff80000000000dfefffffffc4033fdff801000d8e7fbff001110d32ff7fe002202e95feffc0008014d37dff8000800155fdff00010f01c9f9fe0001e203d3f0040044054127e00000100a884fc000002004008f880000400a011f1000000000023e1f800100281404000002005128080000001e0010100000000001201fffffff8804403ff002001b1c807fe002221a5100ffc004405cfa01ff8001002973feff0001000227fbfe00021e030ff3fc0003c4069fe100001002803fc200000000007f83e000400a04ff040000801401fe080000000003fc0f0002005027f810000400a00ff01c000801409fe020001002803fc03001110d007f806000400a04ff00004043c061fe000080800113fc000100f10207f80000400340cff000000040011fe000000000013fbff01010f0187f7fe020200044feffc0403c4069fdff8010015863fbff001120d167f7fe002204e2cfeffc004083039fdff80009028a3fbff00011151c7f7fe000220a00feffc000441011fdff800087a003fbff00010f0187f7fe000204a28feffc000405031fdff8000802823fbff0001000227f7fe0001e2034bf0000404001e97dff81880003f2fbff0101000765f7fe003e000c0beffc0040001f97dff800088aeb2fbff00011043e5f7fe0002000ec9f0fc000441430ffff800087a071fe0001010f04c3fbfe02021e0987f7fc007c3c118feff8000878261fc1f00011050c3f81e000220a187f01c000441430fe018000882861fc0300010f4003f802005e2144c7f004008004cb8fe008008882871fc00002010a1c3f8000022026587f000004004838fe000001082ac1fc0000001f0003f8000000200387f00000003c000fe0000000080f1fbff002011b983f7fe002241a787effc004445f88fdff80010829a0fd000100f10181f9fe0201e20243f3fc0003c40487e00800880a820fc0000020150c0f880000400a001f1000000000003e1f800100281001ff00010f40e00000000400a240000000003c0000000000000002
def tc10_21:Cache:=.nd 70643890524192 4 tc10_22 tc10_23
def tc10_17:Cache:=.nd 52776558268952 92 tc10_18 tc10_21
def tc10_26:Cache:=bcb 8 55 6 281474976719140 118 0x210081fffdfd804201000003fc41830001fffff89b020010000ff12204001fffe1b80408003fffbfb02810007fff77e0902000001f0073a0400000201f2a408000004000df8100000007f8ad002fffffffec460040000001b864003ffffffbf0d8001080007f88100020fffefec02000400001fe20c000440003fc40800087fff7f6010001000100f902000200001fe20c000240003fc4080004000807c81000080000ff1060000a0001fe2040001000403e408000200007f8830000101000dc320000201fffd88c0000403ffbf1080000800f8030700000ffff0ec0a00001fffdfd80c000000400370c80000007fff6230000000ffefc3600000003e02e340000000407e4b8000000080099700000000f1f81e0000000003e254000000000404e800000000078810000000000f00a0000000001c004000000000370c8000000000089500000000000019ffffffffffe213ffffffffffb117fffffffff7e1abffffffffff1391007ffffffe20a0007ffffffc4140007ffffff88280007ffffff10500007fffffe20a000040003fc4b400007fff86e0080000fffefec0d00001fffddf83200000007c01ce40000000807cb480000001000395000000001fe300bfffffffffb1510100000006e1c100ffffffefc3c2000400200021040004000400480800080007f800080410000ff10010081fffdfd800201000003fc410080080007f89001000ffff0dc0002001fffdfd81004003fffbbf0400800000f8039c0100000100f950020000020006f8040000003fc560017fffffff6220020000000dc30001ffffffdf868000840003fc40000107fff7f600000200000ff104000220001fe20000043fffbfb000000800007f882000090000ff1000001000201f200000200003fc410000280007f8800000400100f900000080001fe208000040400370c00000807fff6220000100ffefc4000002003e00c1800003fffc3b02000007fff7f6020000001000dc300000001fffd8880000003ffbf0d00000000f80b8c0000000101f92c0000000200265800000003c7e070000000000f894000000000101380000000001e2000000000003c02000000000070000000000000dc30000000000022500000000000006
def tc10_27:Cache:=bcb 8 56 6 580542139478309 118 0x810002fffbfbc280040203fbbece800401fffc040d800401fffbffc4800401fffbbece80000a003c000280000600000006800002003c420a800002003c048480000200000010800001fffffbc27f0102fffbfc0d7e0105fffffc007e0105fff7fac07e0105fff7bec07e0101fffffc017d8002fffbfc0d7d0082fffbfc017d0042fffbfc017d0022fffbfc017d0012fffbfc017d000b0073bf477d000b0033bec27d0006fffffc097d0006fff836c07d0006fff7fac27d0006fff7bec47d00037ffbfc0d7d000300b3fd4d7d00030078018e7d000300743d547d0003007401537d0003003c3e147d0002fffffc177c0c01fffbfad07c0801fffc36cc7c040603fbbece7c0401fffbffc47c0401fffbbecc7c0085fffffc007c0085fff7fac07c0085fff7bec07c0082003c3e007c0082003c00807c0081fffffc017c0045fffffc007c0045fff7fac07c0045fff7bec07c0042003c3e007c0042003c00807c0041fffffc017c0025fffffc007c0025fff7fac07c0025fff7bec07c0022003c3e007c0022003c00807c0021fffffc017c0015fffffc007c0015fff7fac07c0015fff7bec07c0012003c3e007c0012003c00807c0011fffffc017c000e0037fac97c000603fc36cc7c000603fbfad07c000603fbbece7c0006007801437c0005fff83ac27c0005fff7fac17c0005fff7c2c37c00020c37fac97c000203fc36cc7c000203fbfad07c000203fbbecc7c0002007841897c0002007805867c0002003c7e0b7c0002003c048b7c000200387dc77c0002003841c97c000200383f877c0002003803867c00020037c7857c0001fffc7c0a7c0001fffc400e7c0001fffc3c007c0001fffc3bc27c0001fffc37c07c0001fffc36cc7c0001fffc040a7c0001fffbffc47c0001fffbfc027c0001fffbfad05bfffffffbfc0e3e00fffffbfc013c007ffffbfc013c003ffffbfc013c001ffffbfc013c000ffffbfc013c0003fffffc0a3c0003fff836c03c0003fff7fac33c0003fff7bec63c00000078018e3c0000003c3e1a3c0000003c00a53bfffffffffc1f07fffffffbfad50407fffffc36ce04000400003c1704000000003c1400040003fbbecf0003fffffbbecf000008003c000200000400000008000003fffffbc000000000000012
def tc10_25:Cache:=.nd 571763494760725 0 tc10_26 tc10_27
def tc10_29:Cache:=bcb 8 56 6 1161084413162005 118 0xf805fe0073c961f805fe0073c4c9f805fe007382c6f805fe003805eaf805fdfffbc81cf805fdfffbc3d5f805fdfffb82cbf802bdfffbc002f80281ffffc000f80281fff7bec0f80281fff782c1f8027e7ffbc002f8027dffffc001f8025dfffbc002f80241ffffc000f80241fff7bec0f80241fff782c1f8023e3ffbc002f8023dffffc001f8022dfffbc002f80221ffffc000f80221fff7bec0f80221fff782c1f8021e1ffbc002f8021dffffc001f80211ffffc000f80211fff7bec0f80211fff782c1f8020e0ffbc002f8020dffffc001f802060873bec6f8020600b3c548f802060073c346f8020600738752f8020203fbbecef80202003800c1f802020037c341f80201fff7fec7f80201fff7bec1f80201fff786c7f801febffbc002f801fe7ffbc002f801fe5ffbc002f801fe3ffbc002f801fe2ffbc002f801fe1ffbc002f801fe0ffbc002f801fe0873bec6f801fe03fbbecef801fe00b3c54df801fe00b3c141f801fe007805a2f801fe0077c99df801fe00740561f801fe007400cdf801fe0073c961f801fe0073c4c9f801fe0073bec6f801fe00738340f801fe007382c6f801fe003c420af801fe003bc8b2f801fe00387dc5f801fe003841def801fe003805eaf801fe0038039df801fe0037c79ff801fe0037c388f801fe0037becff801fe00378b99f801fdfffc400ef801fdfffc3bc0f801fdfffc0423f801fdfffc0006f801fdfffbffcdf801fdfffbc81cf801fdfffbc3d5f801fdfffbc002f801fdfffbbecef801fdfffb82cbb7fffffffbc00e7ffffffffc00147ffffffffbfbd37c0403fff782c67bfffffffbc4127bfffffffbbfc27a00fffffbc001790000fffbc00d787ffffffbc00d78007ffffbc00178003ffffbc00178001ffffbc00178000ffffbc00178000800738347780008003382c2780003ffffc00b780003fff7fac0780003fff7bec3780003fff782c678000000b3c14d7800000077c58e780000007401547800000073c553780000003c021a780000003bc4a577ffffffffc02004000403fbbed504000003fbbed403fffffffc041303fffffffbffd103fffffffbbed4010000fffc0012010000fffbfbcd0007fffffc400d0007fffffc3bc60007fffffbface0000040000001700000000000014
def tc10_30:Cache:=bcb 8 57 6 2251971612386052 117 0x17ff801ffff844e83fc00ffffe22cc1fe007ffff004e07f003ffff10ab03f801ffff840280fc80ffffc226c03e00bfffe1135fff103ffff0882fff841ffff84417ffc10ffffc220bffe047fffe1105fff01400ee8f1afff80a003747037ffc030001c2263ffe017ffeefc01fff00bfff70604fff805fffb47047ffc01005bc2c6bffe00801ee2751fff00400ef8b32fff8020077899d7ffc01001fe32d3ffe008000e1184fff008000708847ff803fffb83003ffc00001fe3211ffe00000fe230cfff000000708863ff804000384431ffc01fffdc1800ffe00000ff19087ff000007f11863ff800000384440ffc020001c22187fe00fffee0c003ff000007f8c841ff800003f88c30ffc000001c22205fdfffffff11202fefffffff800c0ff8040003844207fc01fffdc18003fe00000ff19081ff000007f11860ff8000003844305fc0201ffc18c02fe00030ee0c3c17f00007ff062e0bf8000077830605fc00001dc5ef82fe00000ee0c3c17efffffff90de0bf7ffffffc42105fbffffffc18b827e3ffffff116c10000807ff7e1008000003ffbf08040000003bdf800200000000011441000000000000c07ffffffffbf0803fc02001fc3e181fe010000f11540ff007fff7860007f803fffb870103fc000020032201fe00000ff23780ff000000788ba05f8ffffff885901fe00043ba38300ff0000ffd1c4407f80000ef1b4203fc000077890901fe00003ba38300ff00000ef28ac07f80000769fb203fbffffff8c6301fdffffffc40a80feffffffd1c4407f0080007109e03f8040003840001fc01fffdc38000fe00fffed2c0007f00000f71bbe03f800003fca5601fc00001fe30480fe00000fe338407f000000710be03f80000038408017c807fffc226807e5fffffe113403f27fffff088201f91fffff844100fc87ffffc220807e42000dd1c1003f2080007089201f903fffb830100fc81fffda381807e40002de163403f20000ef8b3a01f900007789a700fc800001c22b805e003fffe110801f002ffff0884000fffffffc44600020201ffc18700010000ffe0c3800080000ef060c000400003b8bdf000200001dc1878000fffffff218c0007ffffff881a0003ffffff830e00000001ffdf83000000001defc000000000000089c00000000000000
def tc10_28:Cache:=.nd 2251971612385792 6 tc10_29 tc10_30
def tc10_24:Cache:=.nd 1147890340733221 16 tc10_25 tc10_28
def tc10_16:Cache:=.nd 281474976719125 2 tc10_17 tc10_24
def tc10_0:Cache:=.nd 17601044418608 0 tc10_1 tc10_16
def VY:=tc10_0
def tc11_5:Cache:=bcb 8 26 9 8240 76 0xf87d843e1f02ff879823e1e43bf17d59bc5d08cf1680bfc4156cf0fd227c3f08ef0f407fc3c06df0e80c3c234b4f0840f3c1f00ff078197c1d40ff0700ffc00033eff9023bfe03381f699605fa88817bc6205da178176326041a768103cd603f8f680fb986022ecb807b87601e84f79f640de7b841797e57de5e6f979761d5e5b80f7968109e419057901d6de3e68e78f0251e226e878819bde1e60f787821de1c04d7811979e00043097298c23ea8908f285023c834088298421e83f01f2a5005eb16017298405c85e016a02405a03c0102c5003ea8200fa24403ca1200f207c03c083008a9e802086f00781c801ca0f0070100000033
def tc11_6:Cache:=bcb 8 35 10 135704 75 0x1fe0efd03f7fde0407ef83bf40fbff80102f7fef1205affde0407dfc03d00fbf7f0d81f7e0efd03dffe0040bbffbc48167ff78101eff00f403dfdfc3607bf83bf40f6f777c002bff00205d7fde240b2ffbc080f5f807a01ebefe1b03d7c1dfa079ffc008173ff78902c7fef0203cfe01e8079fbf86c0f3f077e81e60f002060c1de240b97fc3c0162ff80003e5fef0a040bfddf01f97fb8680f1ff80102e3fef120587fde04078fc03d00f1f7f0d81e3e0efd03c5e01d0210bbffe094177f8410e2efe1810c43e00438087bc486b10780006220ef0a0403fe1d01787fbfe06d0ff7840ca1feef80fc3fdc301983843a03c0707fc1060e0f081c81c1df02003838603300f8010e001ef121ac02002674003fc8c9400780912c00f0000c401de4439003bc402100770d020001027bc8000226730000410d00000119d40000144180000263000000005a
def tc11_4:Cache:=.nd 135499 125 tc11_5 tc11_6
def tc11_8:Cache:=bcb 8 38 8 33624844 76 0x83fbfbd0020fefe040183fbf45009ffefef4007ffbf81005ffefd14027dfbfbd001f7efe04017dfbf45009efefef4007bfbf81005efefd14027afbfbd001ebefe040179fbfbd001e7efe040179fbf45009e3efef40078fbf81005e0f0ff43c783c3c1225e0f0e1485783c381105e0f0d24447804003859e00ff1e567803f8b91de0010101e78003c8171e000f179c7800389e45e00000c1777fffc7071dffff0c0d77fff85821dff20093b77fc7c65addff1f091277fc7c2029dff1e295c77fc786071dff00040d77fbffd001dfeff142077fbfc1021dfefef40077fbf89079dfefe140877fbf81005dfefd14021403b8383c4ff0e090f1003bc385c400ee1e161003b8383c40000000f0ffff49c3c3ff0e090f0803bc385c200ee1e160803b8383c20000000f07fff49c3c1ff0e090f0603b8383c17f0e090f0403bc385c100ee1e160403b8383c10000000f03fff49c3c0ff0e090f0003bc385c000ee1e160003b8383c00000000f
def tc11_9:Cache:=bcb 8 39 8 603984144 75 0x17107c42876e20f80d0e5c41f00a0fb88203f81f7103fc8c4ee20080287dc21f00007b820200013700bc06846e01008d8ddc02002b1ab803e2344f7007c4203ee00f81512dc01f0180ab803e0000f7004483402e008813945c01020c13b80202384b7004008c82e007f9988dc0012050bb80023e801700044548ae00088283dc00110408b800204a3b700040503ae00080280dc00100009780203e084f004040295e00800853bc00ff205f4401e000028003c00004f807800009e00f000013b01e000027403c00004e407800009c61f0003f3847e21534708fc06a54e1178841b9c22f0123a3843e3e05e7087c401e4e10f808389c21f0003f3843de407a700fc4291ce01f80d239c03011b813805e4147e700bc469ace017884079c02f02a5d3805e0301c7008083074e01008e271c020113a438040047387007c82038e00f88c0b1c01f000063802240a1a70044454fce00881299820000f000040000000207fffc40080000078000000000001
def tc11_7:Cache:=.nd 603983904 2 tc11_8 tc11_9
def tc11_3:Cache:=.nd 33624115 15 tc11_4 tc11_7
def tc11_12:Cache:=bcb 8 38 6 2155880725 76 0x9f80f00d027e03bc7429f7ff0fb027dffc3ac09f7ff00b0a7dffbfec085800000060e000000182800000060600000018101e0053e04000000f808000000601078014f804000003e00078415c8001e0158a00078014f8000f1f73e0003bc79b800000003dff00000017fa1dffb1dfe3fffec97f82e01541fe07c45a17f81f02681fe078456c7f81e1033dfe078096b7f81e0132dfe07801417f81dffb1dfe04082007f810022b9fe03c81db7f80f117c9fe03c439f7f80f01e95fe03c038a7f80ef2e71fe000800b7f8001ef01fe00044277f8001001dfe0003fc87f800020a1fe00003ce7f80000005fdffffec93fa1dffbfcfe0b8416a3f82e015a4fe0787cd63f81e10398fe078037b3f81df1dc8fe037fec11fbff0eb007effbfec11f8ffffb247e03c40c01f80f00d007e03bc7421f7ff0fb007dffc3ac01f7feffb0016000000103800000040a00000010180000004040000001008000000401078014f004000003c000000001
def tc11_13:Cache:=bcb 8 38 6 4832895248 75 0x3ffc3c4200fff0f01203ffc3bc882ffeff1f003ffbfc4000ffeff0f003ffbfc0402ffeff0000397c000141e3f00005078bc78028fe2f000053f87c000141e171e00a3f85c00014fe0f1e10a7383c7806a2e0f1e00a3f83c3c7f0fe0f0ef236b83c00014fe0b000050781c000141e030000507804780007e0000000277fcb80690dff1f11b837fc7c0ae1dff1e1f8037fc7846abdff1e1083f7fc780ab1dff1e0182f7fc780281dff1e0001f7fc408340dff10027bb7fc3cbf00dff0f20c6b7fc3c7f00dff0f11cc77fc3c44dedff0f023977fc3c04cadff0ef338f7fc00814adff001f4037fc004566dff001051f7fc004108dff00025a37fc00050edff00005077fc0000099ff0e00005ffbfc3c007feff0000581c78028f607000053d80c78028f603000053d7fc7842a25ff1e01aa17fc3c7f0f5ff0ef237c81c3800012011e0001c7fcb806891ff1e0121c7fc77c88f006ff0f00001bfc0001006fef100c000000009
def tc11_11:Cache:=.nd 4831908376 0 tc11_12 tc11_13
def tc11_15:Cache:=bcb 8 39 6 9143586848 75 0x1e50010f53fc60021ea0f8807c3e8ff100087a9fe101f1fa73c203e215178407c3e8ff08081761fe10100136bc20021ea7f820043d41f000087a83dfc010f507bf0021ea0f7d0043d41ef90f8780fdf1010f027be05e214877c08082e0ef81008dc3df01f2e803be03e4155f7c07c7e0fef80f88d63df01f1082fbe03e1f40f7c07c3c07ef80897e81df011117bbbe0207d8077c040bf1aef80817601df01020cc7be020406f77c04044e5ef80808195df0100238bbe0025ea577c004b900ef800902cddf0011f51fbe0023e8477c0044568ef8008821ddf0010f507be0021e04d7c07c3e8faf80087a9f1f00f0f005fe0003c003fc0003c017f80000008e001f0fa3dc00021ea7b7e07c3e8f6fc0087a9edf01f1fa85be03e215737c040bb0f6f808009cc7f0001e000fe0001e001fc00000003000087a825f4010f504be03e214117c04004c210007878021f21f0f01c3e05e214487c07c40870f80f8092c000001e000000001e008000000003
def tc11_16:Cache:=bcb 8 40 6 17716744464 75 0xf800800ae1f8007c7e00f8007c46abf8007c420ff8007c0ab1f8007c060bf8007c0281f8007c0007f800448340f8004409eef80040bf00f80040831af800407f00f800404731f8004044def8004008e5f8004004caf8003fcce3f80004814af800047d00f800044566f800044147f800044108f800040968f80004050ef800040141f800040009b8007c028fb80004014f980004014188003c00018000003c0080000000017fffffc40478807c028f788004014f78407c028f784004014f78007c42a178007c06ae7800407f0f78003fc8e5580004014148003bc4004000003c0040000000003fffffc4003880040141382004014138007c068238003fc8c32000003c0020000000001fffffc4001880040141181004014118007c068218003fc8c308803c000108087c00070800bc068908007c048708007bc8960080003c000080000001007fffc40300040400090000404200000040048000003fc8820000007c0000000040000000003c0000000004020000000000
def tc11_14:Cache:=.nd 17280663834 15 tc11_15 tc11_16
def tc11_10:Cache:=.nd 9127862544 9 tc11_11 tc11_14
def tc11_2:Cache:=.nd 2153840912 1 tc11_3 tc11_10
def tc11_20:Cache:=bcb 8 41 6 34359935274 76 0xbfffa3fd67cfffd1feb063ffe8ff5830fff7ff98183ffa21ac041ffd0fe6060ffe877b0900ffbffc0f807fa3fd67c01fefff03e00fe8ff59effffc03c217fffe000173fffe11e23dffff0784cabfff47fac14fffa3fd6023ffdfef6010ffe886b0087ff43f98043ffa1dec0203fd1feb05007e8ff5827fffc000023fffc1e12197ffd1feb049ffeff7b0047ff44358023ffa1fcc011ffd0ef60081fe8ff582401f47fac11fffe000010fffe0f09104ffe886b0027ff43f98013ffa1dec0083fd1feb04401e8ff5821fffc000020fffc1e121843fdffe604200f7ff30e100000000907ffdfff0383ffeff085811fe886b0008ff43f981047fa1dec18200d1fe6240fff08770007ff83fe0003ffc1e10101ffd11d6000ffe88730007ff44358003ffa1fec101ffd0fe60002ff7ff81e017f47facf007fe01e0e003ff00008801ff7ff81e00ff84788f007fc1e12d003fd1feb3c017e8ff582007f47fac1002fa3fd60800fd1feb04005e8ff582001f47fac10007a3fd608001effe61c00068ff3120000000010
def tc11_21:Cache:=bcb 8 49 9 274877915184 75 0x400000787013600000047d51300000023c83480000001e041c0000000781c92000000b500088000005a80042000002d400208000016a0010200000b5000808005c5d43f404001f1f3522020008172835008007cba82c80400203e69c40200012e51da00ffff9e8001007fffcb801a803fffe5a000401ffff1f01020000800e80cd000007cbedcc800003c5f566400001e2d017a00000f0f01b500000787406080000207da6540000102f78c2000007a6e179000003cb4084800001e4075b400000f1e04a200000097298d0000004b502080000005a03c40000001e041a0000000e80cc200003c04c46100000020a28040000f0131102000000828a0080003c04c46040000020a28010000f0130e00800000828a0020003c04c22010000020a1d004002e0f807002000f8fe138010004041466004003e2144700200101fc2e001000088297000800043d038003fffe2001e001fffeff001000000f8fe418000007c46cfa000003e1f02f000001e11a5a000000f078194000007800066000003bfe033000001020d3b00000080fe3d8000004045d9600000201e84f000000f2fcaf800000787821c000003c08cbc000001e00043000000110530800000087a0fc00000003c0e4000000000033
def tc11_19:Cache:=.nd 60129673498 15 tc11_20 tc11_21
def tc11_23:Cache:=bcb 8 49 9 824633790787 75 0x60000008ed05f0000004390c3800000059241bfffff20d20a5fffff8860822fffffc42f4668ffffe1fa40143ffff0fd200a0ffff87e900503fffc3f480280fffe1fa401401fff00bd00200fff7fe6805007ffbfb7404800001ffd01040000010da0820000007f207500000007241e7ffffe21820808200f0fcd0484000787e6824200003bf340e0ffffe21c42607ffff10d10403ffff87e682410803c3f341208001e1f9a09040000efcd0381ffff88710980ffffc43441007fffe1f9a0902200f0fcd0481000787e6824080003bf340e03fffe21c42601ffff10d10400ffff87e682404803c3f341202001e1f9a09010000efcd03807fff887109c03fffc43441001fffe1f9a0900a00f0fcd0480400787e6824020003bf340e00fffe21c422007fff10d104003fff87e6824010007c3541e00800203b21d004000fff04e00200077e681801000043887e00400201ce5600200011d90f00100007f8244007ffc8388d6003ffe41a20a001fff00dd10000fff7ff68780000040765a000000201f0ea00000100d52d000000787bdb0000003c334da000001dfba65000000efcd1f80000008f522000000047659200000021e93500000010d11d800000016cc0c0000000335280000000000e8
def tc11_24:Cache:=bcb 8 51 7 1649267577387 75 0x14fffffe1fe441a1ffff83ba80b41ffff077501681fffe0eea02d01fffc1dd405a01fff83ba80b400ffeffea806801ffdfee502d003ffbfbea099fffffffc00833fffff87f91067ffffe0eea1e90ffffc1dd40520ffff83ba80a40ffff077501480fffe0eea02900fffc1dd4052007ff7ff5402400ffeff72814801ffdfdf5048fffffffe00411fffffc3fc8823fffff877e1d47ffffe0eea1e50ffffc1dd404a0ffff83ba80940ffff077501280fffe0eea02500fffc1dd404a007ff7ff5401400ffeff72812801ffdfdf5044fffffffe00409fffffc3fc8813fffff07750f1fffffe0fd91030ffffc1dd40460ffff83ba808c0ffff077501180fffe0eea02300fffc1dd4046007ff7ff5400c00ffeff72811801ffdfdf5042fffffffe00405fffffc3fc880bfffff877e1d087fffe0eea02107fffc1dd404207fff83ba808407fff0775010807ffe0eea021003ffbffaa002007ff7fb9408400ffefefa8207fffffff00200fffffe1fe4401fffffc3bf0e83fffff07750f03fffffeee57e07ffffdfdcb340fffff83b960003ffff07f507003fffe0fea0e003fffc1fd41c003fff83fa838003fff07f5070001ffefef7100003ffc3fd4480007ff8035400000ffefff2880001ffdffd5000003ffbfdea2000000383f5598000000000060
def tc11_22:Cache:=.nd 1649267573248 48 tc11_23 tc11_24
def tc11_18:Cache:=.nd 824633790752 135 tc11_19 tc11_22
def tc11_27:Cache:=bcb 8 52 6 13194676408352 76 0xd03f800047d47d03f800047d08d03f800044568d03f80004410ed03f800043d41d03f800043c09afffa007c3e8fafffa00043d4f901fa00043d41900fa00043d419007a00043d419003a00043d419001a00043d419000a003c3c0190002000078009000200003c0190002000000028fffb007c3e8f8fffb00043d4f8fffa008042d08fffa007c7e978fffa007c42968fffa007c3e8f8fffa00447f508fffa0040bb0f8fffa004004cf8fffa00043d4f501fb007c3e8f501fb00043d4f500fb00043d415007b00043d415003b00043d415001b00043d415000b003c3c0150003000078005000300003c0150003000000024fffb807c3e8f4fffb80043d4f4fffb007c7e974fffb007c42964fffb007c3e8f4fffb0040bb0f4fffb004004cf4fffb00043d4f301f800043d41300f800043d413007800043d413003800043d413001800043d4130000000078003000000003c0130000000000022fff8008042d02fff800447f50101f800043d41100f800043d411007800043d411003800043d411001800043d4110000000078001000000003c0110000000000020fff9007c3e8f0fff900043d4f0fff8008042d00fff800447f500fff800043d4f001f800043d41000f800043d410007800043d410003800043d410001800043d4100000000078000000000003c010000000000002
def tc11_28:Cache:=bcb 8 41 6 70437463663364 75 0x41fffeefc020ffff7060107fffb4700803fffc220c0001de260a0000769786bfffff84414fffffc22024000dd1c010ffff77e0087fffb830043fffda380200fffe11050000ef130480003b4bc42fffffc22094000dd1c008ffff77e0047fffb830023fffda3801007ffe11048000ef130440003b4bc413fffddf8009fffee0c004ffff68e00200fff844110003bc4c108000ed2f0c2010ef060e1000b7898908003bc3c384001dd2e581007ff061208003bc50004001dc3c002000ed2e080ffff7fe0007fffbc30003fffddf8001fffee1c080ffff70600017fff8441007fffc220802fffe110400ffff0882005fff8441001fffc220800bffe1104003fff0882000fff844100043bc1838000ffe0c2400016f132000007bc9e100003dc6f080001e004000000ef9358000077c50f00003bc6d880001de242c0000ef0b020000778307000020032000000fe33b4000078840000003c061b00001e010000000ef28c40000778fbe00003b8be500001dc3e500000ed3f9000000008960000000000
def tc11_26:Cache:=.nd 70437463663141 39 tc11_27 tc11_28
def tc11_30:Cache:=bcb 8 54 8 70456791015701 75 0x3feb8000f0fb16ffae0003c078dbfeb8000f00b14ffae0003bfec23feb8000ef1b0bffae000080419ffeb80000210cfffae000007fc67feb80000120d2ffae0000044163feb8000010f2bffae000003fc2bfeb800000fb2dffae000000c1b3feb8000001f22ffae0000004043feb8000000b2bffadfffffffc0bfeb7ffffffb10ffadfffffc6c52ffb8801e0050fbfee200000003e0038801e0050f800e200000003dfff88000000017ff62000000005ffc88000000017ff02000000005ffbc800dffb017fee9fffc3ac01ffba7ffeffb017fee9fffbc2c0dffb8c01e0050f7fee300000003dffb8801e1051c7fee2007805489ffb8800f1f70f7fee2003bc786d7fb80000000013fee0000000004bfb80000000011fee00000000045fb80000000010fee00000000042fb800000000107ee000000000417b800001000703ee00000000040bba00ffffb0902ee003fffec240bb8001dffb0702ee000004409c0bb800000ff0802edffffffec2407b800001ef0000ee0003bcb89003b8000002028001e000780143c007800000000f00160000000004004800000000100100000000004003c000dffb01000e7fffc3ac000039fffeffb01000e7fffbc2c100038401e0050f000e100000003c0038001e10521000e00078054b80038000f1f70f000e0003bc78980018000000001000200000000000000000000000
def tc11_31:Cache:=bcb 8 42 10 140737488425772 75 0x3fffc77e40c9fff1df90127ffbf7d000803ffd0702e00fc37e417803f0de800a0003f83c1e80000f0102e0000382c1b7fff1df902d7ffff7d01a4000fff0018803cb7e47a200f0ee40b0803c37d02b200f0de4040803c3410142000fe0e00080007c043320000ff00007ffcb7e42c1ffefef40007ffbf810001ffefdf400017fff41c0705ff0df904017fc37a00203fffd0701c0ffc37e41003ff0de80080bfff41c0702ff0df90400bfc37a00201fffd0701c07fc37e41001ff0de800805fff41c07017f0df904005fc37a00200fffd0701c03fc37e41000ff0de800802fff41c0700bf0df904002fc37a002007ffd0701c01fc37e410007f0de80080183fbc00e00600df904400fff41c07003f0df904000fc37a0020030feec0a000bff7d01400100eec060003cb7e467000f0ee40b4003c37d02b000f0de4040003c3410140001fe0f1b800043c4e1300010f013380003ffc0210000fef00380003fbb0280000fe1f26c00007c04b900001e0b2f800003fc03100000eec0600000386c7f00000df9044000000001d
def tc11_29:Cache:=.nd 140737488425532 16 tc11_30 tc11_31
def tc11_25:Cache:=.nd 70455717330976 0 tc11_26 tc11_29
def tc11_17:Cache:=.nd 13194139668779 16 tc11_18 tc11_25
def tc11_1:Cache:=.nd 34359874091 32 tc11_2 tc11_17
def tc11_36:Cache:=bcb 8 47 9 140741783396909 76 0xfd00077bec1dfa00077ff96bf3fffff0820fe4001de1a32fc8003bbec31f8fffffff973f1fff0f0839fe3ffe1dee1cfc7ffbbc0c3df8fff7709843f1ffeedf3017e00c1bbe633fc008377cc67f800077ffc2ff0000ef1e59fe0001ddf63bfc00037c7569f80006f018cff0000ddf319fe00000020b9fbfffffffe21f7fffff8d37befffffef727fdffffdc4c5efbffffb80c8bf7fff87841e3effff0ef71ffdfffdfc063e2bffffb8181a57fff7f7c078afffefee7010e3ffe1df0041c7ffbbbcc0038fff7701800703ffee06050e07fdfdf0171c0ffbfb9c043800077870c4700000000098dfffffe14211bfffc3be01827ffff7030344fffefef80f09fffdfdce020c7ffc3be00818fff777980031ffeee03000603ffdc0c0a0c07fbfbe02e180ff7f7380830000ef0e188600000000130bfffffc284217fff877c0301ffffee060703fffdfdf01e07fffbfb9c0408fff877c01011ffeeef3000201ffdc0c0a0403fbfbe02e0807f7f7380810000ef0e1882000000001303fffffc284207fff877c03007fffee060780fffdfdf01e01fffbfb9c0400fff877c01001ffeeef3000000ffdc0c0b0001fbfbe02e0003f7f7380800000ef0e15000000000013
def tc11_37:Cache:=bcb 8 56 9 141014513754421 75 0xff7f001fffd61eff7f0005e1ec06ff7f0003e20c08ff7f0003dfdc08ff7f0003dfda28ff7f000223d075ff7f000221e531ff7f000205d023ff7f000202054cff7f000201c013ff7f0001ffda30ff7f0001e5ce73ff7f0001e3eecdff7f0001e39609ff7f0001e1fc16ff7f0001e01c15ff7f0001dfd614ff7f000041c074ff7f000005c076ff7f0000059e18ff7f000003e0c8ff7f000003c03dff7f000003be5aff7f0000039e09ff7f0000039612ff7f00000200c6ff7f000001de88ff7f000001c012ff7f000001b623ff7f0000019e08ff7f0000019609ff7effffffd61ebf9f1001ddfc0bbf9f0fffffe017bf9f0fffffbe02801f0001de1c24801f000000002b801effffffde0e7faf0001ddfc0e7faeffffffe01e7faeffffffbe027f9f40001fe0047f9f3fffdfd6007f9f3fffddf6007f9f0003e00c317f9f000201f0137f9f00020004207f9f00001fe00c5f7f1001ddfc075f7f0fffffe0105f7f0fffffbe023f7f1801ddfc073f7f17ffffe0103f7f17ffffbe02027f0001dfb608027effffffb61000ff0003bfd66500ff0001dfd68a00feffffffd686007f0001e1b616007f000001b62d000f0001de1c23000f000000002c000effffffde0e00070001de1c220007000000002c0006ffffffde0e00030001de1c230003000000002c0002ffffffde0e00010001de1c1c0001000000002c0000ffffffde0e00000001de1c1100000000000020
def tc11_35:Cache:=.nd 141014513754404 14 tc11_36 tc11_37
def tc11_39:Cache:=bcb 8 44 8 281474977767952 76 0xbfff000051c81ff010050081feff0f00081feff0000081fefeff00081fefef1002803f00005177fff1010d007fff100171e7fff01005075fff000051c41ff010050041feff0f00041feff0000041fefeff00041fefef1002401f00005173fff1010d003fff100171e3fff01005072fff000051c21ff010050021feff0000021fefeff000200f00005171fff1010d001fff100171e1fff010050717ff000051d11ff010050011feff00000100700005170fff1010d000fff010050709ff010050009feff000000803000051807ff1010d0007ff010050705ff0f0001f03ff2f01b0603ff1ef231c02000ff1230020002005b00200000f0120200000002f01ffffff00901fffff102c01ff2001b2301ff1f01a1b01ff1110d4f01ff11017d601ff0ff232b01ff020056201feff1000901feff0f00001feff0101501feff0000601fefeff000005f0000512003f0000512002f0000512001f000051200170000512000f0000512000b00005120007000051200051ef1308000510005130003000051200021ef122800020f0001300000ff1230000002005740000000f01200000000023
def tc11_40:Cache:=bcb 8 56 9 281749854687520 75 0xff803ffe03e016ff803ffe020035ff803ffe01e00eff803ffe002033ff803ffdffe002ff8000dfffe04fff80000203f914ff800002023774ff80000201f06bff800001dfe03fff800000241b20ff80000023f926ff800000222fb9ff80000021e8a1ff7fffffffe04fff7ffffe420aabff7ffffe41e88abfa00ffe21ea17809ffffe23ea0b809ffffe23c8007faffffe21ea1c7fa03ffe41ea007fa03ffe03c0007fa03ffe01e0007fa03ffe01c0007fa03ffe0000027fa0000023fa007fa00000220e1f7f9ffffe41ea075f800ffe21ea123f8017fe21ea120280401e21c0330280001e21c03302800001e1c030027ffffe23c809027ffffe21c03301000001e1e06d0100000001e08200fffffe21e06a008ffffe23ea0a008ffffe23c8000087fffe23ea0a0087fffe23c8000083fffe23ea0a0083fffe23c8000081fffe23ea0b0081fffe23c8000080fffe23ea0b0080fffe23c80000808003e3f43f008080020206aa00808001e1c0000080800023ea0d0080400203f416008040002206a200803ffe43ea6300803ffe43c80000803ffe05c00000803ffe03e01600803ffe03c00000803ffe02003500803ffe01c000008000c1e1c030008000020416e600800001e3c02f00800001e1c0300080000025fa7100800000240f480080000007d85e0080000003c042007ffffe43ea72007ffffe43c833007ffffe25c818007ffffe23c03c00000000000014
def tc11_38:Cache:=.nd 281749854626080 7 tc11_39 tc11_40
def tc11_34:Cache:=.nd 281474977767936 9 tc11_35 tc11_38
def tc11_43:Cache:=bcb 8 56 9 422213001949733 76 0xffffbfffddd60cffffbfffdbf6088020001fddd60a801fc01fddd60a801fc0039dd607801fc001c1ee1b801fc001be1c25801fbfffe00028801fbfffdfde08801fbfffddd60a0100001fdfd6a200ffc01fdfd69700ffc0039fd66d00ffc001bfd69800ffbfffe2012d00ffbfffe1de6700ffbfffdfd6970080001fddf6a0007fc01fddf686007fc0039df665007fc001bdf68b007fbfffe0212d007fbfffdffea2007fbfffddf6860010001fddd60a000fc01fddd60a000fc0039dd607000fc001c1ee1a000fc001be1c25000fbfffe00027000fbfffdfde08000fbfffddd60a0008001fddd60a0007c01fddd60a0007c0039dd6070007c001c1ee1a0007c001be1c250007bfffe000270007bfffdfde080007bfffddd60a0004001fddd60a0003c01fddd60a0003c0039dd6070003c001c1ee1a0003c001be1c250003bfffe000270003bfffdfde080003bfffddd60a0002001fddd60a0001c01fddd60a0001c0039dd6070001c001c1ee1b0001c001be1c250001bfffe000280001bfffdfde080001bfffddd60a0001001fddd60a0000c01fddd60a0000c0039dd6070000c001c1ee130000c001be1c200000bfffe000230000bfffdfde080000bfffddd60a000040059fe60f00004003c1ee2900004003be1d18000040039dd60600004001e0005900004001dfde41000000c1bdd60800000003c00a4100000001e1ee2a00000001de1cb800000001bdd608000000000000c3
def tc11_44:Cache:=bcb 8 57 8 562949953429796 75 0x400008003fffc6600004001dffc110000200010f13a80000ffff8ee00400007fffc3b04200003fffe1b80100001fffeffc1180000000f883b140000000407e48e000000020207290000000010f11e40201007ff7e06a0100003ffbf029007ffffffdf8148000400100010240001000080083200000000400448821fffffffe20240101ffff0dc0020080ffff7f600100407fffbbf00005ffffffffe21e0180000000f11200c000000070040041fffffffc4040207ffffffe2020101fffffff10100807ffffff88080401ffffffc40402003fffe1b80001001fffefec0200800ffff77e02004000007c01c400200000201f22c01000001000324007ffffffff887803000003bfb028017fffffffd8180080000000dc09001fffffff7e04000207fffc3700000103fffdfd80000081fffeefc0000020ffff86e00000107fffbfb00000083fffddf80000021fffefec0000008ffff7f600000018003bfb0280000402001b8120000200fffec0d00001007ff7e05800008007c0180c00003fffe1d80400001ffff0dc0000000ffff7fe01000007fffbfb00400000061dfd8140000001000dc0900000007fff60600000003ffbf0200000000203f218000000010013120000000078fc04000000003c4202800000001e01e0e0000000001f1090000000000f0038000000000404280000000001e2040000000000f011000000000070038000000000370240000000000220c00000000000012
def tc11_42:Cache:=.nd 562949953429781 1 tc11_43 tc11_44
def tc11_46:Cache:=bcb 8 57 8 844426003948053 75 0x407ff7ffbbbec0a03ffbffddc160901ffc000ef161080ffe00000040bc07fefffffc489203ff7ffdfe001f00bfbfffeefb0a805fdfff7f7d89c01fefffbffac3a007f7ffdfc161f0007dffeefeb008003efff777d804001f7ffbb82c020007bffddfd6010003dffeeefb008001efff770580400077ffbbbec020001bffdddf6010000400000080080000ffff77d853ffff803bffac39ffffc01dfdf626ffffe00efe0b127ffff000778a81bffff7ffbbfec09ffffbffddfd600ffffdffeef0b027fffefff777d80bffff00bfbbec29ffff801dffd61cffffc00efefb137fffe0077f0587bffff0000042031ffff7ffffe4418ffffbffff107087fffdffff80b853fffeffffbc781dffff7ffe020018ffffbfff00ef007fffdfff8008083fffefffc000001ffff7ffdfffe04ffffbffeffef007fffdfff7ff5873fffefffbfc8031ffff7ffdfe1e0cffffbffeff00027fffdfff7f7d89bfffefffbf82c3d00003fffddf6a47fffe00efefb4d3fffe017f77da81ffff003bfbed2cffff8001bdf67e7fffbfffeefb503fffdfff8008469fffefffbfffc8cffff7ffdfdf696400fbfff000007007fdfff800009003fefffbffbc2000ffc01dffd666007fc00effeb33003fe0006ff598001fefffc04018400ff7ffe01de12007fbffeffeb330003dfff8000038000efffc00001c00037ffe00000e0000bfff00000700001fff80000380000fffbffbc0000000001de1c3400000000000008
def tc11_47:Cache:=bcb 8 56 6 1128101077590293 75 0xff80e7fffc3ac0ff80e7fffbfec0ff80e7fffbc2c0ff8067fffbfec0ff8027fffbfec0ff802000404200ff802000400480ff800000404200ff800000400480ff7ff8003bfecaff7fe804003aceff7fe803fffed3ff7fe803ffc2d2ff7fe8007c0543ff7fe7fffc3ec2ff7fe7fffc3ac0ff7fe7fffc02c2ff7fe7fffbfec1ff7fe00c3bfecaff7fe004003aceff7fe003fffed3ff7fe003ffc2cfff7fe00040820cff7fe00040088cff7fe0003c81c8ff7fe0003c45caff7fe0003c0787ff7fe00000800cff7fe000007bc0ff7fe000004410ff7fe000004000ff7fe000003fc2ff7fe000003bc0ff7fe000003aceff7fe00000080cff7fe0000003c6ff7fe000000002ff7fdffffffed3ff7fdfffffc2cfbf7fe000004014bf7fe000003bcf8f83e0000000017fffe00000000f7fbfe00000000f7f81e0000000017f80e0000000017f8060000000017f8020000000017f8000000000017f7fe7fffc3ac07f7fe7fffbfec37f7fe7fffbc2c67f7fe0007c05907f7fe00040421d7f7fe0004004ab5f7fe0003bfeca5f7fdffffffed73f9fe000003ad03f7fe8000440123f7fe0000440141f8fdfffffc2d11f7ff0004004021f7fe8000404081f7fe0000404141003e0000000010f83e7fffc3ac00f83e7fffbfec00f83e7fffbc2c000ffe00000000f003fe00000000f0001e0000000010000e000000001000060000000010000200000000100000000000001
def tc11_45:Cache:=.nd 1128099466973696 0 tc11_46 tc11_47
def tc11_41:Cache:=.nd 844425467138586 16 tc11_42 tc11_45
def tc11_33:Cache:=.nd 422213001949716 26 tc11_34 tc11_41
def tc11_51:Cache:=bcb 8 57 6 2251834710298896 76 0xffff0002021e077fff8001010004ffffc0008078825fffe0000800683ffff00000020017fff8000000f003fffc0000000805fffe0000000001fffefc062000057fff7e01010f03bfffbf008080027fffdf80403c40ffffefc002241a67fff7e001102733fffbf000810611fffdf80040470afffefc00200463ffff7e000120533fffbf00008fa01fffdf800044550fffefc000220a07fff7e00011040bfffbf000087a01fffdf800043c0efffefc000204a67fff7e00010141bfffbf000080285fffdf800040013fffefc0001e207dfff7e0001005422003f00008028300fdf80004014f803efc000200a7bffffe000100505fffdf000080282fffe78000401417fff1c000200a0bfff86000100505fffc0000007800fffe00000000037ffeffffffe2033fff7e002001b41fffbf0008886bcfffdf8004405eb2ffefc0020000517ff7e00010005c803bf0000878203ffe000008415a1ffefc000420ab08037e0000f10443ffc1000880a841ffe00000805480ffefc000402aa04407e00010050420040000007800100200000000000800ffffffe20000bf7e00010053c02fbf00008029e00fff800040141007f7c000200a0803f9e00010050401fc700008028200fe1800040141007f0000001e00003f8000000000801fbffffff880800fdf8008006d0007efc002221ab803f7e00010053c005bf000800014002df800040013000efc00021e0700037e0000f103c0000000000780000000000000000
def tc11_52:Cache:=bcb 8 57 5 4503601774928167 75 0x7ffffc0077f7cbfffffe000007d99fffff00000020cfffff7ffff1f547ffffbffff882abffffdffffc030fffffefffe03dccfffff7fff01dd07ffffbfff807f43ffffdfffc03b81ffffefffe01da2fffff7fff00dd07ffffbfff806cbbffffdfffc00399ffffefffdfffa6fffff7ffeffee17ffffbfff7ff4cfffffdfffbfbe5f7fffefffdffdd08400f7ffeffee0c03ffbfff7ff73e00ffdfffbffb9f0000efffdffdc1800037ffeffee0c0000bfff7ff70600001fffbffb82ffffffffdffdc17ffff9ffef0d903ffffcfff77f48dffffe7ffbbbe4cfffff0001e00907ffff800000f6f0bfffbffff7f4a85fffdfffbffa6e200fefffe01b300ffff9fff10eed07fffbfff887758200fdfffbfbe620ffff7ffffffc207fff9fff0ffe403fffbfff87ff501203dfffbffb820801f3ffde1b200400f9ffeefe9002007cfff777c8005ffdfffbffb9e017fefffdffdcf008077ffeffee080401bfff7ff70402005fffbffb8201000fffdffdc1007fffffeffee0803ffcfff786c8001ffe7ffbbfa4400fff3ffdddf24007ff8000f0048003ffc000007b5c01ffdfffbffb9e0017effffdfd2a000bf7ffeffe998003fbfff806cb8000fdfffbfbe5e0000f3ffde1b20000079ffeefe9000003cfff777c800000e7ffbc3640000073ffddfd20000039ffeeef9000000cfff77f48000006000003d80000013ffddfd2000000800000f6000000400000000000000000003d8000000000000000
def tc11_50:Cache:=.nd 4503601238053136 10 tc11_51 tc11_52
def tc11_54:Cache:=bcb 8 59 5 9007199255798272 75 0x10000007f7ff9212000000fefff1514000001fdffe2128000003fbff881cbfffffff7ff8ac10400fffefff150a01fffffdffe2af401fffffbffc55e80003fff7ff8a8500003ffefff150a00003ffdffe2a1400003ffbffc542800003ff7ff8a85000001feff00002000003fdfde2034000007fbfb880c7fffffff8f795c0ffffffff1001df02ffffffe1de20a05ffffffbffc42e0803ffff8000040100001ff01015d01ffffffe0202b60200fffffff88220401ffff7ff1044080003ff0ff2510100003fe01e4a801ffffffc03c96802807fff7ff8a84040101feff00000080203fdfde2000100407fbfb88000180003f8ef8d3c0300007efff157802fffffdffe2af00401fffbffc54200801fff7ff8a8401001ffefff150802001ffdffe2a1004001ffbffc542008000ff7f80000010001fefef1010020003fdfdc404003fffffc7bcae0007fffff8800edc00fffffefff15780017fffe1de20a0002ffffbffc4260003ffff80000380003fffeffe2078000103fdfe00000000207fbfbc400000040ff7f71000000041feff00000000083fdfde2000000107fbfb880000001fff8800e80000021fefef100000003ffe2003a00000047fbfbc400000007ff8800e8000000fff0ff270000000ffe2003a0000001ffc3fc9c0000002ff8778828000002000000070000003ffffe2130000007ffff8824000000ff8f7950c000001feff01010000003fdfe00000000007fbfbc804000000ff7f78804000000020ef10500000000000000e
def tc11_55:Cache:=bcb 8 53 5 18014398777926144 75 0x400000000792c9804020077c69ec0200ffffe2af40101ffff000020080ffff7880100407fffb880060001003be34f300007ffff157900403ffff8a8480101ffffc54240040ffffe2a1200107ffff150900043ffff8a84800120077889040009001be201200027fff0000100013fff7880880009fffb880840001803be34f20000bffff15790000400f795c080002007806ae40001003be55620000801001db9000040078863c80002003b8cde01800001de20a00bfffffff109004000000000380100803ff8820007ffffffc40e00081ffff000000040ffff7880000207fffb880000100002003a000041ffff000000020ffff7880000107fffb880000080002003a000021fffef10000010000800e8000047fffbc40000020002003a000010000ff27000004ffff78800000200040074000010001fe4e000006000ef105000010080000380000803ffc4240000401ffc41000002001ef2a180000ffff8080800007fffc000000003fffde40200001fffef10080000018778828000000400001c0000001ffe2120000000ffe20700000000f815a800000007bcece00000002023ac00000000ff37600000000788e2000000003c0b1400000001de66700000000ee43300000000008ab0000000000410000000000004b0000000000015000000000000a080000000000100000000000000e
def tc11_53:Cache:=.nd 18014398777925941 12 tc11_54 tc11_55
def tc11_49:Cache:=.nd 9007199255798032 19 tc11_50 tc11_53
def tc11_58:Cache:=bcb 8 60 6 18155136266347053 76 0xfe007fc00377d40fe007fc00377cc7fe007fc00003c0bfe007fbffffc2bbfe007fbfffc77c6fe007fbfffc3be3fe007fbfffc37c1fe007fbfffbfff1fe007fbfffbfda2fe007fbfffbc1a5fe007fbfffbbd89fe007fbfffbb8d1fe007fbfffb859efe007fbffc03a11fe007fbffc035c0fe007fbffbffe29fe007fbffbffa07fe007fbffbff9cffe007fbffbfc222fe007fbffbfbdd8fe007fbffbfba02fe007fbffbfb8d0fe007fbffbf7ccdbe000000037bb4fbdfffffffbfba1081fffffffbffa1681fffffffbff5d67fffffffffb81877ffffffffbfbe147ffffffffbfb9c27f003ffffbfba017e800020037bb4f7e80001ffbfba0f7e400000037bb4f7e3ffffffbfba0f7e001ffffbfba017e000ffffbfba017e0007fffbfba017e0003fffbfba017e0001fffbfba017e0001000377d487e0000ffff7b8c17e00007ffbbf4c07e00007ffbbb8c37e00007ffbb7cc67e00000003bbf907e000000037fb577e000000037bf567dffffffffffc1e7dffffffffc37cf7dffffffffb818f040000803bfb8d7040000003bfb8d603ffffffffbb8ca03fffffffbffe1503fffffffbff9d303fffffffbfb8d60280001ffbffa140280001ffbff5cf020200803bff4d0020200003bff4d00201fffffc03a0f0201fffffc035c70201fffffbff4d00200007ffc3fa1a020000000003c0401fffffffc3fa160080001fffb81870080001ffbfbe120080001ffbfb9c2000100003bf7cd00000fffffbfc20f0000fffffbf7cd0000000fffffbe020000007ffc3be0600000000000000b
def tc11_59:Cache:=bcb 8 42 6 36028934458048794 75 0x21fff87fec083ffeff060207ff84398081ffe0ff60207ff83c181803fe1ffb0a00000004027ffff0f190d7fff87fec24fffe1ffb011fff87fec043ffeff060107ff84398041ffe0ff60107ff83c181401fe1ffb0900000004023ffff0f1910bfff87fec227ffe1ffb008fffbfc18021ffe10e60087ff83fd8021ffe0f0604803f87fec2200000010087fffc3c64417ffe1ffb084fffbfc18011ffe10e60047ff83fd8011ffe0f0604401f87fec2100000010083fffc3c64409ffe10e60027ff83fd800803e1ffb08200000040207fff0f190c1007fffd8704001001024100000020703fffff1854080387fd9001fff10fe0407ffc4020101fff0f182407ff84798001ffe10f62007ff84398001ffe10062007ff83fd81005fe1ffb0800ff87fec2002fe1ffb08007f87fec20017e1ffb08003f87fec2000be1ffb08001f87fec20003e1ffb080007fffd870000e1ff640000040040f0000011119c00000408620000001ee0000000044270000000fe3c0000003b800000000e600000000082700000000e280000000001
def tc11_57:Cache:=.nd 36028934458048784 7 tc11_58 tc11_59
def tc11_61:Cache:=bcb 8 54 6 36028977407598869 75 0x3ffd8800400383fff62000110063ffd87fffc7ac0fff61ffff0fb03ffd87fffc3ac0fff61ffff00b07ffd8000408204fff6000101128fffd8000044021c0060000ef1e3f001800000041dc005ffffffff0a00d800877c2c78036000fff0b5200d800077c2c780360000ef2e7a00d800000082a80360000000f6200d7fffffc2d47ffe000000100dffe80000004037ff8000000100dffdc0000004037ff6800000100dffd88007c05407ff62000101045ffd87fffc02c07ff61fffef1b01ffd80007c09a57ff60001011865ffd80004041ca7ff6000100229dffd800004042460060801e0053d801820000000f400e0001e0053d003800000000f400a0000000005002000000000140070000000005001a00000000140064000dffb0500187fffc3ac040061fffeffb0500187fffbc2c340060001e10589001800078056e40060000f1f73d00180003bc7a72ff608000000087fd830000000205f600000000080fd800000000202f6000000000807d80000000020176000001001c05d8000003bc000f6000000000802d8803fffed000b6000ffffb4002d800077fec700b60000effb4402d800000442900b6000000ff3c02d7ffffffed00076001000eb1c01d8000783ac00076000002004401d8000007bc00076000000eb1c00d800077c2c70036000000208800d7fffffc2cd000200000000080000000000000
def tc11_62:Cache:=bcb 8 61 6 36310959190450948 75 0x5eff801001de163ef7fc007ffff08a0fffe003ffffc45c7fff001ffffe00b3f7f801000ed2f2dfbfc007ffff10b0fdfe003ffff84027e7f202003bc2c7bf3f900ffffe113df8fc00c00ef0b1efc7e005ffff844f7dff101ffffc220beff840ffffe1105f7fc107ffff0882fbfe043ffff84417dff011ffffc220beff805001dd1e3df7fc028006f0602fbfe00bfffbbf007dff005fffdc1813eff802fffed1c11f7fc00800f713aefbfe0040077c59d7dff002003bc4d13eff801000ff1979f7fc0080078041efbfe004003b4bdb5dfefffffffc2221f0f7ffffffe110cf7fc00ffff77e007bfe007fffb83003dff003fffda3809eff800000ff1908b7fbfffffff08883c1dfffffff84431dff003fffddf800eff801fffee0c0077fc00ffff68e023bfe000003fc64215fefffffffc22207037ffffffe110c37fc00ffff77e001bfe007fffb83000dff003fffda38086ff800000ff190827fbfffffff08880c05fffffff844305ff003fffddf8002ff801fffee0c0017fc00ffff68e020bfe000003fc64205ff000001fc46181ff7fffffff11240ffbfffffff800e0401fffffff844301ff003fffddf8000ff801fffee0c0007fc00ffff68e0203fe000003fc64201ff000001fc461807f80200ffe0c6c03fc0001877062201fe00003ff831a00ff000003bc183807f800000ee2f9403fc0000077062201fdfffffffc87600fefffffffe213007f7ffffffe0c6801fc7ffffff88be000000803ffbf09000000001ffdf848000000001defc000000000000008a8000000000000007
def tc11_60:Cache:=.nd 36310959190450688 9 tc11_61 tc11_62
def tc11_56:Cache:=.nd 36028973112631573 0 tc11_57 tc11_60
def tc11_48:Cache:=.nd 18155136266346807 4 tc11_49 tc11_56
def tc11_32:Cache:=.nd 2251834710298656 0 tc11_33 tc11_48
def tc11_0:Cache:=.nd 140741783396663 33 tc11_1 tc11_32
def V0:=tc11_0
def tc12_5:Cache:=bcb 8 28 10 8240 97 0xb87a038b842892b83e0268083fe97cbed2e7cbb1057c82d337c7f1487c7ec797c7a0667c46ca77c3ec127c3e0367c3cc087c3c84378be9df78ba88478ba0b078b403e78829e7787e8b0787e0b6787a81a787a023787808d787403f78468f5784204d783e011783c083783a8117838050780004277fc80977fc04240fb48440bf4ac40bdd7640bb41a40bb0fd40834984081d98407f136407dc7a4045d10403dc21403d05b3d370833cfb1583cf70563cbf1d03cbcd4b3cbb0953cb70113cb40543c8315a3c80dcc3c7ccb63c780ba3c44d393c40c8f3c3cc113c3c0ab3c380603c08c833c00c113c0005538780023874000383c002383800137fc00204b9480047d4b00479416047903b044147f043d04900f94c800f501f00bd57300b947e00b907400b500a00b404d0081572007d4a8007d0b30079414007902300780a600454aa0041089003c093003941100380510000043
def tc12_6:Cache:=bcb 8 37 9 201019 97 0x17fddfde19bfeefdf08dff00e8846ff7fbe0237fa1fb4117fef0df0d3ff77f7865ff8074422ffbfdf0117fd0fda08b7f77ef845bf43f6822bfde1be1a5feefef0caff77ef8457f8074422bfbfdf0115fd0fda089ff786f868ffbbfbc327fddfbe113fe01d1089feff7c044ff43f68226fddfbe1137d0fda0897f786f868bfbbfbc325fddfbe112fe01d10897eff7c044bf43f68223fde1be1a1feefef0c8ff00e88447f7fbe0223fa1fb4111beefdf088de87ed0445fbc37c342fddfde1917eefdf088bf00e88445f7fbe0222fa1fb4110fef0df0d07f77f78643f80744221fbfdf0110fd0fda0885f786f8682fbbfbc3217ddfbe110be01d10885eff7c0442f43f68220fde1be1a07eefef0c83f77ef8441f80744220fbfdf01107d0fda0882ff86f86c17fbfbc340bde39a1905ef0dd1182f77f384817bbf54a00bdddee1103ef0df0d01f77f78640fbbf7c2207c03a21103dfef80881e87ed0440b80714a805c01aaba02dffe555816ff7a954083c37d28041dfde8e01ff0dd1c00ff7f384807bc7147c03de1aa8d01eefe54180f77ea94007bbbd48401a238a4d00d10d55300687f2a4c0343f54a201a1dea43000f0df4a00077f7a3800003c24a0000000ba
def tc12_4:Cache:=.nd 197162 191 tc12_5 tc12_6
def tc12_8:Cache:=bcb 8 40 8 234889493 97 0xb200f00bd0b200ef1b767261dffb507223e105cc7223e015c67222e1033f7222e00d4a7221e1eb3e7221e0fb9b7221e00b917221dffb507221df1b4e7203e1055d7203e0155d7202f1169c7202e115837202e103117202e025737202e013107201f207217201f1175a7201f10ecd7201f01ec37201e203107201e113197201dffb07720102000f7201011049720100203b7200e0eb007200dffb017200df0b023dfff0eb003dffeffb013dffef0b0239fff0eb0039ffeffb0139ffef0b0237fff0eb0037ffeffb0137ffef0b0235fff0eb0035ffeffb0135ffef0b0234fff0eb0034ffeffb0134ffef0b0233fff0eb0033ffeffb0133ffef0b02337ff0eb00337feffb01337fef0b0232fff0eb0032ffeffb0132ffef0b0232bff0eb0032bfeffb0132bfef0b02327ff0eb00327feffb01327fef0b02323ff0eb00323feffb01323fef0b02321001eb4d321000fbad3210000ba9320ffffb52320fff1b573201f2051a3201f115643201f025523201020722320101176b3201010ec43201001eb73200f2031b3200f11321320012004b32001110833200110014320010ff0b32001020723200100f2131fff2eb0031fff1fb0f31fff1eb0031fff10b2531fff0fb0931fff0eb0031fff01b2331fff00b0931ffeffb0131ffef0b020001e005110000000011
def tc12_9:Cache:=bcb 8 40 7 3221295872 97 0xa00077140ca000770d01a000770808a000080e80a000071bb5a000008600a000000e1fa0000006009fffff96399fffff91a49fffff19ab9fffff118b9ffffea1a19ffff780009ffff708009ffff690009fff880a8d9fff8802009fff8792ad9fff878a889fff878a099fff871aaf9fff87120f9fff870a819fff87080a60107708506000f78d306000f7152f60007804196000778c2b600077114b6000769941401f7f8000401f7f0801401f7e9003400787080a3fffff8c003fffff11003ffffe99023fff8000003fff7f88003fff7f80003fff7f10023fff7f08003fff7e980325ff870a8123ff870a8122ff870a8121ff870a81217f870a8120ff870a8120bf870a81207f870a812060770d11205f870a91203f870a812020778d2120207715202020770d112020000611201ffe9996201f870a912010770808200787080a2000f7151320007f959f20007f1d9e2000780400200077952d2000778c112000771d2b200077140b2000770d0120007708082000080e802000071bae20000086002000000e1620000006001fffff962a1fffff919e1fffff19a51fffff118a1ffffea1941ffff780001ffff708001ffff690011fff880a8d1fff8802001fff8792a71fff878a881fff878a091fff871aa21fff87120f1fff870a811fff87080a0000000054
def tc12_7:Cache:=.nd 3221295632 206 tc12_8 tc12_9
def tc12_3:Cache:=.nd 201458202 26 tc12_4 tc12_7
def tc12_12:Cache:=bcb 8 40 6 8590066200 97 0x803f87bf51802f87bf41801f87bf41800f87bf418007ffbe08800387be0a80003fc49280000404e5800003c8e6800000408c8000003c0080000004b2800000008880000000117fffffc8b97fffffc40c7fffffc0817fffffbe087fffc841407fffc7c7f57fffc47d007fffc4411e7fffc43d007fffc405387fffc402e37fffc3c6eb7fffc3c2cb7fffc38ae97fffbffa007fffbfbe007fffbf82007fff883f4c7fff883b007fff88036c7fff87ff487fff87ff097fff87c76f7fff87c30f7fff87bf417fff87be0a4fff83fa004fff83be014fff838204401fffc091401f87bf51400fffc091400f87bf5140000000a73fffffc4ae3fffc43d113fffc386e42007ffbe08200040008020003fc48a1fffffc2881fffff8691101f83fa00101f83be01101f838203100387be0a0fffc400000fffc3c2800fffc386820fff843a000fff83fe000fff83fa000fff83c2020fff83be000fff83860402ff87bf4101ff87bf41017f87bf4100ff87bf4100bf87bf41007f87bf41005fffc091005f87bf51003f87bf41002fffc091002f87bf5100200000a0001fffc4a7001fffc091001fc43d11001fc386df001f87bf51000f87bf410007ffbe08000387be0a00003fc49200000404e6000003c8e5000000408d0000003c0000000004b300000000880000000011
def tc12_13:Cache:=bcb 8 41 6 17196716812 97 0x100403b83918020000008c00fffd277a007f8704a3001fc382417fffe1c120bffbf0e0905ffbf870482ffcfc382417fe41dc0843ff0f0e0429ff80f70f24ffc03fc7e57fe01fc5f33ff00f00e31ff8077fe00ffc03bc7b27fe01de1c43ff00ef0c45ff80771772ffc03b870c7fe01dc1c0bff00ee0421ff80080880ffc0038af57fe00020003ff00001079ff80000000ffbfffc8387fdfffe2f1bfefffe27adff7fff0b96ffbfff4de87fdffdde803feffee0401ff7ff68a00ffbfc4024c7fdfe1ff003feff0f19b1ff7f878490ffbfc3c2097fdfe1c537bfeff0e183dff7f870482ffbfc3810a5fe01dc1c8afeff0e09451f7f7f7a008fbfbf810147dfdfa28220000ee0e44ffff8704a27fe03b83913fefe1c1289ff00ef0e98ff80770f6a7fc00000113fdfffa4f613efefef4009f7f7f02004fbfbf45001fffe1c1208ff3f0e09047f80770f043fbfff49c20fe41dc08407f01ef0e003f80f70f141fc03b85880fe01da4cc87effee04001fff7f7a000fffbf810107ffdfa28183f0f0e04281f7fff86000fbfff858007dfffa4c103efefff4001f7f7f82000fbfbfbd0007dfdfc28103efefe04001f7f7e920802bfc3824100dfe1c120804ff0e0904017f87048200803b8391003fe1c128800ff0e09040040770722001fc3825100001de1d000000ee1e9c00007707220000000011
def tc12_11:Cache:=.nd 17196716083 30 tc12_12 tc12_13
def tc12_15:Cache:=bcb 8 41 6 34393424410 97 0x1ffdf87bec1ffdfc3df60ffebe1efb07ff3f0f7d83ff8f87bec1ffc3ffdec47fe0e1ef62bff007f8825ff80040465ffc001e4337fe00010033ff00007701ff80000432ffc00000047fdfffffe47feffff9073ff7fffc38cffbfffe000ffdfffef623feff908181ff7fc7c775ffbfe23e407fdff11027bfeff887901ff7fc404b8ffbfe20131ffdff0f19affeff878497ff7fc38a68ffbfdffcc07fdfefef603feff7f0301ff7f883eccffbfc41d407fdfe200bb3feff0ffd91ff7f87fe89ffbfc3e377ffdfe1f0a3ffeff0f7d83ff7f87bd8abfbfffe008dfdfe1efb467eff0f7d830f7f83f98087bfc1dec0c3dfe0e0611ffffff8022ffff87bed17fdfffe008bfefe1efb45ff0000004cff7fffc4357fbfe21e48bfdff0e19ad7eff0f7d828f7f83f98047bfc1dec023dfe0e0600ffff0f7d827f9f87bec13fbfffe2011fdff0e190c9eff07f3004f7f83bd8027bfc1c0c00fffe1efb047f1f0f7d823f7fffc4021fbfe1c32187e1ffef6203f008000001f803fc40a0fbfffe10407dfffe18643eff7f7b000fff83f98007ffc1dec083ffe0e060c1f070f7b140f7fc3ff8007bfe1e10003dff0e18081eff0873000f7f83fd8007bfc1fcc003dfe0f06081eff077b000f7f838584013fc3df60805fe1efb0401ffff802200ff87bed1003fc3df60800ffff0044007f0f7da20000000020
def tc12_16:Cache:=bcb 8 42 6 68769816853 96 0xffd01e01333ff40780141ffd01dffb23ff40408200ffd010022d7ff403cbdc0ffd00f2077bff403c7dc0ffd00f117e3ff403c43a3ffd00f01eafff403c038bffd00ef2ea7ff40383ac0ffd00dffb03ff4037c2c0ffd00020033ff40007bc0ffd000110b3ff40004008ffd0000ff27ff4000082fffd00000f3fff40000001ffcfffffb2aff40780151bfd000000467f400000018fd000000060f3ffc3ac083cffeffb060f3ffbc2c480101e0054600400000117ff01e00545ffc00000117fd01e10599ff407805757fd00f1f745ff403bc7ab5fd000000053f4000000047d00dffb010f3ffc3ac043cffeffb010f3ffbc2c040100000004ff800000013fd01e01508ff403bc7832fd000000048f3ffc3ac023cffeffb008f3ffbc2c0201000000047f600000011fd01e015087f403bc78413cfff0eb004f3ffbfec013cffef0b0040400000010fd400000043f407805420fd00ef1e0c1f4877fec807d02e105001f40b8054a07d01e00d201f4077c75907d00dffb00103ffc3ac0040ffeffb04103ffbc2c303d0ffffb280f403c40c003d00f00d000f403bc74203cfff1eb000f3ffc3ec003cfff0eb000f3ffc02c203cffeffb000f3ffbc6c400901e0054402400000110050000000400c078015100300000044004078416000101e0159c004078015100100f1f74400403bc79e001000000440000000001
def tc12_14:Cache:=.nd 68753039637 1 tc12_15 tc12_16
def tc12_10:Cache:=.nd 34393424170 39 tc12_11 tc12_14
def tc12_2:Cache:=.nd 8590065978 50 tc12_3 tc12_10
def tc12_20:Cache:=bcb 8 43 6 137439085080 97 0x5ffff87bf519ffff0f7e831fffe1efd061fffc3dfa0c0fff83fa0081fff077c0303ffe0e081200ffffe048c01ff87bf51801ffff8123003fe1efd4600000000533ffffffc4b57ffff887a22fffff0e1bad7fffc3dfa0a7fff87bf4047fff0f7e8087ffefef80107ffc1fd0020fff83be0041fff070400807fe1efd05003fc3dfa09ffffffc4823ffff870d865fffe1efd049fffc3dfa011fffbfbe0021fff07f40043ffe0ef80087ffc1c100101ff87bf412007f0f7e823ffffff12087fffe1c3620bfff87bf4111fff07f40023ffe0ef80047ffc1c100081ff87bf411003f0f7e821ffffff12083fffe1c36204fff83fa0009fff077c0013ffe0e080020ffc3dfa08400f87bf4107fffff89040ffff0e1b0c1003ffdf0402000400080040007f891407fffff0a200fffffc34c81fffbfbe00023ff07f400047fe0ef80408ffc1c1018100387be0a01fff88000003fff0f0a0007ffe1c34100fff843a0001fff07fc0003ffe0fe80007ffc1e10100fff83be0001fff070c0800bffff0244017fc3dfa8802000000a0003ffff894e007ffff024400ffe21e88801ffc386de003ff0f7ea2005fe1efd04007fc3dfa0800bf87bf41000ff0f7e820017e1efd04001fc3dfa08002f87bf410003f0f7e820003e1efd040003ffdf040000387be0a000007f892400000101394000001e4730000000408c00000007800000000012c8000000004400000000011
def tc12_21:Cache:=bcb 8 50 9 1099511636016 97 0x240000005a800880000017283220000005a800840000017283210000005a800820000017283208000005a800810000017283604000005a800808000017283602000005a800804000f8f9b3601000205ca0f802008016813600802003c0ad802000f97506a00800203e6c4802000097292e007fffe7a000801ffff97003e007fffe5a000801ffff8f8096007fffe3a000800008016813600002003c0a680000800e810a000003e5f72e800000f17d77e000003c5a03e800000f0f0236000003c3a03f80000081f6a1200000205ef768000007a6e20e000001e5a0548000007901f32000001e3c0ba8000000972a0200000025a81280000001f2b2200000007a81f800000017adce00000005ca7e80000001721d200000005a80a800000016813600000003c0a680000000e8108400000020a2f100000007a03c200000020a2f080000007a03c100000020a2f040000007a03c080000020a2f020000007a03c040000020a2f010000007a03c020000020a22008000007a03c010003e3f85a00400080828ec00802001e0a9002008000015c008003e2145200200080fe1ac008000220a72002000087a084007fffe20023001ffff878024007fffe02013001ffff7f800800002001e093000008000010c000003e3f948000000f88da9c000003e1f036000000f08d3d4000003c1e083000000f000108000003bfe0420000008106a6000000203f936000000808bc4000000201e85b000000797e740000001e1e0ab0000007811a0c000001e0005500000008829fc00000021e8490000000102dc800000003e8b3000000008aaa8000000020889000000007824c000000000043
def tc12_19:Cache:=.nd 240518299930 17 tc12_20 tc12_21
def tc12_23:Cache:=bcb 8 51 9 3298534891808 97 0x600000003ea7ec000000079015800000007a85300000000e404e00000001c04247fffffffd40287fffffffa80507fffffff500a07ffffffea01407ffffffd402807ffffffa805003ffff0e0002007fffdfe001400ffffbc0004800000f80584900000100fd092000001e3d811400000003d4288000000072024fffffffff508840801fffe00a080003fffc014100000eff8020200000010516040000001e80907fffffffc014082007fff802810000ffff0050200003bfe0080400000041458080000007a0240ffffffff005010801fffe00a020003fffc014040000eff8020080000010516010000001e80901fffffffc014022007fff802804000ffff0050080003bfe0080100000041458020000007a02403fffffff005004801fffe00a008003fffc014010000eff8020020000010516804000001e809007ffffffc01400a007fff802801000ffff0050020003bfe008004000004144e008000007a02400fffffff0050010003e3f8210020007c04d86004000eff801c008001010524800802001e0ad0010040000152002000f88519000400101fc1100080020026b70010000441506002000087a02c003ffff100128007fffe1e009000ffffc04046001ffff7f800400001000f05300000200000930000007c7f20a000000f88dccc000001f0f8330000003c235e7000000783c11a000000f00020c000001dff0280000002041aac000000407f1fa000000808be6000000100f4218000001e5f9580000003c3c1740000007811ce4000000f000558000001dfe0600000000441560000000087a0ec0000000205b9800000003e87400000000456e400000000822cc00000000f0530000000000093
def tc12_24:Cache:=bcb 8 54 8 6597069837324 97 0x2a07ffff0d0901a80ffffc342406a01ffff0d0901a803fffc342406a003ffefdf400a800fffbf41006a003ffefc1402a8000003f47c4aa0000000e1112a7fffffc342445a1fffff0d0901683ffffc342405a07ffff0d0901680ffffc342405a01ffff0d09016803fffc342405a003ffefdf4006800fffbf41005a003ffefc140268000003f47c49a0000000e111267fffffc3424455ffffff0d0911487ffffc34240520fffff0d0901481ffffc342405203ffff0d09014807fffc342405200ffff0d09014800fffbf7d0012003ffefd04014800fffbf050092000000fd1f12480000003844491ffffff0d0911287ffffc342404a0fffff0d0901281ffffc342404a03ffff0d09012807fffc342404a00ffff0d09012800fffbf7d000a003ffefd04012800fffbf05008a000000fd1f12280000003844489ffffff0d09111ffffffc3824507ffffff0df809187ffffc34240460fffff0d0901181ffffc342404603ffff0d09011807fffc342404600ffff0d09011800fffbf7d0006003ffefd04011800fffbf050086000000fd1f12180000003844485ffffff0d0911087ffffc34240420fffff0d0901081ffffc342404203ffff0d09010807fffc342404200ffff0d09010800fffbf7d0002003ffefd04010800fffbf050082000000fd1f12080000003844481ffffff0d09110401003c341148100000f0d045104000003b411400fffffffd046003fffffc3866a00ffffff0e082303fffffc34114401fffff0e0908003ffffc382420007ffff0e0908000ffffc382420001ffff0e09080003fffc3824200003fff1e09140000fffbfbd0000003ffefe04090000fffbf7d0000003ffefd14090000003c37d1080000000fe1f7900000003b7d0fc00000000f111a00000000386de80000000000056
def tc12_22:Cache:=.nd 6597069779477 22 tc12_23 tc12_24
def tc12_18:Cache:=.nd 2336462218005 12 tc12_19 tc12_22
def tc12_27:Cache:=bcb 8 55 6 52913997095189 97 0x7408000000082fe810000000079fd0200000000007a03ffffffff6563f80400000011a80008000000034ff010000000069fd0200000000d3f90400000001a7f108000000034fe110000000069fc09fffe1d6053f813fffbfec1a7f027fff785854fe01801e005469fc0300000008d3f804007c0592a7f00800f082b54fe01001e015669fc020020210953f804004004a1a7f0080078fba34fe01000ef1e469fc0200000008b400060078015168000c00000022cff018000000059fd0300000000b3f9060000000167f10c00000002cfe118000000059fc0afffe1d6033f815fffbfec167f02bfff78584cfe01c01e005459fc0380000008b3f8060078415a67f00c00f00ab2cfe01801e005459fc03001e3ee8b3f806003bc79167f00c00000022afe000000000452000000000000a3fc000000000147f400000000028fe400000000051fc4000000000a3f8400000000147f01ffff875808fe03fffeffb051fc07fffde16123f800007c059247f000008084248fe000010012851fc00000000089400000000000127f800000000024fe800000000049fc800000000093f8800000000127f080000000024fe03ffff0eb009fc07fffdff6093f80ffffbc2c227f004000000224fe00001f016489fc000020210913f800000000111ff00000000022300000000000045fe00000000008bfa000000000117f200000000022fe200000000045fc20000000008bf80ffffc3ac017f01ffff7fd822fe03fffef0b085fc00003e02c90bf8000040421217f000008009422fe00000000044200000000000083fc000000000107f400000000020fe400000000041fc400000000083f8400000000107f01ffff875800fe03fffeffb041fc07fffde16103f800007c059207f000008084240fe000000000440fc000000000880000000000001
def tc12_28:Cache:=bcb 8 43 6 563224831336981 97 0x4200037bec081ffff7f58103fffeefb0207fffdc160400ffffc00180000ef8a8500000ee1e0d7fffffe000a7fffffc00047fffff800088000defb0107fffdfd6020ffffbbec041ffff70580801ffff000500003be2a1200003b87842ffffff80024ffffff000090001bdf6010ffffbfac021ffff77d8043fffee0b00801fffe0009000077c54220000770f082ffffff000447fffdfd6008ffffbbec011ffff705802007fff000440003be2a1080003b878409ffff7f58013fffeefb0027fffdc1600400fffc00108000ef8a8410000ee1e0c10043bdf6402000b80140040016f8a9408001df0d2010003bc3ac8200037bec002007ff7d9404000f0030008001de1a0010003b874201ffff8758003fffeffb0007fffdfd6000ffffbc2c201ffff77d8003fffee1b0c017fffe000801ffffc001002ffff8002003ffff0004005fffe0008007fffc001000bfff8002000ffff00040017ffe0008001fffc0010001fff800200021defb200001ffdf6500000b7c55200000f80b4c00001ef269800003c20a680000783cc000000f00ae600001e0052000003c00688000077c97900000ef899800001df050400003bdf6400000404200000007f916800000f1f70000001e20ef800003c3dc000000780bf000000f00e9000001de3d5800003bc38b0000077175400000dfeb0000001bdf60000003782c00000000801a0000000ef00000000021680000000008
def tc12_26:Cache:=.nd 563224831336980 9 tc12_27 tc12_28
def tc12_30:Cache:=bcb 8 59 10 563302140748053 97 0x7feb8003ffc6c18ffd70001781311dffae0002012aaffff5c0004023082ffeb80007c81c26ffd70000f883821ffae0001f1030bbff5c0003e06c6c7feb800044460edffd7000088111d7ffae00010218387ff5c0002040e1c7feb80004040c1bffd700008019153ffae0001001004fff5c0001e42e117feb80003c49c13ffd70000787d833ffae0000f02e203ff5c0001e0160bffeb80003bfec09ffd70000779f041ffae0000ef1e023ff5c0001de3606ffeb80000804087ffd700000108227ffae000001ff077ff5c000002408bffeb80000044070ffd700000087865ffae000000ff02fff5c000001f61a7feb8000000c093ffd70000000f851ffae0000001004bff5c00000016197feb7fffffffc02ffd6fffffffd825ffadffffff1b062ffdc2003c00a08dffb8400000001180070800f002823000e10000000045fffc2000000000bffd840000000017ff908000000002fff010000000005ffde2000000000bffb93fffc3ac007ff727fff7fd802ffee4fffef0b00dffdc3003c00a08bffb860000000117ff70800f082840ffee1001e01509dffdc2001e3ee08bffb84003bc781f5ff7000000000027fee00000000004bfdc00000000008ffb8000000000117f7000000000021fee000000000042fdc000000000083fb8000000000105f70000000000207ee000000000040bdc000002000400fb8000000000101772007fffd81402ee000ffffb02805dc0003bff60400bb8000004402d01770000007f81202edfffffffb02803dc0000040006807b8000007bc0000770000001005e00ee0000000f03c003c0003c00a08800780000000011000b00000000002001200000000004002000000000008003c000000000100071ffff875800000e3fffeffb004001c7fffde1602000382007801411000704000000022000e0001e105098001c0003c02a1a800380003c7dc1100070000778f05800060000000000400040000000000000000000000000
def tc12_31:Cache:=bcb 8 44 8 1125899907899680 96 0xbffeffff4029fff0ef13039fff00005028fff0ef13038fff000050283ff010050483feff0f00083feff0000083fefeff00083fefef1000801f000051a801effff4027fff1f01b397fff1010d157fff10017267fff010050d5fff00005225ffeffff4024fff0ef13024fff000050243ff010050443feff0f00043feff0000043fefeff00043fefef1000400f000051a400effff4023fff1f01b393fff1010d153fff10017263fff010050d2fff00005222ffeffff40223ff010050423feff0000023fefef10002007000051a2006ffff4021fff1f01b311fff1010d151fff10017261fff010050d13ff010050413feff000001003000051a1002ffff4020fff1f01b230fff1010d0c0fff100171f0fff010050c0bff0f0001e0bff0ef10130400020059d0400000f0330400000003203ffffff01203fffff101803ff1110d3c03ff101fc0003ff020053403feff1000003feff0100003feff0000003fefeff00003fefef200000bf000051200beffff402007f0000512007effff402005f0000512005effff402003f0000512003effff402002f0000512002effff402001f0000512001effff402001700005120016ffff402000f0000512000effff402000b0000512000affff402000700005120006ffff40200051f0fc1000051000513000300005120002ffff40200021f0f82e00020f0001700020ef100d0000100f81b000002005870000000f03400000000032
def tc12_29:Cache:=.nd 1125899907899664 18 tc12_30 tc12_31
def tc12_25:Cache:=.nd 563297845780757 0 tc12_26 tc12_29
def tc12_17:Cache:=.nd 52845277618453 1 tc12_18 tc12_25
def tc12_1:Cache:=.nd 137439084858 57 tc12_2 tc12_17
def tc12_36:Cache:=bcb 8 51 9 1125968626331941 97 0x5e0001fdff6aabc000073fed077800006ffdabaeffffff110c7ddfffffe1feb5bbfffffbfed54f800007075865effffff0eb1a2200001be3c2943fffffc0406687fffff7ff83d000000df1e141ffffffe020333ffffffbffc1e7c00006f8f0a0f7fffff010199efffffdffe0f3d000037c785279fffff8080ccf3ffffefff079e40001be3c213c7ffffc0406678fffff7ff83cf10000df1e0a1e1ffffe020253c3ffffbffc1e784000f0839a0f08000f010259e0801fde16643c10007805472782000f00186cf04000f107359e0800000208d3c0fffffffc42781ffff07d894f03fffe00b119e07fffbff6093c0ffff7c6c26781fffef7d808f0000fef0b281e00003c20f4e3c000078099e8780000f001910f00001d0257a9e000039e16423c000073bec84780000788c3b4f00000f107aa1e00001e045263c00003bffcb67800006f9720cf00000df0b2b9e0000000209a3bffffffffc9277fffff8102f4effffff00f449dfffffde165007fffffc000440ffffff7f7808180000df0e0182fffffe0000205000037c380809fffff800008120000df0e02023ffffe0000204400037c3806087ffff8000081040000000020207fffc1d600040ffff7fec00081fffeff5800103fffdf0b000200fffe0001a0401fffbfbc04080000f00b0e4100000f1080a8200001e02426040000000001a03fffff80008807ffffefef010080001be1c0300fffffc000040100006f8701001fffff000010020001be1c03003ffffc000040020000000010003fffe0eb000007fffbff600000ffff7fac00001fffef858000003fff0000d00007ffdfde0200000078058720000007884054000000f01213000000000000d
def tc12_37:Cache:=bcb 8 59 9 1132496976617744 97 0x7f400100001e809fe8001800041429fd000300007a027fa00040001050a7f400080001e809fe8000c00041429fd000180007a027fa00020001050a7f400040001e809fe8000600041429fd0000c0007a027fa00010001050a7f400020001e809fe8000300041429fd000060007a027fa00008001050a7f400010001e809fe8000187c04c13fd0000308082857fa00004001050a7f400008001e809fe80000c7c0485dfd00001878f802ffa000030f1000b7f4000061e02017fe800004400486ffd0000081082a5bfa00001001f00aff4000020020028fe800004003c015fd000008000808ffa000002f11b03ff4000003e25609fe8000007c0485dfd0000008906a3ffa0000011117c4ff4000002061a29fe8000004049f75fd0000008082857fa00000100121bff4000001e6189bfe8000003c87223fd000000790982ffa000000f1f005ff4000001e2461afe8000003c44c0ffd000000788005bfa000000f0330cff4000001e02601fe8000003c0402ffd0000001082a5bfa00000003054f7f400000005e81ffe8000000085615fd0000000102937fa000000020437ff400000003e80afe800000007c02bfd0000000092c27fa0000000114547f4000000020a14fe8000000040051fd000000007a027fa00000000f0057f4000000002023be90040000054357d2008000002009fb400000ef33153f6800000004a327ed00000000501efd300000000a889fa6000000004013f4a00001de46037e9400000005404fd2400007791811fa4800000015013f4880001de46047e9100000005404fd2100007791811fa4200000015013f4820001de46037e9040000005404fd202000080a811fa403ffff100003f4807fffe020007e900ffffc00000fd201ffff790001fa400001f02b1cbf4800002023a157e9000004009c4afd200000080a8357a0010000015092f40020000008023e80060000054247d000c00000200800000000f00004800000000000012
def tc12_35:Cache:=.nd 1129199516524832 192 tc12_36 tc12_37
def tc12_39:Cache:=bcb 8 50 9 2251800015020548 97 0x3ffe82001f84dfffa00f893cbbffe803c1f83efffa00effe0ffffe802043292fffa008091ed7ffe801e61083fffa00787e153ffe800222292fffa00088010bffe8000422c8fffa00010007fffe80001f84d7ffa00778e05dffe7fffe380817fa0000088804068002022001019fff87e0004067ffe018001019fff7fe0004067ffde38020ffe0000088683fe8020232000ffa00801188c3fe8002022080bfa0000088802068002022000819fff87e0002067ffe018000819fff7fe0002067ffde380207fc0000088681fe80202320007fa00801188c1fe80020220805fa0000088801068002022000419fff87e0001067ffe018000419fff7fe0001067ffde380203fb0000088680fe80202320003fa00801188c0fe80020220802fa0000088800868002022000219fff87e0000867ffe018000219fff7fe0000867ffde380201fa80000886807e80202320001fa00801188c07e800202208017a0000088840468002022000119fff87e0000467ffe018000119fff7fe0000467ffde380200fa40000886803e80202320000fa00801189003e800202208009a0008088000267ffe018000099fff7fe00001e88000221b007a00808c80001e80200461e007a000808820016801e1f80b005a007806090016801de3826003a01781381c00e803de5e20001a087f8f0dc0068204022ea001a08007e054006820001836001a07fffe02800681ffe3833001a0100138a4006802223263001a008811c38006801fe5e32001a001008a040067ffe3f8000019fff88602c0067ffe1f8000019fff80e0640067ffe018070019fff7fe0000067ffde58190000000008850000000000009
def tc12_40:Cache:=bcb 8 60 10 2253999910687232 97 0xff80800403c400bff80700403c400bff8070007bc4008ff807000404701fff8070003fccc2bff807000040942eff8070000405009ff80700003c400bff80400403c400bff80300403c400bff8030007bc4008ff8030004047016ff8030003fccc25ff8030000409428ff8030000405009ff80300003c400bff801000804702fff8010007fccd69ff8010007bc4007ff8010004409467ff801000440504bff8000183fc4009ff800000800a84bff8000004447030ff80000043ccce4ff8000003fcc828ff8000003fc4009ff80000008094f8ff800000080501eff800000004401aff800000000803eff8000000004010ff7fffffffcc03cff7fffffffc4002ff7ff000804715cff7ff000800edf0ff7ff000800607aff7ff0007bc4050ff7ff000444b572ff7ff0004447170ff7ff000440de47ff7ff00044050c8ff7ff0003fc4062ff7ff00008094d8ff7ff00008050aebf8ff400040541a800ff000044540d800ff00004410007f97f00004054207f90000008054007f90000000400007f90000000040007f90000000000007f8fffffffc80027f8ff00044474007f8ff0004409c247f8ff00008054085f7ff40004054145f7ff40004010093f7ff60004054143f7ff600040100901000004040004200fff004040004200fff0007c0003f00fff000044547e00fff000044100a00fff0000400042003ff0007c0408d003ff00040040a5003ff000044947b003ff0000445061003ff00004040890007f000044540c0007f00004410000003f000044540c0003f00004410000001f000044540c0001f00004410000000f000044540c0000f000044100000007000044540d00007000044100000003000044540d000030000441000000010008008cd4000010007c0000000001000444540f00000004044004d00000000804681a000000004408ccb00000000084548100000000084100000000000008000000000000004401a00000000004000000000000000803e000000000000000
def tc12_38:Cache:=.nd 2253998843363840 63 tc12_39 tc12_40
def tc12_34:Cache:=.nd 2251799947911701 20 tc12_35 tc12_38
def tc12_43:Cache:=bcb 8 60 9 3377716900405780 97 0x800087fffddf800800087fffdc1800800007fffdfd800800007fffddf800800007fffdc18007fffc7fffdfd8007fffc7fffddf8007fffc7fffdc18007fffa7fffddf8007fff98001ddf80b7fff8801fffd80a7fff8801ffdf80e7fff8801ffc180c7fff87fffe1d8007fff87fffdff8027fff87fffdfd8007fff87fffde18027fff87fffddf8017fff87fffdc38037fff80061ddf80b7fff8001fffd80a7fff8001ffdf80d7fff8001ffc18097fff8000202120d7fff80001fe46147fff80001e210097fff80001e0300b7fff80001e01e097fff80001de3e087fff80001de1e007fff80001ddf80b7fff80001dc5e077fff8000002020a7fff8000001e0087fff8000000220b7fff800000002027fff800000000137fff7ffffffe0087fff7ffffffd80a7fff7fffffe42077fff7fffffe20147fff7fffffe02017fff7fffffdf80d7fff7fffffc180940078801ffdf80b40078001ffdf80b400780003bdf808400780001e2101f400780001de3e2b40078000000222e40078000000000940077fffffdf80b003f8801ffff8ca003f8001ffff8bd003f80003bff88d003f80001dff8be003f8000002238e003f8000002007e003f7fffffff8bd001f8801ffe18c8001f8001ffe18aa001f80003be1883001f80001de18af001f8000000438f001f800000020c6001f7fffffe18aa00038801ffdf80b00038001ffdf80b000380003bdf808000380001e2101e000380001de3e2b00038000000222d00038000000000900037fffffdf80b00018801ffdf80b00018001ffdf80b000180003bdf808000180001e2101e000180001de3e2b00018000000222d00018000000000900017fffffdf80b00008801ffdf80b00008001ffdf80b000080003bdf808000080001e2101e000080001de3e2b00008000000222d00008000000000900007fffffdf80b00000801ffdf80b00000001ffdf80b000000003bdf808000000001e2101e000000001de3e2b00000000000222d000000000000009
def tc12_44:Cache:=bcb 8 60 8 4503669420593184 97 0xfffefc03100f00bfffefc01011e010fffefc01010f015fffefc010100011fffefc00112fd0dfffefc00111170dfffefc00102fc09fffefc001020c0bfffefc001020309fffefc001011308fffefc001010300fffefc00100f00bfffefc001002307fffefc00012f50efffefc00012e400fffefc000120512fffefc00011f500fffefc00011f402fffefc00011e400fffefc00011e010fffefc00011150efffefc000110406fffefc00010f502fffefc00010f015fffefc000100011bfff0001010f05fbffefc01010f05dbffefc001f0f050bffefc00100f063bffefc0001205b4bffefc00011f427bffefc00010f05da002fc00011f508803efc00011f514803efc00011e409801f0001011e042801efc01011e042801efc001f1e03f801efc00012f57e801efc00012e40a801efc00011e0428000fc00011f5087ffffc00011f5087fff7c00011f5087fff3c00011f5087fff1c00011f5087fff0c00011f5087fff0c00011e4007fff0400201031d7fff0400111f5097fff0000201fa127fff0000111031c7fff0000021f54a7fff0000002e0007fff0000001f0127fff0000001e0007fff000000100137ffefc002020b7b7ffefc00112fd287ffefc0011207bc7ffefc00021f522400f0001010000e400efc01010000b400efc00010000b3fff040011105023fff000002105063fff000000100003ffefc0002105142042fc00010f50120030000001e00020030000000f00020030000000000000befc00010f511005efc00011f514005efc00011e4090040fc00010f501003ffc00010f501003f7c00010f501003f3c00010f501003f1c00010f501003f0c00010f501003f0000001e000003f0000000f002003f00000000004003efc002010b12003efc00111fd19003efc00010f511002efc00100f00b002efc00010f00d001efc00011e00a000efc00010000900010000001e00000010000000f00000010000000000000000000001e00000000000000f000000000000000000
def tc12_42:Cache:=.nd 4503635060855296 0 tc12_43 tc12_44
def tc12_46:Cache:=bcb 8 59 6 9007200328487184 97 0x7fffff00040470bfffffe000808993fffffc001002323fffff8002002607fffff00040000bfffffe0007f998ffffffc00012053bfffff800023e807fffff000044552fffffe000088281fffffc00011040bfffff800021e807fffff000043c10fffffe00008129dfffffc00010141bfffff8000200a17fffff000040015fffffe0000788237ffffc00011055afffff800021e88c800ff000040141803ffe0000802a3003ffc0001005460003f8000200a0c0003f00004014180003e00008028300003c000100506000038000200a0c0000300004014180000000000780100000000000000dffffffffffe2033fffff0008006d27ffffe0008886c2fffffc0011017c57ffff800200005afffff000040019400ffe00008782480000000021055100000000002000200000000003c003ffffe0001082ac4010000100f1058801ff80201e2099003ff00003c413200002000880a84400000000201520800000000002000fffff0000805561041fe00008028220040000000f000400800000000000800fffffffc40000bffe0000802a200bffc0001005440103f8000200a080203f00004014100403e00008028200803c000100504010038000200a080200300004014100400000000780000800000000000800ffffffffe202001fff0008006d2003ffe0008886b4007ffc000100544005ff800200005800bff000040015000ffe000087820000ffc0000f104400040000001e000000800000000000000fffffff880000010000000f0000002000000000000003ffffffc4000000400000078000000800000000000000ffffffe200000010000003c0000002000000000000003ffffff100000004000001e0000000800000000000000ffffff8800000010000000000000018002221a000000200040000b0000000080878200000000101000540000000201e20a000000000007c0000000000000800400000000000f00000000000000201000000000000001
def tc12_47:Cache:=bcb 8 60 6 18014398509556023 96 0xfffffffffc03780fffffffffc03742fffffffffc03340fffffffffc03250fffffffffbfff8efffffffffbffb46fffffffffbff782fffffffffbff655fffffffffbfba51bffffffffbff7928800fffffbff781803ffffffbff791801ffffffbff79180007ffffbff78180003ffffbff78180001ffffbff78180000ffffbff781800007fffbff781800003fffbff781800000fffbc3240800000fffbbf643800000fffbbba468000000003bfd128000000000039a27fffffffffffc31400000fffbbf6402fffffffffbf64b2ffffffffbff6592007fffffc03252200000fffc4379d200000fffbc3640200000fffbc32401ffffffffc43798100401003bfba56100400003bfba531003fffffbfba53100001ffffffb82100000fffc3fb88100000fffbbfa400ffffffffc3fb960840fffffbff781080100fffbc3240080100fffbbf640080100fffbbba4000bffffffbff791005ffffffbff79100407ffffbff78100403ffffbff78100401ffffbff78100400ffffbff781004007fffbff781004003fffbff781004000fffbc3240004000fffbbf642004000fffbbba440040000003bfd1200400000000399a003ffffffbff791000bffffffbf64b000bfffffbff6550007fffffc032500003fffffbfba51000080fffbc3240000080fffbbf640000080fffbbba40000040fffbc3240000040fffbbf640000040fffbbba40000020fffbc3240000020fffbbf640000020fffbbba40000010fffbc3240000010fffbbf640000010fffbbba40000008fffbc3240000008fffbbf640000008fffbbba40000008000003980000004fffbbf640000004000003980000002ffffbf64b000001003c03250000001003bff655000001003bfba54000000fffbc7240000000fffbc3642000000fffbc3240000000fffbbfa42000000fffbbf641000000fffbbbe4300000000bfbf64b000000003c03250000000003bff655000000003bfba5100000000000798d00000000000000d
def tc12_45:Cache:=.nd 18014398509552412 9 tc12_46 tc12_47
def tc12_41:Cache:=.nd 9007200328486960 3 tc12_42 tc12_45
def tc12_33:Cache:=.nd 3377716900405520 11 tc12_34 tc12_41
def tc12_51:Cache:=bcb 8 61 6 36028797018972932 97 0x1007ffffffff8451801ffffffffc228c0001ffffffe110600007ffffff088300001ffffff8441800007fffffc220c00001fffffe1106000007fffff0883000000ffffbbf008000007fffdc181c000003fffed1c1a000000000f713a50000000003fc6628000000001fc478a000003fffee0c00800001ffff706003000000003b830b17fffffffffc18c8801fffffffefc484000020000788ba200000ffffbc3001000007fffddf8008000000000f1160200802007fe8e2c100400003ff47130801fffffffa3898400008000fe2108200002000071090100000ffffb870008000000001c42b02203ffffffe1104100201ffff77e00080100ffffb83000400807fffda380005ffffffffe1144017ffffffff08a200807ffffff844100401ffffffc220802007fffffe110401001ffffff0882008007fffff8441004001fffffc2208020003fffeefc00010001ffff70604008000ffffb47040040000003dc4e90020000000ff19680100000007f11d2007ffffffff84510006000001dc1858002fffffffe0c54000ffffffff7e200003fffffff47110000407fffddf800000203fffee0c00000101ffff68e00000040ffffbbf000000207fffdc1800000103fffed1c00000041ffff77e00000020ffffb83000000107fffda3800000043fffeefc00000021ffff70600000010ffffb47000000080001fe3200000023fffeefc00000011ffff70600000008ffffb47000000040001fe3200000013fffee0c000000080007f8c800000030003b830b000000801ffdf88000000400ffe0c54000002007fe8e28000000ffffbff000000007fffde1810000003fffeefc00000001ffff70e04000000ffffb83010000007fffda5818000000030ee0c2c000000007ff7e20000000003ff8315000000001ffa38880000000010019340000000007f199a0000000003c06090000000001de5058000000000ef1f240000000007717900000000003b87c00000000001dc1858000000000ed3f1c00000000000089c000000000000000
def tc12_52:Cache:=bcb 8 62 6 63050394783195413 97 0x28000000004004b16000003fffeffb01000000ffffbfec03000003fffeffb00b000000003bfecb2bfffffffffffb64a00800000003ad22800004000110074a00000ffffc3ec02800003ffff0eb00a00000000044018240100400fff0b58900400003ffc2d32400ffffffff0b4c9000020004004022400004000101020900000ffffc02c024000000001010588901000000000012200403ffff0eb00880100ffffbfec02200403fffef0b008300000000000112060000000000044810080000000001204010000000000481002000000000120400400000000048100080000000012040010000000004810000ffffc3ac02040003fffeffb08810000ffffbc2c42040000001f0164881000000040421a20400000010012a48100000000000112003000000effb2c800bffffffffed5200200000000eb408003fffffffc2d12000203ffff0eb00800080ffffbfec02000203fffef0b00800040ffffc3ac02000103fffeffb00800040ffffbc2c02000083ffff0eb00800020ffffbfec02000083fffef0b008000200004042002000043ffff0eb00800010ffffbfec02000043fffef0b008000100004042002000023ffff0eb00800008ffffbfec02000023fffef0b008000080004042002000013fffeffb00800004000404200200000c000effb2c800001004003ad0200000400ffffb54800001003ffc2d42000003ffff1eb00800000ffffc3ec22000003ffff0eb00800000ffffc02c22000003fffeffb04800000ffffbc6c32000000030effb2c800000004003ad0200000000ffffb54800000003ffc2d1200000000102083480000000040088d2000000000f207248000000003c45cb2000000000f10e248000000003c07882000000000f00e008000000003bfecb2000000000ef2e1c80000000000800e200000000001ef008000000000044122000000000010000800000000003fc2200000000000ef00800000000003ad020000000000020388000000000003c620000000000000087fffffffffffed51fffffffffff0b44000000000000012
def tc12_50:Cache:=.nd 54606420359782677 1 tc12_51 tc12_52
def tc12_54:Cache:=bcb 8 62 6 108086391057027371 97 0x2100001fffc3fe828400003ffe1ffa22100000fff7ffd4083fffffffe1ffa5a0a00fffff83fa818200403ffe00d502080100fff7ff9408200403ffdfef5020600003ff83fa9180bffffffe0fea4602007ffff83fa8180800ffffe0fea0602001ffff83fa81808003fffe0fea06020007fff83fa81808000fffe0fea06020000fff8035408080003ffdffe50a020000fff7fbd44808000000000004a01fffffffc43c9a807fffffff0ffca601fffffff83fa918002fffffeffe52e000bfffff83f9558001fffffe10d5420003fffff83bd518000203ffe00d502000080fff7ff9408000203ffdfef502000040fff8035408000103ffdffe502000040fff7fbd4080000fffff10f202000020fff8035408000083ffdffe502000020fff7fbd40800007ffff10f202000010fff8035408000043ffdffe502000010fff7fbd40800003ffff10f202000008fff8035408000023ffdffe502000008fff7fbd40800001ffff10f202000004fff7ff940800000ffff10f202000002fffbff94b800000400e10d54200000100383f955800000400e0ef552000000fff8075408000003ffe00e50a000000fff8035408000003ffdfff50a000000fff7ff9418000003ffdff050e00000000bbff94b800000000e10d54200000000383f955800000000e0ef545fffffffffc47c8d7fffffffff100c35fffffffffc07c497fffffffff01012dfffffffffc03e097fffffffff000821fffffffffbffe007ffffffffeffe52dfffffffffbfc6077ffffffffe11ea39fffffffff8476407ffffffffe10fa49fffffffff843a807ffffffffe10e909fffffffff8436407ffffffffe10d541fffffffff84028e7ffffffffe0ff919fffffffff83fa827ffffffffe0fe555fffffffff83bd513ffffffffe0fea480800fffff83fa81003ffffffe0fea44007ffffff83fa9100001ffffe0fea0400003ffff83fa81000007fffe0fea0400000ffff83fa81000001fffe0fea04000003fff83fa810000003ffe00d500000000fff7ff9430000003ffdfef518000000000000012
def tc12_55:Cache:=bcb 8 63 6 145242187495383072 96 0xfe00800ff800f021fc00001ff0000043f7fe40bfdfe3c007effc817fbfc3c00fdff902ff7f80001fbff201ff101fd03f7fe403fe2020e07effc417fbfc7800fdff882ff7f87801fbff105feff00003f7fe203fe203fa07effc407fc4041c0fdff842ff7f8f001fbff085feff0f003f7fe10bfdfe00007effc207fc407f40fdff840ff8808381fbff045feff1e003f7fe08bfdfe1e007effc117fbfc0000fdff820ff880fe81fbff041ff1010703f7fe04bfdfe3c007effc097fbfc3c00fdff812ff7f80001fbff021ff101fd03f7fe043fe2020e07effc057fbfc3c00fdff808ff880fe81fbff011ff1010703f7fe01bfe1e1e05feffc01800007810fdff803000007829fbff00600000004bf7fe00bfe3e2141feffc017fbfcb800fdff802ff7f8f805fbff005feff1e003f7fe00bfdfe20017effc017fbfc3c01fdff802ff7f80807fbff002020f0f02ff7fe00400003c087effc00800003c14fdff801000000021fbff001ff1f20b2ff7fe003fe3e23647effc007fc40bf4dfdff800ff8808b9bfbff001ff0f2fc27f7fe003fe1e4185feffc007fc3c80c9fdff800ff8788991fbff001ff0f10303f7fe003fe1e1e05feffc007fc3c08c7fdff800ff8017a9dfbff001ff002e403f7fe003fe0040a97effc007fc007d40fdff800ff800fa05fbff001ff001e403f7fe003fe003c087effc007fc00454efdff800ff8008209fbff001ff000f50bf7fe003fe001e0a7effc007fc000010bdff7ffff8007aa4fdff3ffff000f505f8fdffffe001ea8bf0fbffffc003d517dff8ffff8007a82fbff0ffff000f505f7fe0fffe001ea0beffc0fffc003d417dff80fff8007a82fbff00fff000f505f7fe007fdfe3c003effc00ffbfc3c037dff801ff7f8000cfbfefffff1f10b49f7fdffffe203fb13effbffffc4041f13dff801ff7f878003bff003feff0f00037fe007fdfe1e0002ffc00ffbfc3c0003ff7ffff878781607fefffff000f0640801ffffe003c0900ffc00ffc047d5d01ff801ff7f8f80003ff003feff1e00007fdffffe023eac0000000000000013
def tc12_53:Cache:=.nd 145242187494334496 19 tc12_54 tc12_55
def tc12_49:Cache:=.nd 108086391056966173 34 tc12_50 tc12_53
def tc12_58:Cache:=bcb 8 64 6 288232576786637312 97 0xffff9fe7fbffcd68ffff9fe7fbffc91bffff9fe7fbffc542ffff9fe7fbffc412ffff9fe7fbff880fbfff7feffc77c691bfff7feffbffc55281ff7feffc00055881ff7feffc00011980ff7feffbffc95680ff7feffbffc502807f8feffbffc541803f7ff3fc77c691803f7ff3fbffc551801f7feffc77c691801f7feffbffc5517fff87effbffc5417fff83effbffc5417fff81effbffc5417fff80effbffc5417fff806ffbffc5417fff802ffbffc5417fff800ffc7788897fff7ffffbfc00007fff7ffffbfbc4037fff7ffffbfb88067fff7feffc7bcad27fff7feffc78069a7fff7feffc77ca997fff7feffc4007627fff7feffc3fc9f17fff7feffc3c43117fff7feffc3b8cd13fff7ffffbfbc4001fff7ffffbfbc4000fff7ffffbfbc40007ff7ffffbfbc40005ff7feffc00054205ff7feffc00010803ff7ffffbfbc40002ff7fffffffc41902ff7fefffffc41802ff7feffc3bc40b02ff7feffc00095702ff7feffc00051502ff7feffbffc418023f7ff3fc000556023f7ff3fc000111020000000000001201fffff00000001201ffffeffc00455101ffffeffc00410801ffffeffc00001201ff7ffffc04055d01ff7ffffbfc040001ff7ffffbfc000001ff7feffc40474401ff7feffc4009ca01ff7feffc040558013f7ff3fbffc954013f7ff3fbffc50200ffbfeffbffcd5100ffbfeffbff881200ff800ffc3fc94200ff7ffffc03c94600ff7ffffbfbc80000ff7feffc400b4c00ff7feffc3fcdc400ff7feffc03c95400bf8ff3fc77c69100bf8ff3fbffc551007f8ffffbfc0000007f8ffffbfbc400007f8ffffbfb8800005f7ff3fc77c691005f7ff3fbffc551003f87f3fbffc541003f83f3fbffc541003f81f3fbffc541003f80f3fbffc541003f8073fbffc541003f8033fbffc541003f8013fc778889003f8003fbfc0000003f8003fbfbc402003f8003fbfb8804003f7ff5fc77c691003f7ff5fbffc551003f7ff3fc7bcad2003f7ff3fc78069a003f7ff3fc77ca99003f7ff3fc40075a003f7ff3fc3c4311003f7ff3fc3b8cd100003feffc3bc40b00003feffbffc4140000000000000010
def tc12_59:Cache:=bcb 8 44 7 576461302059246101 97 0x80000ef8a8280000770f045ffffff80024ffffff800047fffff8000440006f7d8041ffff7f58041ffff77d8041ffff70581400ffff800240000ef8a8240000770f042ffffff800227fffff8000240006f7d8021ffff7f58021ffff77d8021ffff705812007fff800220000ef8a8220000770f0417fffff800211ffff7f58011ffff77d8011ffff705811003fff800210000ef8a8210000770f0409ffff7f58009ffff77d8009ffff705810801fff800208000ef8a8208000770f0304010ef7d8804001700280040016f8a8a04000ef868804000ef0e98040006f7d8002007ff7d92020007801810200077868102000770e8a01ffff8758001ffff7fd8901ffff7f58001ffff7858901ffff77d8101ffff70d89005ffff8002003ffff8002002ffff8002001ffff80020017fff8002000ffff8002000bfff80020007fff80020005fff80020003fff80020001fff800200010ef7d8800007ff7d92000016f8a9100000f80b2c00000f7932700000f0828d00000f0798000000f00aad00000f0028800000f0019100000eff98000000eff58000000ef92ad00000ef898b00000ef828100000ef7d8800000ef068000000ef05880000080840c000007f91440000078fb87000007883a800000787b8100000780bb80000078072700000778f2b0000077870a00000777d9300000771723000006ff580000006f7d80000006f058000000008014000000077800000000082f00000000008
def tc12_57:Cache:=.nd 576461302059246100 17 tc12_58 tc12_59
def tc12_61:Cache:=bcb 8 57 6 576461371852460064 97 0x1003bf004040017801df8003e0004400efc00100238e0077e000088ae3003bf00004411b801df80002000bc000fc00100130a0007e000088286fffff0004004c37ffff8000220a1bfff7c00100130dfffbe000088286fffcf0004004c37ffe78000220a1bfff1c00100130dfff8e000088286fffc30004004c27ffe18000220a1bfff00002010a01fff800001082a6fffc0000007c007ffe00000020003fff0000000f001fff80000000800fffbf000807f097ffdf800402375bffefc001120d71fff7e00088fe16fffbf0004445ed7ffdf8000420b4b002fd001f0fa458017e800087aa28013f0007c3e914009f800021ea8a003fc00010f505001be000087a82800cf000043d4140063800021ea0a0030c00010f5050018000000f000800c0000003c0140060000000001a002fc001f1fa9d0017e000f8856a800bf00040bb114005f80020027697fefd00010f5087ff7ec00087a842ffbf000043d420ffdf800021ea105fefc00010f5081ff7e000087a840bfbf000043d4203fdf800021ea1017efc00010f50807f7e000087a8402fbf000043d4200fdf800021ea1005efc00011f52002f7e00008f20000fbf000043d42005e0002021e09002efc01010f0480177e000f8781000bbf000403c13005df8000240b7802efc00011f4440177e000087824007bf004047808003df8003e3c00001efc00012f55000f7e000097200007bf000047808001df8003e0004000efc0001115a00077e000088236003bf00004000f0003f800021ea100017c00010f5000009e000087a8000047000043d4000021800021ea0000104000f0f0000008000000f00000040000003c00000200000000008000fc80010f5080007e000f885040003f0004004c30000f800021ea100003c00010f5000000e000087a8000003000043d40000008001e1e0000000000001e0000000000000780000000000000001
def tc12_62:Cache:=bcb 8 65 6 578150426797416724 96 0xbf3ff804003c00c8df9ffc0200000014a00ffe010000080bf007ff00800003c197fbff8040000022dbfdffc02000000009fe00001000f00322ff000008000000517f5ff806003c00c8bfaffc03000000145fcfff01000000082fe7ff408000000417f3ff90400000020bf9ffc42000000105fcffe11000000082fe7ff048000000417f3ff814003be1c8bf9ffc05ffff0ec01fcffe02ffff7fe04fe7ff017fffbc3047f3ff804003e02ed3f9ffc02001e10685fcffe01000f00b4efe7ff008004042627f3ff804001e3f08bf9ffc02000ef1f7d7cffe000000000887e9ff000000000433f3ff807fffe1d801f9ffc03fffeffc00fcffe01ffff786027e7ff000004042423f3ff80000200261979ffc000000001107d1fe000000000863e7ff00ffffc3b001f3ff807fffdff800f9ffc03fffef0c047cffe000008084843e7ff000004004c3173ff8000000002207a1fc0000000010c3cffe01ffff876001e7ff00ffffbff000f3ff807fffde180879ffc000010109083cffe00000800986167ff000000000440741f80000000021839ffc03ffff0ec001cffe01ffff7fe000e7ff00ffffbc301073ff80000202121039ffc0000100130c14ffe000000000880681f00000000043033ff807fffe1d80019ffc03fffeffc000cffe01ffff78602067ff00000404242033ff80000200261811ffc0000001012808ffe000000078100280f00000000043013ff807fffe1d80009ffc03fffeffc0004ffe01ffff78602027ff00000404242013ff80000200261805ffc0400ffffc7802ffe0001877fe26017ff00003ffff1d00bff800003bff84005ffc00000f01fac02ffe0000077fe26017ff0000000447d00bff80000002015805ffbffffffffc7402000000000080c60080701004003b0a0040380002001d8500201c00001e0ec000100e000000100ae0080700000007c080040380000001d85001ffc04001000f0c00ffe020000880b6007ff00ffffc7b00003ff807fffe1f80001ffc03ffff0ec0000ffe01ffff80602007ff00000408244003ff80000202274001ffc0000011019400000000000008c20000000000000002
def tc12_60:Cache:=.nd 577588301479936032 8 tc12_61 tc12_62
def tc12_56:Cache:=.nd 576461370845831445 2 tc12_57 tc12_60
def tc12_48:Cache:=.nd 288232575712895488 16 tc12_49 tc12_56
def tc12_32:Cache:=.nd 36028797018972709 18 tc12_33 tc12_48
def tc12_0:Cache:=.nd 1125951446458661 34 tc12_1 tc12_32
def V2:=tc12_0
end A146126Cert
namespace A146126Cert
private def tv7_1:tc7_1.check (fun key => YS 7 5 key table7 trans7 cache7 bottom7)=true:=by decide +kernel
private def tv7_2:tc7_2.check (fun key => YS 7 5 key table7 trans7 cache7 bottom7)=true:=by decide +kernel
private def tv7_0:tc7_0.check (fun key => YS 7 5 key table7 trans7 cache7 bottom7)=true:=by
  exact Cache.ZI (by decide +kernel) tv7_1 tv7_2
private def V4:tieCache7.check (fun key => YS 7 5 key table7 trans7 cache7 bottom7)=true:=tv7_0
private def tv8_3:tc8_3.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_4:tc8_4.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_2:tc8_2.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_3 tv8_4
private def tv8_6:tc8_6.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_7:tc8_7.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_5:tc8_5.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_6 tv8_7
private def tv8_1:tc8_1.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_2 tv8_5
private def tv8_10:tc8_10.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_11:tc8_11.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_9:tc8_9.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_10 tv8_11
private def tv8_13:tc8_13.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_14:tc8_14.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_12:tc8_12.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_13 tv8_14
private def tv8_8:tc8_8.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_9 tv8_12
private def tv8_0:tc8_0.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_1 tv8_8
private def V5:tieCache8.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=tv8_0
private def tv9_4:tc9_4.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_5:tc9_5.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_3:tc9_3.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_4 tv9_5
private def tv9_7:tc9_7.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_8:tc9_8.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_6:tc9_6.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_7 tv9_8
private def tv9_2:tc9_2.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_3 tv9_6
private def tv9_11:tc9_11.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_12:tc9_12.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_10:tc9_10.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_11 tv9_12
private def tv9_14:tc9_14.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_15:tc9_15.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_13:tc9_13.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_14 tv9_15
private def tv9_9:tc9_9.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_10 tv9_13
private def tv9_1:tc9_1.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_2 tv9_9
private def tv9_19:tc9_19.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_20:tc9_20.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_18:tc9_18.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_19 tv9_20
private def tv9_22:tc9_22.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_23:tc9_23.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_21:tc9_21.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_22 tv9_23
private def tv9_17:tc9_17.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_18 tv9_21
private def tv9_26:tc9_26.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_27:tc9_27.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_25:tc9_25.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_26 tv9_27
private def tv9_29:tc9_29.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_30:tc9_30.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_28:tc9_28.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_29 tv9_30
private def tv9_24:tc9_24.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_25 tv9_28
private def tv9_16:tc9_16.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_17 tv9_24
private def tv9_0:tc9_0.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_1 tv9_16
private def V6:tieCache9.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=tv9_0
private def tv10_4:tc10_4.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_5:tc10_5.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_3:tc10_3.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_4 tv10_5
private def tv10_7:tc10_7.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_8:tc10_8.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_6:tc10_6.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_7 tv10_8
private def tv10_2:tc10_2.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_3 tv10_6
private def tv10_11:tc10_11.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_12:tc10_12.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_10:tc10_10.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_11 tv10_12
private def tv10_14:tc10_14.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_15:tc10_15.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_13:tc10_13.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_14 tv10_15
private def tv10_9:tc10_9.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_10 tv10_13
private def tv10_1:tc10_1.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_2 tv10_9
private def tv10_19:tc10_19.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_20:tc10_20.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_18:tc10_18.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_19 tv10_20
private def tv10_22:tc10_22.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_23:tc10_23.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_21:tc10_21.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_22 tv10_23
private def tv10_17:tc10_17.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_18 tv10_21
private def tv10_26:tc10_26.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_27:tc10_27.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_25:tc10_25.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_26 tv10_27
private def tv10_29:tc10_29.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_30:tc10_30.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_28:tc10_28.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_29 tv10_30
private def tv10_24:tc10_24.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_25 tv10_28
private def tv10_16:tc10_16.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_17 tv10_24
private def tv10_0:tc10_0.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_1 tv10_16
private def VZ:VY.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=tv10_0
private def tv11_5:tc11_5.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_6:tc11_6.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_4:tc11_4.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_5 tv11_6
private def tv11_8:tc11_8.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_9:tc11_9.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_7:tc11_7.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_8 tv11_9
private def tv11_3:tc11_3.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_4 tv11_7
private def tv11_12:tc11_12.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_13:tc11_13.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_11:tc11_11.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_12 tv11_13
private def tv11_15:tc11_15.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_16:tc11_16.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_14:tc11_14.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_15 tv11_16
private def tv11_10:tc11_10.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_11 tv11_14
private def tv11_2:tc11_2.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_3 tv11_10
private def tv11_20:tc11_20.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_21:tc11_21.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_19:tc11_19.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_20 tv11_21
private def tv11_23:tc11_23.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_24:tc11_24.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_22:tc11_22.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_23 tv11_24
private def tv11_18:tc11_18.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_19 tv11_22
private def tv11_27:tc11_27.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_28:tc11_28.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_26:tc11_26.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_27 tv11_28
private def tv11_30:tc11_30.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_31:tc11_31.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_29:tc11_29.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_30 tv11_31
private def tv11_25:tc11_25.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_26 tv11_29
private def tv11_17:tc11_17.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_18 tv11_25
private def tv11_1:tc11_1.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_2 tv11_17
private def tv11_36:tc11_36.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_37:tc11_37.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_35:tc11_35.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_36 tv11_37
private def tv11_39:tc11_39.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_40:tc11_40.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_38:tc11_38.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_39 tv11_40
private def tv11_34:tc11_34.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_35 tv11_38
private def tv11_43:tc11_43.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_44:tc11_44.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_42:tc11_42.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_43 tv11_44
private def tv11_46:tc11_46.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_47:tc11_47.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_45:tc11_45.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_46 tv11_47
private def tv11_41:tc11_41.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_42 tv11_45
private def tv11_33:tc11_33.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_34 tv11_41
private def tv11_51:tc11_51.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_52:tc11_52.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_50:tc11_50.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_51 tv11_52
private def tv11_54:tc11_54.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_55:tc11_55.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_53:tc11_53.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_54 tv11_55
private def tv11_49:tc11_49.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_50 tv11_53
private def tv11_58:tc11_58.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_59:tc11_59.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_57:tc11_57.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_58 tv11_59
private def tv11_61:tc11_61.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_62:tc11_62.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_60:tc11_60.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_61 tv11_62
private def tv11_56:tc11_56.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_57 tv11_60
private def tv11_48:tc11_48.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_49 tv11_56
private def tv11_32:tc11_32.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_33 tv11_48
private def tv11_0:tc11_0.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_1 tv11_32
private def V1:V0.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=tv11_0
private def tv12_5:tc12_5.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_6:tc12_6.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_4:tc12_4.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_5 tv12_6
private def tv12_8:tc12_8.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_9:tc12_9.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_7:tc12_7.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_8 tv12_9
private def tv12_3:tc12_3.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_4 tv12_7
private def tv12_12:tc12_12.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_13:tc12_13.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_11:tc12_11.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_12 tv12_13
private def tv12_15:tc12_15.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_16:tc12_16.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_14:tc12_14.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_15 tv12_16
private def tv12_10:tc12_10.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_11 tv12_14
private def tv12_2:tc12_2.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_3 tv12_10
private def tv12_20:tc12_20.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_21:tc12_21.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_19:tc12_19.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_20 tv12_21
private def tv12_23:tc12_23.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_24:tc12_24.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_22:tc12_22.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_23 tv12_24
private def tv12_18:tc12_18.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_19 tv12_22
private def tv12_27:tc12_27.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_28:tc12_28.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_26:tc12_26.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_27 tv12_28
private def tv12_30:tc12_30.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_31:tc12_31.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_29:tc12_29.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_30 tv12_31
private def tv12_25:tc12_25.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_26 tv12_29
private def tv12_17:tc12_17.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_18 tv12_25
private def tv12_1:tc12_1.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_2 tv12_17
private def tv12_36:tc12_36.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_37:tc12_37.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_35:tc12_35.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_36 tv12_37
private def tv12_39:tc12_39.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_40:tc12_40.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_38:tc12_38.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_39 tv12_40
private def tv12_34:tc12_34.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_35 tv12_38
private def tv12_43:tc12_43.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_44:tc12_44.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_42:tc12_42.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_43 tv12_44
private def tv12_46:tc12_46.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_47:tc12_47.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_45:tc12_45.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_46 tv12_47
private def tv12_41:tc12_41.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_42 tv12_45
private def tv12_33:tc12_33.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_34 tv12_41
private def tv12_51:tc12_51.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_52:tc12_52.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_50:tc12_50.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_51 tv12_52
private def tv12_54:tc12_54.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_55:tc12_55.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_53:tc12_53.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_54 tv12_55
private def tv12_49:tc12_49.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_50 tv12_53
private def tv12_58:tc12_58.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_59:tc12_59.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_57:tc12_57.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_58 tv12_59
private def tv12_61:tc12_61.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_62:tc12_62.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_60:tc12_60.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_61 tv12_62
private def tv12_56:tc12_56.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_57 tv12_60
private def tv12_48:tc12_48.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_49 tv12_56
private def tv12_32:tc12_32.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_33 tv12_48
private def tv12_0:tc12_0.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_1 tv12_32
private def V3:V2.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=tv12_0
end A146126Cert
-- Each numerical interval is independently checked by the Lean kernel.
namespace A146126Cert
abbrev q7:=prefixRun (Xb 5 (fun b => Yx 7 5 b table7 trans7 cache7 bottom7 tieCache7))
abbrev r7:=Vh (Xb 5 (fun b => Yx 7 5 b table7 trans7 cache7 bottom7 tieCache7))
private theorem a7 (ps:List ℕ) (hp:ps.length < 4):q7 ps =
    r7 ps (Vk ps) (Vb 5 (Vf ps) ps (25-(4-ps.length))-Vk ps) :=
  Vj 5 (Xb 5 (fun b => Yx 7 5 b table7 trans7 cache7 bottom7 tieCache7)) (by intros; apply Xd) ps hp
private def c1:r7 [] 0 1=13952:=by decide +kernel
private def c2:r7 [] 1 1=12436:=by decide +kernel
private def c3:r7 [] 2 19=16813:=by decide +kernel
theorem count7:q7 []=43201:=
  (a7 [] (by decide)).trans ((rangeJoin c1 (rangeJoin c2 c3)).trans (by decide +kernel))
abbrev q8:=prefixRun (Xb 6 (fun b => Yx 8 6 b table8 trans8 cache8 bottom8 tieCache8))
abbrev r8:=Vh (Xb 6 (fun b => Yx 8 6 b table8 trans8 cache8 bottom8 tieCache8))
private theorem a8 (ps:List ℕ) (hp:ps.length < 4):q8 ps =
    r8 ps (Vk ps) (Vb 6 (Vf ps) ps (36-(4-ps.length))-Vk ps) :=
  Vj 6 (Xb 6 (fun b => Yx 8 6 b table8 trans8 cache8 bottom8 tieCache8)) (by intros; apply Xd) ps hp
private def c6:r8 [1,0] 2 14=16980:=by decide +kernel
private def c7:r8 [1,0] 16 18=1612:=by decide +kernel
private def c5:q8 [1,0]=18592:=
  (a8 [1,0] (by decide)).trans ((rangeJoin c6 c7).trans (by decide +kernel))
private def c8:r8 [0] 2 5=14574:=by decide +kernel
private def c4:q8 [0]=33166:=
  (a8 [0] (by decide)).trans ((rangeJoin (Vp c5) c8).trans (by decide +kernel))
private def c10:r8 [1] 2 5=17890:=by decide +kernel
private def c11:r8 [1] 7 1=13114:=by decide +kernel
private def c9:q8 [1]=31004:=
  (a8 [1] (by decide)).trans ((rangeJoin c10 c11).trans (by decide +kernel))
private def c12:r8 [] 2 1=21194:=by decide +kernel
private def c13:r8 [] 3 1=17522:=by decide +kernel
private def c14:r8 [] 4 1=12902:=by decide +kernel
private def c15:r8 [] 5 4=6784:=by decide +kernel
private def c16:r8 [] 9 23=2492:=by decide +kernel
theorem count8:q8 []=125064:=
  (a8 [] (by decide)).trans ((rangeJoin (Vp c4) (rangeJoin (Vp c9) (rangeJoin c12 (rangeJoin c13 (rangeJoin c14 (rangeJoin c15 c16)))))).trans (by decide +kernel))
abbrev q9:=prefixRun (Xb 7 (fun b => Yx 9 7 b table9 trans9 cache9 bottom9 tieCache9))
abbrev r9:=Vh (Xb 7 (fun b => Yx 9 7 b table9 trans9 cache9 bottom9 tieCache9))
private theorem a9 (ps:List ℕ) (hp:ps.length < 4):q9 ps =
    r9 ps (Vk ps) (Vb 7 (Vf ps) ps (49-(4-ps.length))-Vk ps) :=
  Vj 7 (Xb 7 (fun b => Yx 9 7 b table9 trans9 cache9 bottom9 tieCache9)) (by intros; apply Xd) ps hp
private def c19:r9 [1,0] 2 5=19234:=by decide +kernel
private def c20:r9 [1,0] 7 13=13428:=by decide +kernel
private def c21:r9 [1,0] 20 27=3310:=by decide +kernel
private def c18:q9 [1,0]=35972:=
  (a9 [1,0] (by decide)).trans ((rangeJoin c19 (rangeJoin c20 c21)).trans (by decide +kernel))
private def c22:r9 [0] 2 5=15432:=by decide +kernel
private def c24:r9 [7,0] 8 19=12202:=by decide +kernel
private def c25:r9 [7,0] 27 20=1684:=by decide +kernel
private def c23:q9 [7,0]=13886:=
  (a9 [7,0] (by decide)).trans ((rangeJoin c24 c25).trans (by decide +kernel))
private def c17:q9 [0]=65290:=
  (a9 [0] (by decide)).trans ((rangeJoin (Vp c18) (rangeJoin c22 (Vp c23))).trans (by decide +kernel))
private def c28:r9 [2,1] 3 17=18152:=by decide +kernel
private def c29:r9 [2,1] 20 27=5054:=by decide +kernel
private def c27:q9 [2,1]=23206:=
  (a9 [2,1] (by decide)).trans ((rangeJoin c28 c29).trans (by decide +kernel))
private def c30:r9 [1] 3 5=12074:=by decide +kernel
private def c32:r9 [8,1] 9 22=23470:=by decide +kernel
private def c33:r9 [8,1] 31 16=3696:=by decide +kernel
private def c31:q9 [8,1]=27166:=
  (a9 [8,1] (by decide)).trans ((rangeJoin c32 c33).trans (by decide +kernel))
private def c26:q9 [1]=62446:=
  (a9 [1] (by decide)).trans ((rangeJoin (Vp c27) (rangeJoin c30 (Vp c31))).trans (by decide +kernel))
private def c35:r9 [2] 3 5=28635:=by decide +kernel
private def c36:r9 [2] 8 2=15762:=by decide +kernel
private def c34:q9 [2]=44397:=
  (a9 [2] (by decide)).trans ((rangeJoin c35 c36).trans (by decide +kernel))
private def c38:r9 [3] 4 6=27543:=by decide +kernel
private def c39:r9 [3] 10 1=11375:=by decide +kernel
private def c37:q9 [3]=38918:=
  (a9 [3] (by decide)).trans ((rangeJoin c38 c39).trans (by decide +kernel))
private def c41:r9 [4] 5 6=22707:=by decide +kernel
private def c42:r9 [4] 11 1=8947:=by decide +kernel
private def c40:q9 [4]=31654:=
  (a9 [4] (by decide)).trans ((rangeJoin c41 c42).trans (by decide +kernel))
private def c43:r9 [] 5 1=24488:=by decide +kernel
private def c45:r9 [6] 7 20=8551:=by decide +kernel
private def c46:r9 [6] 27 19=20:=by decide +kernel
private def c44:q9 [6]=8571:=
  (a9 [6] (by decide)).trans ((rangeJoin c45 c46).trans (by decide +kernel))
private def c47:r9 [] 7 3=5224:=by decide +kernel
private def c48:r9 [] 10 3=6944:=by decide +kernel
private def c49:r9 [] 13 32=2495:=by decide +kernel
theorem count9:q9 []=290427:=
  (a9 [] (by decide)).trans ((rangeJoin (Vp c17) (rangeJoin (Vp c26) (rangeJoin (Vp c34) (rangeJoin (Vp c37) (rangeJoin (Vp c40) (rangeJoin c43 (rangeJoin (Vp c44) (rangeJoin c47 (rangeJoin c48 c49))))))))).trans (by decide +kernel))
abbrev q10:=prefixRun (Xb 8 (fun b => Yx 10 8 b table10 trans10 cache10 bottom10 VY))
abbrev r10:=Vh (Xb 8 (fun b => Yx 10 8 b table10 trans10 cache10 bottom10 VY))
private theorem a10 (ps:List ℕ) (hp:ps.length < 4):q10 ps =
    r10 ps (Vk ps) (Vb 8 (Vf ps) ps (64-(4-ps.length))-Vk ps) :=
  Vj 8 (Xb 8 (fun b => Yx 10 8 b table10 trans10 cache10 bottom10 VY)) (by intros; apply Xd) ps hp
private def c52:r10 [1,0] 2 5=25090:=by decide +kernel
private def c53:r10 [1,0] 7 1=8782:=by decide +kernel
private def c54:r10 [1,0] 8 3=14414:=by decide +kernel
private def c55:r10 [1,0] 11 20=9548:=by decide +kernel
private def c56:r10 [1,0] 31 31=4124:=by decide +kernel
private def c51:q10 [1,0]=61958:=
  (a10 [1,0] (by decide)).trans ((rangeJoin c52 (rangeJoin c53 (rangeJoin c54 (rangeJoin c55 c56)))).trans (by decide +kernel))
private def c57:r10 [0] 2 6=27544:=by decide +kernel
private def c59:r10 [8,0] 9 7=15096:=by decide +kernel
private def c60:r10 [8,0] 16 31=8380:=by decide +kernel
private def c61:r10 [8,0] 47 15=822:=by decide +kernel
private def c58:q10 [8,0]=24298:=
  (a10 [8,0] (by decide)).trans ((rangeJoin c59 (rangeJoin c60 c61)).trans (by decide +kernel))
private def c50:q10 [0]=113800:=
  (a10 [0] (by decide)).trans ((rangeJoin (Vp c51) (rangeJoin c57 (Vp c58))).trans (by decide +kernel))
private def c64:r10 [2,1] 3 7=22452:=by decide +kernel
private def c65:r10 [2,1] 10 27=11646:=by decide +kernel
private def c66:r10 [2,1] 37 25=4236:=by decide +kernel
private def c63:q10 [2,1]=38334:=
  (a10 [2,1] (by decide)).trans ((rangeJoin c64 (rangeJoin c65 c66)).trans (by decide +kernel))
private def c67:r10 [1] 3 6=22998:=by decide +kernel
private def c69:r10 [9,1] 10 10=27036:=by decide +kernel
private def c70:r10 [9,1] 20 37=21630:=by decide +kernel
private def c71:r10 [9,1] 57 5=210:=by decide +kernel
private def c68:q10 [9,1]=48876:=
  (a10 [9,1] (by decide)).trans ((rangeJoin c69 (rangeJoin c70 c71)).trans (by decide +kernel))
private def c62:q10 [1]=110208:=
  (a10 [1] (by decide)).trans ((rangeJoin (Vp c63) (rangeJoin c67 (Vp c68))).trans (by decide +kernel))
private def c74:r10 [3,2] 4 37=39659:=by decide +kernel
private def c75:r10 [3,2] 41 21=4192:=by decide +kernel
private def c73:q10 [3,2]=43851:=
  (a10 [3,2] (by decide)).trans ((rangeJoin c74 c75).trans (by decide +kernel))
private def c76:r10 [2] 4 6=12204:=by decide +kernel
private def c77:r10 [2] 10 1=24293:=by decide +kernel
private def c72:q10 [2]=80348:=
  (a10 [2] (by decide)).trans ((rangeJoin (Vp c73) (rangeJoin c76 c77)).trans (by decide +kernel))
private def c80:r10 [4,3] 5 43=35785:=by decide +kernel
private def c81:r10 [4,3] 48 14=2764:=by decide +kernel
private def c79:q10 [4,3]=38549:=
  (a10 [4,3] (by decide)).trans ((rangeJoin c80 c81).trans (by decide +kernel))
private def c82:r10 [3] 5 7=35357:=by decide +kernel
private def c78:q10 [3]=73906:=
  (a10 [3] (by decide)).trans ((rangeJoin (Vp c79) c82).trans (by decide +kernel))
private def c85:r10 [5,4] 6 48=32611:=by decide +kernel
private def c86:r10 [5,4] 54 8=730:=by decide +kernel
private def c84:q10 [5,4]=33341:=
  (a10 [5,4] (by decide)).trans ((rangeJoin c85 c86).trans (by decide +kernel))
private def c87:r10 [4] 6 7=28927:=by decide +kernel
private def c83:q10 [4]=62268:=
  (a10 [4] (by decide)).trans ((rangeJoin (Vp c84) c87).trans (by decide +kernel))
private def c89:r10 [5] 6 3=30319:=by decide +kernel
private def c90:r10 [5] 9 5=21897:=by decide +kernel
private def c88:q10 [5]=52216:=
  (a10 [5] (by decide)).trans ((rangeJoin c89 c90).trans (by decide +kernel))
private def c92:r10 [6] 7 7=30549:=by decide +kernel
private def c93:r10 [6] 14 1=11211:=by decide +kernel
private def c91:q10 [6]=41760:=
  (a10 [6] (by decide)).trans ((rangeJoin c92 c93).trans (by decide +kernel))
private def c95:r10 [7] 8 9=14751:=by decide +kernel
private def c96:r10 [7] 17 14=12:=by decide +kernel
private def c97:r10 [7] 31 30=28:=by decide +kernel
private def c94:q10 [7]=14791:=
  (a10 [7] (by decide)).trans ((rangeJoin c95 (rangeJoin c96 c97)).trans (by decide +kernel))
private def c98:r10 [] 8 2=3066:=by decide +kernel
private def c99:r10 [] 10 1=6533:=by decide +kernel
private def c100:r10 [] 11 1=5796:=by decide +kernel
private def c101:r10 [] 12 1=5004:=by decide +kernel
private def c102:r10 [] 13 1=4324:=by decide +kernel
private def c103:r10 [] 14 1=3176:=by decide +kernel
private def c104:r10 [] 15 3=0:=by decide +kernel
private def c105:r10 [] 18 3=2411:=by decide +kernel
private def c106:r10 [] 21 8=2691:=by decide +kernel
private def c107:r10 [] 29 31=1650:=by decide +kernel
theorem count10:q10 []=583948:=
  (a10 [] (by decide)).trans ((rangeJoin (Vp c50) (rangeJoin (Vp c62) (rangeJoin (Vp c72) (rangeJoin (Vp c78) (rangeJoin (Vp c83) (rangeJoin (Vp c88) (rangeJoin (Vp c91) (rangeJoin (Vp c94) (rangeJoin c98 (rangeJoin c99 (rangeJoin c100 (rangeJoin c101 (rangeJoin c102 (rangeJoin c103 (rangeJoin c104 (rangeJoin c105 (rangeJoin c106 c107))))))))))))))))).trans (by decide +kernel))
abbrev q11:=prefixRun (Xb 9 (fun b => Yx 11 9 b table11 trans11 cache11 bottom11 V0))
abbrev r11:=Vh (Xb 9 (fun b => Yx 11 9 b table11 trans11 cache11 bottom11 V0))
private theorem a11 (ps:List ℕ) (hp:ps.length < 4):q11 ps =
    r11 ps (Vk ps) (Vb 9 (Vf ps) ps (81-(4-ps.length))-Vk ps) :=
  Vj 9 (Xb 9 (fun b => Yx 11 9 b table11 trans11 cache11 bottom11 V0)) (by intros; apply Xd) ps hp
private def c110:r11 [1,0] 2 6=41638:=by decide +kernel
private def c111:r11 [1,0] 8 1=12996:=by decide +kernel
private def c112:r11 [1,0] 9 1=13814:=by decide +kernel
private def c113:r11 [1,0] 10 9=17606:=by decide +kernel
private def c114:r11 [1,0] 19 16=4648:=by decide +kernel
private def c115:r11 [1,0] 35 22=6016:=by decide +kernel
private def c116:r11 [1,0] 57 22=1608:=by decide +kernel
private def c109:q11 [1,0]=98326:=
  (a11 [1,0] (by decide)).trans ((rangeJoin c110 (rangeJoin c111 (rangeJoin c112 (rangeJoin c113 (rangeJoin c114 (rangeJoin c115 c116)))))).trans (by decide +kernel))
private def c117:r11 [0] 2 7=44912:=by decide +kernel
private def c119:r11 [9,0] 10 7=14532:=by decide +kernel
private def c120:r11 [9,0] 17 9=13364:=by decide +kernel
private def c121:r11 [9,0] 26 27=8542:=by decide +kernel
private def c122:r11 [9,0] 53 26=2494:=by decide +kernel
private def c118:q11 [9,0]=38932:=
  (a11 [9,0] (by decide)).trans ((rangeJoin c119 (rangeJoin c120 (rangeJoin c121 c122))).trans (by decide +kernel))
private def c108:q11 [0]=182170:=
  (a11 [0] (by decide)).trans ((rangeJoin (Vp c109) (rangeJoin c117 (Vp c118))).trans (by decide +kernel))
private def c125:r11 [2,1] 3 7=14734:=by decide +kernel
private def c126:r11 [2,1] 10 6=25142:=by decide +kernel
private def c127:r11 [2,1] 16 29=10896:=by decide +kernel
private def c128:r11 [2,1] 45 34=7960:=by decide +kernel
private def c124:q11 [2,1]=58732:=
  (a11 [2,1] (by decide)).trans ((rangeJoin c125 (rangeJoin c126 (rangeJoin c127 c128))).trans (by decide +kernel))
private def c129:r11 [1] 3 7=39066:=by decide +kernel
private def c131:r11 [10,1] 11 8=30588:=by decide +kernel
private def c132:r11 [10,1] 19 20=27384:=by decide +kernel
private def c133:r11 [10,1] 39 38=21900:=by decide +kernel
private def c134:r11 [10,1] 77 2=64:=by decide +kernel
private def c130:q11 [10,1]=79936:=
  (a11 [10,1] (by decide)).trans ((rangeJoin c131 (rangeJoin c132 (rangeJoin c133 c134))).trans (by decide +kernel))
private def c123:q11 [1]=177734:=
  (a11 [1] (by decide)).trans ((rangeJoin (Vp c124) (rangeJoin c129 (Vp c130))).trans (by decide +kernel))
private def c137:r11 [3,2] 4 32=57297:=by decide +kernel
private def c138:r11 [3,2] 36 43=14938:=by decide +kernel
private def c136:q11 [3,2]=72235:=
  (a11 [3,2] (by decide)).trans ((rangeJoin c137 c138).trans (by decide +kernel))
private def c139:r11 [2] 4 7=20772:=by decide +kernel
private def c141:r11 [11,2] 12 44=34790:=by decide +kernel
private def c142:r11 [11,2] 56 23=4098:=by decide +kernel
private def c140:q11 [11,2]=38888:=
  (a11 [11,2] (by decide)).trans ((rangeJoin c141 c142).trans (by decide +kernel))
private def c135:q11 [2]=131895:=
  (a11 [2] (by decide)).trans ((rangeJoin (Vp c136) (rangeJoin c139 (Vp c140))).trans (by decide +kernel))
private def c145:r11 [4,3] 5 35=53063:=by decide +kernel
private def c146:r11 [4,3] 40 39=11880:=by decide +kernel
private def c144:q11 [4,3]=64943:=
  (a11 [4,3] (by decide)).trans ((rangeJoin c145 c146).trans (by decide +kernel))
private def c147:r11 [3] 5 7=25694:=by decide +kernel
private def c149:r11 [12,3] 13 50=31415:=by decide +kernel
private def c150:r11 [12,3] 63 16=3144:=by decide +kernel
private def c148:q11 [12,3]=34559:=
  (a11 [12,3] (by decide)).trans ((rangeJoin c149 c150).trans (by decide +kernel))
private def c143:q11 [3]=125196:=
  (a11 [3] (by decide)).trans ((rangeJoin (Vp c144) (rangeJoin c147 (Vp c148))).trans (by decide +kernel))
private def c153:r11 [5,4] 6 39=46693:=by decide +kernel
private def c154:r11 [5,4] 45 34=11058:=by decide +kernel
private def c152:q11 [5,4]=57751:=
  (a11 [5,4] (by decide)).trans ((rangeJoin c153 c154).trans (by decide +kernel))
private def c155:r11 [4] 6 7=21494:=by decide +kernel
private def c157:r11 [13,4] 14 56=29461:=by decide +kernel
private def c158:r11 [13,4] 70 9=602:=by decide +kernel
private def c156:q11 [13,4]=30063:=
  (a11 [13,4] (by decide)).trans ((rangeJoin c157 c158).trans (by decide +kernel))
private def c151:q11 [4]=109308:=
  (a11 [4] (by decide)).trans ((rangeJoin (Vp c152) (rangeJoin c155 (Vp c156))).trans (by decide +kernel))
private def c161:r11 [6,5] 7 46=43463:=by decide +kernel
private def c162:r11 [6,5] 53 26=7466:=by decide +kernel
private def c160:q11 [6,5]=50929:=
  (a11 [6,5] (by decide)).trans ((rangeJoin c161 c162).trans (by decide +kernel))
private def c163:r11 [5] 7 7=17370:=by decide +kernel
private def c164:r11 [5] 14 1=25583:=by decide +kernel
private def c159:q11 [5]=93882:=
  (a11 [5] (by decide)).trans ((rangeJoin (Vp c160) (rangeJoin c163 c164)).trans (by decide +kernel))
private def c167:r11 [7,6] 8 55=41531:=by decide +kernel
private def c168:r11 [7,6] 63 16=3710:=by decide +kernel
private def c166:q11 [7,6]=45241:=
  (a11 [7,6] (by decide)).trans ((rangeJoin c167 c168).trans (by decide +kernel))
private def c169:r11 [6] 8 7=13994:=by decide +kernel
private def c170:r11 [6] 15 1=21315:=by decide +kernel
private def c165:q11 [6]=80550:=
  (a11 [6] (by decide)).trans ((rangeJoin (Vp c166) (rangeJoin c169 c170)).trans (by decide +kernel))
private def c172:r11 [7] 8 2=35253:=by decide +kernel
private def c173:r11 [7] 10 7=30591:=by decide +kernel
private def c171:q11 [7]=65844:=
  (a11 [7] (by decide)).trans ((rangeJoin c172 c173).trans (by decide +kernel))
private def c175:r11 [8] 9 8=12266:=by decide +kernel
private def c176:r11 [8] 17 5=11141:=by decide +kernel
private def c177:r11 [8] 22 9=8:=by decide +kernel
private def c178:r11 [8] 31 13=12:=by decide +kernel
private def c179:r11 [8] 44 34=28:=by decide +kernel
private def c174:q11 [8]=23455:=
  (a11 [8] (by decide)).trans ((rangeJoin c175 (rangeJoin c176 (rangeJoin c177 (rangeJoin c178 c179)))).trans (by decide +kernel))
private def c180:r11 [] 9 1=0:=by decide +kernel
private def c182:r11 [10] 11 8=4738:=by decide +kernel
private def c183:r11 [10] 19 1=0:=by decide +kernel
private def c181:q11 [10]=4738:=
  (a11 [10] (by decide)).trans ((rangeJoin c182 c183).trans (by decide +kernel))
private def c185:r11 [11] 12 8=11112:=by decide +kernel
private def c186:r11 [11] 20 1=0:=by decide +kernel
private def c184:q11 [11]=11112:=
  (a11 [11] (by decide)).trans ((rangeJoin c185 c186).trans (by decide +kernel))
private def c188:r11 [12] 13 8=10142:=by decide +kernel
private def c189:r11 [12] 21 1=0:=by decide +kernel
private def c187:q11 [12]=10142:=
  (a11 [12] (by decide)).trans ((rangeJoin c188 c189).trans (by decide +kernel))
private def c191:r11 [13] 14 8=9040:=by decide +kernel
private def c192:r11 [13] 22 1=0:=by decide +kernel
private def c190:q11 [13]=9040:=
  (a11 [13] (by decide)).trans ((rangeJoin c191 c192).trans (by decide +kernel))
private def c194:r11 [14] 15 8=7996:=by decide +kernel
private def c195:r11 [14] 23 1=0:=by decide +kernel
private def c193:q11 [14]=7996:=
  (a11 [14] (by decide)).trans ((rangeJoin c194 c195).trans (by decide +kernel))
private def c196:r11 [] 15 1=7092:=by decide +kernel
private def c197:r11 [] 16 1=5330:=by decide +kernel
private def c199:r11 [17] 18 17=0:=by decide +kernel
private def c200:r11 [17] 35 43=0:=by decide +kernel
private def c198:q11 [17]=0:=
  (a11 [17] (by decide)).trans ((rangeJoin c199 c200).trans (by decide +kernel))
private def c201:r11 [] 18 3=759:=by decide +kernel
private def c202:r11 [] 21 1=1508:=by decide +kernel
private def c203:r11 [] 22 1=1474:=by decide +kernel
private def c204:r11 [] 23 2=2656:=by decide +kernel
private def c205:r11 [] 25 1=1124:=by decide +kernel
private def c206:r11 [] 26 4=494:=by decide +kernel
private def c207:r11 [] 30 3=2411:=by decide +kernel
private def c208:r11 [] 33 9=2691:=by decide +kernel
private def c209:r11 [] 42 35=1650:=by decide +kernel
theorem count11:q11 []=1060251:=
  (a11 [] (by decide)).trans ((rangeJoin (Vp c108) (rangeJoin (Vp c123) (rangeJoin (Vp c135) (rangeJoin (Vp c143) (rangeJoin (Vp c151) (rangeJoin (Vp c159) (rangeJoin (Vp c165) (rangeJoin (Vp c171) (rangeJoin (Vp c174) (rangeJoin c180 (rangeJoin (Vp c181) (rangeJoin (Vp c184) (rangeJoin (Vp c187) (rangeJoin (Vp c190) (rangeJoin (Vp c193) (rangeJoin c196 (rangeJoin c197 (rangeJoin (Vp c198) (rangeJoin c201 (rangeJoin c202 (rangeJoin c203 (rangeJoin c204 (rangeJoin c205 (rangeJoin c206 (rangeJoin c207 (rangeJoin c208 c209)))))))))))))))))))))))))).trans (by decide +kernel))
abbrev q12:=prefixRun (Xb 10 (fun b => Yx 12 10 b table12 trans12 cache12 bottom12 V2))
abbrev r12:=Vh (Xb 10 (fun b => Yx 12 10 b table12 trans12 cache12 bottom12 V2))
private theorem a12 (ps:List ℕ) (hp:ps.length < 4):q12 ps =
    r12 ps (Vk ps) (Vb 10 (Vf ps) ps (100-(4-ps.length))-Vk ps) :=
  Vj 10 (Xb 10 (fun b => Yx 12 10 b table12 trans12 cache12 bottom12 V2)) (by intros; apply Xd) ps hp
private def c212:r12 [1,0] 2 7=64270:=by decide +kernel
private def c213:r12 [1,0] 9 1=18342:=by decide +kernel
private def c215:r12 [10,1,0] 11 68=19070:=by decide +kernel
private def c216:r12 [10,1,0] 79 20=588:=by decide +kernel
private def c214:q12 [10,1,0]=19658:=
  (a12 [10,1,0] (by decide)).trans ((rangeJoin c215 c216).trans (by decide +kernel))
private def c217:r12 [1,0] 11 8=21730:=by decide +kernel
private def c218:r12 [1,0] 19 10=5802:=by decide +kernel
private def c219:r12 [1,0] 29 10=4362:=by decide +kernel
private def c220:r12 [1,0] 39 10=3900:=by decide +kernel
private def c221:r12 [1,0] 49 18=5140:=by decide +kernel
private def c222:r12 [1,0] 67 31=3648:=by decide +kernel
private def c211:q12 [1,0]=146852:=
  (a12 [1,0] (by decide)).trans ((rangeJoin c212 (rangeJoin c213 (rangeJoin (Vp c214) (rangeJoin c217 (rangeJoin c218 (rangeJoin c219 (rangeJoin c220 (rangeJoin c221 c222)))))))).trans (by decide +kernel))
private def c223:r12 [0] 2 7=47600:=by decide +kernel
private def c224:r12 [0] 9 1=20914:=by decide +kernel
private def c226:r12 [10,0] 11 2=9988:=by decide +kernel
private def c227:r12 [10,0] 13 7=24460:=by decide +kernel
private def c228:r12 [10,0] 20 12=9404:=by decide +kernel
private def c229:r12 [10,0] 32 19=7900:=by decide +kernel
private def c230:r12 [10,0] 51 47=6756:=by decide +kernel
private def c225:q12 [10,0]=58508:=
  (a12 [10,0] (by decide)).trans ((rangeJoin c226 (rangeJoin c227 (rangeJoin c228 (rangeJoin c229 c230)))).trans (by decide +kernel))
private def c210:q12 [0]=273874:=
  (a12 [0] (by decide)).trans ((rangeJoin (Vp c211) (rangeJoin c223 (rangeJoin c224 (Vp c225)))).trans (by decide +kernel))
private def c233:r12 [2,1] 3 8=21656:=by decide +kernel
private def c234:r12 [2,1] 11 1=29568:=by decide +kernel
private def c235:r12 [2,1] 12 17=12948:=by decide +kernel
private def c236:r12 [2,1] 29 24=10830:=by decide +kernel
private def c237:r12 [2,1] 53 38=9724:=by decide +kernel
private def c238:r12 [2,1] 91 7=430:=by decide +kernel
private def c232:q12 [2,1]=85156:=
  (a12 [2,1] (by decide)).trans ((rangeJoin c233 (rangeJoin c234 (rangeJoin c235 (rangeJoin c236 (rangeJoin c237 c238))))).trans (by decide +kernel))
private def c239:r12 [1] 3 8=61274:=by decide +kernel
private def c241:r12 [11,1] 12 6=34642:=by decide +kernel
private def c242:r12 [11,1] 18 11=29438:=by decide +kernel
private def c243:r12 [11,1] 29 22=27498:=by decide +kernel
private def c244:r12 [11,1] 51 28=22658:=by decide +kernel
private def c245:r12 [11,1] 79 19=7802:=by decide +kernel
private def c240:q12 [11,1]=122038:=
  (a12 [11,1] (by decide)).trans ((rangeJoin c241 (rangeJoin c242 (rangeJoin c243 (rangeJoin c244 c245)))).trans (by decide +kernel))
private def c231:q12 [1]=268468:=
  (a12 [1] (by decide)).trans ((rangeJoin (Vp c232) (rangeJoin c239 (Vp c240))).trans (by decide +kernel))
private def c248:r12 [3,2] 4 24=81309:=by decide +kernel
private def c249:r12 [3,2] 28 41=20092:=by decide +kernel
private def c250:r12 [3,2] 69 29=9548:=by decide +kernel
private def c247:q12 [3,2]=110949:=
  (a12 [3,2] (by decide)).trans ((rangeJoin c248 (rangeJoin c249 c250)).trans (by decide +kernel))
private def c251:r12 [2] 4 8=32688:=by decide +kernel
private def c253:r12 [12,2] 13 30=39443:=by decide +kernel
private def c254:r12 [12,2] 43 55=18814:=by decide +kernel
private def c252:q12 [12,2]=58257:=
  (a12 [12,2] (by decide)).trans ((rangeJoin c253 c254).trans (by decide +kernel))
private def c246:q12 [2]=201894:=
  (a12 [2] (by decide)).trans ((rangeJoin (Vp c247) (rangeJoin c251 (Vp c252))).trans (by decide +kernel))
private def c257:r12 [4,3] 5 25=74060:=by decide +kernel
private def c258:r12 [4,3] 30 41=20059:=by decide +kernel
private def c259:r12 [4,3] 71 27=7228:=by decide +kernel
private def c256:q12 [4,3]=101347:=
  (a12 [4,3] (by decide)).trans ((rangeJoin c257 (rangeJoin c258 c259)).trans (by decide +kernel))
private def c260:r12 [3] 5 8=41782:=by decide +kernel
private def c262:r12 [13,3] 14 35=34915:=by decide +kernel
private def c263:r12 [13,3] 49 49=17872:=by decide +kernel
private def c261:q12 [13,3]=52787:=
  (a12 [13,3] (by decide)).trans ((rangeJoin c262 c263).trans (by decide +kernel))
private def c255:q12 [3]=195916:=
  (a12 [3] (by decide)).trans ((rangeJoin (Vp c256) (rangeJoin c260 (Vp c261))).trans (by decide +kernel))
private def c266:r12 [5,4] 6 27=68344:=by decide +kernel
private def c267:r12 [5,4] 33 47=18747:=by decide +kernel
private def c268:r12 [5,4] 80 18=4796:=by decide +kernel
private def c265:q12 [5,4]=91887:=
  (a12 [5,4] (by decide)).trans ((rangeJoin c266 (rangeJoin c267 c268)).trans (by decide +kernel))
private def c269:r12 [4] 6 8=36158:=by decide +kernel
private def c271:r12 [14,4] 15 37=32869:=by decide +kernel
private def c272:r12 [14,4] 52 46=14232:=by decide +kernel
private def c270:q12 [14,4]=47101:=
  (a12 [14,4] (by decide)).trans ((rangeJoin c271 c272).trans (by decide +kernel))
private def c264:q12 [4]=175146:=
  (a12 [4] (by decide)).trans ((rangeJoin (Vp c265) (rangeJoin c269 (Vp c270))).trans (by decide +kernel))
private def c275:r12 [6,5] 7 29=62232:=by decide +kernel
private def c276:r12 [6,5] 36 57=20399:=by decide +kernel
private def c277:r12 [6,5] 93 5=242:=by decide +kernel
private def c274:q12 [6,5]=82873:=
  (a12 [6,5] (by decide)).trans ((rangeJoin c275 (rangeJoin c276 c277)).trans (by decide +kernel))
private def c278:r12 [5] 7 8=30650:=by decide +kernel
private def c280:r12 [15,5] 16 43=28285:=by decide +kernel
private def c281:r12 [15,5] 59 39=13148:=by decide +kernel
private def c279:q12 [15,5]=41433:=
  (a12 [15,5] (by decide)).trans ((rangeJoin c280 c281).trans (by decide +kernel))
private def c273:q12 [5]=154956:=
  (a12 [5] (by decide)).trans ((rangeJoin (Vp c274) (rangeJoin c278 (Vp c279))).trans (by decide +kernel))
private def c284:r12 [7,6] 8 31=56504:=by decide +kernel
private def c285:r12 [7,6] 39 59=17419:=by decide +kernel
private def c283:q12 [7,6]=73923:=
  (a12 [7,6] (by decide)).trans ((rangeJoin c284 c285).trans (by decide +kernel))
private def c286:r12 [6] 8 8=25408:=by decide +kernel
private def c288:r12 [16,6] 17 46=26271:=by decide +kernel
private def c289:r12 [16,6] 63 35=9494:=by decide +kernel
private def c287:q12 [16,6]=35765:=
  (a12 [16,6] (by decide)).trans ((rangeJoin c288 c289).trans (by decide +kernel))
private def c282:q12 [6]=135096:=
  (a12 [6] (by decide)).trans ((rangeJoin (Vp c283) (rangeJoin c286 (Vp c287))).trans (by decide +kernel))
private def c292:r12 [8,7] 9 38=53682:=by decide +kernel
private def c293:r12 [8,7] 47 51=12865:=by decide +kernel
private def c291:q12 [8,7]=66547:=
  (a12 [8,7] (by decide)).trans ((rangeJoin c292 c293).trans (by decide +kernel))
private def c294:r12 [7] 9 8=20922:=by decide +kernel
private def c296:r12 [17,7] 18 51=23740:=by decide +kernel
private def c297:r12 [17,7] 69 29=6645:=by decide +kernel
private def c295:q12 [17,7]=30385:=
  (a12 [17,7] (by decide)).trans ((rangeJoin c296 c297).trans (by decide +kernel))
private def c290:q12 [7]=117854:=
  (a12 [7] (by decide)).trans ((rangeJoin (Vp c291) (rangeJoin c294 (Vp c295))).trans (by decide +kernel))
private def c300:r12 [9,8] 10 49=44366:=by decide +kernel
private def c301:r12 [9,8] 59 39=8137:=by decide +kernel
private def c299:q12 [9,8]=52503:=
  (a12 [9,8] (by decide)).trans ((rangeJoin c300 c301).trans (by decide +kernel))
private def c302:r12 [8] 10 8=19938:=by decide +kernel
private def c304:r12 [18,8] 19 62=23131:=by decide +kernel
private def c305:r12 [18,8] 81 17=2344:=by decide +kernel
private def c303:q12 [18,8]=25475:=
  (a12 [18,8] (by decide)).trans ((rangeJoin c304 c305).trans (by decide +kernel))
private def c298:q12 [8]=97916:=
  (a12 [8] (by decide)).trans ((rangeJoin (Vp c299) (rangeJoin c302 (Vp c303))).trans (by decide +kernel))
private def c307:r12 [9] 10 7=10052:=by decide +kernel
private def c308:r12 [9] 17 2=8234:=by decide +kernel
private def c309:r12 [9] 19 2=16629:=by decide +kernel
private def c310:r12 [9] 21 7=0:=by decide +kernel
private def c311:r12 [9] 28 5=8:=by decide +kernel
private def c312:r12 [9] 33 8=8:=by decide +kernel
private def c313:r12 [9] 41 10=8:=by decide +kernel
private def c314:r12 [9] 51 14=8:=by decide +kernel
private def c315:r12 [9] 65 32=24:=by decide +kernel
private def c306:q12 [9]=34971:=
  (a12 [9] (by decide)).trans ((rangeJoin c307 (rangeJoin c308 (rangeJoin c309 (rangeJoin c310 (rangeJoin c311 (rangeJoin c312 (rangeJoin c313 (rangeJoin c314 c315)))))))).trans (by decide +kernel))
private def c316:r12 [] 10 1=0:=by decide +kernel
private def c319:r12 [12,11] 13 61=3452:=by decide +kernel
private def c320:r12 [12,11] 74 24=0:=by decide +kernel
private def c318:q12 [12,11]=3452:=
  (a12 [12,11] (by decide)).trans ((rangeJoin c319 c320).trans (by decide +kernel))
private def c321:r12 [11] 13 8=3448:=by decide +kernel
private def c322:r12 [11] 21 1=0:=by decide +kernel
private def c317:q12 [11]=6900:=
  (a12 [11] (by decide)).trans ((rangeJoin (Vp c318) (rangeJoin c321 c322)).trans (by decide +kernel))
private def c325:r12 [13,12] 14 57=14521:=by decide +kernel
private def c326:r12 [13,12] 71 27=1940:=by decide +kernel
private def c324:q12 [13,12]=16461:=
  (a12 [13,12] (by decide)).trans ((rangeJoin c325 c326).trans (by decide +kernel))
private def c327:r12 [12] 14 9=952:=by decide +kernel
private def c323:q12 [12]=17413:=
  (a12 [12] (by decide)).trans ((rangeJoin (Vp c324) c327).trans (by decide +kernel))
private def c330:r12 [14,13] 15 64=14346:=by decide +kernel
private def c331:r12 [14,13] 79 19=924:=by decide +kernel
private def c329:q12 [14,13]=15270:=
  (a12 [14,13] (by decide)).trans ((rangeJoin c330 c331).trans (by decide +kernel))
private def c332:r12 [13] 15 9=906:=by decide +kernel
private def c328:q12 [13]=16176:=
  (a12 [13] (by decide)).trans ((rangeJoin (Vp c329) c332).trans (by decide +kernel))
private def c335:r12 [15,14] 16 73=13952:=by decide +kernel
private def c336:r12 [15,14] 89 9=112:=by decide +kernel
private def c334:q12 [15,14]=14064:=
  (a12 [15,14] (by decide)).trans ((rangeJoin c335 c336).trans (by decide +kernel))
private def c337:r12 [14] 16 9=684:=by decide +kernel
private def c333:q12 [14]=14748:=
  (a12 [14] (by decide)).trans ((rangeJoin (Vp c334) c337).trans (by decide +kernel))
private def c339:r12 [15] 16 2=13080:=by decide +kernel
private def c340:r12 [15] 18 8=256:=by decide +kernel
private def c338:q12 [15]=13336:=
  (a12 [15] (by decide)).trans ((rangeJoin c339 c340).trans (by decide +kernel))
private def c342:r12 [16] 17 5=11988:=by decide +kernel
private def c343:r12 [16] 22 5=0:=by decide +kernel
private def c341:q12 [16]=11988:=
  (a12 [16] (by decide)).trans ((rangeJoin c342 c343).trans (by decide +kernel))
private def c345:r12 [17] 18 9=10828:=by decide +kernel
private def c346:r12 [17] 27 1=0:=by decide +kernel
private def c344:q12 [17]=10828:=
  (a12 [17] (by decide)).trans ((rangeJoin c345 c346).trans (by decide +kernel))
private def c348:r12 [18] 19 9=8268:=by decide +kernel
private def c349:r12 [18] 28 1=0:=by decide +kernel
private def c347:q12 [18]=8268:=
  (a12 [18] (by decide)).trans ((rangeJoin c348 c349).trans (by decide +kernel))
private def c351:r12 [19] 20 9=0:=by decide +kernel
private def c352:r12 [19] 29 10=0:=by decide +kernel
private def c353:r12 [19] 39 15=0:=by decide +kernel
private def c354:r12 [19] 54 43=0:=by decide +kernel
private def c350:q12 [19]=0:=
  (a12 [19] (by decide)).trans ((rangeJoin c351 (rangeJoin c352 (rangeJoin c353 c354))).trans (by decide +kernel))
private def c355:r12 [] 20 3=1055:=by decide +kernel
private def c356:r12 [] 23 1=2128:=by decide +kernel
private def c357:r12 [] 24 1=2122:=by decide +kernel
private def c358:r12 [] 25 1=2016:=by decide +kernel
private def c359:r12 [] 26 1=1920:=by decide +kernel
private def c360:r12 [] 27 1=1838:=by decide +kernel
private def c361:r12 [] 28 1=1628:=by decide +kernel
private def c363:r12 [29] 30 19=722:=by decide +kernel
private def c364:r12 [29] 49 48=0:=by decide +kernel
private def c362:q12 [29]=722:=
  (a12 [29] (by decide)).trans ((rangeJoin c363 c364).trans (by decide +kernel))
private def c365:r12 [] 30 4=759:=by decide +kernel
private def c366:r12 [] 34 1=1508:=by decide +kernel
private def c367:r12 [] 35 1=1474:=by decide +kernel
private def c368:r12 [] 36 2=2656:=by decide +kernel
private def c369:r12 [] 38 1=1124:=by decide +kernel
private def c370:r12 [] 39 5=494:=by decide +kernel
private def c371:r12 [] 44 3=2411:=by decide +kernel
private def c372:r12 [] 47 10=2691:=by decide +kernel
private def c373:r12 [] 57 39=1650:=by decide +kernel
theorem count12:q12 []=1783944:=
  (a12 [] (by decide)).trans ((rangeJoin (Vp c210) (rangeJoin (Vp c231) (rangeJoin (Vp c246) (rangeJoin (Vp c255) (rangeJoin (Vp c264) (rangeJoin (Vp c273) (rangeJoin (Vp c282) (rangeJoin (Vp c290) (rangeJoin (Vp c298) (rangeJoin (Vp c306) (rangeJoin c316 (rangeJoin (Vp c317) (rangeJoin (Vp c323) (rangeJoin (Vp c328) (rangeJoin (Vp c333) (rangeJoin (Vp c338) (rangeJoin (Vp c341) (rangeJoin (Vp c344) (rangeJoin (Vp c347) (rangeJoin (Vp c350) (rangeJoin c355 (rangeJoin c356 (rangeJoin c357 (rangeJoin c358 (rangeJoin c359 (rangeJoin c360 (rangeJoin c361 (rangeJoin (Vp c362) (rangeJoin c365 (rangeJoin c366 (rangeJoin c367 (rangeJoin c368 (rangeJoin c369 (rangeJoin c370 (rangeJoin c371 (rangeJoin c372 c373)))))))))))))))))))))))))))))))))))).trans (by decide +kernel))
end A146126Cert
namespace A146126Cert
private theorem source_count7:OMA.S_oeis_a146126.a 7=43201:=by
  have h:=A146126.source_tieMinFastOrbit 3 (by decide) (by decide)
    table7 data7 trans7 cache7 bottom7 tieCache7 table7_eq data7_eq rfl rfl ZC V4
  exact h.trans count7
private theorem source_count8:OMA.S_oeis_a146126.a 8=125064:=by
  have h:=A146126.source_tieMinFastOrbit 4 (by decide) (by decide)
    table8 data8 trans8 cache8 bottom8 tieCache8 table8_eq data8_eq rfl rfl ZD V5
  exact h.trans count8
private theorem source_count9:OMA.S_oeis_a146126.a 9=290427:=by
  have h:=A146126.source_tieMinFastOrbit 5 (by decide) (by decide)
    table9 data9 trans9 cache9 bottom9 tieCache9 table9_eq data9_eq rfl rfl ZE V6
  exact h.trans count9
private theorem source_count10:OMA.S_oeis_a146126.a 10=583948:=by
  have h:=A146126.source_tieMinFastOrbit 6 (by decide) (by decide)
    table10 data10 trans10 cache10 bottom10 VY VU data10_eq rfl rfl Zz VZ
  exact h.trans count10
private theorem source_count11:OMA.S_oeis_a146126.a 11=1060251:=by
  have h:=A146126.source_tieMinFastOrbit 7 (by decide) (by decide)
    table11 data11 trans11 cache11 bottom11 V0 VV data11_eq rfl rfl ZA V1
  exact h.trans count11
private theorem source_count12:OMA.S_oeis_a146126.a 12=1783944:=by
  have h:=A146126.source_tieMinFastOrbit 8 (by decide) (by decide)
    table12 data12 trans12 cache12 bottom12 V2 VW data12_eq rfl rfl ZB V3
  exact h.trans count12
end A146126Cert
theorem OMA.solution:OMA.R_oeis_a146126_R1.H1:=by
  intro n hlo hhi
  interval_cases n
  · exact A146126Cert.source_count7
  · exact A146126Cert.source_count8
  · exact A146126Cert.source_count9
  · exact A146126Cert.source_count10
  · exact A146126Cert.source_count11
  · exact A146126Cert.source_count12
