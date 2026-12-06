import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @joshuaburkhart
-- H2 := ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 → (∀ v, C.degree v ≤ 7) → (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) → (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) → (∀ i j : Fin 19, 8 ≤ i.val → i.val < 12 → 8 ≤ j.val → j.val < 12 → ¬ C.Adj i j) → (∀ i j : Fin 19, 12 ≤ i.val → i.val < 15 → 12 ≤ j.val → j.val < 15 → ¬ C.Adj i j) → (∀ S T : Finset (Fin 19), S.card = 8 → T.card = 5 → Disjoint S T → C.IsIndepSet (S : Set (Fin 19)) → ¬ C.IsIndepSet (T : Set (Fin 19))) → ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-! A finite covering argument. A labelled part of a triangle-free graph on 19 vertices is extended
by one vertex with neighbourhood S; inside S all old edges must be absent. For every template and
every S a checked instruction either embeds the 10-vertex graph into the complement, or exhibits
9 pairwise non-adjacent vertices (excluded by hypothesis), or an independent 6-set together with a disjoint independent 5-set (excluded by hypothesis:
an instruction of this kind lists the eleven labels) or maps all remaining edges into a
template with one more label. A relabelling of a template that keeps its edges carries covered
neighbourhoods to covered neighbourhoods, so each template lists generators of such relabellings and
only one neighbourhood per orbit needs an instruction. The covering framework follows the merged proof
of `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H2`, widened for hosts on up to 23
vertices (18-bit rows, 5-bit labels in exchanges). The search starts from the
15 labels the hypotheses describe (8, 4 and 3, each independent). -/
namespace OMA.TriangleCover
open SimpleGraph

private def allI (k : Nat) (p : Fin k → Bool) := (List.finRange k).all p

private theorem takeI {k : Nat} {p : Fin k → Bool} (h : allI k p=true) (i : Fin k) :
    p i=true := List.all_eq_true.mp h i (List.mem_finRange i)

private def bit (graph i j : Nat) : Bool := graph.testBit (18*i+j)

private def expanded (k graph lo hi i j : Nat) : Bool :=
  if i=k then if j=k then false else hi.testBit j
  else if j=k then hi.testBit i
  else bit graph i j && !(lo.testBit i && lo.testBit j)

-- Labels take four bits in an instruction word while they fit, five at the last level.
private def dw (k : Nat) : Nat := if k<16 then 4 else 5

private def digit (k word i : Nat) : Fin (k+1) :=
  Fin.ofNat (k+1) ((word >>> (dw k*i)) % 2^(dw k))

private def distinct {k h : Nat} (d : Fin k → Fin h) :=
  allI k fun i => allI k fun j => decide (i=j) || decide (d i ≠ d j)

private theorem inj {k h : Nat} {d : Fin k → Fin h} (ok : distinct d=true) :
    Function.Injective d := by
  intro i j eq
  have test := takeI (takeI ok i) j
  simpa [eq] using test

private def Found {N : Nat} (n pattern : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ g : Fin n ↪ Fin N, ∀ i j, i<j → pattern.testBit (i.val*n+j.val)=false →
    ¬ C.Adj (g i) (g j)

-- Either the graph embeds in the complement, or an excluded configuration appears: q%32 pairwise
-- non-adjacent vertices, or the graph q/1024 on q/32%32 vertices (here: an independent 6-set and a
-- disjoint independent 5-set; edges are allowed only between the two).
private def Done {N : Nat} (n pattern q : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  Found n pattern C ∨ Found (q%32) 0 C ∨ Found (q/32%32) (q/1024) C

private def Good (N n pattern q k host : Nat) : Prop :=
  ∀ C : SimpleGraph (Fin N), C.CliqueFree 3 →
  ∀ l : Fin k ↪ Fin N, (∀ i j, C.Adj (l i) (l j) → bit host i.val j.val=true) →
    Done n pattern q C

private def closes (n pattern k host lo hi word : Nat) : Bool :=
  let d (i : Fin n) := digit k word i.val
  distinct d && allI n fun i => allI n fun j =>
    !decide (i<j) || pattern.testBit (i.val*n+j.val) ||
      !expanded k host lo hi (d i).val (d j).val

private theorem closes_sound {N n pattern k host lo hi word : Nat}
    (pass : closes n pattern k host lo hi word=true)
    (C : SimpleGraph (Fin N)) (l : Fin (k+1) ↪ Fin N)
    (cover : ∀ i j, C.Adj (l i) (l j) → expanded k host lo hi i.val j.val=true) :
    Found n pattern C := by
  obtain ⟨perm,check⟩ := Bool.and_eq_true_iff.mp pass
  let d : Fin n ↪ Fin (k+1) := ⟨fun i => digit k word i.val, inj perm⟩
  refine ⟨d.trans l,?_⟩
  intro i j lt missing edge
  have xy := cover (d i) (d j) edge
  have tst := takeI (takeI check i) j
  change expanded k host lo hi (d i).val (d j).val = true at xy
  change ((!decide (i<j) || pattern.testBit (i.val*n+j.val)) ||
    !expanded k host lo hi (d i).val (d j).val)=true at tst
  simp [lt,missing,xy] at tst

private def moves (k host lo hi word : Nat) (targets : List Nat) : Bool :=
  let d (i : Fin (k+1)) := digit k word i.val
  match targets[word >>> (dw k*(k+1))]? with
  | none => false
  | some next => distinct d && allI (k+1) fun i => allI (k+1) fun j =>
      !expanded k host lo hi i.val j.val || bit next (d i).val (d j).val

private def instruction (n pattern q k host lo hi w : Nat) (targets : List Nat) : Bool :=
  if w.testBit 0 then
    if w.testBit 1 then
      if w.testBit 2 then closes (q/32%32) (q/1024) k host lo hi (w >>> 3)
      else closes (q%32) 0 k host lo hi (w >>> 3)
    else closes n pattern k host lo hi (w >>> 2)
  else moves k host lo hi (w >>> 1) targets

private theorem instruction_sound {N n pattern q k host lo hi w : Nat} {targets : List Nat}
    (rest : ∀ h∈targets, Good N n pattern q (k+1) h)
    (pass : instruction n pattern q k host lo hi w targets=true)
    (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (l : Fin (k+1) ↪ Fin N)
    (cover : ∀ i j, C.Adj (l i) (l j) → expanded k host lo hi i.val j.val=true) :
    Done n pattern q C := by
  unfold instruction at pass
  split at pass
  · split at pass
    · split at pass
      · exact Or.inr (Or.inr (closes_sound pass C l cover))
      · exact Or.inr (Or.inl (closes_sound pass C l cover))
    · exact Or.inl (closes_sound pass C l cover)
  · unfold moves at pass
    dsimp only at pass
    split at pass
    · contradiction
    · rename_i h idx
      obtain ⟨perm,check⟩ := Bool.and_eq_true_iff.mp pass
      let d (i : Fin (k+1)) := digit k (w >>> 1) i.val
      let p : Fin (k+1) ≃ Fin (k+1) := Equiv.ofBijective d
        ⟨inj perm,Finite.surjective_of_injective (inj perm)⟩
      apply rest h (List.mem_of_getElem? idx) C ht (p.symm.toEmbedding.trans l)
      intro a b adj
      have xy := cover (p.symm a) (p.symm b) adj
      have tst := takeI (takeI check (p.symm a)) (p.symm b)
      change (!expanded k host lo hi (p.symm a).val (p.symm b).val ||
        bit h (p (p.symm a)).val (p (p.symm b)).val)=true at tst
      simpa [xy] using tst

private def Fits (k s lo hi : Nat) : Prop := ∀ i : Fin k,
  (lo.testBit i.val=true → s.testBit i.val=true) ∧
  (s.testBit i.val=true → hi.testBit i.val=true)

-- The s-th bit records whether the membership choices in s fit the box.
-- Doubling the truth table allows either value of the next membership bit.
private def cube (lo hi : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let half := 2^k
    let inner := cube lo hi k % 2^half
    (if lo.testBit k then 0 else inner) ||| (if hi.testBit k then inner <<< half else 0)

private theorem cube_sound (lo hi k s : Nat) (hs : s < 2^k)
    (hit : (cube lo hi k).testBit s=true) : Fits k s lo hi := by
  induction k generalizing s with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    by_cases low : s < 2^k
    · have ss := Nat.testBit_lt_two_pow low
      have good : lo.testBit k=false ∧ (cube lo hi k).testBit s=true := by
        cases l : lo.testBit k <;> cases h : hi.testBit k <;>
          simp_all [cube,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.not_le_of_gt low]
      intro i
      induction i using Fin.lastCases with
      | last => simp [ss,good.1]
      | cast i => exact ih s low good.2 i
    · let t := s - 2^k
      have tl : t<2^k := by dsimp [t]; rw [pow_succ] at hs; omega
      have sk := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt low) hs
      have good : hi.testBit k=true ∧ (cube lo hi k).testBit t=true := by
        cases l : lo.testBit k <;> cases h : hi.testBit k <;>
          simp_all [cube,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.le_of_not_lt low,show s-2^k<2^k from tl,t]
      have same (i : Fin k) : s.testBit i.val=t.testBit i.val := by
        conv_lhs => rw [show s=2^k*1+t by dsimp [t]; omega]
        rw [Nat.testBit_two_pow_mul_add _ tl,if_pos i.isLt]
      intro i
      induction i using Fin.lastCases with
      | last => simp [sk,good.1]
      | cast i => simpa only [Fin.val_castSucc,same] using ih t tl good.2 i

private def Enough (n pattern q k host : Nat) (targets : List Nat) (mask : Nat) : Prop :=
  ∀ s, s < 2^k → mask.testBit s=true → ∃ lo hi w, Fits k s lo hi ∧
    instruction n pattern q k host lo hi w targets=true

private theorem merge {n pattern q k host targets a b} (x : Enough n pattern q k host targets a)
    (y : Enough n pattern q k host targets b) : Enough n pattern q k host targets (a ||| b) := by
  intro s small hit
  rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using hit) with h | h
  · exact x s small h
  · exact y s small h

private theorem grow {N n pattern q k host total : Nat} {targets : List Nat}
    (rest : ∀ h∈targets, Good N n pattern q (k+1) h)
    (ready : Enough n pattern q k host targets total) (small : k<N := by decide)
    (full : total=2^(2^k)-1 := by decide +kernel) :
    Good N n pattern q k host := by
  classical
  intro C ht l covered
  obtain ⟨v,hv⟩ : ∃ x, x ∉ Set.range l := by
    by_contra! sur
    have card := Fintype.card_le_of_surjective l (fun x => sur x)
    simp only [Fintype.card_fin] at card
    omega
  let hood (i : Fin k) := decide (C.Adj v (l i))
  let vbits := BitVec.ofBoolListLE (List.ofFn hood)
  let s : Fin (2^k) := ⟨vbits.toNat,by simpa [vbits] using vbits.isLt⟩
  have chosen (i : Fin k) : s.val.testBit i.val = decide (C.Adj v (l i)) := by
    change (BitVec.ofBoolListLE (List.ofFn hood)).getLsbD i.val = _
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simp [hood,i.isLt]
  obtain ⟨lo,hi,w,fit,pass⟩ := ready s.val s.isLt (by simp [full,s.isLt])
  have lower (i : Fin k) (mem : lo.testBit i.val=true) : C.Adj v (l i) :=
    of_decide_eq_true ((chosen i).symm ▸ (fit i).1 mem)
  have upper (i : Fin k) (adj : C.Adj v (l i)) : hi.testBit i.val=true :=
    (fit i).2 (by simp [chosen,adj])
  apply instruction_sound rest pass C ht (Fin.Embedding.snoc l hv)
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      simpa [Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc,expanded,ne_of_lt j.isLt] using upper j
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simpa [Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc,expanded,ne_of_lt i.isLt]
        using (fun h : C.Adj (l i) v => upper i h.symm)
    | cast j =>
      rw [Fin.Embedding.snoc_castSucc,Fin.Embedding.snoc_castSucc]
      intro adj
      have no : ¬(lo.testBit i.val=true ∧ lo.testBit j.val=true) := fun hh =>
        C.isIndepSet_neighborSet_of_triangleFree ht v (lower i hh.1) (lower j hh.2) adj.ne adj
      cases a : lo.testBit i.val <;> cases b : lo.testBit j.val <;>
        simp_all [expanded,ne_of_lt i.isLt,ne_of_lt j.isLt]

-- A trit of zero leaves the new vertex's adjacency unrestricted.
-- One requires adjacency and two forbids it.
private def tritBounds : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | k+1, code =>
    let (lo,hi) := tritBounds k (code / 3)
    (2*lo + (if code%3=1 then 1 else 0),
     2*hi + (if code%3=2 then 0 else 1))

private def tritWidth (k : Nat) := (3^k-1).log2 + 1
private def firstBox (k stream : Nat) : Nat × Nat :=
  if stream.testBit 0 then
    let mask := (stream >>> 2) % 2^k
    if stream.testBit 1 then (0, (2^k-1) ^^^ mask) else (mask, 2^k-1)
  else tritBounds k ((stream >>> 1) % 2^(tritWidth k))
private def nextBox (k stream : Nat) :=
  stream >>> (if stream.testBit 0 then 2+k else 1+tritWidth k)

private def choices (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | count+1, s =>
    cube (firstBox k s).1 (firstBox k s).2 k ||| choices k count (nextBox k s)

private def mapWidth (bits : Nat) := bits%128
private def mapValue (bits prior : Nat) := prior + (bits >>> 7) % (2^(mapWidth bits))
private def mapTail (bits : Nat) := bits >>> (7+mapWidth bits)

private def checkBatch (n pattern q k host : Nat) (targets : List Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | count+1, shapes, bits, prior =>
    let word := mapValue bits prior
    instruction n pattern q k host (firstBox k shapes).1 (firstBox k shapes).2 word targets &&
      checkBatch n pattern q k host targets count (nextBox k shapes) (mapTail bits) word

private theorem batch_sound {n pattern q k host : Nat} {targets : List Nat}
    (count shapes bits prior : Nat)
    (ok : checkBatch n pattern q k host targets count shapes bits prior=true) :
    Enough n pattern q k host targets (choices k count shapes) := by
  induction count generalizing shapes bits prior with
  | zero =>
    intro s small hit
    simp [choices] at hit
  | succ c ih =>
    obtain ⟨current,tail⟩ := Bool.and_eq_true_iff.mp ok
    apply merge
    · intro s small hit
      exact ⟨_,_,_,cube_sound _ _ _ _ small hit,current⟩
    · exact ih _ _ _ tail

private theorem certify (n pattern q k host : Nat) (targets : List Nat)
    (count shapes bits : Nat)
    (ok : checkBatch n pattern q k host targets count shapes bits 0=true) :
    Enough n pattern q k host targets (choices k count shapes) := batch_sound _ _ _ _ ok

-- ===== Symmetry =====
-- A relabelling of the k labels that keeps the template turns a covered neighbourhood into a
-- covered neighbourhood. The table of covered neighbourhoods (bit s = neighbourhood s) is closed
-- under generators of such relabellings; exchanging two labels moves table entries by a shift.

private theorem split_bit (u a : Nat) : ∃ q r, u = 2^(a+1) * q + r ∧ r < 2^(a+1) ∧ r.testBit a = u.testBit a :=
  ⟨u / 2^(a+1), u % 2^(a+1), (Nat.div_add_mod u (2^(a+1))).symm, Nat.mod_lt _ (Nat.two_pow_pos _), by
    rw [Nat.testBit_mod_two_pow]; simp⟩

-- Adding 2^a to a number whose bit a is clear sets that bit and changes no other.
private theorem add_pow_bits {u a : Nat} (h : u.testBit a = false) (i : Nat) :
    (u + 2^a).testBit i = (decide (i = a) || u.testBit i) := by
  obtain ⟨q, r, rfl, rlt, ra⟩ := split_bit u a
  rw [h] at ra
  have rsmall : r < 2^a := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    by_cases e : j = a
    · subst e; exact ra
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le rlt (Nat.pow_le_pow_right (by omega) (by omega)))
  have p2 : 2^(a+1) = 2 * 2^a := by rw [Nat.pow_succ]; omega
  have sum : 2^(a+1) * q + r + 2^a = 2^(a+1) * q + (2^a + r) := by omega
  have slt : 2^a + r < 2^(a+1) := by omega
  rw [sum, Nat.testBit_two_pow_mul_add q slt i, Nat.testBit_two_pow_mul_add q rlt i]
  by_cases c : i < a+1
  · simp only [c, if_true]
    by_cases e : i = a
    · subst e; simp [Nat.testBit_two_pow_add_eq, ra]
    · have lt : i < a := by omega
      simp [Nat.testBit_two_pow_add_gt lt, e]
  · have ne : i ≠ a := by omega
    simp [c, ne]

-- Subtracting 2^a from a number whose bit a is set clears that bit and changes no other.
private theorem sub_pow_bits {u a : Nat} (h : u.testBit a = true) (i : Nat) :
    (u - 2^a).testBit i = (!decide (i = a) && u.testBit i) := by
  obtain ⟨q, r, rfl, rlt, ra⟩ := split_bit u a
  rw [h] at ra
  have rbig : 2^a ≤ r := Nat.ge_two_pow_of_testBit ra
  have p2 : 2^(a+1) = 2 * 2^a := by rw [Nat.pow_succ]; omega
  have diff : 2^(a+1) * q + r - 2^a = 2^(a+1) * q + (r - 2^a) := by omega
  have dlt : r - 2^a < 2^(a+1) := by omega
  have dsmall : r - 2^a < 2^a := by omega
  have back : r = 2^a + (r - 2^a) := by omega
  rw [diff, Nat.testBit_two_pow_mul_add q dlt i, Nat.testBit_two_pow_mul_add q rlt i]
  by_cases c : i < a+1
  · simp only [c, if_true]
    by_cases e : i = a
    · subst e; simp [Nat.testBit_lt_two_pow dsmall]
    · have lt : i < a := by omega
      rw [back, Nat.testBit_two_pow_add_gt lt]
      simp [e, ← back]
  · have ne : i ≠ a := by omega
    simp [c, ne]

private def sw (a b i : Nat) : Nat := if i = a then b else if i = b then a else i

private theorem sw_sw (a b i : Nat) : sw a b (sw a b i) = i := by
  unfold sw
  repeat' split
  all_goals omega

-- With bit a set and bit b clear, adding 2^b - 2^a exchanges the two bits.
private theorem swap_bits {u a b : Nat} (ab : a < b) (ha : u.testBit a = true) (hb : u.testBit b = false)
    (i : Nat) : (u + (2^b - 2^a)).testBit i = u.testBit (sw a b i) := by
  have le : 2^a ≤ 2^b := Nat.pow_le_pow_right (by omega) (by omega)
  have e : u + (2^b - 2^a) = (u + 2^b) - 2^a := by omega
  have mid : (u + 2^b).testBit a = true := by
    rw [add_pow_bits hb]; simp [ha]
  rw [e, sub_pow_bits mid, add_pow_bits hb]
  unfold sw
  by_cases ia : i = a
  · subst ia; simp [hb]
  · by_cases ib : i = b
    · subst ib; simp [ia, ha]
    · simp [ia, ib]


private theorem moved_small {k a b s t : Nat} (ak : a < k) (bk : b < k) (hs : s < 2^k)
    (h : ∀ i, t.testBit i = s.testBit (sw a b i)) : t < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have fix : sw a b i = i := by
    unfold sw
    repeat' split
    all_goals omega
  rw [h i, fix]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hi))

-- The table of M with labels a < b exchanged.
private def swapT (k a b M : Nat) : Nat :=
  if decide (a < b) && decide (b < k) then
    ((M &&& cube (2^a) ((2^k-1) ^^^ 2^b) k) <<< (2^b - 2^a)) |||
    ((M >>> (2^b - 2^a)) &&& cube (2^a) ((2^k-1) ^^^ 2^b) k) |||
    (M &&& (cube 0 ((2^k-1) ^^^ (2^a ||| 2^b)) k ||| cube (2^a ||| 2^b) (2^k-1) k))
  else 0

private theorem swapT_sound {k a b M s : Nat} (hs : s < 2^k)
    (hit : (swapT k a b M).testBit s = true) :
    ∃ t, t < 2^k ∧ M.testBit t = true ∧ ∀ i, t.testBit i = s.testBit (sw a b i) := by
  unfold swapT at hit
  split at hit
  · rename_i g
    have ab : a < b := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
    have bk : b < k := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
    have ak : a < k := by omega
    have le : 2^a ≤ 2^b := Nat.pow_le_pow_right (by omega) (by omega)
    have inA : ∀ t, t < 2^k → (cube (2^a) ((2^k-1) ^^^ 2^b) k).testBit t = true →
        t.testBit a = true ∧ t.testBit b = false := by
      intro t tk h
      have fit := cube_sound _ _ _ _ tk h
      refine ⟨(fit ⟨a, ak⟩).1 (by simp [Nat.testBit_two_pow_self]), ?_⟩
      cases e : t.testBit b
      · rfl
      · have bad := (fit ⟨b, bk⟩).2 e
        simp [bk, Nat.testBit_two_pow_self] at bad
    rw [Nat.testBit_or, Nat.testBit_or] at hit
    rcases Bool.or_eq_true_iff.mp hit with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · rw [Nat.testBit_shiftLeft] at h1
        obtain ⟨ge, h1⟩ := Bool.and_eq_true_iff.mp h1
        have ge' : s ≥ 2^b - 2^a := of_decide_eq_true ge
        rw [Nat.testBit_and] at h1
        obtain ⟨m, hA⟩ := Bool.and_eq_true_iff.mp h1
        have tk : s - (2^b - 2^a) < 2^k := by omega
        obtain ⟨ta, tb⟩ := inA _ tk hA
        refine ⟨s - (2^b - 2^a), tk, m, ?_⟩
        intro i
        have key := swap_bits ab ta tb (sw a b i)
        have back : s - (2^b - 2^a) + (2^b - 2^a) = s := by omega
        rw [back, sw_sw] at key
        exact key.symm
      · rw [Nat.testBit_and, Nat.testBit_shiftRight] at h2
        obtain ⟨m, hA⟩ := Bool.and_eq_true_iff.mp h2
        obtain ⟨sa, sb⟩ := inA s hs hA
        have bits : ∀ i, (2^b - 2^a + s).testBit i = s.testBit (sw a b i) := by
          intro i
          rw [Nat.add_comm]
          exact swap_bits ab sa sb i
        exact ⟨2^b - 2^a + s, moved_small ak bk hs bits, m, bits⟩
    · rw [Nat.testBit_and, Nat.testBit_or] at h3
      obtain ⟨m, hE⟩ := Bool.and_eq_true_iff.mp h3
      refine ⟨s, hs, m, ?_⟩
      have same : s.testBit a = s.testBit b := by
        rcases Bool.or_eq_true_iff.mp hE with e | e
        · have fit := cube_sound _ _ _ _ hs e
          have na : s.testBit a = false := by
            cases c : s.testBit a
            · rfl
            · have bad := (fit ⟨a, ak⟩).2 c
              simp [ak, Nat.testBit_two_pow_self] at bad
          have nb : s.testBit b = false := by
            cases c : s.testBit b
            · rfl
            · have bad := (fit ⟨b, bk⟩).2 c
              simp [bk, Nat.testBit_two_pow_self] at bad
          rw [na, nb]
        · have fit := cube_sound _ _ _ _ hs e
          have pa := (fit ⟨a, ak⟩).1 (by simp [Nat.testBit_two_pow_self])
          have pb := (fit ⟨b, bk⟩).1 (by simp [Nat.testBit_two_pow_self])
          rw [pa, pb]
      intro i
      unfold sw
      split
      · rename_i e
        subst e
        exact same
      · split
        · rename_i e
          subst e
          exact same.symm
        · rfl
  · simp at hit

-- A relabelling is a word of exchanges, ten bits each (a + 32 b with a < b), read from the low end.
private def permI : Nat → Nat → Nat → Nat
  | 0, _, i => i
  | f+1, g, i => if g % 1024 = 0 then i else permI f (g >>> 10) (sw (g % 32) ((g >>> 5) % 32) i)

private def permT (k : Nat) : Nat → Nat → Nat → Nat
  | 0, _, M => M
  | f+1, g, M =>
    if g % 1024 = 0 then M else permT k f (g >>> 10) (swapT k (g % 32) ((g >>> 5) % 32) M)

private theorem permT_sound {k : Nat} : ∀ (f g M s : Nat), s < 2^k →
    (permT k f g M).testBit s = true →
    ∃ t, t < 2^k ∧ M.testBit t = true ∧ ∀ i, t.testBit i = s.testBit (permI f g i)
  | 0, _, _, s, hs, hit => ⟨s, hs, hit, fun _ => rfl⟩
  | f+1, g, M, s, hs, hit => by
    unfold permT at hit
    split at hit
    · rename_i z
      exact ⟨s, hs, hit, fun i => by simp [permI, z]⟩
    · rename_i z
      obtain ⟨t', tk', m', b'⟩ := permT_sound f _ _ s hs hit
      obtain ⟨t, tk, m, b⟩ := swapT_sound tk' m'
      refine ⟨t, tk, m, fun i => ?_⟩
      rw [b i, b' (sw _ _ i)]
      simp [permI, z]

private def pd (p i : Nat) : Nat := (p >>> (5*i)) % 32

-- The word g acts on the labels as the table p (five bits per label), injectively, inside the
-- k labels, and keeps the template.
private def autOK (k host g p : Nat) : Bool :=
  allI k fun i => (permI k g i.val == pd p i.val) && decide (pd p i.val < k) && allI k fun j =>
    (decide (i=j) || decide (pd p i.val ≠ pd p j.val)) &&
      (bit host i.val j.val == bit host (pd p i.val) (pd p j.val))

private def EnoughS (n pattern q k host : Nat) (targets : List Nat) (mask : Nat) : Prop :=
  ∀ s, s < 2^k → mask.testBit s=true → ∃ lo hi w, ∃ f : Fin k → Fin k,
    (∀ i j, f i = f j → i = j) ∧
    (∀ i j : Fin k, bit host i.val j.val = bit host (f i).val (f j).val) ∧
    (∀ i : Fin k, lo.testBit i.val=true → s.testBit (f i).val=true) ∧
    (∀ i : Fin k, s.testBit (f i).val=true → hi.testBit i.val=true) ∧
    instruction n pattern q k host lo hi w targets=true

private theorem plainS {n pattern q k host targets mask}
    (h : Enough n pattern q k host targets mask) : EnoughS n pattern q k host targets mask := by
  intro s small hit
  obtain ⟨lo, hi, w, fit, pass⟩ := h s small hit
  exact ⟨lo, hi, w, id, fun _ _ e => e, fun _ _ => rfl, fun i => (fit i).1, fun i => (fit i).2, pass⟩

private theorem mergeS {n pattern q k host targets a b} (x : EnoughS n pattern q k host targets a)
    (y : EnoughS n pattern q k host targets b) : EnoughS n pattern q k host targets (a ||| b) := by
  intro s small hit
  rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using hit) with h | h
  · exact x s small h
  · exact y s small h

private theorem moveS {n pattern q k host targets mask g p} (ok : autOK k host g p=true)
    (h : EnoughS n pattern q k host targets mask) :
    EnoughS n pattern q k host targets (permT k k g mask) := by
  intro s small hit
  obtain ⟨t, tk, m, b⟩ := permT_sound k g mask s small hit
  obtain ⟨lo, hi, w, f, inj, aut, lower, upper, pass⟩ := h t tk m
  have row (i : Fin k) := Bool.and_eq_true_iff.mp (takeI ok i)
  have eqp (i : Fin k) : permI k g i.val = pd p i.val :=
    eq_of_beq (Bool.and_eq_true_iff.mp (row i).1).1
  have lt (i : Fin k) : permI k g i.val < k := by
    rw [eqp i]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (row i).1).2
  have pair (i j : Fin k) := Bool.and_eq_true_iff.mp (takeI (row i).2 j)
  refine ⟨lo, hi, w, fun i => ⟨permI k g (f i).val, lt (f i)⟩, ?_, ?_, ?_, ?_, pass⟩
  · intro i j e
    apply inj
    have val : permI k g (f i).val = permI k g (f j).val := congrArg Fin.val e
    rw [eqp, eqp] at val
    have test := (pair (f i) (f j)).1
    simpa [val] using test
  · intro i j
    rw [aut i j]
    show bit host (f i).val (f j).val = bit host (permI k g (f i).val) (permI k g (f j).val)
    rw [eqp, eqp]
    exact beq_iff_eq.mp (pair (f i) (f j)).2
  · intro i mem
    have := lower i mem
    rwa [b] at this
  · intro i mem
    apply upper i
    rwa [b]

private def closeOnce (k : Nat) : List (Nat × Nat) → Nat → Nat
  | [], M => M
  | g::gs, M => closeOnce k gs (M ||| permT k k g.1 M)

private def closeN (k : Nat) (gens : List (Nat × Nat)) : Nat → Nat → Nat
  | 0, M => M
  | r+1, M => closeN k gens r (closeOnce k gens M)

private theorem closeOnce_sound {n pattern q k host targets} : ∀ (gens : List (Nat × Nat)),
    gens.all (fun g => autOK k host g.1 g.2)=true → ∀ M, EnoughS n pattern q k host targets M →
    EnoughS n pattern q k host targets (closeOnce k gens M)
  | [], _, _, h => h
  | g::gs, ok, M, h => by
    have okg : autOK k host g.1 g.2=true := List.all_eq_true.mp ok g (by simp)
    have okr : gs.all (fun g => autOK k host g.1 g.2)=true :=
      List.all_eq_true.mpr fun q hq => List.all_eq_true.mp ok q (by simp [hq])
    exact closeOnce_sound gs okr _ (mergeS h (moveS okg h))

private theorem certifyS {n pattern q k host targets total} (gens : List (Nat × Nat)) (rounds : Nat)
    (h : Enough n pattern q k host targets total)
    (ok : gens.all (fun g => autOK k host g.1 g.2)=true := by decide +kernel) :
    EnoughS n pattern q k host targets (closeN k gens rounds total) := by
  have all : ∀ r M, EnoughS n pattern q k host targets M →
      EnoughS n pattern q k host targets (closeN k gens r M) := by
    intro r
    induction r with
    | zero => exact fun _ h => h
    | succ r ih => exact fun M h => ih _ (closeOnce_sound gens ok M h)
  exact all rounds total (plainS h)

private theorem growS {N n pattern q k host total : Nat} {targets : List Nat}
    (rest : ∀ h∈targets, Good N n pattern q (k+1) h)
    (ready : EnoughS n pattern q k host targets total) (small : k<N := by decide)
    (full : total=2^(2^k)-1 := by decide +kernel) :
    Good N n pattern q k host := by
  classical
  intro C ht l covered
  obtain ⟨v,hv⟩ : ∃ x, x ∉ Set.range l := by
    by_contra! sur
    have card := Fintype.card_le_of_surjective l (fun x => sur x)
    simp only [Fintype.card_fin] at card
    omega
  let hood (i : Fin k) := decide (C.Adj v (l i))
  let vbits := BitVec.ofBoolListLE (List.ofFn hood)
  let s : Fin (2^k) := ⟨vbits.toNat,by simpa [vbits] using vbits.isLt⟩
  have chosen (i : Fin k) : s.val.testBit i.val = decide (C.Adj v (l i)) := by
    change (BitVec.ofBoolListLE (List.ofFn hood)).getLsbD i.val = _
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simp [hood,i.isLt]
  obtain ⟨lo,hi,w,f,inj,aut,lower,upper,pass⟩ := ready s.val s.isLt (by simp [full,s.isLt])
  obtain ⟨m,hm⟩ : ∃ m : Fin k ↪ Fin N, ∀ i, m i = l (f i) :=
    ⟨⟨fun i => l (f i),fun i j e => inj i j (l.injective e)⟩,fun _ => rfl⟩
  have hw : v ∉ Set.range m := by
    rintro ⟨x,hx⟩
    exact hv ⟨f x,(hm x).symm.trans hx⟩
  have low (i : Fin k) (mem : lo.testBit i.val=true) : C.Adj v (m i) := by
    rw [hm]
    exact of_decide_eq_true ((chosen (f i)).symm ▸ lower i mem)
  have up (i : Fin k) (adj : C.Adj v (m i)) : hi.testBit i.val=true := by
    rw [hm] at adj
    exact upper i (by simp [chosen,adj])
  have edges (i j : Fin k) (adj : C.Adj (m i) (m j)) : bit host i.val j.val=true := by
    rw [hm,hm] at adj
    rw [aut i j]
    exact covered (f i) (f j) adj
  clear hm lower upper covered aut chosen inj hv
  apply instruction_sound rest pass C ht (Fin.Embedding.snoc m hw)
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      simpa [Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc,expanded,ne_of_lt j.isLt] using up j
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simpa [Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc,expanded,ne_of_lt i.isLt]
        using (fun h : C.Adj (m i) v => up i h.symm)
    | cast j =>
      rw [Fin.Embedding.snoc_castSucc,Fin.Embedding.snoc_castSucc]
      intro adj
      have edge := edges i j adj
      have no : ¬(lo.testBit i.val=true ∧ lo.testBit j.val=true) := fun hh =>
        C.isIndepSet_neighborSet_of_triangleFree ht v (low i hh.1) (low j hh.2) adj.ne adj
      clear low up edges
      cases a : lo.testBit i.val <;> cases b : lo.testBit j.val <;>
        simp_all [expanded,ne_of_lt i.isLt,ne_of_lt j.isLt]

abbrev P : Nat := 618970019714747783169716278
def hosts19 : List Nat := []
theorem level19 : ∀ h∈hosts19, Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 19 h := by
  simp [hosts19]

def hosts18 : List Nat := []
theorem level18 : ∀ h∈hosts18, Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 18 h := by
  simp [hosts18]

abbrev t17_0 : Nat := 0x12070047c0fff03ffd0df81c3fc70ff583e0f0e01fc007f001fc00fe003f801ec007b001ec00
abbrev c17_0 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_0 hosts18
def b17_0_0 := c17_0 28 0xf00078c00e1a01bc003470060f00e2000c08014080300e4d0002c01e3400c22078448c6811a5121ca0120448568047b8000a00bce000c8045f0056e040f4014f8051f 0x18c0000000000328110000000000071ce7000000000003ac6300000000000de042100000000000f77bdf000000000003f8421000000000003d800000000000000081eb516b5a74224bc1a1ffff87ff10ffdd716281445f0002128098bbe17fc313f9f9f55ce2457f08143a8c9717f3f5eabdb48aa8141a8457147fdf0077ff885f07b68b7cc26efffff80225f86e20a41b154fec0ff83fffffde457e417c1e50381c83bff7c35f9061fcfc81007e2a80332027890ab1 (by decide +kernel)
theorem h17_0 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_0 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(362,0x107b9ac52d28398a418820),(461,0x107b5cc5a928398a418820)] 2 b17_0_0)
abbrev t17_1 : Nat := 0x92384041c0fff03ffd0dc71c3fc70ff5831cf0f81fc007f005b4016d005b400fe003f800fe00
abbrev c17_1 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_1 hosts18
def b17_1_0 := c17_1 27 0x21a01bc003470060f00e0400813614000a00ecd01c581325521d4e4403c6045944896c011f0036e044740280890e5401d61001404028480d1207a002fc0230c00e1 0x39ce00000000000758c600000000001bc084200000000001ec0000000000000004082d45a94941edf05e898b9cf57a813f7ffff80112f415eb80008abf0800037be2b8c0914340e0af9ce906048ac2ffc52e3b9a70ae0141a8c57147ffff6fffd0aac048467fd08404ef7ff10c01f0bf9eb7555da85500004ffc438000ea0486c21605103ffff7dff7c63077feeeee128c23ff08560a4f9e130639840e629062081b0 (by decide +kernel)
theorem h17_1 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_1 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(362,0x107b9ac52d28398a418820),(461,0x107b5cc5a928398a418820)] 2 b17_1_0)
abbrev t17_2 : Nat := 0x943840c1c0fff03ffd0bc71c3fd60c73c3e0f0f81fc007f005ac016b005ac00fc003f000fc00
abbrev c17_2 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_2 hosts18
def b17_2_0 := c17_2 22 0x21601bc00307807040060030a0363046c300c6c01f5a00050464a00aec40b28a12d8023e084740280a00f30800a281b4005f80461 0xe6f800000000001d4210800000000001ec0000000000000004082d4139ac2139cee6891be7482c085919c00102707bfeffbb13c12e83ff709afffb0001fb9faf5c3f84591fd428e81b15fb60afdc3e945f00a0d4c2b0a3ffffb7ffec55000a12c09ed76bf757a817ffff93ff10c0502435286c3083dffb7bb84c318ffc21582301cc88148b1 (by decide +kernel)
theorem h17_2 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_2 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(296,0x107b9ac5a909398a418820),(461,0x107b5cc5a928398a418820)] 2 b17_2_0)
abbrev t17_3 : Nat := 0x96384041c0fff03ffd09c71c3fd60c75831cf0f81fc007f005a40169005a400fe003f800fe00
abbrev c17_3 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_3 hosts18
def b17_3_0 := c17_3 16 0x780069600d1c0183c030c00300185020082061007d6800140480c011f0900a020142406800bf 0x10c600000000001bc0000000000000da042100000000000f7ef7be000000000020423b7be0000000dbffea421000000075eb506c4a3fef62bba1ff10592dcc820cafffb0001f839d18c28164618c5ce77fcc8b3bdffc45008e2fe7edd4f7681550243610b028c3dffb7ab8083182301cd1810ab1 (by decide +kernel)
theorem h17_3 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_3 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(329,0x107b9ac5a548398a418820),(461,0x107b5cc5a928398a418820)] 2 b17_3_0)
abbrev t17_4 : Nat := 0x13070047c0fff03ffd0cf81c3fc70ff583e1e0e01fc007f001fc00fe003f801ec007b001ec00
abbrev c17_4 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_4 hosts18
def b17_4_0 := c17_4 26 0x3c001e3003780068e00c1e01c40014080300e4d0002c01e3023c22463440d2890e51215a011ee0002802f3008be00ade000a8103d0104201204014f8051f 0xc600000000001941df00000000000778c600000000001bc084200000000001eef7be000000000007f210840000000000103d6a2d6b4e844978343ffff0ffe21ffbae2c50288be0018258bbe17fc013f9f9f559e2457f08143a989717c3fffbfff0057ff7c01dffe217c1eda2df309bbffffe00897e2086ea06455ffffde457e417c0006c1e48381c8000094190041d083e309fef874f1451fcfc81007e2a80332027890ab1 (by decide +kernel)
theorem h17_4 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_4 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(362,0x107b9ac52d28398a418820),(461,0x107b5cc5a928398a418820)] 2 b17_4_0)
abbrev t17_5 : Nat := 0x983841c1c0fff03ffd07c75831cf0f83c3e0f0f81fc007f0059c01670059c00f8003e000f800
abbrev c17_5 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_5 hosts18
def b17_5_0 := c17_5 12 0x83806f000c1e01c2001406c600fad0002801d78023e01404200280461 0x37be00000000000750842000000000007b0000000000000001020b516a52507a7c12a2628741feb44f7ffd8000fc7ffffdff03630fa7d70b400404bdafd7edd74e2fc4301fb9e07a3182301cc88148b1 (by decide +kernel)
theorem h17_5 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_5 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(461,0x107b5cc5a928398a418820)] 2 b17_5_0)
abbrev t17_6 : Nat := 0x16070047c0fff03ffd09f81c3fd60f8583e0f0e01fc007f001fc00fe003f801e8007a001e800
abbrev c17_6 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_6 hosts18
def b17_6_0 := c17_6 18 0x3c001bc0034b0068e00c1e01c40010c002810050002c01e3007d700016000c8045f0066e020842e0d80981 0x842100000000000ee18c00000000003780000000000001b4084200000000001eef7be000000000007f18c630000000000102108400000000003bf5a8b5ad7a10e9e050ffeeb8b140a22f84314368fedc319ffee0007fffb8828070553fb03fe0ffffff75160105f0fd3fe0720c7e9b26b6518502c7c18be28823018a849c8b1 (by decide +kernel)
theorem h17_6 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_6 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(329,0x107b9ac5a548398a418820),(461,0x107b5cc5a928398a418820)] 2 b17_6_0)
abbrev t17_7 : Nat := 0x8c3844c1c0fff03ffc8cf85c31d70c7383e0e0f81fc007f005cc0173005cc00ec003b000ec00
abbrev c17_7 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_7 hosts18
def b17_7_0 := c17_7 18 0x2e00183c031082b0305e0030c030f007668078c00dba001508202014040802c0421088421107c20308101d 0xa421000000000003d8ad4139abeffd6c6e897ffbe803b93ca3f83b1c00040c081819f7df04fef12c1bf8c5f50a430c62e7415ea0590000effd83e017dafd7ede74e2f825023f21872318000029043f9e12bc10c34050ec2410a6003e1382301cca810ab1 (by decide +kernel)
theorem h17_7 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_7 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(461,0x107b5cc5a928398a418820)] 2 b17_7_0)
abbrev t17_8 : Nat := 0xa43844c1c0fff42f1c8cf81c3fd50c7383e0e0f81fc007f0056c015b0056c00ec003b000ec00
abbrev c17_8 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_8 hosts18
def b17_8_0 := c17_8 17 0x3c03820030305c100ac0061007d68001501a9c035b403c70047c0280a00eb0200b00084006f80421 0x200000000000000020416a09cd603fe957744c0003f27887f07637ffd3f9100c33bffec0007fded7aeefc42b841eff8107459ce75e5a245417e31739fff3e2c8008097b5eafdb5ea05f00006ffc4386c040326064637fff2f418c53de5cac3f022a8061c02541c8b1 (by decide +kernel)
theorem h17_8 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_8 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(296,0x107b9ac5a909398a418820)] 2 b17_8_0)
abbrev t17_9 : Nat := 0xac3844c1c0fff40f1c8cf85431d50c7383e0e0f81fc007f0054c01530054c00ec003b000ec00
abbrev c17_9 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_9 hosts18
def b17_9_0 := c17_9 7 0xac00c1e01a00058023e006dc028081005 0x8310800000000003d8ad45a9ac292b4efe891ffffffcff90c2c048467ff087b5fafdbce9c5f46603c8251c2b2 (by decide +kernel)
theorem h17_9 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_9 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(0x20f6b169520a220460,0xf8398d4a16a3984101483)] 2 b17_9_0)
abbrev t17_10 : Nat := 0xe43844c1d0bc742f1c8cf81c3fd10c7383e0e0f81fc007f0046c011b0046c00ec003b000ec00
abbrev c17_10 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_10 hosts18
def b17_10_0 := c17_10 14 0x22601c2c03720060f00e0800c00614000b0047c00db8410100a022001408028441f 0x40000000000000db9bf00000000000750841000000000007b0000000000000001020b504e6b084e73b9a24700007f18018671ffffffcff90c2c048467fb08402fb5fafdb9e9c5f8000ec3600b7ac77631830031078a4cb1 (by decide +kernel)
theorem h17_10 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_10 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(461,0x107b5cc5a928398a418820),(296,0x107b9ac5a909398a418820)] 2 b17_10_0)
abbrev t17_11 : Nat := 0x17070047c0fff03ffd08f81c3fd60f8583e1e0e01fc007f001fc00fe003f801e8007a001e800
abbrev c17_11 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_11 hosts18
def b17_11_0 := c17_11 23 0x1e000de001a5803470061700c1e01c40014080218004100a80581807168001445c2c0273007d700014016b8045f01042220740c0f8447b 0x1084200000000001dc31800000000006f000000000000036c2108000000000079000000000000001def7be000000000007f21084000000000010300000000000000010716a29cd5ffe1c57d43a5d14fa0f73bea74f50245f00001ffc4300dff083e13f7dc885be0c578081f7b29ff8633ffdc000ffffffffdff8aa1ba81b0e7fffffd000005f063f9d933b28c3ffefc00e4fe41e29fc2882304506610ab1 (by decide +kernel)
theorem h17_11 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_11 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(329,0x107b9ac5a548398a418820),(461,0x107b5cc5a928398a418820)] 2 b17_11_0)
abbrev t17_12 : Nat := 0xb43840c1c0fff42f1d0bc71c3fd40c73c3e0f0f81fc007f0052c014b0052c00fc003f000fc00
abbrev c17_12 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_12 hosts18
def b17_12_0 := c17_12 14 0x21601bc0035a0060f00c8800c0061046c2800142080c011f0036e014042002800bf 0x39be00000000000750880000000000368318800000000003df39cf0000000000081ee69126b084e73b9a1c6f9d20b42174678b9cf57a913c1ce8c6140ac30c62e73bfe70596024233ff843dafd7edd74e2fc4301fb0e0b83182301cd1810ab1 (by decide +kernel)
theorem h17_12 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_12 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(428,0x107b98d5a928398a418820),(296,0x107b9ac5a909398a418820)] 2 b17_12_0)
abbrev t17_13 : Nat := 0xb2384041c0fff4371d0dc71c3fc70ff5031cf0f81fc007f00534014d0053400fe003f800fe00
abbrev c17_13 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_13 hosts18
def b17_13_0 := c17_13 18 0x21a01bc003590068e00c1e01c0801210030018409b0a0005082030047c00db805010800a12034005f80461 0x1ce7000000000003a84600000000001b420000000000006f0210800000000007b0000000000000001039ce7c00000000003f8463b7be0000000efdac2c9c5a8f6f82f43c5ce7abd409e0e74630a05618631739dff382cb012119ffc21ed7ebf6eba717d0243628b028c3dffb7ab808318ffc21582301cc88148b1 (by decide +kernel)
theorem h17_13 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_13 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(428,0x107b98d5a928398a418820),(362,0x107b9ac52d28398a418820)] 2 b17_13_0)
abbrev t17_14 : Nat := 0xb83841c1c0fff41f1d07c75031cf0f83c3e0f0f81fc007f0051c01470051c00f8003e000f800
abbrev c17_14 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_14 hosts18
def b17_14_0 := c17_14 12 0x83806f000d700183c0384002480060030a00058023e006dc028084005 0xdef800000000001d42100000000000da0c6300000000000f600000000000000020739ce800000000007fee69146b084e73b9a1c700007f18018671ffffffcff90c2c048467ff087b5fafdbae9c5f46603c8261c2b2 (by decide +kernel)
theorem h17_14 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_14 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(428,0x107b98d5a928398a418820)] 2 b17_14_0)
abbrev t17_15 : Nat := 0x11f0cc1c0fff233e08cf81c3fc70ff303e1c0e01fc007f001fc017e005f801cc0073001cc00
abbrev c17_15 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_15 hosts18
def b17_15_0 := c17_15 18 0x63003b80073200e1c018cc0307806820048400c04010a02b0001401f580032360057b008be02104201084281 0x3be00000000000d611800000000006d08000000000001bdf08400000000003c84000000000000079bf7be00000000001ff7c000000000000eb18c200000000001e416a29cd5f7e1cd3d44e77fd1874910bf107fe0691df8c67dfb0fa1fffec30a3801557ec10743f000002bfffffee800017c1dffbe3d7c83082301ca86188b1 (by decide +kernel)
theorem h17_15 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_15 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(428,0x107b98d5a928398a418820),(362,0x107b9ac52d28398a418820)] 2 b17_15_0)
abbrev t17_16 : Nat := 0x21f0c41c0fff23be08ef81c3fc70ff5c380c0f81fc007f001fc017d005f401cc0073001cc00
abbrev c17_16 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_16 hosts18
def b17_16_0 := c17_16 24 0xc60077000e6201c3403470060f00c8200c080140803000b501c9c0005403c7001842856a0005005e680064042f802b70207a10384014f84181 0x77c00000000001ac2400000000000da100000000000037fffe00000000001d4084200000000001ef39d0000000000007f8c6000000000000f2000000000000000207ad4139ac2133ce66871cef6dd5582819ffff83ff10ffdd696291485f0000128862df87fe9461ffffdd15fc817f7ffff80112fc3810900d8aa3f60ffa1fffffef1ebf28be0fa81b0e700210bb918aa00ff9cee0c21840027c01c823018a961c8b1 (by decide +kernel)
theorem h17_16 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_16 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(428,0x107b98d5a928398a418820),(362,0x107b9ac52d28398a418820)] 2 b17_16_0)
abbrev t17_17 : Nat := 0xa2384441c0fff4371c8ef81c3fc70ff5431ce0f81fc007f00574015d0057400ee003b800ee00
abbrev c17_17 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_17 hosts18
def b17_17_0 := c17_17 14 0x11c0183c034000a04c3401d9a03930264a8078c00db805010225a02014005f8103d 0x2042100000000000f62b516a6b0a4ad3bfa242050301cefbdf9fd225e7ebd78001157e1fffe6f7c57dff5a588c7217e3173a0af502c9ffc21f72a2573a415f3830746100c5f88603f61917063ce5cac2f422a8061c02551c8b1 (by decide +kernel)
theorem h17_17 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_17 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(362,0x107b9ac52d28398a418820),(0x83dac4a0a220460,0xf8398d5a9093984101483)] 2 b17_17_0)
abbrev t17_18 : Nat := 0x843840c1c0fff03ffc0fff1c3fd70c73c3e0f0f81fc007f005ec017b005ec00fc003f000fc00
abbrev c17_18 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_18 hosts18
def b17_18_0 := c17_18 24 0x85806f000c1e01c1001800c208d8401f5a0005406a608c9601ad802db403c6105943096c011f0423a014043072a00eb0c07a110f4005f804a1 0x737c00000000000ea108400000000000f600000000000000020416a09cd6109ce773448df3a416842e8cf1439eff5227bffec0007fded7aeefc42bf87fff97ff1545feff9b07857f6069f0744bcdf863fa83717fe2971dad385700a0d8a2b0a3ffffb5ffec55000a12c09deffe22003d17f3d6ea6bb58aa09428fd941a8c70241dffbbab84630900001582301cc8810ab1 (by decide +kernel)
theorem h17_18 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_18 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(461,0x107b5cc5a928398a418820),(428,0x107b98d5a928398a418820),(230,0x107b9ac5a92831ca418820),(296,0x107b9ac5a909398a418820)] 2 b17_18_0)
abbrev t17_19 : Nat := 0x82384041c0fff03ffc0fff1c3fc70ff5c31cf0f81fc007f005f4017d005f400fe003f800fe00
abbrev c17_19 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_19 hosts18
def b17_19_0 := c17_19 15 0xf000d1c0183c030261a00ecc0992a01e30a25a006dd000a805010100a141b4281e800bf 0xc6300000000000de042100000000000f62b516a6b0c5afbd7a277defcfe912dc0d7ae37c02ceffad2c46390be18b9e27fa5167ffff6ec018aa0001dfff07fb5fafdbde9c5f014090d841b8c20ffffe000001841dffbbab84a3082301cd1810ab1 (by decide +kernel)
theorem h17_19 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_19 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(461,0x107b5cc5a928398a418820),(428,0x107b98d5a928398a418820),(230,0x107b9ac5a92831ca418820),(362,0x107b9ac52d28398a418820),(0x20f4a0a220460,0xf839ac5a9093984101483)] 2 b17_19_0)
abbrev t17_20 : Nat := 0xe2384441d0dc74371c8ef81c3fc70ff4431ce0f81fc007f00474011d0047400ee003b800ee00
abbrev c17_20 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_20 hosts18
def b17_20_0 := c17_20 14 0x21a01b8803470060f00e0400c0061026c280016008f801b700a02200140402800bf 0x739f00000000000eb1800000000000378108400000000003d80000000000000008105a82735842679dcd1237ce905d10bc33c5ce7abd409e3ffffff9ff218580908cffe10f6bf5fb73d38be0000fc4301fb0c8b83182301cd1810ab1 (by decide +kernel)
theorem h17_20 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_20 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(461,0x107b5cc5a928398a418820),(362,0x107b9ac52d28398a418820)] 2 b17_20_0)
abbrev t17_21 : Nat := 0x8e384041c0fff03ffc0fff5c31d70c75c31cf0f81fc007f005c40171005c400fe003f800fe00
abbrev c17_21 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_21 hosts18
def b17_21_0 := c17_21 10 0x1e001a380307806810060030803eb012030047c0402800bf 0xc6300000000000de042100000000000f6000000000000000106b7be0000000b7d6a2c9f6ec95f77f43839d78c1e164618c5ce77fcc8b3dafd7eeef5e2fc4301fb0c8b83182301cd1810ab1 (by decide +kernel)
theorem h17_21 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_21 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(461,0x107b5cc5a928398a418820),(428,0x107b98d5a928398a418820),(230,0x107b9ac5a92831ca418820)] 2 b17_21_0)
abbrev t17_22 : Nat := 0x8c3840c1c0fff03ffc0fff5c31d70c73c3e0f0f81fc007f005cc0173005cc00fc003f000fc00
abbrev c17_22 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_22 hosts18
def b17_22_0 := c17_22 9 0x3c0030780600ecd00f1801b74002a01404221e80461 0x4210800000000001ec56a2d4e51495978144837f18bea148618c5ce82bd40b20001dfff07dffffdf1ffe018c1dffbc3b8083082301cc88148b1 (by decide +kernel)
theorem h17_22 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 t17_22 := growS level18 (certifyS [(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(461,0x107b5cc5a928398a418820),(428,0x107b98d5a928398a418820),(230,0x107b9ac5a92831ca418820),(0x83d69520a220460,0xf839ac4a16a3984101483)] 2 b17_22_0)
def hosts17 : List Nat := [t17_0,t17_1,t17_2,t17_3,t17_4,t17_5,t17_6,t17_7,t17_8,t17_9,t17_10,t17_11,t17_12,t17_13,t17_14,t17_15,t17_16,t17_17,t17_18,t17_19,t17_20,t17_21,t17_22]
theorem level17 : ∀ h∈hosts17, Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 17 h := by
  intro h hh
  simp only [hosts17,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h17_0
  · exact h17_1
  · exact h17_2
  · exact h17_3
  · exact h17_4
  · exact h17_5
  · exact h17_6
  · exact h17_7
  · exact h17_8
  · exact h17_9
  · exact h17_10
  · exact h17_11
  · exact h17_12
  · exact h17_13
  · exact h17_14
  · exact h17_15
  · exact h17_16
  · exact h17_17
  · exact h17_18
  · exact h17_19
  · exact h17_20
  · exact h17_21
  · exact h17_22

abbrev t16_0 : Nat := 0x4040fff03ffc0fff1c3fc70ff1c3fcf0fe1fc007f001fc007f001fc007f001fc00fe00
abbrev c16_0 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_0 hosts17
def b16_0_0 := c16_0 19 0x3c0038e00c3c038100402bb00a7c2079041e40879480f5103d420f4a03d240f4883d180f4503d120f60005 0xc6300000000000de042100000000000f6000000000000000207ad46b58b20eb50ea87082e10238015fbdf48c1ef705f01c070841fe03fff0c20380ffff0460380ffff0460380e1ca7be186344c7ce629062081af (by decide +kernel)
theorem h16_0 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_0 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440)] 4 b16_0_0)
abbrev t16_1 : Nat := 0x40c0fff03ffc0fff1c3fc70ff1c3fcf0fc1fc007f001fc007f001fc007f003f800fe00
abbrev c16_1 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_1 hosts17
def b16_1_0 := c16_1 19 0x780071c018780702009b6178400f4e016b004fc10f1023c41075021d5103d420f4903d220f4503d120f6000d 0xc6300000000000de042100000000000f6000000000000000207ad462d4ad9ec0fea8707cfb74a6715c20c034050057ffdd1ff883def248100ee2f80e1f06dd3f3681840006c04023d9102e3080ffff84603fffe1180e1ca7be186344c7ce629062081af (by decide +kernel)
theorem h16_1 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_1 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820)] 4 b16_1_0)
abbrev t16_2 : Nat := 0x41c0fff03ffc0fff1c3fc70ff1c3fcf0f81fc007f001fc007f001fc00fe003f800fe00
abbrev c16_2 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_2 hosts17
def b16_2_0 := c16_2 37 0x35c26106d52140d9bd7f17468c822632f83caa6e0d1a18e182d358243081869441b8c25055123515ef000e38030f00dc8016600558014e004d8012e00478018100602c78078c41e102784db0bce1b6180e005dc04e102396086d42174885d12176001d 0x40000000000000000000005883e0000010780018c5ce755e7c1fffffef87ffe73a318d67e000000000000000047f80000000000000010e7fff7c4000000000000000b5f00000000000000042f8000000000000000091fffc108000000000000002bfc0000000000000010be00000000000000002460f6316d84eea6c276cf39af8c600000000001bc084200000000001ef39cf800000000007f0000000000003280000000000001b40000000000000dbe000000000000075000000000000036800000000000000ee108400000000003bf5a8b62d7b18e7c050fdeeb49249242f800309604fdaefee0309fa3b8008e0855751cf607f13ffffffd000005fa160462e822a80a0486620e061ffffe100002a800009400004b1ca7bd986344c7ce629062081af (by decide +kernel)
theorem h16_2 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_2 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 4 b16_2_0)
abbrev t16_3 : Nat := 0x43c0fff03ffc0fff1c3fc70ff1c3fcf0f01fc007f001fc007f003f800fe003f800fe00
abbrev c16_3 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_3 hosts17
def b16_3_0 := c16_3 27 0x780071c01878070200c07866d85b1203b336c301d04e2a138a44e28938a6d85fda08cd4233488cd12336085d42174885d121740031a60005c62010fc04fb800f407c1 0xc6300000000000de042100000000000f6000000000000000207ad45a92841ec104a873def026058a3c0971c0f1055ff100391fff17e84000603f000012800009400004bdefbcb84e2783e408408ee461000012800009400004a1ffffee7fc018400004a000025000012ffffee8ee120be1c1fde0e7fe0ce7ec247c021542ad0ba0906598f00000000000ba0e629062081af (by decide +kernel)
theorem h16_3 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_3 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_3_0)
abbrev t16_4 : Nat := 0x47c0fff03ffc0fff1c3fc70ff1c3fcf0e01fc007f001fc00fe003f800fe003f800fe00
abbrev c16_4 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_4 hosts17
def b16_4_0 := c16_4 42 0x4e035188fdcb99179d8227000eb47eb28a8bc858d43b70aa77363348d1d1aa1e1ed93ba7ea246a82e510a97c9e0737123ba9b2886e5f4f06cfa91e3b5de001c70061e01b9002cc00ab0029c009b0025c008f0030200c131a84c69131a24c6a113a444e8913a0017260045f00adc083d800740781 0x7c00000000000000008ff00000000000000021fffef87fff8400000000015be000000000000000047f80000000000000010ff83df10000000000000002c7c0000000000000010be0000000000000000244fffc108000000000000002cfc0000000000000010be0000000000000000247fff042000000000000000aff00000000000000042f8000000000000000091fffe08400000000000000163e00000000000000085f00000000000000001220f6316d84eea6c276cf39ad8c600000000001bc084200000000001ef39cf800000000007f0000000000003280000000000001b40000000000000dbe000000000000075000000000000036800000000000000ee108400000000003bf5a8c5b5862db9ec50e00002500001280000945fff7ddffc030800009400004bffffffbf7c42fffc19ffffde3dbe417c1f48381c83bff7c17f90618527ce89641cc20e629062081af (by decide +kernel)
theorem h16_4 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_4 := growS level17 (certifyS [(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_4_0)
abbrev t16_5 : Nat := 0x4fc0fff03ffc0fff1c3fc70ff1c3fcf0c01fc007f003f800fe003f800fe003f800fe00
abbrev c16_5 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_5 hosts17
def b16_5_0 := c16_5 24 0xf000e38030f00e040184c360b0d44c350b0d24c348b0d14c344b0d44475091d24474891d14474491d00f8c025f003dc103d020f6001d 0x631800000000006f0210800000000007b000000000000000103d6a2d4d618b6f7af4380ffff84603fffe1180ffff846038ffff7bbdf7c6101ffff08c07fffc2301f81cef47719c5f0fc62160fad8c22fe0857ffffbdd48bc2f80000941dffbc0c0463082301cc8790ab1 (by decide +kernel)
theorem h16_5 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_5 := growS level17 (certifyS [(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(362,0x7b9ac52d28398a418820)] 4 b16_5_0)
abbrev t16_6 : Nat := 0x5fc0fff03ffc0fff1c3fc70ff1c3fcf0801fc00fe003f800fe003f800fe003f800fe00
abbrev c16_6 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_6 hosts17
def b16_6_0 := c16_6 12 0xf000e38030f00e040108874121d02874029f0057c203d040f4083d 0xc6300000000000de042100000000000f6000000000000000207ad4525ac2935defe8700001280000964fffdfc77fb18c00003ffff4230ffffef9421f0be000025000012c41018893950b1 (by decide +kernel)
theorem h16_6 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_6 := growS level17 (certifyS [(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801)] 4 b16_6_0)
abbrev t16_7 : Nat := 0xc040fff03ffc0fff1c3fc70ff3c3f8f0fe1fc007f001fc007f001fc007f001fc00fc00
abbrev c16_7 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_7 hosts17
def b16_7_0 := c16_7 21 0x3c0030f00c02bb00a7c2079041e40879011e5203d440f5083d410f4a03d240f4883d210f4603d140f4483d110f60005 0x4210800000000001ec16a35ac59075a8754484170811c00afdefa460f7b82f80e1082db2ffe618400004a41a00321f80e0380fffe8460380e03fffa1180e0380e1ca7be18633cc7ce629062081af (by decide +kernel)
theorem h16_7 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_7 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440)] 4 b16_7_0)
abbrev t16_8 : Nat := 0xc0c0fff03ffc0fff1c3fc70ff3c3f0f0fc1fc007f001fc007f001fc007f003f000fc00
abbrev c16_8 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_8 hosts17
def b16_8_0 := c16_8 23 0xf000c3c03820d6043536c2f086d85e0003d3805ac013f8059c20f1043c408b1012c42079041e42075041d4603d140f4483d110f6000d 0x8421000000000003d82d41bd8c20f9ce7a890000128df7d71e082e0cfff000001041e3f1d299c5708300d014015fff747fe208b80015f7bc91e123b0be038436e17fb48ae000025073e00838008c200037ffffbff1040006c04023db182c3080e0380e1ca7be18633cc7ce629062081af (by decide +kernel)
theorem h16_8 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_8 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(461,0x7b5cc5a928398a418820),(428,0x7b98d5a928398a418820)] 4 b16_8_0)
abbrev t16_9 : Nat := 0xc1c0fff03ffc0fff1c3fc70ff3c3e0f0f81fc007f001fc007f001fc00fc003f000fc00
abbrev c16_9 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_9 hosts17
def b16_9_0 := c16_9 34 0xd756671b414c4360f4405ccd4f0b7cd4c19e74ec347b9c468108fbc0030f00de00174004f001820b6042d80b1e01e31078421e104784db0bce1b6180e005dc08e10138420e504396206d841b4486d18174505d11176001d 0x2000000000000000000000167e0000000000001c5fffffffc20000000000002cfc00000000000038a0f800008bbe000631739d599f07fffef841fff9ce8c6359f80000000000007141ee5a9919dd4d84ed9e7362108400000000000f79ce7400000000003f8000000000059084000000000001dfb583c9ac20f9ce7a87000012fdefedf2dbe2197bdd692492485f00061280e03fdaefee0389fa3b8008e0855751cf607f13ffffffce00005f000012d0b0230f411540006c0502433186c3080f000213ffffeffffe154070131ca7bd98633cc7ce629062081af (by decide +kernel)
theorem h16_9 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_9 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(461,0x7b5cc5a928398a418820),(428,0x7b98d5a928398a418820)] 4 b16_9_0)
abbrev t16_10 : Nat := 0x1c040fff03ffc0fff1c3fcf0fe3c3f8f0fe1fc007f001fc007f001fc007f001fc00f800
abbrev c16_10 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_10 hosts17
def b16_10_0 := c16_10 19 0x3c0030f00c1c070801402bb00a7c1079021e40479440f5083d410f4903d220f4843d140f4483d110f60005 0x8421000000000003d8427bfbdef7bdf0ee8000000000000000856a495de34c5bdc7ca1c20b8408e0057ffffff17de18c2000025000012906800d07e0380ffff0460380ffff0460380e1ca7be18633cc7ce629062081af (by decide +kernel)
theorem h16_10 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_10 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440)] 4 b16_10_0)
abbrev t16_11 : Nat := 0x1c0c0fff03ffc0fff1c3fcf0fc3c3f0f0fc1fc007f001fc007f001fc007f003e000f800
abbrev c16_11 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_11 hosts17
def b16_11_0 := c16_11 21 0x780061e019bb1998820d6043500f4e016b004fc20f1022c404b1480f5083d410f4a03d220f4843d180f4483d110f6000d 0x4210800000000001ec2135fdef7bdf0077052410f1c62fbdef5120000251cf77df35ac319c20c034050057ffdd1ff883def248100ec2f8436e17fb50ae000025042047f400586301203fffa1180901fffd08c0480e1ca7be18633cc7ce629062081af (by decide +kernel)
theorem h16_11 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_11 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820)] 4 b16_11_0)
abbrev t16_12 : Nat := 0x1c1c0fff03ffc0fff1c3fcf0f83c3e0f0f81fc007f001fc007f001fc00f8003e000f800
abbrev c16_12 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_12 hosts17
def b16_12_0 := c16_12 31 0x6c1e880b7cd4c10e4b4c1dbb71068108f8bfe93d11e832ef000c3c03376336cf000833f702169b6166480b4e01e308784db0c07041ca90368c0da822e940ba422e888ba061081f3e02708005a4600ffe001d 0x6f83ffff42107ffce74631acfc00000000000000008ff00000000000000021c7ffef880000000000000016be00000000000000085f0000000000000000122c1ec62db09dd4d84ed9e7366108400000000000f61096fef7bdf0003bdef7740421084000ffdcd22cc5949bef7143f041ef87df30bfef7eb8f031046507dfdba7d10b3defb49149222f8004094228f7ffe285707400f337e00c2028121a1036184000027ffffde00062afffa11c09000012ffffff8c0000be087fdf00fe01840041f743f14cff7c1af8a288293e744c20e6100000000000b3ce629062081af (by decide +kernel)
theorem h16_12 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_12 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_12_0)
abbrev t16_13 : Nat := 0x3c0c0fff03ffc0fff3c3f0f0fc3c3f0f0fc1fc007f001fc007f001fc007f003c000f000
abbrev c16_13 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_13 hosts17
def b16_13_0 := c16_13 18 0xf000c3c038001403d3805ac013f042c408b1012c5103d420f5043d240f4883d210f4503d120f4443d 0x10842000000000007b42109afef7bdef8042b5249f6d8529ab50d0e10601a02802bffee8ffc4100000017ff00c2000025000012821023fa002e3180e03fffc1180e03fffc1180e03c410188c3950b1 (by decide +kernel)
theorem h16_13 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_13 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820)] 4 b16_13_0)
abbrev t16_14 : Nat := 0x3c1c0fff03ffc0fff3c3e0f0f83c3e0f0f81fc007f001fc007f001fc00f0003c000f000
abbrev c16_14 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_14 hosts17
def b16_14_0 := c16_14 19 0xf000c3c0300fbe000d06f3cdb0b32405a700f1890da842ea08ba442e908ba222e830420bcf811c202708005a46 0x10842000000000007b421096def7bdf0004280000000009ed49005d718bdf731438defd71e86238ce0fbfb74fa2167bdf692292445f0862df87fe1863ffffde00002a80ffff846038000097fffffc3fffc5f043fef807f08c38041ff440147ffffffff12cff7c1af8a2882301ca88188b1 (by decide +kernel)
theorem h16_14 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_14 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 4 b16_14_0)
abbrev t16_15 : Nat := 0x44040fff03ffc8efe1c3fc70ff1c3fce0fe1fc007f001fc007f001fc007f001fc00ee00
abbrev c16_15 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_15 hosts17
def b16_15_0 := c16_15 11 0x238030f00e040100aec029f081e41079021e4203d040f4083d 0x8108400000000003d800000000000000081eb51ad62c83ad43aa1c20b8408e0057ef7d2307bdc17c0701c3e05bc7e006308000d8000dc2403c47494cb1 (by decide +kernel)
theorem h16_15 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_15 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440)] 4 b16_15_0)
abbrev t16_16 : Nat := 0x440c0fff03ffc8efc1c3fc70ff1c3fce0fc1fc007f001fc007f001fc007f003b800ee00
abbrev c16_16 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_16 hosts17
def b16_16_0 := c16_16 13 0x470061e01c080301e19b6178400f4e016b004fc10f1023c41075021d6000d 0x4084200000000001ec00000000000000040f5a8b5b0fb1127f0d0ffe180b168322f83e7dba5338ae10601a02802bffee8ffc41ef79240807717c070f836e9f9b40c2000371da84d84a404c7ce629062081af (by decide +kernel)
theorem h16_16 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_16 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820)] 4 b16_16_0)
abbrev t16_17 : Nat := 0x441c0fff03ffc8ef81c3fc70ff1c3fce0f81fc007f001fc007f001fc00ee003b800ee00
abbrev c16_17 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_17 hosts17
def b16_17_0 := c16_17 33 0x7954dc184a0aa246a2bc60b4d6090c2061ae1308366f5fc6d521429089e4470061e01b30029c0097003020088bf601cbc05a700f1813c26d85e70db0c07009c20472c10da8436890da442e830ba062e81067c200ffe001d 0xc000000000000000000000b1f000000000000000023c83df0fc010780018c5ce756be0000000000000000245fff82107fff000000000058bfffffff00020000000000b1ffffffffc01000000000056ffffffffffffffce74631ab7c1cb5379f229b09db3ce6ac084200000000001ef39ef800000000007f00000000000001bc0000000000000077042100000000000f3d6a0a0c59499ef73438d0780feee330cfd153cef6c42bf7bed2452488be001825fb5dfdc0613f4770011c10aa01751c3607f186858118ba08aa0281219883818400004a000013ffffef800015600002700021281dffb9cb846318293e78cc1126100000000000b3ce629062081af (by decide +kernel)
theorem h16_17 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_17 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 4 b16_17_0)
abbrev t16_18 : Nat := 0x4c040fff03ffc8cfe1c3fc70ff383f8e0fe1fc007f001fc007f001fc007f001fc00ec00
abbrev c16_18 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_18 hosts17
def b16_18_0 := c16_18 10 0x1301c3c03802ec029f081d41075101e40879011e60005 0xf7b080842108421d416a35ac590f5e765448416e802040ae00000046be11840006ffffff762f885f800009c00004a1ca84e88641cc7ce629062081af (by decide +kernel)
theorem h16_18 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_18 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440)] 3 b16_18_0)
abbrev t16_19 : Nat := 0x4c0c0fff03ffc8cfc1c3fc70ff383f0e0fc1fc007f001fc007f001fc007f003b000ec00
abbrev c16_19 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_19 hosts17
def b16_19_0 := c16_19 14 0x75fbae03c03900d6043580f0c03d3805ac013f083c410f1011c42075041d6000d 0x3deca02108421007505a837b1841e79cf51200000a7dff76f1ae218ca0f8900ffe8018420c034050057ffdd1ff883def248100ec2f80e1086db37f691874001038000aa000371da84d84c404c7ce629062081af (by decide +kernel)
theorem h16_19 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_19 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(296,0x7b9ac5a909398a418820)] 4 b16_19_0)
abbrev t16_20 : Nat := 0x4c1c0fff03ffc8cf81c3fc70ff383e0e0f81fc007f001fc007f001fc00ec003b000ec00
abbrev c16_20 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_20 hosts17
def b16_20_0 := c16_20 37 0x1e2ec585f814a08e5aee1836d1e2443ba46bab33a8ff01e5217a32368298875fbb583c036c00449fb900b6042d36c2cc90169c03c608f09b6180e36c2fc80872920da882ea08ba422e8a0ba2220860ba0a2e8188225cf81bbe027081067c200ffe001d 0x80000000000000000000015fe000000000000000047fffe100000000000000002b7c00000000000000008ffffc200000000000000005683e000001f7c00000000015fffffffff821000000000057800000001f7c0018c5ce755f7c1cb56869fa92963f1ffec7bda40421084000eb9cef800000000003ff7346a3165267bdc50fc107bdff7cc2f8000029f7bf5c7818823283efedd3e8859ef7da48a49117c00284a1147bfff122bba8eb2d6009e0d0b01019001840502435186e30ffffef8000154048000097ffe08c04fffc11800209400004a043feef47ef8c61180210e40020e741f14cff79fb008288293e78cc1126100000000000b3ce629062081af (by decide +kernel)
theorem h16_20 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_20 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(296,0x7b9ac5a909398a418820),(362,0x7b9ac52d28398a418820)] 4 b16_20_0)
abbrev t16_21 : Nat := 0x5c0c0fff03ffc88fc1c3fce0fc383f0e0fc1fc007f001fc007f001fc007f003a000e800
abbrev c16_21 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_21 hosts17
def b16_21_0 := c16_21 11 0x5c030f00c600180016000980f0c03d3805ac013f8059c0471 0x1000000000000001dc00000000000000010a109afef7bdef803bffffffffff0af149237c4f486b0474383e2403ffa006108300d014015fff747fe208b80015ffffffbe8f806106203ca83982b2 (by decide +kernel)
theorem h16_21 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_21 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_21_0)
abbrev t16_22 : Nat := 0x5c1c0fff03ffc88f81c3fce0f8383e0e0f81fc007f001fc007f001fc00e8003a000e800
abbrev c16_22 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_22 hosts17
def b16_22_0 := c16_22 17 0xa42f4642e01878063000807df00068979e6d8599202d38078d045d211744441091740c411667c04e1 0x2df072d5a090ea6c276cf39b5000000000000001dc00000000000000010a1096def7bdf0003b80000000009f149005d718bbf731438defd71f06238ce0fbfb74fa2167bdf692292445f0c62df43fe1c63000012800009400004a000013810fe742f6c631801cbc1178298280146a3112b1 (by decide +kernel)
theorem h16_22 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_22 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 3 b16_22_0)
abbrev t16_23 : Nat := 0xc4040fff23bf88efe1c3fc70ff1c3fcc0fe1fc007f001fc007f001fc007f001fc00ce00
abbrev c16_23 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_23 hosts17
def b16_23_0 := c16_23 13 0x238033101c3c038100403c78071c02bb2036440d901364203d040f4083d 0x1f8917f7bdef7be1dc1f6101084210843c800000000000000081eb518b52f66b03faa1c5fff1130105707be905c21e0c21082e119f4218400004a00000a41d00020e03e308000d8000dc2403c47494cb1 (by decide +kernel)
theorem h16_23 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_23 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440)] 4 b16_23_0)
abbrev t16_24 : Nat := 0xc40c0fff23bf08efc1c3fc70ff1c3fcc0fc1fc007f001fc007f001fc007f0033800ce00
abbrev c16_24 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_24 hosts17
def b16_24_0 := c16_24 15 0x470068e029e03c03810068035900d603c300f4e016b004fc10f1023c41075021d6000d 0x1f88f7f7bdef7c01dc1f6501084210803c800000000000000081eb506f63083c739ea1c00004beffbb795710c6507c4807ff400c210601a02802bffee8ffc41ef79240807717c070f836e9f9b40c2000371da84d84a404c7ce629062081af (by decide +kernel)
theorem h16_24 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_24 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820)] 4 b16_24_0)
abbrev t16_25 : Nat := 0xc41c0fff23be08ef81c3fc70ff1c3fcc0f81fc007f001fc007f001fc00ce0033800ce00
abbrev c16_25 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_25 hosts17
def b16_25_0 := c16_25 30 0x91a8af52113c835c26106d52140d9bd7f121840c8e00d1c054b078069c00c080260f7d005b2016807370169c03c604f09b617e402395086d121b4885d061740c5d11e7c04e1061af0c0419f0a001d 0x1fc1e083fff83ffe73a318d6207c0000420e800318b9ceac7ffffffdf00800000000015a000000003ff0000000000578000fbe000000000000000b14f8318b6efe5535b09f3ffdafc46bfbdef7c000ee0fb480842108001e73def800000000007f842100000000000f3d6a09cd61498ef6b43ffffef7fdf48be000025f7fd881bc14232f854f3bda10afdefb49149222f80060947fd6d969205706858080e800c2028121a0838184000027ffffdf00002ac00004e000425021ff77a3f806300107dd0f0533fde7ec038a20000251527cf198224c3ce629062081af (by decide +kernel)
theorem h16_25 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_25 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 4 b16_25_0)
abbrev t16_26 : Nat := 0xcc0c0fff233f08cfc1c3fc70ff303f0c0fc1fc007f001fc007f001fc007f0033000cc00
abbrev c16_26 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_26 hosts17
def b16_26_0 := c16_26 11 0xcc030f00e000580f0c03d3805ac013f102c40871011c4505d 0x2100000000000001e5f084d7f7bdef7c020eb1247789e90d60868707c4807ff400c210601a02802bffee8ffc410000000fff00c3fffffe300002f8000094204878005c570410186c3954b2 (by decide +kernel)
theorem h16_26 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_26 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(428,0x7b98d5a928398a418820)] 4 b16_26_0)
abbrev t16_27 : Nat := 0xcc1c0fff233e08cf81c3fc70ff303e0c0f81fc007f001fc007f001fc00cc0033000cc00
abbrev c16_27 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_27 hosts17
def b16_27_0 := c16_27 21 0xa42f46466018780670009a00201f7c001a61e79b6166480b4e01e341174605d14174444109174145d031044b9f1038404e1 0x7c1ee5aab921d4d84ed9e736a100000000000001e5ef800000000000020c0000000000000da12dbdef7be0006d00000000013eb1200bae3175ee56871bdfae3e8c4a19c1f7f6e9f442cf7bed2452488be18c5be87fc38c7fff42501c04800009400004a000025021ff77a3f7c6300210ba208a3ffffcfffe278280146c3112b1 (by decide +kernel)
theorem h16_27 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 t16_27 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(428,0x7b98d5a928398a418820),(296,0x7b9ac5a909398a418820)] 3 b16_27_0)
def hosts16 : List Nat := [t16_0,t16_1,t16_2,t16_3,t16_4,t16_5,t16_6,t16_7,t16_8,t16_9,t16_10,t16_11,t16_12,t16_13,t16_14,t16_15,t16_16,t16_17,t16_18,t16_19,t16_20,t16_21,t16_22,t16_23,t16_24,t16_25,t16_26,t16_27]
theorem level16 : ∀ h∈hosts16, Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 16 h := by
  intro h hh
  simp only [hosts16,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h16_0
  · exact h16_1
  · exact h16_2
  · exact h16_3
  · exact h16_4
  · exact h16_5
  · exact h16_6
  · exact h16_7
  · exact h16_8
  · exact h16_9
  · exact h16_10
  · exact h16_11
  · exact h16_12
  · exact h16_13
  · exact h16_14
  · exact h16_15
  · exact h16_16
  · exact h16_17
  · exact h16_18
  · exact h16_19
  · exact h16_20
  · exact h16_21
  · exact h16_22
  · exact h16_23
  · exact h16_24
  · exact h16_25
  · exact h16_26
  · exact h16_27

abbrev t15_0 : Nat := 0xfff03ffc0fff1c3fc70ff1c3fc70ff1fc007f001fc007f001fc007f001fc007f00
abbrev c15_0 := certify 10 P 0x3e01f00f807c03e01f00f807c01a9 15 t15_0 hosts16
def b15_0_0 := c15_0 240 0xda8bbf6cf909b67c7e5b37da2d9beb76c1260b60929dafe2fed7f1656babdcb5d5e7db517c4da8bda6cf90e367c851b37db4d9bed26c12653609309afe310d7f1806babe135d5ee9b517cada8be36cf90fb67c875b37dbad9bedb6c1266b60932dafe316d7f1896babe2b5d5f0db5a908dacbfa6d50a136a62e1b40ef8d9fef26c1d15360c681b5aebadad4856d520db6a850db414aada077d6c1e81b60e8acdda64c6ed32e38503c1c28200e2747c713a4638b6c01c5b621b5b0a0dad75e6d528736a9071b41690da0a566c1efb360f410dda6166ed32538502e9c281dce27446713a3d38b6b29c5b5fdb5b142dad8516d52afb6a943db41732da0b496c1f23b60f7ddb5b178dad8a26d52bd36a9581b41768da0b9a6c1f31360f921b5b18adad8bd6d52c1b6a95edb4177ada0bb56c1f35b60f98db5b190dad8c66d52c336a9611b41780da0bbe6c1f37360f9b03c03f800fa007c802d871aa6c38d776007a802d4d7066a6b8573005a746f4d3a37e699e7b34cf3eb7003b40165038d3281c7b5802c8d38e6469c9321b42990da1d9c01629c75314e3b989a4ccc4d26a61cf6d30e7b7af003740154cbab2a65d6ad802a863ca5431e729ff5194ffa955c0152649329324a948c544a462a651978b28cbc6a780299f93a4cfc9f2664ad9332574985f2a4c2f972531219298914f8017a00921202890901cec01238a3f11c52088d5bf446adfe6e0090de76886f3bc4313562189ad1077f2883bf9cbc011c54f70e2a7c87086d438436e1b87ef0dc3f8866ea7433753e3e00860e8a830745c17d3a60be9d505a80682d403c1305760982bd020d628106b1d2079883cc21e608f2a079483ca21e508f26079283c921e488f23079143c891e430f21479063cc80f6207b083d821ea80f5207a883d421e980f4a07a483d221e8c0f4507a243d0c1e850f4187a03ff11fe84ff417fa07fd 0x77fffff77994c4343bbffffdde64d10d0eef0fffff7799744343bbffffdde64d10d0eb3fffffbbccae21a1dffffbc43ffffdde6830e0aeffffffef229870577fffffbc89a1c15de1fffffef22e870577fffffbc89a1c1567ffffff7915c382bffff7887fffffbc907c17bfffffffc4a7c17bffffffe24de0bde1fffffff12ef05efffffff893782d9fffffffe257e0bffffbc43ffffffe28311111091eeeeeeeef72588888848f77fbbbbbbdcaa22222123d67ff777777b97c44444247bffff4443bbbbbbdd0622221435dfdddddec4b11110a1aefff77777b1544444286acfffeeeeef62f8888850d6fff9000211109a640dd419dfffffffc8b17eea0c95ffffff22c59ba832cfffffc8b146ea0c90000006ddddde6641888858b77ff7777a92c4442c5bbfffddddea551110b16b3ffffbbbbd4be222162dbffe4000cc86aad5037758877ffffff222a5fbbac4257ffffc88a966eeb10b3ffff222a51bbac424000001b3333555506221825dfffddde84b110c12efffff777a15444304acfffffeeef42f8886097fffe8887fff777a20c4343bbffffbbcc9621a1ddfffffeef32a8868759ffffffdde65f10d0effffd110ffffeef341870577fffff7912c382bbffffffde4550e0ab3fffffffbc8be1c15ffffa221fffffde483e0bdffffffe24be0bdffffffff12af05b3ffffffffc4bfc17fa76851e740da6f7077778000000003380000000049000000000933f77777804dfffffffe11f8111111109a000000001267eeeeef009bfffffffc2388111111109f3f77777804dfffffffe11f8000000084ffffffffe11ebc0888888857000000000933f77777804dfffffffe11c4088888884f9fbbbbbc026ffffffff08fc0000000427ffffffff08fa2044444442bcfddddde0137fffffff847e0000000213ffffffff847fe0000000215ffffffff847baf0222222217c0000000024cfddddde0137fffffff84710222222213e7eeeeef009bfffffffc23f0000000109ffffffffc23e8811111110af3f77777804dfffffffe11f8000000084ffffffffe11ff80000000857fffffffe11f744088888885f9fbbbbbc026ffffffff08fc0000000427ffffffff08ffc000000042bffffffff08fffc000000042fffffffff08f775e0444444433800000000499fbbbbbc026ffffffff08e20444444427cfddddde0137fffffff847e0000000213ffffffff847d10222222215e7eeeeef009bfffffffc23f0000000109ffffffffc23ff000000010affffffffc23ee8811111110bf3f77777804dfffffffe11f8000000084ffffffffe11ff80000000857fffffffe11fff8000000085ffffffffe11f774408888888679fbbbbbc026ffffffff08fc0000000427ffffffff08ffc000000042bffffffff08fffc000000042fffffffff08ffffc0000000433ffffffff08eea57d9ad33dd13780e0380fff41d01c0701ffe83a0380e03ffe0740701fff83a0380003e221f75ffa2780e0380fff41d01c0701ffe83a0380e03ffe0740701fff83a0380003e64778666f27800000000134000000002480000000049000000000921d950c841a7 (by decide +kernel)
def b15_0_1 := c15_0 240 0x90a99d476e32a3b712d1c853e8e42854707aea383d0da31290d1894067ddfb33eefb99e4460cf222867777733bbb9982a2ccc1515e5fc20a2fe10317dd49cbeea465f5b862fadc1121538090a9b8476e3723b71991c85508e42a04707b32383d79a4dfd0d26fce68eb113475821a345c0d1a2c668046834022d99fab1ccfd574679de433ceeb984700cc237ec60cf20306789982d5fcc16ae45fe8772ff43517f3b58bf9d925f81f32fc0f312320c0919046487b4d243da012186b090c33e4794a423ca4b91dec0c8ef5ec472e202397099a4dfe2d26fe968eb15b47588da345d2d1a2e168046cb4023459fab2ecfd58f679de8b3cef2584701ec2380760cf24b06790582d60ec16aff5fe87baff43bd7f3b6abf9dad5f81f7afc0f9d2320d2919061487b51a43da6d2186c290c3594794a8a3ca5251dec1e8ef607472e24a397105a4dfe8d26ff268eb1734758b1a345d8d1a2ea68046e34023699fab34cfd598679dea33cef49847024c2381060cf26306792982d614c16b085fe87d2ff43e17f3b70bf9db65f81f92fc0fc12320d891906a487b53243da912186c890c3624794aa23ca5491dec248ef610472e262397129a57996d2bcb16944c4b4a25bda3df86d1efa9681138b40895d8509d2c284cf6128d3b094635836fc2c1b7c75ff547affa9d523ba8691dd2948d500a46a79d22207691102147a174a3d0b3da579a8d2bccc6944c934a2629a3df98d1efc468113d34089c98509e4c284ea6128d830946a1836fd4c1b7e25ff54c2ffaa4123ba9891dd4448d505246a80922208891103c47a17923d0ba9a579aed2bcd56944cab4a264da3df9ed1efcd68113eb4089ed8509eac284f36128d9b0946c5836fdac1b7eb5ff54daffaa6523ba9e91dd4d48d506a46a82d22208e91104547a17aa3d0bcdade26ad6f11b6b789f35bc4d9b34a60d9a5166bebef35f5f11ae7c30d73dfe6b856b35c2af1b34a72d9a5316bebf3b5f5f7dae7c42d73e196b856fb5c2b5db34a78d9a53a6bebf535f5fa1ae7c48d73e226b857135c2b81b517b2 0x1dffffffdde65b10d0eeffffff7799544343acffffeef327886877f0877797ffff779a0c382bbfffffffbc8b61c15dffffffef22a870559fffffde44f0e0aeeef2fffffef235870577fffffff7916c382bbffffffde4550e0ab3fffffbc89e1c15dfeef2fffffef23a870577fffffff7916c382bbffffffde4550e0ab3fffffbc89e1c15fc21dde5fffffde48310d0eefffffeef3298868777ffffbbcc9a21a1dde1ffffeef32e8868777ffffbbcc9a21a1d67fffff77995c4343bb7887ffffbbccd621a1ddfffffdde65310d0eefffff7799344343bbc3ffffdde65d10d0eefffff7799344343acfffffeef32b8868777f7887ffffbbccea21a1ddfffffdde65310d0eefffff7799344343bbc3ffffdde65d10d0eefffff7799344343acfffffeef32b886877f086f10fffff779a0c382bbffffffbc8a61c15dfffffef22687057787fffffbc8ba1c15dfffffef226870559ffffffde4570e0aede21fffffef235870577ffffff7914c382bbfffffde44d0e0aef0ffffff79174382bbfffffde44d0e0ab3ffffffbc8ae1c15dfde21fffffef23a870577ffffff7914c382bbfffffde44d0e0aef0ffffff79174382bbfffffde44d0e0ab3ffffffbc8ae1c15fc21bc43fffffde483e0bdfffffffe253e0bdfffffff126f05ef0fffffff897782f7ffffffc49bc16cffffffff12bf05ede21fffffff135f05effffffff129f05efffffff893782f787ffffffc4bbc17bffffffe24de0b67fffffff895f82f7f7887ffffffc4ebc17bfffffffc4a7c17bffffffe24de0bde1fffffff12ef05efffffff893782d9fffffffe257e0bfc21bc43ffffffe28310d0eeffffeef3258868777fffffbbccaa21a1d67ffffff77997c4343bb4443ffffbbccd621a1ddffffdde64b10d0eeffffff7799544343acffffffeef32f8868777f4443ffffbbccea21a1ddffffdde64b10d0eeffffff7799544343acffffffeef32f886877f0868887ffff779a0c382bbfffffbc8961c15dffffffef22a870559fffffffde45f0e0aed110fffffef235870577fffff7912c382bbffffffde4550e0ab3fffffffbc8be1c15dfd110fffffef23a870577fffff7912c382bbffffffde4550e0ab3fffffffbc8be1c15fc21a221fffffde483e0bdffffffe24be0bdffffffff12af05b3ffffffffc4bfc17b4443ffffffc4d7c17bffffffc497c17bfffffffe255e0b67ffffffff897f82f7f4443ffffffc4ebc17bffffffc497c17bfffffffe255e0b67ffffffff897f82ff0868887ffffff8a0c4343bffffffffffffbbcd061c15fffffffffffffde48310d0eeffffffeef32d8868777fffffbbccaa21a1d67ffff77993c4343bffffbbcbffffbbcd061c15dfffffffde45b0e0aefffffff79154382acfffffef22787057ffff7797fffff7920f82f7ffffffff896f82f7fffffffc4abc16cfffffff127f05ffffeef2fffffff1419fedcba987654321045 (by decide +kernel)
def b15_0_2 := c15_0 161 0x174382aba1bfb5cc127ae608d5729e1ab94ef35bda7eaded38d6f0376b781a15b73faadb9f6d12e8de897455446d54a236a3d114ece88a74d4386aba1c34f50db42a86d9fb432027a1900d4f2791a793c733c51639e28ab4f0df0a786f6b3b6aba9db556ced446676a2193b04369d8214d74383cba1c165cc12c2e60941729e2cb94f0e5bda832ded3f96f0388b781bc5b73ff2db9fd912e8f0897470446d592236aa9114ee088a7684386b021c35610db43c86da1643202c2190140f2792c793c8e3c51681e28b20f0df1c786f863b6abf1db55d8ed447876a2343b043b1d821b974d1f0ba68de5d1adb2e8d6717337e0b99bd65be74f2df3a111382a489c13844c70822637d911e89488f43043937c21c9b78f312e07989563cab171e55850f178d078bc4e3b778b1dbbbf174d202ba68f95d1adfae8d6dd7337f2b99bf15be753adf3a7d1382b689c15344c70ca26384511e8a688f44b439380a1c9be4f312f27989713cab1b9e558bcf178e278bc693b778f9dbbc5d74d208ba69025d1ae12e8d7017337f8b99bfa5be7552df3aa11382bc89c15c44c70e226386911e8ac88f45443938221c9c08f312f879897a3cab1d1e558e0f178e878bc723b77911dbbc81a3127ed1892567ddf6b3eef4d9e444ecf220d677772b3bbb2d82a2bac151435fc205afe0fc57dd48abeea2b5f5b81afadba521536e 0x221a1ddfffffdde65310d0eefffff7799344343bbc3ffffdde65d10d0eefffff7799344343acfffffeef32b8868777ef10fffff7799cc4343bbfffffbbcca621a1ddffffeef326886877787ffffbbccba21a1ddffffeef3268868759fffffdde65710d0eeef10fffff7799b44343bbfffffbbcca621a1ddffffeef326886877787ffffbbccba21a1ddffffeef3268868759fffffdde65710d0efef1de21ffffeef341870577ffffff7914c382bbfffffde44d0e0aef0ffffff79174382bbfffffde44d0e0ab3ffffffbc8ae1c15dfbc43fffffde4730e0aeffffffef229870577fffffbc89a1c15de1fffffef22e870577fffffbc89a1c1567ffffff7915c382bbbc43fffffde46d0e0aeffffffef229870577fffffbc89a1c15de1fffffef22e870577fffffbc89a1c1567ffffff7915c382bfbc77887fffffbc90621a1ddffffdde64b10d0eeffffff7799544343acffffffeef32f8868777e8887ffff7799cc4343bbffffbbcc9621a1ddfffffeef32a8868759ffffffdde65f10d0eee8887ffff7799b44343bbffffbbcc9621a1ddfffffeef32a8868759ffffffdde65f10d0efef1d110ffffeef341870577fffff7912c382bbffffffde4550e0ab3fffffffbc8be1c15dfa221fffffde4730e0aefffffef225870577ffffffbc8aa1c1567fffffff7917c382bba221fffffde46d0e0aefffffef225870577ffffffbc8aa1c1567fffffff7917c382bfbc74443fffffbc907c17bffffffc497c17bfffffffe255e0b67ffffffff897f82f7e8887ffffff89cf82f7ffffff892f82f7fffffffc4abc16cfffffffff12ff05ee8887ffffff89b782f7ffffff892f82f7fffffffc4abc16cfffffffff12ff05fef1d110fffffff1418868777ffffff77996c4343bbfffffdde65510d0eb3ffffbbcc9e21a1dddde5ffffdde66b10d0eeffffffeef32d8868777fffffbbccaa21a1d67ffff77993c4343bbfdde5ffffdde6756fcedba987654321046 (by decide +kernel)
theorem h15_0 : Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 15 t15_0 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(65,0x39ac5a928398a418440)] 6 (merge b15_0_0 (merge b15_0_1 b15_0_2)))
def hosts15 : List Nat := [t15_0]
theorem level15 : ∀ h∈hosts15, Good 19 10 P 0x3e01f00f807c03e01f00f807c01a9 15 h := by
  intro h hh
  simp only [hosts15,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl
  · exact h15_0


theorem table : ∀ i j : Fin 15, bit t15_0 i.val j.val=true ∨
    (i.val < 8 ∧ j.val < 8) ∨
    (8 ≤ i.val ∧ i.val < 12 ∧ 8 ≤ j.val ∧ j.val < 12) ∨
    (12 ≤ i.val ∧ 12 ≤ j.val) := by decide

abbrev P65 : Nat := 0xf807c03e01f00f807c03e01f00

theorem pairIn : ∀ i j : Fin 13, i.val < 8 → j.val < 8 → P65.testBit (i.val*13+j.val)=false := by decide
theorem pairOut : ∀ i j : Fin 13, 8 ≤ i.val → 8 ≤ j.val → P65.testBit (i.val*13+j.val)=false := by decide

theorem part_indep {C : SimpleGraph (Fin 19)} {g : Fin 13 ↪ Fin 19} (p : Fin 13 → Prop) [DecidablePred p]
    (free : ∀ i j, i<j → P65.testBit (i.val*13+j.val)=false → ¬ C.Adj (g i) (g j))
    (inside : ∀ i j : Fin 13, p i → p j → P65.testBit (i.val*13+j.val)=false) :
    C.IsIndepSet (((Finset.univ.filter p).map g : Finset (Fin 19)) : Set (Fin 19)) := by
  intro x hx y hy ne
  simp only [Finset.coe_map,Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_image,Set.mem_setOf_eq] at hx hy
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  have ij : i ≠ j := fun e => ne (congrArg g e)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ij) with lt | gt
  · exact free i j lt (inside i j hi hj)
  · exact fun adj => free j i gt (inside j i hj hi) adj.symm

end OMA.TriangleCover

open OMA.TriangleCover in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro C ht _ alpha ha hb hc pair
  have done : Found 10 P C ∨ Found 9 0 C ∨ Found 13 P65 C := h15_0 C ht (Fin.castLEEmb (by decide : 15 ≤ 19)) (by
    intro i j adj
    rcases table i j with h | ⟨x,y⟩ | ⟨x1,x2,y1,y2⟩ | ⟨x,y⟩
    · exact h
    · exact absurd adj (ha _ _ x y)
    · exact absurd adj (hb _ _ x1 x2 y1 y2)
    · exact absurd adj (hc _ _ x i.isLt y j.isLt))
  rcases done with found | ⟨g,free⟩ | ⟨g,free⟩
  · exact found
  · exfalso
    apply alpha (Finset.univ.map g) (by simp)
    intro x hx y hy ne
    simp only [Finset.coe_map,Finset.coe_univ,Set.image_univ,Set.mem_range] at hx hy
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    have ij : i ≠ j := fun e => ne (congrArg g e)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ij) with lt | gt
    · exact free i j lt (by simp)
    · exact fun adj => free j i gt (by simp) adj.symm
  · exfalso
    apply pair ((Finset.univ.filter fun i : Fin 13 => i.val < 8).map g)
      ((Finset.univ.filter fun i : Fin 13 => 8 ≤ i.val).map g)
      (by rw [Finset.card_map]; decide) (by rw [Finset.card_map]; decide)
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
      obtain ⟨i,hi,rfl⟩ := hx
      obtain ⟨j,hj,e⟩ := hy
      have := g.injective e
      subst this
      omega
    · exact part_indep _ free fun i j hi hj => pairIn i j hi hj
    · exact part_indep _ free fun i j hi hj => pairOut i j hi hj
