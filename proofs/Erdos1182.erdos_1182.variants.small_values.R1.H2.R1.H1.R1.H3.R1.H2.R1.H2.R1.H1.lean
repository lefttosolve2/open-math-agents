import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @joshuaburkhart
-- H1 := ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 → (∀ v, C.degree v ≤ 7) → (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) → (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) → (∀ i j : Fin 19, 8 ≤ i.val → i.val < 13 → 8 ≤ j.val → j.val < 13 → ¬ C.Adj i j) → ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-! A finite covering argument. A labelled part of a triangle-free graph on 19 vertices is extended
by one vertex with neighbourhood S; inside S all old edges must be absent. For every template and
every S a checked instruction either embeds the 10-vertex graph into the complement, or exhibits
9 pairwise non-adjacent vertices (excluded by hypothesis), or maps all remaining edges into a
template with one more label. A relabelling of a template that keeps its edges carries covered
neighbourhoods to covered neighbourhoods, so each template lists generators of such relabellings and
only one neighbourhood per orbit needs an instruction. The covering framework follows the merged proof
of `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H2`, widened for hosts on up to 23
vertices (18-bit rows, 5-bit labels in exchanges). The search starts from the
13 labels the hypotheses describe (8, 5, each independent). -/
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

-- Either the graph embeds in the complement, or q vertices are pairwise non-adjacent.
private def Done {N : Nat} (n pattern q : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  Found n pattern C ∨ Found q 0 C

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
    if w.testBit 1 then closes q 0 k host lo hi (w >>> 2) else closes n pattern k host lo hi (w >>> 2)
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
    · exact Or.inr (closes_sound pass C l cover)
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
theorem level19 : ∀ h∈hosts19, Good 19 10 P 9 19 h := by
  simp [hosts19]

abbrev t18_0 : Nat := 0x47c00ff0047c011f03c1c00ff083e020f8083e2e0e047c011f0047c03de00f7803f000fc003f000
abbrev c18_0 := certify 10 P 9 18 t18_0 hosts19
def b18_0_0 := c18_0 17 0x1004d1002d0401502c1b0839310005081e308005002f30045f00841003bb00821004810031f00881f7803 0x8000005effffd68bad9865effffa0004bce7bc3180c317ffff8fff10ffdd596071505f0862d6d39dac63dffffb0044bf1043658322a9000015ffff3f03ff20bf01f00381f8320083e107c613fde867f28a3faf9429078556c69896bb9e4c25183dcc5a93af (by decide +kernel)
theorem h18_0 : Good 19 10 P 9 18 t18_0 := growS level19 (certifyS [(559,0x1f08b9ac5a928398a418820),(494,0x23073dac5a928398a418820),(362,0x2307b9ac52d28398a418820),(329,0x2307b9ac5a548398a418820),(230,0x2307b9ac5a92831ca418820),(197,0x2307b9ac5a928394c418820),(65,0x2307b9ac5a928398a418440),(32,0x2307b9ac5a928398a418801),(524,0x22c7b9b05a928398a418820)] 2 b18_0_0)
abbrev t18_1 : Nat := 0xc6c031b0036c383811c1c40c71031c20f8c838320e027c009f0011c1fc404f10103838ee083b820
abbrev c18_1 := certify 10 P 9 18 t18_1 hosts19
def b18_1_0 := c18_1 11 0xd019f0809102011060111141710c1bcc08300f01024850600d0808d 0xb748606760d0be252c92683c08c654e43bd12a2ba141f813c1a861f07ffff804b5a6ef817f6317d328a87008800ca0b7fe67a4df465000fffa200a20bbf1783d06101ca96990b2 (by decide +kernel)
theorem h18_1 : Good 19 10 P 9 18 t18_1 := growS level19 (certifyS [(560,0x2117b9ac5a928398a418820),(230,0x2307b9ac5a92831ca418820),(450,0x230789ac5a928398a41b820),(395,0x2307b9ab62928398a418820),(296,0x2307b9ac5a909398a418820),(131,0x2307b9ac5a928398a320820),(421,0x2307b8ac5a928399a418820),(32,0x2307b9ac5a928398a418801),(0x8b20b724e430d02,0x18b7a5b1829c220ca732020),(0x22e7a9895a202684a0,0x1c25442943d8b398041c1a5)] 1 b18_1_0)
abbrev t18_2 : Nat := 0x2c64031b0036c383811c1c40c79031820f8c838320e027c009f0011c1fc404f101038386e083b020
abbrev c18_2 := certify 10 P 9 18 t18_2 hosts19
def b18_2_0 := c18_2 17 0x180910108171c0314001901172000510c17800051180f6e083ce00304005020110090100485040090286b 0x41cdf4133fa718c433eac809d030c0000000f41c3b45fc1c0bb7842f083dfff3e00dd856f091e12f93c407b910aa96d674305862fb9f7bff1805107a588c080c032a014ffb78029d8ff00029002d9e18039e73dd197fffffe1004ff07bf90804b0600ad27920cb2 (by decide +kernel)
theorem h18_2 : Good 19 10 P 9 18 t18_2 := growS level19 (certifyS [(296,0x2307b9ac5a909398a418820),(131,0x2307b9ac5a928398a320820),(450,0x230789ac5a928398a41b820),(230,0x2307b9ac5a92831ca418820),(421,0x2307b8ac5a928399a418820),(0x20c8adc9390c340820,0x16c7a5b08a9c220ca732001)] 1 b18_2_0)
abbrev t18_3 : Nat := 0xcac032b003ec383811c1c40c71031c20f8c834320d027c009f00f1010c704f10103838ee003b800
abbrev c18_3 := certify 10 P 9 18 t18_3 hosts19
def b18_3_0 := c18_3 12 0x713530611101051114172000510c1766043483a34035f0600d0044100031 0x41c6e760a88630d800315d292e318a1b6137f28598000efff9f006f69ef380ff231852a7fd1904c18cb03f5c00fa2785f1dd3f1dfe31e07ff09fc2583b2083e473c31c2501cc91110b1 (by decide +kernel)
theorem h18_3 : Good 19 10 P 9 18 t18_3 := growS level19 (certifyS [(296,0x2307b9ac5a909398a418820),(163,0x2307b9ac5a9283986428820),(230,0x2307b9ac5a92831ca418820),(560,0x2117b9ac5a928398a418820),(450,0x230789ac5a928398a41b820),(395,0x2307b9ab62928398a418820),(32,0x2307b9ac5a928398a418801),(0x8b20b724e530d02,0x18b7a5b1829c228ce432020),(0x7b5c74954440cc2,0x23069dec590a37092a41820)] 1 b18_3_0)
abbrev t18_4 : Nat := 0x2ca4032b003ec383811c1c40c79031820f8c834320d027c009f00f1010c704f101038386e003b000
abbrev c18_4 := certify 10 P 9 18 t18_4 hosts19
def b18_4_0 := c18_4 12 0x7135371c039101b9011710c1706c23000310005104009080050220102009 0x4369b4bb68550cb81267850f14400381239948bbf83fe883d33daa0f5413432aa3677aeb134207fc7ef53e18c300099f8b5f18d1f3c2e07a0001dbf643f2884b46022167604cb2 (by decide +kernel)
theorem h18_4 : Good 19 10 P 9 18 t18_4 := growS level19 (certifyS [(296,0x2307b9ac5a909398a418820),(163,0x2307b9ac5a9283986428820),(230,0x2307b9ac5a92831ca418820),(450,0x230789ac5a928398a41b820),(0x7b5c74954440cc2,0x23069dec590a37092a41820),(0x20c8adc9394c340820,0x16c7a5b08a9c228ce432001)] 1 b18_4_0)
def hosts18 : List Nat := [t18_0,t18_1,t18_2,t18_3,t18_4]
theorem level18 : ∀ h∈hosts18, Good 19 10 P 9 18 h := by
  intro h hh
  simp only [hosts18,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact h18_0
  · exact h18_1
  · exact h18_2
  · exact h18_3
  · exact h18_4

abbrev t17_0 : Nat := 0xff0106c02170043c00ff003fc80e4103a020f047c011f0047c01d9006e8017c007e001f800
abbrev c17_0 := certify 10 P 9 17 t17_0 hosts18
def b17_0_0 := c17_0 19 0x31601b000d1081a2105420068601100b0280e4cc002863851004206170e46005406408085f00882043edce00b8071 0x49420e711ce718ffffffcc00005ff0000000002ab62f8c9f1540be400095556ea8c7e41fde0f3c218777e107220e85fffc5ff8843000209c3daed54f2c57ff88038201f17c04845ffd04f183fdf13ff28c3ffffff7ffbe2f8000215f7ea00f402157094876dff7d98c21318c631857ee69cc520c5ae (by decide +kernel)
theorem h17_0 : Good 19 10 P 9 17 t17_0 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(32,0x107b9ac5a928398a418801),(524,0xc7b9b05a928398a418820),(395,0x107b9ab62928398a418820),(0x1ee52462,0x1073dac5a548398a410c20),(0x1cd4a083,0x107b5cc5a909398a320820)] 2 b17_0_0)
abbrev t17_1 : Nat := 0xff0047c011f03c1c00ff083e020f8083e0e0e047c011f0047c01de0077801f0007c001f000
abbrev c17_1 := certify 10 P 9 17 t17_1 hosts18
def b17_1_0 := c17_1 17 0x7fb832005a5d00c200a82c1b1078620e4c8002881e30310200fac40028045f010822005402408031f 0x1183dcd62d2d214b8eba766edd7bdef7456a918e842062e94bd18fbfffec0012ef5d4a26e4585f1069a7c7ad15ffff8bff10ffdd596271505f18c5be9bfd20c3dffd3c1ff8e2f9fff40007e00043730342b8000015ffffef033f20be0c8041f1c3b184ff7a1a7ca2882301cc88948b1 (by decide +kernel)
theorem h17_1 : Good 19 10 P 9 17 t17_1 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(131,0x107b9ac5a928398a320820),(494,0x1073dac5a928398a418820),(524,0xc7b9b05a928398a418820)] 2 b17_1_0)
abbrev t17_2 : Nat := 0x81d0106c02170043c00ff4038880e4103a020f007c001f0007c01d1006c80174003e001f000
abbrev c17_2 := certify 10 P 9 17 t17_2 hosts18
def b17_2_0 := c17_2 10 0x30002e1c036001b080041e0d880190110220f0c042f80441 0x2f7be73806702fa1083a0473a06182f810be417863f41e585df2717c1f000007be00243e00f62ff37c107281ec619083df3fbe1063000042b041018693950b2 (by decide +kernel)
theorem h17_2 : Good 19 10 P 9 17 t17_2 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(0x20f5a841,0xf839ac52d28398a418440),(0x1ee52462,0x1073dac5a548398a410c20),(0x1cd4a083,0x107b5cc5a909398a320820)] 3 b17_2_0)
abbrev t17_3 : Nat := 0xff0105c02330043c00ff003fc80e81033020f047c011f0057401d9004f801ba007e001f800
abbrev c17_3 := certify 10 P 9 17 t17_3 hosts18
def b17_3_0 := c17_3 17 0x373f0f00c4206880151006a180842006883c311212200340840809db020be0110400164500880b9c01 0xc5ef8ae315f8bf4a10741cea10c7a0007ffffc55fffe0000a26acef8c6bb508be4fffedd8062ba42116a82dd3194441d36dce9630800038ac21e461800009defd3c2ef4c2cf840b05840c8bf80020a41effbe1afc63083bce8c29000617d29ca6fbce4c20f7358b5251af (by decide +kernel)
theorem h17_3 : Good 19 10 P 9 17 t17_3 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(524,0xc7b9b05a928398a418820),(395,0x107b9ab62928398a418820),(0x7352828c82,0x107b5cc5a9093986229020),(0x1ea725a820ca2384c0,0x105250c5bdcd08043214e6)] 1 b17_3_0)
abbrev t17_4 : Nat := 0xff003fc011f0047c00ff003fc00ff003fc60e067c019f0067c01fe007f801fe007f801fe00
abbrev c17_4 := certify 10 P 9 17 t17_4 hosts18
def b17_4_0 := c17_4 71 0xce00c1c2483845070620e0340f8281d853000a06d840d9281b190362a03d44079498061300a206744c0249804530062600a40cd4980250334a60064c00a9800d01bc2036640e4a8047b100e2011dc403480367005ce2019400127900017380023780373005d62016401ab802d7100aa0009338000b9f0000b9300117c00127f001ad802db0069e015ac02b3804d700776200e4015b8803500048c40005bc00087e00cbc0157804af0063e00a7c028f80781 0x81084606732d19407fff823000209e31a14abb19718c200000000057ffffffdfffc17f4211fc2412c5df7fff009be007fff0097ff000001041eef64e08c2c801fffffef8afbbf18b7102e2ff8000000410002053ffdffdc107fe0000020efc20004025ffffff80410002053fedfffc104000814f801bffb825ffc0000041fffc000004b0737d3784b15c00ffffff7c2cfe0241f45fd8bfe5f7818f7822fc6d1ff9c41c7700321efe388ffcc25befd8200f7fff005a0000fae4ff43100000f073ff0677dc4580712c00fffdf10fc1a0013ff8aafbf60803dfffc01680003f727fc178b83e15fdd1ff86fff06408afc21cf77a0004825fffe00b781ff800100ab9f8c201784df0000000002a801fffbe21f0096e7d3d10be00000003d7ffb0001e80003ee4ffc2d00000f073ff067bfef22c020abfff802dfd7c81007c2af7ca0d7bff10bffff802dfcfc81007e2adf801748f1926107314831041ae (by decide +kernel)
theorem h17_4 : Good 19 10 P 9 17 t17_4 := growS level18 (certifyS [(527,0xf839ac5a928398a418820),(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(461,0x107b5cc5a928398a418820),(230,0x107b9ac5a92831ca418820)] 3 b17_4_0)
abbrev t17_5 : Nat := 0x11f0047c011f03c1c00ff083e020f8083e1e0e007c001f0007c01de0077801f0007c001f000
abbrev c17_5 := certify 10 P 9 17 t17_5 hosts18
def b17_5_0 := c17_5 19 0x1ff00dfd01f5c13b06061005402c082c1ba070620f0c41c990005103c600fac40028045f00ce600cdc018f80881 0x4398ad187fd3ca57ec655d6cd2937d26f8516c2145ef0fdef8ca948629405280658ba31741ef6745a68c25dcb7ad7ffb00be02e6cdcdb0a620d34f8f5a2bffff17fe21ffbab2c4e2a0be10c50da3fb58c67ffd0001f80010dcc0d0af1e02ac41897ff3839dff022f83c00000000061fd7ca1403c2a8032a027490cb1 (by decide +kernel)
theorem h17_5 : Good 19 10 P 9 17 t17_5 := growS level18 (certifyS [(527,0xf839ac5a928398a418820),(494,0x1073dac5a928398a418820),(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820)] 2 b17_5_0)
abbrev t17_6 : Nat := 0x11f003fc011f0047c00ff003fc00ff003fd60e027c009f0027c01fe007f801fe007f801fe00
abbrev c17_6 := certify 10 P 9 17 t17_6 hosts18
def b17_6_0 := c17_6 68 0x3d735763d7356d3d7356a3d735693d735523d7354f3d7354e3d735463d735453d7354201c40ce8030f0e21e1a43c32878590f0aa1e1343c1c878350f05a1e074c00298061300a260124c0229803130052600640c5c818b50315a06274043c88071008ee021d44034802e7100ca000b9c0011bc0436802f3005d620164016b880550005cf80005c98008be02174016d802cf1009a00eec401c802b71006a000b780010fc041e802af1005a00a7c400e80781 0xf80021f0032e847bdf8c5be0065d08b9d1895d08f800dd8c1ee62d285b36c7c92fb6d418b7bddf3bf0ca1ce7291c522065fffc000083fffffff107bfff800112fffffffe20ffffffffe25f7bfff8002157ffffffe20ffffffffe25ffffffffff156f8041ec83d85f083a107fa100c3e000000107fffffc020ffc0000041df84000804bffffff0083fffffff00961fffc01ffe4187fe0000020fffe0000025fffff00000157bdf00c1ff845f8d83ff38838ee00643d000002bfc701ff984b7ffb0001e80003e2b941b0e7fe0c8000015efba0afce25fffffffc41f068004ffe2abffd8000f40001fff01d0bfee8ffc37ff8320000057def02bf2897c1000000005500007fc1fb0005ffc5f00000001ebffd8000f40001f05ca0e873ff06400000afbfef82bf20aa0000fffbfffff8000be0000fe37a104ab28e6107314831041ae (by decide +kernel)
theorem h17_6 : Good 19 10 P 9 17 t17_6 := growS level18 (certifyS [(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(526,0xe7c1ac5a928398a418820),(461,0x107b5cc5a928398a418820),(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820)] 2 b17_6_0)
abbrev t17_7 : Nat := 0xff003fc02330043c00ff003fc00ff1033020f067c019f0077401dd006f801be007f001fc00
abbrev c17_7 := certify 10 P 9 17 t17_7 hosts18
def b17_7_0 := c17_7 8 0xc38066b00d302a9032f0c1e201104021f98c01 0x107c00003a008c31507f01a803865087be2776ae8c3ee8165c9bf918480e77e4ef8a30f04a1e583df0be8c638c179bfcc60f7358b5251af (by decide +kernel)
theorem h17_7 : Good 19 10 P 9 17 t17_7 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(98,0x107b9ac5a928398a410c20),(32,0x107b9ac5a928398a418801),(527,0xf839ac5a928398a418820),(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(0x7352828c82,0x107b5cc5a9093986229020),(0x6a5c8384c0,0x107a12c5a9ae080a4188e6),(0x1c9394c418440,0x107a5ac5a9c8290e608062)] 2 b17_7_0)
abbrev t17_8 : Nat := 0xff003fc00ff00c0c00ff003fc00ff083f020fc77c01df0077c01df0077c01df007f001fc00
abbrev c17_8 := certify 10 P 9 17 t17_8 hosts18
def b17_8_0 := c17_8 136 0x5c80621c1443428864510c4a21614421a88545108aa212544292884c510a2a218544252884650071e01e0401a7807411066604cc40197807210063e01c440167806c11072604e444159812b10055e01a8441e1813c11074604e8409c28029f00d2220f8c41a981351105a604b44413981271004de0198441b181361105c604b844165813450258a0097c0328813250254a008fc0318812650246a20c6c098a81295024aa061b4a80073c02e0881b302362061b2f8006bc02d08186c9a0019f00b222074c08e8803d3102e6045c40c35bd00c36b0000b780561103c6047840c35ab008e28015f00aa2206ac40b58186aea0186cd00186b8c011a50027e014c408b281135102b60465408aa880f3021e206171280619eb8003bc02708185c26018678a000df009a20616ee80619c780619f000617170002fc0258810e50216a043540c2b5500c2d3b00c32ed0003f80471100f6041d7be018800d 0x25210632d2b28c7e00002dffffe16fffe00b77e008437f078216f87c11f83c10b7c0ff00023f0001f0dfc1f005bff06780108fffff803775cfdc16208a329000015ffff6f800259000015f24370068258000c29b777fea443200002bfffae00004b200002be00016f8402a9000015eff86a7c225e0003e4b020a61f8000c29b777fea443200002bbff0d50844bc0007ffffc7c020e0003efffa007c454c7f00624000057dddf8d8f0455fbfc0803bc0007ff1f005b8000f824084987e00030a6fddff8910c80000af3fc3540112f0001ffc7c016e0003fffeb230087ff09bff107c00005b51f80179000015ffffd17020157c00005aa3f802d200002be00012f000100000157bfd0642112c0001bff10fc00005bfff802dcf7c03a9c5a17ffbfdfcc209000015f24370068258000c296ff05f1883fdff3c610480000afc01b8c1a12ff9fe7cc209000015f77fe357a11570001f7ffc6801e89052e61d8000c297ff03f18837f1f7a5107ee00010ec80000af3fd357c112f0001f009028f222fed3b01841b0bc00bc80000affdff02c108abfff802dd980c8637f1f7e3107c0ff0bd0103b617c0169000015e80011f000100000157bfefe40112ffe0383e20fffe00b77fe38ec31d05f00018531fdffe4107fe0cff7fee1841200002bf006e016c4bff833fcffba610480000affe015c01d8abff066fe3f80220ffc19f37ef183b200002bd00023e0002000002afffe0000025f83e01d85fe0bfe07ffc19fd7fdf308240000579f008160045500006ffc43c290f5b7fe62631294a1084205ba7314831041ae (by decide +kernel)
theorem h17_8 : Good 19 10 P 9 17 t17_8 := growS level18 (certifyS [(527,0xf839ac5a928398a418820),(494,0x1073dac5a928398a418820),(460,0x107b1ae5a928398a418820),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(32,0x107b9ac5a928398a418801)] 5 b17_8_0)
abbrev t17_9 : Nat := 0xff003fc00ff0043c00ff003fc00ff003fc20f077c01df0077c01df007f801fe007f801fe00
abbrev c17_9 := certify 10 P 9 17 t17_9 hosts18
def b17_9_0 := c17_9 31 0x7b003cd006b900e8e01883b32138a0671502e2e00cd4119a503349066904cd0a19a0c3341466814cdc00ba90175022e9405d240ba14174182e8285d018ba000b4e0000b8c4010fc4200807c1 0x83bf2ec3908bfdff7e268400003e1ef861ca71f0b0126032ff88e24cc0b8be00000a45fd7058018570000215cfea0c2001825fff42301e04fffe09400004a0380010943ffffd9ff7230800309402fffc08c07000109c00004a03800084fffffbc0afc82f82e907439ff8328c638c179bfcc6108421084205d07314831041ae (by decide +kernel)
theorem h17_9 : Good 19 10 P 9 17 t17_9 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(164,0x107b9ac5a9283988518820),(98,0x107b9ac5a928398a410c20),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(527,0xf839ac5a928398a418820),(0x1a838cc228480,0x107b90c5a92d18820398a4)] 3 b17_9_0)
abbrev t17_10 : Nat := 0x8270106c02170043c00ff4036080e4103a020f007c001f0045c00d9002e80174007c001f000
abbrev c17_10 := certify 10 P 9 17 t17_10 hosts18
def b17_10_0 := c17_10 17 0x17cf01edfa060d96018800d04602054040980c146b1078603404104f8048102102025ec1010803ff 0x4000042008057cce6d6256c517f7bf08530868309d48398c939861f80001040008c20ffffef7c1f184100427ef7d5c9bb340c3bdeb93133e62f9083e74fbe9461ffffdfbfffd17e000614f7bc10f8010afe00e3e00f822ff880aef040e8be86741020a43cc627314831041af (by decide +kernel)
theorem h17_10 : Good 19 10 P 9 17 t17_10 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(0x1cd4a083,0x107b5cc5a909398a320820),(0x1eb829a9720a2384c0,0xa5a12c7c1ae08044194e6)] 1 b17_10_0)
abbrev t17_11 : Nat := 0x17f003fc017f005fc00ff003fc00ff003fd608027c01fe007f801fe007f801fe007f801fe00
abbrev c17_11 := certify 10 P 9 17 t17_11 hosts18
def b17_11_0 := c17_11 26 0x210e8221d0243a0287403f1803c700bc600f8c00f3802fb009f60127d003c84079040f2041e4043c880794007a200f4201e8203d0207a020f7fc0180601 0x800009400004a0000250bbf9f8dde8463013fcdc9e13f3e00802112ffe00003707c6107ffa00c3ffa840a17055f000235fb03fe0fc00f7809bfc430c000740006c0006c0006ffdc00037ff841ec97fe17fe0084a0ffc25000012800009400004a84217b737af4c65294a5294a45d07314831041ae (by decide +kernel)
theorem h17_11 : Good 19 10 P 9 17 t17_11 := growS level18 (certifyS [(197,0x107b9ac5a928394c418820),(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(98,0x107b9ac5a928398a410c20),(65,0x107b9ac5a928398a418440),(526,0xe7c1ac5a928398a418820),(461,0x107b5cc5a928398a418820)] 4 b17_11_0)
abbrev t17_12 : Nat := 0x307003fc011f0047c00ff003fc00ff403e160e027c009f0027c00fe003f801fc007f001fc00
abbrev c17_12 := certify 10 P 9 17 t17_12 hosts18
def b17_12_0 := c17_12 29 0xe1c28f00c4216ce80306b0b00f0e01c988005803c62018408f0831a50631b014044270830ad3003a011ec01f5c00050005c98008be041740420802db8002a00a7c04c080781 0x7ffbf7e5ffec5f252952507400636b5ab5cd6e017c2952d611abf0cbffe041a08342f8831d3e3d80affffc7ff887feeb8b130a22f8003096048bbf27fe0137fff7fff009bbfcfc8f7122bffc030000000be80e1b8457147ffff73ffe8abdef805cffca2f829b47fe6134fff70003f00021ba01b15ffe0ce000029000012f7bc0afca25ffc200001ff8be0effffffc00184003fc01ce37a084a730e6107314831041ae (by decide +kernel)
theorem h17_12 : Good 19 10 P 9 17 t17_12 := growS level18 (certifyS [(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(461,0x107b5cc5a928398a418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820)] 2 b17_12_0)
abbrev t17_13 : Nat := 0x41d003fc02330043c00ff003fd00e21033020f027c009f0037401d9006e801ba003f001f800
abbrev c17_13 := certify 10 P 9 17 t17_13 hosts18
def b17_13_0 := c17_13 11 0x11e01860112066620044248a1280a408800901022010fc8004803ff 0x5ff80031782818d29cc94756da0ca105b4da75c2b8800e12a8fec610000b00fffe8c3bfe3a6ef4c2b849d2077f0f061e00c5db0bfe17ebf812fde20aa7fb48f08c61cc627314831041af (by decide +kernel)
theorem h17_13 : Good 19 10 P 9 17 t17_13 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(98,0x107b9ac5a928398a410c20),(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(0x20d52081,0xd7ba0c5a12a398a118880),(0x1aa820e3308a0,0x87b94c5b5301880439825)] 1 b17_13_0)
abbrev t17_14 : Nat := 0xff003fc02170043c00ff003fc00ff103a020f067c019f0067c01dd006f801fc007f001fc00
abbrev c17_14 := certify 10 P 9 17 t17_14 hosts18
def b17_14_0 := c17_14 16 0x5c8078700cce01870054c05a1c0b481c78618d1110a1827406408085f00882025ec024098c01 0x108000f8b9e15c1e00020e80230be1fff64171e318e8404e7f93c31800308039f039a0ffc900c3ff1b478376e2f83ffe705a024610001174beb8b3000613ffffffdffef8be0000857bfa843df8c5503fc4840007c637cebaa6fdbecc20f7358b5251af (by decide +kernel)
theorem h17_14 : Good 19 10 P 9 17 t17_14 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(527,0xf839ac5a928398a418820),(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(0x1cd4a083,0x107b5cc5a909398a320820),(0x1a9720e2304a0,0x107a12c5a9ae1040419cc5)] 2 b17_14_0)
abbrev t17_15 : Nat := 0x82d0106c02170043c00ff4034880e4103a020f007c001f0045c00d9006c80174003e001f000
abbrev c17_15 := certify 10 P 9 17 t17_15 hosts18
def b17_15_0 := c17_15 31 0x1a060d8002b2c032001208104400c81301021020f0cc0c3d80901058570311c4202807011078640e8e01a5820b70090240044401890019010be011060008c000504012020841080803ff 0x445320f919f230cdaf9d67b9c8bf40cff3a16268c7013ffec9a147c1fb681f0945fcbf1ff61efff80006fdefcf65064e2fd901b219cffffe007fec64192104def835f37f0217c0001f46c98d90ff77c207240f05fffffdff8821f7ffef784d0c40e7bfdf146380018537fbf8dbe9c55001fe802013dff7fffff44f00007fd880d8c200008575fb047df1455ff002000002af1449e6841d8be000013efdb107df20ae77765f10c51cc627314831041af (by decide +kernel)
theorem h17_15 : Good 19 10 P 9 17 t17_15 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(0x1ee52462,0x1073dac5a548398a410c20)] 1 b17_15_0)
abbrev t17_16 : Nat := 0xff003fc00ff0040c00ff003fc00ff003fc20fc77c01df0077c01df0077c01df007f801fe00
abbrev c17_16 := certify 10 P 9 17 t17_16 hosts18
def b17_16_0 := c17_16 21 0x10786061b4a800f4c40b58013f401e2403c42078820f1021e2023c40238a0075200ea101d4103a81075010ebdf00c42008800d 0x3fe180b070322f83e5dbe3538ae10681a02002bffec9ffc41ef78e41007417c00004a00042501c0701c210e364fed030e8002060001540006c0003a0003600036000378521eb6fdcc4c610840000002bd084210842059a7314831041ae (by decide +kernel)
theorem h17_16 : Good 19 10 P 9 17 t17_16 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820),(98,0x107b9ac5a928398a410c20),(32,0x107b9ac5a928398a418801),(527,0xf839ac5a928398a418820)] 4 b17_16_0)
abbrev t17_17 : Nat := 0x43c003fc02330043c00ff003fd00c31033020f027c009f0076401d9006e801ba003f000fc00
abbrev c17_17 := certify 10 P 9 17 t17_17 hosts18
def b17_17_0 := c17_17 6 0x62c031002a18014021f8001f4c59c01 0x128a8310fe52c635d5f3bc866517ca508397e74e067022be10728c637bf4ddecc60f7358b5251af (by decide +kernel)
theorem h17_17 : Good 19 10 P 9 17 t17_17 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(98,0x107b9ac5a928398a410c20),(32,0x107b9ac5a928398a418801),(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(0x8394918440,0xe7c1ac5a548398a408062),(0x72a09394c4,0x97a9ac5ba08290e618820),(0x7352828c82,0x107b5cc5a9093986229020)] 2 b17_17_0)
abbrev t17_18 : Nat := 0x83c0106c02170043c00ff4030c80e4103a020f007c001f0045c01d1006c80174003e000f800
abbrev c17_18 := certify 10 P 9 17 t17_18 hosts18
def b17_18_0 := c17_18 19 0x1002460030e1c034004ac00341002a1001048e6012040280903a38061f00e6c107988031010be200740220c0011 0xfffff08020155ef7c5ef8be05f2741d0839d02ef83fffe80000bf07c02017a000c7d8c005a38fa2ff8c5cffba000610fba7f71426f81a17c7e13775f422a6fd45f05deffddf0a27bf2e329e68b7cf79659a4781840000148841ff37fe0861000005200010a618777b10f8218c10129071a4cb0 (by decide +kernel)
theorem h17_18 : Good 19 10 P 9 17 t17_18 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(0x1ee52462,0x1073dac5a548398a410c20),(0x1cd4a083,0x107b5cc5a909398a320820)] 2 b17_18_0)
abbrev t17_19 : Nat := 0x707003fc011f0047c00ff003fd00f8403e160e027c009f0027c00fe003f801f8007e001f800
abbrev c17_19 := certify 10 P 9 17 t17_19 hosts18
def b17_19_0 := c17_19 13 0x6c80300b02186343072860ad031030001410368045f0108200d6c063d8029f 0x3a9495a80b4fc65e8001077e0f0c20effc1000201843fffbfff0057ffffe200042af7ffef06de38be2ea41a0e7ffff680000aa0000057dee82c0289607415f0900f0c685dbf821f82301ca88988b1 (by decide +kernel)
theorem h17_19 : Good 19 10 P 9 17 t17_19 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(461,0x107b5cc5a928398a418820),(329,0x107b9ac5a548398a418820),(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(131,0x107b9ac5a928398a320820),(0x729a9820e2304a0,0x87a92c5b9b01040419cc5)] 2 b17_19_0)
abbrev t17_20 : Nat := 0x455003fc02330043c00ff003fd00aa1033020f027c019b0037401d9002f801ba003f001f800
abbrev c17_20 := certify 10 P 9 17 t17_20 hosts18
def b17_20_0 := c17_20 5 0x62c030c01220044021fd9c01 0x600000007faf18e491003348800cb01006fc861c8c68c638c179bfcc60f7358b5251af (by decide +kernel)
theorem h17_20 : Good 19 10 P 9 17 t17_20 := growS level18 (certifyS [(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(0x8394931441,0xe7c1ac5a548394c418440),(0x72a0939060,0x97a9ac5ba08218a700823),(0x7352828c82,0x107b5cc5a9093986229020),(0x20a398a418820,0xa7b9ac5c12831c8510c01)] 2 b17_20_0)
abbrev t17_21 : Nat := 0x82b0105c02330043c00ff4035080e81033020f007c001f0055400d9004d800ba007c001f000
abbrev c17_21 := certify 10 P 9 17 t17_21 hosts18
def b17_21_0 := c17_21 10 0x13cfa3c0342002224140a808800d041f608aec082f80441 0x717be2b9c53a3080000008002b1952950a550ecb8cb17fbe17fc11677fff83a007c5f7bf4f977f18b3fd1047e102bf520742fe0008290410186a3950b2 (by decide +kernel)
theorem h17_21 : Good 19 10 P 9 17 t17_21 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(0x83d6a29062,0xf839ac52d283988510c20),(0x7352828c82,0x107b5cc5a9093986229020),(0x20e7b56952083,0xe6c1ec4a16a398a320820),(0x7ae0a6a5c8384c0,0xa5a12c7c1ae080a4188e6)] 1 b17_21_0)
abbrev t17_22 : Nat := 0x8270107402330043c00ff4036080e21033020f007c001f0055400d9002e801b2005d001f000
abbrev c17_22 := certify 10 P 9 17 t17_22 hosts18
def b17_22_0 := c17_22 22 0x10800d34036000a60054041081c1b2010a8321e01b190333201020827c04088048110012027ac107d804412009240024088080501 0x1084d82b9fe05b4a5061982730c3ef8021e9bfe1840840208ba010cbd9d971a20979f06ba218842fff9e005fdceb51262642f83c00000213420ae995f38570c2140a67f5463800105203d7f1f3f7a6155fdff800804fff83c0bf820583a3f785f07efe173e315c1b000220fc23087e3ff800f8aee87fff00027c0122047518ab1 (by decide +kernel)
theorem h17_22 : Good 19 10 P 9 17 t17_22 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(0x7ba0d5256828c41,0xd73e0c4254b3986428440)] 1 b17_22_0)
abbrev t17_23 : Nat := 0x817010f002330043c00ff403a080c31033020f007c001f0036401d1002e801b2005d0017400
abbrev c17_23 := certify 10 P 9 17 t17_23 hosts18
def b17_23_0 := c17_23 15 0x10f00d0800a00611081a200540802883c34061e224240879809db040be01104101082101 0x1000001400350c250839ac73e05dffffff7fff00c3dff77f8010558000108060f0636b9c18f460ec6307deffbdf0a21ffedd6ef8d187fbe392422e05f8434e27bb38b3e102c1610302fc000c29ffffff0000017c3ce6c63f7c6308041ac27418ab1 (by decide +kernel)
theorem h17_23 : Good 19 10 P 9 17 t17_23 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(0x7352828c82,0x107b5cc5a9093986229020),(0x20b725a820ca2384c0,0xb7a50c829cd08043214e6)] 1 b17_23_0)
abbrev t17_24 : Nat := 0x855010f002330043c00ff402a880c31033020f007c01170036401d1002e801b2001f0017400
abbrev c17_24 := certify 10 P 9 17 t17_24 hosts18
def b17_24_0 := c17_24 6 0x31601c02ab10012010fc1004803ff 0x12631d2a0213f19ff05b4db75c2cfe301c323ff431879cd8d3ef8c61773a5e90c524c227314831041af (by decide +kernel)
theorem h17_24 : Good 19 10 P 9 17 t17_24 := growS level18 (certifyS [(0x729e9394c4,0x104a9ac5b9e8290e618820),(0x7b94918440,0x1073dac5a548398a408062),(0x7352828c82,0x107b5cc5a9093986229020),(0x20b398a418820,0xb7b9ac8292831c8510c01)] 2 b17_24_0)
abbrev t17_25 : Nat := 0x20e3003fc011f4047000ff003fc00ff003fc60e067c019f0067c00fe003f800fe0077801de00
abbrev c17_25 := certify 10 P 9 17 t17_25 hosts18
def b17_25_0 := c17_25 25 0x668031073620e8c0cd8819990332a2063c04c6818b90316a0627402408047b80012021e4023bc0005010ea00bcc01b5805f3008bf00204015b88011 0x20c947cca219433e8fffe04225ff4292e93fc8be0ffffff004dff80000083fff63ffe09600040a43ef7842ffc030ffc000004107ffe0000015fbfee874128abbff84b72f782f8000097000014ffb0000041000012e000029efb80afce26ffc0007c41b0586147c22a8057ec106451af01372084bff941df7b6217c1e0000020003082301ca86988b1 (by decide +kernel)
theorem h17_25 : Good 19 10 P 9 17 t17_25 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(197,0x107b9ac5a928394c418820),(131,0x107b9ac5a928398a320820),(98,0x107b9ac5a928398a410c20),(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820)] 3 b17_25_0)
abbrev t17_26 : Nat := 0x8360107402330043c00ff4032480e21033020f007c001f0055401d1002e801b2005d000f800
abbrev c17_26 := certify 10 P 9 17 t17_26 hosts18
def b17_26_0 := c17_26 12 0x420034045d1e018800d4002a0120441e1880218076601104021f80501 0xd5b343e609e175f3806722b745f21081214459463ffffffeffff863dffffb6000617f77c4a2471d45f8474d3a5c60b3fdffc00004d800059348fe463083ffe640000c3fdf849e7c62bc0122047518ab1 (by decide +kernel)
theorem h17_26 : Good 19 10 P 9 17 t17_26 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(0x20e5a440,0xe7c1ac4a968398a418022),(0x1ed52081,0x106b9ec5a12a398a118880),(0x20f7356a4a0a320820,0xf835cc52d093986229001)] 1 b17_26_0)
abbrev t17_27 : Nat := 0x8170115402330043c00ff403a080aa1033020f007c009b0017401d1000f801b2005d001f000
abbrev c17_27 := certify 10 P 9 17 t17_27 hosts18
def b17_27_0 := c17_27 14 0x61c031004a0f06c048081821108122281408ab8117b040be0110400155a01010803ff 0x124c7f19652b063fc3fef41ee006363d00bc0fc1000000ef7ffb68ffd185fee8147b111917c21ff7fbf7be3081f9f53d014590000582c2ee8638001853fffd3e308022faff3dff87e86741020a43cc627314831041af (by decide +kernel)
theorem h17_27 : Good 19 10 P 9 17 t17_27 := growS level18 (certifyS [(0x7b94931441,0x1073dac5a548394c418440),(0x7352828c82,0x107b5cc5a9093986229020),(0x82dea725a820ca2304e0,0xb5250c83dcd00443214c7)] 2 b17_27_0)
abbrev t17_28 : Nat := 0x8470107402330043c00ff402e080e21033020f007c01170017400d9002e801b2005d001f000
abbrev c17_28 := certify 10 P 9 17 t17_28 hosts18
def b17_28_0 := c17_28 16 0xc58064021418a08108151486020848199880110423e0140500088217b1178e092040804803ff 0x251d07398e738c7ffffaf8bbf28c6ffa016c3d9e6eb74de6817d21169b1d5816f7df005a28f4308416d36bd70ae30850291ff5186000614dfec136fa5157fdff402f09b9d00e250f482f8a03b6e216459ffffff83ff00c28674101ca43cc627314831041af (by decide +kernel)
theorem h17_28 : Good 19 10 P 9 17 t17_28 := growS level18 (certifyS [(0x20f5a9c9394c418440,0xf825ac52dc8290e608062),(0x20b7a9a830ce2204a0,0xb5390c83d2d10c0131c85)] 1 b17_28_0)
abbrev t17_29 : Nat := 0x84d0105c02330043c00ff402c880e81033020f007c01170017400d9004d801b2003e001f000
abbrev c17_29 := certify 10 P 9 17 t17_29 hosts18
def b17_29_0 := c17_29 6 0x3160183c1b009020417c0220803ff 0x1d283f04c189632f0000f882510be080051642fe065c00105386740f9ca43cc627314831041af (by decide +kernel)
theorem h17_29 : Good 19 10 P 9 17 t17_29 := growS level18 (certifyS [(0x20f5a9c9394c418440,0xf825ac52dc8290e608062),(0x1cd82d28398a320820,0xb7b5cc8290931c6229001),(0x20e7b569520c520c41,0xe6c1ec4a16a394c320440)] 2 b17_29_0)
abbrev t17_30 : Nat := 0x81e0115402330043c00ff4038480aa1033020f007c009b0017401d1004d801b2005d000f800
abbrev c17_30 := certify 10 P 9 17 t17_30 hosts18
def b17_30_0 := c17_30 13 0x43c036083680114041081457206662008480248210101022010fc1002803ff 0x2931be44f4851841194093804f7fffff61f04232efc003501fd0bfbef1c2020782f8036d3a9d68ae30ffe1d981c1860000000ec107441ffbbf18fbe3176c3ff85f800005286741020a43cc627314831041af (by decide +kernel)
theorem h17_30 : Good 19 10 P 9 17 t17_30 := growS level18 (certifyS [(0x20d5a080,0xd7ba0c4292b398a018824),(0x7b94931441,0x1073dac5a548394c418440),(0x1ab820e3308a1,0x87b96c6a93018824398a0)] 1 b17_30_0)
abbrev t17_31 : Nat := 0x101003fc00ff003fc00ff003fc00ff003fd00fe3fc00ff003fc00ff003fc00ff003fc01fe00
abbrev c17_31 := certify 10 P 9 17 t17_31 hosts18
def b17_31_0 := c17_31 187 0x100c6c058cc038b0171300a6c054cc03c30178300e8c05d0c03930172300f8c05f0c03d38069602d26016580ac9017a30096c052cc0363016c300b8c0570c0353016a300b4c0568c03470168b00ece0179c03738065602ca6015580aa9804d6029a405d880af1016e3008ec051cc03330166300acc0558c0273014e202c96013380a658062e02a56010fc030f8051f0093e0117803c700f8200e9c03d0c019b0133200e5c03c88038f00f1200d9c03b0c01cb0139200d6e00ad80959006ae01d4600f1809e1803a60274401a780749803e7006ac04d4c016b012d2027c6009d809390066e01cc600d9809b1802e6025c600b38032f00e530065c04aa8031f00e330047e00c78098d8029f004bc00f3802e700bc201b86006d808d9003ae00b5c02e8806d10039e00b3c02e4806c9801d6023a400dd802eb80176022e400db802b700b6201ac60079808f1011ca006bc0157805a900d520067c014f8059900d33002dc045ac009f8019f002be003d80879001ee005dc013b804f100ae2019c400778016f004de013a402b480669001be0057c012f804d900ab201966002fc006f000fe011e4005f8013f0047e012e4029c806398007eff00e0200c0005 0x2001c25ffcf4ba0122a8000218598bf00fc00384b93d32a14896000087ffec00020800021fffeff008200008781f0871d00aa00000001ffdfff000025f77e3006e000087b00005a00008700b1d007a124a1403d000e12ed34aa85225800021ec00016800021ff82ff0082000087b00005a000087ff0601d10c00010f7be106383157801005bff0047bff8801b800021ec00016800021fbfc016800021be1c7c01ef00200b7fe008c1d141807a001c25ea69550244b000043d80002d000043f7f802d000043ff0402e087ebffe17800021ffffc0bfc22afa0000b780017efef8abffe04010897e00002dffffe16fffe00b6fc0006ae0f85f200002bfffedf0004b200002bf602dcf5c4b000e129fbe300841200002bfffae00004b200002be00016f8402a9000015f7f809fce2580002161ae4590fe0472e1880070953df1004209000015e7f80a04e25800021fffeff008200008401587fc88a4000057def7814f1c55effc200dc00010fdfe00b400010dffe4000f41d920807a001c254f7c4010824000057bfe02803896000087eff005a000087fffe05b10ecbef82f200002bffffa0a0462a80fff85ec3f782d200002be00020a0042afffa0004225800021fbffe16fffe00b73e0006ca0fc5fff8323e00857ff067d40b7bd712c00384abef8003107fe0c8f80215ffc19fffadf0044bff8323e00857ff067bdff029d38aa0000847eb92e83ff000231fd3bb072001c255f7c001883ff0647c010affe0ceffa0a78e25800021000000f422d83e005fff0647c010affe0cffffeb7c01157fe0c8f80215ffc19500423000043c0003f800055fff8000804bfffc016effea1593eb0be001c255f7bff2083e07ffc191ef882bf03ffe0cfffd6f7c425f81fff0647be20afc0fff833ffffadef8855f03ffe0c8f7c415f81fff067800082a008abfff80000097e0fffb64fc42f9000015b7fff0b7c0fff8323df1057e07ffc19d00040a8022a9f490abc36fb3180000000000ae1084210840a607314831041af (by decide +kernel)
theorem h17_31 : Good 19 10 P 9 17 t17_31 := growS level18 (certifyS [(494,0x1073dac5a928398a418820),(461,0x107b5cc5a928398a418820),(428,0x107b98d5a928398a418820),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820)] 6 b17_31_0)
abbrev t17_32 : Nat := 0x8690115402330043c00ff4025880aa1033020f007c01930055400d9004d800ba001f001f000
abbrev c17_32 := certify 10 P 9 17 t17_32 hosts18
def b17_32_0 := c17_32 6 0x30e0188021100320a044021f803ff 0x93950033c6578ce30001b087c2b8000383beefc61ffffff6081e0c286741038a43cc627314831041af (by decide +kernel)
theorem h17_32 : Good 19 10 P 9 17 t17_32 := growS level18 (certifyS [(0x83d6a29062,0xf839ac52d283988510c20),(0x7b94931441,0x1073dac5a548394c418440),(0x7ae0a39820,0xa5b9ac7c12831ca418801),(0x7352828c82,0x107b5cc5a9093986229020)] 3 b17_32_0)
abbrev t17_33 : Nat := 0xdf0037c383811c1c40c71031c20f8083e020f867c019f0011c1dc70071c01b8206e081b820
abbrev c17_33 := certify 10 P 9 17 t17_33 hosts18
def b17_33_0 := c17_33 12 0x4c7c603dbe3a0191417e70060323470f98141f2004203404038080c21 0x588a63f8fff0bab1a6f5baec62f94e58005fffe31f12be3262e4c31a76a16bc1178197b6ef73a4b745f06f0e78912146393cd1783bff8d933d28a22003701c3ad8b62782301cc97110b1 (by decide +kernel)
theorem h17_33 : Good 19 10 P 9 17 t17_33 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(527,0xf839ac5a928398a418820),(395,0x107b9ab62928398a418820),(131,0x107b9ac5a928398a320820),(421,0x107b8ac5a928399a418820),(230,0x107b9ac5a92831ca418820),(0x2077998458d4248500,0x7339a41882083cac5a928)] 2 b17_33_0)
abbrev t17_34 : Nat := 0xf7003ec383811c1c40c71031c20f8083e020f867c019f0071c01c70031c1138086e001b800
abbrev c17_34 := certify 10 P 9 17 t17_34 hosts18
def b17_34_0 := c17_34 25 0xfcf4e807c204c8e0da0005201824503c80309200d0402220f0c41b1880112061e2001401b9803cb00a02203ac100280c81018420507c802090031 0xdef7ce355a9861084bbe340610c39c3f368e0d0b77ffb0003d07e40fc1ef7f7c0d7821563f385e0edf07f9c1d3a418e31dce47ff105f8c5e7ba0b44c6307bfff04026854e0c3c609e03ffa014c4d157cc0bf83efefe112f800007e2093c0f000dee861cdfb415c7c817c00017ff10e4017d940322cfc2007ffc0806104bfbe06bc10c31f982f076008001782e01c692190b1 (by decide +kernel)
theorem h17_34 : Good 19 10 P 9 17 t17_34 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(32,0x107b9ac5a928398a418801),(164,0x107b9ac5a9283988518820),(230,0x107b9ac5a92831ca418820)] 1 b17_34_0)
abbrev t17_35 : Nat := 0xcf0033c383811c1c40c71031c20f8083e020f867c019f0011c1c470771c01b8306e0c1b830
abbrev c17_35 := certify 10 P 9 17 t17_35 hosts18
def b17_35_0 := c17_35 19 0x11f30f31e1804c12282e8003470d1a002154147c700c900081c1b0401a40cec0a0f80c2100e020340402909004d 0x8e6d73bfe7859033c11ba03746352902e0bdc18c3e00000200055bb6f24ba39717f08308b81228fffc0006edd75ee18bb30c7ffc400c7261b7443f7e3278a8f13c1fa7fa30b26067bc18f841e800df80398020f3fbe8a3fc78592984d7070f385d0a20918600ab811840e110c919d0b0 (by decide +kernel)
theorem h17_35 : Good 19 10 P 9 17 t17_35 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(421,0x107b8ac5a928399a418820),(164,0x107b9ac5a9283988518820),(527,0xf839ac5a928398a418820),(395,0x107b9ab62928398a418820),(230,0x107b9ac5a92831ca418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801)] 2 b17_35_0)
abbrev t17_36 : Nat := 0x11f0037c383811c1c40c71031c20f8083e120e027c009f0011c1dc60071801b8206e081b820
abbrev c17_36 := certify 10 P 9 17 t17_36 hosts18
def b17_36_0 := c17_36 22 0x6a4e31c76603dbf3c01960052302f00055000aaa3e3e38060705c10068033b000426e200420140402bd8017f0120202084809d8008d 0x400fce90c020ba20c2316d23166b0a6f3bf4c6308d0ad7d5c31061ce02835b16c5b0001b003e00bf3aeef4002805f6ea8df0c3998631da83179a17463f0000030002ad77a83db4df0bf1783d0711918c60e01dea080d0c7001ff743f147f4fefe0109b3fffcc01f9f02eff3a4d0c227b990039d209e0d00041a400184061b84541c8b0 (by decide +kernel)
theorem h17_36 : Good 19 10 P 9 17 t17_36 := growS level18 (certifyS [(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820),(329,0x107b9ac5a548398a418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820)] 2 b17_36_0)
abbrev t17_37 : Nat := 0xdb0033c383811c1c40c71031c20f8083e020f867c019f0011c1d470471c00b8306e081b820
abbrev c17_37 := certify 10 P 9 17 t17_37 hosts18
def b17_37_0 := c17_37 12 0x1882824448a0bc00052281ea818c1008a00110c00a03c040a0f9032f 0x2342507e77f6187386d84542916c0006fbfffffe000ab9ce6b9fff402fb5d07f66184c31b9f8402e8051004ca6d9513e2fa0a04072818d24bfecf39ee8ca0ff721f383e1840e144c919d0b0 (by decide +kernel)
theorem h17_37 : Good 19 10 P 9 17 t17_37 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820),(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(0x20e69cc520de260560,0xe140e102928694c323d8b)] 1 b17_37_0)
abbrev t17_38 : Nat := 0x3190032c383811c1c40c71031c20f84838120e027c009f0011c1d44067101038382e0c1b820
abbrev c17_38 := certify 10 P 9 17 t17_38 hosts18
def b17_38_0 := c17_38 26 0x240f78e3a74a886480040280d01174001280014860b9005122837010048607aa0a3800439820c3631820190400a081459609807010090200354002c80031 0x2f0cbeabed5166f9f73be790c308861f658101461000709b00002ee0f8f9f0e051e11bc20dcfff60007bffefc01bd00021ef7ff30804b0001be083fff7c02adf799e7ffe00be000373ea30d63fac2f959e0f1c589e46c59e7be828c738bac007f3c2fa7c019be8851efadff2100a2702948b9ff7185ca72fb16c4318c248d04f1cde18c15ff7c1e6c4308000d82e025071a8cb1 (by decide +kernel)
theorem h17_38 : Good 19 10 P 9 17 t17_38 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(230,0x107b9ac5a92831ca418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820)] 1 b17_38_0)
abbrev t17_39 : Nat := 0x31b0036c383811c1c40c71031c20f84838120e027c009f0011c1dc4047101038386e081b820
abbrev c17_39 := certify 10 P 9 17 t17_39 hosts18
def b17_39_0 := c17_39 32 0x1ebc0f99fce4e31f18bce34e8d61e1bc1797f1c032282f01015000290c17022034447f51e1814818f8c6032059c09c0801040221801408108200d00a022025441fdc009d207be3b98c404680031 0x10000000000000000000000173183dcd62d2670376ba8384ee7f3defcc030aac0ca4f22fb164ff18c573fc57065be09f1945b6700be4bac18630711cd9f7f42e8000d8000dfffbf006ec20f828f096a000001be3f1a3097210bf4160c5709322fd3cf9730a85184d800000921179900c9b18c60000000e6ce89ffeca016e7ade13ade745f5659ab7584537ffc000dcd74d52a2dbe30d8ffdffefd00bef802ec4784d41ff44fe213fb3b6490224c54ff6e4ed3431a878ffd18029832ff7a24f043182e025071a8cb1 (by decide +kernel)
theorem h17_39 : Good 19 10 P 9 17 t17_39 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820)] 1 b17_39_0)
abbrev t17_40 : Nat := 0xfb0033c383811c1c40c71031c20f8083e020f867c019f0051c11470471c00b8306e001b800
abbrev c17_40 := certify 10 P 9 17 t17_40 hosts18
def b17_40_0 := c17_40 24 0x8e806033048a0bc0005201a24503d000690061541460703f0c09820114400a20e8c01e3880053002200abc019f860050283e01c04068080421 0x41dff02918bc309d48307bd178610001b07e48fc1ef7f7c0d7821540003b27962f0777de5f0196842fb75db957026e31c58c1dfa3c518c00efc1efffe21c62ebdd161a83182df0510ac5100fe00bf2e14805e12cd0d1eb6fa216c02ff82914bc30e8b9fde42fc8bf1485cf137828c70061eb75d147f8f0b25309a0ff4061083f184061b84541c8b0 (by decide +kernel)
theorem h17_40 : Good 19 10 P 9 17 t17_40 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(32,0x107b9ac5a928398a418801),(164,0x107b9ac5a9283988518820),(230,0x107b9ac5a92831ca418820)] 2 b17_40_0)
abbrev t17_41 : Nat := 0xb090032c383811c1c40c75031820f8483c120f027c009f0011c1c47077101038382e0c1b030
abbrev c17_41 := certify 10 P 9 17 t17_41 hosts18
def b17_41_0 := c17_41 28 0x2183c700c0280d011702202401550004a00052283701004860d9180f907863868e7041c002154146051041e0384005080220311410088003104012003260062804c1 0x8867dd4ffe2061000889b00002ee0f8f9f0e051c0007e0001fe0e7c20dcfff60007bdffffc0009600037fff7c01bf03df00040156e3c18b0db685ffec2f74bd13fa16e8a71228ce000120049ff7c016cd3e6169c208be13b7b2ee88d0c680000a6be83357b0b16e72440e6fe785f3e357ba9b0a2151b2ef458a765fa9f67c4d0608b1c08e00630018000443085cee35ac6c6348d1bd67430cb2 (by decide +kernel)
theorem h17_41 : Good 19 10 P 9 17 t17_41 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820),(164,0x107b9ac5a9283988518820)] 2 b17_41_0)
abbrev t17_42 : Nat := 0x11b0033c383811c1c40c71031c20f8083e120e027c009f0011c1d460471800b8306e081b820
abbrev c17_42 := certify 10 P 9 17 t17_42 hosts18
def b17_42_0 := c17_42 31 0x11b00e3061c00052282e4606c8c07a000d541469918f3041818c1e380648004100a8200d4000a180450008868451077e00d6c0068880951011a012040c0f8082120082005bc048090021 0x1f48001bffe0b2130a21002700c7fef802deffc000804be0800000002a803f005f7de6b9fef402fcee8c3757ae8beffff8e8f227a9ec801b44906dbf697cc8c63ffe20062fff7ef0c027800009597029e5d44f931abf45892e7dc013c0144184047f387e30838eb955027831df7bdf988029d38c070a2188019afdf13407ffee0f89a0cf95c1c97e0c717c650fee400c61037c00e41ff143e00bc30feb0efb010514fc5ffec43e7c020f2013c024186a2392b0 (by decide +kernel)
theorem h17_42 : Good 19 10 P 9 17 t17_42 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820)] 1 b17_42_0)
abbrev t17_43 : Nat := 0x1f080032c383811c1d40c75031d20f0483c120f027c009f0011c1c47077001038382e0c0b830
abbrev c17_43 := certify 10 P 9 17 t17_43 hosts18
def b17_43_0 := c17_43 19 0x40344b00891827000634045c8c0ba000501a03030048187ce3c35414620f8c0620b3813438260e0bc1002800dd 0x44eff19fff8018e38840cf85a16ce038001cfff1bee41e155e87ff107a00fc017fdca2f86e33c0857e0107becf855b86fffeb7fd17e82fb2488514fd04d835b12e7e0bf7e64185f083aee57ed94630740ff8883f7f4586b44d845bffc3bcdf41fc23ef632c41018893950b1 (by decide +kernel)
theorem h17_43 : Good 19 10 P 9 17 t17_43 := growS level18 (certifyS [(421,0x107b8ac5a928399a418820),(164,0x107b9ac5a9283988518820),(395,0x107b9ab62928398a418820),(230,0x107b9ac5a92831ca418820),(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801)] 2 b17_43_0)
abbrev t17_44 : Nat := 0x10f0036c383811c1c40c71031c20f8083e120f027c009f0011c1cc7047180138306e081b820
abbrev c17_44 := certify 10 P 9 17 t17_44 hosts18
def b17_44_0 := c17_44 28 0x1c78fa810c0460c00052c022480c48a0ba000520a424603f5041c81a31010a013061e01a181b80022180140380900a10303e02084802880b0120082005bc809f8008d 0x57ffbec8f0945ff00000080005b200826d1ed8b39e875c5444b187c0b4c980a8ab2036c1e4128b60001d09d387a1ef7f7a15be3156ed0392caddc5fd92f12a520a3e900027009732a8c223cc42f84134f3bb84e31d97a43fedc518d09acc058a200994e32a278df41b82078431df3970a3f648be92c32ef3d26865081be00721f803f0767ffdf7f001441af0c0101c030feb0efb010513fb002b014009c061b84541c8b0 (by decide +kernel)
theorem h17_44 : Good 19 10 P 9 17 t17_44 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820)] 1 b17_44_0)
abbrev t17_45 : Nat := 0x9f044032c383811c1d40c35030d20f8483e120f827c109f0411c1c470731c1120f82e0c0b830
abbrev c17_45 := certify 10 P 9 17 t17_45 hosts18
def b17_45_0 := c17_45 11 0x7c7c8060804d101a232068e40e18604d2381e480059c0190171 0x9bba1f8bbd9861ec0f5ae001c17ce5104d520fa30e0798e0f20e0bfe00000000974221c8837d02f838ee037e1b031d55faac39683dffa400a2176a5828ebec65867201cd140ab2 (by decide +kernel)
theorem h17_45 : Good 19 10 P 9 17 t17_45 := growS level18 (certifyS [(519,0x77b9ac5a928818a418820),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820),(164,0x107b9ac5a9283988518820),(395,0x107b9ab62928398a418820),(32,0x107b9ac5a928398a418801),(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(258,0x107b9ac5a922398a41a020),(0x7ba0d394c460560,0xd73e0102928290e61898b)] 3 b17_45_0)
abbrev t17_46 : Nat := 0x41470036d383811c1c40c71031c20f8083e120b827c019e0011c1cc70431c1138386e081b820
abbrev c17_46 := certify 10 P 9 17 t17_46 hosts18
def b17_46_0 := c17_46 15 0x444081821c6806018048a0ba00052301e41c3c4240c3c038402240c7c1080d27295a00421 0x13e6de2610015c3a1733bee0e308926308e2570617e2003fdc005b0000ef7ffeff820157b917520e89b5d49172fb461841b1f03ae02118f3100d07442888087c8e9fbd197bfcf7a2e90630fc94d6800136317c89e37d718c0241cca1b92b0 (by decide +kernel)
theorem h17_46 : Good 19 10 P 9 17 t17_46 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(329,0x107b9ac5a548398a418820),(131,0x107b9ac5a928398a320820),(32,0x107b9ac5a928398a418801),(421,0x107b8ac5a928399a418820),(450,0x10789ac5a928398a41b820),(0x7358a5a608398a220460,0x87b5ca4b17031c4101483)] 1 b17_46_0)
abbrev t17_47 : Nat := 0x30b0036c383811c1c40c71031c20f8483c120f027c009f0011c1cc7047101038386e081b820
abbrev c17_47 := certify 10 P 9 17 t17_47 hosts18
def b17_47_0 := c17_47 35 0x9e0bf5021810618000b1828d0a80914174000a04406888f910512301e4303f504189081119026024640d18e0e302902bb18e04008600504022cb04c300683c2f00e020025481ef82101019820023451b780031 0xd949cfe642d0be80018006f805d49b4ff61ef6b64780a2581e2746040ca31a027ff806c510000eb0c3df9fc25a8000006f40000035e4ef61f6442a83fff0039bb40c3b2bb717c001427930180010924d9fd6ca6144c97839fdc4ff1eca0b144b99fc62bb4d917dd07b350c514c20a29e40ec818c01329c6544fafa14d5ec2c5ba30f400136017d451cc2af09ac8cffe200966f278b21e59186bbb317415705fcfbc0f44b13c396cbeccd0430fefffbe0a0c0be80003eca81441f92c000000308388709a3f343182e025071a8cb1 (by decide +kernel)
theorem h17_47 : Good 19 10 P 9 17 t17_47 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820)] 1 b17_47_0)
abbrev t17_48 : Nat := 0x91b0033c383811c1c40c75031020f8083e120e027c009f0011c1d460471800b8306c081b020
abbrev c17_48 := certify 10 P 9 17 t17_48 hosts18
def b17_48_0 := c17_48 29 0x7db939f187000148a0b9181b240024018760e1ac0a354146012058e01b78030783608045000484009000a200d6c0046800950303e0208481978384f002de08404048080841 0x220d606b1e82ae0d597812bf776a982e0bfc18c7fef802deffc000804be080202fc02ac9e38bc1ddd7768f7b728be02128ea3e8a7fff802d0380018c401863acedc48093117df7c5fcb3c4f2008017ac0f463cdfa0401eff56b27e11360004000ef00849befe28d7b883db4df0be13e3d6c4ed7465ff87ffff802af581ae8e1f10be1037c00e41fee03e00bc3099feb5ee98519468e705e13e000014a7dcfff621fb5b39783134041a50712ccb0 (by decide +kernel)
theorem h17_48 : Good 19 10 P 9 17 t17_48 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820)] 1 b17_48_0)
abbrev t17_49 : Nat := 0x3290036c383811c1c40c71031c20f84834120d027c009f0051018c7047101038382e081b800
abbrev c17_49 := certify 10 P 9 17 t17_49 hosts18
def b17_49_0 := c17_49 30 0x7b1b78c620c3906c7204ad1c41f1c03240034045c0880a00094000a4305c8a0dc04014f0069908c081086ca30c032080140380c834b000a22001401d580d0100a0200244062080031 0xe117b9ac5a51d674cd9fd13dd8004136fd6c59172fff0500539e0b7aeff6917fc079f1a11885f80000001e838768bfc381770001fe0ffc20dcfff60007bffefc01bf7c000040258000ddad238ac307061173e8f7f30a38000ff8bffeb00134308f3ef8cc418fe574f80bf785f3b53e28f9dc8c351f683bff4e2fc07468abbe29fe2e5bbf089e01ff7c01f93c0a70acae861afac7ae28c2af901de94bfd0bfbad98bcdeba2f83a25f0517ca3182e025071a8cb1 (by decide +kernel)
theorem h17_49 : Good 19 10 P 9 17 t17_49 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(296,0x107b9ac5a909398a418820),(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820)] 1 b17_49_0)
abbrev t17_50 : Nat := 0x32b003ec383811c1c40c71031c20f84834120d027c009f0071010c7047101038386e001b800
abbrev c17_50 := certify 10 P 9 17 t17_50 hosts18
def b17_50_0 := c17_50 19 0x3d781513f9a98bce3e3806480048a0b90c1b000a300d7c01578a3c3801023b68c30028800500882093bc100680091 0x80000000000000000000000b9c60f7358b49a007ca686dafbb8768be579e106380000001e838826cfbfa177c1ffffe012edff9b3082918cae2000001f9a1f5b6f7422df3fc9d9a5e8861000000073525ff04d60550ba4000004b402fff930053bef0422884b7000000ddffc000cfa4093c9e785742301cc91110b2 (by decide +kernel)
theorem h17_50 : Good 19 10 P 9 17 t17_50 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(163,0x107b9ac5a9283986428820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820),(395,0x107b9ab62928398a418820),(0x7b5c74954440cc2,0x1069dec590a37092a41820)] 1 b17_50_0)
abbrev t17_51 : Nat := 0x43470036d383811c1c40c71031c20f8482e120b827c019c0011c1cc70431c1138386e081b820
abbrev c17_51 := certify 10 P 9 17 t17_51 hosts18
def b17_51_0 := c17_51 24 0x2142c302d0080a00052043e400c48a0d90c0f941463830c70318848132122041850e09820114380e0801407008808d00c0300d8c02108190f 0x1eac401032220c2f02007ce0f8b6809ffebfb147ec517c37400102bef7ff8e744be083ffffc02adf798e7ffe00bfe3ffffc0097c100000000558fcc7c19c6317c4bb80eb857e18e87de46b2214f6ddd86683505f000409c07d64526a14e0001f08203203d2f863fac12043b267f70a87bf8c3e0c0fabdf58186319fe1137e218f9cdc8c210c023292e8a0eb0 (by decide +kernel)
theorem h17_51 : Good 19 10 P 9 17 t17_51 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(32,0x107b9ac5a928398a418801),(421,0x107b8ac5a928399a418820),(450,0x10789ac5a928398a41b820)] 1 b17_51_0)
abbrev t17_52 : Nat := 0x40f10033d380811c1c40c71031c20f8083e020f867c019f0041c19070631c00b8302e0c1b800
abbrev c17_52 := certify 10 P 9 17 t17_52 hosts18
def b17_52_0 := c17_52 25 0x474030198201d048117900e74004a010868000a00192282e4506d50518e0e34b80648004300c8600d1074620d1cc00088005206c608414068080049 0x41e01cd218ae308547ef8ca50461360014930145be8bfb18720001d8ba6ff43b27e38ef7be15c0000001c9ffe4000f7c000000012f37dd73ffe805ff18001d804b6e5be7c9e3146301aa9855613d86ae01faac57070001ffc26c3be891d59aa31860e39ff609f0001dffffe001eb96fffa8009e2c8c2001800184103fedec1bf0ca0bf941f1c3b1840e110c919d0b0 (by decide +kernel)
theorem h17_52 : Good 19 10 P 9 17 t17_52 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(65,0x107b9ac5a928398a418440),(164,0x107b9ac5a9283988518820),(230,0x107b9ac5a92831ca418820)] 2 b17_52_0)
abbrev t17_53 : Nat := 0x3640036c383811c1c40c71031c20f848261209827c019c005100cc70431c1138182e080b820
abbrev c17_53 := certify 10 P 9 17 t17_53 hosts18
def b17_53_0 := c17_53 30 0x310518e111201028040500029021f800224305c0900c0101200424503e020081181020c28704c900080d93118220844410028600d01b1e011840700c036b00c032099c004480031 0xfa02616860c0be3e888219c4b187f5f0ba0009a809ffebfb147ec517c370000128c70215b8005bac3f157fffffc0004f200102bffd9fe3dd13c0006f7cf887c090118e70f3cafe442cedbbb0cd06a0be8c0137877ff5cfdb36278000029000009c0fac4f4c8288027d04f613779bf14a112cda10c89d60e30d9404fff8100be6bf7f57c408b7ff00c2a36fe2ff6d36eb02b6061090cd83bf40463fdbc6e80e26826039075246b1 (by decide +kernel)
theorem h17_53 : Good 19 10 P 9 17 t17_53 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(32,0x107b9ac5a928398a418801)] 1 b17_53_0)
abbrev t17_54 : Nat := 0x40cf1033db83011c1c40cf1033c20f8083e020f867c019f0011c1c470767c01b8306e0c1b830
abbrev c17_54 := certify 10 P 9 17 t17_54 hosts18
def b17_54_0 := c17_54 28 0x1e7f9878fb60990f2fd40864706c8a0b9023700a42408ec8a079022f6f816df01cb008860192c01218054300696005201a2003648064800d50019a403140a0f8031f 0x37bb5c56b94556f7ffe00008b2108420a22e85d2a533eff42017cd5ab7c19b8518efff20007b27402d877ff47be1bf7c00b84225f039b17fa51564e805b0ef785ef7d834718c07e0181a0f0053fffe606004b7fa002bfffe805fc4bf03dfe610ae2f14e70880118ffff9818012dfe800affffa017f12fc0f7f9842b49216b7be13c32c3d01761d82e01cc988d0b1 (by decide +kernel)
theorem h17_54 : Good 19 10 P 9 17 t17_54 := growS level18 (certifyS [(527,0xf839ac5a928398a418820),(492,0x10639af5a928398a418820),(395,0x107b9ab62928398a418820),(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(421,0x107b8ac5a928399a418820),(164,0x107b9ac5a9283988518820),(230,0x107b9ac5a92831ca418820),(195,0x107b9ac5a92838ca430820)] 2 b17_54_0)
abbrev t17_55 : Nat := 0x70b0036c383811c1c40c71031d20f0483c120f027c009f0011c1cc7047001038386e081b820
abbrev c17_55 := certify 10 P 9 17 t17_55 hosts18
def b17_55_0 := c17_55 25 0x6a0438c0c700014b0088003141a024505d0002aa0c340083a820e40d18e0e3019028e08d0e09820110705e08014300680c41207be08404004681437 0xa0005ffffe017526e1fd87b9e875c5444b18638867d145a16ebf9cffff28aa809ffe3fb1440003b90deb9fef402fc006f401d9449abd15c51d92f12a520a3e3d941628973e0745a32042f83cfffabc74831bb72a0dec451000409fefe830d489b08b7ff877e817ba2c0455002c70002800c20ff20f80c000c61cb65f6668218400fff0001803084519899cf7431c41029078a4cb1 (by decide +kernel)
theorem h17_55 : Good 19 10 P 9 17 t17_55 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820)] 2 b17_55_0)
abbrev t17_56 : Nat := 0x40f50032d380811c1c40c71031c20f8083e020f867c019f0041c09070231c1138082e0c1b800
abbrev c17_56 := certify 10 P 9 17 t17_56 hosts18
def b17_56_0 := c17_56 23 0x9d00c0680804c1a00224505d000280701000924506c80ad9140f8381620e8c81a9883271002200dcc8169882a7441c62039c100280031 0xa0681a9273f861fe71e08bc26bfefffdc009efff90003d0000ec3d583a1d81f10431ee7033e884b83e007c1ef033e0ffc2157805f85b091618e2e15820378318c1effffef89b5e8a006087fffc0e0044df27ff900026cf6a20809e154407bdfd044f02dcee0dfcf063c623e40520a30000fc77fa3a53ff43180e090c919d0b1 (by decide +kernel)
theorem h17_56 : Good 19 10 P 9 17 t17_56 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(450,0x10789ac5a928398a41b820),(164,0x107b9ac5a9283988518820),(230,0x107b9ac5a92831ca418820)] 2 b17_56_0)
abbrev t17_57 : Nat := 0x41310033d380811c1c40c71031c20f8083e120c827c009f0041819060631c00b8302e0c1b800
abbrev c17_57 := certify 10 P 9 17 t17_57 hosts18
def b17_57_0 := c17_57 32 0x3e3f9300d8e23807010104201084b002a00192282e4606d000680501541463910c042086009440120012481f1d00011000b0001601958800920043008dc0d80821051038e804140a0f81901 0x20d6f8c871e10c64120181b403184010ac00f814cd80a526b6516c0006ffad64e1c89a2fdfc4b70a2b9ffe4000f7bff0002012f8200803f00aa0c0c3d59ba2bd7497d8a5618bf34d88dd01ba2faca6e108022983c6d046fe5031bffff401dc6501d5212bc319f1bff844117402e872ba2fd461fc5cff3a1df280a29b413400184a05fd53a244d6851f7fed00b24fff773f742bf680312fbe48bfe39b3b5cf6c2f8000762ab2be277c518ffefe047c628826039274286b1 (by decide +kernel)
theorem h17_57 : Good 19 10 P 9 17 t17_57 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(329,0x107b9ac5a548398a418820),(164,0x107b9ac5a9283988518820),(65,0x107b9ac5a928398a418440),(230,0x107b9ac5a92831ca418820)] 1 b17_57_0)
abbrev t17_58 : Nat := 0xb090036c383811c1c40c75031820f8483c120f027c009f0011c1cc7047101038382e081b020
abbrev c17_58 := certify 10 P 9 17 t17_58 hosts18
def b17_58_0 := c17_58 31 0xab38e0002c014fe38074406c0280d01170220280024a00ca0005240224305c8a0dc04012181fb8e0e7061c81a3107c6ce04c20028102161816000c4100481c2f0011240244004280051 0x28e9c0040ba8186017c500ff82cd7bee4df9f1061c083402880a3e419f2bd780b783e3e7c381470001fe0ffc20de0000000efffd8001c80003fffcfc01bf7c000040258000df041fffbe0156e0fef00cd805f9fffff4f00539b2ebc9d893e9000160096e0375baca358c600d94e32a27800809415cb27eefb0308748892d1429d97ea7d9f137f80030020016f3145880430030a8a8000e0029aeefff150051492053c55ef43282e040c921d0b1 (by decide +kernel)
theorem h17_58 : Good 19 10 P 9 17 t17_58 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820)] 1 b17_58_0)
abbrev t17_59 : Nat := 0xc1344032d380811c1c40c71031c20f8083e120c827c009f004180d060331c1138082e0c0b830
abbrev c17_59 := certify 10 P 9 17 t17_59 hosts18
def b17_59_0 := c17_59 34 0x4fb2f00fbe407fc3008a64c30402a480040062914174000a0140400269181b2301f400044c10aa0a31c1c6064861e078200d0c00a0210405808801510062001d480188c4c3441c601084170ade0c00880901 0x6733d2d8c19f6e3ea566f2beef1f0000132016fd71ef7aa87630c5dc6380d9c59a0084247a1e17deffb4455882cc50f0d9d9342dc04ffefc009e0001d8187ab3f44bf7c2a80622bdeff7201178200000000aa000369ea800206042fdf3ebbdf0fc2df8c000ec025b821f9173ac631bf621e94225bff80019921e7ee1d83be4cd639ac61c09ea2dafe05bd7a66315be20c2b7c1d06412400c408f88ba412bb5e8960cb539dbe310c627826ffb827900021af8f80ffc26902287d784298401028e6bfe1940249cca8390b0 (by decide +kernel)
theorem h17_59 : Good 19 10 P 9 17 t17_59 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(395,0x107b9ab62928398a418820)] 1 b17_59_0)
abbrev t17_60 : Nat := 0xb190036c383811c1c40c75031820f84838120e027c009f0011c1dc4047101038382e081b020
abbrev c17_60 := certify 10 P 9 17 t17_60 hosts18
def b17_60_0 := c17_60 26 0x3f9c98a3afe38074406e0600d01174001280014860d9031fdc386b0f8c0640b58130800a0408436118003104022080240280d03070090a10024123580489 0x1422f7358b49bfafab405cbfbb67c0dd7faf0063c083402880a2001c8144ba85dee43e0bf846f08373ffd8001ef83ffefc02583e063c1de4e040e545c8be3f7c22e748a7bba4e8c3bdc18409fca8d9dd43082e8113aa0f46100ce1f04426d558a1a35451546cdf5962680a7f7ffe1358d6afda112cd74d52a2dbe30d9ffd9fea800bf170042f4f6e8c7ffffff08027f83ffd00025c000210600ad072a4cb2 (by decide +kernel)
theorem h17_60 : Good 19 10 P 9 17 t17_60 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820),(131,0x107b9ac5a928398a320820),(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820)] 1 b17_60_0)
abbrev t17_61 : Nat := 0xc01940319382011c1c40c71031c20f8083e020f827c009f0011c1d070641c18b8382e0e13820
abbrev c17_61 := certify 10 P 9 17 t17_61 hosts18
def b17_61_0 := c17_61 21 0x101ff00e02011a680009141740022001e48a0daa0a31c0c6012840640884814f8070704e1c0d820090400a03084005c88085 0xbdf2e73ab2f631c00184efffa07498e8b6fff90003d0000e84f209e0f7b7b0d76212f37dd73ffe805ff00bffff402ac575f2f42be8bf174bfd184535d0006e005306c71f2b8e0c639ff2ba17c053fe4063fc04bbfbbfd43b02fe0f5002683fdf49a50286107e69a67e604638b745143ea54630657980c7356b2 (by decide +kernel)
theorem h17_61 : Good 19 10 P 9 17 t17_61 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(448,0x10781ac5a928398a41882e),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820),(65,0x107b9ac5a928398a418440)] 2 b17_61_0)
abbrev t17_62 : Nat := 0x60f40032d180841c0c40c71031c20f8083e020f867c019f0041c0d070331c1118082e0c0b830
abbrev c17_62 := certify 10 P 9 17 t17_62 hosts18
def b17_62_0 := c17_62 18 0x620914174000a4805400669140fa00022078d50519601110366a034e1c07c1c0701a0220d4c001880045 0x4e94086699b8308000740001f07e20fc1ef7f7c0d7821540006ef7be16c110c5f03d74f75d13c200080010d92fe2603feeffe6e3e26b81dd6c2c35a31dbcdfe41d83c7f615e9bc61067e1189f48463600000300053e60e8ab6c4bcc22040d1b8ab2 (by decide +kernel)
theorem h17_62 : Good 19 10 P 9 17 t17_62 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(421,0x107b8ac5a928399a418820),(164,0x107b9ac5a9283988518820),(395,0x107b9ab62928398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820)] 2 b17_62_0)
abbrev t17_63 : Nat := 0x40ec0036d381011c1c40cf1033c20f8083e020f867c019f0041c0cc70467c0138102e080b820
abbrev c17_63 := certify 10 P 9 17 t17_63 hosts18
def b17_63_0 := c17_63 11 0x19878f1a01914174000a03084811b800898701e080543006803b3 0x10b7bf7eff00463421061a002f8c20001dff94bd0dc4ee39e0ec0028000ef905e72d70a618f90237f5608aa017fffffc4d87dd5a3abe7463cc218411238ab2 (by decide +kernel)
theorem h17_63 : Good 19 10 P 9 17 t17_63 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(230,0x107b9ac5a92831ca418820),(195,0x107b9ac5a92838ca430820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820),(0x83ca470440,0xf805ac5a92839885181c2)] 2 b17_63_0)
abbrev t17_64 : Nat := 0x9b104032c383811c1d40c75031c20f8483a120e827c009f0011c1d440731c1038382e0c0b830
abbrev c17_64 := certify 10 P 9 17 t17_64 hosts18
def b17_64_0 := c17_64 13 0x8d628274045c0880807012062ea828e40e1860050402a00134001881021 0x1b77cd0cf3da0c20e1868ff11c5dc0007c7fd9f7c3fec0423ce72fb1008217fbe4d809b12dc17044008c018e91fd9e0f0a16dc6c165118ff18d249f3e9439d0ca15d935fff201840251a091b90b0 (by decide +kernel)
theorem h17_64 : Good 19 10 P 9 17 t17_64 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820),(0x6b20a49d06595e370440,0xa1858d2c0e64a164781c2)] 1 b17_64_0)
abbrev t17_65 : Nat := 0xc03140339380811c1c40c71031c20f8083e020f827c009f0041c19070631c04b8302e0c13808
abbrev c17_65 := certify 10 P 9 17 t17_65 hosts18
def b17_65_0 := c17_65 22 0x80ffc000500e02010948a0ba001122836a828c7071e38030401b0704e1c0d820096700e8701c10028601911802030840620a20e3 0x31f2e3ddc97c2f8bfffb1fd980319b0210236c42d93f7c76ddf0ae0001deffffe0004bcdf75cfffa017fc600076012dbd537fc78a618f813f326424b8103bc07851fe4063fc04bbfbbfd43bfe45c3a284bed86bf20fc001027e3570100d62afcadeeffff00bf809d80aa00a7ff0aff3f8960e66a8f5a0ec6548d1bd678b0cb2 (by decide +kernel)
theorem h17_65 : Good 19 10 P 9 17 t17_65 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(65,0x107b9ac5a928398a418440),(448,0x10781ac5a928398a41882e),(395,0x107b9ab62928398a418820),(164,0x107b9ac5a9283988518820),(230,0x107b9ac5a92831ca418820)] 2 b17_65_0)
abbrev t17_66 : Nat := 0x9b304032c383811c1d40c75031c20f84832120c827c009f005101d440731c1038382e0c0b830
abbrev c17_66 := certify 10 P 9 17 t17_66 hosts18
def b17_66_0 := c17_66 23 0x47c3e011788015200a2c504c9008d01170220301005000280701206364303d505186c430998618014300a800d50009a8838c021080031 0x833fe16c418c6127c1c19bd915dbb906bf91205fee196ae677317c001027070c345f8862ee0003ef839f083d0001b879f0743bf0001ec044be077c201842adf799e7ffe00bf3ef9859ff462fba0000000002df15bd98226e061e3fb1e15942ac3fffd09473a31c17db59a213419b29836e9c18c80010c5f17c9e293c3182e040c919d0b1 (by decide +kernel)
theorem h17_66 : Good 19 10 P 9 17 t17_66 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(296,0x107b9ac5a909398a418820),(164,0x107b9ac5a9283988518820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820)] 1 b17_66_0)
abbrev t17_67 : Nat := 0x83344032c383811c1c40c71031c20f84832120c827c009f005100d440331c1138082e0c0b830
abbrev c17_67 := certify 10 P 9 17 t17_67 hosts18
def b17_67_0 := c17_67 23 0x7c7d14298401120082210448a0ba0005808024303c0380d011b541461b10c1188860050018a000c44022a20e3008420307c0026c012f 0x2263bdee322e0c68000ff3ec8040409f6609bfcfe05532040e1b7c20c20001deffffff8002afffdf006e0f421e877db801f0844dbdfc1b0ff6217e7df30b3fe8c5f3043d01845e8c383cf8bb01f62f8405fe0e001c61079ff2801000632b755d0622835e57288836319000218be330bf710063a0004213c0d9ae86318406809d151c6b0 (by decide +kernel)
theorem h17_67 : Good 19 10 P 9 17 t17_67 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(164,0x107b9ac5a9283988518820),(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820)] 1 b17_67_0)
abbrev t17_68 : Nat := 0xc05140239382811c1c40c71031c20f8083e020f827c011f0011c1d070631c04b8302e0c13828
abbrev c17_68 := certify 10 P 9 17 t17_68 hosts18
def b17_68_0 := c17_68 19 0x4505d0008900b501a02011665051aa0a3c0002a818d41b1804a101902080350e03860190188220234404c8006d 0x20001d93ca1783bd7afb0eba615ce97ffd9b828d581a1d915b0bf7ff94d40a1440006fbfffffe000abdf136226c4d8974811008217c62e73da289a11c9a378a6b0c7e1bfeea7f1478d5c0c0378aa00dcfa6139f1841fa829a1c1f18faf583fa2042cc1bfd1d2b3b81940e110c919d0b0 (by decide +kernel)
theorem h17_68 : Good 19 10 P 9 17 t17_68 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(65,0x107b9ac5a928398a418440),(448,0x10781ac5a928398a41882e),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820),(0x20f3988370820,0xf809ac5a92831ca323801)] 2 b17_68_0)
abbrev t17_69 : Nat := 0x8f044032c383811c1c40c75030d20f8483e120f827c009f0011c1c470731c1130382e0c0b830
abbrev c17_69 := certify 10 P 9 17 t17_69 hosts18
def b17_69_0 := c17_69 13 0xc520182104048a0b920052281e40c7d0180940010f0260507c100680031 0x168ff65ae113f0580004800aa21862de75bd0c70000ff7ffffe8001561f02fe0eefdbfffa10745f6f61d5d612ac63ff9c00620fa1085a017433c0003e0ff741f203e1840e140c919d0b0 (by decide +kernel)
theorem h17_69 : Good 19 10 P 9 17 t17_69 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(421,0x107b8ac5a928399a418820),(164,0x107b9ac5a9283988518820),(0x839ec6a92541062384c0,0xe6414f5b4a40812810ce6)] 2 b17_69_0)
abbrev t17_70 : Nat := 0x60e40036d181841c0c40c71031c20f8083e020f867c019f0041c0cc70431c1118182e080b820
abbrev c17_70 := certify 10 P 9 17 t17_70 hosts18
def b17_70_0 := c17_70 12 0x203ff20ebe71d18e3a78e806030871a01914174000a401c4100280d01 0x5a1b436a67c2cfd2a5fe7e25a4dbffb0f677ad6d4ef2c5ff0000070002af83fbfca42f0be8420c33805c1840003a13c82783de417c031817463078fec27d350c250203d468382b3 (by decide +kernel)
theorem h17_70 : Good 19 10 P 9 17 t17_70 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820),(131,0x107b9ac5a928398a320820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(230,0x107b9ac5a92831ca418820),(0x20f690a370440,0xf8048c5a9283986d281c2)] 1 b17_70_0)
abbrev t17_71 : Nat := 0xc3304033d380811c1c40c71031c20f84832120c827c009f004101d040731c00b8302e0c0b830
abbrev c17_71 := certify 10 P 9 17 t17_71 hosts18
def b17_71_0 := c17_71 27 0x1007fe0600d040110802580148a0b90c174001aa828c7071810810d8861330c9000820450401a20034006280f01441c601084819d8181f0183f044ec038081501 0xc9458ef8b8f0bf0000ef9c2785d9aef9ce7ee317fc63d7d620905fce02875b0ec5bffffe00dfbff0004100ab7de6b9fef402ff8c000ec025cf8021680818bfffee801bba0000000002dffbfa0006600bfce809cfb79e187a2f1920144f07c6a3b8c57063436fbf38805303fc6aa04045becf99da39be8c24000862f8bc4f149e18ee863f107a0fffc00e7fdef939be28cfe07081d8ff4015826039074a86b1 (by decide +kernel)
theorem h17_71 : Good 19 10 P 9 17 t17_71 := growS level18 (certifyS [(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(296,0x107b9ac5a909398a418820),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(395,0x107b9ab62928398a418820)] 2 b17_71_0)
abbrev t17_72 : Nat := 0xe1244036d18184180c40c71031c20f8083e100db27c009f004180cc70431c1118182e480b920
abbrev c17_72 := certify 10 P 9 17 t17_72 hosts18
def b17_72_0 := c17_72 26 0x6efc02d67c6f37926d92cf5271be463030c20a1a50380a05054081a0260404509a3d33c3c6ba38dbe03983bb8064e06c0400188026f01243000440580d191f 0x80000bbad949efff9b30c9a5dbd4d21e305a0dc7b06d632bb9d0c19e1fe715c5a41fd30e857b3da6d620945b0ad44f746ae8c2e8be0003a01673cef885d70c309e11fd73e2e2ddfd785830c518c6b85da33b17ede18121c81a24dfc2002dbfbf07a2b89f3dffae825d02f83d01818477031c660099ee84c31c1fdf49431360a85af87b9bfd127f8966869f867110b7fefd00043002fa1040414ff9f195e3ff0003ffb62ce71a13c0289cca8392b0 (by decide +kernel)
theorem h17_72 : Good 19 10 P 9 17 t17_72 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820),(131,0x107b9ac5a928398a320820),(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(450,0x10789ac5a928398a41b820),(230,0x107b9ac5a92831ca418820),(488,0x10439ac5a92f398a418820),(0x7358a5a4a220460,0x107b5ca4b1683984101483)] 1 b17_72_0)
abbrev t17_73 : Nat := 0xc0644026d381811c1c40c71031c20f8083e020f827c011f0041c0cc70431c1138182e080b820
abbrev c17_73 := certify 10 P 9 17 t17_73 hosts18
def b17_73_0 := c17_73 25 0x263e3803fe034048a0ba0005200e24503e41e18e0e3c7006ce04d0e09820118701e08014300680c212006200dbc0242c20e31400a081c6000880e01 0x300a725da028b7273f5f22fb00c6809ffe3fb1440003a13c82783defef61aec42ae739906c22d8be709fa943d6b93dff1f290638dee34be10a20e7ebf1104001027fbe012b5226dbddfee1dfa0390fac915400b23202a80308a01cd7ff00031e8cc07f9000affffec15213f18771aedb96d745f8aaedcc628a3b843bff08960e042e675dd0c613773fc9800184071410e524cb0 (by decide +kernel)
theorem h17_73 : Good 19 10 P 9 17 t17_73 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820),(131,0x107b9ac5a928398a320820)] 2 b17_73_0)
abbrev t17_74 : Nat := 0x90b0037c383811c1c40c75031020f8083e120f027c009f0011c1cc70071800b8206c081b020
abbrev c17_74 := certify 10 P 9 17 t17_74 hosts18
def b17_74_0 := c17_74 26 0x87a7e20c32302f0001480309140f4001b2068c123da001524002c700c05808043f00a020110601a98034f0012200214802090021030820804404108246f 0x5a91183dcb7c5f256ecf06028c630001b0be48fc1ef7f7b0d7621540003b7de683af0762f86317c6248c431db2e3660f40006e25849e633505f430f6c27f448c3fffffd600062fb000015800004f5df2512eaa62ff0003e856258019ed80e145983a1fffe4f7c6307003032806463ff800169fff9eb0be29ffffeffc225800004e0be062fae5f1840b4106a1452b0 (by decide +kernel)
theorem h17_74 : Good 19 10 P 9 17 t17_74 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820)] 1 b17_74_0)
abbrev t17_75 : Nat := 0x40c70037d383811c1c40c71031c20f8083e020f867c019f0011c1cc70031c01b8206e081b820
abbrev c17_75 := certify 10 P 9 17 t17_75 hosts18
def b17_75_0 := c17_75 12 0x1ede580148a0b8600d1010a009dc06469033b0283e40084068080c21 0xb18fdb26d64e31e70143ad8762df20bf799120831c5d42941073a31f3a007fa300ae1145be913ce8c704bf4e807d00c77831f083d93cd1783bff8d933d28a301c3ae1362782301cc97110b1 (by decide +kernel)
theorem h17_75 : Good 19 10 P 9 17 t17_75 := growS level18 (certifyS [(524,0xc7b9b05a928398a418820),(395,0x107b9ab62928398a418820),(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(65,0x107b9ac5a928398a418440),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820),(0x7b9a73160260560,0x273ce102928694c41c18b)] 2 b17_75_0)
abbrev t17_76 : Nat := 0xe0244036d181841c0c40c71031c20f8083e020f827c009f0041c0cc70431c1118182e080b820
abbrev c17_76 := certify 10 P 9 17 t17_76 hosts18
def b17_76_0 := c17_76 19 0x138e8e000880071018c24505d00029140f347679e00d9c09a1c13040230701c10028034f006ce00216012780501 0x5882f10a62945f8000bde18fc2eeff9b0f402157e1ffbffc6c030800077bfffffc000ab7b7989930882fb7744affd6c031cfff8d278429839fafc441000409ff2ef82cd89a0014258ba46885d898630f9cf800313e000109afcfdfa3402dc11e11e202991940241cca8392b0 (by decide +kernel)
theorem h17_76 : Good 19 10 P 9 17 t17_76 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820),(131,0x107b9ac5a928398a320820),(421,0x107b8ac5a928399a418820),(230,0x107b9ac5a92831ca418820)] 2 b17_76_0)
abbrev t17_77 : Nat := 0x46c40043d003b07c0c20fc083f12038480e0a0f04640d190317c005f0037801980038300e0c0
abbrev c17_77 := certify 10 P 9 17 t17_77 hosts18
def b17_77_0 := c17_77 26 0x21c1fc805b4005a5a01d3a018201167006c700c02808380f4000b04006120780c1f010424001444008030d0020a2001401e9808c1103c600ecc022081841 0x97bee94f9e8c61a1043ac135d17dcc7f9ffec0218fafef3bfc08aa1ea0218bc7f187c12703dfec85f61a7c40f11d80010809603ffc497ffd74c0013f4000c9a000aa38003ffbff88c7fef7f21384dc00002bdf78336fec2acf7df02efc48be460945d0d3a18775cad8f6ea45f83ecd8cba13c68bba183f000043d9fff060097c12ffffd0055ff7ee5d257a17e307ffce7f7d18c041406a4152b0 (by decide +kernel)
theorem h17_77 : Good 19 10 P 9 17 t17_77 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820)] 1 b17_77_0)
abbrev t17_78 : Nat := 0xe0644026d181841c0c40c71031c20f8083e020f827c011f0041c0cc70431c1118182e080b820
abbrev c17_78 := certify 10 P 9 17 t17_78 hosts18
def b17_78_0 := c17_78 17 0x4e3a370706034048a0ba000500b02a0a4c70f9a7c03c70070702c100280c2100e02002d401b78008d 0x177c0d98c1018630220f3451fc5b404fff1fd8a20001d8187aa3f44bcd03042ce6617d63ef0f4e04f6e88d6bb19a463b1bfffe500a39c48e897214400003ff289a0ff95211009184de4e4e6d4b830d7ffd2e58928be7008ffe73f8b60000005804dc250106e8184b2 (by decide +kernel)
theorem h17_78 : Good 19 10 P 9 17 t17_78 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820),(131,0x107b9ac5a928398a320820),(0x83ce6690a370440,0xf8048c5a92831c6d281c2)] 2 b17_78_0)
abbrev t17_79 : Nat := 0xb19003ec383811c1c40c75031820f84838120e027c009f0031c11c4047101038382e001b000
abbrev c17_79 := certify 10 P 9 17 t17_79 hosts18
def b17_79_0 := c17_79 23 0x1fce4c6e71f1c03a203703006808ba00092302e4306c2a13800310012230f0c064084005146c601204163584009005ce20014110082009 0x2422f7358b49a406c6886e2bbd8369be579d9463c083402880a2001c8144ba85dee43e0bf846f08373dfc8401ef841fff8025834efc02004431b0916bc22ec631840ffcfeea3c3183ae7aa30f863194684681ed0aff5fefde26fc2f9ade0fb2a0512949b0efe26ffafffc1e09e80000003d45cd0ba1e80003e0001daf683f2884b0602a167604cb2 (by decide +kernel)
theorem h17_79 : Good 19 10 P 9 17 t17_79 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820),(0x7b5c75152440cc2,0x1069dec594837094941820)] 1 b17_79_0)
abbrev t17_80 : Nat := 0xe0344032d180841c0c40c71031c20f8083e020f827c009f0041c0d070331c1118082e0c0b830
abbrev c17_80 := certify 10 P 9 17 t17_80 hosts18
def b17_80_0 := c17_80 12 0xa280e4505d0002800cd147462078d5051960117412618034062080031 0x2600000000000c60001d07e40fc1ee6b7506b7e30bf0737ff87607ae9eeba278400100021f79c00fc0135d090a5c6c6418ffd63e9a4e885f07e7babfd48063cc3134817140b2 (by decide +kernel)
theorem h17_80 : Good 19 10 P 9 17 t17_80 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(450,0x10789ac5a928398a41b820),(421,0x107b8ac5a928399a418820),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(32,0x107b9ac5a928398a418801),(0x6a92541203384c0,0x37b94c5b4a408128808e6)] 2 b17_80_0)
abbrev t17_81 : Nat := 0x86304043c003f07c0c20fc083f120cc48330a0f007c0c1f0356401590037800de0038300e0c0
abbrev c17_81 := certify 10 P 9 17 t17_81 hosts18
def b17_81_0 := c17_81 18 0x20c00a83436c8071901c1020820314000a1701c80028700f0098202c040380881d30020a060c4022081c5f 0x1839a41a3c24c63bd76747fb6f17c80a480d1014c13fa5224e4430978bd1763b059efbfa0efb1e17dfef4018c00077bfffcff46016c028128d845b18ebf2ccce201c5f001ef003e13c1fab6a1f38418c1f7185a043918e5befa5ffc4f06f820087d74633000000dc094122c1296b0 (by decide +kernel)
theorem h17_81 : Good 19 10 P 9 17 t17_81 := growS level18 (certifyS [(423,0x107b8ec5a928698a418820),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(98,0x107b9ac5a928398a410c20),(32,0x107b9ac5a928398a418801),(329,0x107b9ac5a548398a418820),(395,0x107b9ab62928398a418820)] 2 b17_81_0)
abbrev t17_82 : Nat := 0x86704043c003f07c0c20fc083f1208c48230a0f007c0d190356401590037800de0038300e0c0
abbrev c17_82 := certify 10 P 9 17 t17_82 hosts18
def b17_82_0 := c17_82 22 0x20c00b82c36c8065a02c10208203100a02800142e03900050e01f1903c0500881d3013ee20b8c0cf7882b30040a060c4022081c5f 0x307339cffc500c77af0821e6c42f9c24880001341bc3521686430978bd1763b059ea9f3e11ea217d2062ddc7c14dfef4018c00077bfffcff46016ff9000023dc430dae62dff6c00be1055c4879e10c78ca5103c8969a977e9c4592c77592e26e3a9c453691540fed86a041a18e6befa5ff84f06f820087d74633000000dc094122c1296b0 (by decide +kernel)
theorem h17_82 : Good 19 10 P 9 17 t17_82 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(164,0x107b9ac5a9283988518820),(32,0x107b9ac5a928398a418801),(98,0x107b9ac5a928398a410c20),(423,0x107b8ec5a928698a418820),(395,0x107b9ab62928398a418820)] 1 b17_82_0)
abbrev t17_83 : Nat := 0x86d04043c003f07c0c20fc083f1202c480b0a0f04640d190317c01590037800de0038300e0c0
abbrev c17_83 := certify 10 P 9 17 t17_83 hosts18
def b17_83_0 := c17_83 38 0x3c1fc180180976c290c10a0900151001a1a03cb403a00058c80e1603d2e018540f04a02220443020860110106222205419180881030222074e0080803b300f02004360073880050060a0b2044139c007700882180c4018686081 0x80000000000061b1fd1ae735c5ba0f058f4f2617fc00000c000aa4f905fe7c0318709e5251c2f05f9d0657aff4517ffff07c0012c0003be07ff85111453e94879910aa0046cdfe9c2b8500f4024f8afed684051f5d1848b1f4a5d9c83084621f3c0e786157fb3651dc8b200ee6988e27d8f7d100bd00beabde327c8979f1c60388647138f8722783f0ffe8ef1231f800000400155fffda007a4000862cf06c87bd880bf2844d00007c16ee5d9447d014228ab815f85daed335245f07fbd36804d0c240008420f01bd8428c3aa4bc0f41ae0143131f18c0b4160a1312b0 (by decide +kernel)
theorem h17_83 : Good 19 10 P 9 17 t17_83 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(98,0x107b9ac5a928398a410c20),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820)] 1 b17_83_0)
abbrev t17_84 : Nat := 0xcec04043d003f07c0c20fc480f1203c480f0a0f04440d110317c005f0037800de0038300e0c0
abbrev c17_84 := certify 10 P 9 17 t17_84 hosts18
def b17_84_0 := c17_84 20 0x1e0fe0237c80ab870229ca1d9050314c408a82c33809a26116ae078407147206cd00c028081831007a601104008284831 0x939dd22c447461047b25ba513c2117485d74573be7bdb67bc17d9d30848308630d27451db85d8bfb1083cf7342b987e00c0318aee80002000316625fb6344ca05fd1ff1cc73605b6cdc1becb8117d07f0afed028a6003f4810c5d37ba8c6e97bbe2bdd58c60efee5d257a1841510b7f0f0a30f00382aefa29c41031058248b1 (by decide +kernel)
theorem h17_84 : Good 19 10 P 9 17 t17_84 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(164,0x107b9ac5a9283988518820),(98,0x107b9ac5a928398a410c20),(0x20d731e828c82384c0,0xd4320e5a92f08062290e6)] 2 b17_84_0)
abbrev t17_85 : Nat := 0x86144042c383811c1c40c71031d20e8483a0a0f007c001f0011c1d41033181138282e0c0b830
abbrev c17_85 := certify 10 P 9 17 t17_85 hosts18
def b17_85_0 := c17_85 31 0x7c7e3031c03630008b00f0c8060a6063406c6402840380a00052282e024048c0d9180f8100242086808daa0c394146a070c1080a81a3c00032830e0020903270303e000c601178008d 0x53be72dfc6c030a4d7ffb0f440008fbfffde0009b0001d0781ad93a028c2935ffec3df000030004bb194000f96217dfff9d1834316ffbf005ae30f447f097f3a2ee4423f0400000001542007801cd00021ee43d90bc26dd3c01615ac8be0f7ffff8867be0feca11441f07c0410ffff0f60009a00037ded93db289649b0ef61fbe98325f79e619528863b97f8f8ca0ff742f381e186936f7d84a2880005ffe013406809c541c6b0 (by decide +kernel)
theorem h17_85 : Good 19 10 P 9 17 t17_85 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820)] 1 b17_85_0)
abbrev t17_86 : Nat := 0x8e144042c383811c1c40c75030d20e8483a0a0f007c001f0011c1d41033181130282e0c0b830
abbrev c17_86 := certify 10 P 9 17 t17_86 hosts18
def b17_86_0 := c17_86 34 0x71e981f1fa04569818c0410a036300e02800148022914172400a024048c07c080198146a0b0c108084101503478000640e1c00410f89ec604c3e09804410018a40214004e900c10303e001340018c012f 0x483f10982945736b9b0672808c2407c362fe5f18400010a4d5ffb0f6c84000415885f7ffe7460d0c5b600043f2f802d80007dc61e70fe12f91ce8bb910aa1003c00e6ebcd0ec9f585f3df07f4508a2107c1fda04d1ec1bfffc3d002268000df7bfff80025900037007edc782dada458c62dfefd1e427e0002039b851bf5300338b01f826b2fc635cf8c22a7453dff66f008325edbfa104d4957e779e93432d0002107fba17820f0c3c9b7bec0514406809d141c6b0 (by decide +kernel)
theorem h17_86 : Good 19 10 P 9 17 t17_86 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820)] 1 b17_86_0)
abbrev t17_87 : Nat := 0xc2144042d382811c1c40c71031c20f8483a0a0f007c001f0011c1d05033181138282e0c0b830
abbrev c17_87 := certify 10 P 9 17 t17_87 hosts18
def b17_87_0 := c17_87 17 0x87af8c0c6011040022c83434000a4505c860baa0c310902084044042a81a3c000200236839780501 0x2c07e952db3f18480010a4d9ffb0f6bfffde8009a1099ce943d28c7fdf802dffffe00df2bbc92caedc5f07c2001c433fffff44e8a205837fff879fd44d0001b01ecd595940b19c17fe1f445fe8ca23683131a1440241cca1b92b0 (by decide +kernel)
theorem h17_87 : Good 19 10 P 9 17 t17_87 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820),(0x20f4a08370440,0xf805ac5a909398a3201c2)] 1 b17_87_0)
abbrev t17_88 : Nat := 0x81b0043c383811c1c40c75031020f8083e0a0f007c001f0011c1d470471800b8306c081b020
abbrev c17_88 := certify 10 P 9 17 t17_88 hosts18
def b17_88_0 := c17_88 29 0x1a050c1188914178000a4603f6041a81a31090a800160e0983c0b0308210024028098091001a220254248a098490775002628181f0104240cbc802080901002de00234062090021 0x22210e429be51847ffecff1f00ba00037dfffbff08055bac4e4b2b9617c2e7e2548514c62d9523289adebfbe6f2228c6e1edd0e71147e5dfedc512c09b8c7f489a3dcf80011700c780423df7f146b9e316cb0545ffdbce825c2688019afdf1373e2e7c5d12ffff5d00012c1a7fd3eaac418e2e8ca40547a18c206f801c83fdc07c017861a0000000fcfe3baff4428bdd2f363109f00000560133e2efc27fffffdba0134021a5075b8cb0 (by decide +kernel)
theorem h17_88 : Good 19 10 P 9 17 t17_88 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820)] 1 b17_88_0)
abbrev t17_89 : Nat := 0x91b0043c383811c1c40c75031020f8083e1a0e007c001f0011c1d460471800b8306c081b020
abbrev c17_89 := certify 10 P 9 17 t17_89 hosts18
def b17_89_0 := c17_89 28 0x2365fa050d0002c00052282e4603c900090061d8106a068c20808780f078360f12c20048043f000a20121440428247b006de00234004a808212008202404042090021 0xd37bb7fbcdf861400240086802e8483e749029461ff7c016f7fff0002015405f802f93c71783bbac47ebf75817c2e7e2548514fe00002b1ed630e8f5dccc2af0be3d50012936f8c7fff6be0044d40008001ee010797dfc51a00002b72dcd6f8510c6309863103bed0c2207f6301840185077fcf83f8005ffe1ffffe00abd606fc3f7442f83fe287c0178610000b5affc53f6b672f0626fffffdba0134021a5075b8cb0 (by decide +kernel)
theorem h17_89 : Good 19 10 P 9 17 t17_89 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820)] 1 b17_89_0)
abbrev t17_90 : Nat := 0x91b1031cb83811c1c40c75031020f8083e120e027c009f0011c1d460451810b8386c081b020
abbrev c17_90 := certify 10 P 9 17 t17_90 hosts18
def b17_90_0 := c17_90 18 0x3edc9901ff04eee06206000291417230364603c0420804810011b5704d1a07808a10320206184005a80501 0x4e6885b07b3fc1dba5758e3dcbd2f3a317342dd3b518c19b7c6151159d0b0518c3fef802deffc000804be0800000002ab95e841a864231ffa1ae63289efff2027c027d8b5ed7f7f00be1f7cb2eb3c2b8f06101a9a8861e38ca8e5c5d17c17fffcf45fe8ca2e7ca1e243e18400e3c007b1f18c0241cca1b92b0 (by decide +kernel)
theorem h17_90 : Good 19 10 P 9 17 t17_90 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820),(131,0x107b9ac5a928398a320820),(32,0x107b9ac5a928398a418801),(492,0x10639af5a928398a418820),(329,0x107b9ac5a548398a418820),(450,0x10789ac5a928398a41b820),(0x1cd7a9895a0a220460,0x10535c943d8b3984101483)] 1 b17_90_0)
abbrev t17_91 : Nat := 0x12d0046c383811c1c40c71031c20f8083e1a0c007c001f0051808c6047180138102e081b800
abbrev c17_91 := certify 10 P 9 17 t17_91 hosts18
def b17_91_0 := c17_91 24 0xdc1078830c9092a00052282e4606c0c808060120a6680e4e0010883470460a00fad000488005105c60802402678045f2008202104041080051 0x48e7ff32804f0583f93e628c630005e837ee8b3fdf802deffc000804b77f080e317c632c0046c01de63fea33e25fec2a0d1fda8be0cfeb97da27ba2e7c21dc0003ffe028607c4d053fafc3bf0f6b55844b6bab1f5dca8b21041b017e028c6ff34000045f17fffff40017e000027400005204bfdd883c10c67f9098d97e2b8060946e410eb1 (by decide +kernel)
theorem h17_91 : Good 19 10 P 9 17 t17_91 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(0x20f29041,0xf839ac5a9283988518440)] 1 b17_91_0)
abbrev t17_92 : Nat := 0x22b0046c383811c1c40c71031c20f848340a0e007c001f0051410c6047101038386e001b800
abbrev c17_92 := certify 10 P 9 17 t17_92 hosts18
def b17_92_0 := c17_92 22 0x31601ee083c0386580450002914172181e180540830830450598720e8c01e3880050460a001440157805010090200344100680031 0x3d6c603b35c1648e93534ec4fe1442e2c3c58c39c4206802d0b7fdf802df003ffffc02a98fff9ccb8051979ead61efec2ca2a60dafa851eff05d1e3e117fbffbf8013805f118897c3e13c03f802f0000eddc28d8be259a223d6f7422dffc010011f00bfc6deb66e8f82f81f20c7e1efc31837cc87e010aff22006026c02f82e025071a8cb1 (by decide +kernel)
theorem h17_92 : Good 19 10 P 9 17 t17_92 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820),(0x20f4a0a4,0xf839ac5a9093988518820)] 1 b17_92_0)
abbrev t17_93 : Nat := 0x3290046c383811c1c40c71031c20f848341a0c007c001f0051018c6047101038382e081b800
abbrev c17_93 := certify 10 P 9 17 t17_93 hosts18
def b17_93_0 := c17_93 29 0x620c380042aa08e808ba0005022024606e0400a00092283701004860787c830d0c60410402808066f01202001470189803ab0400a0022406758200900122002c4006880031 0x14e30a46728c5bd05096e635d17c246649e013c308000750001ff2f438f884b0001b0001bfefc0168000df041fffbe0156b9d7be30e4630ce00f7c2f306319b0000700051d120c79941e17ffffcc01c83defff8d00affc05448d87e2fc1ffa2674134ed78535344f0b80c6ce7c7063f05fff94013fa3c0001e805780000001e81f1bfe0f40017fbe009bf07ffeffc0018412ff7820f043082e025071a8cb1 (by decide +kernel)
theorem h17_93 : Good 19 10 P 9 17 t17_93 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820),(395,0x107b9ab62928398a418820)] 1 b17_93_0)
abbrev t17_94 : Nat := 0x6290046c383811c1c40c71031d20d048340a0e007c201f0850418c6047031038382e081b800
abbrev c17_94 := certify 10 P 9 17 t17_94 hosts18
def b17_94_0 := c17_94 24 0xc03870053d018d8090100a034045d0002a0009228370200480209180f4d0468e20c00488200507906072ac100480841016020022400188186f 0x14e308f6901c5bebfcdc35adb17fd9be73428085f74331b1e11dc0108c0003be5e87ff1097fdf802d0001f0073c0c87cc178557a197c41ed79cd7f3ff0861073e39790ed46388c326d6413d5ea7f6508a60d804fe11447a1e6c1f84f80000001e98e886201ae2d8cc2f60a199461bc7527d7c7b17e1ec56c142128ca125f24c7be4184094446e2284b0 (by decide +kernel)
theorem h17_94 : Good 19 10 P 9 17 t17_94 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820)] 1 b17_94_0)
abbrev t17_95 : Nat := 0x14e004b4001f07c0c20fc083f020fc083f1a09007c0d1e01278085f0077801de0058280e0c0
abbrev c17_95 := certify 10 P 9 17 t17_95 hosts18
def b17_95_0 := c17_95 6 0x41dfe50072000a1303c140881841 0x99d06f4c6f5f194d05390cd000039fb005700000023ff30c3280093f968c8c60810184a28d2b3 (by decide +kernel)
theorem h17_95 : Good 19 10 P 9 17 t17_95 := growS level18 (certifyS [(423,0x107b8ec5a928698a418820),(98,0x107b9ac5a928398a410c20),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(0x1ee29101,0x1073dac5a9213988518900),(0x20f31420,0xf839ac5a928394c418801),(0x1c868ce278600,0xa06c5a92e118a469df0)] 2 b17_95_0)
abbrev t17_96 : Nat := 0x1c600494001f07c0c20fc083f020fc083f1a018478051e01278085f0017c01de0058080e0c0
abbrev c17_96 := certify 10 P 9 17 t17_96 hosts18
def b17_96_0 := c17_96 11 0xc1085c072000a9c01c260783081ae4f21c030c280cac4004802f3 0x3b7fffbea8918c7000013be89c2940000b849915fb000692af9c5fd6c8e21a84fff78bc220618bbf50347fe463000209ffeaefbb1a057c8313cd1684ab2 (by decide +kernel)
theorem h17_96 : Good 19 10 P 9 17 t17_96 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820),(0x838e430d00,0xe7c1ac5a92020ca730828),(0x721a278600,0xa04c5a92e398a41b5f0)] 3 b17_96_0)
abbrev t17_97 : Nat := 0x90d0046c383811c1c40c75030820f8083e1a0e007c001f0011c1cc6047180130302e081b020
abbrev c17_97 := certify 10 P 9 17 t17_97 hosts18
def b17_97_0 := c17_97 30 0x71d3a03c340802ca01d0204a00052282e480048c0da00092301f0001640d1821010f80610044028082009c070600224004284101200820024404208207b0303e0208404809032f 0xfefdfffeee8061fc5cf14c728b2e7ef7f3f00a7c16f02038402f9efec200f7fbf005b0000ff7fdfd0402580007781ffffc000aa000377de685af8362f8840b062484431bded606325e8be37d61b8d7658c600211efbf0a6c001c3d28055b2c0dd9b37417ceb01d143c4f80ffa003e13c38ed3ed1d84308441a475f1b031b9fd8125009fbf0f7e10867efb006604820d000000c61037c00e49eeff2000057fd7b422805e17c0e144c919d0b0 (by decide +kernel)
theorem h17_97 : Good 19 10 P 9 17 t17_97 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820)] 1 b17_97_0)
abbrev t17_98 : Nat := 0x9250046c383811c1c40c75030820f8083e1a0c007c001f0051808c6043181130182e081b000
abbrev c17_98 := certify 10 P 9 17 t17_98 hosts18
def b17_98_0 := c17_98 26 0x200f1a00052282e0f02d8c0984005010c202c040300a040110786400841180c03271000b0020401d580089189861831c0267808a1802d610024500480031 0x86519489e7bc31ff7e00b6105fff180e318de46122660505fbfdd45bcb85307c424a879f0c2ffffcf3ffe8b78000cc330062feffbdac020859c26dcae8cd417c7c003fef89a9f25009107ffef3a0189a0000f800021f57ff40004b0001f00720f27bb9bd9e0c738100060125f01496793c2c80003ffe013779f116f9e605f0630a371426fff0ef83f09fc0300003005504301ccb2850b2 (by decide +kernel)
theorem h17_98 : Good 19 10 P 9 17 t17_98 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820),(329,0x107b9ac5a548398a418820)] 1 b17_98_0)
abbrev t17_99 : Nat := 0x346004b4001f07c0c20fc083f020fc482e1a09007c0d1c01278085f0037801dc0058280e0c0
abbrev c17_99 := certify 10 P 9 17 t17_99 hosts18
def b17_99_0 := c17_99 20 0x4a816a0d0e000485c072000a1503c181093c0b0402202184182080105022020073e4163800899054e00ecc410280209 0x1047d497f647463ce8ad847e6f17fbf7037020c00004fffffe7f00147fffffd200145f8f843c06062aa0140159000a0f75a2c31e9bfffffe000be07b7e0f80218c6d0c5e183be165fffc0980228debb3a0e1630be8089240e2146bdbb6df8f0aa0ae9fff0458942060b913ff9daf547d305f067140a60342b2 (by decide +kernel)
theorem h17_99 : Good 19 10 P 9 17 t17_99 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(423,0x107b8ec5a928698a418820),(0x1ee29101,0x1073dac5a9213988518900)] 1 b17_99_0)
abbrev t17_100 : Nat := 0xa250046c383811c1c40c75030820f848360a0e007c001f0051408c6043181130182e081b000
abbrev c17_100 := certify 10 P 9 17 t17_100 hosts18
def b17_100_0 := c17_100 28 0x803c73028c2002a00052282e002241e05b181328012041840430a040108022014040880844a7806564008401d3c032780102200260002803ab01202009bc108080031 0xac837fa2c09e817af28a030b7e1043efeb80187fbf005b0640130d7f18c7dfd8fd100145e46122660505f7fb9178078a2710d871cba2bfffff0000000bee3fab58c410b700000007766ff0fff97e2f83e1ca6c1f8aea111b5ef0455f3fce2c3bf217c00104a9ef5009107fff0ba0189b0000860000000ec7fffa003fef7ff46004b2fb3c0a975f8c3cd1b7c96902187fa430bdc12c6046c032f45704301ccb2850b2 (by decide +kernel)
theorem h17_100 : Good 19 10 P 9 17 t17_100 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820)] 1 b17_100_0)
abbrev t17_101 : Nat := 0x34e004b4001f07c0c20fc083f020fc482c1a09007c0d1c01278085f0077001dc0058280e0c0
abbrev c17_101 := certify 10 P 9 17 t17_101 hosts18
def b17_101_0 := c17_101 18 0x2c1618700f4e80604044800485c072000a022042e0580c3f06083010240220987930020a016ec01048007f 0xdec603480910be0c7bcfee802b821383ff10803184e1003e307861fff6000730001d8f849f01ef67079e102593e159c07e3f83a0005c01857fe707a6102cc7c30f80f781ede26dd8e3089e342e35f05983431688081c6300020113813d07b77d78828c41019112a48b1 (by decide +kernel)
theorem h17_101 : Good 19 10 P 9 17 t17_101 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(98,0x107b9ac5a928398a410c20),(423,0x107b8ec5a928698a418820),(0x1ee29101,0x1073dac5a9213988518900)] 2 b17_101_0)
abbrev t17_102 : Nat := 0xb090046c383811c1c40c75031820f8483c1a0e007c001f0011c1cc6047101038382e081b020
abbrev c17_102 := certify 10 P 9 17 t17_102 hosts18
def b17_102_0 := c17_102 30 0x8048c00058029f80b0d01e18090100a034045d0002811012182f0200500049141b808024603c8607ee083105c60840640d187c07040120022701898008508202091bc002880031 0x7f103abaa082cc02f8a01ff059bc6fbb2641917c83ffb003f11c77b0ce958c200002541f4fb1fc0a20001d40007ef071d107bdef8022009600037fdf802d0001be07fdff8402a83fff0039b93fbc0332017c2f7bae16314c00017ff009a07d3ed7f027f9a18f6a6d94319b23f3bbfe29830458e0470031d8b45cf5a6299dae8a8b689e1c769f68ec218641889cd0b7a18fac0d87c54f85fbc207441e82e025071a8cb1 (by decide +kernel)
theorem h17_102 : Good 19 10 P 9 17 t17_102 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820),(421,0x107b8ac5a928399a418820)] 1 b17_102_0)
abbrev t17_103 : Nat := 0xb1900c6c383811c1c40c75031820f868381a0e007c001f0011c1dc4047101038382e081b020
abbrev c17_103 := certify 10 P 9 17 t17_103 hosts18
def b17_103_0 := c17_103 18 0x7b26d2b7fc934c7c660246808b811012182e21214363186c430006210054100882009807df40c1c20048808d 0x1ffffffffffffffff8400001727c60e6b1693381bb5d43c27772f4580abd758c6943ef5fe5c0b78000fde0e3a20f77bfe8c061005ffdba2e695708c3c3e107dd9b918554abbff589a0091ded7c278000db1ad5fb422583cc58ccdf4431a1cb73e1e89f180042f4b8e8c68bbe1783d06101ca96990b2 (by decide +kernel)
theorem h17_103 : Good 19 10 P 9 17 t17_103 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820),(421,0x107b8ac5a928399a418820),(0x1ec82dc9390c340820,0xb625af829c220ca732001)] 1 b17_103_0)
abbrev t17_104 : Nat := 0x8207404e0011f07c0c20fc083f020fc483e0e0c007c0c1f032780cde00378015c005838160e0
abbrev c17_104 := certify 10 P 9 17 t17_104 hosts18
def b17_104_0 := c17_104 16 0x208029501d020f8050d40042401b50040a831330646064740996808e50183f40e0c018281011 0x1000ff1affc53060a10072c000057000013fffffffbfff8be0d6ce5a70f51853ff95df88a0f878c9d1a2bba41877e120031e00149d01342dd00031f93ff0bf63f7be6b840b7abebe7034d4186350b9e4e6ee18e2f009c1645d18c0812d247a86b0 (by decide +kernel)
theorem h17_104 : Good 19 10 P 9 17 t17_104 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(423,0x107b8ec5a928698a418820),(230,0x107b9ac5a92831ca418820),(0x83dac59d464950220460,0xf8398d398a25a92102083)] 2 b17_104_0)
abbrev t17_105 : Nat := 0xf210046c383811c1c40c75031920d848361a0c007c801f2050318c6043181038382e081b000
abbrev c17_105 := certify 10 P 9 17 t17_105 hosts18
def b17_105_0 := c17_105 21 0x4109010634045d0002900312282e800248a0d9140f1c8c69b00c200284009049ce9a20c7051819010132200226019388005 0x10cc0e84a4ee863ffff7fafc02a8000760404018bb0d7a20f7bff0082012ffbf005bc10000000055ae75927484e8c2e8745de8c27a3597440e8515ae80005f402ec145fffe9a00beb647aca4da165fffffd18428be25d8ccd6d4318008d80396feef2c22045ba40361fc8c017c0001fcc10406e6904b2 (by decide +kernel)
theorem h17_105 : Good 19 10 P 9 17 t17_105 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(450,0x10789ac5a928398a41b820),(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820),(357,0x107b9ac2a9283996418820),(0x831ca59cc548901,0xc7a9b03b841594c41a500)] 1 b17_105_0)
abbrev t17_106 : Nat := 0x61240046d18184180c40c71031c20f8083e180c007c001f004180cc6043181118182e080b820
abbrev c17_106 := certify 10 P 9 17 t17_106 hosts18
def b17_106_0 := c17_106 11 0x1c4c149918174000a4505c4460ba4930320280e4c004280501 0x75aee3c8ad5230a510b7a01b42d800077fbf005b9ce840027802fd017003a0134f85de78ba518cbf2eeba2e7062fd12c335f3c29933fffffd000618270106e4404b2 (by decide +kernel)
theorem h17_106 : Good 19 10 P 9 17 t17_106 := growS level18 (certifyS [(421,0x107b8ac5a928399a418820),(131,0x107b9ac5a928398a320820),(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820),(329,0x107b9ac5a548398a418820),(230,0x107b9ac5a92831ca418820),(0x20f690a370440,0xf8048c5a9283986d281c2),(0x7358a5a4a220460,0x107b5ca4b1683984101483)] 1 b17_106_0)
abbrev t17_107 : Nat := 0x33900ce4383811c1c40c71031c20f868301a0c007c001f0071019c4067101838380e0e1b800
abbrev c17_107 := certify 10 P 9 17 t17_107 hosts18
def b17_107_0 := c17_107 20 0x39d8c8e09b0313606364047c0280a0c016022f00014088090c172283681004300c8a0e30498e061b568001a4400c80039 0x2d8c2315b87b8c7c77f37e1040b68b60ffba238fdadeb294299000015a109c1fee851ee43e0bc0006e0001f7c1c7441ef7c00004025800077fbffbcc800618cef3c3175dc98ca05e025e338a6e903dfefc2782fe317ab1f461071eb47e5c9063304c5e9822682e025071a8cb1 (by decide +kernel)
theorem h17_107 : Good 19 10 P 9 17 t17_107 := growS level18 (certifyS [(450,0x10789ac5a928398a41b820),(65,0x107b9ac5a928398a418440),(527,0xf839ac5a928398a418820),(230,0x107b9ac5a92831ca418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(164,0x107b9ac5a9283988518820),(131,0x107b9ac5a928398a320820)] 2 b17_107_0)
abbrev t17_108 : Nat := 0x52900c64383811c1c40c71031d20d028381a0c007c201f0850818c4067031838380e0e1b800
abbrev c17_108 := certify 10 P 9 17 t17_108 hosts18
def b17_108_0 := c17_108 21 0x601c3000b3c444c0480a00056022e4605d04009141b00e023830c7051821250400a041040024850e30d1860239c027380039 0x20b07f20d4118c7af7a61e5902ba10a3a146051a00023fff8000dce87ff107be0000400097fdf802d87a20743bb6b9d164bfe0c3f06bff2004d3fc9d02bfb40c35b000a427882f800038039feff003f908b24ff6f40004dee7c41c445417f0775faf582887df0f400f80618372006a30b43282e029071a4cb1 (by decide +kernel)
theorem h17_108 : Good 19 10 P 9 17 t17_108 := growS level18 (certifyS [(450,0x10789ac5a928398a41b820),(65,0x107b9ac5a928398a418440),(230,0x107b9ac5a92831ca418820),(395,0x107b9ab62928398a418820),(0x20f524a4,0xf839ac5a5483988518820)] 2 b17_108_0)
abbrev t17_109 : Nat := 0x860750580801f07c0c20fc083f120f8483e0a09c07c0c9e032780c5f0017c0159005838160e0
abbrev c17_109 := certify 10 P 9 17 t17_109 hosts18
def b17_109_0 := c17_109 20 0x862080444d40a8263505265901e00029580b60002060842e03900050e01f40e0c0300a02730021a002140208a240f 0xdeffffefffe2de79dd97462e861f4f7160e84bdb8c1ef244bbd141a07f4517c0006fbeff7ff10457ff01ffb51bf8c3801ffb23f8a69f7a00c60003bdfffe7fa300b6d635f3f9e3a0c7000c139a2e7794ee4590000003fff78c206fa114599d0c716063caf0318c6cc5dcdbc1144097a16a8b04b0 (by decide +kernel)
theorem h17_109 : Good 19 10 P 9 17 t17_109 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(131,0x107b9ac5a928398a320820),(197,0x107b9ac5a928394c418820),(423,0x107b8ec5a928698a418820),(0x6aa0849d86595e220460,0x8139462b4f04b16103c83)] 1 b17_109_0)
abbrev t17_110 : Nat := 0x4cc010835813207c0c20fc480f1203c283c060cc44c0d1303178045e01274089d0218330a0f0
abbrev c17_110 := certify 10 P 9 17 t17_110 hosts18
def b17_110_0 := c17_110 15 0x3110405828f201410025601c2808840194c8169501c8004815c5c68160703c001c901b3 0x3f3043a2e4fe18437cfbffe70030f10bd453e2b8bf7f9fe743d800c09c7f96f086014d7e24fbbd98aa819b03df30a75c001082000b79480041a8c01846b4fb50d74918e0857ffee24ba79b78a0a06318353cd36ef0431c4d2b8d089c8b1 (by decide +kernel)
theorem h17_110 : Good 19 10 P 9 17 t17_110 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(230,0x107b9ac5a92831ca418820),(98,0x107b9ac5a928398a410c20),(288,0x107b9ac5a808398a418829),(164,0x107b9ac5a9283988518820),(257,0x107b9ac5a921398a418900),(0x20f5a4e330940,0xf839ac48168188a43982a),(0x1ac59d464152320440,0x107b98d398655a90148082)] 1 b17_110_0)
abbrev t17_111 : Nat := 0x4cc110835813207c0c20fc480f1203c283c060cc44c091302178045e01274089d0218331a030
abbrev c17_111 := certify 10 P 9 17 t17_111 hosts18
def b17_111_0 := c17_111 31 0xecdc620c80c794100a02c04821c9821750386401044002d20012f00610404201c86c0789816800149c05a340700212c200441938004540726041460180a00111204200f4c480088801 0x987eaf7da10461fffff8c0208b3180908216c42f887fedc800906128000fffa015ebfe35f66c0aa1ff13fd037b184019f46003057001410000315df80b6be03605f731fc0fe84b200005fba053fa7975842415d6dc447be10aa40ee00a6027ee81f4a8b850bef76f7c1fc27f841ff7c41c0ac80337ff32ff8813c1ec02572a9b8ca067c017ef79c97ce2580df005e801fff4018a600036b2444e076a6db9903d5259274f04b07c00000070032c46681c549c8b1 (by decide +kernel)
theorem h17_111 : Good 19 10 P 9 17 t17_111 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(257,0x107b9ac5a921398a418900),(98,0x107b9ac5a928398a410c20)] 1 b17_111_0)
abbrev t17_112 : Nat := 0x4cc510835813207c0c20fc480e12038283c060cc44c091302178045e0127409910218331a030
abbrev c17_112 := certify 10 P 9 17 t17_112 hosts18
def b17_112_0 := c17_112 19 0x1d9b922173024e2200484208410150686a8b0b711302c000ca340700212820040480805092e0170401401f188327 0xc580007ec74031a7fe7e0ffbe2df80000080005920000000fffdbe47fe1c5790f127aecb417fb44d081cd005ffed7e257c4bde7faa132e817fb0089fe20e0564019bfffff40389fe628821bfff6f7fee05126e8b5f9c4b055b55602100c31a3a6e7fdb10c6c045ff5845cc20346b8b94b2 (by decide +kernel)
theorem h17_112 : Good 19 10 P 9 17 t17_112 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(257,0x107b9ac5a921398a418900),(0x1ac59d464152320440,0x107b98d398655a90148082)] 1 b17_112_0)
abbrev t17_113 : Nat := 0x5cc010835813207c0d203c480f1203c283c060cc40c0d0303178045e01274089d0218330a0f0
abbrev c17_113 := certify 10 P 9 17 t17_113 hosts18
def b17_113_0 := c17_113 27 0x21c808c58040260c4d40e1890c15034640105001089025900e65803d3007a700b002125c01c00829368ce60b001060820c044820c80f0d20726041440179e03c3 0x61e7465fe7c2cbba0e394f8fe31f89ff421a89fc1083ff6fe2b800284e04f7ef81027f0401103ff15400004000f0572c97f861e8033ce41a09efa064c1e7102ff7c2007c4116303a2fe853000909c00f77dec09b001013fa715e841d157e54114ff0a45fa045c08f805300820ffbe2683f5d877bf7e3180010c8015c59fcf5c273a538c2f7826f044508bffdb99f80634ef9bff844b4866c5e381c4b2 (by decide +kernel)
theorem h17_113 : Good 19 10 P 9 17 t17_113 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(257,0x107b9ac5a921398a418900),(288,0x107b9ac5a808398a418829),(230,0x107b9ac5a92831ca418820),(98,0x107b9ac5a928398a410c20),(164,0x107b9ac5a9283988518820)] 2 b17_113_0)
abbrev t17_114 : Nat := 0x82302c64383811c1c40c77031020f828380a0e007c001f0051c10c4063101838384c061b000
abbrev c17_114 := certify 10 P 9 17 t17_114 hosts18
def b17_114_0 := c17_114 27 0x10d10e00f1c031b4031e01405808bc0005022024305c8a0da04012063e1b18c0018c4c2384022180441e15840090012200e9c001480071141ce10014307380481 0x63035ae143f16f80a0e7d5f82c8500c8f0740c61dfffb34800517d0851ec7f0288000dc0003ef838e883def80000804b0000ec3dfdfc1df69def77f00c617022c984d19063a8fb672988a2b80066d3c4d00000001efebfffffe25a0000000f41dffaa4d4ff18f5e9cbde189a000002d2857d4d7a26c570077af73631a005600341eec428bff30031065031074accb2 (by decide +kernel)
theorem h17_114 : Good 19 10 P 9 17 t17_114 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820)] 1 b17_114_0)
abbrev t17_115 : Nat := 0x38600594001f07c0c20fc083f020fc481e1a018470049e02278085f0017c01dc0058180e080
abbrev c17_115 := certify 10 P 9 17 t17_115 hosts18
def b17_115_0 := c17_115 19 0x1010250705a82630e01e9d00c80028540f2001a08804080880821001124008600d38800500b2e00dcd000a80205 0x41effffb17f230881f209fe23031c7437e001a78be0c7bcfee802bfffcc2cc08fffffe7f0014600002705be0e191d40c20100042e000186927d05c9cff18c201005fc89b5ef5f84e5d02f8e49811011400184bf9f7b002897dde78032045504221803cd1863000002b062034a78182b2 (by decide +kernel)
theorem h17_115 : Good 19 10 P 9 17 t17_115 := growS level18 (certifyS [(197,0x107b9ac5a928394c418820),(131,0x107b9ac5a928398a320820),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(0x7b8c428d01,0x1073dac5a9213906628900)] 2 b17_115_0)
abbrev t17_116 : Nat := 0xdcc040835013207c0d203c480f1203c283c060cc40c0d0303178045e01274089d0218330a0f0
abbrev c17_116 := certify 10 P 9 17 t17_116 hosts18
def b17_116_0 := c17_116 18 0x12981803096a2060c0445800a83438020240204400cc80730020a1603c008690419006e60c1c4806280719 0x14a8c70651745bad5be3dec8417fc08001d800abf8efc2d87e16409030f1f166308073d840060ae00001fff802bf8ffffc82137c1fffe0ec45781dfe517b8a17fd38af420e8aa9ffd086710002de40030c60f3bce7c05f8c6020c800784d0661f20a009063befeefede4534820b4d079d0b2 (by decide +kernel)
theorem h17_116 : Good 19 10 P 9 17 t17_116 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(98,0x107b9ac5a928398a410c20),(257,0x107b9ac5a921398a418900),(288,0x107b9ac5a808398a418829),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(0x1ee4a0a320820,0x1073dac5a9093986229001)] 1 b17_116_0)
abbrev t17_117 : Nat := 0x882640c64383811c1c40c75030420f828380a0e007c001f0051c04c4063101930184c060b820
abbrev c17_117 := certify 10 P 9 17 t17_117 hosts18
def b17_117_0 := c17_117 26 0x39cda1d1f118032051c42028102146736c045e00089141b408024306c0280883e30d8c60f02c200882005a18265000400148400d0010a1119d008f8181f 0x2026d1e0efc2ba67d2e849d086142e07af27853e10fc20dfc000006000aa097ca1df07c1841006001e784309e103c20f7bffffc0012c0003bffefc01bfb220f427e8af7c27ffdfc3c2ffe7fdefc0030bfb4eb67e01da186c9c351832b16e7a1129413745fdccb1d1084b0fc96c8022ba405cc391ffd43fc3053077fe2d353fc638aa01639cc7463083fe87c00f8633a1ffc41e82e029278a0cb1 (by decide +kernel)
theorem h17_117 : Good 19 10 P 9 17 t17_117 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(65,0x107b9ac5a928398a418440)] 1 b17_117_0)
abbrev t17_118 : Nat := 0x92600c64383811c1c40c75030420f828381a0c007c001f0051804c4063101930184c060b820
abbrev c17_118 := certify 10 P 9 17 t17_118 hosts18
def b17_118_0 := c17_118 37 0x21b1f4c7c71109c420280701805c620034108280b0100072c045e000881101240024606d04009141b40802442048014883e39038604104200882005011020f24c0042800691c1c60bf8e243388805461368047c0c0f80c1f 0xeecfbee03e1549a26c5df0023080003efffa38c04145be7375ef842cf2301cdef6c59b34002046108c2000fbf6880166000000800016fff7fffdb00aa000370000ffc1ff841df83dfc84025800077fbf005a0001d400043c108001f8055ce7441d4b1b17fb6fffea009bf81179f07cc2f8430f7bf07ca31cf42252826e8be6c4ad84018a65c228001b00187081129373f45ffff2ff80013c19f462e9e1d18c1bf0c5fe18030939f00f401360000000804f07bb0f7fff806326c9dba7c269d0ffe20f41fff801c82e025078a8cb1 (by decide +kernel)
theorem h17_118 : Good 19 10 P 9 17 t17_118 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440)] 1 b17_118_0)
abbrev t17_119 : Nat := 0x218600594001f4780420fc083f020fc083f18018478049e02278085f0017c01de0050180e080
abbrev c17_119 := certify 10 P 9 17 t17_119 hosts18
def b17_119_0 := c17_119 10 0x141159700b0981e0e0840c30883a32004a0062600e980089 0x733fb5d16abc5f403e0b847815c00000e50040308000000203006107ce877af890328cc5023b2134001282ffedb82b87a2a880151408e00614430980d410eb2 (by decide +kernel)
theorem h17_119 : Good 19 10 P 9 17 t17_119 := growS level18 (certifyS [(423,0x107b8ec5a928698a418820),(197,0x107b9ac5a928394c418820),(131,0x107b9ac5a928398a320820),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(329,0x107b9ac5a548398a418820),(0x7b8c428d01,0x1073dac5a9213906628900),(0x83da639420,0xf838cc5a9282b4e418801)] 3 b17_119_0)
abbrev t17_120 : Nat := 0xc2302c64383811c1c40c77031120d828380a0e007c001f0050c10c4063101838384c061b000
abbrev c17_120 := certify 10 P 9 17 t17_120 hosts18
def b17_120_0 := c17_120 29 0x601c3803c700c6d00c7a0c016022f000140880a04052182e400c48a0da0401800121b18ca00883c8b8984618044200492c0b00a021131c004880029000e220f1c200280481 0x1c1fc6c9ff8a3c05073eafc16428064783a0630f141ed27fdf8bfdc87c178000dc0003e783af083dfff7e00df00010f7bff904025800077ffef8037ed3bffe7f908c20b25e7d6818b7f026400000018649487f9b2485f5d003369e26ffffffffe25a79498ffe258404ffc0148061a983dcfbc215fcbfe8cc30785fd7a82f78626942bea6bd1341a73bac14d818c2219022cec630c00743d08851065031074accb2 (by decide +kernel)
theorem h17_120 : Good 19 10 P 9 17 t17_120 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(230,0x107b9ac5a92831ca418820),(450,0x10789ac5a928398a41b820)] 1 b17_120_0)
abbrev t17_121 : Nat := 0x1b07c20383811c1cc0c73031ca0f0283c0a0f007c201f0811c1d47047031038384e0813820
abbrev c17_121 := certify 10 P 9 17 t17_121 hosts18
def b17_121_0 := c17_121 10 0x18787e03134068e58045808bc000520062014048a07c3823 0x3af69a5c2b18187f2efe8d609bb82070ffd882fe70f477f8f02d8000dc3117e20f67fabe8df12f8bf01fd808abbe799e97fd30c69281c1618b00b3 (by decide +kernel)
theorem h17_121 : Good 19 10 P 9 17 t17_121 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820),(487,0x103b9ac5a928798a418820),(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(450,0x10789ac5a928398a41b820),(0x6b1ea49d0659483,0x105398d2bce64a16320820)] 2 b17_121_0)
abbrev t17_122 : Nat := 0x8c2640c64383811c1c40c75030520d828380a0e007c001f0050c04c4063101930184c060b820
abbrev c17_122 := certify 10 P 9 17 t17_122 hosts18
def b17_122_0 := c17_122 36 0x81e3e230042082c44471080a001a501cd8801930042500848830800396022e0440490009141b408024306c0680c00099c18620f8c36318781b011020f24c2008820050801a41484401480085102ce0507c060fa0005 0x299f3be13ec21850b81ed09e14f83af083700007e00143df93c2cf77dfff7f2f0be0015e103400f8c217f83ff08377ffff803b10041f00fe15fff7fffdb00ab8000ffc1ff841df83ffc80025800077ffdf8037a068be38bc2a802e839e8851ce72fbfffe017d175fcec3ffcffbdf800617f69d5f9f23ca30c00000007f64d4000d900b680000003d9e844a4dcdd17cffd4b2b0114c1afed2ba98230841f5fe6db7c61512a4af88315401d6b9ad8c610802f07fe10c7ffffc01bdb0b1e5efc29820519e92b90b1 (by decide +kernel)
theorem h17_122 : Good 19 10 P 9 17 t17_122 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(131,0x107b9ac5a928398a320820),(65,0x107b9ac5a928398a418440),(230,0x107b9ac5a92831ca418820)] 1 b17_122_0)
abbrev t17_123 : Nat := 0x5b07c20383811c1cc0c73031ca0f0283c0a0f007c211f0011c1d47047021038384e0813820
abbrev c17_123 := certify 10 P 9 17 t17_123 hosts18
def b17_123_0 := c17_123 20 0xcc5c7c0e4e0002b01172302e0380406809140f87046080569c09c1c13040220e0bc30068808d406d600144001880501 0x460fb7a72aa718ca130537a9f030ffbe00b4e87ff107a0c1c200e7c0feffc07c7422aef9e67a5ff4c31c08f0c1f115bfa4217422883e07fc041000a12fdfd0e1a9137d05fffd800ab0fffdf7fa400c64cff8002ec0187fc803e27cfa18cf081e107a15e81fbff5f184023250f1b8eb0 (by decide +kernel)
theorem h17_123 : Good 19 10 P 9 17 t17_123 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(296,0x107b9ac5a909398a418820),(395,0x107b9ab62928398a418820),(421,0x107b8ac5a928399a418820),(487,0x103b9ac5a928798a418820),(32,0x107b9ac5a928398a418801),(450,0x10789ac5a928398a41b820)] 2 b17_123_0)
abbrev t17_124 : Nat := 0x3cc00c3c003f07c0c20fc083f020fc680c1a0304700d1c0317c005f0077001dc0038300e0c0
abbrev c17_124 := certify 10 P 9 17 t17_124 hosts18
def b17_124_0 := c17_124 14 0xba01a000506082040c42e03a0c052000ac0f0d4799881d3007a620014022081051 0xffbe0223fc5107fc4c1be038c28c2f052fb061864e0003fef005f0000e8000d83c96b60018031f1a1cfc3a1341fbae73f78818dffffa007aa62e829d0960eab3a31ec61862e6083a907518c0850c4c2256b0 (by decide +kernel)
theorem h17_124 : Good 19 10 P 9 17 t17_124 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(32,0x107b9ac5a928398a418801),(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(98,0x107b9ac5a928398a410c20),(0x20e394c448500,0xe7c1ac5a820290e618928)] 2 b17_124_0)
abbrev t17_125 : Nat := 0x43c400c3d003b07c0c20fc083f020fc680c1a0304700d1c0317c005f00370019c0038300e0c0
abbrev c17_125 := certify 10 P 9 17 t17_125 hosts18
def b17_125_0 := c17_125 13 0x2802d2e8060c104081890d230b80e830148002b03c3008822074c01e981061 0x41e2c41679ae0ca13f79040506185185e0a5f60c30c979e287e210be30efbfdf84d0000e8000d83c96b60018031b1075fffc49082011cdcf0c637fffe801e83d60a2ab475194085086c2256b0 (by decide +kernel)
theorem h17_125 : Good 19 10 P 9 17 t17_125 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(0x838e53106248500,0xe7c1ac5a820290e610d28)] 2 b17_125_0)
abbrev t17_126 : Nat := 0x13340242c383811c1d40c33031020f848321a0c007c001f005100d44033181128082c0c0b030
abbrev c17_126 := certify 10 P 9 17 t17_126 hosts18
def b17_126_0 := c17_126 35 0x4011f000629330c0280a8193407a6084440980918174000a4505e0400c04012181e02c0540d1883e3110221a28c2e0d811015307fb802082500042004903ef1008a0a439d00031400668141f040220307c0026c302f 0xe000015cf3be4d3c1b8bf0002e401fc9fbf83528459f18001d8026d047e1f06918be000786d17c2bffff3a1f6842d800077fbf005bdfffc0108055fffc016fffdf006e0f420f0777de5ffdf87a2ffa0000d8025dfc3bef4abf0bffe4fcfe3ab167a23dc412dc430d408c1e03b42dbfd97dac6c518ef85e82bab17dfe778003c016c2140c1308fc30d5f9e5a268f0bf868dd5b418a60dbb7a7b83c8c68413a86010a60287c03784d8a5fe7831c886380007fff9f8037a000420ef3dcfef20184101a967444cb0 (by decide +kernel)
theorem h17_126 : Good 19 10 P 9 17 t17_126 := growS level18 (certifyS [(230,0x107b9ac5a92831ca418820),(164,0x107b9ac5a9283988518820),(32,0x107b9ac5a928398a418801)] 1 b17_126_0)
abbrev t17_127 : Nat := 0x96344242c383811c1d40c33031120c848320a0f007c001f005040d41033181128082c0c0b030
abbrev c17_127 := certify 10 P 9 17 t17_127 hosts18
def b17_127_0 := c17_127 25 0x40f1fa065700cbc4006c2011a04562600420808881120102084448a0b9180f0160240c7e808da0401200420f0ac200280031105c60031402228141f 0x2cefebff0760184ffffb003f000a800002be013798f7e48009b7c083c427042fba017431d17ba30dffff7801cd0c4135c8400be3fff6918f805defffe000402ac5d07bc1dfe0011f6dfffd401377ee9e5d171c18c7a1ed6f818918cfe3c23e0228ffca0000001568bee2d154785f07756c281d84635963281be8a230004100020187f3fffffd0003082e029078a4cb1 (by decide +kernel)
theorem h17_127 : Good 19 10 P 9 17 t17_127 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(164,0x107b9ac5a9283988518820),(230,0x107b9ac5a92831ca418820),(32,0x107b9ac5a928398a418801),(0x1ee8358828480,0xd73e085a92c39820188a4)] 1 b17_127_0)
abbrev t17_128 : Nat := 0x4ee000895011f07c0c20fc48071201c6806060e04440d1103644085e0017800dc0018380e0c0
abbrev c17_128 := certify 10 P 9 17 t17_128 hosts18
def b17_128_0 := c17_128 10 0x40cef808af9118c2008a00050087e100840c44030018480189 0x19e7ea1be5a617fbb277fe212c00c062479af0ca1a20d9cad260658004b36020531a1a0033f81f0ee5b7e86348fe501a83f09c1830b031823018b04910b1 (by decide +kernel)
theorem h17_128 : Good 19 10 P 9 17 t17_128 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820),(257,0x107b9ac5a921398a418900),(0x20d73107304a0,0xd7b20e5a92740404188c5),(0x1cd8316450d22,0xc7b5d020c48398ab52420),(0x20e5a0e430ca250520,0xe7c1ac4040b20c4731549)] 1 b17_128_0)
abbrev t17_129 : Nat := 0x4ce000c91001f07c0c20fc48071201c28360a0d844c0d13036400c5f0017c00dc001838060e0
abbrev c17_129 := certify 10 P 9 17 t17_129 hosts18
def b17_129_0 := c17_129 17 0xc2110012c860cb241e8343103669403c200885c072000a0021504008380f40022007cc018284021 0x1fe14bcef04badf5de7fbd00c2f07fe1076720759104441840112a7fff4570f045dfffbb0c3fef8211344d64dff7ffdf00638000e8008f8039b1ff7ff60805bfff7e00dcee3be23d8510ca3fdc3e9fd8a60847084041462cd1562afb718c0860a0b1a54b0 (by decide +kernel)
theorem h17_129 : Good 19 10 P 9 17 t17_129 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820),(32,0x107b9ac5a928398a418801),(296,0x107b9ac5a909398a418820),(0x838e430ca258540,0xe7c1ac0812820c473156a)] 1 b17_129_0)
abbrev t17_130 : Nat := 0x96144242c383811c1d40c33031120e8483a0a0f007c001f0011c1d41033181128282c0c0b030
abbrev c17_130 := certify 10 P 9 17 t17_130 hosts18
def b17_130_0 := c17_130 28 0x8363f40cae01978008d2010ad2d4d0002914172301e480060400d011b04202a068e40e1ae0630c8a601104002680501200420f0ac2004800950088a000c41c1780901 0x2cefebff8761184ffffb003f8005ffe1ffffe00abbe7eba3fec42f8070fffff20061fefc016f7fff0002015405f802fffebe00dfb90f7e2f09b79f843927fa2ffffe1ec00137be00000012ffded143c28aa0e7ad017c130c72700d752ef82f8993d2aa410631b60106383ec598127f1e11f0114500000007b65dad61067c2fca125b05b9bc31c13ee83e407c3199f6b5fe98515d14cf80fc09419cb8094b0 (by decide +kernel)
theorem h17_130 : Good 19 10 P 9 17 t17_130 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820)] 1 b17_130_0)
abbrev t17_131 : Nat := 0xd2144242d282811c1d00cb3035020f8483a0a0f007c001f0011c1d0d033581128282c0c0b030
abbrev c17_131 := certify 10 P 9 17 t17_131 hosts18
def b17_131_0 := c17_131 20 0xa02fe04225a429b50430009a800148a0b804454b80604404a60580f01040224107c0280c08019078600255017180821 0x130063ba3d8e8c25c0783fd5c02ff83cfe5001349812578683430e90dae7a80c2dff7e00b40067c01cf1ebe785970c31fa40531592a2dc77e1a12a758be24846bd8b5d184affdffffc016ff7fff3f812d80010ff6e217d225d639f333dd10bf3d02503ce0a7caf75e88c42bc3b2f1d3a03c194101a9074accb0 (by decide +kernel)
theorem h17_131 : Good 19 10 P 9 17 t17_131 := growS level18 (certifyS [(450,0x10789ac5a928398a41b820),(32,0x107b9ac5a928398a418801),(230,0x107b9ac5a92831ca418820),(421,0x107b8ac5a928399a418820),(0x83d8b4a08370440,0xf805ab62909398a3201c2)] 1 b17_131_0)
abbrev t17_132 : Nat := 0x476000cb5001f07c0c20fc083f1209c68241a09007c0d1803660085f0037000dc0018380e0c0
abbrev c17_132 := certify 10 P 9 17 t17_132 hosts18
def b17_132_0 := c17_132 15 0xa0d0cbc4180da341802400242e0386c0b4080a0380440f18148f0011201104010280109 0xbbadc690565e318503835fb4e86112366f6e413c0038001cfff400039effc000804b35c200803f00c3c3efcb9f9342ff0bdffffdf00be3d0d41c33be18785daedf41a85f084470c4ddf8c210036fffa0177a27c41019102a48b1 (by decide +kernel)
theorem h17_132 : Good 19 10 P 9 17 t17_132 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(296,0x107b9ac5a909398a418820),(98,0x107b9ac5a928398a410c20),(423,0x107b8ec5a928698a418820),(0x839ac59d4448d02304a0,0xe7c18d390625840a4a0c5)] 1 b17_132_0)
abbrev t17_133 : Nat := 0x8c5240cb4001f07c0c20fc482b120ac28340a0d007c0d130127009530037000dc0058280e0c0
abbrev c17_133 := certify 10 P 9 17 t17_133 hosts18
def b17_133_0 := c17_133 21 0x40c93307069c02d0200c0009200121701e080084031001120f02c02208580f00a020136d41ad802050210201804008281031 0x1779d31780de463c26b3a0087f17c1946b283d1e308470799e0a2c31e0f8c2039fff60007200037e007c06780000003dece0feba04bfc233e188c0b2c7f783cf081674e031f0c3e05ff07ff40004bfe3d5899f638c2128849dc51b184001c6030402cfb3ff7c0599c617fbd18bfd13c00c7ce17828c41018892a90b1 (by decide +kernel)
theorem h17_133 : Good 19 10 P 9 17 t17_133 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(98,0x107b9ac5a928398a410c20),(423,0x107b8ec5a928698a418820)] 1 b17_133_0)
abbrev t17_134 : Nat := 0x8cd240cb4001f07c0c20fc480b1202c28340a0d044c05130127009530037000dc0058080e0c0
abbrev c17_134 := certify 10 P 9 17 t17_134 hosts18
def b17_134_0 := c17_134 17 0x3b20308202901140808c4c93200121701c1e0383c0b0193601404400481081809e6003dc400280105 0x1f485187a4df4637ff3f842e0a20d820c1ac138c7ff9bf90c0144032fff9f89bffec000e7ffff8037f000000004b8f802301e8fe0f800c00061de7c1ffe00017c5103de10c0218fd9fd3e02cce30c07e605fe89f22002e077ffbffe1c027c4101c892990b1 (by decide +kernel)
theorem h17_134 : Good 19 10 P 9 17 t17_134 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(230,0x107b9ac5a92831ca418820),(98,0x107b9ac5a928398a410c20),(0x20d7b12741880,0xd63a0f5a8e64a0a018824)] 1 b17_134_0)
abbrev t17_135 : Nat := 0xccc040cb1001f07c0c20fc480f1203c28340a0d044c0d13032700c5f0037000dc001838060e0
abbrev c17_135 := certify 10 P 9 17 t17_135 hosts18
def b17_135_0 := c17_135 17 0x8f731001a5d00e060b840110b80e400140044810310186e03415c1a1c81e3106fe022ec008281011 0x12043ddf02320c3ae6c83ef99b0c719d30f17c620c68000ff07d6101dc000773dfc7c07bff7f1f0e7b4108d800108318faa007c03185f5cd21f90431ffc03f202640be1084fce4fe018543e4dc35814c1ab73c2588518c10131045246b0 (by decide +kernel)
theorem h17_135 : Good 19 10 P 9 17 t17_135 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(32,0x107b9ac5a928398a418801),(98,0x107b9ac5a928398a410c20),(230,0x107b9ac5a92831ca418820),(0x7b8a448500,0x1073dac5a8203988518928)] 1 b17_135_0)
abbrev t17_136 : Nat := 0x11303c24383811c1c40c730318a0f0283c1a0e007c201f0811c1d46043031838384e0a1b020
abbrev c17_136 := certify 10 P 9 17 t17_136 hosts18
def b17_136_0 := c17_136 21 0x43ce3841c6002644048b01178000a4605e00049141b6021e4503e7061818818d0461919c8e099401100062000a4200680051 0x9fbdf97bedf8617c5be7584e8b34be081c05d02f9425efc93464610001b3a1f7c41ef8000080025ffbe00b781b0f801f0aa783ff083dac7991759be8c2c06df37d28a67ddd40e10b418500003d65628d10723071010be8000fc2f7379108e45c200017df8c7dc000003d7db050c500b43282e03cc921d0b1 (by decide +kernel)
theorem h17_136 : Good 19 10 P 9 17 t17_136 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(450,0x10789ac5a928398a41b820),(230,0x107b9ac5a92831ca418820),(355,0x107b9ac1a928398a458820),(421,0x107b8ac5a928399a418820),(0x7b1ca59cc348901,0x10629af3b84158ca432500)] 1 b17_136_0)
abbrev t17_137 : Nat := 0xecc040cb1001f44c0c20fc400f1003c28340a0d044c0d13032700c5f0037000dc001838060e0
abbrev c17_137 := certify 10 P 9 17 t17_137 hosts18
def b17_137_0 := c17_137 11 0x121dce0259c0105307870305c2008800890186e0341441bf81011 0x876030fe8e8c61ff7c2be808a2e6bbb08ab010c7f107e25fcdc0c68000fafff80007ffffa600e580010a47f6bc5052a19630801de6bbd18c10131045246b0 (by decide +kernel)
theorem h17_137 : Good 19 10 P 9 17 t17_137 := growS level18 (certifyS [(423,0x107b8ec5a928698a418820),(230,0x107b9ac5a92831ca418820),(362,0x107b9ac52d28398a418820),(98,0x107b9ac5a928398a410c20),(296,0x107b9ac5a909398a418820),(32,0x107b9ac5a928398a418801),(0x7b8a448500,0x1073dac5a8203988518928),(0x20c715e458d42,0xc215b018928399cf5a820)] 2 b17_137_0)
abbrev t17_138 : Nat := 0x14b03c24383811c1c40c730318a0f0283c1a0b007c211e0011c1c47077021038384e0c1b030
abbrev c17_138 := certify 10 P 9 17 t17_138 hosts18
def b17_138_0 := c17_138 16 0xc47c720e0c0068b011722836400876061ac283280221d01c20048302f04012100141008800c9 0x4d5e883cf88230fa4a00801f08be5287be27bb9187c9e0ffc212f820001c000ab75de71bde062ff847ff6080517083cb405780637406e8d7842a8000f42e7e29f8f83ffd0002dfbe0e846af7c61feb01efff02ae1b5fc3014516e5450bc01686348f684d019d8b2 (by decide +kernel)
theorem h17_138 : Good 19 10 P 9 17 t17_138 := growS level18 (certifyS [(329,0x107b9ac5a548398a418820),(450,0x10789ac5a928398a41b820),(421,0x107b8ac5a928399a418820),(164,0x107b9ac5a9283988518820),(0x7b1ca59cc348901,0x10629af3b84158ca432500)] 2 b17_138_0)
abbrev t17_139 : Nat := 0xca800d90001f07c0c20fc48151205428260a09844c0c9c036400c5f0054c00dc001838060e0
abbrev c17_139 := certify 10 P 9 17 t17_139 hosts18
def b17_139_0 := c17_139 13 0x83bfa0927a04cc4e0295c030a0821004409a685c072000a0f01e060b80821 0x7b9fc727be705f0fbcdb04320b31008827495e8c6f7c20f2d12a2f801ef81000a177fdefc22109bf380a73a09a1867ffce315c985f8000efff9f006e00efc6b009761ff1055500b642802d501b04b3 (by decide +kernel)
theorem h17_139 : Good 19 10 P 9 17 t17_139 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(32,0x107b9ac5a928398a418801),(0x20f5a54839862,0xf839ac4a16a31ca410c20),(0x1ee310a348500,0x1073dac5a8203906628928)] 2 b17_139_0)
abbrev t17_140 : Nat := 0xec8040d91001f44c0c20fc401f1007c28260a09844c0c9c032700c5f0017c00dc001838060e0
abbrev c17_140 := certify 10 P 9 17 t17_140 hosts18
def b17_140_0 := c17_140 21 0x381f30011a30815c1d18820d2e80704004200885c072000a0f01c070280c61898270178c01ffc02e3807a601104080884021 0x4c3194a0183e309ebfaefffa00be3079fc7fa508c60d4dc8078146f1618b3fc705f026550800d15c800307ffff8bac9bfefffbe00c70001dfff3e00dd00010e825d180f5031ffc4012e2ea61ff23a318c19014b5ebc718f47ffff00014c9960014000aac08a50dfc8a70d41c422bd20c7d937c9bf91440860a0b1a54b0 (by decide +kernel)
theorem h17_140 : Good 19 10 P 9 17 t17_140 := growS level18 (certifyS [(296,0x107b9ac5a909398a418820),(197,0x107b9ac5a928394c418820),(131,0x107b9ac5a928398a320820),(32,0x107b9ac5a928398a418801),(362,0x107b9ac52d28398a418820),(423,0x107b8ec5a928698a418820),(0x1ee310a348500,0x1073dac5a8203906628928)] 1 b17_140_0)
abbrev t17_141 : Nat := 0xccc040c95001f07c0c20fc480f1203c28360a0d844c0d1303270085f0017c00dc0018380e0c0
abbrev c17_141 := certify 10 P 9 17 t17_141 hosts18
def b17_141_0 := c17_141 14 0x20088008930706a054c0610900090b80e400160645803e30020a0037c204080109 0x3dfffff938055679a2925d154638874e83bb48b3e083f21583d8c77d63080e7ffd8001cc00077cda2751812c1f7be4ebf550cb2168675a302b800907ea100af7f3d149a28a7e61365c6c4d420110693410b2 (by decide +kernel)
theorem h17_141 : Good 19 10 P 9 17 t17_141 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(230,0x107b9ac5a92831ca418820),(131,0x107b9ac5a928398a320820),(0x7b9ac59d464910328440,0x1073d8d398835a829400a2)] 1 b17_141_0)
abbrev t17_142 : Nat := 0xac8840d90001f44c0c20fc401d1007428260a09844c0c9c032700c5f0054c00dc001838060e0
abbrev c17_142 := certify 10 P 9 17 t17_142 hosts18
def b17_142_0 := c17_142 21 0x486f31077ec888cae01c440f0888210044864985c072000a0f01c2040a08010708202086c1c980e0110c0200e340842a827b 0x41fffceff902ce31ec77fbc806187fb69a010c863023d6c0087c2e800c09404b17ef4aef0c431f10750febc29c00077ffcf80374468ac5604bb0bb1755b205b0015f007200036e03bccae5ef8c640020035b8007c661209b123630f7f9b2728515775dcdbc91785f06713e260b4ab2 (by decide +kernel)
theorem h17_142 : Good 19 10 P 9 17 t17_142 := growS level18 (certifyS [(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(423,0x107b8ec5a928698a418820),(197,0x107b9ac5a928394c418820),(32,0x107b9ac5a928398a418801),(0x83d69521a639462,0xf838cc4a16a2b4e410c20)] 1 b17_142_0)
abbrev t17_143 : Nat := 0xbc8050d80801f40c0d007c401f1007c28270a09c40c0c9c032700c5f0017c005f001838060e0
abbrev c17_143 := certify 10 P 9 17 t17_143 hosts18
def b17_143_0 := c17_143 15 0xe1101862bc80cb20397803273820ca2013801bd0040b6bca9e282670040b0079c801881031 0x7d034be27bc2cef8bcf24ae0a31a9f7a3d3fc51669fc204c4b4cabfffda2693d00041f7ea31bddf7a810105197b627470ee1274b643ffef89e2310a2d36800a1ffe95140d91341df0d5d7ff430ec97e501dc47229e6034ab1 (by decide +kernel)
theorem h17_143 : Good 19 10 P 9 17 t17_143 := growS level18 (certifyS [(395,0x107b9ab62928398a418820),(362,0x107b9ac52d28398a418820),(296,0x107b9ac5a909398a418820),(32,0x107b9ac5a928398a418801),(423,0x107b8ec5a928698a418820),(197,0x107b9ac5a928394c418820),(131,0x107b9ac5a928398a320820),(98,0x107b9ac5a928398a410c20),(0x839264158458d42684e0,0xe7c024188c50250c5a9a7)] 2 b17_143_0)
def hosts17 : List Nat := [t17_0,t17_1,t17_2,t17_3,t17_4,t17_5,t17_6,t17_7,t17_8,t17_9,t17_10,t17_11,t17_12,t17_13,t17_14,t17_15,t17_16,t17_17,t17_18,t17_19,t17_20,t17_21,t17_22,t17_23,t17_24,t17_25,t17_26,t17_27,t17_28,t17_29,t17_30,t17_31,t17_32,t17_33,t17_34,t17_35,t17_36,t17_37,t17_38,t17_39,t17_40,t17_41,t17_42,t17_43,t17_44,t17_45,t17_46,t17_47,t17_48,t17_49,t17_50,t17_51,t17_52,t17_53,t17_54,t17_55,t17_56,t17_57,t17_58,t17_59,t17_60,t17_61,t17_62,t17_63,t17_64,t17_65,t17_66,t17_67,t17_68,t17_69,t17_70,t17_71,t17_72,t17_73,t17_74,t17_75,t17_76,t17_77,t17_78,t17_79,t17_80,t17_81,t17_82,t17_83,t17_84,t17_85,t17_86,t17_87,t17_88,t17_89,t17_90,t17_91,t17_92,t17_93,t17_94,t17_95,t17_96,t17_97,t17_98,t17_99,t17_100,t17_101,t17_102,t17_103,t17_104,t17_105,t17_106,t17_107,t17_108,t17_109,t17_110,t17_111,t17_112,t17_113,t17_114,t17_115,t17_116,t17_117,t17_118,t17_119,t17_120,t17_121,t17_122,t17_123,t17_124,t17_125,t17_126,t17_127,t17_128,t17_129,t17_130,t17_131,t17_132,t17_133,t17_134,t17_135,t17_136,t17_137,t17_138,t17_139,t17_140,t17_141,t17_142,t17_143]
theorem level17 : ∀ h∈hosts17, Good 19 10 P 9 17 h := by
  intro h hh
  simp only [hosts17,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h17_23
  · exact h17_24
  · exact h17_25
  · exact h17_26
  · exact h17_27
  · exact h17_28
  · exact h17_29
  · exact h17_30
  · exact h17_31
  · exact h17_32
  · exact h17_33
  · exact h17_34
  · exact h17_35
  · exact h17_36
  · exact h17_37
  · exact h17_38
  · exact h17_39
  · exact h17_40
  · exact h17_41
  · exact h17_42
  · exact h17_43
  · exact h17_44
  · exact h17_45
  · exact h17_46
  · exact h17_47
  · exact h17_48
  · exact h17_49
  · exact h17_50
  · exact h17_51
  · exact h17_52
  · exact h17_53
  · exact h17_54
  · exact h17_55
  · exact h17_56
  · exact h17_57
  · exact h17_58
  · exact h17_59
  · exact h17_60
  · exact h17_61
  · exact h17_62
  · exact h17_63
  · exact h17_64
  · exact h17_65
  · exact h17_66
  · exact h17_67
  · exact h17_68
  · exact h17_69
  · exact h17_70
  · exact h17_71
  · exact h17_72
  · exact h17_73
  · exact h17_74
  · exact h17_75
  · exact h17_76
  · exact h17_77
  · exact h17_78
  · exact h17_79
  · exact h17_80
  · exact h17_81
  · exact h17_82
  · exact h17_83
  · exact h17_84
  · exact h17_85
  · exact h17_86
  · exact h17_87
  · exact h17_88
  · exact h17_89
  · exact h17_90
  · exact h17_91
  · exact h17_92
  · exact h17_93
  · exact h17_94
  · exact h17_95
  · exact h17_96
  · exact h17_97
  · exact h17_98
  · exact h17_99
  · exact h17_100
  · exact h17_101
  · exact h17_102
  · exact h17_103
  · exact h17_104
  · exact h17_105
  · exact h17_106
  · exact h17_107
  · exact h17_108
  · exact h17_109
  · exact h17_110
  · exact h17_111
  · exact h17_112
  · exact h17_113
  · exact h17_114
  · exact h17_115
  · exact h17_116
  · exact h17_117
  · exact h17_118
  · exact h17_119
  · exact h17_120
  · exact h17_121
  · exact h17_122
  · exact h17_123
  · exact h17_124
  · exact h17_125
  · exact h17_126
  · exact h17_127
  · exact h17_128
  · exact h17_129
  · exact h17_130
  · exact h17_131
  · exact h17_132
  · exact h17_133
  · exact h17_134
  · exact h17_135
  · exact h17_136
  · exact h17_137
  · exact h17_138
  · exact h17_139
  · exact h17_140
  · exact h17_141
  · exact h17_142
  · exact h17_143

abbrev t16_0 : Nat := 0x3fc02170043c00ff003fc00ff103a020f027c009f0027c00dd002f800fc003f000fc00
abbrev c16_0 := certify 10 P 9 16 t16_0 hosts17
def b16_0_0 := c16_0 22 0x1fe01d1fde6ea3fb31d47f7c2a8ff02751fdf2e40e3c318d0c39430ad0c274306d0217c105d011040b5b025ec10ed046b4119d0120403ff 0x10ffc00001f00000007df02bcffffffec000fbe000bde549d7c5e000a1ef821073c212d5effc3fffbe1fffff0800058a0293ffd6b6630c1ed6b6a9504a18b78060c86db5901abff8d83c9bb817c1dff82000403087fff7ffe00afffffc0000055f00000fffe017fffff6c0008ab00000a400084b5fb047df14557ffff001e13ffc608000f8abfe0000007c42ffffe00000000bff0ffff0784d7efc2e90e42cc207314831041af (by decide +kernel)
theorem h16_0 : Good 19 10 P 9 16 t16_0 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(492,0x639af5a928398a418820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(0x1cd4a083,0x7b5cc5a909398a320820),(0x1a9720e2304a0,0x7a12c5a9ae1040419cc5)] 3 b16_0_0)
abbrev t16_1 : Nat := 0x3fc011f03c1c00ff083e020f8083e060e027c009f0027c00de0037800f0003c000f000
abbrev c16_1 := certify 10 P 9 16 t16_1 hosts17
def b16_1_0 := c16_1 17 0x3fb83400b57403100542c1b20f0c83934001481e30620403eb20014045f02104801501204031f 0xbe0e6b169690a5c75d3b375ebdef7ba2d648c74210317484e8c7dffff8000977aea5146a2c2f8834d3a5d68affffc3ff887feeacb238a82f8c62df4bfe9061effebe0ffc717c7ffa0003f00021c181a15f000014ffffef033f20be0c8041f1c3b184ff7a1afca2882301cc88148b1 (by decide +kernel)
theorem h16_1 : Good 19 10 P 9 16 t16_1 := growS level17 (certifyS [(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(492,0x639af5a928398a418820)] 2 b16_1_0)
abbrev t16_2 : Nat := 0x3fc02330043c00ff003fc00ff1033020f027c009f0037400dd002f800be003f000fc00
abbrev c16_2 := certify 10 P 9 16 t16_2 hosts17
def b16_2_0 := c16_2 17 0x28fed6351fde5ea3fc085fe01d1fe07240ead032f0c55430f1043d430750c1740441010fc103d0457403ff 0x180000000000000000000016200000000000000000000016700000000000000000000016603e0000000000000000001677c1cd62d3b11424be8b6fec7ffff807c12fbc259346ee85fff77e10004017c0837c1f7c416f40120b81ef05f07ffe0000015fdaf087e11057e0943cb87be17e000014879ce0c5ef8c617f3a4e90c524c207314831041af (by decide +kernel)
theorem h16_2 : Good 19 10 P 9 16 t16_2 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(492,0x639af5a928398a418820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(0x7352828c82,0x7b5cc5a9093986229020),(0x6a5c8384c0,0x7a12c5a9ae080a4188e6),(0x1c9394c418440,0x7a5ac5a9c8290e608062)] 3 b16_2_0)
abbrev t16_3 : Nat := 0x3fc00ff00c0c00ff003fc00ff083f020fc37c00df0037c00df0037c00df003f000fc00
abbrev c16_3 := certify 10 P 9 16 t16_3 hosts17
def b16_3_0 := c16_3 20 0x27869d47f807be07907860c3695003d3205ac013f803c500f1103c420f1043c40471801d50075101d42075041d4800d 0x2fffbaf7be527bdef7bc60ac44ad655294315ad8c63129acc39068103f7db0d1f9d2866cffc30162d0645f07cbb74aa715c20d034040057ffdd1ff883def1c8100e82f800009400084a0380e10871b27f691874001030000aa000360001d0001b0001bd3ba3fc8828263a7314831041ae (by decide +kernel)
theorem h16_3 : Good 19 10 P 9 16 t16_3 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(296,0x7b9ac5a909398a418820)] 4 b16_3_0)
abbrev t16_4 : Nat := 0x47c011f03c1c00ff083e020f8083e0e0e007c001f0007c00de0037800f0003c000f000
abbrev c16_4 := certify 10 P 9 16 t16_4 hosts17
def b16_4_0 := c16_4 16 0xfee0ffc03400b440150b06c83c320e4d00052078c03eb20014045f02104048100c7c0881 0x800000000000000000000059c1ee6b169690a5c75d3b375effffd68bad9865effffc0004bbd7528a351617c41a69d2eb457fffe1ffc43ff756591c5417c218a3b3ff6b18c7ffa0003f00021c181a15f000014819003ff083e319fef435f9451fd7ca1383c2a8032a027490cb1 (by decide +kernel)
theorem h16_4 : Good 19 10 P 9 16 t16_4 := growS level17 (certifyS [(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(494,0x73dac5a928398a418820)] 2 b16_4_0)
abbrev t16_5 : Nat := 0x3fc00ff0043c00ff003fc00ff003fc20f037c00df0037c00df003f800fe003f800fe00
abbrev c16_5 := certify 10 P 9 16 t16_5 hosts17
def b16_5_0 := c16_5 68 0x5217264a4227fd47f81ca8e22e751175e291f6da5fe01d217816a42245547f7a7a8e21fd511740e91f69fd485e7f105c51171425c5057140dc5c033540cd4833510cd4233504cd1833450cd1233444cd0c33428cd0933418cd053340ccd21157005d50175205d44175085d41174605d14174485d11174305d0a174245d06174145d031740031a60005c62010fd003d100f4203d040f4083d016ed00dd1037420dd0437408dd00ffc07c1 0x656b4b18c64a1529494a52aff0000000000019fc0000000000001cdd000000000000007f7fa0000000000000004a9e06c03084200000000000599bdf277def6cc5ef7bdef95f5ffec4108499d08421084adf0000000000019fc0000000000001cdd000000000000007f7fa0000000000000004abffd006108400000000000b11d07b58b4f4052d3342f33b30000e8000d8000d8000d800010b01f546100041280e0380e03fffd0940701c07fff82301c07fffc2301c00004a1fffdd067a518439302a1c80020940701c0701fffe84a0380e03fffc1180e03fffe1180e000025ffffdd05c2317c383fbc1cffc19000009c000027000012800009400004b7fb083ef9055083a208000f0c20000000760000000e40000001c8000000397f3a3e90c42cc2000000000005d07314831041ae (by decide +kernel)
theorem h16_5 : Good 19 10 P 9 16 t16_5 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(494,0x73dac5a928398a418820),(0x1a838cc228480,0x7b90c5a92d18820398a4)] 3 b16_5_0)
abbrev t16_6 : Nat := 0x3fc011f0047c00ff003fc00ff003fc60e027c009f0027c00fe003f800fe003f800fe00
abbrev c16_6 := certify 10 P 9 16 t16_6 hosts17
def b16_6_0 := c16_6 62 0x2786abb51ee0caa368c4d4684a6a883b1d50f42aea175014d6cacaa90570e51f7a90a37bfd9444400288aef451c2dd4a3f90f1483f01290b8e17f707fe01d217774a32f1a943aa3a2858722509dab86b522c8d657761aae19a10b0b380ecd03b2c0e8f03b20c6b001a60c69431a48c69131a30c68a31a24c688b1a18c68531a12c68331a0ac681b1a01798005c980117c0673100f4203d040f4083d20074409d08274109d022740781 0x3000000000000000000000167e0000000000001c7c0000000000034f7c2000000000001f7c0000000000034ba0000000000001d50001a000000000000009fbfafffa410800000000000b3f0000000000019fc0000000000001cdd000000000000007fbfffe4000000000841e7553e000000000000003f9b0000000000000eee8000000000006d900000000dfffffdef86356a000000000000000000000598000000000000000000000b12b421294a3f8c5296b5aeab6676b5ad6b80e75ad294a563e00000000000000f7e0000000000000e6e800000000000d68000cf46000000000004fba0000000000035d90000000000000eed5bdca4bf7a29719d1f99d79ffe75fedc02d8000005e00440018001cf40039aa535c61fffc2300021280e0380ffff0460380e03fffc1180e03fffe1180e000025081de7416e9c63f1043840342affc198f013720c4bff9c3ed237d17c00004a00002500001283bff7c19f9061fd7c81087c2a8000d8000d8000ddf7f174871966107314831041ae (by decide +kernel)
theorem h16_6 : Good 19 10 P 9 16 t16_6 := growS level17 (certifyS [(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(461,0x7b5cc5a928398a418820),(492,0x639af5a928398a418820)] 3 b16_6_0)
abbrev t16_7 : Nat := 0x106c02170043c00ff003fc80e4103a020f007c001f0007c00d9002e8007c003e000f800
abbrev c16_7 := certify 10 P 9 16 t16_7 hosts17
def b16_7_0 := c16_7 36 0xa388775470fbaa8e222d51c3edea388915470faaa8e22cf51c2ddaff00ded83083d4601d180d460b1181c6039308e44638520086038f20014238d40dcc61951863421f10217c205d01104136b043ec0b4f086d404810867403ff 0x9fffffb00001f7c000000a96c000009ffffc1080000016287defec3ef87df083c0faa4d7821013c107820f7c3f0acd083bfd841e0fbe1f7c0054faf7c4027be1f041e08400599fffffb0000000000003ea9d8000013ffffffffffff0abc1ee6b1694254ba36cf4575ab98d21f9f37465f07f1b2778517fbdff8001f085fdf77bd16be117c0022aa655457df00dfe13fc17c00204bff8bff00861ed76aa7962bbfcff402e89f003fd1077ff805e0e7bcd8060e8c57e01584a9c1517ffff0000012fd8c7558fac57042728626f5c634000052000213d7ec01f3c6157ffffc00f04fbf004207862a802127bc107c617460ff81e13ff70f72137023080f8520c2824be07314831041af (by decide +kernel)
theorem h16_7 : Good 19 10 P 9 16 t16_7 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(0x1ee52462,0x73dac5a548398a410c20),(0x1cd4a083,0x7b5cc5a909398a320820)] 2 b16_7_0)
abbrev t16_8 : Nat := 0x105c02330043c00ff003fc80e81033020f007c001f0017400d9000f800ba003e000f800
abbrev c16_8 := certify 10 P 9 16 t16_8 hosts17
def b16_8_0 := c16_8 44 0x51c408ea387ffd471008a8e21dd51c2fbaa3888b5471026a8e223351c459ea38817d47116abfc03bdc0c1b9f08c742175083d46071180d460a518194604d20f0c630d20e6e038f80bcc612d092d424ad03284249d0276c105f08174044104d6c216d080f41021086b411010140403ff 0x883df0041ef800f8bdef815fdd107fee883ff83a10840ad0000000000000000000000b33fffff60000000000000153600000500000003e00000ad4a527f5ad6ce5107bdce9533bd6c0431498d73e2118cad821efc010f7e00001f07c0b34a527f5ad6ce41fc1bd69526f5ad00c528f1be07e23196777c20ffbe107ffff8210016783dcd62d285a1746d1a89ec539a247466e8ba835db511ef2465084c5dc00b8b3fef7ff1844ddcf719492a817e0f85cc0be28f7dff7442f8061900c0030c02a90043eb7be29eef8944d28a8be0fbe1f7c2147f73e230158aa0fffde0784def40117fa215c0132c553fea30ffbff0840018bffff80000096000013ffffef0000157bf5f8fbe28abe10281710322fa000029000412d7ec1273c51545e283c007857e1089ce0c1d17c00004bbeec62f7c82b801f07fffffc61f0fffe0004b7efc2e910524c207314831041af (by decide +kernel)
theorem h16_8 : Good 19 10 P 9 16 t16_8 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(0x7352828c82,0x7b5cc5a9093986229020),(0x1ea725a820ca2384c0,0x5250c5bdcd08043214e6)] 1 b16_8_0)
abbrev t16_9 : Nat := 0x3fc00ff03c1c00ff083e020f8083e020f837c00df0037c00df0037c00f0003c000f000
abbrev c16_9 := certify 10 P 9 16 t16_9 hosts17
def b16_9_0 := c16_9 30 0x1f8781bde06fb81bf70036c00eb003c9181a460a880da203a880f33a01868361a0b905a641659058e40f1830da6c061b4a900e8883a20c36b78185a74007d60c33da8847103104801d 0x5278a4f07be00000000055ff800000002af041ad935b28bfe00000000055ff800000002af8212936526c61f0000000002af83fad935b28bfe00000000055ff800000002aae31ae0b5b18bf55303681ffffe00b4318b4db3fb60cbfff8000107ffffffe20f7bab24924a0bff6bc2b81427fffe00b7439e301b18ab0001de8a850fc43839fffc3be978dcd4426ff85a1c8edc8be107ffc3fb8618420387e006457d33a07cc521e63a7314831041ae (by decide +kernel)
theorem h16_9 : Good 19 10 P 9 16 t16_9 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_9_0)
abbrev t16_10 : Nat := 0x47c011f0047c00ff003fc00ff003fce0e007c001f0007c00fe003f800fe003f800fe00
abbrev c16_10 := certify 10 P 9 16 t16_10 hosts17
def b16_10_0 := c16_10 51 0x1b5cc2348f862a9e1aaed4858a4a90b32f52171c2ff00e8cbc6a51ee0ca7e60efb03eea0e8ad95140b0a82c290b0b0342a0d0a4342c0e0a838290e0a3c0e81e1a0746e001b4006c131ac006a131a44c681b1a0c8e806e60179803e60017260045f000a32800127f00673015cc04f3020f6001d40074801d02874089d0ee040781 0x3e00000000000000000136e800000000000000012733190418c5d5adc9d299d2c6c80000008be0000000027a7194b5ad6ca1529494a52b10ffdf00000000000000002bc294a4dfb5ad94a4fff5adacd0b5260c735c5326367475afeffffefffe2affc000000008bf7fdf06fe01473a1a62882910ca0003600037fff7ffe000550001b0001bffffdff0002a8000d8000dbffdf400c0059c000e6d9cdb17fffffffe000abffffff9f7f42f80e017ffe0460160000250000852fffdef7fdf167e0ef7a1b7d030fffe00b7ffff8037f1003840742affc19ee00853ffffc01bc7402014425fffe000041fffffff883ff287de46fc2f83bff7c17f90610001b0001bfc7c82207e2afffefffe21c297e5bc1f0261ce7318c52945b07314831041ae (by decide +kernel)
theorem h16_10 : Good 19 10 P 9 16 t16_10 := growS level17 (certifyS [(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_10_0)
abbrev t16_11 : Nat := 0x3fc00ff0040c00ff003fc00ff003fc20fc37c00df0037c00df0037c00df003f800fe00
abbrev c16_11 := certify 10 P 9 16 t16_11 hosts17
def b16_11_0 := c16_11 20 0x3fc039e1a751be07907860c3695003d3205ac013f403c440f1083c410f1023c40471401d44075081d41075021d4800d 0x1e8400e739cf6b5b18c628abef6b7ed7bdf094a4e739d8b30983dae62b7e175580075fdaff8602c5a0c8be0f976e954e2b841a0680800afffba3ff107bde390401d05f00021280e0380e10871b27f681874001032000aa0001d0001b0001b0001bd3ba3fc8728263a7314831041ae (by decide +kernel)
theorem h16_11 : Good 19 10 P 9 16 t16_11 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(494,0x73dac5a928398a418820)] 4 b16_11_0)
abbrev t16_12 : Nat := 0x4fc013f004fc00ff003fc00ff003fce0c007c001f003f800fe003f800fe003f800fe00
abbrev c16_12 := certify 10 P 9 16 t16_12 hosts17
def b16_12_0 := c16_12 23 0x5216fdcff00dfb0311474251d054740d1d00f8c06e300bcc049f003dd0035200d4403d080f4103d020f4431d08c74131d02c740701 0x13dad6c842109a17be00000b308731461ffd319679d9579b34d6b4c5d94be19c00004a000025000012f039de82e330bffbf88400005541feff6111fc4106121c8aa00002045b82187fffef3e22045f0001b0f0bee87200002500001280000941dffbc0d846308000d8000d8000de37a108a71926107314831041ae (by decide +kernel)
theorem h16_12 : Good 19 10 P 9 16 t16_12 := growS level17 (certifyS [(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(494,0x73dac5a928398a418820)] 4 b16_12_0)
abbrev t16_13 : Nat := 0x107402330043c00ff003fc80e21033020f007c001f0017400d9002e800ba001f000f800
abbrev c16_13 := certify 10 P 9 16 t16_13 hosts17
def b16_13_0 := c16_13 53 0x28e200f51c3edea38817d4710faa8e1f5551c4456a388915471022a8e22cd51c445aa388b9d471023bfc03bdc0c091118074611918234605918135033308cc482eb20dad03a780d3c61b11865461350233c20cd182e460b50a2740ae70110428d9085e420f9020c4285d04d9c215d010fc203d4002421b94001421b50140404810867403ff 0x13fffff600001f0001f00153a08000203fff83fff83e1578000000000000000000000b14a027f5afeca328b7be6d52e73d801cdf0eb9af18c01ac77c117fbe08bffffbbe1895a9404feb5fd946516f7cdaa7bdf760317c4d735d3182358a5013fad7f6630c19cfbaa9733fd00e400f39e8065115629404feb5fd98450735edaa71a0f002288b9eebc4208aafaf839ac5a50b42e8da3513daeb6b469e90fe1941fc649bc9057bf7bbd0ebe417c20f880307857ef951719ee2a83b747b091377be422654d05f000309c1dcf6bbf962cffc000004108bffefbbf15ffd0001f07c57be8d85ba05717c3ff7ffe009bfffbffffc02bf83fef700110be80000a7be00fbfef0abff000001041fff82000857efabf277a715f42150b820e85f07f581f40515df7fde0cfc0f00000003b7f82ff43bd76c02f3c815cf941e003828f0064edc60e8be80000a6bf8117de20aa017fc00804def7401ffc02a805ff0020137d17ffdffc4ff03ff80e8401f885f7f7a5e90c51cc207314831041af (by decide +kernel)
theorem h16_13 : Good 19 10 P 9 16 t16_13 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(0x1ed52081,0x6b9ec5a12a398a118880),(0x1aa7a0e3308a0,0x4394c5b52f1880439825)] 1 b16_13_0)
abbrev t16_14 : Nat := 0x5fc017f005fc00ff003fc00ff003fce08007c00fe003f800fe003f800fe003f800fe00
abbrev c16_14 := certify 10 P 9 16 t16_14 hosts17
def b16_14_0 := c16_14 13 0x3fc03fe80c07c300a7c049f80175005d20174405d08174105d021740601 0x131cd694a526bd5ad6d6b5d62462080e624fe840c855a09b593e400667e6c63ff83200000007be118400004a00002507fe12800009400004a000025e73a07cc521e6307314831041ae (by decide +kernel)
theorem h16_14 : Good 19 10 P 9 16 t16_14 := growS level17 (certifyS [(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801)] 3 b16_14_0)
abbrev t16_15 : Nat := 0x10f002330043c00ff003fc80c31033020f007c001f0036400d9002e800ba001f0007c00
abbrev c16_15 := certify 10 P 9 16 t16_15 hosts17
def b16_15_0 := c16_15 11 0xa388045471173bfc037bc0c605580eac0441010fc203d0857403ff 0x200000000000000000000057c0f8000000000000000000598be0e6b1694254ba368f44f6e16c67804000a338bdfd13da37c617c5b40ba51f063ff943eb8b7e17d000014879cd8c7ef8c617f3a5e90c524c207314831041af (by decide +kernel)
theorem h16_15 : Good 19 10 P 9 16 t16_15 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(0x7b94918440,0x73dac5a548398a408062),(0x729e9394c4,0x4a9ac5b9e8290e618820),(0x7352828c82,0x7b5cc5a9093986229020)] 2 b16_15_0)
abbrev t16_16 : Nat := 0x5fc00ff005fc00ff003fc00ff003fca08017c00fe003f800fe003f800fe003f800fe00
abbrev c16_16 := certify 10 P 9 16 t16_16 hosts17
def b16_16_0 := c16_16 13 0x3fc03fe80c07c300a7c049f80175005d20174405d08174105d021740601 0x12d2b4b18c64a1529494a52b37073dac5a71a37719e07dbdac9f200333f3631ffc1900000003df08c20ffc25f0042307fe12800009400004a000025e73a07cc521e6307314831041ae (by decide +kernel)
theorem h16_16 : Good 19 10 P 9 16 t16_16 := growS level17 (certifyS [(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801)] 3 b16_16_0)
abbrev t16_17 : Nat := 0xc1c011f0047c00ff003fc00ff203e0e0e007c001f0007c007e001f800fc003f000fc00
abbrev c16_17 := certify 10 P 9 16 t16_17 hosts17
def b16_17_0 := c16_17 26 0x7f07ffc03be60e03c380e4c800504e1602738078c80610478405010469410e5011ec03eb80014045f04174084100b6c10ad00a7c051f042740881 0x1b600006108000000000000b38f839ac5a50b42d8fb3d55da94292a4d8c9b0ce20cb4e975e2bffff17fe21c00077be00819f0457e07da38a49117c00104b0247fd6cd802057c1600626822aff8000800000be01fd2390c3918415d9fff309a3ffc0001f80010e100d0af00000a400004bdef02df28961eefe40983d187be506fd9f085ffcfc81007e2a80002ffe218000d8032a027490cb1 (by decide +kernel)
theorem h16_17 : Good 19 10 P 9 16 t16_17 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(461,0x7b5cc5a928398a418820),(131,0x7b9ac5a928398a320820)] 2 b16_17_0)
abbrev t16_18 : Nat := 0x115402330043c00ff003fc80aa1033020f007c009b0017400d9000f800ba001f000f800
abbrev c16_18 := certify 10 P 9 16 t16_18 hosts17
def b16_18_0 := c16_18 17 0x51c3ebaa388b3547116aa8e22e751c43baff00c601d1829603a780a7c60f1083d40441010fc203d086b403ff 0x8000000000000000000000b10c1df0060ef800f8bfdf81639f107fcf883ff83a01040ad83e00001f000000000000163fffffffc20000000000002c51f07358b4dc852b2786aafb7ceff9d183e317c42f7cbdd17e30ffbfff803f0afce8544d20191840835c277c516fffc18c000005fe0943cb87be17d000014efbb18fdf20ae7f785e90c51cc607314831041af (by decide +kernel)
theorem h16_18 : Good 19 10 P 9 16 t16_18 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(0x7b94931441,0x73dac5a548394c418440),(0x729e939060,0x4a9ac5b9e8218a700823),(0x7352828c82,0x7b5cc5a9093986229020),(0x1ea398a418820,0x539ac5bd2831c8510c01)] 2 b16_18_0)
abbrev t16_19 : Nat := 0x1c1c011f0047c00ff003fc80f8203e0e0e007c001f0007c007e001f800f8003e000f800
abbrev c16_19 := certify 10 P 9 16 t16_19 hosts17
def b16_19_0 := c16_19 15 0x3fc03fee0e039380d2e02730869420e50117c205d021040481051ec029f082740881 0x488820f7ed6b65293ffd6b6b75a149831e016f81c00de26bc00fffdff8057df8040ffc02a8021ffbe4f7c61ff00010000017c2502412207230a000029000009c0c801ff841f18cfd363e0082891773e087ffaf90250f8550000e8032a027490cb1 (by decide +kernel)
theorem h16_19 : Good 19 10 P 9 16 t16_19 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(461,0x7b5cc5a928398a418820),(329,0x7b9ac5a548398a418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(0x729a97a0e2304a0,0x4292c5b9af1040419cc5)] 2 b16_19_0)
abbrev t16_20 : Nat := 0x3fc00ff0041c00ff003fc00ff003fc20f837c00df0037c00df0037c00fe003f800fe00
abbrev c16_20 := certify 10 P 9 16 t16_20 hosts17
def b16_20_0 := c16_20 139 0x14844f229089425211218a421d7148439329086845210354a4205d14840692907eec4bfacc097f5c092feb9c25fd8e84bfb23c97f67012fef4d25fded04bfbee497f85613c34f1a5eefb74bde0b297bc23d2f791fa5ef2754bde62e97bdfc52f7c13a5ef8c94bdf55eff00e7869e65217a32a42f1dd485e20a90ba9152174b6a42e6e5485a6fa90b4a9521680ea42c885be0f9085a424690a1a4306875021d10872821c509078605e08073e03c09074605d080e8241b1816c201cd9161a01ab8066e039080d824171815c20c33c5083930619c7805c29151a016b8056e03509068e05a29058e05629149a0d26804ee0330904ce05329064e05929054e05529145a070e80b8240f1813c20c2e130185bba1131a00eb830da6c006dc05a1061b3280c2d3b0186d6f1038e04e29129a00bb80ac20c35c3081670259481a702694892d064740d1d2233400f7013841867ba030b8ac2039c08e5222b4189d03274886d03174183d0009cec001208800287f0005cce000b8c400145a8801d 0x3e0000035f000016f7c2000041f000016ba000003973a11000026f80000b5d000001cf800000021bfffffffe7f9d108400014fe0000035f000016f7c2000041f000016ba000003973a11000026f80000b5d000001cf8000000219620bb318ce6c215c63d9d2d78be799cd2974a5263196b58f800000d7c00005bdf08000107c00005ae800000e5ce84400009be00002d740000073e000000086252108435a1a5b7bdc65357b94a6a95ad7e831ce77b90b1ec000082107ffff7bdef9563e0000035f000016f7c2000041f000016ba000003973a11000026f80000b5d000001cf8000000219fffffb000a526b5b458e83d0c5a5e910ab87e37ed98000f05ffffffe1bffc19bced5b83b610c2027fff08c00084a11056aea565865800409c800080a20800000007eff9dfdc3d800409ff400080412dff39fc07b000813bbde7301389e80233f3223dfbdcc08e25ffc0000041000002bbff47b57f82abfe6ff90f6001027a7f9ff1c43efe9d5f884b01629ff843fd37a0088202475183027df7dcc88e25ffc0000041000002bd163c5e7022ae0003ff8f802dc0007c040aa31604f800009f3dcce44712c00000aec590979b08ab8000ffffbfc84025e0003ff8f802dc0007e040aa30e04fffffe400022ae739d1708308beff9afe83d800409e9fe7fc710fffffffe012c1478600644fbe7b9a11c4b173ff0bffbd1802208000015eb9ff05fa1d07a8e0855cf0c000882eaade00778000f80815443c09f9de734238960000056d73fd0c6c59f2bfa20ab8000ffffdfc80025e0003f0205510b027fffff1800015400084bbfffc1c003e2fe7b7cd08e258000015f5cff031ffffff0de858f2bfa30ab8000fa0386a216051ffffe300002a8001097c000037ff7c5fffffe400022affffff7bfff8be0effddcfc24187ffe085a0003c17f800029fc1fff0dfc00014cf7a080ae21a61a7314831041ae (by decide +kernel)
theorem h16_20 : Good 19 10 P 9 16 t16_20 := growS level17 (certifyS [(494,0x73dac5a928398a418820),(460,0x7b1ae5a928398a418820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801)] 5 b16_20_0)
abbrev t16_21 : Nat := 0x3fc00ff003fc00ff003fc00ff003fc00ff3fc00ff003fc00ff003fc00ff003fc00ff00
abbrev c16_21 := certify 10 P 9 16 t16_21 hosts17
def b16_21_0 := c16_21 240 0xa339cad467396a8ce63b519c8aaa3e233d47c482a8f891751f123aa3e247d47c4d3a8f89b951f137ea3e270547c4f7a8f89f551f13eea3e281d47c504a8f8a0f51f0dd2a3e1c7d47c398a8f873751f0e72a3e191d47c09ba8f816d51f02fea3e061547c0c3a8f809551efd5e1ec047a811e9047a211e8447a091e81479811e50479211e44479091e41478c11e28478911e22478851e18478511e12478451e0c478291e09478191e054780d0fc043e810f9043e210f8443e090f8143d810f5043d210f4443d090f4143cc10f2843c910f2243c850f1843c510f1243c450f0c43c290f0943c190f0543c0d06f040fc106e840fa106e440f9106e240f8906e140f8506d840f6106d440f5106d240f4906d140f4506cc40f3106ca40f2906c940f2506c640f1906c540f1506c340f0d06b840ee106b440ed106b240ec906b140ec506ac40eb106aa40ea906a940ea506a640e9906a540e9506a340e8d069c40e71069a40e69069940e65069640e59069540e55069340e4d068e40e39068d40e35068b40e2d068740e1d067840de1067440dd1067240dc9067140dc5066c40db1066a40da9066940da5066640d99066540d95066340d8d065c40d71065a40d69065940d65065640d59065540d55065340d4d064e40d39064d40d35064b40d2d064740d1d063c40cf1063a40ce9063940ce5063640cd9063540cd5063340ccd062e40cb9062d40cb5062b40cad062740c9d061e40c79061d40c75061b40c6d061740c5d060f40c3dff00c03ffff807fd01ff207fc41ff087fc11ff027fc0502ff407fd 0x3e0479ef7c8377400000043bded77c21000001dfc0000afc0008dd006fc08f7bef906fe00046e8037e045ce7c82f7401bf023df0825f0226c01dcef7c420ffc0000afc0008dd006fc08f3def906fdf080000097e000057e00046e8037e0479ef7c837740000004310418820335d9d4fdd63f9b301c0701c0701c07ffec2301c0701c0701fffc08c0701c0701fffd08c0701c07fff82301c07fffc2301c00004a1083fbcfffa1840701c0701c0701fffb08c0701c0701c07fff02301c0701c07fff42301c0701fffe08c0701ffff08c07000012842118bbb17719400084bfff7bff10400084bdff7fff10400084bfff7fdf10400084bfef7fff10400084ba107be0f896000425effbfff882000425fffbfef882000425ff7bfff882000425df83e007c4b000212fffdff7c41000212ffbdfffc41000212f801effbe258001097fdefffe208001097ffef7fff12c00084b9d107df0fc55000212f7fdfffc41000212fffdff7c41000212ffbdfffc41000212efc1f003e258001097ffeffbe208001097fdefffe208001097c00f7fdf12c00084bfef7fff10400084bfff7bfff896000425defc3f007e2a8001097ffeffbe208001097fdefffe208001097c00f7fdf12c00084bfef7fff10400084bfff7bfff896000425ef803effbe2a8001097fdefffe208001097ffef7fff12c00084bffffbdfffc55000212e73a317be2f8be000425effbfff882000425fffbfef882000425ff7bfff882000425df83e007c4b000212fffdff7c41000212ffbdfffc41000212f801effbe258001097fdefffe208001097ffef7fff12c00084bbdf87e00fc55000212fffdff7c41000212ffbdfffc41000212f801effbe258001097fdefffe208001097ffef7fff12c00084bdf007dff7c55000212ffbdfffc41000212fffdefffe258001097ffff7bfff8aa000425def7e2f805f17c00084bfff7fdf10400084bfef7fff10400084be007bfef896000425ff7bfff882000425fffbdfffc4b000212f7c01f7fdf15400084bfef7fff10400084bfff7bfff896000425ffffdefffe2a8001097bdf00bdff7c5f000212ffbdfffc41000212fffdefffe258001097ffff7bfff8aa000425fffffef7fff17c00084a8c638bf79bfcc61084210840a718c6318c645501c0701c0701c0701e39ce739ce016c00000000005707314831041ae (by decide +kernel)
def b16_21_1 := c16_21 240 0xa3398c946731c28ce63a519cd84a339b5146736d28ce6dc519ce14a339c4146738928ce722519ce48a339ca94675ce28cebd2519d7c8a33afa94675f628cec74519d90ca33b23146764728cecbc519d984a33b31146766a28cecd6519d9b8a33b96946773628cee72519dce8a33ba8946775428ceeaa519dd74a33baf146776128cef44519de94a33bd314677ae28cef5e519dec8a33be494677ca28cef9a519df58a3df6f147bf2f28f7e9451efd4ca3dfab147bf5728f804451f00f4a3e023147c04928f809451f0238a3e04b947c09a28f813651f02c8a3e05a947c0b628f817c51f02fca3e061147c2fb28f862c51f0c7ca3e191147c32328f86ce51f0dc0a3e1b9947c37428f871651f0e38a3e1c7947c39728f873051f0e6ca3e22d147c46328f88cc51f119ca3e23f147c48128f890451f1228a3e245947c48e28f899e51f1348a3e269947c4db28f89b851f137ca3e27b147c4f728f89f451f140ca3e5d7547cbffa8f983551f308ea3e613547cc27a8f99e551f3436a3e68b547cd19a8f9a3551f357aa3e6b3d47cd6aa8f9ad751f360aa3e6c2d47cd86a8f9b1d51f363ea3e6c9547cfcba8f9fcd51f3fbea3e7f9547cff3a8fa06f51f4102a3e821d47d044a8fa0b751f417aa3e82fd47d067a8fa0d151f41aea3e895547d133a8fa26d51f44dea3e8a7547d151a8fa2a551f456aa3e8add47d15ea8fa33f51f468aa3e8d1d47d1aba8fa35951f46bea3e8e3547d1c7a8fa39551f474ea419195483283a90653d520ca9ea4195554832aba9066ed520ce46a419cd548339da90673d520cf8aa419f5d4833eea9067df520d01aa41a04d48340aa906825520d04ea41a0b548364fa906cd5520d9cea41b3b5483677a906d77520db12a41b63d4836c8a906dbf520db8aa41b71d4836eba906dd9520dbbea41bd754837b7a906f75520deeea41be954837d5a906fad520df7aa41befd4837e2a907047520e09aa41c13d48382fa907061520e0cea41c25548384ba90709d520e15ea33b9d5467755a8ceebd519dd86a33bb154677a6a8cef5f519decaa33bd9d4677caa8cef9b519df3aa33beb54677d7a8cefb5519d91ea33b31546766ba8cecdd519d9bea33afb546736ea8ce713519ce4a 0x1f001b3613739ef9472e80025f001b3613ef7f28bfc006cd84cd6ca2736137400eb9ce77c52937c00005ae80025f001b3613739ef9472e80025f001b3613ef7f28bfc006cd84cd6ca2736137400ef7bdf8a521ba00097c006cd84fbdfca2ff001b361335b289cd84dd003a6b5b29477e00366c266b65139b09ba0075ce825189b09ba0076c80027bbedf39ce74a529dfc000006be00002d740012f800d9b09f7bef7ca41f000016ba00097c006cd84dce7be51cba00097c006cd84fbdfca2ff001b361335b289cd84dd003ae739df14a4df000016ba00097c006cd84dce7be51cba00097c006cd84fbdfca2ff001b361335b289cd84dd003bdef7e29486e80025f001b3613ef7f28bfc006cd84cd6ca2736137400e9ad6ca51df800d9b099ad944e6c26e801d73a094626c26e801db20009ffee7bdf1047ce739d294aaff000001af80000b5d0004be00366c27defbdf2907c00005ae80025f001b3613739ef9472e80025f001b3613ef7f28bfc006cd84cd6ca2736137400eb9ce77c52937c00005ae80025f001b3613739ef9472e80025f001b3613ef7f28bfc006cd84cd6ca2736137400ef7bdf8a521ba00097c006cd84fbdfca2ff001b361335b289cd84dd003a6b5b29477e00366c266b65139b09ba0075ce825189b09ba0076c800273dbe739ce94a536f800000d7c00005ae80025f001b3613ef7def9483e00002d740012f800d9b09b9cf7ca39740012f800d9b09f7bf945fe00366c266b65139b09ba0075ce73be2949be00002d740012f800d9b09b9cf7ca39740012f800d9b09f7bf945fe00366c266b65139b09ba0077bdefc5290dd0004be00366c27defe517f800d9b099ad944e6c26e801d35ad94a3bf001b361335b289cd84dd003ae74128c4d84dd003b640013c629431a5939ce73def8a1f00002bf000237401bf023defbe41bf80011ba00df811739f20bdd006fc08f7c2097c089b00773bdf1083ff00002bf000237401bf023cf7be41bf7c20000025f800015f800118820c41398a0741ec5b54959 (by decide +kernel)
def b16_21_2 := c16_21 240 0xa42c8b948590e290b2165216428a42c7994858f0290b1de521639ca42c7314858e3290b144521627ca42c4f1485896290b12a5216248a42c3d948587a290b0ee52161b8a42f5dd485ea0a90bd2f5217a52a42f49d485e4fa90bc8d521790ea42f215485e2ba90bc51521789ea42f0fd485e1ea90bc375217572a42ea9d485d50a90ba9f52174e2a42e9ad485d34a90ba5952174aea42e945485ce7a90b9c9521738ea42e6dd485cdaa90b9af5217302a42e5fd485cbca90b9675216a0ea42d3d5485a77a90b4ed521697ea42d2e5485a5ba90b4a7521694aa42d27d485a0ea90b417521682aa42d015485a01a90b3fd521679ea42cf354859e3a90b3b5521646ea42c8c5485917a90b21f521643aa42c85d4858f4a90b1e752163c2a42c73d4858a3a90b145521627ea42c4b548587ba908a3552113fea4227b54844f3a9089e552112baa42252d4844a2a908943521122aa42243d484486a9088fd52111f6a4223d54843bba9087655210ebea421d75484397a9087295210e4ea421c5d48438aa90870f5210d1aa421a1d484342a9086755210ce6a4219b548431fa90863d5210c6ea4218954840e2a9081b3521035aa4206ad4840bea90817752102eaa4205954840b1a90815d52101b6a420355484069a9080c35210182a4202ed484046a90808b521010aa4201cd483f7aa907eef520fddaa41fb75483f6da907ed5520fd4ea41fa95483f4fa907e8d520fc0aa41f80d483efea907deb520fb6aa33585d466b0aa8cd60f519abfaa33571d466a92a8cd33f5199b1aa134f1d4269e2a84d3bf509a75aa134ddd42696aa84d0ef509967aa41c2e148385929070b0520e140a41c27948384c290706a520e0d0a41c1894838282906fc8520df8ca41bf014837d72906f78520dbc4a41b7814836ed2906dc8520db24a41b3c1483418290682e520d050a41a0594833f0290673e520cab0a3e8ec147d1d528fa3a851f4730a3e8e5947d1c828fa36251f46c0a3e8d6947d1a428fa2c051f457ca3e8ae147d15328fa27051f41b4a3e836147d06928fa0c051f4114a3e7fa147cd9428f9b2651f3640a3e6c3947cd6c28f9a3651f30a0a338d8946720228ce43a519c898a33914946722a28ce5ea519cc40 0x7c0008dd006fc08b9cf905ee8037e047be104be044d803a6b7c21076e8037e047be104be044d803ae76120c7c089b0076c80027cd6b5b5ad7020c6319cd6abfc0000afc0008dd006fc08f7bef906fe00046e8037e045ce7c82f7401bf023df0825f0226c01d739cf10843f000237401bf022e73e417ba00df811ef8412f8113600ef7be108397401bf023df0825f0226c01d35b09063e044d803ae80013f7bdf0842137c0008dd006fc08b9cf905ee8037e047be104be044d803bdef8420e5d006fc08f7c2097c089b0074d6c2418f8113600eba0004e6b5b1108457401bf023df0825f0226c01d35b09063e044d803ae80013b9d04241df8113600eba0004f640000c7b7bdf084210bbe000057e00046e8037e047bdf7c837f000237401bf022e73e417ba00df811ef8412f8113600eb9ce788421f80011ba00df811739f20bdd006fc08f7c2097c089b0077bdf0841cba00df811ef8412f8113600e9ad84831f0226c01d740009fbdef842109be00046e8037e045ce7c82f7401bf023df0825f0226c01def7c21072e8037e047be104be044d803a6b6120c7c089b0075d0002735ad888422ba00df811ef8412f8113600e9ad84831f0226c01d740009dce82120efc089b0075d00027b20000625294210744a529ef7be287c1be0065d0004be000017ba000001dd9000000117c000000004f0841bc0422084213ef837c00cba00097c00002f74000003bb200000022f8000000009ff6b5ad6b5b81529494a52adf005fc0fef8423f03dd006dce8442ff03dd006fc0004bdf02110e7c0f7401bf000129b00003135b0842222f81ee8037e0002536000062e80000076e7410842227f81ee8037e0002536000062e8000007764000000450773a10842108d3e00bf81fdf0847e07ba00db9d0885fe07ba00df800097be04221cf81ee8037e00025360000626b61084445f03dd006fc0004a6c0000c5d000000edce82108444ff03dd006fc0004a6c0000c5d000000eec80000008a284630eb5b067421084212c7c000006be00002d740012f800d9b09f7bef7ca41f000016c87b16a839a9390c32882059 (by decide +kernel)
def b16_21_3 := c16_21 240 0x9b1994d3632b0a6c637b4d8bb92a339cb946767028ceec6519ded0a33be794677d828cefb6519df70a3e062147c39d28f892051f1384a3e27e147c50528f8a1051f1424a42023948406229080d652101b8a4203794840b3290817852102fca4206014840d729081b4521036ca4207194840e429081ce520fd50a41fb79483f782907ef6520fdf0a41f81948432029086765210d10a421a3948434829087185210e54a421cc148439929087605210ecca421da14843bc290877a5210f00a4223f948448829089165211230a4225194844a6290894e52112bca4225814844b329089e852113dca4227c14845002908a025211410a4228d948451c2908a3e52114a0a42cf41485a03290b418521683ca42d081485a54290b4ba5216980a42d309485a78290b4f652169f0a42d421485a85290b51052163d4a42c881485919290b2385216474a42c521485cc1290b9b85217394a42e741485ce9290ba5a52174d8a42e9c9485d3a290baa25217550a42eaa9485d5d290babc5217584a42f101485e29290bc5852178b4a42f221485e47290bc905217940a42f289485e54290bd2a5217a60a42f4c9485ea1290bd445217a94a42f5e1485ebd290bd805217b249b1dda9363e8e26c7f024d8ff489b1ff69363ff626c7ff24d8ffe8a12c671425ba7284b93450973aca12e831425d0f284ba24509744ca421d7148439329087145210e1ca421c3148434229086725210cd8a4219a948431e29086365210c68a421891484311290861c5211284a42243148447d29088f452111e4a4227914840d5290817452102c4a4205714840ad29080d25210180a4202e948405c290808a5210108a420209484039290807052100d4a41fbb1483f6d2907ed4520fda4a41fa91483f4f2907e9c520fd18a41fa29483f422907e02520fbf8a41f7e9483ef52907de8520fbc4a41f6d1483ed92907dac520fb34a42ea79485d34290ba5652174a0a42e939485ce3290b9b4521735ca42e6b1485cbf290b97852172eca42e599485cb2290b95e5217908a42f139485e1e290bc365217868a42f499485a76290b4b65216948a42d279485a4e290b4145216804a42cff14859fd290b3cc521678ca42cf114859da290b3b25216758 0xefbdf20d7c00000020ba0000000134fc67bdd2b5c994a525294acfc000000024f800000041740000073e0000179b0004ee801db213bbedfbdef7bdf39dfc000000024f800000041740000073e0000179b0004ee801db2132739cef3b2b5ad6b5af943e000057e00046e8037e047bdf7c837f000237401bf022e73e417ba00df811ef8412f8113600ee77be2107fe000057e00046e8037e0479ef7c837df880000093e000057e00046e8037e047bdf7c837f000237401bf022e73e417ba00df811ef8412f8113600ef7ce788421f80011ba00df811739f20bdd006fc08f7c2097c089b0074d6f8420edd006fc08f7c2097c089b0075cec2418f8113600ed90004f63dce73a5210c7e000057e00046e8037e047bdf7c837f000237401bf022e73e417ba00df811ef8412f8113600ee77be2107fe000057e00046e8037e0479ef7c837df880000093e000057e00046e8037e047bdf7c837f000237401bf022e73e417ba00df811ef8412f8113600ef7ce788421f80011ba00df811739f20bdd006fc08f7c2097c089b0074d6f8420edd006fc08f7c2097c089b0075cec2418f8113600ed90004eb6a5ad6b68e6318ce6b547e0000000096e800000087e000000e4d800018ba0004f6401df013e7bdf1f7def7bdf421fc000000012dd00000010fc000001c9b000031740009ec803be02692962942456b5ad6b5fa87c0000afc0008dd006fc08f7bef906fe00046e8037e045ce7c82f7401bf023df0825f0226c01dcef7c420ffc0000afc0008dd006fc08f3def906fbf100000127c0000afc0008dd006fc08f7bef906fe00046e8037e045ce7c82f7401bf023df0825f0226c01def9cf10843f000237401bf022e73e417ba00df811ef8412f8113600e9adf0841dba00df811ef8412f8113600eb9d84831f0226c01db20009fbfb9ce74a4218fc0000afc0008dd006fc08f7bef906fe00046e8037e045ce7c82f7401bf023df0825f0226c01dcef7c420ffc0000afc0008dd006fc08f3def906fbf100000127c0000afc0008dd006fc08f7bef906fe00046e8037e045ce7c82f7401bf023df0825f0226c01d6731483104087c18b525cd5a (by decide +kernel)
def b16_21_4 := c16_21 188 0xa42f679485ece290bd965217b08a42f539485e56290bac65216a28a42297148452d2908a545211484a4228314844b5290878452103a4a41f639483ec82907d96520fb50a41f779483f4029080665210c30a42c341485869290b0d852161d4a42c4814858e1290b3a852172b45222618a4479c148911e291238052247d8a44904148920e291242088d894111b40122369e8446d51488dab0111b5692236ad8446d5b4a42f66d485ecaa90bd935217b06a42f605485ebda90bd4d5217a96a42f515485e99a90bcab5217952a42f28d485e48a90bc5b521758aa42eb0d485d5ea90baab52174eaa42e74d485a89a90b5115216a16a42d3e5485a61a90b4215216476a422965484529a908a515211482a4228fd48451ca908a0b5211412a42280d4844f8a90896952112cea4225854844a7a9089195210f06a421e054843bda9087695210e66a421a454840e8a9081cf5210392a4206dd4840c0a9080df520fdf2a41c2ed48385ca9070b3520e142a41c1ad4837e4a906de3520d062a3e8ecd47d1d8a8fa3ab51f4732a3e8d8d47d160a8fa0db51f3652a41f645483ecba907d99520fb52a41f6ad483ed8a907ddf520fbc2a41f79d483efca907e81520fd06a41fa25483f4da907ed152100cea4201a5484037a908081521016ea42056548430ca90861b5210c42a4218cd484334a90870b52111e2a42c34d48586ca90b0db52161d6a42c3b5485879a90b1215216246a42c4a548589da90b1c3521638aa42c72d4858eea90b2135216752a42cead4859d8a90b3c352167f2a42d26d485cada90b95d52172c6a42e5d5485cd5a90ba4d521786688e10ad11c230a23847344708f288e11ed11c1c4a2381a3446f7e29b1980d36331ca6c664b4d8cca2 0x3e0df0032e80025f00000bcd800000edd00000008b64000000027f6421084210977c1be0065d0004be0000179b000001dba000000116c800000004fffffffffbff210842108553e0df0032e80025f00000bcd800000edd00000008b64000000027d8c84210842131f837c00cba00097c00002f36000003b7400000022d9000000009e0000000001e0000000001562e0000000144d80000004755000001eba000019c980029b2007f442b7bdef7bdeb7bdef7bef4f8b80000000513600000011d54000007ae800006726000a6c801fd10ae9600008421080000000082d7c017f03fbe108fc0f7401b73a110bfc0f7401bf00012f7c084439f03dd006fc0004a6c0000c4d6c210888be07ba00df800094d800018ba000001db9d04210889fe07ba00df800094d800018ba000001dd9000000117b3a10842108bbe00bf81fdf0847e07ba00db9d0885fe07ba00df800097be04221cf81ee8037e00025360000626b61084445f03dd006fc0004a6c0000c5d000000edce82108444ff03dd006fc0004a6c0000c5d000000eec80000008a5294210744218ce739d287c1be0065d0004be000017ba000001dd9000000117c000000004f0770108821084d3e0df0032e80025f00000bdd000000eec80000008be000000002796b5af7b4b21529494a52a9f005fc0fef8423f03dd006dce8442ff03dd006fc0004bdf02110e7c0f7401bf000129b00003135b0842222f81ee8037e0002536000062e80000076e7410842227f81ee8037e0002536000062e800000776400000045ef3a10842108c3e00bf81fdf0847e07ba00db9d0885fe07ba00df800097be04221cf81ee8037e00025360000626b61084445f03dd006fc0004a6c0000c5d000000edce82108444ff03dd006fc0004a6c0000c5d000000eec80000008bd0839ce764218c6318ca87c0000afc0008dd006fc08efbdf20d7c00000020ba0000000136f7bdef77a1084000012be000057e00046e803608080e62906283dcc5a9a95b (by decide +kernel)
theorem h16_21 : Good 19 10 P 9 16 t16_21 := growS level17 (certifyS [(494,0x73dac5a928398a418820),(461,0x7b5cc5a928398a418820),(428,0x7b98d5a928398a418820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 6 (merge (merge b16_21_0 b16_21_1) (merge b16_21_2 (merge b16_21_3 b16_21_4))))
abbrev t16_22 : Nat := 0x838c011f2047000ff003fc00ff003fc60e027c009f0027c007e001f8007e0037800de00
abbrev c16_22 := certify 10 P 9 16 t16_22 hosts17
def b16_22_0 := c16_22 18 0xff00ffb8320e2d0005400c483a320cac824f40034099501204089d00fcc08750117c085d023c403bb 0xd09c1ce7bdf000001083cead6392d83d8adefa3f8417fa36bff100001045fa6d36fb057e83ffe87e26ffffffffe0059af80a0ffc02ad9088f5522a8be7fb6ea7bc50b7df117dbe0fe2fdf74520f81157481e6f820885f43f80190fc1fff72000057c0000535e007c41097ff25fbf0ec42fc41040a83988b1 (by decide +kernel)
theorem h16_22 : Good 19 10 P 9 16 t16_22 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(0x1ee6a0e430ca2,0x73d0c5a92d20c4731420)] 3 b16_22_0)
abbrev t16_23 : Nat := 0x40400ff003fc00ff003fc00ff003fc80fe1fc007f001fc007f001fc007f001fc00fe00
abbrev c16_23 := certify 10 P 9 16 t16_23 hosts17
def b16_23_0 := c16_23 19 0x3fc037f01e0387802ed00b9202e440b9082e410b9022e4029f401d48075101d42075041d40875011e60005 0x3dc339ce739cf6b5af7bdf0b500b4e629053b39d0009450edc1f7d25a23b418c00084a0380e0380e038416e7c2010ae00000045fe11840006c0006c0006c0006c0006ffffff7e1f885f4b3a504a528e63e7314831041ae (by decide +kernel)
theorem h16_23 : Good 19 10 P 9 16 t16_23 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(65,0x7b9ac5a928398a418440)] 3 b16_23_0)
abbrev t16_24 : Nat := 0x14000507c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0307c0cdf02083f0e0f8
abbrev c16_24 := certify 10 P 9 16 t16_24 hosts17
def b16_24_0 := c16_24 29 0x834810d20234c304b0612a304a8a12861c20a70860e206388c81f3c03ae80f3805b0a472085c6a08b4059e525bc1c03f3c031f01e2c0b1a03f240b20e8c82b3c00470005 0xfffffffc025fffe0000025a7073d848702d800007ffe00afdfffbe000802fffffffffe0155ce8880a0822c800209600181f103c2c800104f6e071bc7788187bfdf0809c0abffffc1ff89602f6490e7fff0684300abe00047f1fb800e7bfff87427505fa41db783bffeec306dc2a9e8c720d75f793f0ed03b6086bdfe486003855064f08fd01e432fffe0031ab5b178a60d732def7c10841ee62d494041ae (by decide +kernel)
theorem h16_24 : Good 19 10 P 9 16 t16_24 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820)] 4 b16_24_0)
abbrev t16_25 : Nat := 0x3c000f07c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0337c00df00383c0e0f0
abbrev c16_25 := certify 10 P 9 16 t16_25 hosts17
def b16_25_0 := c16_25 18 0xc115504c5432c5009de050e8383203cc700fd500e74031d01c1d01071050d0520ecc8353c00c7000d 0x1b9bfffefffc2edacc426fe3e0bfe0000800102be7fb7af79ef0bfe037ff90097c161280350559ee841fffc017fc31937fe70aafffa00c40000d5203243083bfe49c9ab8610000e8427ffe9e07c61089bfaf993cc637ffd0003bad6b978a601732def7c10841ee62d494041ae (by decide +kernel)
theorem h16_25 : Good 19 10 P 9 16 t16_25 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(494,0x73dac5a928398a418820),(32,0x7b9ac5a928398a418801),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820)] 3 b16_25_0)
abbrev t16_26 : Nat := 0x1c000707c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0307c0cdf00383e0e0f8
abbrev c16_26 := certify 10 P 9 16 t16_26 hosts17
def b16_26_0 := c16_26 14 0x801f61071811c6006d401b683831d02c7407c0a8c83a320acc11a10168401e5 0xeff20a0bf91540003a0f9bebd80e2b80000000000061c076fde72fe17f79e8cb5036830fffe00b42949c907fb60ca3f803a077fff800c7fffed045fb05f0000e9d58d08398a41b8e27b40b2 (by decide +kernel)
theorem h16_26 : Good 19 10 P 9 16 t16_26 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820)] 4 b16_26_0)
abbrev t16_27 : Nat := 0x74000f07c0c20fc083f020fc083f020fc07c0c1f0307c0c9f0237c00df00183c0e0e0
abbrev c16_27 := certify 10 P 9 16 t16_27 hosts17
def b16_27_0 := c16_27 19 0x10589036060c45810c50c154116482b342e8a2941a1c2e350a1303d3c03184d6c194058bed0c00b1440c59030c7000d 0x1338f7c0af805b21fc0cf40415c07e302300f8bbe006fd9ffc02fffc812802015643c41a9c2d05f0827af884b15e76810af3a2f72a11885fff8000073dec892002a42f84dc0845600af11700e0e4e05340cfd2c159420826ffedfffc031800009462541ff4450667ee62d494041ae (by decide +kernel)
theorem h16_27 : Good 19 10 P 9 16 t16_27 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_27_0)
abbrev t16_28 : Nat := 0x34000707c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0327c08df00183e0e0f0
abbrev c16_28 := certify 10 P 9 16 t16_28 hosts17
def b16_28_0 := c16_28 31 0x304c5c11960c61037040ce143057041520cce839360d0d8383203ce74031303d74ebae0e80f9405a70161608a78503a032240c4943115fef9a8106a603c0c0746aa578c805a1c00c7000d 0x8001097d20f5f1ec4f3fbd9effc300c21078200f002bf82ff000e185901a00401ed079c27bc500be0f7ba1f8be2b80af4c21df8000000025803f04c4800af5ad7f6eee442f84e10442300afdec894002642ff8001184dd88bf770ae7ffb00668230057c898c321040efc3219bee18c0006fc1ffffe20844e097bb1e431f00211f768c3d982580403d6ff00afe2f0cf4107fff05444fb05f6b5b210820ff32def7c10841ee62d494041ae (by decide +kernel)
theorem h16_28 : Good 19 10 P 9 16 t16_28 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820)] 4 b16_28_0)
abbrev t16_29 : Nat := 0x7c001f07c0c20fc083f020fc083f020fc07c0c1f0307c0cdf0037c00df0038380e0e0
abbrev c16_29 := certify 10 P 9 16 t16_29 hosts17
def b16_29_0 := c16_29 31 0x83bf44615098541615118d426351035420d5043520b4c640fdc00c70811c03c7011da00c680fd500e7803d300c4c0f1e03c34811d01c34110e20438111b02c1c8107047000d 0x11d2fbe6c1cd8c3fffffe0107fe0000020b35000800100bfffffffff8055ee00006008c5bfffffff804bfffc000004ba0ece69f0d417ef9d187ffc805fd8c9c00b84b6000439b1a7e41fe0002119363f70839b1ffe41ff82326ffee157c02fffa012f81fe800300ab9b1ffe41ff83f10008a00be4e355c1bdb1aaa41db001b5007fd1937a070979b217e41ff029efc980157fdfe4dcaa385fcd90bf20fce79bad8ba5b667ee62d494041ae (by decide +kernel)
theorem h16_29 : Good 19 10 P 9 16 t16_29 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(494,0x73dac5a928398a418820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820)] 2 b16_29_0)
abbrev t16_30 : Nat := 0x10028800507c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0327c045f02283d060f8
abbrev c16_30 := certify 10 P 9 16 t16_30 hosts17
def b16_30_0 := c16_30 22 0x30dc1c31150d85a0e0d3bf4da278503a8b01e06e2a6273820c070470c1103e0503c300e1603a380b4d02b3552a338aa53c50019900367000d 0x1ce9045d070417c7fff0ac63d6f37e20430ef63ffbc20dc61083e7086be15ffefffe1c9bfdc07a018afff00000e7b2002022fa85f077ff90d4008c20ef6160c06c8c642006260d0a7ef843f70860f7ba0e8662b845e16fc21e80411fffdf080025fffff00000157be00082df805f078000000000c252f6164b933265ee62d494041ae (by decide +kernel)
theorem h16_30 : Good 19 10 P 9 16 t16_30 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(0x1ee18820,0x73dac5a928398a410c01)] 4 b16_30_0)
abbrev t16_31 : Nat := 0x3fc00ff03c0c00ff083f020fc083f020fc37c00df0037c00df0037c00df003c000f000
abbrev c16_31 := certify 10 P 9 16 t16_31 hosts17
def b16_31_0 := c16_31 18 0x84359d00c83c3061b4a80c3694003d3205ac013f2059e00f1103c40471801e44079801d4407506144800d 0x1b62f6c1ad718c214e41180058065ff0c058b41917ffe000002083c5e3a5538ae10681a02002bffee8ffc41170002bef78e3c247417c00042708438d93fb58c39f00818004558000effffcffc418000e8037fa506051d33a07ce522263a7314831041ae (by decide +kernel)
theorem h16_31 : Good 19 10 P 9 16 t16_31 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 4 b16_31_0)
abbrev t16_32 : Nat := 0x1c001d07c0c20fc083f020fc083f020fc07c0c1f0307c0c5f0217c08df00283e0e0e0
abbrev c16_32 := certify 10 P 9 16 t16_32 hosts17
def b16_32_0 := c16_32 26 0x102c487b030632c0b1b025681b02860aa190a8612a08d2821cb07063cd5cc18323206cd84f05230a47261303e3c033ccb28994059e2bea40b1841c1103227000d 0x1e0419083c269e26fc8f7882d9c0307800f0ae000825e8dfdefabde17f3f403a80828f0000b1c001540003a03f200f70785d000212c87872cba7a0be10d78000142bbf4c415f7dfa0960136f43f70201e85f08000ffea815ffe000037ef64690015117c26e0421b045721700e0dfc126818852c0d9221fffdeb07be18be0efffcb242018463752105d4fe67ee62d494041ae (by decide +kernel)
theorem h16_32 : Good 19 10 P 9 16 t16_32 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_32_0)
abbrev t16_33 : Nat := 0xf4001f07c0c20fc083f020fc083f020fc07c0c1f0327c08df0037c00df0018380e0c0
abbrev c16_33 := certify 10 P 9 16 t16_33 hosts17
def b16_33_0 := c16_33 32 0x307ef17d0ca22fa1912a95e52676aa703cde5e303f3862160d054305770039c01e78035c02e171a850981e1a80a78061e408c204e01e01c6135b065017028aaa13c281d032120e08a390b0608906fe18579c3000d 0x15d1679ee7bdee73a5294a55a9cff82218421083fffff4059fc2f7ffffffdef80003614e7be51fc00000841eb5ad8966cefffffffbdf4a5274c9d08d71dec525d7c6ba2b257b31fcb5c0bf868c3c0003ff00055387fef8b3ff8c35fd7fc3f042187f6f14c07b8aac40cfcd223807efff8049fff81b09002affc000039ef63dc7a3e017ec85d720ec002427bb8efff911e04807bde12c07e0003b805788b807073b83fc435df84000883fff86432fdc2f89b7c019fa68306c410762f0013fc8c2934c96d9d230655fffff500053ced60ef082fe63ee62d494041ae (by decide +kernel)
theorem h16_33 : Good 19 10 P 9 16 t16_33 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_33_0)
abbrev t16_34 : Nat := 0xf4000f07c0c20fc083f020fc083f020fc07c0c1f0327c089f0237c00df00183c0e0c0
abbrev c16_34 := certify 10 P 9 16 t16_34 hosts17
def b16_34_0 := c16_34 34 0x41ffaa95e52676aa703cde5e183778341604c9430550bb3587058685d8b9283f39803f70039c02e74031303c35014f00c3c4118409c03c038c26b60ca02d380b4f0a0740c84838928e22c18220618a1892248a853000d 0x1b44930b4a528ce6d6a55225abfdd7fbdef7bdf7be529cab1179f9ed8c63283a1083bf2b308d71dec527de01aba308fb3cd07fcb9b7f17c07e301b40e8bbe006fdbffc42fd077f3e8e7a0bfdfd175f304dab9fbf40ffeb4db02060ab5c0b8b4f6f02f909b400508f80c588911146039ebbb278aa13841108c02bf7b1ee3d1f00bf642eb9076001413ddc77ffc08f02403def09603f0001dc02bc45c038393ffd8033e474849083fff86432fdc2f87b7c019fa6c3070410762f0013fc0c25d0baac050a75a4f0d0ffb0b7e917028483f8c652f62649833265ee62d494041ae (by decide +kernel)
theorem h16_34 : Good 19 10 P 9 16 t16_34 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_34_0)
abbrev t16_35 : Nat := 0x10088801d07c0c20fc083f020fc083f020fc07c0c1f0327c045f0217c085f022837060e0
abbrev c16_35 := certify 10 P 9 16 t16_35 hosts17
def b16_35_0 := c16_35 30 0x45f431c81c250705410d6049dc1215838360acd549dd62f0073805b0a47248f00d2c0b4f0a0749d2d63138078b01d39c10603e020e4083a0a0e08e1902060c81a1a0642c00ee85d0d0b000d 0x108342f314642f931c6e0bd6dc000000010c000814c6ffffe00002dd8ffff6fffa2de83ae1bc835c61fbdd0580a13c01077e000057bcf01c0784417ff802005c47fffc1f0d522af7b2447c0a88be1374200d822bf7c2000041b7ba91073e000463e3b743537ff7ff40315fa581212ef985f8dd0628008a20f7bfff8860160efbd319c02186f85fa06a0f7b80008600036935e06be023065400001500053ced60f0c82fe63ee62d494041ae (by decide +kernel)
theorem h16_35 : Good 19 10 P 9 16 t16_35 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_35_0)
abbrev t16_36 : Nat := 0x98001d07c0c20fc083f020fc083f020fc07c0c1f0327c045f0217c08df002836060e0
abbrev c16_36 := certify 10 P 9 16 t16_36 hosts17
def b16_36_0 := c16_36 30 0x41c15046507c060c8903c140c6181217041183044090d410b583831e6ae6040d9cf0070b8d4113c03ca02c6135b20d80f1603c0dc54c1903c1909072041469032141c1143057000d 0x3000613fd7f779e4f45909c2ac86c115f2c6ffbe20c00184ffc000e0e0c0b70001dfff855fa44bd302e16bfdd0101de85a397bd3d46100abc0000a15fbf0001e109b7adff81f1022f811f0801500afdec113e02662f84dc90fd770afece8ff2106deea441c900add0d4dfee03d00c57ff8000073d8f7b6447d82fdee7fb0d4e115d3d00857fb7fc7aa7f717c7ff6257ea14c0e00200ec6254080a750667ee62d494041ae (by decide +kernel)
theorem h16_36 : Good 19 10 P 9 16 t16_36 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(296,0x7b9ac5a909398a418820)] 4 b16_36_0)
abbrev t16_37 : Nat := 0x32c383811c1c40c71031c20f8083e020f827c009f0011c1c470731c1038382e0c0b830
abbrev c16_37 := certify 10 P 9 16 t16_37 hosts17
def b16_37_0 := c16_37 80 0x79a1d12d9ca6c3569030b673148da8a99189d594247d6906275dea2f6fdf2d9d1ce247700d23e1d896cdd9e123ed2e91f134ccf7bda891dcf619b103667f79786d45c6279ea2051b794aa41c1314838278d9a4e35217a4c91f0ec9486026247c48a1880a2860ffe90bf275217ffe2b25bdd485f8620c6101c0781d18340504d54505e0005249c5fc803aa01bb898fa0aa28238927d2c64503ee3c323316a0a323345213c8c1c1c6c26883982fe49af81c61c704f180bce04d2011180143c250b1142d110b1450c510b0b500f12035404e1c0f460171080740c31013740521 0x383ed000000001f083c197967f825ffffffffc1ef87cd12c4000000000000000000fbeafffffffffffffffffff8215680000000000000000000015e0000000000000000007df57ffffffffffffffffffc10ab40000000000000000000005880000000000000003e1f7d5fffffffffffffffff0782157c000000000000000000000b10b19ffffffffffffcc32f2bdce5fffffffffffa2fcd12ad59e32d6000041fb2d2a555a8000000000000016000147a7e1cd2a1077be04bcd5ad672fffffffbe20000c0800057f900527107d6bfffe31e51b027feb65b5ca4fcfdb3895e5f9fffff0420001816000ad0000000000000000000001620000000000000000000002c4000000000000000000000af67d7fffffffffffa7a8002bcc14000000000002c2c0015a3a7c212107d031897b3a53ee2c1ef6f7c17e73b42632b4d1196affffa07c1eb422a73e00000000808020e108a3ac84ce7a41ef850d47be29e67da6b62df041df1697bd5a00000000000000000000057e0a00b41f43173a41ea94aad48572d29526f862e7435ad6b76410d7b94b87594aa9b8aebc8347be5d8be30e3fd297fc30ae043dde89bf8b60000008f627c04fff1c009e00037f728be1b8a72ffe1df7fa1006ffba0e082124047d57fa248c000003983f0229e062abffe80000051b8efbd0334017fffffe000c2880e80331685120c0118043df73fed004bf003202930c0f84d9e7f9e0d0a517d4db1fc7b12dd09c2f0624834d84c14e3431d964ff0700518d0fac9458a23ffc000e400a29d6544f001012821e4dbaea84614f657b4ab8a357064b0e7c1f7fc840288011cbecf09e0f8de3b3d310c6bfe6a47c45069cee4dac6c63a8bee3a520a2107f87123371841bbb9e25c8518c003fc01c84fbd983b18c61f0dbd931a13c0241cca1b92b0 (by decide +kernel)
theorem h16_37 : Good 19 10 P 9 16 t16_37 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820)] 2 b16_37_0)
abbrev t16_38 : Nat := 0xb8001d07c0c20fc083f020fc083f020fc07c0c1f0327c045f0237c00df002834060e0
abbrev c16_38 := certify 10 P 9 16 t16_38 hosts17
def b16_38_0 := c16_38 16 0x83ff1e6f2f80624e1022c1e1ce00e1a80a78063c05e5016309ad902c411903c0d0543107000d 0x27c1d00861084000fc000656646d81dcc530d6215ee3c8db5d503216ec5c00912d2461ad9005998f317c20bfa6f171e30db0baa41ddcc0021108e0fff43ed982bfb3a3fc84100000283b37ff7f73f815ff6fff4447d63080007463741945c50267ee62d494041ae (by decide +kernel)
theorem h16_38 : Good 19 10 P 9 16 t16_38 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(296,0x7b9ac5a909398a418820),(0x1ee29020,0x73dac5a9283988518801)] 4 b16_38_0)
abbrev t16_39 : Nat := 0x33c383811c1c40c71031c20f8083e020f827c009f0011c1c470731c00b8302e0c0b830
abbrev c16_39 := certify 10 P 9 16 t16_39 hosts17
def b16_39_0 := c16_39 64 0x2463ca4b6731896ce8172d9d1de5b339d923e07096ce90a48f899421232ad23e1dd091901c51c12685b33da5485e97a8e09855217df4a42ffb5485e933fcc391f124846544e290bfe412152e6a42fbc49620c068ab002a488a8a0bc001a9006a00da82a2a08ca9212dc786c660d4146909e460e0e307305fc935f09c93cc934a88590028c01b8622b018a40669241e8e4039404e18071701610507c201d0308407010340404dd404ec052140134054d 0x18000000000000000000001630000000000000000000002c40000000000000000000002cc00000000000000000041e58ffffffffffffffffffef895e67fffffffffffff9fc20f2c4c0000000000000301ef895a0f8c736b9d293e115ef853f7c1ce32518b5b07ba84215e0f8c736b9d293e115ef853fbe0e71928c5ad83dd4210b16800000020effff9fc20f2bc97ffffffdf10000603df12cda46fffc083bfffff304bcaf2dc8001fbe20000067da256c000000000000000000000b10000000000000000000002bc000000000000000000000af34465ac000083f05631aa9f7dcf72841e9507c4630d4bbb7ff6ddef84a40042108578900108420f6b7f97bdf0a9fde8bfa52d6bb17e0990842de0c435ee52e4bd4aaa2babaf0700c416ef42ecf477e268250bfdfffc080805590028b5406c5bf0000008002a80003f278e2f0760bff9f00fe2b8c000003939b1640311ea1ee74079805fffffe005c0a203a03cba8147c5ffffa012fc00ccf8021680718bea6d8fe3d8960d8e15e804e8c60f93bc0e6fe356fa8e14df9f59f0ec1ff1f8c1cc23083d4dd5fea403180805020f89f970a3a2f0963c314c61f832fd71b2876319b3c9ac9362983bdc8000d006106eee789e2146340007c003fc01cc01079fdf451fe3c2c94c268070fb85f09f90ffeeefa27bbffc43f88e0918600ab81185e79ff7b1f14c0241cca2392b0 (by decide +kernel)
theorem h16_39 : Good 19 10 P 9 16 t16_39 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(395,0x7b9ab62928398a418820),(65,0x7b9ac5a928398a418440),(230,0x7b9ac5a92831ca418820),(32,0x7b9ac5a928398a418801),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820)] 2 b16_39_0)
abbrev t16_40 : Nat := 0x36c383811c1c40c71031c20f8083e020f827c009f0011c1cc70431c1038382e080b820
abbrev c16_40 := certify 10 P 9 16 t16_40 hosts17
def b16_40_0 := c16_40 88 0xaa48da079a2222a912525b3961c3cc440a2f70302d9ccbe5b373f123e0fd247c3e8247c4daa36f15146de52a8f89f02d9bba8a41b39d23e2011fe76d7520df54a41beb548384c9fec3ba5217ae6a42fde1483824290c04c5217a4491f100d23e269a90bf5d5217ff6bf38dfd902e30f1330a42fc3131f1b05de817f9479e71e5c18c20380c938b58834051417800152015402d50071c4c7d05914503c9c8123296c3e307287180bce04d2011180143c25071841d810b2140c950b2448d91432442d050b0b5809520fec186c7f301624046a07be804e8f3756ac06c40ce528dbce2eb080740c3144dbc049d016340521 0x1000000000000000000000163ed48000000000dbc197946f8256fffffffffe487cd12c4000000000000000000000af00000000000000000000016200000000000000007c3efac60fb000000000003dffa8158ac1400001077fff067f6815e7fffffff7c3ffffed0000ad03ec00000000000000098163e09fffffffffffffffb40ad0000000000000000000001630000000000000000000002c58cfffffffffffcfe19794be9cc00000000000c079a25783ec00000000000fbe09815fe09fffffffffff820fb40ad0000000000000000000002bc000000000000000000000af000000000000000000000162000000000000000000000578000000000000000000000b101f0000000000007df0000b3f07fffffffffffc1080005681f0000000000000000000b1f0800000000000000000056809bc212107d0297bef9d5597f742517be101523b6be15e3f0e694ffffdf04096ad6adffffffffffffffff0800056c137463420fa056f7df3aa9baf0c7ad6b5b28c8210c635afd1949f9079a9741cd2aa11f5038a5397c293e508eb5ade0c435ee525ddc39f61e27afbfe5ab410045b7f9cfa46313da15bccce842c80beaa735135c38ef7d74985f20d1ef9762f8c2e01af83d830b60803f2ffe27a027ff9fec510001b00007e4f185e0efffe10037fdc87031092023ea7fd1278fcf0a9818aa96d800308062fdfe989577342df7c5cf140c519f3383d136217c1e51ba068d918e343eb2516288fff000390028a759513c00404b80000a783ec8d3318abf2e27b3287c2f9b2a43aedc5193babff5893ff953db7627f088afd3289e6c4d7fff126cbf5fecf89a0ed354a953f8c70702df4784df0000000093af07fb600962df3d750c4d00fc081804b5f07f0000933f800000862ef01f67e62187fa13895392a30d37356c4b137fe5aa73512c1bbf7f2588518c003fc01c84f03685918c6154600400093e9b7a1634278000740241cca1b92b0 (by decide +kernel)
theorem h16_40 : Good 19 10 P 9 16 t16_40 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(395,0x7b9ab62928398a418820),(131,0x7b9ac5a928398a320820),(421,0x7b8ac5a928399a418820)] 2 b16_40_0)
abbrev t16_41 : Nat := 0x37c383811c1c40c71031c20f8083e020f827c009f0011c1cc70031c00b8202e080b820
abbrev c16_41 := certify 10 P 9 16 t16_41 hosts17
def b16_41_0 := c16_41 40 0x2fce3a38261491f13f247c40b5217ad47fb0ee9485e8ca90bea97f907485f50263e338ecc0f6f4505e0015480364d2a210c01a1236b07e69182c070a40429011a4907b10027b08434058d38bcd033b0507d0021080740d0101c040c2101484049d4023404ad 0x10000000000000000000002be83ecffffffffffffff40796a800000000000000fbdff0966305131cddee4a4e92c3c6166fffffffffffff97fee0000b5cbc1ce32211b68073a84216207c000000000001f7c0002c50a00108420f6b7718bdf0affb68bfa52d6bb17e3190842de0c435ee525ddc39f61e27af1e1149b65b62e88308c5b48c59ffffbd86db10c2000370000000c2018c712c24f419a82fdfd2a1e05a298fe4084a1cbe31d7a0a35ba9f0be7c40000023a9ed5f0104963a83fc0fffcefc20189b770a3a2f897a0b018003c2bffc010809e00bf28b3cf97bd167bc8038215ba308377d822f98631be0cbc20f64f305e0edfe6c95e944f3fc0008000a22003701c3ad8b627affffc00f89f42c94c5e1855fc0d1ad93fb17c0002d6c6114c061146e410eb0 (by decide +kernel)
theorem h16_41 : Good 19 10 P 9 16 t16_41 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820)] 2 b16_41_0)
abbrev t16_42 : Nat := 0x43c003f07c0c20fc083f020fc083f0a0f007c0c1f0317c005f0037800de0038300e0c0
abbrev c16_42 := certify 10 P 9 16 t16_42 hosts17
def b16_42_0 := c16_42 49 0x8a111a366cca46cdd608d9bd9a48d399ca41c16823de44290bc0b52179fc242dec148381f82f68b5520dee01e0fcbb0181315005d400d49b41e0b0c79bc540f3750062c447b011b02c680fd500c38110e10574ebae0760a0e80a320b0c628306206688398205e0a13820086903a70008a01a200071da80ff80c1481b3014141851 0x80000000000000000000015e0000000000000000000005780000000000000000000015e000000000000000000000166083f804211b4210792e000b58901e77c2efbbe11c43be162f9e4a37bc64a114bcd1000b52c256e63111af7554def9d5a939300319c4be7284c64e759a737dba072784a41e18a9559e4582fc4b3defdd73a35294d9e94a196484000001f54a319ccd103edd0c79e96551ee6b39fffbdff85f7f3000010002ee0fbc18fe320bfe087cf039e16683be7ffd0005fef740094026b5cfc2a07e07ffd0077fef8211144dbbf2de67f8917e247e6907b83ffc003d082326ffae15ff9f3b64e4c85fbffee401eff4ffaa7009ffff84840814415073463d4c30fffe3fff88e80318ae3e8a7000082710963dd074615cc0c67f593dfe8146bf3067fd0005f0751a0809800c280470e9421441f1001ff700308000d8000dbf884df0f4819777a112fe4ddfefe24ef8000fc011540ff185a203918c1d779e0935c18c094104c1a96b0 (by decide +kernel)
theorem h16_42 : Good 19 10 P 9 16 t16_42 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820)] 3 b16_42_0)
abbrev t16_43 : Nat := 0x3ec383811c1c40c71031c20f8083e020f827c009f0031c10c70431c1038382e000b800
abbrev c16_43 := certify 10 P 9 16 t16_43 hosts17
def b16_43_0 := c16_43 22 0x2a91438a36f1517e71c5ee246a41c121486026290bffb5217e1001c051417c4c7d140fc602e8c6120014a3c308c04600503384246d080740431 0x7c12b0000000004041e6895a1800f8c59e740018c5ce756735f62b9d30c5ffd37c2582b57f04ac00000000120079a25aa07bffffffffffff0800002d5f84000000000001f7c0002cc20197fce7bdf18b7ef80005cc1886bdca6e47e94ec3f4f5efc4007fd800b601f00280097cff07fec0055df314676036c63091741ac1658c210c683cc47f0c60eb94b343d10c70ffe0007700c4a7cb5146000c2707fbed882010c20c89e1801800c613f38610c42184061b84541c8b0 (by decide +kernel)
theorem h16_43 : Good 19 10 P 9 16 t16_43 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(450,0x789ac5a928398a41b820),(395,0x7b9ab62928398a418820),(0x7b5c75152440cc2,0x69dec594837094941820)] 2 b16_43_0)
abbrev t16_44 : Nat := 0x10068800507c0c20fc083f020fc083f020fc07c0c1f0307c0c9f0127c045f022839060f8
abbrev c16_44 := certify 10 P 9 16 t16_44 hosts17
def b16_44_0 := c16_44 24 0x20b0a02c6c08caaa4c2d1852392478069dfa6d12c0b4f0a0749d2d63138078b01d39c10603b020e10838238610e18220612c072703c4a0746ff7cef3000d 0x1a00000000002e800104fc277a29f45f186f60ef020e105fef6488f815117ee640000c4708008006be15fbe1000020dbdd48839f000231f1dba1a9bffbffa018afd2c090a77ce2fc6e82f40085107be000443077de98d2010c20f801ff88779efd435089dff7d6374630801f01c43e001ef7f426805ce080008af5696270a71b265ee62d494041ae (by decide +kernel)
theorem h16_44 : Good 19 10 P 9 16 t16_44 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820)] 4 b16_44_0)
abbrev t16_45 : Nat := 0x1031cb83811c1c40c71031c20f8083e020f827c009f0011c1c470711c1cb8382e0e0b838
abbrev c16_45 := certify 10 P 9 16 t16_45 hosts17
def b16_45_0 := c16_45 70 0x147049a28e092e51c125891436d9485fffa47c48948f890ea42fc55485f87a90bf0d48f872ea42f49923e0d8247c1ae48a4cc8a3887714710ed28e21e248a4eaea388b3d471166a8e22d55217a5ea42f4a5485e93a47c1b1307fe6202a51a87a86350f5186a1ea3941b67ca836cf7506d9e2313afcd486004290c002521800091f122923e1cb247c3945217e180318580f148065141748055007d414c5141b4503ea0a358044601918054600d1b4046c311b0a46c25203e480f5203b404e1085c42165080740539014d4052d 0xf802fe07d0000000000000009012fc1e97ffffffffffffff344b580000000000000013025ec82ad3e31679d0006316f8b4ff802fe079000000000000000b012f57ca1c84203862ee5dc8fab58000000000000003204af809ddb34f995fff09a385499bfffffffffffffd0244af811e840e97f230005bde745294cc0ab5ffffffffffffff904297f06c9043f5588ddee4001d85c4f537e00bf81e4000000000000002c04be5e5644214abef641a858559ba0156fce6c65520000014f03e61e73c0006355b7c4fba0076c84c635d1f3a3520a2c63bdf216ae847c006c5d1cddc6400107d9f913b00317f7c6ad53d5f3818feb5f0032e846000000000000001c024f03a10b39b5ae9120c60fccb7f0132a52935ad80052933a1a7d62da8525f0af58f8165dd6cc9d490abe80a30a50e75a16b42dfff40006e8000f84f109e0f5fdcf905f12ee7852c0c47e0800000002adf79ae7ffd00bee07630181e30c7fffcc0c0097ffffffff897e07ae052c40fdc59df96555aaab17ffff000020fffffffc4108ff51e7640463fffffff883ffffffff8960cf95c1c97e0c613e104c17da1840003a0dd5cf1ea430c77030f4fae8a7e00000000055ff80000000017c0241cca1b92b0 (by decide +kernel)
theorem h16_45 : Good 19 10 P 9 16 t16_45 := growS level17 (certifyS [(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(492,0x639af5a928398a418820),(395,0x7b9ab62928398a418820),(230,0x7b9ac5a92831ca418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820)] 3 b16_45_0)
abbrev t16_46 : Nat := 0x42c383811c1c40c71031c20f8083e0a0f007c001f0011c1c47073181038382e0c0b830
abbrev c16_46 := certify 10 P 9 16 t16_46 hosts17
def b16_46_0 := c16_46 43 0x48d4da0d70a891b37d08a42f4504861858ceee98123bf9ea3824640430c08820038dc047419184262b008b01a30002a282e0480a30368c07a281f70619118341e18873234a068d213c8c1c1c685d9be083e3485442155cf04d201118054600d2035418c14034400cd01405053f 0x4000000000000000000000af0000000000000000000002be8d46f00062df23e673c0016bc00000000000004f8000539efd842939d011e114dda556e796dcd6c1097be06e67f25660fcfff7bd980317f050134b539cc16c1ed20f3a6578d76f72000369365fec3d6d6c924144b49afff61effff6ffe21cf11ae2e5a60be0ffe6000c01652885acff9a16ffdf005ae30f427f097f3a2f64423f040000000157fff005b72df7a066402fe005526bf8d87ac17fef08f8a7d80213f8b64fe0a25f801949af8361ef8019ef3fa0780d48c30001057c3df6a11d402f9ff800198c2fcba5f89e3dc400017df8c766ffce001422f8368a6e3e630319ffff7b29c5174034001092107b41ae7c5c656000000dc0241a0a1b92b0 (by decide +kernel)
theorem h16_46 : Good 19 10 P 9 16 t16_46 := growS level17 (certifyS [(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(395,0x7b9ab62928398a418820),(230,0x7b9ac5a92831ca418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(450,0x789ac5a928398a41b820)] 2 b16_46_0)
abbrev t16_47 : Nat := 0x47c003f07c0c20fc083f020fc083f0a0e007c0c1f0317c00de0037800de0038300e0c0
abbrev c16_47 := certify 10 P 9 16 t16_47 hosts17
def b16_47_0 := c16_47 31 0x1216e1ca415bbc6cd943a90bbba7f707482b4f2906fb80f07e0e7de003b024aa006a4dc08f377641a03f54039d00c38814f0a074ba75d700cb1060c701152074e0031205cc07010141404e700c141891 0x30b7708b7c0877bf68425ad6755e5f463179b8c50bdecbcb5a1fe8b5b18b190142104d2bc8334d18c44701f5473a4216a8a562ba41d8641d4bdec22b5fb955907e06f7def7273a9c63399a207dba18f3a25aa3dcf8f9cd939b22dc1c18c6f1938bf64000240000b60000001000018683ae7ffd0005ff5167f3d04bbd7462fff4017c208c9bfeb8577ffd0063fcfb95259642fd10f7f20009ee407ba7009747d26f155e20c7ff7f1f0e7e1d52681f5030f106148a0618bfe00000100055ff7fffffc0017e000fa007ae7cb412f227b60042935afa36511e2c6102e0f7618c094144c1a96b0 (by decide +kernel)
theorem h16_47 : Good 19 10 P 9 16 t16_47 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820)] 3 b16_47_0)
abbrev t16_48 : Nat := 0x43c383811c1c40c71031c20f8083e0a0f007c001f0011c1c470731800b8302e0c0b830
abbrev c16_48 := certify 10 P 9 16 t16_48 hosts17
def b16_48_0 := c16_48 42 0xa38246547115d290bd145217a162430c51485ff2290bfed11c1e32217cca10220a00c30022a42433051ac20a90a2a018a8a0ba30370006dc18741e1b018221cc8d281a3484f2307071a1766f820f8c210d1803528c106304181f0507c201d020840b0106405013b0140400cd 0x4000000000000000000000af856c00000000000025400163d60917e5ef7262faae1df0b5f8000000000000aa0000528d4200201ffffdf00c000016ff661ce32211b5b07168421661242ff7bfff4317f1c0000b57ffe0000108000000000016213314d83d0a3e74ca62269ee526b3fd87b8000863fff48ff12dd6cbdc1847ff1549da0bb17c00384b00000a49fbe3b7ef857effc000804be0800008002adcb7df017800be935ffec3d001360bff7837c53ec0109fc5b27f0512fc00ca4d7c1b0f7c00cf7a0c09625ac6197a316269d786373b1477fcee4630000053175d920ac418c7fff802d40007c003fc01ca01079fdf8517f1d16c8513d92c5dc0b628bbffc43f88e0d132429785184061b84541c8b0 (by decide +kernel)
theorem h16_48 : Good 19 10 P 9 16 t16_48 := growS level17 (certifyS [(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820),(230,0x7b9ac5a92831ca418820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820)] 2 b16_48_0)
abbrev t16_49 : Nat := 0x4fc013f07c0c20fc083f020fc083f0e0c007c0c1f0337800de0037800de0038300e0c0
abbrev c16_49 := certify 10 P 9 16 t16_49 hosts17
def b16_49_0 := c16_49 16 0x3fb03a415bbc3c67831ff001ea007a3603b09e0a2021c41831013bc81d300834010d2003404eb 0x4d3dee9ce5f400f86d08800b718ce66881f6e863ae4b6a7f739b6736c3dffff193632717c0000000000030f2d71a27c45061bff06401e8a0a39e2a8a4196fe725d00c28b9eee91e187c31b45be8c1dc2d0ffd07fe07baf0429ec7bfd4004b4821a027800cb2 (by decide +kernel)
theorem h16_49 : Good 19 10 P 9 16 t16_49 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(257,0x7b9ac5a921398a418900),(32,0x7b9ac5a928398a418801)] 3 b16_49_0)
abbrev t16_50 : Nat := 0x41c001f07c0c20fc083f020fc083f0a0f807c0c1f0307c0c5f0017c00de0038380e0e0
abbrev c16_50 := certify 10 P 9 16 t16_50 hosts17
def b16_50_0 := c16_50 30 0x47c42008a204a20efc7981862c51831066460435c00d5043560e0c82e3a08cc83538be8485c0918d01f3a01ae9d75c072040b817fbe73001c28f377f48061409a14065418e1c031404e5 0x2221e4ddd6b5fe000421c005b89a271dea420ffe47614815b95e737ba037917c8c6428be3f0baa7bff02400167f003fb88028f137a3834715749e20e7f2085f6c3be301bf0b341d9cb2e9e82ff80011b0800ff9025a25df0824137c5ef07e0f0ab84fb620e6b5a6ba9ff505f082356ff4e15c00f8d510b243083a0e49e9ab8618b8312a633dc6341e7bf30f053f02ec079a26952efe41d827e67c2e00461038d138bac5301f3ff6010a209fc40d30b71847fd6e880714e0fa4930084f48313cc869c0b2 (by decide +kernel)
theorem h16_50 : Good 19 10 P 9 16 t16_50 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820)] 3 b16_50_0)
abbrev t16_51 : Nat := 0x1f4000f07c0c20fc083f020fc083f020fc07c0c9f0227c089f0237c00df00183c0e080
abbrev c16_51 := certify 10 P 9 16 t16_51 hosts17
def b16_51_0 := c16_51 18 0xc304c09928706a282a8264a08b2821cc2c9b001303c7407184d6c02fb43001cc1050c503931e6f1e02489963000d 0x1c00000800062ec1c1bfe442c8bf6400007bc48b7ff200a00785500041280000969dff51318663083ffd7f9ebc59ef644a07d3217c26e0003b8057afbaa10720003e958aa8184dffe0400085705cf043fdf8432f81ffffe0136c3f0ce00e8aad31616cd860a65ee62d494041ae (by decide +kernel)
theorem h16_51 : Good 19 10 P 9 16 t16_51 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(423,0x7b8ec5a928698a418820),(98,0x7b9ac5a928398a410c20),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(296,0x7b9ac5a909398a418820),(0x68ce2785c0,0x806c5a928118a469dee)] 3 b16_51_0)
abbrev t16_52 : Nat := 0x46c383811c1c40c71031c20f8083e0a0e007c001f0011c1cc6043181038382e080b820
abbrev c16_52 := certify 10 P 9 16 t16_52 hosts17
def b16_52_0 := c16_52 86 0x8bdb55d466a9228da2b351b4608a375595470453a8defde51f454aa41beb54844a5a90bc871f9df482b7c290a3d252177a0551ebb03cc5ad3fb93a415a9d4851c0afce32477cb523e201079553f51ee09ea43013142c389a8def275217ff6a161b0931f19cf8671e5e3e1689bda0ef6cc48c08421c4ac000a8a0ba402a8038e223e0480a30368c07d87c7717193142464083942164aef8164ba2abb3c13480441861180562c910a0b418ad081d4201d18034382520256836f20fec00f120235835f0027464850b2940cad03394a36f38bac208d023b420b5020c5076f014050031 0x4000000000000000000000af000000000000000000000162000000000000000000000578000000000000000000000b100000000000000000000016200000000000000000000057c000000000000000000000b10000000000000000000002bc000000000000000000000af0000000000000000000002bc9efff9f00000000000000af9c2000c20f800000260001620017ffffe0fffffffe8002c45d3af00062df23d69080016be5721fff3a41b852948002c7d4c107be00004b03d3da8cae47be41ef91e078eb0aa7a18041a0a00e7f871674a3f96a8318757fc626871df2bc8aa226b60004dc24c052956bb02e9ce8846fffc8e12c157fffefffffffffffffff0095facb41fff9cecc5d801f3696701d9c000e716742a503922c4a4a5ffffdf1000062fcd12cc0149c39f5affff8c7d2b4291fb5bffb20ffbe11ecac57acc0420f21e74083f90858802938736b5ffff1902548f829a733427302d752be9dc9f035b29ae517526cdfd87a3af3a4914a2bed9c38ca118ae0001d31f078e731d17c743df006100ba00220ff4200b7c40fffff8c02fffbe00b50001f09e213c1eafe5fc0c025fa7e000041f9d17b2211f8200000000ab7e7fba009002fa4d7ffb0f674af0faacf85ff31a567aa13c327edb27c4f18c000246608c3d7a9f57e8302fdd7c005421c5dc9e3904513ff0003301679859e13dbdffbc8447058000353908c2708fcb2df0a62b9c4b11ed7186815ae7c7102cb0006ff4a0157fdb595f089bff09fff00055a203814d79f17e09a8be9189aae8cfec3db2e2e602892120330ffc27807e000c025aa893dffc4908020dba1c7463c180601f402af82fffca009ff7fa0fb25f62fd37356c4b137fe5aa73512d57784ab0a2880100031d2845c2ffc2a814ff7c40dc43184f03685b18c610fb3e898d0a22ffc000e4024186a2392b0 (by decide +kernel)
theorem h16_52 : Good 19 10 P 9 16 t16_52 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(450,0x789ac5a928398a41b820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820)] 1 b16_52_0)
abbrev t16_53 : Nat := 0x43c001f07c0c20fc083f020fc083f0a0f007c0c1f0307c0c5f0037800de0038380e0e0
abbrev c16_53 := certify 10 P 9 16 t16_53 hosts17
def b16_53_0 := c16_53 20 0x1485e07a90bcfe08f8840a42f04823ddca8783f1e6043b81401750455400d482e320acf8143462140cd5027050991006340585 0xb7bc7fffff4826eb5d2114fec6100d483f3ffffb79c6566129bc2df023d6b9b293a057a09780319c48e735dc654759a1ae140e5ffe68447a5943fb99d6bffafffb17efffffff80316c821908c090830f03bdf41bf0ae000025a0ece59f0f417c1fff801c84149affd60aee687f06d5b08c6487ea5f447b8c7b0f2d33e6e8187e0f7fff10cf08e2d28628c5d014d46f3231c452200d098eb1 (by decide +kernel)
theorem h16_53 : Good 19 10 P 9 16 t16_53 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(0x7b9ac59d464950418440,0x73d8d398a45a92808062)] 3 b16_53_0)
abbrev t16_54 : Nat := 0x47c383811c1c40c71031c20f8083e0a0e007c001f0011c1cc60031800b8202e080b820
abbrev c16_54 := certify 10 P 9 16 t16_54 hosts17
def b16_54_0 := c16_54 21 0x3fb83bf38ffc8339f0ce3d303dbe002d4605d006180036e1e30705c200d00ced002101404090140cec082100cfc008d 0xf70000808000000000000059cf661ce32211b3a0a7e84216e47c1cd62d290f3ac6d2269ee526cbfd87a420462da462bffffee7b20f8bfffff3a2eec62f85f247e0f7bfbd06fc10ab7e80c5b00f62fa313f9d3fac8197c00000a000ab5dea0f6db7c2fa4b0b5e22f3d196003fee87e28801fefdd009efcfa5d00a278ffc02e07ff420460e732419920184061b84541c8b0 (by decide +kernel)
theorem h16_54 : Good 19 10 P 9 16 t16_54 := growS level17 (certifyS [(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(230,0x7b9ac5a92831ca418820),(421,0x7b8ac5a928399a418820)] 2 b16_54_0)
abbrev t16_55 : Nat := 0x4ec383811c1c40c71031c20f8083e0a0c007c001f0031810c6043181038382e000b800
abbrev c16_55 := certify 10 P 9 16 t16_55 hosts17
def b16_55_0 := c16_55 17 0x3fb138001514174606d180fcf04c050106404800500f2ca3c32078ca4c30139c2005021840031 0x131a53bd8b19d8c0d6d93c27bbff7c016f7fe0004025f0400000001577fdf593134618c20a14c9953e18fffb0a6faf8aa00009eb04a1187bfeff42012c1cf6976938218fb222fcc3f6a7575f6d13e5312235604f40000520ff7be208021862d076610b4218c061b84541c8b0 (by decide +kernel)
theorem h16_55 : Good 19 10 P 9 16 t16_55 := growS level17 (certifyS [(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(230,0x7b9ac5a92831ca418820),(32,0x7b9ac5a928398a418801),(450,0x789ac5a928398a41b820),(329,0x7b9ac5a548398a418820),(395,0x7b9ab62928398a418820)] 2 b16_55_0)
abbrev t16_56 : Nat := 0x484001f07c0c20fc083f020fc083f0a0dc07c0c1f03278085f0017c005f0018380e0c0
abbrev c16_56 := certify 10 P 9 16 t16_56 hosts17
def b16_56_0 := c16_56 38 0x41c260b8181e050b09026460511c0a4e00850e0450039440550435e0c0d83832074c8b059d00c580f5c02c4c0f184d6c10357b213c281d278060e08830e20c18c206a0d8ca061a4186c00f6007b808e20044c060a6d858908309 0x27e1cd8f9ba2b80fb8008ffc45f7bdc4eac615c0006fffefe00012c603886338c57020defa0df45bbf7c83a7c8217da0df6356b22c80814582613671a39a673505f20a8001000531fffafd80a15d0016500047bc5ffc1e2a417f07e2130047fd9005210001809002bf7bfe5046290bfff7fff0e77e1000220b8ffeea00258407ed9bfa3861c1f45d68c0a3e2b9e9b3097c420100dd00b6db3df2e326c8c7c2284251045fffff837be30fe5e0eba1e90613fffff600453000002bc00005310012403e27deba201bd415458000000470460946f01dab2 (by decide +kernel)
theorem h16_56 : Good 19 10 P 9 16 t16_56 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820)] 3 b16_56_0)
abbrev t16_57 : Nat := 0x490001f07c0c20fc083f020fc083f0a0d807c0c1f032780c5f0017c00de001838060e0
abbrev c16_57 := certify 10 P 9 16 t16_57 hosts17
def b16_57_0 := c16_57 25 0x874040c21c0065042da04ce008140275006542055838320acc79ab984c01ebc01ce806b8058b01e2607872023081380182106044089d004340305 0x807e595fb145917502c1a800afdb01029bce786ce0c62dc100c200f6862def80df85fa4000023ffc5bbfef6b1f08a342d20d902282f814e801e609fc207bff0f855ab0bfe01b0317cbb51fc866288411abbda70af83f2018023fffe0ffc4108000fffa015fb17128474ec5f8fdff718d0a20d03f569b8b18700000c80028a000103a007c6174bcf8c80308630380f1a8deec6306613c0d09cab2 (by decide +kernel)
theorem h16_57 : Good 19 10 P 9 16 t16_57 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_57_0)
abbrev t16_58 : Nat := 0x530003f07c0c20fc083f020fc083f0a0b007c0c9e0317c005f0037800de001830060c0
abbrev c16_58 := certify 10 P 9 16 t16_58 hosts17
def b16_58_0 := c16_58 28 0xc502c0c41411250845400d5820d228357803d402c580f85c6a142607890221b008c26b584f00c390118409c103715301841020c4010d20b4c81d300c168215017dc8605 0x80081ffe218c20160d4e000b1cc00e30fffec000425d1c07350e6a0be81776b8c3eaeb62f84f289fdd70ae01e022f8860ff821ff402bffc000039c00002bef5fdc09fe117ec32aa06bff036001013e0ff798d08e1077e1ff802bfe401b28de58be8380410641f185e1f969b1cbb18fc1f9e577f9c5ffffc01687fef041f1371d03f007a0f745988a1d0c6e927fe0c23c44018e54342b1 (by decide +kernel)
theorem h16_58 : Good 19 10 P 9 16 t16_58 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(98,0x7b9ac5a928398a410c20),(164,0x7b9ac5a9283988518820),(423,0x7b8ec5a928698a418820)] 3 b16_58_0)
abbrev t16_59 : Nat := 0x6c20383811c1cc0c73031c20f8283c0a0f007c001f0011c1c47073101c38380e0e03838
abbrev c16_59 := certify 10 P 9 16 t16_59 hosts17
def b16_59_0 := c16_59 23 0x6d6da68fce36d737b80066e022e0880a282f020080e02818be28278889dc78740d1a1766f820f8c202d001b4005d08074003d88034104d 0x98843e9cdae74c5ef418c796e943f37be11cd7c18b4ede6b518d4c11ccc387a72707711b73e4ffb7bcff82fc0003e7839f083d0001b87a00743bec84230f70407084b43aefffe11f205fa3ac8f45f80bfff340053f3ffffc004bf0033e8b43d786f48c60ff60380e000c6924e9f8a0ce8653c1c7841ec3e3e7c1d8570f70380886143af1bfe11c02519e92390b0 (by decide +kernel)
theorem h16_59 : Good 19 10 P 9 16 t16_59 := growS level17 (certifyS [(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820)] 2 b16_59_0)
abbrev t16_60 : Nat := 0x494001f07c0c20fc083f020fc083f0a0d807c0c1f03278085f0017c00de0018380e0c0
abbrev c16_60 := certify 10 P 9 16 t16_60 hosts17
def b16_60_0 := c16_60 52 0xa42c899485d4b2906fa95217852a42f1e94837d000d29031860511802160ca1412b5009d02c270065c00d50465410d508a9420e500991e6ead8c1c1905a7c1318f3573060e8f600b1701e74031603d700b1303c388181abd9030813702b01462141d01062241811061840721c0c14056900436008901624837f20c2430af380001c72 0x200000000000000000000057d107f0084236841f03920016fcde59739ddc7f064257df0b5190d3463111c07bbece9085aa3118ae907619085a77b08ad46638c4d28dba775b9e3f48dc800004f0fc0400fc01662f9c22d9c62cf0420d91cb0af0706745bfce2f80f46def787ee0b64211802312400084b7ffff6fff14400084bdf003bfffc55000109fffef000012e43ce969d2805fe500001504b053a007d826f7aeaffc025f0c47a7c3e155fe420aeb81fdf7f3085ffc7c7812402aeecc015e0fc426008ffb200a4200030120057ef63de5854017f0aea1c4447f020038008a23b55907e2055005b1f7ce008c2bffa6d80a27ce116ee0009f0000138007fe00fa29c5cdf3bc090231a23e401f08e2073fe37ba3187000214ffc1e0803e00bffe3c9428b22bf4c72db05d38be8281c89f98a7d7e36006896fe2ed003d06511cd00b40b2 (by decide +kernel)
theorem h16_60 : Good 19 10 P 9 16 t16_60 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820)] 3 b16_60_0)
abbrev t16_61 : Nat := 0x4b0001f07c0c20fc083f020fc083f0a0d007c0c1f032780c5f0037800de001838060e0
abbrev c16_61 := certify 10 P 9 16 t16_61 hosts17
def b16_61_0 := c16_61 39 0x3cf800154c8ca0f3dffa20efe0c1103417140b03105044941437001d800c5090d40275084542eca00c1e1d07873007af006ba01ce0173a018b01eb8038981e1c8086a02309ad60388118409c03a05830820c828310a0c088113a18579cb040d 0x26bc520c2106c841f37bd85660afc000002ef8010c5e0aa48db03b169480008e7e71b76b5b0e35f06be2ff0000b1800157bfefd80112c0040fff10c6100b06a002bf70028a6016c000057e000013fff82ffffff50004156c0000afffe16e87a397fc3585f006bb6026c15fbe00040012eaa5076663045f2ed47f2198a240018e010478b7fec1f14e039ebbb278aa01f884bf127c0008c20003e0e8057ec5c4a11d3b17e0724d0d4c28d861540d4201c27c1fef31911fc7ae00a0028824807985a2c61fffbe080013ec84000cdfff5960004f4000207400f8c2785df907f20865ced60ef082fe63ee62d494041ae (by decide +kernel)
theorem h16_61 : Good 19 10 P 9 16 t16_61 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_61_0)
abbrev t16_62 : Nat := 0x4b4001f07c0c20fc083f020fc083f0a0d007c0c1f03278085f0037800de0018380e0c0
abbrev c16_62 := certify 10 P 9 16 t16_62 hosts17
def b16_62_0 := c16_62 47 0xa41b6f14836eba90ba7b520e0b4a42f039485e7f290703f520dee655389acaa7134154c8c80f07fc1798c9f7800ea208a822aa01323cdd40154aee330787a8058b01e2607a78502e0e10531058e02c61026e056022fb430206e2a22310a0e80a30820e20830228684819a2822886192f020dfc054901c240505013df040d 0x10000000000000000000001620000000000000000000001674400c02108e71083c96e605befa8e5ce776b7c152bcc4c2d4aee3b98c4477dd5537bcf56a76acb7a41d7862d45be0f8b570155907e2ef7dd73a23a9d418c9654a901efb18b5830b7365f1061083842783bde80b345a0effffff9bd8be41fd0b308e69d8b4a404231fa3ec7b3defa1ff3a015de8d24bad3716e0e0ce3b7ca45f35ffbf88fed0c20204f80984dff7fff00002ac8f6835784a0bffef8001004dd0dbac04d82adf05fbebe510bfc04600c420003ffe8057ef63ea0053417f0517ecb047eef11bf883dc65be17214403b8086a3b55907e2055d92fdb2bd0a363e01fa4c147e67ffc8f0ec5f5ffd36c0513f07b220004780041d40013c0000273f71ee592100c2109d4c08cd6185c2fafc153aa18fbfffffc000abf40000758002fdeafb3f9b2298380c9c05c88610001ff83c26bfb04294ad7e57b979663ee62d494041ae (by decide +kernel)
theorem h16_62 : Good 19 10 P 9 16 t16_62 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(0x1ee29101,0x73dac5a9213988518900)] 3 b16_62_0)
abbrev t16_63 : Nat := 0x4f0011f07c0c20fc083f020fc083f0e0c007c0c1f032780cde0037800de001838060e0
abbrev c16_63 := certify 10 P 9 16 t16_63 hosts17
def b16_63_0 := c16_63 52 0x36b2fc248ab80017b45a847bc882456d168beecd4dabf20187f3553232917dd9919dc43c0f3dffac0fcc783f21eee3c3b872050d05414350c15e0f8c9b81dc00e1499d02f0063407cc80fb0038e8170b26c01700b85a02f10b73a0039011847044309ad60190546064109d040c6091dc2064381180e34837f20bfc07010c2b54c18579b0830586047040d 0x3a141fdf318b829499ce6955b8b5c7ffdf08c62484210855a30d0e8bf39c9ce7af7c0c6b9fb2116b63183216841ef8569abd800461083fe000000616fa5130d5ace1ce7339c04b579b03254a62eb59ce755f0a9731ff8c21083df1842107d62bf400000dce806317809d6127d252948339b4a744a56255764b5ad6f94a673595b2c4239a762d286df1ae8ac996cd317195e32c16fdf107af9022cf60df09ddfc596e639f127c217c481a2590e857fffc000000a26c7fdf273e41866fa39b4d3505f40ae973d3053bb6cc89991417ceadffdda24976a3f90cc51f000239c80203904bd9897f74893d7e5c093914647ff7c87b08d54fdcbc55122ff406dc537202fe6811fe201ab4866c5f8fdff718d0a2301c03e6f0a60aa3b93a6ad1850003fdbff14fc80421802016c000027fc7ffee9c0017cff75a2ff4288100198f609461800020b7d37c63d8f7403a78417ffe0005a005fff2100a7fcfffcf804dfffb200004b890000bff13e2cf73d1f79e18c335ffb6748a5fee62d494041ae (by decide +kernel)
theorem h16_63 : Good 19 10 P 9 16 t16_63 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_63_0)
abbrev t16_64 : Nat := 0x570003f07c0c20fc083f020fc083f0a0a007c0c9e0317c00de0037800de001830060c0
abbrev c16_64 := certify 10 P 9 16 t16_64 hosts17
def b16_64_0 := c16_64 23 0x783f073ef1407032050489422150035228357803d402c580f85c6a14309ad613c0318409c103715301881020c4010d20b4c81d30180404e7 0x1f1f39b273645b7f82b7ed30817f2000148c9c160d4e000b1cc80c30fffec000625d1c07350e6c8bf76b8c3eaeb62f84f289fdd70ae01e022f8860ff821ff402bf7b014f829a8bfff03783ffe64423841df87fe00aff9006c937962fa0e01043907c61749e5a6c72ec63fffe795dfe717ffff005a0f00c001f40185cf97385e84f0622a007804cb2 (by decide +kernel)
theorem h16_64 : Good 19 10 P 9 16 t16_64 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820)] 3 b16_64_0)
abbrev t16_65 : Nat := 0x6c60383811c1cc0c73031c20f828380a0e007c001f0011c1cc4073101c38380e0e03838
abbrev c16_65 := certify 10 P 9 16 t16_65 hosts17
def b16_65_0 := c16_65 16 0x28b88e751e46e039e8f011704404070140c5f11133d38c600d041b4202d31f8c009d000f4108d 0x97a67c182f7c2118150cbcb100700b58b4a3fcfb1c07cebbb0882e93b82f86380007fffb5ef87bd90846c0b800e00976e67a6e17a31849dbf6606b5a18c00080ae4f655ac34045f49acdfe71cf8328377f0be197c31800038007e15d816ff82018402519e92b90b0 (by decide +kernel)
theorem h16_65 : Good 19 10 P 9 16 t16_65 := growS level17 (certifyS [(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820),(0x1ac7a92741965,0x5398d2bce64a16418820)] 2 b16_65_0)
abbrev t16_66 : Nat := 0xc64383811c1c40c71031c20f828380a0e007c001f0011c1cc4063101838380e0e0b820
abbrev c16_66 := certify 10 P 9 16 t16_66 hosts17
def b16_66_0 := c16_66 72 0x35d5b1d469dd2a8e08a51b07ae0a38893947eaf3a906ef051fdf0aa42f23548050c2836cf9520138e2477ca9f9cd9b5b5466d734594791b9290bf155217ecca3c8dbd486003a90c05851aaac8a3c8c85429cb98dce3b8d8ce7a33bb0e0025c045c1101480650c174506e04014306c070103406c3e323214f8e3bb18c10e1041a4349918064201d0c0942c9918034202d0166414a909434009d202340cad07294ed6308614c7e3092148485013b42519000e4809908666200d016340529 0x8000000000000000000000b100000000000000000000016200000000000000000000057c000000000000000000000b18000000000000000000000b30000000000000000000002be83e000001f7c0007c000016bffffffff0420000000000ad0c03400007defffe0a065e5a9982e02934946b6002ee602d64217bce77fff97960981c58e6c41ef8b7c17e547846c2b5cfc1907cf3991f2febdfeaf45fbcdf0618cdc1a02843563ffffffffffffffffff802adcf110c736b9d293a1b62f15ac3bbce32518b5b0f9473c15e00000000000000000000057ab6b400007defffd4a07d2599494bffff8210000c5f82e5980000000000000000000015e4297fdef7ef8c5fbe020c2c5ad600c631289d00525efa58a53fe739daec5ff5b420ca909cc26c1ed4cbaa96e0cbf772ffe21035fd0b7c9d6ca6b94559f7cbe083c2af9825f74dee8be220b00140c31860001ff83ff083bfff3f0073df00001009600037fff7c01b83d087a1dd0304094211570501d83b1885f040070178015e3f016f3f2045f707aff43b7080000011c218921d906618fbdebffdf10aae4f8fff9900b73d0894a09ba2fff7c24dc4258b1af3c242299c8008bf849647ff74804b08081528d2f8c3af396184431660f0d3cf07a2cd1152fff0800beea00842e71c0bf07818c1d704e00a28fe205d787cf0bff07ffcc012580721f64428ff8fff10049ffffc00dcd87fff30028831f7ff8003e31c0020f6088fc519ce46114400002708ff820fd8f8c3847d2ffa238000740241cca1b92b0 (by decide +kernel)
theorem h16_66 : Good 19 10 P 9 16 t16_66 := growS level17 (certifyS [(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820)] 2 b16_66_0)
abbrev t16_67 : Nat := 0xc6c383811c1c40c71031c20f828380a0e007c001f0011c1cc4043101038382e080b820
abbrev c16_67 := certify 10 P 9 16 t16_67 hosts17
def b16_67_0 := c16_67 44 0x51aaac8fce4e90bea97f927429cb9a63e33b70d077b6c24604218009560114505e040504407111f4303c949123204f4e3832447c6b0805410210f0bc200d4702c05012025483fb60d7f036f80234009d1b9ac0c8510fbc8be720234048d000c4007142dbc1b6f 0x7be1278a6d3436ef3242636b75e6ac1ef8b7c17e447c2632dd7ffffffffffffff84000016b000802938736b5ffff1902c48f829a733427302d752be9dc9c03411a303176517c64f14a2c98f82bf378e8be3a1f7c040805d49b3ff61ecf41adaa2458be0e210b3efe85d0001b6187c03f84b6000000df93d407d710ab76be7c36f862fe52079617451a04c3fd08a117e2c2bd949f0218faa9b7c1f0289f5f9fd6409ec5f580d08966000001b9ff800198a853bf7c4935c204013800c363ffbffbf402fc1e0bb11e135fe73d518c4f64f7ff0dfd161002209a8d3dffc498af570307be0635f08020009349ed5a12c4d84a0bfb0fd7e763e03a28d77a2114425832280003dc031b0083da97c2983eff74400086100007c0382127510cb0 (by decide +kernel)
theorem h16_67 : Good 19 10 P 9 16 t16_67 := growS level17 (certifyS [(296,0x7b9ac5a909398a418820),(131,0x7b9ac5a928398a320820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(450,0x789ac5a928398a41b820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820)] 1 b16_67_0)
abbrev t16_68 : Nat := 0x5f0013f07c0c20fc083f020fc083f0e08007c0c9e0337800de0037800de001830060c0
abbrev c16_68 := certify 10 P 9 16 t16_68 hosts17
def b16_68_0 := c16_68 15 0x63fc7c3b400f704155e00e1700e70b76838ce00c1031013bc81d30041400ef208150071 0x7c7b193632716f0708000000030d8ffff400002dd7b7523dd0d0610a21f0ffa615ebe00ce1cfe6e2580e698be93a3f7662cc184e93bc470e9e0cad16fa3076968a2e43df380b5c844b00b5bf8c2515ff9dc78df0045f065134c171c0b2 (by decide +kernel)
theorem h16_68 : Good 19 10 P 9 16 t16_68 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(423,0x7b8ec5a928698a418820)] 3 b16_68_0)
abbrev t16_69 : Nat := 0x6ce0383811c1cc0c73031c20f828300a0c007c001f003101cc4073101c38380e0e03838
abbrev c16_69 := certify 10 P 9 16 t16_69 hosts17
def b16_69_0 := c16_69 26 0x51711ce30a1f2c37b1d005b0036e022e0880a282f020080e02818be282788898c01a08368405a27f19c1c642009c38609925b0c4c31bb8c801d08074003d 0x8262638a614c594c841e2b85d9896a81067058c6856d0e7f6e3f0ba5d084318480000afc9ff6f59fec5f80007cf073e107a000370f400e877d908461ee080e1096875dfffc2380c270ce82fd19400080ae4f655ac34045f07035c6705f832bffe8059009effca00c7fbd785ef09a13761883dec3e17fe00a2fcd9fc8f785587afef7fa280633c20f841ec3e3e7c1d82e01cc91bd0b1 (by decide +kernel)
theorem h16_69 : Good 19 10 P 9 16 t16_69 := growS level17 (certifyS [(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(32,0x7b9ac5a928398a418801),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820),(395,0x7b9ab62928398a418820)] 2 b16_69_0)
abbrev t16_70 : Nat := 0xce4383811c1c40c71031c20f828300a0c007c001f0031018c4063101838380e0e0b800
abbrev c16_70 := certify 10 P 9 16 t16_70 hosts17
def b16_70_0 := c16_70 19 0x7e63637b1e022e860ba28370200a183642009c386507180a0252619038e1002819ce17148500069041840039 0x1ae0f7358b4a3befba744ba7bb0c62e07bc0f8637c1ff441ef7c000040258000dfffdf006e3b2ef40037c033ff7af0bde137264bfd87aff3a998da279af7f9ce80510028004c093c227841bba2ffff9009ef848ede36855000bf210e008c325704e00a278370080037c03182e025071a8cb1 (by decide +kernel)
theorem h16_70 : Good 19 10 P 9 16 t16_70 := growS level17 (certifyS [(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820),(395,0x7b9ab62928398a418820)] 2 b16_70_0)
abbrev t16_71 : Nat := 0x10440800f07c0c20fc083f020fc083f0a0ec07c0c1f0307c0c9e0317c005f00183c060f0
abbrev c16_71 := certify 10 P 9 16 t16_71 hosts17
def b16_71_0 := c16_71 21 0x783fc1615018d400f4058d010c419c1c205704151a03d39c1062e00eaa03c0d5ec84e96b2d037153018b906e0503c380d4c1b8d 0x831ffff9fff461c000000000a3000613bfffffcfffa2dc00184fd6c86c7cd91645d26f3b064e30fffe0000025d7b75241bd68612256f04a713fbfff03e200aafffa00c7fff01fe41485f07fffff3c315f7e200002080e057c60390618a3ac002affc6340eff36fec53e80212848440081010618a101c4a78d2b2 (by decide +kernel)
theorem h16_71 : Good 19 10 P 9 16 t16_71 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(0x1ac59d464950418440,0x7b98d398a45a92808062)] 3 b16_71_0)
abbrev t16_72 : Nat := 0x444000f07c0c20fc083f020fc083f0a0ec07c0c1f0307c0c9e0217c005f00183c0e0e0
abbrev c16_72 := certify 10 P 9 16 t16_72 hosts17
def b16_72_0 := c16_72 33 0x6013a006487702804ce00b2802ee006a880ae082a841ca08b2821cb0706c1a1d0686c191c5f41c4206cc80f31603d700b1303c6135b0070230357b205f6860038220c1880f023cde5700189027040185 0x9df7a30fc611773dd172bde745f023213c220c5bfffc000004bc00042ba877bf137e15dfefd72fb4288080e5826137be00b00000abfff7c00009600002590f106974b417d00050402083ffdb29560ae0fd00a0087c40839e1077e00c21c840007ffd00af5b07f5fffc62ffec802908000c048015fbdff28231485fa33a07072e42fc43507ff5ff50315ffffffdbfa305f000ffe01f8538b5cea2a226863f7bdff684305801e311768c3f7d8febff146209bfa0084f8a4138e37b40b2 (by decide +kernel)
theorem h16_72 : Good 19 10 P 9 16 t16_72 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820)] 3 b16_72_0)
abbrev t16_73 : Nat := 0xd24383811c1c40c71031c20f8282c0a0b007c009c0011c1c47073101838380e0e0b830
abbrev c16_73 := certify 10 P 9 16 t16_73 hosts17
def b16_73_0 := c16_73 26 0x1485f943101b048071c1340c6d00594605d021f800150c1741c4d141b81006010104406a0a3180240d271803421190133480d903304005d011640029 0x357c1cd62d2d1cc721128f1ee400404bfc5916f9c4d00e9b141913c80030ad07adfcffc2882e60fc39000012f9e04298107a04744bb9e17f0311e01b2f91f00abfffffd1784d6c7fff6100a37c35ee1f6842ff9a1055b52763180ffb7c020513fff8ffbc0a2df8e408761000a1fffa81849af63ffa00430f75dedca7c60618ca30943d190637070f4bad8a20c187fdf49f1840810cce3a54b0 (by decide +kernel)
theorem h16_73 : Good 19 10 P 9 16 t16_73 := growS level17 (certifyS [(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(296,0x7b9ac5a909398a418820),(395,0x7b9ab62928398a418820),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820)] 2 b16_73_0)
abbrev t16_74 : Nat := 0xc3c013f07c0c20fc083f020fc283c0e0c007c0c1f03178005e0037000dc0038300e0c0
abbrev c16_74 := certify 10 P 9 16 t16_74 hosts17
def b16_74_0 := c16_74 24 0x51f7812fec0c30ff063fe003de0b0e2f9f83309e0a2843345c0740034540f021040c3f0c10430110414481d38004404d70043481b300c140905 0x6fc13694a80400f529d9800b719c666881f6e86421b4514f72000425fffffff7fff17c0e66733dbc818eb25ffcc3fbd7041ffba117ca0a69557fea18e4e00043ef085fb20000020005bff7fffff80017c1f0b3e03f0001300727ffffed60147f7c9b9b389b739b023604d73a6b7159e2c630001b4b9f9741edfd1f5f0f7bf3d2eff38aa10039483e2781dd307af03431c443040d494eb1 (by decide +kernel)
theorem h16_74 : Good 19 10 P 9 16 t16_74 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(257,0x7b9ac5a921398a418900),(32,0x7b9ac5a928398a418801),(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820)] 2 b16_74_0)
abbrev t16_75 : Nat := 0x10580801f07c0c20fc083f020fc083f0a09c07c0c9e032780c5f0017c005f001838060e0
abbrev c16_75 := certify 10 P 9 16 t16_75 hosts17
def b16_75_0 := c16_75 40 0x366fb34fec3651b57e4030fe6aa713419dc43c0f07e4f0080c3a0218834321c08e102ac506af0063807a73820c5c01d540785c6a145d00a78071a03871030357b206135ac0c204e04e96b2c0818903ff4171c01034133800221c00236816300e1483fb07047040d 0x2251fdef973ce739d1083ceae7dd01beb24126ef7b39bfbe5cd702a54a6369528e755f0a92406ac52941b4a5bdf12956a10785ef7c060907adefdf59cf3a184183e34a65e3d240d99ad7022c046c6128fdcbfb94530000053600435d1fb8b77f793dc08147f20002a00045fa400e6074d917eed7187bfd6c5ff0003ec984b4cade094e26f7ffe07c40155fff401883fdf042000afd8b91413a742fc0e7f9bfe451e0041280383f83fdfe2c238c0700de9c29e0ffb219c1fc0f049c154f9086ed37d430bdf77e4104a2197f9e0072012e1ffcc00efff2bb2e7628a4da00287ffc79c13804d4cd9ffbe013f64f2483e24d3fc24971c1561c387a0e46218c415ffb6048a5fee62d494041ae (by decide +kernel)
theorem h16_75 : Good 19 10 P 9 16 t16_75 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(197,0x7b9ac5a928394c418820),(423,0x7b8ec5a928698a418820),(329,0x7b9ac5a548398a418820)] 3 b16_75_0)
abbrev t16_76 : Nat := 0x10834813207c0c20fc083f020fc283c060cc07c0c1f03178045e01274089d0218330a0f0
abbrev c16_76 := certify 10 P 9 16 t16_76 hosts17
def b16_76_0 := c16_76 30 0x2c24ec67cc7954fd9d1e1fb3a453f6748c5a50d50fed0ae8d9ee0002e938186e2a128aa4e009a8066866627980d06863cdd402600f1c41470114da339899848603218868e062067ea161a028c985de7e 0x18000000000000000000001620000000000000000000005780000000000000000000015e00000000000000000000057fbe000d1df88420ef80b2958b1939fe4843b877c317825c83beea37c27388018bce6fab9095cd3c1e96e23f95d78dd373701ad139b28b6e5f8537e0802f90004158e0fdadff8059400002b2de20b7ef905bbdef5c2f7fe17d0127984b314f6ea08ef45a04202f05f3638000f8c5300bf4e2be08322afcbe35a4bf18bffeff05ff84def8380f88300be5c1502784801ffd47ee31d2fdf03e6082db8bdfc5eca0a31c5bb233ef70231c46711a981c0b1 (by decide +kernel)
theorem h16_76 : Good 19 10 P 9 16 t16_76 := growS level17 (certifyS [(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(257,0x7b9ac5a921398a418900),(288,0x7b9ac5a808398a418829),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(0x1ee4a0a320820,0x73dac5a9093986229001),(0x1ac59d464152320440,0x7b98d398655a90148082)] 2 b16_76_0)
abbrev t16_77 : Nat := 0x584001f07c0c20fc083f020fc083f0a09c07c0c9e02278085f0017c005f0018380e080
abbrev c16_77 := certify 10 P 9 16 t16_77 hosts17
def b16_77_0 := c16_77 24 0x180c28342a1c088b80f3a018b01eb8058981e9e01c70160f00833020c18c04e60104d05c6007b801124073c040a4102a175b84010c70035 0x413e4367bfd0bb7f793dc081455c637d9f92318f76600af07e2130047fd9005210001809002bf7f024800a90bf7ff9003ff144160734f351e30b00c5acab629e000bd9188f171f3166ed4c65001c12febe44401135fb00e00ef80000ad56863efe44f930012030935ff0925c7055cbbf591b0268002c0c6e018612035d980c26c4401caf7182b1 (by decide +kernel)
theorem h16_77 : Good 19 10 P 9 16 t16_77 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820)] 3 b16_77_0)
abbrev t16_78 : Nat := 0x590001f07c0c20fc083f020fc083f0a09807c0c9e032780c5f0017c00de001838060e0
abbrev c16_78 := certify 10 P 9 16 t16_78 hosts17
def b16_78_0 := c16_78 37 0x117d0c8954c8ca0f3dffa1e7c000cee21e18773878040e05030860811806050a0d4209508150261783a342ec8513007af006ba01ce806b8058b01f0b73a004c0f0e8046135ac0c204e017da1800c108340a0c088113a40ffd04f618579cb040d 0x11efe45ad6b652f69089bd5620afc000002efe00845e0aa41f8bfcf7bdeff382104de58b9e290610834420f7bd686b109040d8b4a493e0f5da50db3aee865af17c17fe7e5c44b1857fffd1b0004b000012c4e9ca0f9422dc8c5be481bc8bfe0000000020b7fef179f0897d7e8062ff45592141a0f4a317f9f55022009b74303802e822f976a3f90cc512000c700820ffeaec4dc2be0fc806008ffff83ff1045be00fcd914e1210781638abd8b89423a742fc0e7fb9fec51c1fffb2011c1fffffff0057fc83f569bcb17fffef610004f80042e00013d000081d003e309dbf7e5220a21947fb4d971b14c0128913144fced60ef082fe63ee62d494041ae (by decide +kernel)
theorem h16_78 : Good 19 10 P 9 16 t16_78 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(32,0x7b9ac5a928398a418801),(131,0x7b9ac5a928398a320820),(197,0x7b9ac5a928394c418820),(423,0x7b8ec5a928698a418820),(329,0x7b9ac5a548398a418820)] 3 b16_78_0)
abbrev t16_79 : Nat := 0x594001f07c0c20fc083f020fc083f0a09807c0c9e02278085f0017c00de0018380e080
abbrev c16_79 := certify 10 P 9 16 t16_79 hosts17
def b16_79_0 := c16_79 37 0x9e184b1483412a90b4ff2a991908be86444700a204a840af0746c542e040b0b73a03600b1603d700b1303d3c28170704230813713a5acb03c020c08830c30704a0c0a030689228ac0179c187de109228d021fcc189823504f740fbbcd2fb001107040d 0x40000000000000000000002ccc1f0000000001f7c00003eb75fef710e739c1cbdef7be68bb17881718c63484214a25beb308880d8b4ab83a35a7163fb33951d003bff8c3b80c13d0fa0d0fa500bf536c916445bfcaed36e9c5b4d68c6a049317cf989fb7789a00007808802bfec802908000c048015fbd8fa8014d05fc1467b2c11fc0973f7e428c9fbff83c2157f98f49e7f305f9c22f600013c003ff007d14c15ff7783f46308450859e19f031ffd28822e9059d0f0fdf443717c808280184763a001c3bb69037fcc4b7adff050030b3e0000000127dbf02a735c4309240bf24145117000000093a44332df6455cad6e587929a63ee62d494041ae (by decide +kernel)
theorem h16_79 : Good 19 10 P 9 16 t16_79 := growS level17 (certifyS [(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(423,0x7b8ec5a928698a418820),(0x7b8c428d01,0x73dac5a9213906628900)] 3 b16_79_0)
abbrev t16_80 : Nat := 0x7c20383811c1cc0c73031ca0f0283c0a0f007c201f0811c1c47073031c38380e0e03838
abbrev c16_80 := certify 10 P 9 16 t16_80 hosts17
def b16_80_0 := c16_80 68 0x14869fba90d3f1521a7de91f620523ec3fa47d879521ada0a435b29486b64247db5a48fb6b091f6d487e71bfd8774a432ef54865dba90cbb548fa08e91f411523e81fa47d8ca48fb1a091f6349486a20290d442521a890a38f31d471e60a8e3cbf48a82a2915053d22a0a4a468e4048d1c8c91a392147c4db28f89b851f137c83c7f0f0f4034400d94032400d50033500c5c0c6f0117400d40701400e50531c086d140f400b5052941495037100de5036900dd4036d40d94141f000f40539014d4052d 0x3e00bf81f3fffffffffffffcbc24bf81f6400ffff2ffffffffffffffe6895fe00bf81f3fffffffffffffcbc24bf81f6400f8603cbfcf800008bffbf9a25d96987d11bbdc969df1b18f2d670e0c1a108d94084139c4aff005fc0f9fffffffffffffe5e125fc0fb2007e226000000002bffcfcd12afc017f03e7fffffffffffff978497f03ec801fe9c8aca4e907d4108b886eb37401bf023ffffffffffffffbe1127e044d803ab9bd94a2df083d485c21156e8037e047ffffffffffffff7c224fc089b0074636b0e20a50c18f096b47edcbfff1bfffe0176bda48901ca05ffffe606004b7fa002bfffe805fc4bf03dfe610ac9f2d3b8f1b230fffe0006e784cf083d87940743bf864f8c3b9cff073fc4b3412cb5f11f824f87fd10ab40008740fe006f89be00000000055b3eb988ded0e32ffff3030025bfd0015ffff402fe25f81eff30856924ec6f5526c65a00043740fdffaf8a7e00000000055ff80000000017c023250f1b8eb0 (by decide +kernel)
theorem h16_80 : Good 19 10 P 9 16 t16_80 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(395,0x7b9ab62928398a418820),(355,0x7b9ac1a928398a458820),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(487,0x3b9ac5a928798a418820),(230,0x7b9ac5a92831ca418820),(0x6b1ea49d0659483,0x5398d2bce64a16320820)] 2 b16_80_0)
abbrev t16_81 : Nat := 0x454000f07c0c20fc083f020fc083f0a0e807c0c1f0307c0c9e0217c00de00183c0e0e0
abbrev c16_81 := certify 10 P 9 16 t16_81 hosts17
def b16_81_0 := c16_81 20 0x1485e8e290bc2a5217856032a7004dc007518a90ee050119411a782231603d700b1303e06af64274b5960604403890270401c9 0x5e0ce000002df64528b7c548a833a31889483ea8e748d2d5af62daa49c70984dbe3547dc808c17003e29809dbfbde4743f17e2e0437ff7e2c811706070c02dba11f514e8459917799ff08117f38200e80f085ffd9005210001809002bf7c005006288be0fffffe7862bfffffab7fe60bf18bbff0007f8c60efbdef96df186109c1a0044f8a41b8e27b42b2 (by decide +kernel)
theorem h16_81 : Good 19 10 P 9 16 t16_81 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(0x1ee20d01,0x73dac5a921398a320900),(0x1ac59d464950418440,0x7b98d398a45a92808062)] 3 b16_81_0)
abbrev t16_82 : Nat := 0x198001d07c0c20fc083f020fc083f020fc07c0c9f0127c045f0217c08df002826060e0
abbrev c16_82 := certify 10 P 9 16 t16_82 hosts17
def b16_82_0 := c16_82 18 0x45f431c1e6f2f841ff81853c1d1ce0161b00a78063c05e5016309ad902c211903c0e05430850c11a09df000d 0x25eac4adad6b95cd2959eb2c41f8bfde7bdeff3a20ffe758e1734f07ada7b10ee79e61d9e85cfe89d28461ce87e4afcb917ffd8ff5a8a245fb6185483bb980042211c1ffe87db3057f6747f90820000058766ffefee7ee2bfedffe887fac6100007ef41fa86a945df4521f1c65cf162179861263ee62d494041ae (by decide +kernel)
theorem h16_82 : Good 19 10 P 9 16 t16_82 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820),(296,0x7b9ac5a909398a418820),(0x7b8c428c20,0x73dac5a9283906628801)] 4 b16_82_0)
abbrev t16_83 : Nat := 0x1c64383811c1c40c71031ca0e028380a0e007c601f1811c1cc0c63031838380e0e0b820
abbrev c16_83 := certify 10 P 9 16 t16_83 hosts17
def b16_83_0 := c16_83 16 0x1471e632e3e3f8e6f01174505d141b8300474231609c2005001a42019032640d01032140039 0x36ffd00000000001f07c4057817be108420f6b7d28be00b10b16a69061271ce36a68cf772783ff083df000000004b0001f00736df7dfcfc211841e0bc5580a418d0001ff07fd002f8a2127f2f877b7ede0fd421673e7e87c60f85f7840f083bcdc0035b0eb63282e029071a4cb1 (by decide +kernel)
theorem h16_83 : Good 19 10 P 9 16 t16_83 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(395,0x7b9ab62928398a418820),(131,0x7b9ac5a928398a320820),(421,0x7b8ac5a928399a418820),(230,0x7b9ac5a92831ca418820)] 2 b16_83_0)
abbrev t16_84 : Nat := 0x714003f07c0c20fc083f020fc083f0a038278089e0217c005f0017c00de0018300e000
abbrev c16_84 := certify 10 P 9 16 t16_84 hosts17
def b16_84_0 := c16_84 19 0x18405210245c079d00c580f5c02c1909060441b0106185001500c2680e300f4e0005002fc02db2059c0421 0x38bbce239f38b6b9cdf54d0c22feecc015e0fc426008ffb200a41080001046018c000014f90ff6156851c0017b2311e2f03e7b287b18e000e14834e9818276431a07f8e7e5e29e87249be2183ffefc0000afd9600572ec55f09a7e3ff2517c1be14b877f830c462200d09cab1 (by decide +kernel)
theorem h16_84 : Good 19 10 P 9 16 t16_84 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820)] 3 b16_84_0)
abbrev t16_85 : Nat := 0x104c0800f07c0c20fc083f020fc083f0a0cc07c0c1f032780c9e0317c005f00183c060f0
abbrev c16_85 := certify 10 P 9 16 t16_85 hosts17
def b16_85_0 := c16_85 39 0x7f63c103c1fe0e0b82a2a061a801ee18220f80e108b802680e1b00668086306e0e0a830668e082b4129b04a6c1a1a1762e4a0c4d549dd60d01e9ce083170075501c3b014f00e34070e10606af64274b59606c141d51063141831061d4014d 0x1095ae3c1e942881537aac1b720c7fffdfffc18400104b7ffff7ffe14400081498ff3e0ffc22dedc69d813b1551ff63f7109bfff800000146fffc14800104e000413ef84367e6d0afdffff600005507ff27fa013c7c0ef3a070c30d077c38386e8be077dff0845e2c3f07ea26fac9097fdef84bb09a00d7a000142bd5f6e387b3e8be44ade094e27f7ffe07c40155fff4018fe6e242109d8bf039fb6ff814780104a0100fe0ff7f8a88e0fffffe7862bfe421fa4df30bf782106542147df07ec010effec200c428946158d07e179daed3552065864134e17940b2 (by decide +kernel)
theorem h16_85 : Good 19 10 P 9 16 t16_85 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_85_0)
abbrev t16_86 : Nat := 0x202c383811c1c40c73031020f8083e020f807c001f0011c1c470731c1038382c0c0b030
abbrev c16_86 := certify 10 P 9 16 t16_86 hosts17
def b16_86_0 := c16_86 38 0x192da1436a2a654583c08da8b8c345244691f134cd0d5bd11417800150079c447c05014603ee3c3a068c8cd1b828c83e3213141cc14e02f58138704c401107144780f0f01c4005031550c5103084047d8b30500d10033500d508045331f 0xb6fffffc000040427f87df59bffffffffffffffffff042b1a601800003ef7ffea028002dde60a001ef0420001616000b752319fff3ffffffffcc32f2dff52265b4000083f1b221bacc6d740e0125a418e30a3b3edc8000dc4f205e0f57b2fe0a012fe9f7fff10f8fce8bd918ab71e0c5b66362fc05fff9a00298bc5078a21eef7fff802592ebfad87e01ec25394a2bf5f81e672218bfc157e6efd211862ea4e1c8428f7441f887e000c25006fe1507da21348ef3f70ec00001482c7f802a9a861eca9a70008a200473033c279bc9c894097c6172d136f650ec633fffeb4530a2e806800212624cc1ff08b16002d9bfde0c615c03dfff6018402821475b8cb0 (by decide +kernel)
theorem h16_86 : Good 19 10 P 9 16 t16_86 := growS level17 (certifyS [(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(230,0x7b9ac5a92831ca418820),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820)] 2 b16_86_0)
abbrev t16_87 : Nat := 0xc3c003f07c0c20fc083f020fc283c0a0f007c0c1f0317c005f0037000dc0038300e0c0
abbrev c16_87 := certify 10 P 9 16 t16_87 hosts17
def b16_87_0 := c16_87 30 0x24769d6520ca2091dc919485e7f2906d4a52178165e0ecf3011cd04b341e0b0e2f9f830f375001c3045c07400140467f3019820e888b01e19a2a1e6288e0a1aa2f348f8280ff01d04050500c348cbf 0x4000000000000000000000af5841e07c843177dd6c41df17308207c5df028621b19d108b58bf58463285b99d0bdecbcb3bf27bf29452b1982f6324d2dc67199a207db9985f74da63dcd8761ff7bff0bf043dfe03ff8b600000027a018c7deec013004dac97ff30ff80108f07bef8c12185f8be9c68beb18630000efcc48f86fa0a6f643d607fdf0fc4bb09b6115b245bd8fff3e167c0c32454360084d06d34f989630c24108d9e1f42bff3fdd17be40bf9240209002783adf9c06b0061083862d007c8c32eb8407fe27807dfd10025c40810a96850b1 (by decide +kernel)
theorem h16_87 : Good 19 10 P 9 16 t16_87 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(32,0x7b9ac5a928398a418801),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(296,0x7b9ac5a909398a418820),(164,0x7b9ac5a9283988518820),(0x7b9ac59d464950418440,0x73d8d398a45a92808062)] 2 b16_87_0)
abbrev t16_88 : Nat := 0x4c4000f07c0c20fc083f020fc083f0a0cc07c0c1f03278089e0217c005f00183c0e0c0
abbrev c16_88 := certify 10 P 9 16 t16_88 hosts17
def b16_88_0 := c16_88 25 0x290b238521786403c07004d8314700354405582a360d0c8309205cc580f5c02c4c0f4c046380b18409b81580a74b596060c40cf901c440305410c40539 0x8239eb5bdf7c5eff0361cc65dd88d29e0f5b329855b2ecb7b9a90831508853f1f39c690685bec83193ebe817dfefd72fb428d0ba12724730bfd58be0f504dff7c1089a26f0edcf7bbe156f60fefffe8c5ffd9005210001809002bf7bffda19f00bfe046bd17114403b8086a3b55907e2055d934db21d0a20400356804a1841f0a118513030833ed7bbe78e318ffeebc80629841004db07803183ee33bb687231c443010d094eb1 (by decide +kernel)
theorem h16_88 : Good 19 10 P 9 16 t16_88 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(164,0x7b9ac5a9283988518820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(0x7b8a320901,0x73dac5a9213986229100)] 3 b16_88_0)
abbrev t16_89 : Nat := 0x206c383811c1c40c73031020f8083e020f807c001f0011c1cc70431c1038382c080b020
abbrev c16_89 := certify 10 P 9 16 t16_89 hosts17
def b16_89_0 := c16_89 36 0x48f89a6a42f5cde1f9df9c731f1b02fe71e5a26f68a0bc000a803880a028c07939037171a7017ac09c382620088f01e1e038800a0e42a192206468184202389012a41fdc06fe004e946de1008a26de273d8290431 0x8b9ffffd800008080030000b9ce0583bbe88462e739fef8b33e001f1805dee7463181722dfac809ab7a50e06ed750ca9dcc2f8c5e10d22df61e744b9dc597c5921ee640b3e28479e67bd1840006c27904f07afee7b02f897c7e745ec8c554b6c01183e317f3d480c009816dbd8765e7c8918e2ea4e1c8428f7441f887e000c25fc2a0fb542691de7ee1d8000029000c1283be44d429946100039819e13c0000000ecde4e44a04be30d73fb37fa100bf0782ec4784d7e3f44c6213d8000000024c59aa2a31e86318387ec99ff743184f03e86110c61924d7e0089200dc37f1c144021a5075b8cb0 (by decide +kernel)
theorem h16_89 : Good 19 10 P 9 16 t16_89 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(421,0x7b8ac5a928399a418820)] 2 b16_89_0)
abbrev t16_90 : Nat := 0x784001f07c0c20fc083f020fc083f0a01c278089e02278085f0017c005f0018380e000
abbrev c16_90 := certify 10 P 9 16 t16_90 hosts17
def b16_90_0 := c16_90 14 0x2a991902605438111903d700b18409b80c18a0822800283140182002681e3001fc0431 0x2100810520886eae4690a36dbe00e4f702051533fe7e7d00c63efffc7f6c02a80f812b2034861084ffab02060c316be83d447d0c770811d00862ff380e0082bc34f241e3f4631ffb60f1004518867b9fff13c1ce14a32ff430c452200d098eb1 (by decide +kernel)
theorem h16_90 : Good 19 10 P 9 16 t16_90 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(0x1ee390c328901,0x73dac5a92120c4731500)] 3 b16_90_0)
abbrev t16_91 : Nat := 0x20ec383811c1c40c73031020f8083e020f807c001f0031c10c70431c1038382c000b000
abbrev c16_91 := certify 10 P 9 16 t16_91 hosts17
def b16_91_0 := c16_91 16 0xbf38d1417800150071014061c130f01c03c720014c3c328f0c81e3100140461400c42011 0xf9833c16f623fefd7192eebb90001b09e413c1ebfb9ec0be25f1e018ba1cb431fe5dff1a41362fa11e0fbc918c02f802f075ca59a0e88630001bec87ff30fdfe743f1842883fdf6ca1014610e8a33641a20c3f7feb86ff782f82e029075a4cb1 (by decide +kernel)
theorem h16_91 : Good 19 10 P 9 16 t16_91 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(450,0x789ac5a928398a41b820)] 2 b16_91_0)
abbrev t16_92 : Nat := 0x210c383811c1c40c73021020f8083e020f807c00970011c1c470711c1c38382c0e0b038
abbrev c16_92 := certify 10 P 9 16 t16_92 hosts17
def b16_92_0 := c16_92 19 0x1a1abb0340bd3c68a49640630a282e803edc18651e186c50d201994047dc602f58138704c4005003b4201103404052d 0x16bf8e9fa41eba410400029c6ae6073df20f9ce73a62256ad7c14d31da2516529a29fbee5225fc05cebe3084f249e0f739cadc37c885f7041e833f03a30b76360c2928efec3d4461f458ef05b8c7a94f608917dc7bea1d0028f7441f887ff9787c6904d0f9423de1f5232ff8feb66feb83184fdf7f20ffc61e88221b5e13c0241cca1b92b0 (by decide +kernel)
theorem h16_92 : Good 19 10 P 9 16 t16_92 := growS level17 (certifyS [(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(450,0x789ac5a928398a41b820),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(0x7ace670440,0x585ac7a92831ca4181c2)] 3 b16_92_0)
abbrev t16_93 : Nat := 0x212c383811c1c40c73021020f8083e020f807c00970011c1c470731c1038382c0c0b030
abbrev c16_93 := certify 10 P 9 16 t16_93 hosts17
def b16_93_0 := c16_93 36 0x68a488d23e2699a05e9e34356f4307bc0e014505e0005401e7121f4603ee0a3a0e8c1cc12898c420128d0d380bd604e1c1310044780f0f01c4005431440c214035400cd8b3040cc5080440c314ccbc0d01014840621 0x152000009ffffd81fff00002dc09825937d210de20f168456a537b2185be135b02b8422a465740e20a511c197805c4adc91f1777b0efe31c027fd9fec510001b89e40bc1eaf25fc14025f27a70fb22156fdbcf400e805f36026c33fc00bef7fa817f8a0e917f20c5f00007dcffffc0004fdd60429009e17e2ea4e1c8428f7441f887e000c25fc2a0fb542691de7ee1d8000029077c99ac5358c200473033c27c5c4d900068031fa04000018059cdc43628efa17f5940018024c5d00b61df44318007f803909e06cef2318c36e5e7fbc127a20886d784ff000000dc02418ea1b92b0 (by decide +kernel)
theorem h16_93 : Good 19 10 P 9 16 t16_93 := growS level17 (certifyS [(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820)] 2 b16_93_0)
abbrev t16_94 : Nat := 0x4d0000f07c0c20fc083f020fc083f0a0c807c0c1f032780c9e0317c00de00183c060f0
abbrev c16_94 := certify 10 P 9 16 t16_94 hosts17
def b16_94_0 := c16_94 28 0x21d01034140c21820450429c0065050dc01360cc1420940b050231782c3a0c8c81739803d78035d00e74035c02c580f1303c3901184d6b01c208c204e0060841811 0x7e7e5c45b1457fffd1a0004b0000128b24160d40006c0057ed80514c04a5bf0ca91705921481ee6dd28c336f7903f745581d0078010a3250fb81e9842f816998453137c56e7fdd68ab5517fc036c22f976a3f90cc512000c700820ffeaec4dc2be0fc806008ffff83ff10420003ffe8057ec5c4a11d3b17e073fdcff428840404f83fde630238340fd5a6e2c61c000032000a2928039627b02b3 (by decide +kernel)
theorem h16_94 : Good 19 10 P 9 16 t16_94 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_94_0)
abbrev t16_95 : Nat := 0xd30003f07c0c20fc083f020fc282c0a0b007c0c9c0317c005f0037000dc001830060c0
abbrev c16_95 := certify 10 P 9 16 t16_95 hosts17
def b16_95_0 := c16_95 30 0xda0a75520e036e0f0c8e01db00d74031d80670078c40430110c30410311701e0c01400140cc104444680f0083481d3a03dc020520acc06410041404c1036fc10510a3fe0cbf 0x2625a82529528dd678d6e5e5bfda5230e611a431c12360fbb900c7f003e13ef3bc687ed105fed87ff20fc001c27ff7bf827c0a20bf85a77b0f185e03efffe24f12ffa13f451461dc087d810c3270001ff7802f8000d8000d83e127c07ec0ffbe1f8976136ba2b748b7c2f16ab04dc1840f867a5fb8618d595d047a12dfbf4000047e24f2bf74c2affc06080f900be1070c5a00f9185fff00037d78320c7f13c1c1822e86fd18dceb26c98e2883deffc0f402810a978d0b0 (by decide +kernel)
theorem h16_95 : Good 19 10 P 9 16 t16_95 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(32,0x7b9ac5a928398a418801),(98,0x7b9ac5a928398a410c20),(164,0x7b9ac5a9283988518820),(423,0x7b8ec5a928698a418820)] 2 b16_95_0)
abbrev t16_96 : Nat := 0xc1c001f07c0c20fc083f020fc283e0a0f807c0c1f0307c0c5f0017c00dc0038380e0e0
abbrev c16_96 := certify 10 P 9 16 t16_96 hosts17
def b16_96_0 := c16_96 61 0x9022067fae9589174e68455d082406ba40f5045cdaf18006136820f8fe9e147218523a027851fe184d8c4ba0fe286308c8c001a3ac0e006bc181c5f33d860e0c8781a08cf82231e6ae60c1919036717d05f3780fdb00cf2793e4f81e9818c3902b60f8a02e625f06c9912a4027023cde499fef9c320f2207c08070a3cddfd007a18061411a14065505b10368430e18538610e54438404e54138500e500fff0071 0x538007fffc0ce7df0000002ce9951adf3172c598bad5e955cfbbff98c8bbfbe1082210a90d20270883ce7107df057c2dd00000a107f2000020b000afea130b5ce98c2f7f9d3f7cb372d610632517bdad6ead6ab9d293a52939cf7be20df9d5ab8c0b95299d294a3a557c2b700800000000000007bc002cc53f75a52945ad6bdee842ae0d7f9ce7ffffffbe40c6a708e6b0e6201bb4b38a7b3fb3b278e4bfc9917c6ff8f985928bb17ce1174e3166e9dd6a84d645f30652776538b393e083f58642faddfffca1147941fcc7614c00182760fffef084b73a27fe20920000f408fc2bbf4c415f7dfa0960135f6c00aea5b31aa86505fff89371870a3db1f7e41ffe6557040e154068005e17fe3082d7f6846e846106d0117b5ff8c28000920001441c91001512fc6cb8fd62483ad84f471ee31a07bfd987a29803ef05fef87ff388680000a79fb1be0409a54bbf9076c1f7167ab055fef1c2b195517c0e344deeb14c07cffe00428ac12e031400005209fc3df2bfe18400104a00d1fedf97ff85384082740213f28d0e49f98aa000087ecbd7db30b45fd034ffb8917663ee69cc520c5ae (by decide +kernel)
theorem h16_96 : Good 19 10 P 9 16 t16_96 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(32,0x7b9ac5a928398a418801),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820)] 3 b16_96_0)
abbrev t16_97 : Nat := 0x216c383811c1c40c73021020f8083e020f807c00970011c1cc70431c1038382c080b020
abbrev c16_97 := certify 10 P 9 16 t16_97 hosts17
def b16_97_0 := c16_97 27 0x2282f0002a00e2515188402111780c4251c18c3860238eb0270e09878163c078800a061080e0210b7a00620044805863000dbc41e31838c2011034040521 0x10001b09e413c1eb5ce63c7b7903180003f093dff61f800021c9ed781144b8000ffff700b211901ba0d71663d79d11bc245fee883f10ffe5dff1c412ffb710be912c90f3f70ec1ff2ade1812309bc9c88e097061e5ba94687e08c2add77f13c62be4e607f3d00afffd6401b9b003fdde6fe66c62185d93d17fe828837573c8a90c3184fdf7f20ffc61e88221b5e13c0241cca1b92b0 (by decide +kernel)
theorem h16_97 : Good 19 10 P 9 16 t16_97 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820),(32,0x7b9ac5a928398a418801),(131,0x7b9ac5a928398a320820),(421,0x7b8ac5a928399a418820)] 2 b16_97_0)
abbrev t16_98 : Nat := 0xd70003f07c0c20fc083f020fc28280a0a007c0c9c0317c00dc0037000dc001830060c0
abbrev c16_98 := certify 10 P 9 16 t16_98 hosts17
def b16_98_0 := c16_98 13 0x3f3835d00c5c07400140c570381410310220481d3015cc8205208341091 0x7ed2918730909d71a942765dcc674d2ccf798318000741efe3e03f200043fee7be1bd8ffc0128422dba4edba1a7043181b03099578431c1d6cf81145107fe1f803915e1c5880e9f7d18c0850c4c2a56b0 (by decide +kernel)
theorem h16_98 : Good 19 10 P 9 16 t16_98 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(296,0x7b9ac5a909398a418820),(32,0x7b9ac5a928398a418801),(423,0x7b8ec5a928698a418820),(0x7b8c548500,0x73dac5a820394c418928)] 2 b16_98_0)
abbrev t16_99 : Nat := 0x242c383811c1c40c73031020f8083e0a0f007c001f0011c1c47073181038382c0c0b030
abbrev c16_99 := certify 10 P 9 16 t16_99 hosts17
def b16_99_0 := c16_99 59 0x1131b863468a4c68d0d0288537e7b7a6d22fba8d9bd9151474f2a41bdbd484487a90bc515217a52366fa10dabefba90bfff52180982430c2d45aa8f13f0b8910600054505d0075c447c09014606d180f4503ee3c32234681a3b828c83e3223141cc1df02f5c135614644118714418d51e03c740fc314408210f0ac4009011f400f12035500d10033604c10331420114cc7c0501414fd0031 0x200000000000000000000057c000000000000000000000b10000000000000000000002bcf7ac1be149aef739a7f3a58d3e9f2af5b26825f280632b5bffffb01079010a3e1f7d5bffffffffffffffffff82157ffffffffef880000001f7d5e40000000001efffffffc015bffffffffff8400000000015fffffffffffffffbe20000ad0c02ffffffffffff4f4c205a800000001f7c00000000015f67f9fffff0420001616000b5091adfff81077ffffe6097973fdfbfbfecc018bfe2049a5780fffffffffffff410000a939cc16c1ed1250086f89b6f73a8e77a017002f8484107f928061ff7c016c9e60bc1db025fa94025fa7e000041f9d17b2211f8200000000abfff802db8f061db33b17c000000d109ac17ffe5af0a7ded141c28964bafeb61f807b094c528afd7e0779d0c62ff0543ec20360618f2f2c5358a2c8008001fd71ffe81d8037c7d4000047bdeb6fb4426ffc0000000157fbf5f19f9885f00239819e13cd74cc0045c03080000000f700849befe28d7bbd28b8918be1ffe6bffc4d07714dbf6efc6374034001092b1c19e6f427ce1006000498aa00fffe100630ae01efffb00c2023e9ffd125800000373a81600311c021a5075b8cb0 (by decide +kernel)
theorem h16_99 : Good 19 10 P 9 16 t16_99 := growS level17 (certifyS [(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(329,0x7b9ac5a548398a418820),(230,0x7b9ac5a92831ca418820),(32,0x7b9ac5a928398a418801),(450,0x789ac5a928398a41b820)] 2 b16_99_0)
abbrev t16_100 : Nat := 0x424000707c0c20fc083f020fc083f0a0f407c0c1f0307c0c1f03278085f00183e0e0f0
abbrev c16_100 := certify 10 P 9 16 t16_100 hosts17
def b16_100_0 := c16_100 22 0x3005dc00b419c1003a408b1c1145185944054580f5c02c4c0f4c0453a5acb2078781518f3795c00b24827306f1408e1403170031 0x17ffffebfffc5bdefc21f8fa15e10fc2506d02cc101a0b6ffb7ff87b1b06b49ef8c2f9003a0c339a176dff83db98d030fec802908000c048015fbdffed0cf805f0800ebcc3415c18ba0f0006f0ca107682f7582bfabc2fd04100000343b07ffdf77f415fbe208cc81905f0779d9f3bc38c215791fa88652f53753c22a65ee69cc520c5ae (by decide +kernel)
theorem h16_100 : Good 19 10 P 9 16 t16_100 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(164,0x7b9ac5a9283988518820),(0x1ee18901,0x73dac5a921398a410d00)] 4 b16_100_0)
abbrev t16_101 : Nat := 0x246c383811c1c40c73031020f8083e0a0e007c001f0011c1cc6043181038382c080b020
abbrev c16_101 := certify 10 P 9 16 t16_101 hosts17
def b16_101_0 := c16_101 40 0x2fce3a428f49e1f9d218098f6e4e63e3605fce7c338f2d137749d9d077b7224600054505c09014606d180f27206e2e3d704c08210f03c20110f0ac4009001c52c0b20fee037f0121423ef31f8c808518dbc008d002d42b6f014050031 0x4000000000000000000000afce0583bbe88462e739fef8b30e3f4f8882ef73a318c02117250a67f7be1bc317ef80df0b539cc16c1ed0bfb8b7e42047730be31784348b7d86f83927c16526cdfd87bf1e487b9902bc06de382d89f9ec90e5e9455207c38e773d17d84107ffd94030ffbe00b5c61e84fe12fe745ec8847e0800000002aa676000c1d18bf92a40e006c0b6e04f6bac5658c610f9849819e184d54e44a4c3e30dfa1c019ff36b2be113400000007b80424df7f1469bfff64009b5cdb8f7717c2fbf1fa263109f1556d0dd18b8c6527b5ec2c14401c6859d09bfe10000012480fffe30028b00000000491708327139f0c20021cd8f2310c68093a5af44d3be1600311c021a5075b8cb0 (by decide +kernel)
theorem h16_101 : Good 19 10 P 9 16 t16_101 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(450,0x789ac5a928398a41b820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(421,0x7b8ac5a928399a418820)] 1 b16_101_0)
abbrev t16_102 : Nat := 0xc84001f07c0c20fc083f020fc28370a0dc07c0c1f03270085f0017c005f0018380e0c0
abbrev c16_102 := certify 10 P 9 16 t16_102 hosts17
def b16_102_0 := c16_102 38 0x41b0208c8c0a238149c010a9818a00728618a202bc181b07065988a176500676a34040e99260a793c9f36c039c02c540f5d02e30810c1c53c870cc440f110083502190c4c4830d801ee000580dac00f7011c4008980c148309 0x872f881b7842d800077ffefe00012c603886338c574fe7d647ac2afac0606ee148bfbfcfcbdf6455d07bc0336015e77a59f1d4685f20a800100053abe4a78822f74eec22309fa40797da045573dfa097f13d0016400047abfc1ea6b4417eddd3c00009b80e58851114651ae7fd778ab7f200a7ff5475003805fd765e165c0a20dc008f3d838c60ebc168406b8c6800006c010a60fffd3ffe81679ef5b8dbf057eb842acf0ba17e87c2ef86514ff2f075d0f4830f0002158ff2d41ff6298068e480513400000af000014c4004900f89f7f40806f50550460946f01dab2 (by decide +kernel)
theorem h16_102 : Good 19 10 P 9 16 t16_102 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820)] 2 b16_102_0)
abbrev t16_103 : Nat := 0x250c383811c1c40c73021020f8083e0a0b807c00960011c1c470711c1c38382c0e0b038
abbrev c16_103 := certify 10 P 9 16 t16_103 hosts17
def b16_103_0 := c16_103 29 0x47f136480015141741c4e0501410c5181b4603d070bb0b0ee0c3a0f0ca3c3d704c2c0f1003406014b02c0c6510055007508044043502804090101c3c042d00c7c003d 0x3bbdc66202c579bfb5f469db77fef802d8187a03f44b0001b80004373a2964623f0400000001570317405e89b7c25adf1ec62fc7ce003136026c33d1fbe16b81d82cdf658318f9405b130ea318000029c03c935c28a31f801b2104d71a5024ffe2ae9adebaff451bdf7c70714117d16063d1876f8cacc0c3d3eba2bfe0bbeefa410befffffe04027f4410f3af09f400087bdce00210c80040ac02325075b86b0 (by decide +kernel)
theorem h16_103 : Good 19 10 P 9 16 t16_103 := growS level17 (certifyS [(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(329,0x7b9ac5a548398a418820),(450,0x789ac5a928398a41b820),(32,0x7b9ac5a928398a418801)] 3 b16_103_0)
abbrev t16_104 : Nat := 0x10f00803f07c0c20fc083f020fc280f0a03c2700c9c0317c005f0017c005f001830060c0
abbrev c16_104 := certify 10 P 9 16 t16_104 hosts17
def b16_104_0 := c16_104 21 0x3682e54307fc1862083886063801acc80eb203ae8073803a6c4cc4050c600ef2001481d38040681c3003bc0305401c40471 0x8435360c5b8862971bae051dd9bffc6518ca461ae039ae735c5bff8c1b2038a3f2ffc021e042fd897ea6984e46100bfbf84093669fe0fcc4dff7c0027f8a309d73fec385524001019fffc633a4ef15c01f832800200039d179a30720003666c7fe400970accfe7a124029ef0949457fe77fe6e3e117e1745be83f0651040743ccb2 (by decide +kernel)
theorem h16_104 : Good 19 10 P 9 16 t16_104 := growS level17 (certifyS [(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(32,0x7b9ac5a928398a418801),(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820)] 3 b16_104_0)
abbrev t16_105 : Nat := 0xc90001f07c0c20fc083f020fc28360a0d807c0c1f032700c5f0017c00dc001838060e0
abbrev c16_105 := certify 10 P 9 16 t16_105 hosts17
def b16_105_0 := c16_105 45 0x7ece54c22aab802d019d3fb0d940f4e5fd4837cc2468ac5107de7980c3a030208d02670040a00ca800ab070649c090e023cdb7e382638be7bf041598e702b2059e4f27c5d00f600f9c01c540f8d40435810c0443061042541461050c60c21033941f110cc840721004340305a03fc10ad 0x483ff03e6318bf26f190e74b7404264f77bb5ce0c907d10973c0b449033f916b9f5aa000b543ea6129406dfff8000410adfc2b6537bd6d292f8449d15a0669ae574316bc95190422c4256b8f07a523eee5a0180adca739ad73dae8beef829b093d16427e597fb1457c7d0901c2045b82018401e82a2d6ba4d7461bfffeb2008a342d20d902282f800204e0255e7800208bcedd60f084d6ca7ff30fd780001a20de40001bfcd0be03b9ef9023fffe0ffc41b34ffffe626ff844e141851cd8fff21ec275cffb0e157f1812c463ec5fb4ba1f3808a364020004127897fe09fc288406e03e000461f080001ebfc5b000212c9c0007ffe00be0f851f01f83bed746d68e31cd1ac7099134d8030010248822118def88610380f1a8deec63c9135c84513e2d1887aaf7518c08508ac1a56b0 (by decide +kernel)
theorem h16_105 : Good 19 10 P 9 16 t16_105 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(32,0x7b9ac5a928398a418801),(296,0x7b9ac5a909398a418820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820)] 2 b16_105_0)
abbrev t16_106 : Nat := 0x894011f07c0c20fc083f020fc2836060e007c0c1f03274085e0017800dc0018380e0c0
abbrev c16_106 := certify 10 P 9 16 t16_106 hosts17
def b16_106_0 := c16_106 27 0x7ebb1c022aab803d397f48d48ca1e0fcf301820065407401a5002d40075838320b4f82638be7bf039c08b79b785e02d048980016342f0c0464c6f01424010d00c2408a9 0x201ff8001a3fd1083ce7ee05be0e00003ec9f98c8041e200b9710845ce7b811922084b6c2dc256b8f07a51c20551e1ee3dcd673ef7bbef8bf3e5084020805db1ef7f7f00a2f23800038002fa0ea305fe8511ffdc5701c5306f4b363a8a0c20a7400fb04def5d5ff804b6ca7ff30fef20af0dfebc5f0901ac7cd815ffc1014c4808023193c319a4010022ffc613fcce0bfd0a200439ee130a70073fd0804de799d2700410c380010a4100800c7fc018c1ce90c1397430c4522407404cb1 (by decide +kernel)
theorem h16_106 : Good 19 10 P 9 16 t16_106 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(257,0x7b9ac5a921398a418900),(0x1ac59d464950418440,0x7b98d398a45a92808062)] 2 b16_106_0)
abbrev t16_107 : Nat := 0x2c24383811c1c40c73031820f8283c0a0f007c001f0011c1c47073101838380e0e0b030
abbrev c16_107 := certify 10 P 9 16 t16_107 hosts17
def b16_107_0 := c16_107 50 0x68f7b9a90704c5217a5e3682d91e9edd218010a067e3091eb81290c0581221fd6a2c20f941430d289bb7c36b9bdca0bb13500368019a208ee022e0880a8032860ba28370200a1836038081a0371e1d03477051887434a42ecdf041f19395aa005194106d5f0cc20290f09c402d08d340cc505314005d08064003900366200d841340529 0x6c6527f7bef0e317f7dc802b7cd6c0328099e7403197e1568000000001f7c00003e10796eee810c7edfbdc8fdff5ef35b917ef38118633701f11cef5981710c73673d317e0ae314598ecbf9ef84e552a0fa8261ad407b7fd6c77c14a0000c14acd1a97fdef7ef8c5fe6020c2ccffffffffffffffb0000054b5b004a40945f0041ef832b42000402fffdefffdfff45490795bfd37c39c83c76ff55f469a5aded6ca4dd06a81d5e131c4d83dac36049409920ee7fdfffbfff8aa8507bfc00382f9ffffbfe7e01760001f783ff083b7ff9f803bef80000804b0001bfffbe00dc1e843d0ee818204a108ab75e1f7d35fa2fc05fff9a0029f7b45070a2592dbffd07ff70213f8019705bc8fff780637407ea5d942a807c1fa003f175ef73e003e805fffffff4580537f8842b17f504cf8920d39e3b36010c612080e6879d0c7c00662a7fa1f187e18cf071e107a001fe00e78a341c8c428847fc0fbec786143af1bfe11fe8f83ff10c0241cca1b92b0 (by decide +kernel)
theorem h16_107 : Good 19 10 P 9 16 t16_107 := growS level17 (certifyS [(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820)] 2 b16_107_0)
abbrev t16_108 : Nat := 0xf10003f07c0c20fc083f020fc280e0a0382700c9c0317c005f0017c00dc001830060c0
abbrev c16_108 := certify 10 P 9 16 t16_108 hosts17
def b16_108_0 := c16_108 33 0x520e10e3682d35230e549b4fe001b414b4810450065400549d1123015640bdb00d7403d803e70071503c3011050c60c2100c1603018035c80052074c03d320b8e010100f8c010d003fc1071011843061 0x29000000003ef8000083c002e4251ef7cb7ef79d1883be756a45d0f81a09ce3184122eb6b5364a8052bbffd6ad72cb665ae1a11c0e5f9a3c536a3b5ffb93e401ff87ff0c37fffd6401146c1df08a50fc5f4a24935b26c5b5bfadacfb6817eddd3820009bdb0ffe41fff844e141851cd8fff21ec275cffb0e157fffffdc00005f4800207bfff8c3270001fff802f83effcda51b43183eef7a7bf5031b9e97419c0007745e68c1cbffff400f7b3f000e012c00f802f7fff6801ec5a04d90f5fd821483a09000578061f460d0c1e93282bb5d851060788ab6854b2 (by decide +kernel)
theorem h16_108 : Good 19 10 P 9 16 t16_108 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(32,0x7b9ac5a928398a418801),(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820)] 2 b16_108_0)
abbrev t16_109 : Nat := 0xc94001f07c0c20fc083f020fc28360a0d807c0c1f03270085f0017c00dc0018380e0c0
abbrev c16_109 := certify 10 P 9 16 t16_109 hosts17
def b16_109_0 := c16_109 43 0x8aaae07f61b29485913290ba9652178f40b40675485e148f3011cc8510654006500391e6efe83cdd5b183831e6dbf1c131903662fb4301740b1c18500154f21d008904b4cd00694818c2198483e2203908060a098c81e129910a22c280a480ad2008680b1238508001c72a03fc0525 0x8083c0f90a62f7c4c641ae2d47fe0fc1bd6743164e6f986b7fffffffffffff8020000005af107f0084236840f825bf856e24e005ce73a9def21797b95b87da8ead6ab6883ed6b0cfd6e338ccd103ef7daf7c0a530ee608bbfb87ff16cbc18c49008230830037bff08ae72fb490604d90eebed54a817c1fffbe010f9400005412d5e8000508bcedd60f084d00427a800015eb64073ff1e45fffffe6fc122a80e0fa0035e06106601648ac9863ffb9c700113c8006363ff14fffe0001cc7d2cf80f40000000ec18fadf00be018cfbdb35f6714f9ed6f85089b00020a605d47fd88a10f87aff44d4a68e7936f0b3e855305d8102ff8120006e8027e490114700021487dd69687064610167747f2515f7be28e86f085f48197490013c1d5f9946fb230c452200d098eb1 (by decide +kernel)
theorem h16_109 : Good 19 10 P 9 16 t16_109 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(0x7b9ac59d464910328440,0x73d8d398835a829400a2)] 2 b16_109_0)
abbrev t16_110 : Nat := 0x2c64383811c1c40c73031820f828380a0e007c001f0011c1cc4063101838380e0e0b020
abbrev c16_110 := certify 10 P 9 16 t16_110 hosts17
def b16_110_0 := c16_110 58 0x1a3dda2a2282bd469dd2a8e224e520138ea40286145c473290bf1550c41d2a02e3f9486003bc3fba1883c5e9cdd050af03738ce7c3801a701170440540194305d141b810050c1b01c040d0123206e2e32120446afcd0d8c62a4caf8a6200e84032081080072264c8c01210148203cf00f09c402d0942480ad1219c45010861440852af8cc7e3202140485101a48099880340529 0x7fffffffe08400000000015afc1fffc1fffffff041ef8967000000000000000000000166c1f0000000000000000000b51601a00003ef7ffffd032f2ddaff81ddec633173a2f91e58f1fa7c44177b9d18c60108b11c0b0739d108c5ce73ce79638063e83fcc5a54c62ef8057f07b7fd6c77c14a0000e712d47bc864773ce647ef7b188acff27dfd5601091e0107dc9d6be1d39ecc4000420a554f02c60000000000000000000005884e61360f6a65d54b7065fbb9fc7e74c1b7c5b17c5e48bc618c3c507b7acff62fc0003ef07fe1076fff3f0077df00001009600037fff7c01b83d087a1dd03040942115703d1e83df085f32835d26c4be8085efca030c3ba2e0ea7d8165faa027c5687bf55c517fe1f0840aaf85f13a52649f8a20000000004dfef849b884bbffbff4700a3637a7f1044d39080f7f092c8ffee90096f750857e001d17f504cf8927b592b50f1f18690aa76c22845f8ab466813e7463027e00bdcc63f8ba24d0019600d079f10a3e008001bff8400000497fe20063ffffff0802783a8af3a088231847fc10bec7c61c23e9ffd11c0241cca1b92b0 (by decide +kernel)
theorem h16_110 : Good 19 10 P 9 16 t16_110 := growS level17 (certifyS [(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(421,0x7b8ac5a928399a418820)] 2 b16_110_0)
abbrev t16_111 : Nat := 0xcb0001f07c0c20fc083f020fc28340a0d007c0c1f032700c5f0037000dc001838060e0
abbrev c16_111 := certify 10 P 9 16 t16_111 hosts17
def b16_111_0 := c16_111 36 0xb4067422aab81fd8f55520db2e0f4e5fd48380db82f323dccf301e0ecd83c35a02f6c035d00c70410c04433050c51530411701d00050c2140d45530fc08c903c040f0d23bcc3113d30622cb620dfc054520c34111d041441c41 0x20000000000000000000002c6a1078000090800c5def6d75c9892c094a4fff788db7be1d6ed29ee7352efbeb58cad12a702d42ba41f66b55b3cd52ab719867134a380ad78f04991b72211c5a11b42be2f7cf7fdf80612ec9df995930c2c20ffe9e00a75b17fb3fa042fdbbb703e0137b61ffc83fff7c042850a20c275c67b03187897fb09f62880020963e73ffe08a0fd78297b630c60001d0011f00739eff4603df9b1f02409362054e13dc0b7b2eb79ed806184a12f8a0009a143baf185be0c67ffffec000a7fff8000004dfa000042c0817c2beb3b3e03230c9920f7ff89e0e2c40f4dce8c60001d6f84540911c0822d437a44b0 (by decide +kernel)
theorem h16_111 : Good 19 10 P 9 16 t16_111 := growS level17 (certifyS [(296,0x7b9ac5a909398a418820),(98,0x7b9ac5a928398a410c20),(32,0x7b9ac5a928398a418801),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(0x7b8a448500,0x73dac5a8203988518928)] 2 b16_111_0)
abbrev t16_112 : Nat := 0xcb4001f07c0c20fc083f020fc28340a0d007c0c1f03270085f0037000dc0018380e0c0
abbrev c16_112 := certify 10 P 9 16 t16_112 hosts17
def b16_112_0 := c16_112 42 0x6ba6070d754993fb1eaaa42e9ed48047c178a723dce043142ec851c1b9b3b52c060f0e83c3db00d8489ca4e0163820860230600a00122e03a000a184081a120e888d8160848819362c0782a3202209269247d980b1241bf8615e7001c0408f701414010d003fc1051 0x20000000000000000000005780000000000000000000015fe0f800000000003e00001f5b84852d5f3179d31375ce5f25d8ce6189a51af4efb73e7e91b997c72efe4d8b37b0634606cc2f842dacf3e1a831a869b62aac1557ffffd40014fc00cf7c00080025d6f5ec87e710bfdb0ffe41fdfbe00147c51001612c5f4f8ea0d8231feee1ffc225800000039fff8000720001d0011f00729f004603d617fdf0fc4b16ba2b74893a2e635c3da00423b00c60ffc205b01ec93dd41b8c2e8f002230455a27fffddc0017c29fafc3238218ef8a4df8e114fe41d6d80c9c5f5fffff500053073ac2e97dd0c306000164027fe809f86fe6fff200096fec10a41debbdd90db18c0850c4c2256b0 (by decide +kernel)
theorem h16_112 : Good 19 10 P 9 16 t16_112 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820)] 2 b16_112_0)
abbrev t16_113 : Nat := 0xf30003f07c0c20fc083f020fc280c0a0302700c9c0317c005f0037000dc001830060c0
abbrev c16_113 := certify 10 P 9 16 t16_113 hosts17
def b16_113_0 := c16_113 15 0x3f3c32301574030cc0410311701d000561ccc81d300f4c8005011040ebf041460cbf 0xf8f839ac5a5e61975b80f4fddae6c41e3f9d0be0ff01448008185206d024000830c9c0007fde00be0001d07d31e7c03f86307eada87de10637fffe801ea98ba0a742583aace8c6b1861092430602bc0c20e0c117457e8c6e7dd154c314402810a978d0b0 (by decide +kernel)
theorem h16_113 : Good 19 10 P 9 16 t16_113 := growS level17 (certifyS [(296,0x7b9ac5a909398a418820),(230,0x7b9ac5a92831ca418820),(164,0x7b9ac5a9283988518820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(98,0x7b9ac5a928398a410c20),(0x1ee394c448500,0x73dac5a820290e618928)] 2 b16_113_0)
abbrev t16_114 : Nat := 0x2d04383811c1c40c73021820f8282e0a0b807c00940011c1c470711c1c38380e0e0b038
abbrev c16_114 := certify 10 P 9 16 t16_114 hosts17
def b16_114_0 := c16_114 26 0x1e42219c406d031b4087e00054305e0101044050a17b0b0ee0c328f0c41014445c3d0b048044005031a42d074704d0d1310064060108024042d 0x36236fe32f382f8b7ba1d07da177fffffc0204f41fc000200a2000025f3c08535fd17c6178556c7fff6100a3e0fffdf00055ae96d2f8fe217e3e70018b820f419bdadb8c2e98231e7c5f82ff451fc803fc304bc0001b61eedbfb3889fe0bff8027e01027ffa7ffe041d900ffc1d13fc00000008a5ed83ffa04d3ff4207ffff8c37f63f8400c8065e88221b5e13c0241cca1b92b0 (by decide +kernel)
theorem h16_114 : Good 19 10 P 9 16 t16_114 := growS level17 (certifyS [(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(296,0x7b9ac5a909398a418820),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820)] 3 b16_114_0)
abbrev t16_115 : Nat := 0x3c24383811c1c40c730318a0f0283c0a0f007c201f0811c1c47073031838380e0e0b030
abbrev c16_115 := certify 10 P 9 16 t16_115 hosts17
def b16_115_0 := c16_115 24 0xa42ea99485ea5290705f52178aea38f319405c642e3e3a1883c57e71e022e8c0ba2836038082f108e100641c59100a6440d11434046d1113480cd001740039 0x400000000000000000000058c03400007deffff3fcfe055f53d2ffffe084000b3cc0816e46019ffffffffffef5832f2e755b72fcbae74c5f85572c96a472e77e3f9494a7824211ab5d0bdfaa5f0f85176a4aed526e3f807bfff48ffffbfb74b51b0626ae09690a535f808f772743ff883df003fff804b87a10743b7af53709ef9463a40fc8d0f6117c00010f9ebde64a11547bd14216fdf18c80010ab77a200449ee000001ed20143fee500be925fff8a8ee8653c207841e82e029071a4cb1 (by decide +kernel)
theorem h16_115 : Good 19 10 P 9 16 t16_115 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(450,0x789ac5a928398a41b820),(65,0x7b9ac5a928398a418440),(230,0x7b9ac5a92831ca418820),(355,0x7b9ac1a928398a458820),(421,0x7b8ac5a928399a418820),(164,0x7b9ac5a9283988518820),(0x7b1ca59cc348901,0x629af3b84158ca432500)] 2 b16_115_0)
abbrev t16_116 : Nat := 0x1f10003f07c0c20fc083f0a038280e0a0382600c980317c005f0017c00d8001830060c0
abbrev c16_116 := certify 10 P 9 16 t16_116 hosts17
def b16_116_0 := c16_116 27 0x122954e3e0ef40057700f4001579034f00c3c0f1432a608c899300210088972bd84e01c191f18c040c2100c14810d00c3600d72001481d320b8e010100f8c0461 0xd3197e2fc67377b7bdf160ad7c100e0733121e2a329c37ddcd8f5e6c213e86106421c04cb08637f722ebe613fb623fc83fff0412f2bf804588ef004e914227c000745d08ba0ef7f6f58820fd5bbf8441efe4594ab0a2a27e3c3a905502b7d3878ae0c20f935f8c1d18c64080fffe0001860001fdef6c30dc6217e0003ba2f3460e7bff0002012c00f802f7fff6801e83a1000080006106511cc14340b2 (by decide +kernel)
theorem h16_116 : Good 19 10 P 9 16 t16_116 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(230,0x7b9ac5a92831ca418820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820)] 2 b16_116_0)
abbrev t16_117 : Nat := 0x13f00803f07c0c20fc280f0a03c280f0a03c2400c900317c005f0017c005f001830060c0
abbrev c16_117 := certify 10 P 9 16 t16_117 hosts17
def b16_117_0 := c16_117 20 0x630c44c314d40c41011d01d00050d03d70075c40c1c11c3044030d8035c80052074e01010037e80c7101c40471 0x93623133ef68616f5e9c4fc4a17c0001f173c2e83b0000eafffb5007f40a000300979f180030860e90add379a1842adfa1ba2b83083f5f9a247843183ded441a88431c0007745e68c1c8000dc2e7d7d07ea08800c00960eaa2f0104018700039003f0651040743ccb2 (by decide +kernel)
theorem h16_117 : Good 19 10 P 9 16 t16_117 := growS level17 (certifyS [(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(164,0x7b9ac5a9283988518820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(230,0x7b9ac5a92831ca418820),(32,0x7b9ac5a928398a418801)] 2 b16_117_0)
abbrev t16_118 : Nat := 0x10d80801f07c0c20fc083f020fc28270a09c07c0c9c032700c5f0017c005f001838060e0
abbrev c16_118 := certify 10 P 9 16 t16_118 hosts17
def b16_118_0 := c16_118 91 0x5b6fbb8d74f3117df6be35d3c5cf174a622be4bc17df6d0543c9686ba7991b4e47a291acd276b356cfd9ca9a9070903fb0d9478ba1646babcd0da03293c59d7035d5ed46d05d80da0b953c59f56794db0c6d05a218ff36d5f900cf2f01155628d33c223e555f0b841f7d3c03070ec1862091cc2c32190ec382259c097c02801ee202b820a93d024b08965224706cc8169dba5b964074e89e28ba018ec023840ce00e309ad607011611c0a89b60132b6010c21437811c6053c0e7b2602a3818860e398088286251f32981f112083406350ce4481ffa0b8e0081a099c8205000443806388011b40718070a41fde0062491886822e39b67b0c0d 0x103e000041ef83ef8000001620000dfffffffe7e000000579ffff20000000182000000599841e27c844207e2def7ce96ef003bff7bffd8002280212c41e18083ef960f6ebfef94be007fbe107df0800000147f07f80107bdc03e10a800578ec108ddd52dfdd94988c6b1d8880c0cbff03ffdf17ceabdfe891df1081deee20f7ca76d479ac0427379ef15f0212de0f03ffdefffe5ae34a48458c847fc00d71908425fffdf59f7911bc060003c93fffeb6b13a44ebe42149b57a57beccb33faf0758883cef9c93134ab32d983f32c3e618b6b679d5aa63dffcbfadafdf094890859f0800cf5420083defbbe14e80000000000000003c100166707127b924ebece8c94884b501818419033ded6bdf094abc09fc96b641a2b18841ef858e577a308be210c62d6b5adad6ca3f96ad662e233c62a842ceb80d5ad7543b9873aaf85492035529425e652d6b694ab55dfcbb5ad7ba58c29496bacfa7bfc00003dfdf0841fc2af0e88116a43917fdb1f38d7b37d6b84a049917c83fee5fdca2c8000029ae021ae835c5b00000032013dfef07b8d0288800f00395e581fb7c5c17fc1ef8dfc88574862149f3945b643be481cf0b3fffbfff804da0eba16082017c5fffc02f89a898d7f21f820044018851bb5ea0d7c5f17c031e05d024f80011fffbf084025b353fffa625800384e027fdefe09ec28ecdc1199f07613ae7fb808ab5fdff8918147e401ac64f885f9fb7f0f0613d800dbe1844ffff200073fb9c880b41448c00fdd424c5f97419800000007e819802200968c2ec42fb061863b25fb9eef45f08ab910461086308013f767f0b3e036ae6a1455dcd07e2ec3817c1d2ea2418a818ff9e0072012e1ffcc00efff2bb2e7628bbff000391ab44050fff8f1826c09a000405699f3ff7c027ec1e4907c49a7f8492e382afe180e138028be003bec9fd8a60e03e2870210c64c7e06001144382e87485065fee62d494041ae (by decide +kernel)
theorem h16_118 : Good 19 10 P 9 16 t16_118 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(32,0x7b9ac5a928398a418801),(131,0x7b9ac5a928398a320820),(197,0x7b9ac5a928394c418820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820)] 2 b16_118_0)
abbrev t16_119 : Nat := 0x984011f07c0c20fc083f020fc2827060e007c0c9d02274085e00178005e0018380e080
abbrev c16_119 := certify 10 P 9 16 t16_119 hosts17
def b16_119_0 := c16_119 25 0x430ff0402c03032807c1002801ca003abc01ec81634078b79b785e02e00050c046826b809cc008980b8e006f00b9c800520824047f020c41031 0x200007935f27187df107af9022cf60d6c9cd7c59080810072f8ffbe017c02fa0ea2e6fe451e82c6fee6ad8c3fef23830e14424c800010e100f7fe7c0abfe080a446822094c4f0cb3fcffb9ff8a7eebbed795df0c693607ec1fff1e744ef135ceff5ec804f4060009b11fdf802207b0001ddcf807b844b014c1afb626835df832e4f8611e7e6b78426c4403c26520ab1 (by decide +kernel)
theorem h16_119 : Good 19 10 P 9 16 t16_119 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(257,0x7b9ac5a921398a418900),(197,0x7b9ac5a928394c418820),(423,0x7b8ec5a928698a418820)] 2 b16_119_0)
abbrev t16_120 : Nat := 0xd84001f07c0c20fc083f020fc28270a09c07c0c9c02270085f0017c005f0018380e080
abbrev c16_120 := certify 10 P 9 16 t16_120 hosts17
def b16_120_0 := c16_120 36 0x1aeaf386d3f804da7ed800ef7048d60c91400e55407e0f0c8e113c9e4f8c15e3f36c0361227283207ce016ba058e0621838c606a08c0a000a1840a9b1f0042807cf01398041200bb803de0044c05c66d85e708205400c40431 0x3e809fbffd0634a51fb5af65bd08346e58b7bef9d3252222d425734f07a57ee0e9d76057dc975efff9fff46100400834113f09eef3761a45fe73ada39ae0b3241f74309462f804047cbdf8af5b07fd3cfc62ff80011dbba70400137b61ffc83f12b000070935ca20051114651ae9bd078aa0383e900d981840001089ac5b08c258406e039fff461049000819600c3ff899d80827980f25c27829a48b7a729f45197ff3f23026289ffbf8f07e003825fc77d14044bfe9c6df644b657201c3b73bfd7b2013ec001d9ffd0aa8009f80223803c06ff2014618d971b21ec452200d098eb1 (by decide +kernel)
theorem h16_120 : Good 19 10 P 9 16 t16_120 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(423,0x7b8ec5a928698a418820)] 2 b16_120_0)
abbrev t16_121 : Nat := 0xd90001f07c0c20fc083f020fc28260a09807c0c9c032700c5f0017c00dc001838060e0
abbrev c16_121 := certify 10 P 9 16 t16_121 hosts17
def b16_121_0 := c16_121 49 0x17df69a0b411d9469981a90681b049d10a91a18194837cc1fd86ca48c4e349189104aab146955629045f4322a0d7c83ef05895022d4019500151e6dba9c1d1965424306ad017b601ae80638108a81f0b73a0036050c214610270060221830a60430b0282c3a0a18a011a071083d22c3c9b1ba640ff9040a18598280c61042b70c0d 0x8000000000000000000000b10000000000000000000002bf83e0000000007ef7be00016b647fe11083b2df410836002e418c9bef724cf584e749be2cd6418852b108142b7e66e258e010b8000a5e09c42ee51e59a36e41d0201ba01f5aca10ad68341372c618b863f3a9be16afe27885283792ef820efbf5b8ba16fdef8fda083df217ab174bd20420d8cbdf041ac8d6211101ad4871b7e5cfc71af67c13080200055a1e359cfc9d17cd1500202d8030c00004f7fffd640114685bf1b202805ff9b0000082fffb00661a4f539c227de3d6c7efc08bf6eedc0f804ded87ff20fffdf010a1628c275cf7b02157b7c01f9f228fd12117d1838be0001d7c07f581513c1fa37ff589bc4bff04fe1464e6bffd88a1aaea001aa7187180440e05f16c000014c9c000781e00be0fb630e007f0c782d8123d0455ff7ff80078017c91c5ad236288326e9083790318ff89b2e3629ec9139439007ca3ff913e2e60e30739c18c33db6c5b42a5fee62d494041ae (by decide +kernel)
theorem h16_121 : Good 19 10 P 9 16 t16_121 := growS level17 (certifyS [(296,0x7b9ac5a909398a418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(423,0x7b8ec5a928698a418820),(0x1ee310a348500,0x73dac5a8203906628928)] 2 b16_121_0)
abbrev t16_122 : Nat := 0xd94001f07c0c20fc083f020fc28260a09807c0c9c02270085f0017c00dc0018380e080
abbrev c16_122 := certify 10 P 9 16 t16_122 hosts17
def b16_122_0 := c16_122 36 0x6ba7660befb4a369fc026d3f6c0a2cfc1b028030c080a8004ab00e85d90a382e33c9e4f8c15e3f0680fdb00d8489ca4e0163810ae8163830821228002861021808b0f2607008040a01d3803ee0084d04f64934a175bde0077c0421 0xb087f0f0273175ffd441b796e11ba7e8c5108506316d7edd77420d1b962defbe74c85088b5095cd3c1e95e4b3b5d04297726d0be2183b91840000000000030f39ac8bb918ae900c200e7bd6fefe012e4a2e92c238c5ffaa800008379204f5f6c42ff80011fffbf084025b778effc025f6c3ff907f7ef80051f14400604b28d74be80c5501c1f4006bc0c21060581f866184124001f657a308ff7ffa80629c0348000e89f16bbc8887d10c699b3ff61fa1b7ff9480517ffb8001ef86002280135ce8c5bfb022cfb828c0e6b8861536e0fec43d13fe89ba26807010dc030affffa00000002fc452200d098eb1 (by decide +kernel)
theorem h16_122 : Good 19 10 P 9 16 t16_122 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820)] 2 b16_122_0)
abbrev t16_123 : Nat := 0x41c001d07c0c20fc083f020fc083f0a0f807c0c1f0307c0c5f0217c08de00283e0e0e0
abbrev c16_123 := certify 10 P 9 16 t16_123 hosts17
def b16_123_0 := c16_123 19 0x23e21020589c01b7001d0ee041991420e5046960e0e2fa1210f35730206cd600f9c02c1889460c40d89031a40b81 0x6d709ed524017dc2c9e2f6eeef08002000428bfffff600022dd6c004f7ff15500085d04ba16c3d1ef67068e30fffdefffe25c87872cfa7a8be10cf8200142bffc000039efc00078426d66ef303bbc0be0642c6fe942b81dfffa0588031a0857c10ea29825f0e0c2e9861a0f003400853063b09aca36863ccf2b46e1112b2 (by decide +kernel)
theorem h16_123 : Good 19 10 P 9 16 t16_123 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(257,0x7b9ac5a921398a418900),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(0x7b9ac59d464950418440,0x73d8d398a45a92808062)] 3 b16_123_0)
abbrev t16_124 : Nat := 0x10f80801f07c0c20fc083f020fc28070a01c2700c9c032700c5f0017c005f001838060e0
abbrev c16_124 := certify 10 P 9 16 t16_124 hosts17
def b16_124_0 := c16_124 55 0x9d39f3515f62a1e2ee0b4887a9ca34ee814837de22bed47488804e35d5e6947f7cb8da0b4417e07d491a36785f81f48da0b951836fc2e0fcd5562902aac51a8be864446f992072580ea093a881ae082a40469093ab203ae806309ad6070114d899890b73a0030854efd36c980a8e0621838e60220a4e82862880e818e2c3f191fc680188624e2e030c5919100ffc1867ba0217ae39b67b0c0d 0xfc3eefef852924063bcef95f00000fffffffffffffe002c7fffe00000000000c10800af7fe0fffffd6bce74631a94b3001efffdf29421079cfdf0b37ff099f41f39c631f264845affffa000000021500000015f60ffbffef7ffffee0024425bdf003e0cef9d210e2e7442599013fbe5c18c52875ad52ab1e43bef724d6c0000c6539d62ac0000c1c000209000100167666d87e657396b98a5107ab581cb3c5f856affff2a53c35aa04887ffffdeffffee7eff598267845f37be10842525f616e84daf8c20de35ad94a52f966701d204210842107bded0d66c01174a5274d6d6b5aea4ac67a0e9103e5b90853e1fd96ccbc25bfd47fa30800707bd9029c840007c0308bf5c000880100b7fffa7ff804dd279493f49c17c00eb58384a2cb63f7e7efb00bf669fe0fcc4dff7c03db68a267c1d84eb9ef6022af6f803f3e451fa2422fab0717df01fd60544f010e020fa8538bf2e83300000000fd0330044012d185d883f60c30800004f91ea74ce6855e2187e1f2640c3b2e683338702fa0000290000ff82013dfffefcfe014fae08240ec1fefb492d823083228d22d9c631bfffc7a0009e13f7a54049a1841d54341fac418c382e87485065fee62d494041ae (by decide +kernel)
theorem h16_124 : Good 19 10 P 9 16 t16_124 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(296,0x7b9ac5a909398a418820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(0x7b8e430ca248500,0x73dac5a82020c4731528)] 2 b16_124_0)
abbrev t16_125 : Nat := 0x11980811f07c0c20fc083f0a09c2827060e007c0c99032640c5e00178005e001838060e0
abbrev c16_125 := certify 10 P 9 16 t16_125 hosts17
def b16_125_0 := c16_125 17 0x360d7686d747a1fb835f63c647f1f0ee0457c0854020d400f4045f180447c4fa0b8e008100237000d 0x13980174a317533c639cd27cbb602116b63174a10841eda5680c5bdd8c318f9a52d6ba10b93a1b020ca4229e63471a4ebf63d8ca37948bb0709cd6e1ae2fbdfdb640fd42dd8124e1c161564dfc651aca45f8d201cd6e1ae32cfdee8351029b3fa9d145a157ce37da47be918e1ffcc00ecfffdfdc2014e2ae7dbf173e18c0f439634b04b0 (by decide +kernel)
theorem h16_125 : Good 19 10 P 9 16 t16_125 := growS level17 (certifyS [(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(257,0x7b9ac5a921398a418900),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(329,0x7b9ac5a548398a418820),(197,0x7b9ac5a928394c418820),(423,0x7b8ec5a928698a418820),(0x1ac59d464950418440,0x7b98d398a45a92808062)] 2 b16_125_0)
abbrev t16_126 : Nat := 0x1984011f07c0c20fc083f0a09c2827060e007c0c9902264085e00178005e0018380e080
abbrev c16_126 := certify 10 P 9 16 t16_126 hosts17
def b16_126_0 := c16_126 24 0x7f706dad8512187f1f62f83c3de02c798f5e21e0081a09ae0273007bc00890218602e3801bc20610081402e720824db269e2175b84400c50035 0x37a1035cadf01da7a8420475b85ae29e0f5ab44193acc0abb9ed720477d905b64a4e445d10c63be0bffd7f8217c1c844f11bdb18cff61e17c828c5df82affca0197ff2c2267828a4d81fb07ffb145f3a04d657201c3b0d46ff21eb99c9a19389e80c0013623a0003fbf10440e5ffee0007bb9f01570896029834fec4dad9fb60a302a80028f13fcb46121c3e09be26c4401ca87182b1 (by decide +kernel)
theorem h16_126 : Good 19 10 P 9 16 t16_126 := growS level17 (certifyS [(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(197,0x7b9ac5a928394c418820),(257,0x7b9ac5a921398a418900),(329,0x7b9ac5a548398a418820),(395,0x7b9ab62928398a418820),(423,0x7b8ec5a928698a418820)] 2 b16_126_0)
abbrev t16_127 : Nat := 0x10488801d07c0c20fc083f020fc083f0a0dc07c0c1f03278045f0217c085f022837060e0
abbrev c16_127 := certify 10 P 9 16 t16_127 hosts17
def b16_127_0 := c16_127 45 0x117d0c73030dc00f70b0983c270889c0236051d81276043906c1408b5460d5838360b8c79bac82a93bac20c3678031d02e600f5803d39c1064e8061d80a77e9b28e01c38114e02c38814e96b18ba5c3801819062161889034740c3980e340b8d064c600770c2b54085d0d09b5fb843cd27ac 0x166440ac5a55210a0f91f22da800102925ef7b8bf705b8014fe8100a3dffff200045500fdc00000530000c2b000012800004f5ff1b28364550bc5f02dd48b35a0f066077c2f8c5adfa68250617bdd057ec13c0c103b4e89a00537e13022baa005a0008f57b74be98aa2ff8000ec9e258c84201e04907be00f843fffbfc1e10a2f7f783f51c55fd7c6a3befb17d477f687f428bfd07400684bdc40f73f41440024279476be01b22ae00001ec8051fafbea0b78417c1ef747c10df10415e9c4f09c1db206018c300001383c004f44202319016a0007e2af6ddfa778187fffffba001230900020a80029fffe0000025a67fa3fa009f8000ed02cc550467947001dab2 (by decide +kernel)
theorem h16_127 : Good 19 10 P 9 16 t16_127 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(257,0x7b9ac5a921398a418900),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820)] 3 b16_127_0)
abbrev t16_128 : Nat := 0x1994011f07c0c20fc083f0a0982826060e007c0c9902264085e0017800d80018380e080
abbrev c16_128 := certify 10 P 9 16 t16_128 hosts17
def b16_128_0 := c16_128 13 0xfee0e456d0d208d3bc05a001a287eec978870726c3c13180842061012040205 0x38d2b06e573a16fdf319011ae42d2b8f07a5abafd51d1ee1dcd3dfe637d00c61076113c46f6c637bc0b17dd13fe07e80e209ff9bc00ec29f1345a9cc258f50f09c5d38319a308060f43f29aff0e057f4e0bf47c22863062034a83982b2 (by decide +kernel)
theorem h16_128 : Good 19 10 P 9 16 t16_128 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(257,0x7b9ac5a921398a418900),(395,0x7b9ab62928398a418820),(423,0x7b8ec5a928698a418820),(0x1ee520c428d21,0x73dac5a02a3906628920),(0x1ac59d464950418440,0x7b98d398a45a92808062)] 1 b16_128_0)
abbrev t16_129 : Nat := 0x11b80811f07c0c20fc083f0a01c2807060e02640c99032640c5e00178005e001838060e0
abbrev c16_129 := certify 10 P 9 16 t16_129 hosts17
def b16_129_0 := c16_129 43 0x14844ae9b32fdd1853b587ee0cbfea92521aabe6d78bdd17dd9917f8f614ed49c1f98c8fe4db9d0f663e1dc08af00c29001b900aa007b0b8d428209d802366c0b82004045f080c408310123460111f13d93e326ecd13f306fcd0031005346d00c08615e72a0214018d06275081d 0xa7c3ef83be168c5f083dc896e4fa01ef8f7636b5b29446cae45d2000107a2107bdef6e2acb08b3401be157bdf874208b785144bd39c9dee478bd8aab5fcbffffffff80000000e02dee8631cc5f7b9be87bdef40b766bdce74a4e9483def7ceabfb26bfffeb64def25294a558c0044ed6b5d085a528b5d4e443470639ad2979d44072d79ce8000ec0217483e735fe8457ec1be301c30b30709cd6e1ae2f9efdbc44f942de8090ef21b0ae6edee7f6d02bc00411043e08bfcbff60a740118541017df4f7e30b87018e4b23231e3f9dce5b9c5903ff8401e835b47b87ffd402600427802b9a99389e0108c80d9145fbdcc5a184f67f53a28b42aced61ef047f8be3f042178feedff87e00010a7f700120009b008f7e7600a714c56f252748c67fff7edf00a68000ca6ff146fe3edc87a0e04211431f8c60e5eb9d8c9d1840b4392f1298b0 (by decide +kernel)
theorem h16_129 : Good 19 10 P 9 16 t16_129 := growS level17 (certifyS [(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(257,0x7b9ac5a921398a418900),(32,0x7b9ac5a928398a418801),(329,0x7b9ac5a548398a418820),(395,0x7b9ab62928398a418820)] 2 b16_129_0)
abbrev t16_130 : Nat := 0x11d80801f07c0c20fc083f0a09c28270a09c07c0c98032600c5f0017c005f001838060e0
abbrev c16_130 := certify 10 P 9 16 t16_130 hosts17
def b16_130_0 := c16_130 54 0x149bd12520df4891ee9a8edda021fc065b520c120a41a4011257ba149bd093fb05fc2df185d23b28b96210dc1a0339e78ed58523d8fd1fe69a73c76ca83408948ff5b451e662b742e36d485c6d3d0b8d7f27c7fcf03c6d8f29e04a611618462f9b9c0c0e23218e48222ec7a000a304082b0e584e01c7d0fc30041e11588c50631038c42791430c52531a09ad0471031c4008d288c42235 0x15ffff1ce8841f1c40000005ab9c4c38849464420cebaa556e40e95ef77c5d79d12cc31ac5a1be8fe80002731857c084b707bff05fa310bbe2109ceabffffffffffffc0004200015bf201ff23b7c06d7107c94ac40ffd2d100000fff6efe5e58a020acf59e73231ac864fd5e5be007c6618c9ce77ba18d660c84e86db0009e473a4df167bcd0d4a27ffd0dc41cdc8adf7c1f9fbffff8000788d02bd82e9583e52847e5679aa556a507a3f09080e279deec6357b4034036fbb0d6f8108a842d7a02117adb374a10841ed7589936ffc221140317a7aef95ff60612929495a5323ead6ad8020f6b63165210841ef856e1779b6314a66b399ce231ad729f00fff5ad837c278652acd98129ce6d7c29082b134aacd67f31319283ced6c632b5acc486c083315967474ba3bbaf0703423c7e0b3f20016c7f5e184802f029080830a2577fd87ee53dff8c427e04ab1141ff0bffefebe1b8c1404c0138061e80ecf20c0417c000009b004f7fbb26be513c49595b0eda5d4ffa804fcec845500a2aff4beeecbfd8be12501186c310c6b8022c18581648000ed40314d000014ef28ae7c3af8beaea007ce1146a0007c9e805700dfe58a2d0c630067bc8dd13d000014800101583be0df6ec6c61dff7801ac4722c060bcab1 (by decide +kernel)
theorem h16_130 : Good 19 10 P 9 16 t16_130 := growS level17 (certifyS [(329,0x7b9ac5a548398a418820),(296,0x7b9ac5a909398a418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(197,0x7b9ac5a928394c418820),(32,0x7b9ac5a928398a418801),(395,0x7b9ab62928398a418820),(423,0x7b8ec5a928698a418820),(0x7b9ac59d4448d02304a0,0x73d8d390625840a4a0c5)] 2 b16_130_0)
abbrev t16_131 : Nat := 0x10460800707c0c20fc083f020fc083f0a0e407c0c1f0307c0c9e032780c5f00183e060f8
abbrev c16_131 := certify 10 P 9 16 t16_131 hosts17
def b16_131_0 := c16_131 22 0x3058540635009dc2097002d01634049d401b51991462c70415a0e0c83634e70418aa03a74b596066341b8180e4d03a301e040591 0x7000000000288003095c0007b7fff16ffff00000028ffff82900061280000001fffc61df885cfcba15c3fffbfff0057ec3bd6c1c38b341d9cbef1e62ff8000ed1a25df4b5cfc2408bfe00041ef8055083e03fc20a8c203843550047186296be7e347c18c8bdfcd3fa14fa107fc0089a000c138382f7be6fec618a71386f411ab2 (by decide +kernel)
theorem h16_131 : Good 19 10 P 9 16 t16_131 := growS level17 (certifyS [(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(32,0x7b9ac5a928398a418801),(131,0x7b9ac5a928398a320820),(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(0x7b9ac59d464950220460,0x73d8d398a25a92102083)] 3 b16_131_0)
abbrev t16_132 : Nat := 0x13b80811f07c0c20fc28070a01c2807060e02440c91032440c5e00178005e001838060e0
abbrev c16_132 := certify 10 P 9 16 t16_132 hosts17
def b16_132_0 := c16_132 47 0x290894552112baa42258123c6f3a886d6f4f06b1adf03f83f37ee0d5d0f861fdb9c3a1ecf009541035003d401c4840d3221440711fc2c7f832a7fb648046a030aa0428100c46220c409b510234189d022f61801100c40e5100010e20246967c61df1a00626182269181162044014d1b1001a0c33dd0018d 0x3e41f47be0b7b113c857e007c1bdeba41f0a4f084b30000000000900002f7bdfbade1e7800003e4c7fffd9d3be1a2e1e5d1df043f43d6b0104d3011dffed6b4fbe5d8b5ad6ba5294a516ba34962252926b5ab5ae52a6d2306d407ffa4a757cac7e6ce948fc3e77a2cd6b18e832515631907e08f82c8801d00df11c616c5ca51085c17e9472e2fdc62cd6ce6c7cd91546317043f08830d6439d783620be90285df1f02bec2d808ddb18be6f520f83d0062711dd0a31d408b9d027a4d7bfb288e2d9000fa00a71035ff03d17a7070a33146310039383e26f83fbd133af8bfff09fe1be6c87b90f71fdb27ee902cbfd364e6c89fc6a79387701ce409b027800002000451aa6adefb3df17f469e8e1cffc6d28da13409fe75ed89a057caf5a58a6e74001f4027a2e73fd07f154551910c20c7ead7d943da00800926053060118af3850b2 (by decide +kernel)
theorem h16_132 : Good 19 10 P 9 16 t16_132 := growS level17 (certifyS [(362,0x7b9ac52d28398a418820),(329,0x7b9ac5a548398a418820),(230,0x7b9ac5a92831ca418820),(197,0x7b9ac5a928394c418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(257,0x7b9ac5a921398a418900),(32,0x7b9ac5a928398a418801),(0x1ee5a0e430ca250520,0x73dac4040b20c4731549)] 2 b16_132_0)
abbrev t16_133 : Nat := 0x10c84801e07c0c20fc083f020fc28370a0dc07c0c1f03270085f0117c045f0118380a0dc
abbrev c16_133 := certify 10 P 9 16 t16_133 hosts17
def b16_133_0 := c16_133 16 0x290bc8445f432041275103501c36700b85a030018c482e0b88cea79062fb4a88a496e43fdf278014d40475 0xbde1afc6318dfc6739ce8205d98346f314658b171c7e12ded6b80011002016ffff6ffee09b5efba8b8c371853fed43a01857000023092000c219043c293a3186cff8dd913c2ce5bfd9f53b38be404176a0e0a7da4b1795ec8b7a422450d4df1845d187e6075a30ffffff80000061065134c879c0b2 (by decide +kernel)
theorem h16_133 : Good 19 10 P 9 16 t16_133 := growS level17 (certifyS [(423,0x7b8ec5a928698a418820),(230,0x7b9ac5a92831ca418820),(131,0x7b9ac5a928398a320820),(98,0x7b9ac5a928398a410c20),(395,0x7b9ab62928398a418820),(362,0x7b9ac52d28398a418820),(296,0x7b9ac5a909398a418820),(0x7b9ac59d464910328440,0x73d8d398835a829400a2),(0x6a5077158458d42784c0,0x9524189a7401cc5a9e6)] 3 b16_133_0)
def hosts16 : List Nat := [t16_0,t16_1,t16_2,t16_3,t16_4,t16_5,t16_6,t16_7,t16_8,t16_9,t16_10,t16_11,t16_12,t16_13,t16_14,t16_15,t16_16,t16_17,t16_18,t16_19,t16_20,t16_21,t16_22,t16_23,t16_24,t16_25,t16_26,t16_27,t16_28,t16_29,t16_30,t16_31,t16_32,t16_33,t16_34,t16_35,t16_36,t16_37,t16_38,t16_39,t16_40,t16_41,t16_42,t16_43,t16_44,t16_45,t16_46,t16_47,t16_48,t16_49,t16_50,t16_51,t16_52,t16_53,t16_54,t16_55,t16_56,t16_57,t16_58,t16_59,t16_60,t16_61,t16_62,t16_63,t16_64,t16_65,t16_66,t16_67,t16_68,t16_69,t16_70,t16_71,t16_72,t16_73,t16_74,t16_75,t16_76,t16_77,t16_78,t16_79,t16_80,t16_81,t16_82,t16_83,t16_84,t16_85,t16_86,t16_87,t16_88,t16_89,t16_90,t16_91,t16_92,t16_93,t16_94,t16_95,t16_96,t16_97,t16_98,t16_99,t16_100,t16_101,t16_102,t16_103,t16_104,t16_105,t16_106,t16_107,t16_108,t16_109,t16_110,t16_111,t16_112,t16_113,t16_114,t16_115,t16_116,t16_117,t16_118,t16_119,t16_120,t16_121,t16_122,t16_123,t16_124,t16_125,t16_126,t16_127,t16_128,t16_129,t16_130,t16_131,t16_132,t16_133]
theorem level16 : ∀ h∈hosts16, Good 19 10 P 9 16 h := by
  intro h hh
  simp only [hosts16,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h16_28
  · exact h16_29
  · exact h16_30
  · exact h16_31
  · exact h16_32
  · exact h16_33
  · exact h16_34
  · exact h16_35
  · exact h16_36
  · exact h16_37
  · exact h16_38
  · exact h16_39
  · exact h16_40
  · exact h16_41
  · exact h16_42
  · exact h16_43
  · exact h16_44
  · exact h16_45
  · exact h16_46
  · exact h16_47
  · exact h16_48
  · exact h16_49
  · exact h16_50
  · exact h16_51
  · exact h16_52
  · exact h16_53
  · exact h16_54
  · exact h16_55
  · exact h16_56
  · exact h16_57
  · exact h16_58
  · exact h16_59
  · exact h16_60
  · exact h16_61
  · exact h16_62
  · exact h16_63
  · exact h16_64
  · exact h16_65
  · exact h16_66
  · exact h16_67
  · exact h16_68
  · exact h16_69
  · exact h16_70
  · exact h16_71
  · exact h16_72
  · exact h16_73
  · exact h16_74
  · exact h16_75
  · exact h16_76
  · exact h16_77
  · exact h16_78
  · exact h16_79
  · exact h16_80
  · exact h16_81
  · exact h16_82
  · exact h16_83
  · exact h16_84
  · exact h16_85
  · exact h16_86
  · exact h16_87
  · exact h16_88
  · exact h16_89
  · exact h16_90
  · exact h16_91
  · exact h16_92
  · exact h16_93
  · exact h16_94
  · exact h16_95
  · exact h16_96
  · exact h16_97
  · exact h16_98
  · exact h16_99
  · exact h16_100
  · exact h16_101
  · exact h16_102
  · exact h16_103
  · exact h16_104
  · exact h16_105
  · exact h16_106
  · exact h16_107
  · exact h16_108
  · exact h16_109
  · exact h16_110
  · exact h16_111
  · exact h16_112
  · exact h16_113
  · exact h16_114
  · exact h16_115
  · exact h16_116
  · exact h16_117
  · exact h16_118
  · exact h16_119
  · exact h16_120
  · exact h16_121
  · exact h16_122
  · exact h16_123
  · exact h16_124
  · exact h16_125
  · exact h16_126
  · exact h16_127
  · exact h16_128
  · exact h16_129
  · exact h16_130
  · exact h16_131
  · exact h16_132
  · exact h16_133

abbrev t15_0 : Nat := 0xff0043c00ff003fc00ff003fc20f017c005f0017c005f001f8007e001f8007e00
abbrev c15_0 := certify 10 P 9 15 t15_0 hosts16
def b15_0_0 := c15_0 53 0x1b5a8b8dad8287f00f6b5cd5b5487eda0a796c1e93b4b54c5b54a52da0b636c1f08b4b586c45c512e2857141b8b40cd306694334919a44cd18668a334499a18cd0a668333508ab405d302e9417490ba445d182e8a17448ba185d0a2e8317400c698005c62021f900f4407a103d041e816ec81ba20dd086e8237407fe07c1 0xa0f0000000000000045f1000000000000004197d37bbad977777790ebec844526888888907c000000000a7c00000000005d68000000000019ffff44440000000010bc000000000a7c00000000005d68000000000019f7ece5702aa49ce4e0c00170005c00170002291e713c0021080e0380fff81d01c07ffe0e80e0000f8fff684ea89e34c0e1780042101c0701fff03a0380fffc1d01c0001ffffda1026268cb7705ffc158000420000f80003e0000fbf721ef4114434c400384f000000bc000002f000000bc334f519164fc000000004b0eca86421a6 (by decide +kernel)
theorem h15_0 : Good 19 10 P 9 15 t15_0 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(98,0x39ac5a928398a410c20),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(460,0x31ae5a928398a418820),(0x1a838cc228480,0x390c5a92d18820398a4)] 3 b15_0_0)
abbrev t15_1 : Nat := 0x11f0047c00ff003fc00ff003fc60e007c001f0007c007e001f8007e001f8007e00
abbrev c15_1 := certify 10 P 9 15 t15_1 hosts16
def b15_1_0 := c15_1 43 0x6142f2b662e3daf7c7ad7247767f797b69c8e1b3b0e4d80b206c190a367fd99b53258dad40b6d6b723f707fc03d6d79467d12633c221885853c0ee0035431a918d44c698634631a298d12c6866342b1a0d8d0179801726008be0673101e840f4107a801d104e84274113a0781 0x1800000000000000021f800000000016f8000000000aa0d000000000033fffef1100000000021780000000014f80000000000bafffd000000110e6a07800000000005f2c000000000b2a000005ffffdde3343800000000000000010e00000000000000004380000000000000000890f7800000000000021c380000000000cad0000000002b9bfd75174ab132f93893feb002004bd0076656613c0081f01c07ffc0e80083e0380fffc1d01c0001f106e683eb8a3c8465c2845fe0a8e088430f7fb8f5bde89a0000f80003e1bfde13e827faf4121e11400170005defcb51cd64f0eca86421a6 (by decide +kernel)
theorem h15_1 : Good 19 10 P 9 15 t15_1 := growS level16 (certifyS [(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(461,0x35cc5a928398a418820),(395,0x39ab62928398a418820)] 3 b15_1_0)
abbrev t15_2 : Nat := 0xff03c1c00ff083e020f8083e020f817c005f0017c005f0017c0070001c0007000
abbrev c15_2 := certify 10 P 9 15 t15_2 hosts16
def b15_2_0 := c15_2 35 0x614286b0a141d850a0afe01ed6c2187e1e0def06fb837ee00db0075803ca113508aa406d203a901e4683634171a07a0b4d059682c740f18c369b061b4a841d1186d6f0c36b4807ce30cf6a0620a116409c2801d 0x1a4033c046f0a11110eeeeeef84480f0000000000000045f7ee5c5a2a819d71e154e54e0cf800000008bfc00000045c2156956a26f0000000117f80000008b8451310fc4de000000022f0fbb3bc1137800000008bfc0000004562619721c4bffe012ffff00b46653bcfcc14fff80006bfffffc35ddb68708826fab8602841ffe012d19cc2b311789147c37fffe12b5f2a58441fa5466f9426910372f6789f7e447c0845fb07ed20d13d027fdd0e24faeca86421a6 (by decide +kernel)
theorem h15_2 : Good 19 10 P 9 15 t15_2 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820)] 4 b15_2_0)
abbrev t15_3 : Nat := 0xff0040c00ff003fc00ff003fc20fc17c005f0017c005f0017c005f001f8007e00
abbrev c15_3 := certify 10 P 9 15 t15_3 hosts16
def b15_3_0 := c15_3 18 0x30a13f9fc03be07a0f0c61b4a803d340b5804fc81e220f10878823c408e24075103a841d410ea800d 0x4ffb00004eeeeef604485efdeef00000000045e7f7b2af8b29fcebf0ff8c14b0244d0f5bd35711c4282820047ff0ffe1aeee7420351340701c071118b4fb813e801058008a000b8002e000bd369fd1d4251aeca86421a6 (by decide +kernel)
theorem h15_3 : Good 19 10 P 9 15 t15_3 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(32,0x39ac5a928398a418801),(460,0x31ae5a928398a418820)] 4 b15_3_0)
abbrev t15_4 : Nat := 0xff00c0c00ff003fc00ff083f020fc17c005f0017c005f0017c005f001f0007c00
abbrev c15_4 := certify 10 P 9 15 t15_4 hosts16
def b15_4_0 := c15_4 18 0x30a13f97c0ffe01a0f0c61b4a803d340b5804fe01e240f11078843c408e30075203a881d420ea800d 0x400000000222221f4871fb5ddea9bbbbbccc8bff6e5cd71653f9d7e1ff182960489a1eb7a6ae238850504008ffe1ffc35ddce820682680083e0380e223169f7227d0020900114000c8002e000bd369fd214251aeca86421a6 (by decide +kernel)
theorem h15_4 : Good 19 10 P 9 15 t15_4 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(32,0x39ac5a928398a418801),(296,0x39ac5a909398a418820)] 4 b15_4_0)
abbrev t15_5 : Nat := 0x11f03c1c00ff083e020f8083e060e007c001f0007c005e001780070001c0007000
abbrev c15_5 := certify 10 P 9 15 t15_5 hosts16
def b15_5_0 := c15_5 16 0xfdc1ff00e005a4015160da0f0d0727000540f180fad000a045f042081204063e0881 0x3000000000000000043ff6e5c6a2ac671aee15fffaa5ab614f7ffe8007aeb66172184d214ad3dd11fffc3fc37fdb6a6e482688c8adbeec51ffe800330011960a11e00008c1201fe21e289fba2dea21faf5160e11406b02f28ca8 (by decide +kernel)
theorem h15_5 : Good 19 10 P 9 15 t15_5 := growS level16 (certifyS [(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(131,0x39ac5a928398a320820)] 2 b15_5_0)
abbrev t15_6 : Nat := 0x17f005fc00ff003fc00ff003fc608007c007e001f8007e001f8007e001f8007e00
abbrev c15_6 := certify 10 P 9 15 t15_6 hosts16
def b15_6_0 := c15_6 12 0xfe01fe80c0f86029f024fc017500ba405d102e8417410ba0601 0x1f10000000000000042efedcb98a6d89b3ebc5d3d0051b2c51fe0a80000077889e0000f87f83e0000f80003e0000fe6683d951e510eca86421a6 (by decide +kernel)
theorem h15_6 : Good 19 10 P 9 15 t15_6 := growS level16 (certifyS [(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801)] 3 b15_6_0)
abbrev t15_7 : Nat := 0x2170043c00ff003fc00ff103a020f007c001f0007c005d000f8007c001f0007c00
abbrev c15_7 := certify 10 P 9 15 t15_7 hosts16
def b15_7_0 := c15_7 22 0x3682985b40fe2da0aaf6d05a8b682b05fc0381c78c63461ca30ad184e8c1b410be105d022082d6c12f610ed08d684674090203ff 0x27fffd800f780177204b1e0051de110ce2244ef1ffef1ffff100041aa9ff556cc61d55681aaac01552673c555513fb72e6b9b99e57af07fcece5b604d0dfe1001013c7ffbff8047fffe000022f0000fff0137fff600088a8000460020faf713de5115fffc01c20fe51000f117f000007909bffc0000004df1fff0e0fc2f8b51d164feeca86421a6 (by decide +kernel)
theorem h15_7 : Good 19 10 P 9 15 t15_7 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(0x1cd4a083,0x35cc5a909398a320820),(0x1a9720e2304a0,0x212c5a9ae1040419cc5)] 2 b15_7_0)
abbrev t15_8 : Nat := 0x2330043c00ff003fc00ff1033020f007c001f00174005d000f8003e001f0007c00
abbrev c15_8 := certify 10 P 9 15 t15_8 hosts16
def b15_8_0 := c15_8 17 0x1b4111ada0a596d05a5b682d8dfc0381d5c0cbc62aa30f1087a8c1d460ba0441021f840f422ba03ff 0x3000000000000000043800000000000000010e8000000000000000226000000000000000044bfb72e6c9419e55bf0ffffc0f03ddc5494db426fedf1002013410bc3de412e80a160ee09a1ffc000023f5711f1208f8547207784d4000231ccc32ef313c3353519524feeca86421a6 (by decide +kernel)
theorem h15_8 : Good 19 10 P 9 15 t15_8 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(164,0x39ac5a9283988518820),(98,0x39ac5a928398a410c20),(32,0x39ac5a928398a418801),(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(0x7352828c82,0x35cc5a9093986229020),(0x6a5c8384c0,0x212c5a9ae080a4188e6),(0x1c9394c418440,0x25ac5a9c8290e608062)] 2 b15_8_0)
abbrev t15_9 : Nat := 0x20fb13c1000ff083ec20fb083ec20fb17c005f0017c005f0017c00300017c005f00
abbrev c15_9 := certify 10 P 9 15 t15_9 hosts16
def b15_9_0 := c15_9 14 0x2f827fc03410f901d5078603d30157902b600da206d0836821b408da8011 0x37745800008888b88a243f9f72815126cee071a0f3e217ba16da7a8829fc2054bfb1348c9afd7c04f12ed853fffb3a7a84d8000420000f80003e0000fd668856d4651aeca86421a6 (by decide +kernel)
theorem h15_9 : Good 19 10 P 9 15 t15_9 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(97,0x39ac5a928398a408860),(32,0x39ac5a928398a418801)] 4 b15_9_0)
abbrev t15_10 : Nat := 0x20fd10c0800ff003fc00ff083f420fd17c005f0017c005f0017c005f000f0005f00
abbrev c15_10 := certify 10 P 9 15 t15_10 hosts16
def b15_10_0 := c15_10 15 0x7f00ef816406d1036841b5071680b7205a882d4216a029f803a821d408ea8009 0x40bbc43fffffff03cecb7fec0724bc28d3c58002e000bb83cda5666298785d15f58510008420380e1ffbb40623ffff707f189e8000460000f9268856d4e51aeca86421a6 (by decide +kernel)
theorem h15_10 : Good 19 10 P 9 15 t15_10 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(64,0x39ac5a928398a418022)] 3 b15_10_0)
abbrev t15_11 : Nat := 0xff01c1c00ff003fc20f8083e020f817c005f0017c005f0017c0078001e0007800
abbrev c15_11 := certify 10 P 9 15 t15_11 hosts16
def b15_11_0 := c15_11 41 0xacfc00c285106d6c21b0a1435fc03be0fac98fd97a67c53ef2f2d83df6696b00247d9e1445ae8a7956a30a6f601bde844d01cda0b4d03c701e120f08878461b4d830dade80729039441cb806d6036a81b680bb205d822e9817488ba245d062083e7c09c2801d 0x38bd77c000020444391788d4c6ee5553fe67516cd0cd335bbc10f5543807e8777844444156890babd554ccccd55542a5ffffdde65bbc00089e0000000000032bf4000000000000ee9d035fffcd22200043f000000000000cf7c8000000000001e5901000032dde00040f00000000000197e9000000000001ce3b7f27148b3c95ff0bfffe01de827b7f63f14a429f1376ed108fbbed0a10c4d00007c0041f01fd5bf01020d38007c21143407aa3804f00032000b82838a20a09e0020f80ffffbbffc4501e04ffe83f0240001f00004201fee03f0147021ed1f10d027fdd0e24faeca86421a6 (by decide +kernel)
theorem h15_11 : Good 19 10 P 9 15 t15_11 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820)] 4 b15_11_0)
abbrev t15_12 : Nat := 0x20fc10c0c00ff003fc00ff083f020fc17c005f0017c005f0017c005f000f0003c00
abbrev c15_12 := certify 10 P 9 15 t15_12 hosts16
def b15_12_0 := c15_12 22 0x2f81f8509fcc284fc7f00d078630da5401e380f4d02d6013f40b3903c441e210f10238901e440f21079203a881d420ea800d 0x21debffdde222221208de023f7e88778222221248599f175206150ba42b8bfc60a581226f677d84041a37bba8e228850504008ffe1ffc35e00023ddce7506a2680e03888c5a7dc89f3c082c04450005c0017fffbfe1a8002e000bd369fd214251aeca86421a6 (by decide +kernel)
theorem h15_12 : Good 19 10 P 9 15 t15_12 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(457,0x25ac5a9c8398a418820),(296,0x39ac5a909398a418820)] 4 b15_12_0)
abbrev t15_13 : Nat := 0xff0041c00ff003fc00ff003fc20f817c005f0017c005f0017c007e001f8007e00
abbrev c15_13 := certify 10 P 9 15 t15_13 hosts16
def b15_13_0 := c15_13 46 0x360f7d9b41690daa50e53cab52a58af153f904fe01cfbcbca9abb054e910ea915d9614286af83fb5b086c285105330ef27cb2593d25a0567e005c386d1c278e14226a0b1d03c621e108f08278461b4d830dade00bb8138441ca10e50472a81b520da886d30368c17450ba245d0c2e8517418ba801d 0x5a00000000005fe00000000015fffebd00cb778000fa58000000000185a0000000002ceed777b2ccf77aaaa16e3bbbdde65bbc0008777000000000019da00000000057e000000000017c7377a1def19958020d0780000011110fd5a2fd0000266666aaa9ee801bdde00000021c87c052110a3333299d42870000000000195a00000000057004280000000000f3b7153c47771813f185000009c008402f99aafaa9092eefc72bf98a7bb6d0e1104d0010420380feadf8061069c003e108ad7cda3f107ffffb80009a8a898684450005c001705071521613c0701fff03bfffc40044501c07ffe0e80e0000fd2683d951e51aeca86421a6 (by decide +kernel)
theorem h15_13 : Good 19 10 P 9 15 t15_13 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(460,0x31ae5a928398a418820),(395,0x39ab62928398a418820)] 4 b15_13_0)
abbrev t15_14 : Nat := 0xff003fc00ff003fc00ff003fc00ff1fc007f001fc007f001fc007f001fc007f00
abbrev c15_14 := certify 10 P 9 15 t15_14 hosts16
def b15_14_0 := c15_14 240 0xb94f0d5ca779aded3f56f69c6b781bb5bc0d0adb9fd56dcfb690a9b74854cea3b71951db8968e429f472142a383d751c1e8689746f44ba2aa236aa511b51e88a7674453a6a1c355d0e1a7a86da15436cfda19013d0c806a793c8d3c9e399e28b1cf1455a786f853c37b59db55d4edaab676a2333b510c9d821b4ec10a6716d7f38b6b29c4e8f4e2744670a07738502e9bb4c94dda616ba827f5d414caffa9d57fd51ec1b7c760dbf0b09463584a34ec284cf614274b40895da044e2d1efa968f7e1b4a25bda51312d2bcb1695e65b5d5e7daeaf72d7f1656bf8bfb60929db04982d9beb76cdf68b67c7e5b3e426da8bbf6d45eca276b6513b5e68f42cf47a174a44408522207691a9e748d500a4774a523ba8679a2f73cd188b6b6285b5b0a2daa55f6d5287b682e65b41692d83e476c1efbb4b5945a5ac02c29e6f614f0fa47db2523ecf2da8be26d45ed367c871b3e428d9beda6cdf693609329b04984d7f1886bf8c035d5f09aeaf74d2bcd4695e6634a2649a51314d1efcc68f7e234089e9a044e4c284f261427530946c184a350c1b7ea60dbf12ffaa617fd520ba82a25d414d247753123ba8891aa0a48d50124441112220788f42f247a1752276bf113b5e879a31a3cd1893e073f01df41cfa077c873e41dec1cf6077a873d41de61cf30777073b81dda1ced0775873ac1dce1ce7075f07378397c0ede075e87374397a0edd075d8736c39760edb075b8735c396e0ed707578727c399e1caf074f83b3c1dc03cd01e640f31079843cc11e580f2a079483ca21e508f26079283c921e488f23079143c891e430f21479063ce00f6807b203d881ec20f6087ac03d501ea40f5107a843d301e940f4907a443d181e8a0f4487a183d0a1e830f407fffc19fe06c0ff507fa43fd11fe84ff417fa07fd 0x221a1d2b0fffffbbccc221a1ddfffff77993c4343acffffff7799644343bbbce53ffffeef33b8868777ffffffbbccba21a1d67fffff77995c4343bbffffeef32788687779e7ffffdde66710d0eb3fffffbbccae21a1ddfffff77993c4343a561fffff7799844343bbffffeef3278868759fffffeef32c886874aac53ffffeef3388868759fffffdde65710d0eefffffbbcc9e21a1d2b0fffffbbccc221a1ddfffff77993c4343acffffff7799644343acd11fffff7799a44343bbffffeef3278868759fffffeef32c8868768ffffffeef330886876977788866665556687bbac43bffffffe4454c77758877fffffe4454bb7758859fffff222a57bbac43bffff911527ddd621ddef3ffff911536ddd621dffffff91152eddd62167ffffc88a95eeeb10effffe44549f77588599e7ffff222a67bbac42cfffff91152bddd621dffffc88a93eeeb10ef0ffffe4454bf7758877ffff222a4fbbac4257ffffc88a966eeb10cdde43ffff911539ddd621dfffffff222a63bbac43bffffff222a5dbbac42cfffff91152bddd621dffffc88a93eeeb10e7779ffffc88a9b6eeb10aef31110ccccd5554188860977fff777a12c44304bbffffddde855110c12b3fffffbbbd0be221825dfffffff777a19c44304acffffffff777a1c444304b47ffffffff777a1e444304bf2242221fffddde8850e0aeffffffef229870577fffffbc89a1c15de1fffffef22e870577fffffbc89a1c1567ffffff7915c382acd11fffffef233870577fffffbc89a1c1567ffffff7915c382bbfffffffef22f87054ac111fffffef238870577fffffbc89a1c1567ffffff7915c382bbfffffffef22f870559ffffffffef234870559a2111fffffef23c870577fffffbc89a1c1567ffffff7915c382bbfffffffef22f870559ffffffffef234870568fffffffffef23887057b31fd60203e1e96387100100bf777f806a2002017eeffef0d4400402fddddfe21e8800805fbbffbc35100100bff77ff787a2002017eeeeeff2114400402fddffde1a8800805ffbbffbc3d100100bfff77ff788a2002017eeeeee0f31378003a1e22017f000777787786bc001d0f1100bf8003bfbbc3bc3de000e8788805fc001dffdde1de22f000743c4402fe000efffeef0ef137f82b8041d0f1100bff82b8041ddddaffdafc5301c0701c0701ffe03a0380e0380fff41d01c0701fff03a0380fffc1d01c0001f110fbaffb13c0701c0701c07ff80e80e0380e03ffd0740701c07ffc0e80e03fff0740700007c53420ca8f28999999ef11440f99999800430000000011c00000000470000000011c00000000470000000011c00000000470eca86421a6 (by decide +kernel)
def b15_14_1 := c15_14 240 0xb982595cc12dae53c5d729e32b7b5075bda84ade07156f038eb6e7ff5b7400a42a7052153868edc6f476e38a390aa51c85568e0f674707b4a25d1e512e8f688dab3446d5aa229dc5114ee6870d614386b1a1b687d0db44286405943202d9e4f25cf2793278a2d13c51699e1be3cf0df2276d57f3b6ac09da88f4ed447e7608773b043c9c5b624e2db16713a47389d249c28204e141066ed32f3769989c61c84e30e5276ef173b778f9e2f1a4f178e279562f3cab1b9e625c4f312f28726f9439380a23d12d11e8a6898e1144c70ca27054d1382b68e5c41472e24a3bd81d1dec1e8f29494794a8a430d652186c290f69b487b51a4641852320d2b7ce9f5be753ae66fc57337f2ba35b75d1adfae9a3e574d202bf03e75f81f7afe76b57f3b6abfd0ef5fe87bb05abfd82d60ec19e4160cf24b08e01d84701ecf3bc9679de8b3f563d9fab2ed008d168046cb468b85a345d2d1d62368eb15b49bfa5a4dfe2d70ad76b856fb5cf865ae7c42d7d7df6bebf3b6694c5b34a72dad8c56d6c5eb6a960db54af6da0bbd6d05dab60f9adb07cc6d2d675696b36b0a7a4d853d1691f6ed48fb72b4b48d5a5aa1ad83a2b6c1e81b681df5b414aadaa1436d520db6b5215b5aebac29a53614e95a47cab523eb0a71870638c3901dbbbf0edde2c78bc4e3c5e341e55850f2ac5c7989563cc4b821c9b790e4df088f430447a2522637d9131c2089c13844e0a923970991cb8808ef5ec477b0323ca4b91e529090c33e4861ac243da0121ed3491904648c8302df3a116f9d3cb99bd65ccdf82e8d671746b6cba68de5d347c2fc0f317e07ccbf9d925fced62ff43517fa1dcc16ae460b57f3067899833c80c237ec611c0333ceeb99e7790cfd57467eac734022d9a011a0d1a2c668d1703475821a3ac44d26fce6937f435c2af1ae15acd73dfe6b9f0c35f5f11afafbcd9a5166cd29835bc4d5ade236d1893f68c492b3eefb59f77a6cf2227679106b3bbb959ddd96c1515d60a8a1afe102d7f07e2beea455f7515afadc0d7d6dd2ba1c155d0dfdae6093d73046a 0x3c0477ffffff104fe023bc3ffffff882ff011dffffffc413f80895fffffff1059e022ccce43ffffff883bf011dffffffff882ef01167ffffffc415f808effffffe209fc04599e7ffffff1067e022cfffffff882bf011dffffffc413f808ef0ffffffe20bfc0477ffffff104fe02257ffffffc4167808eef10ffffffe20dfc0459fffffff1057e023bffffff8827f011de1ffffffc417f808effffffe209fc044afffffff882cf0112ac4ffffffe20d3c0477ffffff104fe02257ffffffc4167808b3ffffffff1061e023d999a8882222135085ba833bfffffffe458c7750677ffffffe458bb750659ffffff22c57ba833bfffff91627dd419ddef3fffff91636dd419dfffffff9162edd41967fffffc8b15eea0cefffffe4589f7506599e7fffff22c67ba832cffffff9162bdd419dfffffc8b13eea0cef0fffffe458bf750677fffff22c4fba83257fffffc8b166ea0cb33390fffffe458ef750677ffffffe458bb750659ffffff22c57ba833bfffff91627dd4196679fffffc8b19eea0cb3fffffe458af750677fffff22c4fba833bc3fffff9162fdd419dfffffc8b13eea0c95ffffff22c59ba833bbc43fffff91637dd41967fffffc8b15eea0cefffffe4589f75067787fffff22c5fba833bfffff91627dd4192bfffffe458b375064ab13fffff91634dd419dfffffc8b13eea0c95ffffff22c59ba832cfffffffc8b186ea0caccde554ddddde6641870577fffff7912c382bbffffffde4550e0ab3fffffffbc8be1c15dfffffffff7919c382acffffffffff791c4382b47ffffffffff791e4382a48880002f7776f1206eeeeee1ceffff911111231ddddddc39dfff91111122eddddddc3967fc88888915eeeeeee1cefe44444489f7777770e6f779fc8888891aeeeeeee1ceffffffc8888891d6eeeeee1cfe10ffffcd54dde241ddd621dfffffff222a63bbac43bffffff222a5dbbac42cfffff91152bddd621dffffc88a93eeeb10eef79ffffc88a9b6eeb10effffffc88a976eeb10b3ffffe4454af7758877ffff222a4fbbac42ccf3ffff911533ddd62167ffffc88a95eeeb10effffe44549f775887787ffff222a5fbbac43bffff911527ddd6212bffffe4454b3775885999c87ffff222a77bbac43bffffff222a5dbbac42cfffff91152bddd621dffffc88a93eeeb10b33cffffe4454cf7758859fffff222a57bbac43bffff911527ddd621de1ffffc88a97eeeb10effffe44549f775884afffff91152cddd621dde21ffffc88a9beeeb10b3ffffe4454af7758877ffff222a4fbbac43bc3ffff91152fddd621dffffc88a93eeeb1095fffff222a59bbac425589ffffc88a9a6eeb10effffe44549f775884afffff91152cddd62167fffffe4454c3775885666f2aa66666aaaa0c4343bbfffffffbbccc621a1ddffffffeef32e8868759fffffdde65710d0eefffffbbcc9e21a1d66f79fffff7799bc4343bbffffffdde65d10d0eb3fffffbbccae21a1ddfffff77993c4343bbcf3ffffeef3338868759fffffdde65710d0e9dfbae9c87654210345 (by decide +kernel)
def b15_14_2 := c15_14 240 0xd83e6c696b3c34b59d9853d2cc29e9448fb78247dbb923d44491f2ac6148e430a6949a59354d2d2346c18d0360e8a9b3fde4da077c6d4c5c36a8509b597f4dad48436cfd19b67e94dba5ca6dd2e73736559b9b2b4e073fa7039ff3ad0f99d687d50bb3aa85d9d75b40bdada05f5fc036d860436c30136b62f1b5b144daa57a6d52b03682ed1b41734d83e626c1f2434b59b1a5aca4c29e8a614f38247db9123ed94d2d50e696b00360f411b07becda0a566d05a436a9071b54a1cdad75e6d6c2830a74b1853c3c91f58648fb3c2276bf513b5fe8f42f347a17aa44411522208e91aa0b48d506a47753523ba9e79a31b3cd18eaea0a8d75054abfea995ff54db06dfad836fdac251b16128d9b0a13cd8509ead0227b68113eb47bf35a3df9ed289936944cab4af355a579aed757c36babe2b5fc625afe316d824cb6c1266b66fb6db37dbad9f21d6cf90fb6a2f8db517cabe9d6c5f4eb72e4d5d9726af0b768245bb4132db39796d9cc0b69b1c5b4d8f33b55399daaa08df5c646fae42223741111ba486c07e4360402189ae10c4d7485f37642f9bc1e157b8f0abe076889c3b444f1d7bb58ebddb075bb943addcb1c48298e241507086e03843711c14e78e0a7406eb98e375cc81ba1930dd0c9c6dec8636f6441c61ca8e30e5876ef203b77911e2f1c8f178e87956383cab1d1e625e8f312f8872702439382223d15111e8ac898e1a44c70e22705711382bc8e5c4a472e2623bd8411dec248f29524794aa2430d892186c890f6a4487b5324641a92320d8b7cea85be7552e66fe97337f8ba35c05d1ae12e9a40974d208bf03f05f81f92fe76d97f3b70bfd0f85fe87d305ac2182d614c19e4a60cf26308e041847024cf3bd2679dea33f56619fab34d008da68046e3468ba9a345d8d1d62c68eb17349bfc9a4dfe8d70ae06b857135cf889ae7c48d7d7e86bebf536694e9b34a78d6f13f6b78a0b462525a31296cfbbf767ddfcb3c88c59e4466ceeeef677778b05459d82a2d2bf84155fc20bafba93d7dd4a2beb70d5f5b87ae8707d743842 0x3bffffffffff133f0595ffffffffffe271e0b67fffffffffffc4f3c1747ffffffffffff8a06eeeeeef20efffff9111111139ddddddde41dffff9111111136ddddddde4167ffc888888899eeeeeeef20effe44444444bf7777777904af911111112cddddddde416644444444a3777777790400000034888881820e904f7fffff9712e904f7ffffffcb8ab4826cffffffff2e2fd209efffffffffcb8cf482657fffffffff971c6904d9fffffffffff2e3cd2098508888880000007a1788888877777777940f035333bbbc44444434a0c4343bbffffbbcc9621a1ddfffffeef32a8868759ffffffdde65f10d0eeffffffffbbccce21a1d67ffffffffbbcce221a1da3fffffffffbbccf221a1d244400015377334d03777768c77ffffc8888998eeeeed18effffc88889976eeeed18b3ffe44444caf777768c77ff2222264fbbbbb4637bbcffe44444cd7777768c77ffffffe44444ceb777768c7fc21ffff778887a687a423bffffffffe5cc748477fffffffe5cbb48459fffffff2e57a423bffffff9727d211bdde7ffffff2e6ba42383fffffffffe5ce748477ffffffffcb98e908effffffffcb976908b3ffffffe5caf48477ffffff2e4fa422cdef3ffffff9737d211dffffffff972ed21167ffffffcb95e908effffffe5c9f484779e7ffffff2e67a422cfffffff972bd211dffffffcb93e9089587ffffff2e61a423bffffff9727d21167ffffffe5cb348476eef29ffffffc39ef808efffffffff8831f011dffffffff882ef01167ffffffc415f808effffffe209fc046f779ffffffc41af808e0ffffffffff8839f011dfffffffff1063e023bffffffff105de022cfffffff882bf011dffffffc413f808b37bcffffffe20dfc0477fffffffe20bbc0459fffffff1057e023bffffff8827f011de79ffffffc419f808b3ffffffe20afc0477ffffff104fe022561ffffffc4187808effffffe209fc0459fffffff882cf011eeddde53ffffff9842d211dfffffffff2e63a423bffffffff2e5da422cfffffff972bd211dffffffcb93e908eef79ffffffcb9b6908effffffffcb976908b3ffffffe5caf48477ffffff2e4fa422ccf3ffffff9733d21167ffffffcb95e908effffffe5c9f4847787ffffff2e5fa423bffffff9727d2112bffffffe5cb34845999c87ffffff2e77a423bffffffff2e5da422cfffffff972bd211dffffffcb93e908b33cffffffe5ccf48459fffffff2e57a423bffffff9727d211de1ffffffcb97e908effffffe5c9f4844afffffff972cd211dde21ffffffcb9be908b3ffffffe5caf48477ffffff2e4fa423bc3ffffff972fd211dffffffcb93e90895fffffff2e59a4225589ffffffcb9a6908effffffe5c9f4844afffffff972cd21167fffffffe5cc34846666a21ffffffc39ef808efffffffff8831f011dffffffff882ef01167ffffffc415f808effffffe209fc04777bcffffffe20dbc0477fffffffe20bbc0459fffffff1057e023bffffff8827f0116679ffffffc419f808e7fcbeda96543210845 (by decide +kernel)
def b15_14_3 := c15_14 133 0x1ade27cd6f13668c4a434625019f77eccfbbee67911833c88a19ddddcceeee660a8b330545797f0828bf840c5f75272fba9197d6e18beb7045d0e0f2e870597304b0b982505ca78b2e53c396f6a0cb7b4fe5bc0e22de06f16dcffcb6e7f64854e0242a6e11db8dc8edc664721542390a811c1ecc8e0f5e44ba3c225d1c111b56488daaa4453b82229da10e1ac0870d58436d0f21b68590c80b08640503c9e4b1e4f238f145a078a2c83c37c71e1be18edaafc76d5763b511e1da88d0ec10ec76086e38b6c41c5b600e2748c713a3e3850401c281e0dda65c6ed32636f63e9b7b214dd0c866e864b375cc29bae634e0a72a70539d38436b9c21b7ce2413a7120a53addc59d6ee4cebdd9a75eed53b44499da226cf0abca7855ed42f9b6a17cdd50c4d5e8626b743603aa1b01f5111b8e888dcf46fadea37d7156d3626b69b1b5b672aadb39756ed036b768235c9ab6ae4d5d57d3ac6be9d6b676aa2b3b5534db3f346d9fa236e96e1b74b90dcd9446e6caa381cfa1c0e7f0eb43d475a1f242ece621767516d02e4b6817a6d6c6436b6319b54b0cdaa5846d05e03682ef9b07cdc 0x21c15dffffffffde4630e0aeffffffff79174382acffffffef22b870577fffffde44f0e0ab37bcffffffbc8de1c15dfffffffef22e870559ffffffde4570e0aeffffffbc89e1c15de79ffffff7919c382acffffffef22b870577fffffde44f0e0a9587fffffde4610e0aeffffffbc89e1c1567ffffffbc8b21c15dde729ffffff791dc382bbfffffffde45d0e0ab3ffffffbc8ae1c15dffffff7913c382bbcf3fffffef233870559ffffffde4570e0aeffffffbc89e1c152b0ffffffbc8c21c15dffffff7913c382acfffffff79164382a55629ffffff791c4382acffffffef22b870577fffffde44f0e0a9587fffffde4610e0aeffffffbc89e1c1567ffffffbc8b21c156688ffffffbc8d21c15dffffff7913c382acfffffff79164382b47fffffff79184382ad7777bedcf77708fa25f286e8ffffff41b2cbe50defffffe836517ca1bde1fffffd06cc2f9437bfffffa0d945f286c37fffffa0d96df286c338bfffffa0d9adf286f7fffff41b28be50d86ffffff41b2dbe50d95fffffff41b31be50d956117fffff41b39be50defffffe836517ca1b0dfffffe8365b7ca1b2bffffffe836637ca1b49fffffffe8366b7ca1b48a222fffffe8367b7ca1bdfffffd06ca2f94361bfffffd06cb6f943657ffffffd06cc6f943693fffffffd06cd6f9436cfffffffffd06ce6f9437e8a4450fffffe836857ca1bdffffe8364b7ca1bdffffffd06cb2f94361bffffffd06cc6f943657fffffffd06cd6f943693ffffffffd06ce6f9436cffffffffffd06cf6f94361eeeee9611111ee3ff05efffffff125f05effffffff895782d9ffffffffe25f7fedc8ba97654321046 (by decide +kernel)
theorem h15_14 : Good 19 10 P 9 15 t15_14 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(65,0x39ac5a928398a418440)] 6 (merge (merge b15_14_0 b15_14_1) (merge b15_14_2 b15_14_3)))
abbrev t15_15 : Nat := 0x11f01c1c00ff003fc20f8083e060e007c001f0007c005e001780078001e0007800
abbrev c15_15 := certify 10 P 9 15 t15_15 hosts16
def b15_15_0 := c15_15 27 0x7ee0ff8077c1f8016a0f0d0727000511c2a078e00c221e110d28839408f603eb40028117c40ba0841033980b6c415a0481014f826040a3e209d 0x1123885dcaaa7fd55a1c02aaf911aaac015551b7dbf91a8ab19c6bb85aef10ad0f053214ad3dd11fffc3fc3780033fb6d4d0904d00007c0081f0125d5d5093f800400004d03f73341913c1adbfd83fffe800330011960a11c00008c000108e028430f60ddfb20ec76fd050744fd4a5ba9fa269fbc2dca21802f805fe79028bc450003ff0dc06b02f68ca8 (by decide +kernel)
theorem h15_15 : Good 19 10 P 9 15 t15_15 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(131,0x39ac5a928398a320820),(329,0x39ac5a548398a418820),(395,0x39ab62928398a418820)] 2 b15_15_0)
abbrev t15_16 : Nat := 0x20f813c1c00ff083e020f8083e020f817c005f0017c005f0017c0030000c0003000
abbrev c15_16 := certify 10 P 9 15 t15_16 hosts16
def b15_16_0 := c15_16 39 0xfc3c7c5e0def1f8b8f4dc1bee0dfbac05a10b5089a8c0d421aa1155182a40cd206a901d4f807442a92a215430728800394418203cb49cad4b0130408c283c34169a0b1d055681e3186d6f0c2d3a007d630cf6a062083086783e801d 0xc0953952c33df5635642280183ea6aa5867fc00000045a7e259a604b77165a85d13ffff84bfc4302ddfde1dea22ffff097f88605bc3eacead04de00000002280083f4443a6bb8962e5c5ef623ffff095da00218ffff097ffe809bb09afeffe0c4ee01139142880083eef2616e184d10a5e9de893ffdffe1bef000001116ff5a1c2189a245c3f9823837ffc31d5cc9620fff1519be489a440dcbd9e27fffff0000134449762a8f289d555400049aeca86421a6 (by decide +kernel)
theorem h15_16 : Good 19 10 P 9 15 t15_16 := growS level16 (certifyS [(459,0x2dac72928398a418820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820),(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820)] 4 b15_16_0)
abbrev t15_17 : Nat := 0x20f913c1800ff083e420f9083e420f917c005f0017c005f0017c0030000c0005f00
abbrev c15_17 := certify 10 P 9 15 t15_17 hosts16
def b15_17_0 := c15_17 17 0x1fc03be0de1428630a1418039b41c9a0e2d01ce40e5015b80abd80ea106504328119480da8019 0x54400445c000000010b785f776184444309070c036fda119579a56495198d4efaa50111ffffff86a0d17458051440021087fe6d0a88ffffffc03dfe0064b9626fec29fa0f40001f00007d7d44220024cb6dfd294651aeca86421a6 (by decide +kernel)
theorem h15_17 : Good 19 10 P 9 15 t15_17 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(96,0x39ac5a928398a400823),(459,0x2dac72928398a418820),(362,0x39ac52d28398a418820)] 3 b15_17_0)
abbrev t15_18 : Nat := 0x507c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0307c0c5f02083f060f8
abbrev c15_18 := certify 10 P 9 15 t15_18 hosts16
def b15_18_0 := c15_18 240 0x85d9ce42ecde217cdb10be6b48626ae43134e237d6f11beb5491037c48cea1247421123d44891ea225f03f07e79daa8679bcb8309ade30a470523eda491dd3448d4f924440b123ed9891f6ca48ee96246a7a92220488640524320202383d811c1e9c8e42a247214823971011cb85c90a9ba4854d42430d6121ed3490c346487b44246418123209c910ee048d4532476fa123eb1091f58648fac8a19014d1c1ec28e42a3472e20a42a6ed2186b290f69b48c830b6bc3e1b517b0d9f2126cdf6836694c9aeaf70d73e1a6b856c33cef2923edce91f6d548fb72a47751d23540a91103f676a9930a472184f054c244e860d591217cdbd0c4d6286404f46fadfa383d751c853e90a9b742f9aea189a7d0c807a8df5ad4707a5a390a3521534a91f2af48f956a44301d234b9a91d90f1f07d07efb5cb28ceeee467911335bc4d19daa8c910fdb488811a46a6852353d291dce348ee95a47da051cb85290c341487b41a44408523209291a9e748ee94a47db2523ba8691dd3148d500a46a7bd2320c691905148881da4440a521ed3a90f68b4861ada430d251cb8868e5c3148fb3da47d9e523b9b691a9994887e9a47da1123edc891dd4648eea2246a81123540491906448881f24440f121ed3c90c35c472e2236bb87d9dddcecf2229679de3b5bc4ddae15aad73e176cd297a606b18358a1ac40f6186b083d821ec41d610eb0475803e8c1c430e21471083c831c410f2047918328619428ca106d0632821b408da7061b8189e0c4e8627039381a8e186706234619a188c1a660723c311c1c8e0d468723435181e87186386218698c1c870e4386a183d0a34c50e4287a0c69861c830f423ca09e502f2807b461c218e10a70843a621ca0ce10474c239409d304e58076843d411ea04f5007ee4fc717e387f1c1fce0fd6f85b7c1d 0x2940047fffeb5c0454a002367fffad8013d28008deebfffff5b0034a50011d185787776d88739b4000000000afc00000000279fffffff649ffffff4a43ca2221a222227a8f3bbbbc444443bc1c60262221e222226210b77fffff7777f001e7800000000000000409011110fffff1013da3edddddf0010dff41ffff8070115a000000004fe00000000015f7749a8777789838f05fffffff7915a000000004fe00000000015ca8994a97888739740c30011fbb7ffffcf400cf0c0046cffff3d0027c30011ffffcf3008e1ffffff881a5dede00001e1997e18008ffffe7980472c00000000a313ffff1034a7c000000002793e000077e6590ffffc40d26c22289dc55959c39f00000000029f00000000135fffffffa4710cc416ffed55330aaaabba689955559df774974e2eef00000000033f00000000135ffffffa047f668000001817dffffffa047e0000000013cb0000000002cfb3bbee2aaaaee89f4aaaab5555502f9cf80000000014f8000000009affffffd0238334000000c0beffffffd023f0000000009f10b00000000033956555ba566670b94180000108884801b67788a66666e963890887ffffff59978000000009ad0000000002bce1d8dd9e22421fcffbbc44c3bb7c041c47fffffb812cb0000000014d280000000016d6263665e2220e98fbc000000004d7fffffe811ceecd0000003034bffffff408fc0000000027bd6000000000615644642217c606be0000000026bffffff7c8e7766800000109a5ffffffbe47e0000000013deb00000000030c1199ac555ac8639808885e19147bfbfbbbd0eccbc0000000005568000000013e927666919999a7f40eef1130eeeef10719f10eecf11102d67b133370eeee31c6be0000000026bbda00000000069df200020000002a7b1e62eda5e665152151276000a77ffff62800573b0005257ffd8a00144ec0014bfff627404948888b333ce77873ef0000000002ef00000000135ffffffa047668000001815dffffffa047e0000000013cffffffec24b35866664555cddd4187000977fffbc8009a1c00257fff78e811c38004accfffef2302b8700095fffde3a0470e0012effffbc8009e1c002502bffffbc800c21c0025dcd2ae1ddde6a0e20000001c45ffffffe04368000000013f80000000005700c441c3bc44433d21f778898776698838fffffff021f0377ffffff889bc0d7fffffe811d9a0000002457e06bffffff408fc0000000027a14000000000619fd06751aaaccd1a837788a2aa98ca336f00000000135ffffffa0477b734000000c0d2ffffffd023f0000000009f7500000000018602f31c2a4841696b870fe0000011ffffff807b7fc8000086401bffc045bfe4000043fffe000022f790e3d084900007c0001fc00023eeff5ff611c0041f01f02ffc83b8160000fc472206f08e1c000001ffffff00d6f900000ec837ff807b7c8000077ffc00003d497280c2013c0041f043fca0043e000001adf200001db704800d42dc7fe3fc4f00107fff7f786a0020fdf1dffe1d80083e48379480877c80000779c060035e2ffd001ee801700d6ff9000010c0a09bef7c4f00107ef8efff0ec0041f7ff3cac043d402a01adff2000021bc7beffc4100107e86ffa0008bcbc7beffc4d00107e86ffa0008b2cd128e921440001f00007f00008c18001ae984f00107c07c0b01ffc03b81603fff07407c0002361deca002280003e0000fe000118ab0df927b2980000006e0000001b88888886e03bbbc0100f40017d97530421a6 (by decide +kernel)
def b15_18_1 := c15_18 175 0x2470b4122b8989028c048948823fd6111f1e008ac0d048fb092470b5922b8a49028c648e1b924573b922536490296247fb1323e3e891582e59dddaccf2218679ddb35bc499ae1588d73e066cd28f3681e01b5428cdad4886d7713123e85891c0f048ad362409b812253588ff62047c7ce23d71811582d88a8e304513d61ea26433ceee5ae158ed73e096babd3b669485b37d7ed9f2016d45e3b682965b5483edad7616d787fb6bc41db5aed2daa4276d0530b6a2efdb3e3f2d9beb76cd28cb5d5e7dae7c02d70abf679dd8b6bc7c9b5b0a8daa5126d05a636b62a9b54ad0da8bca6d05d1367c811b37d84d757aa1e7bf28f4ac9c7a898a44fa352289e99151c548f5c5a48109724552e923767c91ee7a91f2b84854dc2390a811c1ebc8df5c04320282189ac90be6e0daf1eb6babddb66fb4db3e42ada0bb36d45edb6a95e5b5b17648fb5a2470de122b9e8902968ced5356cff7ab6a62edb597faceeed367910ab5bc48db5cb36daf1f16d45e0b67c7edb37d72d757a16d6c29b6a9445b41696dad8a16d52afb682e65b5e486dad8ad6d52b5b682e95b5e496dad8a56d52b1b682e7479bc8848080c2450e9123545079efc43d2b24227d19123bac9b5e3f4dad85c6d528d3682d51b5b144daa5606d45e13682e69b3e3f8d9beba6babd136bc971b5b17cdaa57c6d05db36bc8f10bb39e85f36d431357a37d6f523d45a2fb4391826ff8c205046135be3cde416d792136b6291b54ac4da0b9c7ffae176730f32cb4 0x780000000028870000000002df3b76bbc21bb435b4000000000afc000000002781600000000061af0f077de443cd64446dffffff2049e000000000a21c000000000b7ced52eef08938d7c0000000097ffffffc045de000000202afffffff0115a000000004f8600000000017efffe690ffff901020f8000000012fffffff808a27b7800000080d7ffffffc04568000000013cce00000000018f77dcd7d229dd23896000000000596800000000a37fffffc81241737ffffe39996f7a2fffffff8024870000000029960000000002df3a65bbab245c35f000000000155a000000004fffffffe011e178000000805fffffffe011cb0000000028910500000000035dff6bc93ffff20404189ee00000000035b4000000009fffffffc02399bc0000004031fffffff008e580000000145280000000016f7742e87c17be438f0000000000ae580000000145ffffffa0248fb7ffffde4a2068a16ffffff9024f000000000510e0000000005be76cb77562ab66be0000000002ab4000000009fffffffc023c2f000000100bfffffffc023960000000051220a0000000006bffcef07e8887bcc883ffffffe00921c00000000a658000000000b7ce952eef0c53cd7c0000000097ffffffc045de000000202afffffff0115a000000004f8600000000017efffe690ffff901020f8000000012fffffff808a27b7800000080d7ffffffc04568000000013cce00000000018f77ecd7d228ed138f0000000000ae580000000145ffffffa024f555555147331b04ffbbccd433335ca1c6180000000005f2c00000000a2ffffffd0124109a0000006034bffffff4049a400000000a30311112eeeccd2fd07b669a444cbea1379d8000000000612c00000000a2ffffffd01259a000000602cbffffff4049a400000000a233dddedddddf7b87de88897778439c6be0000000026b4000000000aeffc2e335110c78c906fceccaaaadc738e61c000000000b65800000000a7ea00018222120007de000000002699ed00000000035871ccce333ad5239fb00000308888701f7a22a5dde10df1af8000000000aad0000000027c30000000000bfbc22395110f7748f7c00000000144380000000016f9daa5dde11271af8000000012f8000000000abc3c2e735110f78c507d1112eef0c2fcd7c000000004d680000000015f785c66a221ef191efa222ddde09669ada000000004fe00000000015dff85be6a2219699a0df9e195555b1669cf80000000002c8700000000298140002c44423c04ffc000000004d33da0000000006b0e3999c6675ca273e60000061121ee13edffffff2049e000000000a21c000000000b7ced56eeec5170d7c000000004d7fffffe811d9a00000060577fffffe811f8000000004f02c000000000c3c3c1df79110f7911077fffffc812780000000028870000000002df3b54bbbc224e35cef0bbbc4443d22241dffffff2049e000000000a2bb9c000000000d6d15552aaaaf908e7d02dead555536f8f7c0000000002b9600000000517fffffe8093d110eeeed4ab8d60f0bbbc4444ae223ff4444bbbc21ce35f00000000135a00000000057ffe1719a8887bc64836ef555549999a00042d11112eeeee2fe7178f7edcba6543209146 (by decide +kernel)
theorem h15_18 : Good 19 10 P 9 15 t15_18 := growS level16 (certifyS [(423,0x38ec5a928698a418820),(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820)] 5 (merge b15_18_0 b15_18_1))
abbrev t15_19 : Nat := 0x11f00c1c00ff003fc00ff083e060e007c001f0007c005e00178007c001f0007c00
abbrev c15_19 := certify 10 P 9 15 t15_19 hosts16
def b15_19_0 := c15_19 17 0x1fc03fdc1a0d8d0726834b413984694090210e502bd8117c20ba0841002c9a00a7c213a0881 0x9c31ddea99999aaaa891edfcb9abf01247d5c688256aee88e01ffdfe023df020ff0114047fbd3bc4fe7abd3abe26a2a262a111453f82c8304f1f021a1aa0001180003fbc01fcc3d0687f00008a3ebd05478450005c06b02f28ca8 (by decide +kernel)
theorem h15_19 : Good 19 10 P 9 15 t15_19 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(131,0x39ac5a928398a320820),(0x1c96a0e2304a0,0x250c5a9cd1040419cc5)] 2 b15_19_0)
abbrev t15_20 : Nat := 0xff03c0c00ff083f020fc083f020fc17c005f0017c005f0017c005f001c0007000
abbrev c15_20 := certify 10 P 9 15 t15_20 hosts16
def b15_20_0 := c15_20 20 0xfe01df03f0a13f98509f841e18c36950078e03d340b5804fd02cf00f12078821c408e30079203cc01d480ea800d 0x29eddffffcf777709224e8d17777b911113f22f808877bee55f8dcb7153e37f182960489bd9df6101068deeea388a2141410023ff87ff0d780008f7739cc1a09a0020f888c59fdd89e0000fcf020901114000cfffdff0d4000cd369fd294251aeca86421a6 (by decide +kernel)
theorem h15_20 : Good 19 10 P 9 15 t15_20 := growS level16 (certifyS [(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820)] 4 b15_20_0)
abbrev t15_21 : Nat := 0x707c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0307c0c5f00183e060f8
abbrev c15_21 := certify 10 P 9 15 t15_21 hosts16
def b15_21_0 := c15_21 240 0xdaf0f86d45e3b6a2e45b515deda8bc26d45c636a2ba88f5ab047adfa23d7183669105b349c6d9a5196d45e0b6a2e2db515d2dad8a56d6c37b6b5f35b5e3d6daf1496d7889b6bba2c6102b8308192246a8a1e65b192151a090a9724854d4247a92123d4fc91f2b81840a0a42a6e91beb80dad8b848fb6aa47da7d23ebfac291dc61490936b9651b5e3d0daf1466d788836bba21b5b142dad86b6d6be4b6a2b99b51710da8bbe6d791e36bc819b5e2c8ced45d676a7fb3b54d51be9aa8df57746fad69e659d4f32d5691ea2d6d6c5536b61d1b5afa4dad8a46d6c3736b5f3089f2ba44f9ff227d1abffc71beb7e85d8e442ecc321766f1b5e472daf2036d78b08f375b079bc1c3cde4442ece7237d6f11be9a48df57446fad51e5f330f2fa0479966c3ccb51247421123d448ced5403cde5d984d6f123eda491f69c48fafd247db3123ed2c91f5f448ee9624773d923b8a891906048c7bb246406123209c91d0f048ec95247658123b7d091ea9048f965247cc0123eb103e0fbccb2d307e72153769190636d45eab0a470523edce91dd47676a9933b53f19da8b485d9cf4854dba42a3352152de90a9a53ccb5e9e5f47523d47e91ea7548f957a47427d23a1aa91d90f5f03de6f2f9ade26290a8c84854b5242a681231ee291901348c824a47714d23b9ea91dd2b48faf8a47da4d23ed9291dd4348ee98a4773ed23b8b291f67b48faeca47d68d23e63691dcdb48ee1ca47700d23b2f691f6e448eea3246419184f05441ffecd2962093b045d821ec165609ab04b5823a83646031a0cd18066832c6015a0c718036a1e14fb027cc13e509f18479223c511e1887614398a1ca50e4a8719438aa1c3586c2c3316194b0c958632c3156186a0f8183c281f140f4a079501c6837060b8a0da182d2817940baa01cd02da806b419c304e5027a803b70fe383f5be46df136f85b7c1d 0x107f4443783f63ec3ef0000290e000033e000043fee2e1bc7ba400053c00000c7084145dff8fff9120da000018d200029a043fffff3ec5bc7b6800006348000a47d6dccc0003b808fb48000a78000018f0fffff0ff81700f41d200029e0000063bc2eee90f1538ccf7c000057c000250680000de087a21c5ccf20e6a0e900014afffffeee8000039f205de3aaaaa7129f61f486edaac3e4da580000c5a00014ef05bbc6675e0e71e0001299ed000021ee8888bec1992191f7feef75c00003490fb110ffffffdc2fc1041108fffff30041827bbbdbbbbc2b70ffc00025680000befffffffffe88ff920f80004abffffe7bb40000e60a00000c222221c7de00002be0001283400006fc3d110ee6790778f748000a78000018df09437cff1ff1cd41b4000031a4000523cef07e888998aa7de00023e000016bfffffffff40000f4196000019a500015f0aeeeeff6faef93d87000019960001583d444440002c3a4ffc000467ffffe7bb80000e7dbd1110733503b4f7c0000a4380000cf8000007fb8b8781ee900014f0000031c2113ddbfe3ffe20836800006348000a7f40e66a2225f911ee78577777ffffa0420c208aaa976b579ca7f6800006348000a7f85dde22225f899ef80008f800005afbfffffffd400001061c00006658000575feaaaa93334a01e8500dffffffffe5c07b0000010c00100369600003168000530c4423bbbfe3c1c780004affff0ffd12780004affffcf77680031c5fffffffa24c41c44434ccccd4fa16efffffeeeefe003cf0000000000000008159fdddde2221f40083e00023e000016cef112cc8f1cf071e00012b400005fffa25dde45680009f800002f2a377149e1265199020000041bffc006d680000bf800027644750eef1b13473f7700000fda000273b0000072bc23300c23fbb800007ed000139d800003964e21dd88e667a35035588999a9888802043e020000022221fe681f08105de000000aa21cef0000000c2c87e66997ffffefa1f78e12221dddde82840affb7bbfffffff64fe0ffffffee27ce221d51e223e2a8ffc0000a4380000cfffffffffb88b001ee065eeefffff4de3c80000106fff001b5a00002fe00009c08ccdc4446c429cefffffffcc9bfffe3eeef000d37f000094eed000020dd8888ff993780004a776800010494cc350c4447551ee07667798777778640e0376f7fffff9681f7a2c3edc32e2281140960000316800053fffcf3ffffaf600043960000316800053effaf600c279600003168000527fd7afd8124b000018b40002966b0cccc8aab9bba83000002111090036f00011f00000b67788966488e6838f00000b5a000278600000dfe6997ff90f800005ad00013c3000006e01fffffdfcd2201143fffffff02183ffffffb89e3ffffe7000000223f8ffffff70000000041e032e66fffff96f1f602f31c3887a0e8eb8700007c0001fbe45af6211c3fffff8047ffe00001effff00001173407c0604700101287fbfec07e002025fcfff01a8008097ff3ffc07a0020255bc631e8026e663f37e009e002013800004e007b2321b0d40701c63d15f8384f00107c0701fff83a0380003e05001b8ba2780083e0380fffc1d01c0001f0fd7b4fb50a20100f90fff420117f800006bc4038035c0002306e0f8ac813c0201ffddff01a80403e7ff3d14045e801601ae00011ffe90000f700008c13c362be04f00807d877fa8008b8000462ad37e49eca62222241bbbbbe100f400170005c0017d97530421a6 (by decide +kernel)
def b15_21_1 := c15_21 116 0x48e16b247064923824c91bc16c278966d660c36b3139b5a91048e078246ef812376e891ab00dacc696d6a51b6b5365b5aec2dad8546d6bd936b5df1b5a9e83081ad246a97923559491bb3edad8ad6d6c3bb6b5f55ade09cd6f0f06b789312252209127cc4893b024489411eb77c8f5a7a47ad0723d53fb6b6171b5af74dad7846d6a7e247738d23b88291dc0b48ecc1913e79089f28444f90c227b4236a2de5b515aeda8aa16d440cb6b5da5b5a9c2dad4ab6d6638b6b6165b5af6edad7816d6a7cb669479b349d0d9a446244a00922528c9129b2dad8536d6bd8b6b5dedb5a9e6dad4f06d6bbc36b5eb9b5b0a091f68448faf1247d6b123e64891dd3448ee7f247717091c37848e186247072309e11584f0f6dacbfd614916b6b96bdb5cbcadaee1f6b7825b5bc3b5ade246da8b766d456a36a2a79b5102cda8bca6d45ca36a2bc9b34892d9a4eb6cd290a47d64523e61291f2d348f54ca464145232036918f796d730036bb8e9b5dce0 0x3c000057c000250680000deffffff8fde22000408fffff9eef000039f000094cf6800010f3ce0001d8e66591e870680000df80002788580000ff047fff8b5e2200020ccf6800010f80002753600003b8fb80006de41998021f80000af80004a0d00001bdffffff1fde22000418fffff9eef000039f000094cf6800010d841c000171c8881c51bc00047c00002d8007ddddfe80001e832c0000334a0002bc9e16aaed7787d35a8be00000621c000564180000768000007ffd9e63fbd17c00000c438000ac8300000edffe17342756ee7ca87e000016b40004f0c00001bfffffffffcd3300041f00000b5a000278600000de0e2cccbd712a895287e00000621c00056418000076be3e377bbd9e65e1517c00000c438000ac8300000efff85dd91d63b96920c1a000037e00009e21600003f787ffffc666a20b821f800005ad00013c3000006e000f4443b88e52de43f0000290e000033e00e42f9fe200000836800006348000a7ba669191112fac8fbc000057c000250680000dd87ef665249a549b5448e800001d870001596000019d221334d556ccd9481e00002be0001283400006fd110ee6790778d748000a78000018f000001ff817ee03df0000290e0000337fffffe7fee3000083e000052ffffffbb9c0000e6061778caaaa9e687d1fffff3dde000073e0001299ed000021e89e332828cd0cc3d9600003168000523feac222000fb22285e00000621c00056418000077000000087b394b7022780001487000019e00938ccff20002d41960000316800053fcf05bc88ab782a7d0680000df80002788580000ffa22a4447b1df1af80001487000019e080bbaae2a65c344199ed000021f00004e30f4cba983d72651e47 (by decide +kernel)
theorem h15_21 : Good 19 10 P 9 15 t15_21 := growS level16 (certifyS [(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820),(32,0x39ac5a928398a418801),(423,0x38ec5a928698a418820),(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820)] 4 (merge b15_21_0 b15_21_1))
abbrev t15_22 : Nat := 0xf07c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0317c005f00183c060f0
abbrev c15_22 := certify 10 P 9 15 t15_22 hosts16
def b15_22_0 := c15_22 240 0xda8ace6d447436b5721b5af5cdad85048fb4b247d7d123e81c91dd4648fb4fa47d7f523e82e91dd476148fbb0a4a65ade262dae5796d6bc0b6b566db5a9f2dacd616d45b8b6a2b3db511d2dad7606d6abd36b5361b59a80da8b886d457336a240123eb4691f3bd48f98da47ae0d2320c6daf0dd6d777bb6bb955b5cd7ada8bd53ccbdca42a6ed23d53291eb3b48f969a37cbbd1be9aa8df5773cbe8e9e5f6fd23a13e90a9ba3ccbd8247aa4123d66491f2ca42ecc321763910badfc797ccc48fb73b6bc735b5e256daef456d6c4e8f36e1879bad83cde0e1840ae36a2ee9b5cd74daee526d777a36bc3691beb7e7996bd3ccbafa47a8fdb5e3a0daf12e6d77a436b62e19da4eeced45d676a7fb09e114f32d8c79976846fae0247a921ffc38df5bc46f976237d3491beae87996a23ccba21e5f408f2fb4891ea2448e842184d75cf37976ced5406148d3247db9123ed3891f5fa48fa0a247db3123ba5891906048c6c82463dd923203091eb6848f980247ce8923eb1091d1c848ecb0247680923b7d06135f23cde5f2176738f32cd890a9b7485373a42a3352152de7997953cbefaa47a9d523d62e91f2af48e86aa4745dd23b21e91eb8948f990a47cf0d23eb5291f6c948c8248f87e83ff91dd4348ee7da47716523b4e691f67b48faeca47cfcd23b9b691da5348ee1cb3b53f19da8b4ced274613c15217673cf32ceabe07e0fcd7e03070d82c6c1536099a3f811fa08f7061a630cb18638c0476013b005d821aa7e050f0a9f4143a2a3c450e2a830d47e09fc04fb027d413e608f44479223c510f82876143a8a1d150e628725438aa1c318782c36161a8b0d158662c325618aa0f3d06de835f419fb0f11838a87f040f8a0f9103ca80e341ea2075501a6c36460b2a0dd102ea807361aa305558668c13570fe383f5be86df236f89b7c1d 0x3c00000354b701102474c3bc3a1c3800000ecb00000ce91099a6aab774ca40f00000b5a0000037e8887719a45bc6bde17778888b7c267b680000bf80000037e888b6f9a659a6bbfe17774888b9a4a83680000be78ccaee34936cda5873338ccb6c94e620a00000c265de1c856800000df800002f02c0000083d1195df790ef0d7c000057c0000035de1774284a9bba87be0000033e000016834000007fd10f26792c938d7c00000c43800000eefff0bbbc3b662e2244f000000d5a00002f86000000ffa22a446f20df1af8785dd5a221ef2120f800000cf800005a0d000001ff444399de21de35eff0bbbc4443de1341bb690ddde09769b6892dde333ed1338f00000b44e8000010f7e2bbbbb3843bc5d0a1c0000076580000668aa9399bc6d8a6da40000627fffffba000000e7cb271d1ffffdc3c7d1e0b795553c41ce2fffffeef0000037f00000b7da000003f365555523790b93103c00000c43800000ef7778676aa57a86fa33dddcfdddf41dc83e20000000000000083e00002be000001af4443b9cd21de35aef0bbbc3c32de2241f000000390e0000330f4438bbc621de3af8250e1ffffc4734ffbbc1f71b34c339c4ce0000010cb000018a5000001de07aeeeebc8327f64185544444444443a4ffc000057fffffeee0000037f5ffffffffffb0f3df000015f000000d7a221dce690ef1ad7f85dde1d996f18a0c3800000ecb00000cfa21c5de398679affe1778e88879e267fe00002b7e332bbad12ed36f03999c665da26710f7000006111000f429dc315552aaa90bbd0e00000180004006d2c0000072d00000c52999a666fcb3238b400005e2213ffa6000465680000bdeeef5eebffffe388885000000011963ef7779ccccaf1110bc000000000000002040b3bbba333371cca0e8999a6666718e38aa5d9996666461c8fe000001110fa0037f000015f000000d47788a5366ed683883ffffffb89e54eee194ccc89bba04000001bfffe006f6800000df800002f268978ef1b308c7377000000fda00002fe000000dc22179a65fffe6777000000fda00002fe000000dd94555594499d6ee40cef114ccccfd0c71aa4ccc434ccc8f8d21f7888977777f8038aa11b8aa91110e97c890000006ffff801bda0000037e00000bf1199b888d988538dfffffff9935fffc7dde0001a6fe000016fb4000007f78223ffe64de000016fb4000007e7fb5dd460b4434aaa27da000003fe00000bcb000001cc8ccceefbb2cf071bc000000332ae5b97dc666678553da466679999877839a468666666666ddd418000004443e800dfc000057c00000352266654d9fb460e3c00002d6800000dc2221fa27ddf46730ffffecfcbf3401025800000e765155564d2b6f3b90a1c000066580000077bbc46c74cc3bc1c7e221dc99dddfa20fbbbc44c3bc40be9c7c4cc43bc43bc419ec333bc4c4443bc1cefadfd5becdc2b2df87597bb7bb84b00107c0700007d588408808bfffffc350ffffffe11c4687c7e20fffffff0117fff800008b4006006045fffffe01efff00000f706ef82f84743621fc2026eab514198aa5760d75598a0cfbbc8da02080403f80004746f37eb845bbbd1201213c004027000009c00f6664541a80e038c7a2b70709e0020f80e027ff03a0240001f00007c0a00331704f00107c07013ff81d0120000fd0678a78114004002f000000bc0017096b710f10a20100f8e2c44be1175518a0cdcbc9da02080403f800047f9ffe03500807f00008c108022ae04f00807defe729c08a0100fe00011840315702180403fffffbbfe04d00807c60a602f3d94c444448377777a201e8002e000b80019d97530421a6 (by decide +kernel)
def b15_22_1 := c15_22 223 0x48ee7b247715123b4dc91dcfe48ee2e24769d923b80691da1d48ecbda47478d232036918f7948c6c991ea8b88f452c47a1f417a78a2429ba92151a090a9723cbf0824743c123a32491d92a6d43e436a00c1b4ff1cd9a3f06cd10536685a1b333a0c22cae24486b92224fc91113a47ad0723d59091ea9fc8f45ce3035bd6d454c36a22c9b51020da80786d454cb6a22cdb51022da80796d4550b6a22edb51032da8081244426113e43089ee4c44f6842277760c0d5b0606994da8b916d4577b6a2425b5aec2dad57b6d6a6cb6b35048f56e447ad5823d6fd0c20a8091ab0048d622246edd36b5df1b5ab2cdad4f46d66ae36a2e51b515e4da890c613cc4b66898db34892d9a4eb6d6634b6b342db5a946dad7846d6acf36b53f1b59ac8da8b8c6d457536a2411b514fcda88986d43fb36a0179b5153cda88b86d440b36a01f891c12648dead246f0592359cc91294648940124490da47702d23b44a91d98348e8f5a46404d231ee2918d8b613cb73668981b3488cd9a4e86d662736b33c1b5a910dad86e6d6be636b5799b5a956dacd136d6638b66938db34882d9a25b613cc89224ec09123944891282444c824764c923a33491d0f84854b5242a321214dc4797e186d453eb6a225db50feada805d6d454ab6a22bdb5101ada80756d6c3bb6b5f55b5abdedad86f6d6be6b6b579daddcd0d6f04e6b7878309e25984f270dacc182470c3123839091bdfc91dcf548ee29a4769b584f0f6c2791d6d65feb5bb995ade096d6f0ed6d6bbdb6b5655b5a9e6dacd5b6d45c5b6a2ba5b51206dad86b6d6be4b6b578db5b0a6dad7b16d6ae5b6bb811b5ccd8dae5ca6cd29630a4ba92320c891eb8c48f992247cf1923eb58dad8746d6be936b57b1b5b0a8dad7b26d6ae6113dddc89f2ba44f9ff1840d68c2093c91aa5edad75d6d6abbb6b5355b59a7ada8b6d6d4565b6a2395b5aef0dad5926d6a7836b3561b516e0 0x7800005ad000001bf000006fd12e0903db400005fc000001b800000001f845dffe89e000001ab004005f0c000001ff444c88e5d12f358700001996000001dfff85f199e3b8dd4a1618000003f2c00006240000041400000e6c0749b55b37222a04387000001d96000019fadb10e088e0ac41f5fffffdde000006fe000016fb4000007f1f70001cc332c7f143c30000007e580000c7a3274452ea959af8000006a1c00006766000001f80b9b14ee32ad539ff700070bea4fff841c30000007e580000c7a2eec48b66999ac3800000ecb00000cd028000010c05d10eef199669cdffbfa1e63c2aeaa322f8000006a1c00006766000001ffff0bc330b773dba41f000000d5a00002f86000000ffa1e644b2dd231ac3800000ecb00000cd028000010fff85e195e4410dd20fb2eecd10ef111ac3800000ecb00000cd028000010f09a21cce821de38a5000019fe0fffeef99b6671089680000bf80000037e888b6f9a659a6be0000033e000016834000007f3fcfa660655334cd061c0000076580000670596aef1ccb34d6fffffeef0000037f00000b7da000003f2fc0bbc71665de3342f0000019f00000b41a000003fe888733bc43bc6be00002be000001adfe1776a84a9da448176d28b6ab12ed36960000039680000634496b719d76899c7800005a2740000086c7c000036b90f880227800000cf800005a0d000001ff444399de21de35f000015f000000d43bc2f111095376690bc0000067c00002d06800000ffa1ddcd32cd331ac3800000ecb00000cd028000010fc3c2eeee699998890bc0000067c00002d06800000ffa221ccef10ef1af80000af8000006bbc2ef1109daeec4f6d000001bf000005e0580000107a22ebbf2e9969ac380000ccb000000ee0f0bb933a554f4440bb6945b5590ef1b4b000001cb4000031a24b5b8ceb7888e3c00002d13a0000043c7c000036b91000021f80000af8000006a078000038019664822618000003f2c000063d197a2257946cd7c00000c43800000ec05cd0bf690d729cf83800005e52887fa0da0000037e00000bc0b0000020877fffff5f21f780a1618000003f2c000063d197a2257946cd7c00000c43800000ec05cd0bf690d729cffb80007de41997820f800000cf800005a0d000001ff442c99f4a25e35f000000d4380000cecc000003ff0f0bbbc0b665e2242f000015f000000d7a221dce690ef1af80000af8000006abfd2aaace50f78c5061c000007658000066d5526ef1cc33cd7c000057fffffeee00000379f61778eaaa99e4481e00002be000001af000006fe12ee903db400005fc000001bc1ffffe3f82222e081e00002b1fffff3dc0000073fb9f77b2c0000001fc3800000ecb00000cd2f7e088c000defc822f8000006ad000017c30000007fd1136239348b8d7c00000c43800000eef0f0bbab3b563e4244f00000b5a0000037e00000dfa221f207be00002be000001af87ffffc7f08803821438000007ad000017f4443aaaf21de35c17778cb81bc4471df4ccb81347e25bc836668fb8d0fb44ce3cf00000105a00002f0e000003bf1fffffbd09de1e7b680000bf80000037e888b6f9a659a6be00002be000001acff4aaa93943cd334187000001d96000019b5549bbc732cd35f000015ffffffbb800000dfeb0bbc75554de333ff0000019f00000b41a000003fe888733bc43bc6be00002be000001af8785dde2132df112178000006ad000017c30000007fd1152237906f8d6ffecd7643ba98105247 (by decide +kernel)
theorem h15_22 : Good 19 10 P 9 15 t15_22 := growS level16 (certifyS [(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820),(32,0x39ac5a928398a418801),(98,0x39ac5a928398a410c20),(423,0x38ec5a928698a418820),(230,0x39ac5a92831ca418820)] 4 (merge b15_22_0 b15_22_1))
abbrev t15_23 : Nat := 0x1d07c0c20fc083f020fc083f020fc07c0c1f0307c0c5f0217c085f02083f060e0
abbrev c15_23 := certify 10 P 9 15 t15_23 hosts16
def b15_23_0 := c15_23 240 0x91eb8148f98cb6b356db5a9e6dae6f96d7748b6bc3fdb5de32dad7616d6abdb6bc53db5ded2dad7b16d6ae58c20a8061387c48d58024778f36bc971b5b17c85d9cf46fadeb09e1ed85243291d1c848ecb0247ad9923e5fcc2798861499336b31a1b5cc0c91f30048f5b4247aa40f32f60ffc5ed78f836b614861035a309b4b6d6abd36b5d81b5de30daf0fe3cbefaa47435584f2dadacc4d3ccbc9a47a9cd852616dae5eb6d7920b6b628d84f12cc292343cbf081e65eb923a1e091ea8e6d66a036b5361b5cdbcdaee763ccbcaa47a9d4f2fa047996a03cbe8eb6b33bdb5a90e7996bb6d7346b6bb894f32d4485d6fe42ec7221767391be5d88df4d246fade1e65d10f2fb4879974248f512247421123d44479bcb8309b1430a455523edc891f5fa48fa0a247751923b8b891da763ccb63242a6e9214dd490a8d048c6c82463dd92320c091f3a248fac4247680923b7d091f3a048fac3307e70bb398be079e6eb48f36e0d9da8b4ced27448f5c1a47cc6d23e7e691f5d93ccbdca47aa647c7fdaf08c6d7753247d7f523e82e91f6e73ccb5ea37cbbd1be9aa90a6e7485466a37d6fd21536e91eb1748f957a4745dd23b21e91eb1548f956984d9e5852490dae52848e8f124765e923d70091f31848e8f5a47660d23b4da91dc5348ee95a47ae2523e64291f40b48faf8a47db2523ba8691dc5948ed39a47d9ed23ecf291dcdb6148e4309e0a9231b26918f7948c831907ef9daa8691f6cc48fafa247d03923e64891eb8c309b4a36b986db5db66868ac32560a3b049d823ac01f41e0a0d85861881c340b1b043943c2a0e370e0b830d4798a1ce51f22879943baa0df47a223c910f80876063a231c910e8c872643a2a1c950e1883c241b130d19864c83474193a0c3983c2c0e341f6207b903fa80ff60a6b013d825ac02f41ee2077906f8817e70fe383f9c1fadf436f91b7c1d 0x89d0000021d1ffff8764de0633da9b0000021cac9fff204953600000432fffffdb908a7e9df800000cfff0fff8024f0000019efffff7ff1f00713df000000d6fe1fff9024f000000d707ffff8ff087fffa0effffff9024fffff13de000e071bfffffe4093e00000184400384f77fffffc81267fffffc7ffff9b820d77777fffffc81affa88850000fe001eeffffff9024f8ffff99f1fde6f3d99c0000021bb07f1b404977000000feb7fffce01751291edffffffa024affff99ec0006039bffffff404979aaaaa75dbcee79fe18000003f3740006200000085000001c6080000000376df9a0c476aaaaccceee8750b7fffffc8126f7ffff98000000020dffffffa024f47fffc9c9666a91f52800000eef5afff9024a5000001dd17f443978c6cdbb41afffffee70000039b500000119efff43dbfffffee60000039a505de33bb7602f1f5fffffdde000006f8bfffffde3f05e67b5fffff3d800000731500000610f22ee3edffffff20499fffffe600021c00837fffffe80921fffff2001ffebe7dbfffffe40923fffe27b8001c0e77fffffc812687fffc801f60319ed4d8000010e564fff9024a9b0000021d16f44437363cdc041afffffee700000398102eed5553952f4ff7fffffc8126f87a21cdde09dd720e57ffff77c337fa9edf28000010ca0bbc6a7776a5e3ce3fffff8e1cd8f23da9b0000021c05eeeeee41b1136a17988887857489903cb4000006e085000c5eeeefceef5e034b4000006e085000c71888988b77d8238888580000000995ffffffa024bddddddd8000be71110b0000000132bffffff40498f277776888889fd42f000000000000000812022221ffffffe47b47dbbbbbe03ddffe83ffe1e2be000000ddf82221a047777800bf8000003715dde21a0e26627902c6eb32bc5331c81e443fb400ff4abc0000066777f87ffe8167800000cc218002f844735ad6ab332736800000724219f4bffffc65680000073fd5eeec023b4000006e6fb7bbaf011111cf6d254cc43ccc917c8a270011110fffff40040d0e7ffffe69221ffa15a000001cb8c00000b56ef008fed000001b87fffffdc7aa8001f7da000003f02c000625800000e67ffffe69721ff9cdfffffdde000006fc000000887778027bcfffffccd443fe3af0000019a4fdddde004fffe841f0000006f000002e2bc10037888ef112aabdc91c8163a1dd9ddd56a40f3c0000066f777f87ffef987800000cdf4222647778426f7bbbffffff7cc2846669566eea18e6f5800001048432853ffff8caf580000107a89bbb804777000000fe9576665488d56bf40ccfffffce0d54f33ddfffffdb800000711186665a0022185083f6800000fdc12fffa024fb4000007fffcffff9d21ef46043f7800000f4218002f6800000dc0b00018bbbbc874049ef000001e8430005ed000001b8160003167f9999bbddeaac883777800bf80000037dde2220e2661a4e242220000001265ffffffe043aff6f77000000339feffffff9024ac665a6bbbb33d21f7800000cc218002f29ccd2ae1de231b1027f310eed33311ef0855f7ffffef7774801ffbc0005ad000001b800000001f76ff9d50a0000020b2ffffffac33300141d5fffffee2ccff33ddd40000041884bb1b84744f07461c0001f6ff7f00011c0001fef21e7a109380004799c3a0ba1240041f801842def7ff81f80083f0030848e442c3d09b8166efff48778179ba85fd105c00002fa734296222c022015aa27e90c41c0000003bb8895e02e13c0001f0afffed4c13c0041f8120000fcdebc5602180003fa7c5403500007c0001084f8b65fe09e0020fc0900007e86ff20008a0000f8000210e00bac3d0a3816b3a05fd105c00002ff957200822e0000001d89f8064e009f800047ffffa40004dc000230803d43fb13dc00002ffd2001c1eb800005f47a0b7c349444444443701dddde8807a000bc0019d97530421a6 (by decide +kernel)
def b15_23_1 := c15_23 182 0x1224ff8912430da89096d4577b66898db3489247ab7223d6ac246419123ba88d9a52f6b789b923838491bdf648940124490db6b57b1b5afa4da890c6d45792464185215376d6ee686b78273668981b3488c44f777227cae91eadbc8f5aaad9a5326d45ec36b62edb517b68df5c04854dc36a2b9db51202d9a4416cd12db6b5f25b5abc6da8ae96d4481923782091ace04891282444c836b5f29b5abc8da8aea6d4482247714523b4d6918f7148c6c5b6bba49b5cdf4dad4f46d66ae36b3505b5a9b2dae6df6d773bb6b53c5b59ab2da88116d403ca4765e123a3c0918c9848c28024743b523081a797e0d3c9896b6b3199b4ff0cc2798661165336b5eb9b5ab90da8ace6d447412355f491113a30829d181adeb6b5ebdb5ab92da8acf6d4474b6b5359b59a7cda87f66d402f36bba69b5ce04dad4fc6d66b224769b923b8a891f40c48faf936b6281b51780dad75d6d6abbb6a29f5b5112e3081aa181a6536b5d79b5aaf0da8a7e6d444c36a2dbdb5b09e91f6ca48ee96247db9523ba8eced5466b789a36bc541b5ded4dad7b26d6ae6309e62585264edacc696d7303b6bc5adb5df0adad7cd6d6af3b09e5b9852618dacc4e6d72f6123ea0891f13848e0e4246f7f36bbe35b5e2e6dad5ef6d6beaa47d75d23e7e291dc3948ed29b6b983db598e2c2932f613cc8b3b49dd9da8bad6ee656b78258f36e1879bad844f774227cad309e475852576dacbfd6d72cdb6bc5a9b5df08dad7cc6d6af3123dea491e02248de0b246b39b6b33c1b5a910dae68e6d7713247478d23b2f6 0xf0000019d9000004036bbf33db4000006e49ccb776cbe51035061c00000776400000df1aefccf70c0000076a4f82cecf0d8db7885de177648879ac947b8461f46aef0c8ad902f7938e6a21e68a520661ea2222000017f087e00000336ff0fff8026f0000019e8fffe94036bc723db4000006edfa5fff004d6800000dff443d77c5667938843ffffff00ae43d2a224eccf7955061c0000076bbbbde3ffe00c61c0000077a3d4444df1af1c8f70c0000076bbbbcf3ffe00c70c0000076041efa1bc32ac3ca054f7fffffe016e21cef07e8887d8aa87e1e88a97778437c7b81e955348887a28483f148e32bbbc20be3ea0ffb6399803f4f16a343800000ec21ef1fff80570e000003b7fffff777de4000cd121c00000761ef1fffc04d0e000003ba5fffde61398c267bc20000008211effffc04dc200000083e581776334aef0ae856800000dc07e97ffb814da00000371fffffefdfa6001208b6800000dc07e97ffb814da0000037787fffbbfe88884421c38000007b778fffc812438000007b81bfffc63887bc0107cf00000106861fff9024f3c000004197480003749df8f421e18000003f019e7ffee05386000000fdfffffefd9e8001208786000000fc0679fffb814e18000003fc1dbffdfbbce382251203fffffdc0a7ffdfc43400240d603fffffdc0a7ffefff7f003ffd904380ffffff7029fffbf886000481b407fffffb814fc37ffbf5e1421cba0f8000006a03f87ffdc0a7c0000035dfffdfcc4def224f203fffffdc0a7ffdfc43400240d603fffffdc0a7f0dffefd7830892e85e000001a80fe1fff7029f000000d5fffffefdfe3e01208706800000fc06f97ffb814c1a000003fbfffffddf853f7a21120580000106bf4fff90248160000041c2dfffe3b6664dfe836800000defd2fff9024b4000006fd3e888733b63b7e7d0ffffffe026fff0bbab4443de4241f0000019b7f87ffc0137800000cf7ffff03236bc813c80ffffff7029fc3fffbf666ca24ba17800000cc07f87ffb814f800000ccf1fd30ce4248cf2087de19ad4666a647a7ba442669aaae156ed037fffffc81277ffffc7fff08bf9efffffff8024bffffff7fffff48041beeeeffffff8035a61e82222000018e289e0000033bfc3ffe4093c00000677fffffc7fc443801077fffffc8127ffff89ef0007038dffffff20491f800000610ef2e042f0000019dfe1fff2049e0000033bfffffe3fe23de0083bfffffe4093ffffc4f7800381c6ffffff9024fc00000308708f01f7800000ceff0fff9024f0000019e8ffff94036bc623db4000006f7e97ffc8125a0000037bfffe2f0611234e3c0000035ff87ffe0093c0000035cfffff0626f78e47bffffffe0093fffe043400200d7ffffffc0124137fffbd97ca23fa0c3800000ed77777bc7ffc81ac3800000ef4288889be35e311ee1800000ed777779e7ffc81ae1800000ee2ca22137952881c7fbfffffe4093ffffc4f7800381c6ffffff9024ba00000184bbc380fed000001bdfa5fff20496800000dfbffffc981be6309ec38000007b778fffc812438000007b407fffcb7880000106ee000001fba23fff404977000000ff7fffe1382941b8ea274000008620e5cba9f4d73268147 (by decide +kernel)
theorem h15_23 : Good 19 10 P 9 15 t15_23 := growS level16 (certifyS [(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(423,0x38ec5a928698a418820),(230,0x39ac5a92831ca418820)] 4 (merge b15_23_0 b15_23_1))
abbrev t15_24 : Nat := 0x1f07c0c20fc083f020fc083f020fc07c0c1f0307c0c5f0017c005f001838060e0
abbrev c15_24 := certify 10 P 9 15 t15_24 hosts16
def b15_24_0 := c15_24 240 0xdad7b26d6ae636b406984f312c27b6f6d6634b6b5f31b5abccdad0346d6be6b6b579db5a06ac2796e613daa36b3139b5afaadad5ef6d681eb5ba2d9addcd0d6f04e6d6c4eb09e25923dcb891f40e48fafa36b62e0f2fc20797ff648e87836a2da5b5aebadad5776d67e2b6b5eb9b5ab90dad0166d6bb036b55e9b59f903081ad6d6c26247db3123edcedad7c96d6af1b6b40c5b5177491f5fd48fa0ba47b99523ebb291f3f348f720a37b4f51be5de8df4d561492430a50b9b5ca5091f32448f6b9247ae30f33524c295216d730db6ba005b5db66799a8948f5c1a47b5a523e636daf08c6d775336ba3d19d998aced277676a2e9e65ee4f3333e91ea9946fadf9e5f7d4f2ffb691d0d53ccd37247ada123da9c91f3007fe0de5f475b5d1e2daeea36d78449e65e54f332f691ea753ccbd81e6665923d520c29245614a15b6b9495852a3cdae6186d73ff36bb6c11beb787997443ccc95247a890c26c5079bcbb48fb72246418123dbe091f3a248fac4247514123b40491dbe8309b3c9e65a890bb39c85d8e442eb7f21745317c0f90a9b73ccd0ea47ac5d23d9fa91f2af1f1ff3b5500f32d8c91ee5948fa05a47d7c4c26d28c1f9e148aaa47750d23ecf691dcdb3cde5f1e65af483bf830ec1476093b0c71801ec10d53f0287854f88e1c151e0a870d4f48e1a151d0a868dc10ea18751e628eb147c8e0c37051afe015f80afa04fe027e813ec08fe047c223d111e48a78143e0a1e850f0a876143a2a1c950e18e38161e0b0e85870ac36161a2b0c95073a835d419ea87b10fc8c1e141f0a078d818e81c741f63029d034ec0e361c63019d02cec34c61962837f40ffa0bff0ce3077182f8c1bc50ee286f103f8a39c4004444615aa607b8985d4e8c2bce40ef106f8a18d40e6a06b502dae0fd6f83a838d 0x1e0000033e0000001edffffff1c2221c0081e0000033fffffe78000000e23e00001d843bc80107c0000067c0000003d7ffffffff088000021f800000cf80000007b7fffffc7088f780207800000cffffff9e000000388f800007610e110041f0000019f0000000f5001f77730000007a0f80000002087000001d97ff04444027fffc50f7fffffc8000870020500e0000d421ff9e287e0000000821c0000077e3fffff79fbd43cf7407d10e3334c973507c0000066fffffee00000037bf00002fffe3f004ffbc2eeed110f78c8f7c0000067c0000003df0ffffffe11f000042f000000d5a0000003fe00000da221ff207be0000033e0000001efc77b32d1b2cccdaa17ffffff80000000040f021334d5570ab9481dfffffffffc21e27bf1000000001ef00042b4000006fc0000001ff0f44437ccd31de3dde1e177788887bc6289e0000033e0000001eeffffffe11efff13df000000d5a0000003f3f35fffea86f764883680000004386000003b8b27fffde54a26e9ff800000cffffff9e00000038f800000250daec78ffc00000077c000003500000068000001be7effffff10ffff9a0ffffffbc000000dbc000003568000000fd7ffffec029437cebfffffcf0000001c5a00000370e00000043effffffae3de81e7be0000033e0000001e9fffffff6000000f41f0000000410e000003b40000000027fff8903c0000067fffffcf0000001c6fc57777b087f98ba0c8aa93bc86e78a6fa400000723fffffa0000000e7d61778eaa9be84a7dfffffef00000036f000000d5a0000003f0837ffffdfff528721e787a21cdde194e6a0fe02ef179da68914fa580000008694000007603bfffffbd491dbe85e00000337fffff70000001bffdfffffffffd50020f800000cdfffffdc0000006ffae00000005bd24283e000000dd7ffffcd8000001cffa80000321f778020cfffffce0000001ccb000001ca500000021c43e2aaa396bbaeea152999a669bbd3238f0000006effffff58000001c63f3bbbc510f335190bc0000000000000020563bbbba3333364ca0cb0554ddfffffacd409344bc8999984639f0000000f5a00000370885ef97ffff99f80000007ad000001bb2caaab2ab3aaddc81aaac4ccd3330ee1021ffea1ddda665d02010a41d11110cd2326f043b40000039a400000083e311110c43ccd0a3fd1032bbc0000004441a475573335526a713fffffbbfbbc00e3c000003568000000fc396a666122199e610b8000000000011600438211999e665dc604fe845cccc1b33cc3fa0780000003f2c0000073bbfffffbd43b800f70846667999779783f9581ffff778888da814dbb33355519cb81fc89999555dd7183898842218887777f48126f7bbceef1111bd035ffdbdde004217f885c6bff569001b64e961e10ddd05f09a0000f80003fde43bf3a12400404ab1bbe0be1250d887f0809bbad350664899950e52accb61ca0001180383f5a8e6783d42b32d87280004600e0ff290af607f00036de028443dffe0001ad2b124b111651ff6a420fff0000011543c817c089a00002008027800004fc00002d000009c00f4000003390c8e43301c0718f450e0e13e00108c07813ff41d8120000f800021028006c5b13e00108c07813ff41d8120000fd0879a7811400170005cf77365f684fbbf19a59a26855996c3940002300707fb0697b03f8001b8eff4221ef387ffee1160006c4ea28543f3e00b9c911f58625b1089b000369e76879e23fffff0000137f8003f8409bf84025e00adfdc014021803004ff84025e00af01000b7f8004affc88067f72f22c3d9a082863e4001803de277d863f06c4543dffe012f53be831e0686f0c374909fffe41803dffffffe1ef0346fa371c8d28bbbc1100f55555400047aeca86421a6 (by decide +kernel)
def b15_24_1 := c15_24 170 0x2463de5230fc2918d9348ee9624775188f54fe47a4cd23d1738bd47b48f43e82f50fa17a78a247717123b4ec91d4c448ee1ca47694d23a94291906348509c2429ba92151a0d9a1686ccddb36667418291ac90a5ef48501ea42795cf09aba48889d181bd18c0d6f52153747980ce48e8e42474eb923b2c0da88106d412f36a01e1845efcda88116d412fb6a01e5845efeda88196d4133b6a0205845f0ed9a4416cd12db6672a4912250488b762444c80c0e2592319309186e648c280242a321214dc490a1303c9a0336a2b39b511d0da83366d4567b6a23a5b5066eda8ae96d4481b6a0d45b4ff0cc22e8c61165336a2ba9b51208da835248c2069e4cc4cf2625ada8af26d448636a0d69b33962d9a2636cd224b6a2f5523b30691d3d148e8f59e603c4f301d291d1e348e9e4a4765edb50fecda82446d402f308bd91b598e2c27b77613cc8b6a2b99b51200da834e48ee2a24769b923a97891dc5348ed36a4752ed232092d9a52c6d6634309edb984f3103034ca6d6a79b6b3d05b59ab6c27c616d6a7a36b3d09b59ab8c27c62613e23b6b3505b59e4edad4d96d6a7e36b3d29b59ac8c27c6a48c7b8a46362d230fb248de0b246c2c92359cc610af291d97a48e9e42474788f301d0c27bf66d667836b3b59b5a910da8a7e6d444c36a0b99b51596da88e56d4199b5bc4c489ed0844f0d22277760b277c9b5aec2dad57b6d67e48c20a8061090c48d5806d6bd8b6b572db5a032 0x74a443e04723bb8d20da000000208b5bbc1f8bdd3bf32178000037fff08481ef87ffffc8000003820f8000000ef8000006b80000040000001c43a400a206933319d0a40000018000000e6940000077e0dffafd7906674285e0000033e0000001ef000000e13eee873de008800d5a0000003fe8899199a445e6b3f0ab5338ed532cc83680000004386000003b81ea9dd9eb8b9a1d02d0000001f96000001d800000ca00000071ff61784351087b788368000000ff800000372000000c00000073e0dffaef8e4441328380000024000000e3c000000e73e927777bdffcc1d0bed6c4384442cf107dfffffef00000036f000000d5a0000003f0700005bffea5713ef0000001df000000d7000000800000038ff8fffffe720000041f0000001df000000d7000000800000038ff8fffffe720000041f0000001df000000d7000000800000038e9f4665a35ab1ab3d87000001d9600000021f8785cccd2aaa72aa178000000ef8000006b80000040000001c7480043f526eebc1ef80000003f2c0000073d1775e17350ccd61c0000076580000008642e887b8ccaf34e6f82fffbbdb911144227800000cf80000007bffffffff8440000107c0000067c0000003dffffffffe110000042f0000019f0000000f43c0002200cb33de10a0000001c000000e6580000076f07fff77cd83308843f0000019f0000000f43c0002200cb33de10a0000001c000000e6580000077e0fffeef9b06611085e0000033e0000001ea0032ddd6000000f41f0000000410e000003b57ff34888027fffc51387e8889ea8eee387da400000083c000000e400000038000001cd9affff9b005d758a0ffffffbc000000dbc000003568000000ffd81789e2cb5b3567fe0000001eb4000006e0000001c000000e6783fffbbeb910044226000000900000038f000000398757a221d5dd58ef21c3800000ecb00000010fc3c2eeee95996c890bc000003568000000ff800003e896f1479eda0000037e0000000ffa22ebe6699169ae10828bc00070122409ee892e56659acb241800000070000003996000001d948e00df2458fd75689303fe3feaaed131503c00000077c0000035c0000020000000e3fe3fffff9c80000107c00000077c0000035c0000020000000e37c7fffc7390f780206fffff9f00000038f000000d78000000208f900006e71e110041f0000001df000000d7000000800000038ff900007e74eee8f41f0000006e5800000107ffffffbd88888b8a0f8000000ef8000006b80000040000001c7480003f49eefc79eda0000003fe000000dc80000030000001ce06ffff0c722207140dfffff3e00000071e000001af0000000411f3e88d945b8437883e0000033e0000001eeffffdde11f00223df000000d5a0000003fd07a55558aaaf09121dd023a662f337ae690bc0000003d6800000de00000180000006f76f0c9de05984459913c0000067c0000003dbfffffe38440000103c0000067fffffcf0000001c47c00003b088000020f800000cf80000007befedcba985764321047 (by decide +kernel)
theorem h15_24 : Good 19 10 P 9 15 t15_24 := growS level16 (certifyS [(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820),(32,0x39ac5a928398a418801),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(423,0x38ec5a928698a418820)] 4 (merge b15_24_0 b15_24_1))
abbrev t15_25 : Nat := 0x3f07c0c20fc083f020fc083f020fc07c0c1f0317c005f0017c005f001830060c0
abbrev c15_25 := certify 10 P 9 15 t15_25 hosts16
def b15_25_0 := c15_25 157 0x1213cae78530f3c26aea461400f2737079340648c6b82461ef8f278ec44eeec1651d20b277c9b333a0c14e8860a46b308b299b500bcc235166117b236a01e5846a62c22f7f2444c80c0f92060712c9184e53c9cce9e4cfadb51130da82e6611bcf1e6256523a94291da536d4474b6a0cdd846fdeda8bba48ee9636b356d850426c27c613c98968c0d6f5232092da8b6923d1738bd5e7c5ea3dadad4886d676b30a0e38610af2308b2b246b39b6b55edb59f92c28481613e3130a0851b59ab87980e93cc34da47478db5ab98dad01a614269309f11d8503f2dacd4148fb661e60338f30d0091d1c86d6bac8c20a805e9e28dad84c613cc49e5f841b5b13ac2796e3cd17ca47b90523e7e691eb833cd01d9e66a25852676c298ed6d721aaf81ef2fbeaff81e14de336b9c39b5d980c29338614c7536b90c9853786dae70b6d765eb09e6218520c461387a1f3fde65ec123ed9261385f410d53e228f31c30ae08751c2a861dc28ae04751a2a851dc01ebf805fa02bf013f80af8457a223f110e18833c60e2b031d078a81c76047b013d185f3520b4c61660c81d3000e3b00f4c004444615aa60016c3219c600e2857103b8a10d40c6a0535819ae04d7046a830d 0x47ffffb80000001ccb00000010cf06ffd77c7332d9944bfffff4000000071a40000008307500043fd6ef0bc224b00000020afffff5000000039f04fff786111118841fbf6665b599999a3db400000021f04099999666666641bfffff4000000071a400000082039ecbc9a8e4433485fdd09a1b228dde6642bfffff4000000071a4000000827fcffffffb800000225fffffa000000038d200000041ffcffffffb80000021dfffffa000000038d200000041d40011031bbfef07bfffffe00000000e21c00000086f83fffbbeb9100442278000000eefffff9000000038b3efd10e4fd0d9b350ffffffc0000000d7c0000003d7e05de389de4c999ff8000000eefffff9000000038fff200000c200000089000000000010ef0021ffffffffffef110020dfffffa000000038d200000041099401bbd71730ef11332fffd39a155dbc3fe987fe5140237785d0e0f0f443bbbbc224f43a83a18222876bff3489fffffe00000000e21c00000086ba7feaabe6377a2107c000000777ffffc80000001c6f8ffff96100000040f0000001ddfffff2000000071c7c80003b080000021f8000000eefffff9000000038df1ffff2c2221a0081e0000003bbffffe40000000e3fe40000187fffc0107c0000003dfffffe00000000e247c00003b0777a002278000000eefffff9000000038df1ffff2c243bc0081e0000003bbffffe40000000e357000003c12d908fa26c67d10e2731a26b90ad0000001fffffff00000000defb0bbc754bc77333fdffffff20000000081126677b32ffff9c9fdb6ccc4426800031d0b7fffffc8008868020662bd99a1966659150af750999e9a555cbb43dffffff20043bc008110000000e43ffbbe28bfffffe00000000e21c00000086e000000095b132e3fffffff000000035f0000000f7400000000bfff4090bc00000077fffffc00000006d246ccccaae399bbe8317a46ee9aa54e66f21fcc1778eca72ca687f000000000000000021ffffff80000001af80000007bfd7ffffec9c888010658000001057ffffa80000001cffa800005277778020cfffffb00000001cd280000010c237ffff5906668fa870326f77a2a666656a1d3fbd4ccc333bbbb7a2d2af33332f51111550a55c7999adc44442c43a0f73330ccf2ccfe81e000000001de2007b9e2d0c136a1ee0c831287743c83c4de27f62f8831a3c760778167fc84600e0fffef9ff911702cff908c01c1f6f3183758922a4e57e984d000009c0000001004f000000bc458150d644f01e00008f9f53d0410c3e22223604f0f7b767f90a38167fc84600e0fb7b0a9bac49ffffffffe26f0f38e856136b5084a85f086bc884af913786774c4258024000022f9000600f5fffa00cc03e741dc04ff3e012c000dbfff4019882b2d03d09effd000077fffffc354e9e7983b7ffe8033e00001693284cb30251aeca86421a6 (by decide +kernel)
theorem h15_25 : Good 19 10 P 9 15 t15_25 := growS level16 (certifyS [(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(32,0x39ac5a928398a418801),(98,0x39ac5a928398a410c20)] 4 b15_25_0)
abbrev t15_26 : Nat := 0x383811c1c40c71031c20f8083e020f807c001f0011c1c470711c1c38380e0e03838
abbrev c15_26 := certify 10 P 9 15 t15_26 hosts16
def b15_26_0 := c15_26 150 0x35bc499ade1e0d7d5116bebbf35f5a99afaf9ed7d7996c10f8b609179b0470cd824af6c123cb60ec99b0749cd83b776c1da0b60ee49b07a18bfe9546c1effb60f49db065d8d832b66c1f28360f869b349a0d9a3f86202a533b53fd9daa6a91dfcb48f000b101451b511e2da88bb6d4543308db3989d55eac96f76d45bb36a2a79b516f2da8aa16275d1313ab2989d7e6c4ebbd48ee7924774a1b5aeccc283ae6d6c2836b5de091bdc8dad8596d6bc092248058809f2c4042160fff6b6285b5b0d6da8b946d45e53569051b5b154dad8746d45c8b6a2f1cfce3cd88236d6d1fb0a1a1db0660ed5a4116d6d94b6b69459f771acfbab56d6d9936b6969b5b6f4dadb4467ddef33eeea1b349d6d9a5216d6dc1b6b6d35b349d0d9a51e2444bb1c7c691acb2cd88206b77343668849b34490c4040655d82711ead61b5b46cc2867e4505e49c5fd00dd803ec9f4b1919c2acc54e62a9335199a23cd11b68f31478cb3ec2960e66871b4da0a2d451692837141aca2f0507a283c94589a2c2d328699134c85a270d4076a873443da2ce50e72893b419da201d062e830f509ba04fd1686815340a5a1f01 0x7ffffff8f00030ffff8000000710004180000000000000000890e00016bffffffffffbc80010fc00047ffffffffffff100043800000000000000010e1c0002dffffffffffef200042f00011ffffffffffff8800214380005bffffffffffef200043f00011ffffffffffff100041800000000000000021400000000830001cffdffffffffbe80010a1c0002d0a7eaeef21e6850021f80004bac0a8886f080d80107c00046ffffffffffff100043870000b5ffffffffffde400087f1338882199faa23ed200029043299aafb755e3a96000298000000087b28001feafe894de2269000044f00011bfffffffffffc40010e00000000418000e7fdffffffffbe80010600000000418000e7feffffffffdf4000850e00016ffffffffffef200041870000b7ffffffffff7900020c380005afffffffffff7900022780008e0000086fffa000020d28000ae7ffffde400018000870000000020c00073feffffffffdf4000830e00016b88ddbb9c3445d55a1477224463cb332aaa0c380005a711bb8548688baab43b7c44a3378d00333418160003140b32a6997bd4001021bcccb766999888907c00047300007bbffd00409069400056b836eccd966977a50617c90b766999845507c00047340007bbffd004b90694000572fffe110000bed23f9dea9a87bc664aba81b10ab2bc21ccdaa34280000000106000398447169132c49eef2171ff9000000001de4084f242dd9a66604441870000b4054c76aaef18903c870000b7dfd59c4aa7793b820c380005bffffffffffbc800107c0004602a63b557f84481e780008e3fd59c4aa7a043920d28000acd00000000002fbf90bc0004733ffffffffd004b90694000569d0ef699b2d5b658224541b926423fff99a8703bbc64c0066599a833e668a9980013de7b93444554ac2eef62512b0fffffffe7d790ea24b00014f8deeeaa90ccd6cd68984400000418000e2d6a77aab7a894888438afbbaef1011100010f00000000840001c4c87fe9e52214d2e3c4f852f0b68c61e18800804e3f045ec845879d4060026bc0040039001000bf8838efc20800021f9fa376a813c03f80000475c621e23e26800804fbf02e1308637902435100000bc29d88839c4f00707c077ffc2300107d06a5ef910f0006c00178abdc603b000000bd9e564959c4f6e2090bc0017c154dee443620457d4e26a4fbf80f809e04004035a7f16df58268008005ed41bd7e10400010c88b38860851006f00bc001740432a9c22800280987e19b7b475c27e90916b8410005dfbbd076247d530ec421a6 (by decide +kernel)
theorem h15_26 : Good 19 10 P 9 15 t15_26 := growS level16 (certifyS [(450,0x9ac5a928398a41b820),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820),(230,0x39ac5a92831ca418820),(395,0x39ab62928398a418820),(421,0x38ac5a928399a418820),(164,0x39ac5a9283988518820)] 3 b15_26_0)
abbrev t15_27 : Nat := 0x7f07c0c20fc083f020fc083f020fc07c0c5f0017c005f0017c005f00182006080
abbrev c15_27 := certify 10 P 9 15 t15_27 hosts16
def b15_27_0 := c15_27 44 0xc29614614b0936b8571b5c2b4be07e14b08b6b8565fe03c28d896146c38033e83c300e7a0d4d03a603d340f180f8c03de01db00ebc038403d601e70270c01c408e284654234819940cd30269c034c099700ca8435421c818d40c730239c01cc08d7006a820d 0x3c17fffffbfffffc4d7c167c2aaaaa617777e28582755555caaaaa00835ffffea000000073ffe0000153ddde0083a303bddde4c2244548b0e137f03d95bd4686e77d8ba73802e1ec63ff90d789cdff388bffc013bfff4019ea000600f5fffa00cff84224dc89a3bdc4035ffe012e89c0b70f753f590cfff804a803580661a073740e27c645f90d4a00c02220f00000b5f0a0000ef800005a953503076d000006697fffc35680000330d36cf5fb13f800005af85000077c00002d4a9a8183b680000334bfffe1ab40000199328a4f10251aeca86421a6 (by decide +kernel)
theorem h15_27 : Good 19 10 P 9 15 t15_27 := growS level16 (certifyS [(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(296,0x39ac5a909398a418820),(197,0x39ac5a928394c418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820)] 4 b15_27_0)
abbrev t15_28 : Nat := 0x2c3810c1c00ff1031c40c7083e020f807c001f0014c00530014c003c000f0003c00
abbrev c15_28 := certify 10 P 9 15 t15_28 hosts16
def b15_28_0 := c15_28 16 0xfe01df07d078680052186a0e4c864a02db81e5c047c0a02412d005fc027c807a0421 0x1e2d5d5687ff556aaa8b2e373f6f26cd1af57121e682ed8862100c17dd6cc5fc117c7ffcbbc473f813d1b11e02f587208bcc2891c104d00607fb1ca2b5047f79b52f178a32a56bb4845fff2ff0dc0006c0c7c2b0e8a8 (by decide +kernel)
theorem h15_28 : Good 19 10 P 9 15 t15_28 := growS level16 (certifyS [(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(65,0x39ac5a928398a418440),(32,0x39ac5a928398a418801),(230,0x39ac5a92831ca418820),(362,0x39ac52d28398a418820),(296,0x39ac5a909398a418820),(0x73569520a220460,0x35cc4a16a3984101483)] 2 b15_28_0)
abbrev t15_29 : Nat := 0x11f07c0c20fc083f020fc083f060e007c0c1f0307c0c5e00178005e001838060e0
abbrev c15_29 := certify 10 P 9 15 t15_29 hosts16
def b15_29_0 := c15_29 124 0x45079a48fb65247db3123edc891dd44485fcb242fe61217f2047bb95228812b66ec21b3760c91f5d948faeba46a8052320c2d9bb116cdd87b66ec248f884090bf8f485fc6b6a86c5b5435ed9bde16cdeefb6a86e9b54370d9bde248d31fa4699052184d291a63848d31b24309a12184ccd9b27e6b838b35c1c51b548dedaa46d6d5243b6a2b9db54914daa48848faf8a4771452353d291a9e748d487a46a445b31716daedb16d76d9b6a2b99b5483cdaa41c485b82a382e751c1736daf08a6d7846369c8d1b5add0da71c81e7a1a0bd9f09b5e112dad6e96d390cbf706c26c5079d65c48c830247d62123eb0cbe07e0fce47750d23ecf691f6793ceb2e9e7bff4c26cf23c1fa1eed0fce7c6b824ec00f610f30875821caee0537227b813cc49e6161933089d3a378942c2839320cb90c18c7064702308b9845aa1ded0eee6191b230af3901624031a038901c2826e4136a08bd80dcc06d4313b181d 0x40000001c0007ba410bc0477ffffc7fff087c1ef0000000824f100010fffffff68419609f000877032ddd723df0fff671fcd2228841f4443bbbc21de35fff0bbbc4443de2241f058780000000177778a1782fa2295dc699679ac0000001a47e1e177568887bc2a83e0be88877778439e6bffe177788887bc4483e0004fc043bbf007b0e137fffff007fffffc4a1f808f45e2ba1cd1b635b41ef0f0b99e43c54e1543f05f4443bbbc21cf35fff0bbc34443ddb241f011e8879778653ac6bde178768ed567647be023d1bcae4334ed0d7c17ffe18438cbc43b5a85eb9a54659946c6be03fffe1343c758acb4c87e023d0f4ef0aec758d60000000d23be1e17756878a9c2a89e0b50f000000001eeff146e0000001049e88b7773a638c6be068f0f0bc2d4472cc9345f01170165c93bb9433e742b345c6ba39b88471c2131f1ffff1ce7ddffe83e88c5773a639c6be06a47a1795fb1015fc28966bb714490e719bda08bb7e64f0c8662210c89e023d10f2ef0ca758d77ffc2eef110f3588917d110eeef08778d77d8332bcd1c67223f9555adaa53986739eb4199716669ef4ca170000000824f443cbbbc21d6359e38088566635dd9d0eeff5cef68000888448de00000000000000103ddf3309599999d990655571aa9a66158e7c168f9a6665d56599de5161999a266621de0e63a3aaaae3333beeea24c8aaaa39999932340f05efffffffffffff13dfffffff79174eaaab4ccdaaddc7f4f71d8d4a649a132f13de43af41127bc00000447c1bc40bd11c387ff80089a000087bc873e822480fb0bc60be1248dffff0009a25a3e81e23aa9722c3313445e3e48004ffffffe1a86bc6ceebc51c03ffe0004bfe0001dfe26c000140221eef80e19f71077fbe3c2fbd25e420437ff80062d3de2b83214407fe0001dfe2680e7fffd7fc45c00423513c2433c3e0003381da883883fffffc350cc43b6fa13ff8004aca8846635d36c1fffffff0d435045956c28accba8407e105729d46a7 (by decide +kernel)
theorem h15_29 : Good 19 10 P 9 15 t15_29 := growS level16 (certifyS [(423,0x38ec5a928698a418820),(230,0x39ac5a92831ca418820),(197,0x39ac5a928394c418820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(257,0x39ac5a921398a418900),(329,0x39ac5a548398a418820)] 3 b15_29_0)
abbrev t15_30 : Nat := 0x13f07c0c20fc083f020fc083f060c007c0c1f03178005e00178005e001830060c0
abbrev c15_30 := certify 10 P 9 15 t15_30 hosts16
def b15_30_0 := c15_30 26 0x246a7a5b4e432daecc06d738730a6f19fb03be079e33c31ff003d128585021c4306204ef40e980834021a800d027580c15020a82058038a20d4146a0935 0x400000000000000008780000001c0000002113c000000777ffffc80000001c4bfe3fffe583ffffe11a880e6666589999a004797df65242cb47dec7c5ed6ed619fff89689713667feefcf014c3c53c06b7ccad03086cedb8e31e146962982f8a8df41af035ae108f477f4007a0559ef4a23bff40019ffff00b7e6c7378089a20b8b4a3427bff40001dffffff0d648c21b2aea8 (by decide +kernel)
theorem h15_30 : Good 19 10 P 9 15 t15_30 := growS level16 (certifyS [(395,0x39ab62928398a418820),(362,0x39ac52d28398a418820),(329,0x39ac5a548398a418820),(164,0x39ac5a9283988518820),(131,0x39ac5a928398a320820),(98,0x39ac5a928398a410c20),(257,0x39ac5a921398a418900),(32,0x39ac5a928398a418801)] 3 b15_30_0)
def hosts15 : List Nat := [t15_0,t15_1,t15_2,t15_3,t15_4,t15_5,t15_6,t15_7,t15_8,t15_9,t15_10,t15_11,t15_12,t15_13,t15_14,t15_15,t15_16,t15_17,t15_18,t15_19,t15_20,t15_21,t15_22,t15_23,t15_24,t15_25,t15_26,t15_27,t15_28,t15_29,t15_30]
theorem level15 : ∀ h∈hosts15, Good 19 10 P 9 15 h := by
  intro h hh
  simp only [hosts15,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h15_0
  · exact h15_1
  · exact h15_2
  · exact h15_3
  · exact h15_4
  · exact h15_5
  · exact h15_6
  · exact h15_7
  · exact h15_8
  · exact h15_9
  · exact h15_10
  · exact h15_11
  · exact h15_12
  · exact h15_13
  · exact h15_14
  · exact h15_15
  · exact h15_16
  · exact h15_17
  · exact h15_18
  · exact h15_19
  · exact h15_20
  · exact h15_21
  · exact h15_22
  · exact h15_23
  · exact h15_24
  · exact h15_25
  · exact h15_26
  · exact h15_27
  · exact h15_28
  · exact h15_29
  · exact h15_30

abbrev t14_0 : Nat := 0x3fc00ff003fc00ff003fc00ff0fc003f000fc003f000fc003f000fc003f00
abbrev c14_0 := certify 10 P 9 14 t14_0 hosts15
def b14_0_0 := c14_0 240 0x81a5706146c06135ac81bf0881bf0c8c8ef48c8ef890299890299c915d24915d2891c3a891c3ac614f44614f485117625117665be74e5be7525f81f25f81f660b57e60b582611c02611c067c57127c57167ff1b67ff1ba812542812546818bc6818bca8ac1a28ac1a68bf52e8bf5328c5bb28c5bb68f8fd28f8fd68ff6568ff65a9129e29129e689f49a89f49e7f24ae7f24b27b8a0a7b8a0e7a567e7a568279effa79effe5eb4ea5eb4ee5b1a465b1a4a59e6ba59e6be59803659803a504a5a504a5e4f16ce4f16d24eb04a4eb04e4b7c2a4b7c2e4b15a64b15aa49e21a49e21e9129e09129d08ff6548ff6448f8fd08f8fc08c5bb08c5ba08bf52c8bf51c8ac1a08ac190818bc4818bb48125408125307ff1b47ff1a47c57107c5700611c00611bf060b57c60b56c5f81f05f81e05be74c5be73c51176051175091c3a691c396915d22915d129029969029868c8ef28c8ee281bf0681bef6614f42614f3281b68681bc368c86728c8c229021169026c69154a2915a5291bb2691c0d66146c2614c7289f48689f4527f249a7f24667b89f67b89c27a566a7a563679efe679efb25eb4d65eb4a25b1a325b19fe59e6a659e672598022597fee504a46504a124f16ba4f16864eb0364eb0024b7c164b7be24b15924b155e49e20649e1d251171a51174e5be7065be73a5f81aa5f81de60b53660b56a611bba611bee7c56ca7c56fe7ff16e7ff1a28124fa81252e818b7e818bb28ac15a8ac18e8bf4e68bf51a8c5b6a8c5b9e8f8f8a8f8fbe8ff60e8ff64291299a9129ce91c35e91c2be915cda915c3a90294e9028ae8c8eaa8c8e0a81bebe81be1e614efa614e5ac079a0799079887984796079507948794479307928792479187914790c79c03da03d903d883d843d603d503d483d443d303d283d243d183d143d0c3d03fffc39fc1d83fd43fd23fd13fd0bfd07fd 0x2cffffe7bbbb7f4e70888901904a0ffffffffff9e9ee184f7ffffffff9e98e184f7fffffffcf4bb0c26cfffffff3d2bc309effffffcf49f0c279dde7fffffe7a6d86134f07777888887ce9fe908efffffffff9731d211dffffffff972ed21167ffffffcb95e908effffffe5c9f484777bcffffffe5cdb48477fffffffe5cbb48459fffffff2e57a423bffffff9727d2116679ffffffcb99e908b3ffffffe5caf48477ffffff2e4fa423bc3ffffff972fd211dffffffcb93e90895fffffff2e59a42377790ffffffe1ce7c0477ffffffffc418f808effffffffc4177808b3ffffffe20afc0477ffffff104fe023bbde7ffffff106de023bffffffff105de022cfffffff882bf011dffffffc413f808b33cffffffe20cfc0459fffffff1057e023bffffff8827f011de1ffffffc417f808effffffe209fc044afffffff882cf0119deef54eeeeeef83e870577ffffff7914c382bbfffffde44d0e0aef0ffffff79174382bbfffffde44d0e0ab3ffffffbc8ae1c156688ffffff7919c382bbfffffde44d0e0ab3ffffffbc8ae1c15dffffffff7917c382a56088ffffff791c4382bbfffffde44d0e0ab3ffffffbc8ae1c15dffffffff7917c382acfffffffff791a4382beb0c887fffffbc8f61c15dfffffde44b0e0aefffffff79154382acfffffffef22f870577ffffffffde4670e0ab3fffffffffde4710e0a9420000bddddbc479bbbbbb873bfffe4444448c77777770e77ffe4444448bb7777770e59ff222222457bbbbbb873bf911111227ddddddc39bdde7f22222246bbbbbbb872bc8444268888888f621a1ddfffffffdde66310d0eefffffff7799744343acfffffeef32b8868777ffffdde64f10d0eb37bcfffffbbccde21a1ddffffffeef32e8868759fffffdde65710d0eefffffbbcc9e21a1dde79fffff77999c4343acfffffeef32b8868777ffffdde64f10d0e9587ffffdde66110d0eefffffbbcc9e21a1d67fffffbbccb221a1d4cccd433332aab33eddd621dfffffff222a63bbac43bffffff222a5dbbac42cfffff91152bddd621dffffc88a93eeeb10eef79ffffc88a9b6eeb10effffffc88a976eeb10b3ffffe4454af7758877ffff222a4fbbac42ccf3ffff911533ddd62167ffffc88a95eeeb10effffe44549f775887787ffff222a5fbbac43bffff911527ddd6212bffffe4454b37758856f77aa66666aaa9ec44304bbfffbbbd096221825dffffeeef42a88860959fffffddde85f110c12efffffffbbbd0ce22182567fffffffbbbd0e2221825b1d96466722e4977b01c0701c07ffa0e80e0380fff81d01c07ffe0e80e0000f8887ddffe09e0380e0380fff41d01c0701fff03a0380fffc1d01c0001f1cd0832a3ca2aaaabbbc451105d555500010c00000000470000000011c00000000470000000011c00000000470eca86421a6 (by decide +kernel)
def b14_0_1 := c14_0 224 0x89f49889f4887f24ac7f249c7b8a087b89f87a567c7a566c79eff879efe85eb4e85eb4d85b1a445b1a3459e6b859e6a8598034598024504a58504a484f16cc4f16bc4eb0484eb0384b7c284b7c184b15a44b159449e21849e208594ce2594cf24e7cf64e7d064ae2524ae26249aec649aed649484249485279bca679bcb6594ce0594cac4e7cf44e7cc04ae2504ae21c49aec449ae9049484049480c79bca479bc70fc0349151049150049151249151691c39491c360915d10915cdc9029849029508c8ee08c8eac81bef481bec0614f30614efc81bc3881be1c8c8c248c8e089026c89028ac915a54915c3891c0d891c2bc614c74614e5860823a60822a5f4eae5f4e9e5ee82a5ee81a5bb40a5bb3fa5b4d865b4d765a19fa5a19ea50e41e50e40e507d9a507d8a4f4a0e4f49fe4baf6a4baf5a80f1fe80f1ee7fbe727fbe627f57ee7f57de7c23ce7c23be7bbd4a7bbd3a7a89be7a89ae8bc1ea8bc1da8a8e5e8a8e4e8a27da8a27ca8f5c8e8f5c7e8f5c7c8f5c488bc1d88bc1a48a8e4c8a8e188a27c88a279480f1ec80f1b87fbe607fbe2c7f57dc7f57a87c23bc7c23887bbd387bbd047a89ac7a89786082286081f45f4e9c5f4e685ee8185ee7e45bb3f85bb3c45b4d745b4d405a19e85a19b450e40c50e3d8507d88507d544f49fc4f49c84baf584baf2460823c6082405f4eb05f4eb45bb40c5bb41050e42050e42480f20080f2047fbe747fbe787c23d07c23d48bc1ec8bc1f08a8e608a8e648f5c908f5c947a89c07a89c47bbd4c7bbd507f57f07f57f48a27dc8a27e05a19fc5a1a005b4d885b4d8c5ee82c5ee8304f4a104f4a14507d9c507da04baf6c4baf70594cf4594cf84e7d084e7d0c4ae2644ae26849aed849aedc49485449485879bcb879bcbc91bb2491aa109154a091438c9021149010008c86708c755c81b684 0x10e0aeffffffffef231870577fffffffbc8ba1c1567ffffff7915c382bbfffffef227870559bde7fffffde46f0e0aeffffffff79174382acffffffef22b870577fffffde44f0e0aef3cffffffbc8ce1c1567ffffff7915c382bbfffffef22787054ac3fffffef230870577fffffde44f0e0ab3ffffffde4590e0abf37794ffffffbc8ffde15dffffffffc2263ef0aeffffffff08977bc2acffffffe112bf78577fffffc224fef0ae7779ffffff089b7bc2bf87fffffffff844f621a1ddfffffffdde66310d0eefffffff7799744343acfffffeef32b8868777ffffdde64f10d0ee7779fffff7799b44343bde3ffffffffdde67d999999e222223bcf38406799999877776f383cc309bc0000000000038ee21a1ddffffdde64b10d0eeffffff7799544343acffffffeef32f8868777fffffffdde66710d0eb3ffffffffdde67110d0e9420000a9bb99a679bbbbb463bffffe44444cc7777768c77fffe44444cbb777768c59fff22222657bbbbb463bff91111327ddddda31bdde7ff2222266bbbbbb462bc84442aaccccccf61c15dffffffde4530e0aeffffff79134382bbc3fffffde45d0e0aeffffff79134382acffffffef22b870559a23fffffde4670e0aeffffff79134382acffffffef22b870577fffffffde45f0e0ad6910ffffff791b4382bbffffffbc8a61c15dfffffef22687057787fffffbc8ba1c15dfffffef226870559ffffffde4570e0aab887fffffbc8ce1c15dffffffde4530e0aeffffff79134382baf1fffffef22f87057ef79ffffffff791ec4343bbffffffbbccb621a1ddfffffeef32a8868759ffffdde64f10d0eeef97ffff7799944343bbfffffdde65510d0eb3ffffbbcc9e21a1d6697ffff77997c4343acffffeef3278868777fffffdde65710d0eef34cbffffbbccde21a1ddfffffeef32a8868759ffffdde64f10d0eb34bffffbbccbe21a1d67ffff77993c4343bbfffffeef32b886874ac12ffffeef3348868759ffffdde64f10d0eeffffffbbccae21a1d67ffffffbbccc221a1df79a865ffffdde67be0bdfffffffe253e0bdfffffffff12ef05b3fffffffffc4cfc176221fffffffe26de0bdfffffffe253e0bdfffffffff12ef05ac43fffffffc4cfc17bfffffffc4a7c17b0ffffffff12ff05bdef3ffffffff313dc309efffffff3d29c309effffffff9e976184d9ffffffffe7a678613b110fffffff3d36c309efffffff3d29c309effffffff9e976184d621ffffffe7a678613dffffffe7a538613d87ffffff9e97e184fbde800000001da77e06efffffffffe231f0377ffffffff88bbc0d67fffffff115f81bbffffffe227f0373bbcfffffff88dbc0dc6222b3ddddbe4738444480c82ccf7776fe946111120320d1f3ddddbfa598444480c83bffcf7776fe98611112032086fff9eeeedfd359ce2ba98d765431041 (by decide +kernel)
theorem h14_0 : Good 19 10 P 9 14 t14_0 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(98,0x1ac5a928398a410c20),(65,0x1ac5a928398a418440)] 6 (merge b14_0_0 b14_0_1))
abbrev t14_1 : Nat := 0x40400ff003fc00ff003fc20fe07c001f0007c001f0007c001f0007c003e00
abbrev c14_1 := certify 10 P 9 14 t14_1 hosts15
def b14_1_0 := c14_1 15 0xfc037c07838780bb40b920b910b908b9029f407520751075087504798005 0x5f3dddde2222200c7fba32e6cd0e5a1303021ef7566d61440041f01c0701c4233c408470000069f113c00170005c0017ffffbe3e426926a05554e51aeca86421a6 (by decide +kernel)
theorem h14_1 : Good 19 10 P 9 14 t14_1 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(98,0x1ac5a928398a410c20),(65,0x1ac5a928398a418440)] 3 b14_1_0)
abbrev t14_2 : Nat := 0x40c00ff003fc00ff003fc20fc07c001f0007c001f0007c001f000f8003e00
abbrev c14_2 := certify 10 P 9 14 t14_2 hosts15
def b14_2_0 := c14_2 16 0x611c187c0ffc0383c330da5403d3816b013f20f110f108f10471207510750875800d 0x24adeef4eeeeef603fb021110000000003dfb72e6b8b29fd6befff8c14ec244d0f5bc45711c4282820047ff2dfe1aeee7410361340701c4462d3ee04fa0041800228002e000bd369fd1d4251aeca86421a6 (by decide +kernel)
theorem h14_2 : Good 19 10 P 9 14 t14_2 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(98,0x1ac5a928398a410c20),(32,0x1ac5a928398a418801),(395,0x1ab62928398a418820)] 4 b14_2_0)
abbrev t14_3 : Nat := 0x41c00ff003fc00ff003fc20f807c001f0007c001f0007c003e000f8003e00
abbrev c14_3 := certify 10 P 9 14 t14_3 hosts15
def b14_3_0 := c14_3 32 0x915c389028ac2ed794300b202e3dce296f9efc03611c3628d5d81937bc611c3c7c1f91c2a278e1844d82c781e311e109e130da6c30dade017704e110e508e5906d886d305d185d145d0c5d801d 0x1e0000000002abfff40065bbc00079e00000000015f6a0009600aa95567f0e0000000002ef57f792e6666aaa9f704ffffb11110b004087fffff91110fd59f4434000000000ca759bc4b9999acc67d5a90885999994ce9fd0000266666aaa9cf7b2e3b7bb84e30efb3355f552125ddf8e58f314f76da23a209a0060f80feadf9061069c8036108ad6cea3f107ffffb00009a8a898a84450005c141c5485c4f01ffff8fff88a0020f80e0000fd2683d951e51aeca86421a6 (by decide +kernel)
theorem h14_3 : Good 19 10 P 9 14 t14_3 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(65,0x1ac5a928398a418440),(32,0x1ac5a928398a418801),(395,0x1ab62928398a418820),(362,0x1ac52d28398a418820)] 4 b14_3_0)
abbrev t14_4 : Nat := 0x43c00ff003fc00ff003fc20f007c001f0007c001f000f8003e000f8003e00
abbrev c14_4 := certify 10 P 9 14 t14_4 hosts15
def b14_4_0 := c14_4 40 0x915a9a90270e8c8c6a915c6e9028e28c8e3e91bad491c08691c26cfc0325c515c50dc560cd30cd28cd24cd18cd14cd0ccd8455605d305d285d245d185d145d0c5d00634c005c62043f203d103d083d05bb20dd10dd08dd03ff07c1 0xf00000000029f0000000000177fff088000000001ef80000000014f80000000000bbfff844000000000f654deeeb65ddddde3faac8445268888888fe0000000000000007ddb973a0aa9277937b0005c001700022b1e813c0041f01c07ffe0e80e0000f8fff684ea89e38c101780083e0380fffc1d01c0001ffffda1226268d2f705ffc158000420000f80003efe087bd04510d31000e13c000002f000000bc734f519164f8000000004b0eca86421a6 (by decide +kernel)
theorem h14_4 : Good 19 10 P 9 14 t14_4 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(98,0x1ac5a928398a410c20),(65,0x1ac5a928398a418440),(32,0x1ac5a928398a418801),(395,0x1ab62928398a418820),(0x1a838cc228480,0x10c5a92d18820398a4)] 3 b14_4_0)
abbrev t14_5 : Nat := 0xc0400ff003fc00ff083f820fe07c001f0007c001f0007c001f0007c003c00
abbrev c14_5 := certify 10 P 9 14 t14_5 hosts15
def b14_5_0 := c14_5 14 0x7c07fc03838780bb40b920b910b9029f407520751075087904798005 0x212888558888887d206c8ba903439684c0c087bdd59b585100107c0701c4233c40c470000069f113c00170005ffffef17909a0000f926a05554e51aeca86421a6 (by decide +kernel)
theorem h14_5 : Good 19 10 P 9 14 t14_5 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(98,0x1ac5a928398a410c20),(65,0x1ac5a928398a418440)] 3 b14_5_0)
abbrev t14_6 : Nat := 0xc0c00ff003fc00ff083f020fc07c001f0007c001f0007c001f000f0003c00
abbrev c14_6 := certify 10 P 9 14 t14_6 hosts15
def b14_6_0 := c14_6 16 0x7c0f611c18fc0383c330da5403d3816b013f40f120f110f10471407520751075800d 0x20000000000000003fc000000000000000813b72e6b8b29fd6bf03f8c14ec244d0f5bc45711c4282820047ff2dfe1aeee7410351340701c4462d3ee44fa0041600228002e000bd369fd214251aeca86421a6 (by decide +kernel)
theorem h14_6 : Good 19 10 P 9 14 t14_6 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(98,0x1ac5a928398a410c20),(32,0x1ac5a928398a418801),(296,0x1ac5a909398a418820)] 4 b14_6_0)
abbrev t14_7 : Nat := 0xc1c00ff003fc00ff083e020f807c001f0007c001f0007c003c000f0003c00
abbrev c14_7 := certify 10 P 9 14 t14_7 hosts15
def b14_7_0 := c14_7 28 0x296f9e1937bc91c2a2915c1e9028ac2ed794611c3c7c1f611c36fc030def884d844d039782d381e311e130da6c30dade08e104e110e5906d305d185d145d0c41801d 0x157910e68019925e1fe50dde32ffccdb4440f0000000025800003c000000000817ffe800cb778000f2a000410cd22210e3f9fef77fffffff791f760196efffffa781ec7c9776699999adda0f22ea0a489e76b52fbfffbffbd04d00007dc0b1f9a4214f49bb3ac847ddf686e862680183feadf9071069c8036108a05ad8747e2780003e8a898a844505071531713ffff900008a0020f80e0000fd2683d951e51aeca86421a6 (by decide +kernel)
theorem h14_7 : Good 19 10 P 9 14 t14_7 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(65,0x1ac5a928398a418440),(32,0x1ac5a928398a418801),(395,0x1ab62928398a418820),(362,0x1ac52d28398a418820)] 4 b14_7_0)
abbrev t14_8 : Nat := 0x1c0c00ff003fc20fc083f020fc07c001f0007c001f0007c001f000e0003800
abbrev c14_8 := certify 10 P 9 14 t14_8 hosts15
def b14_8_0 := c14_8 19 0x7c0ffc03611c18611c1483c330da5403c703d3816b013f816740f120f104714079207940752075800d 0x7f031c000000000040c0b9a5de2222212081e02363f6d5f8dcb7253e07f1829d8489bd9df6101068dee72388a2141410023ff96ff0d690008f7739d39a89a03888c5a7dd09f3c082c04450005ffff7f86a000bd369fd254251aeca86421a6 (by decide +kernel)
theorem h14_8 : Good 19 10 P 9 14 t14_8 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(98,0x1ac5a928398a410c20),(329,0x1ac5a548398a418820),(296,0x1ac5a909398a418820)] 4 b14_8_0)
abbrev t14_9 : Nat := 0x1c1c00ff003fc20f8083e020f807c001f0007c001f0007c0038000e0003800
abbrev c14_9 := certify 10 P 9 14 t14_9 hosts15
def b14_9_0 := c14_9 30 0x1b050e611c3c91c2a2fc03611c368c8e0881be1c206d042b3cf07c1f0def844d039b82d381e341e121e130da6c30dade40e520e5c06da06d605d445d245d0c410f9f04e1801d 0x18bf7c000000004390268107ffffffff7920400000000000000040a4bbbdde2222140081b449fffddddec007be0000000000019dfa000032dde0003cf000000000001959fc42219a4440007f5ef646a2ad682bfdfffff8077a09adfd8fcd290a7c4dd9d4423eefb437431340041f01fd5bf21020d39006c21143403aab804f0005c141c550544f01ffff880008b0240001f00004202fee03f0146021ed1f10d027fdd0e24faeca86421a6 (by decide +kernel)
theorem h14_9 : Good 19 10 P 9 14 t14_9 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(65,0x1ac5a928398a418440),(32,0x1ac5a928398a418801),(329,0x1ac5a548398a418820),(296,0x1ac5a909398a418820)] 4 b14_9_0)
abbrev t14_10 : Nat := 0x3c0c00ff083f020fc083f020fc07c001f0007c001f0007c001f000c0003000
abbrev c14_10 := certify 10 P 9 14 t14_10 hosts15
def b14_10_0 := c14_10 17 0xfc037c0f611c18611c1483c330da5403c703d3816b013f816740f10871047140794075800d 0x18000000000000f79fffffffffffffff0140f034f6e5cd71653fa50e0ff1829d8489bd9df6101068dee72388a2141410023ff96ff0d690008f7739d39a89a223167f762780003f3c082c0445fffffe1ad369fd294251aeca86421a6 (by decide +kernel)
theorem h14_10 : Good 19 10 P 9 14 t14_10 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(98,0x1ac5a928398a410c20),(362,0x1ac52d28398a418820),(329,0x1ac5a548398a418820)] 4 b14_10_0)
abbrev t14_11 : Nat := 0x3c1c00ff083e020f8083e020f807c001f0007c001f0007c0030000c0003000
abbrev c14_11 := certify 10 P 9 14 t14_11 hosts15
def b14_11_0 := c14_11 41 0x611c3c611c38611c2c7c1f611c36611c2a611c2691c2a2fc033f0f0def3f170df73f1b0dfb844d8455406d4075407930d93430d92430d93082d382cb82c781e341e130da6c30da5430dade30dad2017730cf6a40e940e50c418459399f04e1801d 0xf05f0057ffffffffffff089ef00000000000000040f009f037ffffffffffffde47f8000000000000001fddb971a8aa0675c77f53953833df56356422a9ca9c19feab1ab21154e54e0cf0878077a09bc000000045e1f76778226f0000000117f80000008a4e7ebb3b08a7f8000435fffe12877f3174849ffe0001affffff0d776da23a209a0020ffab7e42441ffe012d38f06d2117fff84ad6bea40107e952037589b3bf6e6dc45fffffe1a8a8384a8c89f7e447c0845f50190fb113e065c25c10d027fdd0e24faeca86421a6 (by decide +kernel)
theorem h14_11 : Good 19 10 P 9 14 t14_11 := growS level15 (certifyS [(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(362,0x1ac52d28398a418820),(329,0x1ac5a548398a418820),(296,0x1ac5a909398a418820)] 4 b14_11_0)
abbrev t14_12 : Nat := 0x7c0c20fc083f020fc083f020fc07c0c1f0307c0c1f0307c0c1f03083f020fc
abbrev c14_12 := certify 10 P 9 14 t14_12 hosts15
def b14_12_0 := c14_12 240 0x8f8f908c8eb08c8eac8c5b708bf4ec8ac16081bec481bec0818b848125007ff1747c56d091f6d691c39a91c396915d16915d129129d690298a9029868ff64a8f8fc68c8ee68c8ee28c5ba68bf5228ac19681befa81bef6818bba8125367ff1aa7c570691f6a691f6a291c366915ce29029568c8eb281bec679bcac79efe879efec7a566c7a56707a89ac7b89f87b89fc7bbd387c23bc7f249c7f24a07f57dc7fbe6080f1ec89f48889f48c8a27c88a8e4c8bc1d88f5c7c81b68c8c867890211c9154a891bb2c91ee6891ee6c91f6dc91f6d891c39c915d1890298c8c8ee881befc79bca679bcaa79efe67a566a7b89f67f249a89f48681a5768c756290100691439291aa1691dd5291dd5689f4507f24647b89c07a563479efb079bc7479bc7091dd5091aa1491aa1091439091438c9110509010049010008fdcc48f76408c75608c755c8c42208bdb9c8aa81081a57481a570817234810bb07fd8247c3d8079bca46135b06135ac610270609bec5f68605bcdbc50fdd07c0f83f370f970f568f968f564f964f560fd58f958f554f954f550fd4cf94cf548fd44fd7c71787938f9787538f5747934f9747534f5707d30fd6c792cf96c752cf5687d28fd647d24fd3c795c791cf93c755c751cf5387d587d18fd347d547d14fd2c7d1c7d4c7d0cfd71f169f165f161f961f559f155f139f135f151f931f951f531f54df12df11df149f929f919f949f529f519f545f925f915f90df945f525f515f50df578f174f16cf15cf13cf141fd21fd11fd09fd05fde3f1d3f1cbf1c7f1c3f9c3f5b3f1abf1a7f1a3f9a3f59bf197f193f993f58ff18bf98bf587f987f583fd7c3d 0xef0400000048bfc0d7fffffe811f8000000004f2c000000000b256c4400000048d7c0d7fffffe811f8000000004f2c000000000b2940000000000c7f99cb79110f7910f77fffffc8127808efffffff1051e0223fffffdc09619c00000060b7c0447fffffb812cb0000000014cab08000000c18f8088ffffff7025960000000029a50000000002da45110000001835f0111fffffee04b2c00000000534a0000000005b68000000000063cb32ddde113319f82fffffff808ad0000000027f0000000000ae580000000001852800000000001adf30e66a221e9199eeffffff9024f011dffffffe20a3c0447fffffb812c338000000c16f8088ffffff702596000000002995610000001831f0111fffffee04b2c00000000534a0000000005b48a22000000306be0223fffffdc0965800000000a694000000000b6d00000000000c6c8d555a6669954e7c00000000000c74800000000018780000000002c8700000000299ffffff6025a5098d02eeee599998b8ffc17ffffffc012438000000014cb00000000016d2800000000018da000000000001adfa08887ffffa389ef82fffffff8024870000000029960000000002da5000000000031b40000000000035a87fffe7bbbec00efc00000000000656800000000017f8000000000572c00000000a2ffffffd0126184e7e8888399a43dc776800000000000d34800000000018780000000002c8700000000299ffffff6025c3098aaab4443f0ec35bffffff4049a42347fffffcb946908fffffff0049de00000005cb34847ffffff802487000000002986710000001731d211ffffffe00921c00000000a658000000000b6cd8440000005cd74847ffffff8024870000000029960000000002dc3000000000031cfaae5da66667a20ff44444bbbbb8401c4384c111110602496000000005168000000000b348000000000187800000000000349099987777789939eeeef111110ef071ceddb646235a0c6f83fffffe1af0000010f7fffff86bbffc0043dfffffe1adffffff221fe00201021ffffff0d77ff80087bfffffc35bfffffe4431dffe01022ffffff0d6ffffff910ffffffff88b5e00224244dbfe40003bc001bfff1fe1ae000deffe9010f70006fffc7f86b800377fffc7c887800363bffa42045c001bfff1fe1ae000ddffff1f221e000dfffff8ff1170006f477fed0489bc001dc001bffd3fe1af000770006efffe9f910f8003b80037ffffa7fc45e000ee000dfffffe9ff137f82b8041dc001b9eec66c498a2007801e0018056000013affc00b400fe00a801fff300a40017fe00128002ebfb402d0005c0017ff18052000b8002ff800250005c0017dfc00168002e000b8002ff400250005c00170005fffe3ae5889a000013801e00000178002e3cfbf866000b8002e000b8002e3337541f24a60000001b80000006e0000001b88888886e03ceeeeee0f4000000370000000dc4444443701ef7777707a0000001b88888886e03eeeeeee0f44444443701fffffff87a03888888807eeef0000045975306421a6 (by decide +kernel)
def b14_12_1 := c14_12 240 0x9021168fedda8f87568c86768c86728c53368becb28ab92681b68a81b68681834a811cc67fe93a7c4e968f5c468bc1a28a8e168a279289f45689f45280f1b67fbe2a7f57a67f246a7f24667c23867bbd027b89c67b89c27a89767a563a7a563679efb679efb279bc7691f41891c0dc91c0d8915a58915a549127189026cc9026c88ff38c8f8d088c8c288c8c248c58e88bf2648abed881bc3c81bc388188fc8122787feeec7c54489129988ff60c8f8f888f5c4c8f5c488c5b688bf4e48bc1a88bc1a48ac1588a8e1c8a8e188a27988a279489f458818b7c8124f880f1bc80f1b87ff16c7fbe307fbe2c7f57ac7f57a87f246c7c56c87c238c7c23887bbd087bbd047b89c87a897c7a89787a563c79efb891f5fe91c2c291c2be915c3e915c3a9128fe9028b29028ae8ff5728f8eee8c8e0e8c8e0a8c5ace8bf44a8ac0be81be2281be1e818ae281245e7ff0d27c562e91c35e915cda91299e91299a90294e8ff6128ff60e8f8f8e8f8f8a8f5c4e8c8eaa8c5b6e8c5b6a8bf4ea8bf4e68bc1aa8ac15e8ac15a8a8e1e8a279a81bebe818b82818b7e8124fe8124fa80f1be7ff1727ff16e7fbe327f57ae7c56ce7c56ca7c238e7bbd0a7a897e91f60491f60091c2c4915c409028b48c8e1081be2491c394915d109129d49129d09029848ff6488ff6448f8fc48f8fc08f5c848c8ee08c5ba48c5ba08bf5208bf51c8bc1e08ac1948ac1908a8e548a27d081bef4818bb8818bb481253481253080f1f47ff1a87ff1a47fbe687f57e47c57047c57007c23c47bbd407a89b479efee7a56727a89ae7a89b27b89fe7bbd3a7bbd3e7c23be7c23c27c56fe7f24a27f57de7f57e27fbe627fbe667ff1a280f1ee80f1f281252e818bb289f48e8a27ca8a27ce8a8e4e8a8e528ac18e8bc1da8bc1de8bf51a8c5b9e8f5c7e8f5c828f8fbe8ff6429129ce81bc3e8c8c2a9026ce915a5a91c0de91f41a91f41e91f6a091c36491c360915ce0915cdc9129a09029549029508ff614 0x23fffffdc0965800000000a6558400000060c7c0447fffffb812cb0000000014d280000000016d22888000000c1af8088ffffff7025960000000029a50000000002db4000000000031e5996eef08998cfc0000000000b7c0000000005568000000013fffffff80472c2346f77ffffffa9a78000000000aad0000000027fffffff008e58477cefffffff530b4000000009fffffffc02396110d7ffffffea5bffffffe011cb0895ffffffb52996115fffffea04bfe9999a4443dec73edffffff2049e023bffffffc41478088ffffff7025867000000182df0111fffffee04b2c00000000532ac20000003063e0223fffffdc0965800000000a694000000000b69144400000060d7c0447fffffb812cb0000000014d280000000016da000000000018f2ccb777844cc67e00000000053e0000000026bffffff408fc07eef7ffffffa1778000000009affffffd023f01eccfffffff42bbffffff408fc07efffffff109fc079ffffff6049df33800000110d3c000000004d7fffffe811f80f667ffffffa15dffffffa047e03f7ffffff884fe03cffffffb02486bc0000004431bffffff408fc07efffffff109fc079ffffff60492b6000000285be03cffffffb024a50000000029fe888954443de663ddffffff2049e023bffffffc41478088ffffff7025867000000182df0111fffffee04b2c00000000532ac20000003063e0223fffffdc0965800000000a694000000000b69144400000060d7c0447fffffb812cb0000000014d280000000016da000000000018f2ccb777844cc67e000000004bffffffe022b41fbbffffffe655ffffffe022b41ecffffffd327b41fffffffc023b334000000ccbfffffffc045683d9ffffffa64f683fffffff8047de0000000995da0fffffffe011cb000000002886bc20000003335fffffff0115a0f67fffffe993da0fffffffe011f780000002657683fffffff80472c00000000a256c40000004cc6d07fffffff008e580000000145280000000016ff3bc1fa221ef2a9ef82fffffff8024870000000029960000000002da5000000000031b40000000000035d5552eef0893ccfc0000000097ffffffc045683f77ffffffccabffffffc045683d9ffffffa64f683fffffff80476668000001997fffffff808ad07b3ffffff4c9ed07fffffff008fbc000000132bb41fffffffc0239600000000510d784000000666bffffffe022b41ecffffffd327b41fffffffc023ef00000004caed07fffffff008e580000000144ad88000000998da0fffffffe011cb0000000028a50000000002ddf6bc82fffff2333df0000000025fffffff0115a0fddfffffff32afffffff0115a0f67fffffe993da0fffffffe011d99a000000665fffffffe022b41ecffffffd327b41fffffffc023ef00000004caed07fffffff008e58000000014435e1000000199afffffff808ad07b3ffffff4c9ed07fffffff008fbc000000132bb41fffffffc0239600000000512b620000002663683fffffff80472c00000000a294000000000b7ab39743e05c721c7800000000000cad00000000002ff0000000000ae580000000145ffffffa024c309b7ffffde4199871d7a2225dde10e71af81bbffffffc44de06bffffff408ecd000000122bf035ffffffa0476ecd7362ba98105442 (by decide +kernel)
def b14_12_2 := c14_12 112 0x91c0d6915a529127169127129026c68ff38a8ff3868f8d068f8d028f59c68c8c228c58e68c58e28bf2628bf25e8bbf228abed68abed28a8b968a251281bc368188fa8188f681227681227280ef367feeea7feee67fbbaa7f55267c54467c54427c21067bba827a86f69128f68ff56a8f8ee68f5baa8f5ba68c5ac68bf4428bc1068bc1028ac0b68a8d7a8a8d768a26f68a26f289f3b6818ada81245680f11a80f1167ff0ca7fbd8e7fbd8a7f570a7f57067f23ca7c56267c22ea7c22e67bbc667bbc627b89267a88da7a88d67a559a79ef1691c2bc915c389128fc9128f89028ac8ff5708ff56c8f8eec8f8ee88c8e088c5acc8c5ac88bf4488bf4448ac0bc8ac0b881be1c818ae0818adc81245c8124587ff0d07ff0cc7c562c7c56288f5bac8bc1088a8d7c8a26f880f11c7fbd907f570c7c22ec7bbc687a88dc91ee6691bb2a91bb269154a69154a291216690211a 0xf0000000025fffffff00490e13d7fffffff92afffffff00490e130dfffffef2530e133fffffec04b6338000004c97fffffff8024870986ffffff792987099ffffff6025956000000192d87099ffffff6025a50000000029ed58800000264cfffffffc0124384c37fffffbc94c384cffffffb012cab0000000c96c384cffffffb012d28000000014d2288000000c98c384cffffffb012d28000000014da00000000016d4d3b5dde113b9af80000000014f8000000009affffffd023f01fbbdffffffe85de0000000026bffffff408fc07b33ffffffd0aeffffffd023f01fbffffffc427f01e7fffffd81277cce0000004434f00000000135ffffffa047e03d99ffffffe8577fffffe811f80fdffffffe213f80f3fffffec0921af000000110c6ffffffd023f01fbffffffc427f01e7fffffd8124ad8000000a16f80f3fffffec0929400000000a7fa22255110f7998f7c0000000097ffffffc0124384f5fffffffe4abffffffc0124384c37fffffbc94c384d8e1fffffff25fffffffe00921c261bfffffde4a61c2657ffffffde4b61c27b610fffffff933fffffff00490e130dfffffef2530e132bffffffef25b0e1349fffffffef2630e135510f777843486b6800000000017f8000000000572c00000000a21afd400000000d7c0000000002b9600000000512b6a00000000632c00000000a294000000000b7fcef07e8887bcaa7dbfffffe4093c0477ffffff8828f0111fffffee04b0ce000000305bbedcb1a97654328042 (by decide +kernel)
theorem h14_12 : Good 19 10 P 9 14 t14_12 := growS level15 (certifyS [(423,0xec5a928698a418820),(230,0x1ac5a92831ca418820),(197,0x1ac5a928394c418820),(164,0x1ac5a9283988518820),(131,0x1ac5a928398a320820),(98,0x1ac5a928398a410c20)] 6 (merge b14_12_0 (merge b14_12_1 b14_12_2)))
def hosts14 : List Nat := [t14_0,t14_1,t14_2,t14_3,t14_4,t14_5,t14_6,t14_7,t14_8,t14_9,t14_10,t14_11,t14_12]
theorem level14 : ∀ h∈hosts14, Good 19 10 P 9 14 h := by
  intro h hh
  simp only [hosts14,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h14_0
  · exact h14_1
  · exact h14_2
  · exact h14_3
  · exact h14_4
  · exact h14_5
  · exact h14_6
  · exact h14_7
  · exact h14_8
  · exact h14_9
  · exact h14_10
  · exact h14_11
  · exact h14_12

abbrev t13_0 : Nat := 0xff003fc00ff003fc00ff07c001f0007c001f0007c001f0007c001f00
abbrev c13_0 := certify 10 P 9 13 t13_0 hosts14
def b13_0_0 := c13_0 240 0x514a78eeab03baaa0d1d5e347558c8398320e40c5056314139706985c19f95394654e4b149f80527d9946c3e51b090fd1503f44d8f378a3cddc0f04483c10b8d6a3835a878d36f634db70c9d30327459706a15c1a655394f54e51d49f89527e0546c4751b0fcfd1593f4544f37933cde2cf04513c1124d6a4135a8e4d36ff34dbdcc9d393274c57ed415fb49d7537b5d4d85720395c807d5862956183d552e7554b354b92152e41d01e33407864feaf13fab5cf512b3d4444d83d9360efd7ed4a5fb509753845d4df1720425c80e9586325618a9552f0554ba14b92a52e48901e3c4078d0feafa3fabc8f51343d44b0d83e2360f697ed4d5fb52d753875d4e15720455c810d586355618cd552f3554bc54b92d52e4ad01e3f4078f4feafd3fabecf51373d44d4d83e5360f8cc9d3a3274f0d370034dc08d6a4235a910f04523c1150f37943cde58fd15a3f457146c4851b12949f8a527e315395054e549706a25c1a9183a0960e6e5806c76019dd76d015db2c559faf567d7d037b940dda583a2460e829806e2601b2176d1c5db40959fca567ec1037d440dee90367640dda159e6c567d7976bbe5db2c1805846019d9838c660e6e183a2d60e895806eb601b8d76d255db47559fd3567f2d037dd40df550339d40d9d559b935679ad768e55daef5802ab60160d835ed60e31583a3060e8b9806ee601bb176d285db49959fd6567f51037e040df7902b1240ce7159308566e497605a5da3917fa20600aa982d6260d7b0c5057314164c8399320e6cd1d5f347584eeab13baacd452a7514aa5f00d86d5861b49186d6c61b5c303cd07990f311e583ca87948f261e4a3c8c79c07b40f641ec43d607aa0f521e983d287a30f41ffc3fd47fa4ff45fe87fd 0x1dffffffffde4630e0aeffffffff79174382acffffffef22b870577fffffde44f0e0afeeef3fffffef2398868777ffffff77996c4343bbfffffdde65510d0eb3ffffbbcc9e21a1dddf2ffffeef3328868777fffffbbccaa21a1d67ffff77993c4343acd2ffffeef32f8868759ffffdde64f10d0eeffffffbbccae21a1dfbbc65ffffdde6730e0aefffffffef22d870577ffffffbc8aa1c1567fffff7913c382bbbe5fffffde4650e0aefffffff79154382acfffffef227870559a5fffffde45f0e0ab3fffffbc89e1c15dfffffff7915c382bf778cbfffffbc8e621a1ddfffffdde65310d0eefffff7799344343bbc3ffffdde65d10d0eefffff7799344343acfffffeef32b8868759a23ffffdde66710d0eefffff7799344343acfffffeef32b8868777ffffffdde65f10d0efcd221ffffeef339870577ffffff7914c382bbfffffde44d0e0aef0ffffff79174382bbfffffde44d0e0ab3ffffffbc8ae1c156688ffffff7919c382bbfffffde44d0e0ab3ffffffbc8ae1c15dffffffff7917c382bf34887fffffbc8e7c17bfffffffc4a7c17bffffffe24de0bde1fffffff12ef05efffffff893782d9fffffffe257e0b6688fffffff899f82f7ffffffc49bc16cffffffff12bf05efffffffffc4bfc17334887fffffcc0e6d027bffffffd30a6d027bfffffe984d6813de1ffffff4c2eb409effffffa6135a04d9ffffffe985768136688ffffffa619da04f7fffffd309ad026cfffffff4c2bb409effffffffd30bed026cd2220000000d3788860977fff777a12c44304bbffffddde855110c12b3fffffbbbd0be221825dfffffff777a19c44304bf04443fffbbbd0e621a1ddffffdde64b10d0eeffffff7799544343acffffffeef32f8868777fffffffdde66710d0e960000a9bb99a671bbbbb463bffffe44444cc7777768c77fffe44444cbb777768c59fff22222657bbbbb463bff91111327ddddda3160000955666666730e0aefffffef225870577ffffffbc8aa1c1567fffffff7917c382bbffffffffef23387054b00005eeeede238ddddddc39dffff222222463bbbbbb873bfff22222245dbbbbbb872cff91111122bddddddc39dfc88888913eeeeeee1cb000049a22222239f05efffffff125f05effffffff895782d9ffffffffe25fe0bdffffffffff899f82cafffffffffff138ddddddde41dfff2222222263bbbbbbbc83bff222222225dbbbbbbbc82cf911111112bddddddde41dc888888893eeeeeeef208000049111105039b409effffff4c25b409efffffffa6155a04d9fffffffe985f6813dfffffffffa619da04d822220000001a6f55555e66667bbce3084087aaaa86665ff4838b409cba123392a366b580e0380fff81d01c07ffe0e80e0000f8887de7fe89e0380e03ffe0740701fff83a0380003e49a10654794400000000470000000011c00000000470000000011c00000000470eca86421a6 (by decide +kernel)
def b13_0_1 := c13_0 13 0x186d6a61b56a8a53aa29419dd54e775469a3aaa68e9d99071e641ba98a09a62819a8a54c 0x164450f3dddcaba733775e184446a8ce221a1ddfffffffdde66310d0eefffffff7799744343acfffffeef32b8868777ffffdde64f10d0efeeef3ffffeef339adcba98765432103d (by decide +kernel)
theorem h13_0 : Good 19 10 P 9 13 t13_0 := growS level14 (certifyS [(230,0xc5a92831ca418820),(197,0xc5a928394c418820),(164,0xc5a9283988518820),(131,0xc5a928398a320820),(98,0xc5a928398a410c20),(65,0xc5a928398a418440)] 6 (merge b13_0_0 b13_0_1))
def hosts13 : List Nat := [t13_0]
theorem level13 : ∀ h∈hosts13, Good 19 10 P 9 13 h := by
  intro h hh
  simp only [hosts13,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl
  · exact h13_0


theorem table : ∀ i j : Fin 13, bit t13_0 i.val j.val=true ∨
    (i.val < 8 ∧ j.val < 8) ∨ (8 ≤ i.val ∧ 8 ≤ j.val) := by decide

end OMA.TriangleCover

open OMA.TriangleCover in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro C ht _ alpha ha hb
  rcases h13_0 C ht (Fin.castLEEmb (by decide : 13 ≤ 19)) (by
    intro i j adj
    rcases table i j with h | ⟨x,y⟩ | ⟨x,y⟩
    · exact h
    · exact absurd adj (ha _ _ x y)
    · exact absurd adj (hb _ _ x i.isLt y j.isLt)) with found | ⟨g,free⟩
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
