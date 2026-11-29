import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm

/-! Kernel-checked bit-packed resolution refutation for R(5,5) 75-var SAT leaves on Fin 17. -/

namespace OMA.R55

def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv

private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w

private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0

private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']

def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none

private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp

theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub

def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)

def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)

def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩

private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _

private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩

def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)

def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []

private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2

private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)

def BitStream.take (k chunkBits : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    if k ≤ rem then
      some (Nat.land cur (Nat.sub (Nat.shiftLeft 1 k) 1), .mk (Nat.shiftRight cur k) (rem - k) chunks)
    else
      match chunks with
      | [] => none
      | w :: ws =>
        let need := k - rem
        let hi := Nat.land w (Nat.sub (Nat.shiftLeft 1 need) 1)
        some (Nat.lor cur (Nat.shiftLeft hi rem), .mk (Nat.shiftRight w need) (chunkBits - need) ws)

def BitStream.takeLen (chunkBits : Nat) (st : BitStream) : Option (Nat × BitStream) :=
  match st.take 5 chunkBits with
  | none => none
  | some (k, st1) =>
    if Nat.beq k 31 then
      match st1.take 8 chunkBits with
      | none => none
      | some (e, st2) => some (31 + e, st2)
    else some (k, st1)

def runChain (tokBits chunkBits : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) : Nat → Option ((Nat × Nat) × BitStream)
  | 0 => some (acc, st)
  | k + 1 =>
    match st.take tokBits chunkBits with
    | none => none
    | some (sl, st1) =>
      match resStep acc (t.get sl) with
      | none => none
      | some acc' => runChain tokBits chunkBits t st1 acc' k

private lemma runChain_sound {a : Nat → Bool} {tokBits chunkBits : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ k st acc res st', validCl a acc →
      runChain tokBits chunkBits t st acc k = some (res, st') → validCl a res
  | 0, _, acc, res, _, hacc, h => by
    simp only [runChain, Option.some.injEq] at h
    have heq : acc = res := congrArg Prod.fst h
    exact heq ▸ hacc
  | k + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.take tokBits chunkBits with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨sl, st1⟩
      rw [hnext] at h
      dsimp only at h
      cases hres : resStep acc (t.get sl) with
      | none => rw [hres] at h; cases h
      | some acc' =>
        rw [hres] at h
        have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
        exact runChain_sound ht k st1 acc' res st' hacc' h

def runSteps (tokBits chunkBits : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.take tokBits chunkBits with
    | none => false
    | some (dst, st1) =>
      match st1.takeLen chunkBits with
      | none => false
      | some (clen, st2) =>
        match st2.take tokBits chunkBits with
        | none => false
        | some (h0, st3) =>
          match runChain tokBits chunkBits t st3 (t.get h0) clen with
          | none => false
          | some ((p, n), st4) =>
            match Nat.beq p 0, Nat.beq n 0 with
            | true, true => true
            | _, _ => runSteps tokBits chunkBits (t.set dst (p, n)) st4 s

theorem runSteps_sound {a : Nat → Bool} {tokBits chunkBits : Nat} :
    ∀ steps t st, t.All (validCl a) →
      runSteps tokBits chunkBits t st steps = true → False
  | 0, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, ht, h => by
    unfold runSteps at h
    cases h1 : st.take tokBits chunkBits with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dst, st1⟩; rw [h1] at h; dsimp only at h
      cases h2 : st1.takeLen chunkBits with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨clen, st2⟩; rw [h2] at h; dsimp only at h
        cases h3 : st2.take tokBits chunkBits with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨h0, st3⟩; rw [h3] at h; dsimp only at h
          cases h4 : runChain tokBits chunkBits t st3 (t.get h0) clen with
          | none => rw [h4] at h; cases h
          | some p4 =>
            rcases p4 with ⟨⟨p, n⟩, st4⟩; rw [h4] at h; dsimp only at h
            have hcl : validCl a (p, n) := runChain_sound ht clen st3 (t.get h0) (p, n) st4 (t.get_all ht h0) h4
            cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
            · rw [hb1, hb2] at h; exact runSteps_sound s _ st4 (t.set_all ht dst (p, n) hcl) h
            · rw [hb1, hb2] at h; exact runSteps_sound s _ st4 (t.set_all ht dst (p, n) hcl) h
            · rw [hb1, hb2] at h; exact runSteps_sound s _ st4 (t.set_all ht dst (p, n) hcl) h
            · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
              have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
              obtain ⟨v, hv⟩ := hcl.2
              rw [hc1, hc2] at hv
              simp at hv

private lemma validCl_agree {a a' : Nat → Bool} {nv : Nat} {c : Nat × Nat}
    (hv : validCl a c) (hb : allBitsBelow nv c) (hagree : ∀ v < nv, a' v = a v) :
    validCl a' c := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨v, hw⟩ := hv.2
  refine ⟨v, ?_⟩
  rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left; exact ⟨hp, by rw [hagree v (hb v (Or.inl hp)), ha]⟩
  · right; exact ⟨hn, by rw [hagree v (hb v (Or.inr hn)), ha]⟩

private lemma land_bit_zero_of_ne {u v : Nat} (hne : u ≠ v) : bit u &&& bit v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_bit, testBit_bit, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]

private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp

private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)

def symEb10 (m i j : Nat) : Bool :=
  if i < j then m.testBit (j * (j - 1) / 2 + i)
  else if j < i then m.testBit (i * (i - 1) / 2 + j)
  else false

def edgeStatus (g u v : Nat) : Nat :=
  if u == 0 then (if v < 7 then 1 else 0)
  else if v < 7 then (v - 1) * (v - 2) / 2 + (u - 1) + 2
  else if u < 7 then 15 + (u - 1) * 10 + (v - 7) + 2
  else if g.testBit ((v - 7) * (v - 8) / 2 + (u - 7)) then 0 else 1

def symEdgeStatus (g u v : Nat) : Nat :=
  if u < v then edgeStatus g u v else edgeStatus g v u

def edgesA : List (Nat × Nat) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)]

def fin17 (x : Nat) : Fin 17 := ⟨x % 17, Nat.mod_lt _ (by omega)⟩

def aOf (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj] (k : Nat) : Bool :=
  if k < 15 then
    let p := edgesA.getD k (0, 0)
    decide (H.Adj (fin17 (1 + p.1)) (fin17 (1 + p.2)))
  else if _h : k < 75 then
    let a := (k - 15) / 10
    let w := (k - 15) % 10
    decide (H.Adj ⟨1 + a, by omega⟩ ⟨7 + w, by omega⟩)
  else false

private lemma edgesA_lookup_tab :
    ∀ u v : Fin 7, 0 < u.1 → u.1 < v.1 →
      (v.1 - 1) * (v.1 - 2) / 2 + (u.1 - 1) < 15 ∧
      edgesA.getD ((v.1 - 1) * (v.1 - 2) / 2 + (u.1 - 1)) (0, 0) = (u.1 - 1, v.1 - 1) := by
  decide

private lemma edgeStatus_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {u v : Nat} (huv : u < v) (hv : v < 17) :
    let st := edgeStatus g u v
    (st = 0 → ¬ H.Adj ⟨u, by omega⟩ ⟨v, hv⟩) ∧
    (st = 1 → H.Adj ⟨u, by omega⟩ ⟨v, hv⟩) ∧
    (∀ k, st = k + 2 → k < 75 ∧ (aOf H k = true ↔ H.Adj ⟨u, by omega⟩ ⟨v, hv⟩)) := by
  unfold edgeStatus
  by_cases hu0 : u = 0
  · subst hu0
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hv7 : v < 7
    · simp only [hv7, ↓reduceIte]
      refine ⟨(fun h => by cases h), fun _ => ?_, fun k hk => by omega⟩
      have hsub := hN0 ⟨v - 1, by omega⟩
      have hv' : (⟨1 + (v - 1), by omega⟩ : Fin 17) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
      have hz : (0 : Fin 17) = ⟨0, by omega⟩ := rfl
      rw [← hz, ← hv']; exact hsub
    · simp only [hv7, ↓reduceIte]
      refine ⟨fun _ => ?_, (fun h => by cases h), fun k hk => by omega⟩
      have hsub := hW0 ⟨v - 7, by omega⟩
      have hv' : (⟨7 + (v - 7), by omega⟩ : Fin 17) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
      have hz : (0 : Fin 17) = ⟨0, by omega⟩ := rfl
      rw [← hz, ← hv']; exact hsub
  · have hbu : (u == 0) = false := beq_false_of_ne hu0
    simp only [hbu, Bool.false_eq_true, ↓reduceIte]
    by_cases hv7 : v < 7
    · simp only [hv7, ↓reduceIte]
      have htab := edgesA_lookup_tab ⟨u, by omega⟩ ⟨v, hv7⟩ (by dsimp; omega) huv
      dsimp only at htab
      refine ⟨fun h => by omega, fun h => by omega, fun k hk => ?_⟩
      have hk_eq : k = (v - 1) * (v - 2) / 2 + (u - 1) := by omega
      subst hk_eq
      refine ⟨by omega, ?_⟩
      unfold aOf
      rw [if_pos htab.1]; dsimp only
      rw [htab.2, decide_eq_true_eq]
      have hu' : fin17 (1 + (u - 1)) = ⟨u, by omega⟩ := Fin.ext (by dsimp [fin17]; omega)
      have hv' : fin17 (1 + (v - 1)) = ⟨v, hv⟩ := Fin.ext (by dsimp [fin17]; omega)
      rw [hu', hv']
    · simp only [hv7, ↓reduceIte]
      by_cases hu7 : u < 7
      · simp only [hu7, ↓reduceIte]
        refine ⟨fun h => by omega, fun h => by omega, fun k hk => ?_⟩
        have hk_eq : k = 15 + (u - 1) * 10 + (v - 7) := by omega
        have hk15 : ¬ (k < 15) := by omega
        have hk75 : k < 75 := by omega
        refine ⟨hk75, ?_⟩
        unfold aOf
        rw [if_neg hk15, dif_pos hk75, decide_eq_true_eq]
        have hu' : (⟨1 + (k - 15) / 10, by omega⟩ : Fin 17) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
        have hv' : (⟨7 + (k - 15) % 10, by omega⟩ : Fin 17) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
        rw [hu', hv']
      · simp only [hu7, ↓reduceIte]
        have hw := hW ⟨u - 7, by omega⟩ ⟨v - 7, by omega⟩ (by dsimp; omega)
        dsimp only at hw
        have hu' : (⟨7 + (u - 7), by omega⟩ : Fin 17) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
        have hv' : (⟨7 + (v - 7), by omega⟩ : Fin 17) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
        have hsub1 : v - 7 - 1 = v - 8 := by omega
        rw [hu', hv', hsub1] at hw
        cases htb : g.testBit ((v - 7) * (v - 8) / 2 + (u - 7))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨(fun h => by cases h), fun _ => hw.mpr htb, fun k hk => by omega⟩
        · simp only [↓reduceIte]
          refine ⟨(fun _ hadj => by rw [hw.mp hadj] at htb; cases htb), (fun h => by cases h), fun k hk => by omega⟩

private lemma symEdgeStatus_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {u v : Nat} (hu : u < 17) (hv : v < 17) (hne : u ≠ v) :
    let st := symEdgeStatus g u v
    (st = 0 → ¬ H.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∧
    (st = 1 → H.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∧
    (∀ k, st = k + 2 → k < 75 ∧ (aOf H k = true ↔ H.Adj ⟨u, hu⟩ ⟨v, hv⟩)) := by
  unfold symEdgeStatus
  by_cases huv : u < v
  · simp only [huv, ↓reduceIte]
    exact edgeStatus_sound hN0 hW0 hW huv hv
  · have hvu : v < u := by omega
    simp only [huv, ↓reduceIte]
    have h := edgeStatus_sound hN0 hW0 hW hvu hu
    refine ⟨fun h0 hadj => h.1 h0 ((H.adj_comm _ _).mp hadj), fun h1 => (H.adj_comm _ _).mp (h.2.1 h1), fun k hk => ?_⟩
    obtain ⟨hlt, hiff⟩ := h.2.2 k hk
    exact ⟨hlt, hiff.trans (H.adj_comm _ _)⟩

def bitsToListAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, idx, m =>
    let rest := bitsToListAux n (idx + 1) (m >>> 1)
    if Nat.beq (m &&& 1) 1 then idx :: rest else rest

def bitsToList (n m : Nat) : List Nat := bitsToListAux n 0 m

private lemma bitsToListAux_spec :
    ∀ (n idx m : Nat),
      (∀ x ∈ bitsToListAux n idx m, idx ≤ x ∧ x < idx + n ∧ m.testBit (x - idx) = true) ∧
      (bitsToListAux n idx m).Pairwise (· < ·)
  | 0, idx, m => by simp [bitsToListAux]
  | n + 1, idx, m => by
    have ih := bitsToListAux_spec n (idx + 1) (m >>> 1)
    have hsr : m >>> 1 = m / 2 := by simp [Nat.shiftRight_eq_div_pow]
    unfold bitsToListAux
    by_cases h1 : Nat.beq (m &&& 1) 1
    · have hm0 : m.testBit 0 = true := by
        have heq : m &&& 1 = 1 := Nat.eq_of_beq_eq_true h1
        have htb : (m &&& 1).testBit 0 = true := by rw [heq]; rfl
        rw [Nat.testBit_and] at htb
        cases hm : m.testBit 0 <;> simp [hm] at htb
        rfl
      simp only [h1, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨le_rfl, by omega, ?_⟩
          simpa using hm0
        · have hxih := ih.1 x hx'
          refine ⟨by omega, by omega, ?_⟩
          have hsub : x - idx = (x - (idx + 1)) + 1 := by omega
          rw [hsub, Nat.testBit_succ, ← hsr]
          exact hxih.2.2
      · exact List.pairwise_cons.mpr ⟨fun y hy => by have := (ih.1 y hy).1; omega, ih.2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun x hx => ?_, ih.2⟩
      have hxih := ih.1 x hx
      refine ⟨by omega, by omega, ?_⟩
      have hsub : x - idx = (x - (idx + 1)) + 1 := by omega
      rw [hsub, Nat.testBit_succ, ← hsr]
      exact hxih.2.2

private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
  refine ⟨Lf.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodupF, List.length_pmap]
  · intro x
    simp only [List.mem_toFinset, Lf, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.val := congrArg Fin.val hax
      exact this ▸ ha
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩

def addClqPairsWith (g : Nat) (isH : Bool) (u : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let st := edgeStatus g u v
    if isH then
      if st == 0 then none
      else if st == 1 then addClqPairsWith g isH u vs acc
      else addClqPairsWith g isH u vs (acc ||| bit (st - 2))
    else
      if st == 1 then none
      else if st == 0 then addClqPairsWith g isH u vs acc
      else addClqPairsWith g isH u vs (acc ||| bit (st - 2))

def addClqPairs (g : Nat) (isH : Bool) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | u :: vs, acc =>
    match addClqPairsWith g isH u vs acc with
    | none => none
    | some acc' => addClqPairs g isH vs acc'

def clqClause (g w : Nat) : Option (Nat × Nat) :=
  let isH := w.testBit 0
  let sMask := w >>> 1
  let verts := bitsToList 17 sMask
  if verts.length == (if isH then 5 else 4) then
    match addClqPairs g isH verts 0 with
    | none => none
    | some m => some (if isH then (0, m) else (m, 0))
  else none

private lemma addClqPairsWith_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (isH : Bool) (u : Nat) (hu : u < 17) :
    ∀ vs acc res,
      (∀ v ∈ vs, u < v ∧ v < 17) →
      (∀ k, acc.testBit k = true → k < 75) →
      addClqPairsWith g isH u vs acc = some res →
      (∀ k, res.testBit k = true → k < 75) ∧
      (∀ k, acc.testBit k = true → res.testBit k = true) ∧
      ((∀ k, res.testBit k = true → aOf H k = isH) →
        ∀ v, ∀ (_hv : v ∈ vs) (hv17 : v < 17),
          if isH then H.Adj ⟨u, hu⟩ ⟨v, hv17⟩ else ¬ H.Adj ⟨u, hu⟩ ⟨v, hv17⟩) := by
  intro vs
  induction vs with
  | nil =>
    intro acc res _ hacc hres
    simp only [addClqPairsWith, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, fun _ hk => hk, fun _ v hv => by cases hv⟩
  | cons v vs ih =>
    intro acc res hlt hacc hres
    have hvlt := hlt v List.mem_cons_self
    have hvslt : ∀ w ∈ vs, u < w ∧ w < 17 := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
    have hst := edgeStatus_sound hN0 hW0 hW hvlt.1 hvlt.2
    unfold addClqPairsWith at hres
    dsimp only at hres
    cases isH with
    | true =>
      simp only [↓reduceIte] at hres
      by_cases hs0 : edgeStatus g u v == 0
      · simp [hs0] at hres
      · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hs1 : edgeStatus g u v == 1
        · simp only [hs1, ↓reduceIte] at hres
          have hih := ih acc res hvslt hacc hres
          refine ⟨hih.1, hih.2.1, fun hall w hw hw17 => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hst.2.1 (beq_iff_eq.mp hs1)
          · exact hih.2.2 hall w hw' hw17
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hres
          have hsne0 : edgeStatus g u v ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
          have hsne1 : edgeStatus g u v ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          set k := edgeStatus g u v - 2
          have hsk : edgeStatus g u v = k + 2 := by omega
          have hk75 := (hst.2.2 k hsk).1
          have hacc' : ∀ j, (acc ||| bit k).testBit j = true → j < 75 := by
            intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at hj
            rcases hj with hja | rfl
            · exact hacc j hja
            · exact hk75
          have hih := ih (acc ||| bit k) res hvslt hacc' hres
          refine ⟨hih.1, fun j hj => hih.2.1 j (by rw [Nat.testBit_or, hj, Bool.true_or]), fun hall w hw hw17 => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · have hbit : (acc ||| bit k).testBit k = true := by simp [Nat.testBit_or, testBit_bit]
            exact (hst.2.2 k hsk).2.mp (hall k (hih.2.1 k hbit))
          · exact hih.2.2 hall w hw' hw17
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hs1 : edgeStatus g u v == 1
      · simp [hs1] at hres
      · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hs0 : edgeStatus g u v == 0
        · simp only [hs0, ↓reduceIte] at hres
          have hih := ih acc res hvslt hacc hres
          refine ⟨hih.1, hih.2.1, fun hall w hw hw17 => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hst.1 (beq_iff_eq.mp hs0)
          · exact hih.2.2 hall w hw' hw17
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hres
          have hsne0 : edgeStatus g u v ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
          have hsne1 : edgeStatus g u v ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          set k := edgeStatus g u v - 2
          have hsk : edgeStatus g u v = k + 2 := by omega
          have hk75 := (hst.2.2 k hsk).1
          have hacc' : ∀ j, (acc ||| bit k).testBit j = true → j < 75 := by
            intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at hj
            rcases hj with hja | rfl
            · exact hacc j hja
            · exact hk75
          have hih := ih (acc ||| bit k) res hvslt hacc' hres
          refine ⟨hih.1, fun j hj => hih.2.1 j (by rw [Nat.testBit_or, hj, Bool.true_or]), fun hall w hw hw17 => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · have hbit : (acc ||| bit k).testBit k = true := by simp [Nat.testBit_or, testBit_bit]
            have hf : aOf H k = false := hall k (hih.2.1 k hbit)
            intro hadj
            have ht : aOf H k = true := (hst.2.2 k hsk).2.mpr hadj
            rw [hf] at ht; cases ht
          · exact hih.2.2 hall w hw' hw17

private lemma addClqPairs_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (isH : Bool) :
    ∀ L acc res,
      L.Pairwise (· < ·) →
      (∀ x ∈ L, x < 17) →
      (∀ k, acc.testBit k = true → k < 75) →
      addClqPairs g isH L acc = some res →
      (∀ k, res.testBit k = true → k < 75) ∧
      (∀ k, acc.testBit k = true → res.testBit k = true) ∧
      ((∀ k, res.testBit k = true → aOf H k = isH) →
        ∀ u v, ∀ (_hu : u ∈ L) (_hv : v ∈ L) (hu17 : u < 17) (hv17 : v < 17), u < v →
          if isH then H.Adj ⟨u, hu17⟩ ⟨v, hv17⟩ else ¬ H.Adj ⟨u, hu17⟩ ⟨v, hv17⟩) := by
  intro L
  induction L with
  | nil =>
    intro acc res _ _ hacc hres
    simp only [addClqPairs, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, fun _ hk => hk, fun _ _ _ hu => by cases hu⟩
  | cons u vs ih =>
    intro acc res hpw hlt hacc hres
    have hu17 : u < 17 := hlt u List.mem_cons_self
    have hvslt : ∀ x ∈ vs, x < 17 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hpws := List.pairwise_cons.mp hpw
    have hlt_u : ∀ v ∈ vs, u < v ∧ v < 17 := fun v hv => ⟨hpws.1 v hv, hvslt v hv⟩
    unfold addClqPairs at hres
    cases hw : addClqPairsWith g isH u vs acc with
    | none => rw [hw] at hres; cases hres
    | some acc' =>
      rw [hw] at hres; dsimp only at hres
      have hw_s := addClqPairsWith_sound hN0 hW0 hW isH u hu17 vs acc acc' hlt_u hacc hw
      have hih := ih acc' res hpws.2 hvslt hw_s.1 hres
      refine ⟨hih.1, fun k hk => hih.2.1 k (hw_s.2.1 k hk), fun hall x y hx hy hx17 hy17 hxy => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hw_s.2.2 (fun k hk => hall k (hih.2.1 k hk)) y hy' hy17
      · have := (hlt_u x hx').1; omega
      · exact hih.2.2 hall x y hx' hy' hx17 hy17 hxy

private lemma clqClause_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {w : Nat} {cl : Nat × Nat} (hcl : clqClause g w = some cl) :
    validCl (aOf H) cl ∧ allBitsBelow 75 cl := by
  unfold clqClause at hcl
  dsimp only at hcl
  set isH := w.testBit 0
  set verts := bitsToList 17 (w >>> 1)
  have hspec := bitsToListAux_spec 17 0 (w >>> 1)
  have hlt17 : ∀ x ∈ verts, x < 17 := fun x hx => by have := (hspec.1 x hx).2.1; omega
  have hpw : verts.Pairwise (· < ·) := hspec.2
  by_cases hlen : verts.length == (if isH then 5 else 4)
  · simp only [hlen, ↓reduceIte] at hcl
    have hlen' : verts.length = if isH then 5 else 4 := beq_iff_eq.mp hlen
    cases hp : addClqPairs g isH verts 0 with
    | none => rw [hp] at hcl; cases hcl
    | some m =>
      rw [hp] at hcl; dsimp only at hcl
      injection hcl with hcl_eq; subst hcl_eq
      have hacc0 : ∀ k, (0 : Nat).testBit k = true → k < 75 := fun _ hk => by simp at hk
      have hs := addClqPairs_sound hN0 hW0 hW isH verts 0 m hpw hlt17 hacc0 hp
      obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hpw hlt17
      cases his : isH with
      | true =>
        simp only [his, ↓reduceIte] at hlen' ⊢
        refine ⟨⟨by simp, ?_⟩, ?_⟩
        · by_contra hno
          have hall : ∀ k, m.testBit k = true → aOf H k = true := by
            intro k hk
            cases hak : aOf H k
            · exact False.elim (hno ⟨k, Or.inr ⟨hk, hak⟩⟩)
            · rfl
          have hadj := hs.2.2 (fun k hk => by rw [his]; exact hall k hk)
          have hclq : H.IsNClique 5 S := by
            refine ⟨fun x hx y hy hxy => ?_, by rw [hScard, hlen']⟩
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · have := hadj x.1 y.1 ((hSmem x).mp hx) ((hSmem y).mp hy) x.2 y.2 hlt
              simpa [his] using this
            · have := hadj y.1 x.1 ((hSmem y).mp hy) ((hSmem x).mp hx) y.2 x.2 hgt
              simp only [his, ↓reduceIte] at this
              exact (H.adj_comm _ _).mp this
          exact hK5 S hclq
        · intro v hv
          rcases hv with h0 | hm
          · simp at h0
          · exact hs.1 v hm
      | false =>
        simp only [his, Bool.false_eq_true, ↓reduceIte] at hlen' ⊢
        refine ⟨⟨by simp, ?_⟩, ?_⟩
        · by_contra hno
          have hall : ∀ k, m.testBit k = true → aOf H k = false := by
            intro k hk
            cases hak : aOf H k
            · rfl
            · exact False.elim (hno ⟨k, Or.inl ⟨hk, hak⟩⟩)
          have hadj := hs.2.2 (fun k hk => by rw [his]; exact hall k hk)
          have hclq : Hᶜ.IsNClique 4 S := by
            refine ⟨fun x hx y hy hxy => ?_, by rw [hScard, hlen']⟩
            refine ⟨hxy, ?_⟩
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · have := hadj x.1 y.1 ((hSmem x).mp hx) ((hSmem y).mp hy) x.2 y.2 hlt
              simpa [his] using this
            · have := hadj y.1 x.1 ((hSmem y).mp hy) ((hSmem x).mp hx) y.2 x.2 hgt
              simp only [his, Bool.false_eq_true, ↓reduceIte] at this
              intro hadjx; exact this ((H.adj_comm _ _).mp hadjx)
          exact hI4 S hclq
        · intro v hv
          rcases hv with hm | h0
          · exact hs.1 v hm
          · simp at h0
  · simp [hlen] at hcl

def addDegVerts (g : Nat) (isUpper : Bool) (v : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | u :: us, acc =>
    let st := symEdgeStatus g u v
    if isUpper then
      if st == 0 then none
      else if st == 1 then addDegVerts g isUpper v us acc
      else addDegVerts g isUpper v us (acc ||| bit (st - 2))
    else
      if st == 1 then none
      else if st == 0 then addDegVerts g isUpper v us acc
      else addDegVerts g isUpper v us (acc ||| bit (st - 2))

def degClause (g w : Nat) : Option (Nat × Nat) :=
  let isUpper := w.testBit 0
  let v := (w >>> 1) &&& 31
  let tMask := w >>> 6
  if v < 17 then
    if tMask.testBit v then none
    else
      let verts := bitsToList 17 tMask
      if verts.length == (if isUpper then 8 else 11) then
        match addDegVerts g isUpper v verts 0 with
        | none => none
        | some m => some (if isUpper then (0, m) else (m, 0))
      else none
  else none

private lemma addDegVerts_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (isUpper : Bool) (v : Nat) (hv : v < 17) :
    ∀ us acc res,
      (∀ u ∈ us, u < 17 ∧ u ≠ v) →
      (∀ k, acc.testBit k = true → k < 75) →
      addDegVerts g isUpper v us acc = some res →
      (∀ k, res.testBit k = true → k < 75) ∧
      (∀ k, acc.testBit k = true → res.testBit k = true) ∧
      ((∀ k, res.testBit k = true → aOf H k = isUpper) →
        ∀ u, ∀ (_hu : u ∈ us) (hu17 : u < 17),
          if isUpper then H.Adj ⟨v, hv⟩ ⟨u, hu17⟩ else ¬ H.Adj ⟨v, hv⟩ ⟨u, hu17⟩) := by
  intro us
  induction us with
  | nil =>
    intro acc res _ hacc hres
    simp only [addDegVerts, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, fun _ hk => hk, fun _ u hu => by cases hu⟩
  | cons u us ih =>
    intro acc res hlt hacc hres
    have hult := hlt u List.mem_cons_self
    have huslt : ∀ w ∈ us, w < 17 ∧ w ≠ v := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
    have hst := symEdgeStatus_sound hN0 hW0 hW hult.1 hv hult.2
    unfold addDegVerts at hres
    dsimp only at hres
    cases isUpper with
    | true =>
      simp only [↓reduceIte] at hres
      by_cases hs0 : symEdgeStatus g u v == 0
      · simp [hs0] at hres
      · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hs1 : symEdgeStatus g u v == 1
        · simp only [hs1, ↓reduceIte] at hres
          have hih := ih acc res huslt hacc hres
          refine ⟨hih.1, hih.2.1, fun hall x hx hx17 => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (H.adj_comm _ _).mp (hst.2.1 (beq_iff_eq.mp hs1))
          · exact hih.2.2 hall x hx' hx17
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hres
          have hsne0 : symEdgeStatus g u v ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
          have hsne1 : symEdgeStatus g u v ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          set k := symEdgeStatus g u v - 2
          have hsk : symEdgeStatus g u v = k + 2 := by omega
          have hk75 := (hst.2.2 k hsk).1
          have hacc' : ∀ j, (acc ||| bit k).testBit j = true → j < 75 := by
            intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at hj
            rcases hj with hja | rfl
            · exact hacc j hja
            · exact hk75
          have hih := ih (acc ||| bit k) res huslt hacc' hres
          refine ⟨hih.1, fun j hj => hih.2.1 j (by rw [Nat.testBit_or, hj, Bool.true_or]), fun hall x hx hx17 => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · have hbit : (acc ||| bit k).testBit k = true := by simp [Nat.testBit_or, testBit_bit]
            exact (H.adj_comm _ _).mp ((hst.2.2 k hsk).2.mp (hall k (hih.2.1 k hbit)))
          · exact hih.2.2 hall x hx' hx17
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hs1 : symEdgeStatus g u v == 1
      · simp [hs1] at hres
      · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hs0 : symEdgeStatus g u v == 0
        · simp only [hs0, ↓reduceIte] at hres
          have hih := ih acc res huslt hacc hres
          refine ⟨hih.1, hih.2.1, fun hall x hx hx17 => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · intro hadj; exact hst.1 (beq_iff_eq.mp hs0) ((H.adj_comm _ _).mp hadj)
          · exact hih.2.2 hall x hx' hx17
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hres
          have hsne0 : symEdgeStatus g u v ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
          have hsne1 : symEdgeStatus g u v ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          set k := symEdgeStatus g u v - 2
          have hsk : symEdgeStatus g u v = k + 2 := by omega
          have hk75 := (hst.2.2 k hsk).1
          have hacc' : ∀ j, (acc ||| bit k).testBit j = true → j < 75 := by
            intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at hj
            rcases hj with hja | rfl
            · exact hacc j hja
            · exact hk75
          have hih := ih (acc ||| bit k) res huslt hacc' hres
          refine ⟨hih.1, fun j hj => hih.2.1 j (by rw [Nat.testBit_or, hj, Bool.true_or]), fun hall x hx hx17 => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · have hbit : (acc ||| bit k).testBit k = true := by simp [Nat.testBit_or, testBit_bit]
            have hf : aOf H k = false := hall k (hih.2.1 k hbit)
            intro hadj
            have ht : aOf H k = true := (hst.2.2 k hsk).2.mpr ((H.adj_comm _ _).mp hadj)
            rw [hf] at ht; cases ht
          · exact hih.2.2 hall x hx' hx17

private lemma degClause_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hDeg : ∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {w : Nat} {cl : Nat × Nat} (hcl : degClause g w = some cl) :
    validCl (aOf H) cl ∧ allBitsBelow 75 cl := by
  unfold degClause at hcl
  dsimp only at hcl
  set isUpper := w.testBit 0
  set v := (w >>> 1) &&& 31
  set tMask := w >>> 6
  by_cases hv : v < 17
  · simp only [hv, ↓reduceIte] at hcl
    by_cases hv_mem : tMask.testBit v
    · simp [hv_mem] at hcl
    · simp only [hv_mem, Bool.false_eq_true, ↓reduceIte] at hcl
      set verts := bitsToList 17 tMask
      have hspec := bitsToListAux_spec 17 0 tMask
      have hlt17 : ∀ x ∈ verts, x < 17 := fun x hx => by have := (hspec.1 x hx).2.1; omega
      have hne_v : ∀ x ∈ verts, x < 17 ∧ x ≠ v := by
        intro x hx
        have hxs := hspec.1 x hx
        refine ⟨by omega, ?_⟩
        intro hxv; subst hxv
        exact hv_mem (by simpa using hxs.2.2)
      by_cases hlen : verts.length == (if isUpper then 8 else 11)
      · simp only [hlen, ↓reduceIte] at hcl
        have hlen' : verts.length = if isUpper then 8 else 11 := beq_iff_eq.mp hlen
        cases hp : addDegVerts g isUpper v verts 0 with
        | none => rw [hp] at hcl; cases hcl
        | some m =>
          rw [hp] at hcl; dsimp only at hcl
          injection hcl with hcl_eq; subst hcl_eq
          have hacc0 : ∀ k, (0 : Nat).testBit k = true → k < 75 := fun _ hk => by simp at hk
          have hs := addDegVerts_sound hN0 hW0 hW isUpper v hv verts 0 m hne_v hacc0 hp
          obtain ⟨T, hTcard, hTmem⟩ := list_to_finset_fin hspec.2 hlt17
          change T.card = verts.length at hTcard
          cases his : isUpper with
          | true =>
            simp only [his, ↓reduceIte] at hlen' ⊢
            refine ⟨⟨by simp, ?_⟩, ?_⟩
            · by_contra hno
              have hall : ∀ k, m.testBit k = true → aOf H k = true := by
                intro k hk
                cases hak : aOf H k
                · exact False.elim (hno ⟨k, Or.inr ⟨hk, hak⟩⟩)
                · rfl
              have hadj := hs.2.2 (fun k hk => by rw [his]; exact hall k hk)
              have hsub : T ⊆ H.neighborFinset ⟨v, hv⟩ := by
                intro x hx
                rw [SimpleGraph.mem_neighborFinset]
                simpa [his] using hadj x.1 ((hTmem x).mp hx) x.2
              have h8 : 8 ≤ H.degree ⟨v, hv⟩ := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hlen', ← hTcard]
                exact Finset.card_le_card hsub
              have hle7 := (hDeg ⟨v, hv⟩).2
              omega
            · intro k hk
              rcases hk with h0 | hm
              · simp at h0
              · exact hs.1 k hm
          | false =>
            simp only [his, Bool.false_eq_true, ↓reduceIte] at hlen' ⊢
            refine ⟨⟨by simp, ?_⟩, ?_⟩
            · by_contra hno
              have hall : ∀ k, m.testBit k = true → aOf H k = false := by
                intro k hk
                cases hak : aOf H k
                · rfl
                · exact False.elim (hno ⟨k, Or.inl ⟨hk, hak⟩⟩)
              have hadj := hs.2.2 (fun k hk => by rw [his]; exact hall k hk)
              have hdisj : Disjoint (H.neighborFinset ⟨v, hv⟩) T := by
                rw [Finset.disjoint_left]
                intro x hxN hxT
                rw [SimpleGraph.mem_neighborFinset] at hxN
                have hna := hadj x.1 ((hTmem x).mp hxT) x.2
                simp only [his, Bool.false_eq_true, ↓reduceIte] at hna
                exact hna hxN
              have hv_nmem_T : (⟨v, hv⟩ : Fin 17) ∉ T := by
                intro hmem
                exact (hne_v v ((hTmem ⟨v, hv⟩).mp hmem)).2 rfl
              have hsub : H.neighborFinset ⟨v, hv⟩ ∪ T ⊆ Finset.univ.erase ⟨v, hv⟩ := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
                rcases hx with hxN | hxT
                · exact (H.ne_of_adj ((H.mem_neighborFinset _ _).mp hxN)).symm
                · intro hxv; subst hxv; exact hv_nmem_T hxT
              have h16 : (Finset.univ.erase (⟨v, hv⟩ : Fin 17)).card = 16 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
              have hc := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree, hTcard, hlen', h16] at hc
              have hge6 := (hDeg ⟨v, hv⟩).1
              omega
            · intro k hk
              rcases hk with hm | h0
              · exact hs.1 k hm
              · simp at h0
      · simp [hlen] at hcl
  · simp [hv] at hcl

def h3Clauses : List (Nat × Nat) :=
  ((List.range 6).map fun a =>
    let b := bit (15 + a * 10)
    if a < 2 then (b, 0) else (0, b)) ++
  ([(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)].map fun p =>
    (bit (15 + 0 * 10 + 7) ||| bit (15 + 1 * 10 + 7),
     bit (15 + p.1 * 10 + 7) ||| bit (15 + p.2 * 10 + 7)))

private lemma aOf_AW {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj] {a w : Nat}
    (ha : a < 6) (hw : w < 10) :
    aOf H (15 + a * 10 + w) = true ↔ H.Adj ⟨1 + a, by omega⟩ ⟨7 + w, by omega⟩ := by
  have h15 : ¬ (15 + a * 10 + w < 15) := by omega
  have h75 : 15 + a * 10 + w < 75 := by omega
  unfold aOf
  rw [if_neg h15, dif_pos h75, decide_eq_true_eq]
  have ha' : (⟨1 + (15 + a * 10 + w - 15) / 10, by omega⟩ : Fin 17) = ⟨1 + a, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hw' : (⟨7 + (15 + a * 10 + w - 15) % 10, by omega⟩ : Fin 17) = ⟨7 + w, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [ha', hw']

private lemma h3Clauses_sound {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (h0 : ∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2)
    (h14 : H.Adj 1 14 ∨ H.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1) :
    ∀ cl ∈ h3Clauses, validCl (aOf H) cl ∧ allBitsBelow 75 cl := by
  intro cl hcl
  unfold h3Clauses at hcl
  rw [List.mem_append] at hcl
  rcases hcl with hA | hB
  · rw [List.mem_map] at hA
    rcases hA with ⟨a, ha, rfl⟩
    have ha6 : a < 6 := List.mem_range.mp ha
    have hbit : 15 + a * 10 < 75 := by omega
    have hiff := aOf_AW ha6 (by omega : 0 < 10) (H := H)
    have h7 : (⟨7 + 0, by omega⟩ : Fin 17) = 7 := rfl
    rw [h7, h0 ⟨a, ha6⟩] at hiff
    by_cases ha2 : a < 2
    · simp only [ha2, ↓reduceIte]
      refine ⟨⟨by simp, ⟨15 + a * 10, Or.inl ⟨by simp [testBit_bit], ?_⟩⟩⟩, fun v hv => ?_⟩
      · exact hiff.mpr ha2
      · rcases hv with hv1 | hv2
        · rw [testBit_bit, decide_eq_true_eq] at hv1; omega
        · simp at hv2
    · simp only [ha2, ↓reduceIte]
      refine ⟨⟨by simp, ⟨15 + a * 10, Or.inr ⟨by simp [testBit_bit], ?_⟩⟩⟩, fun v hv => ?_⟩
      · cases hb : aOf H (15 + a * 10 + 0)
        · rfl
        · exact False.elim (ha2 (hiff.mp hb))
      · rcases hv with hv1 | hv2
        · simp at hv1
        · rw [testBit_bit, decide_eq_true_eq] at hv2; omega
  · rw [List.mem_map] at hB
    rcases hB with ⟨⟨a1, a2⟩, ha12, rfl⟩
    have ha_bounds : 2 ≤ a1 ∧ a1 < a2 ∧ a2 < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha12
      rcases ha12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hdisj : (bit (15 + 0 * 10 + 7) ||| bit (15 + 1 * 10 + 7)) &&&
        (bit (15 + a1 * 10 + 7) ||| bit (15 + a2 * 10 + 7)) = 0 := by
      refine land_lor_bit
        (land_bit_lor (land_bit_zero_of_ne (by omega)) (land_bit_zero_of_ne (by omega)))
        (land_bit_lor (land_bit_zero_of_ne (by omega)) (land_bit_zero_of_ne (by omega)))
    refine ⟨⟨hdisj, ?_⟩, fun v hv => ?_⟩
    · have ha0 := aOf_AW (by omega : 0 < 6) (by omega : 7 < 10) (H := H)
      have ha1 := aOf_AW (by omega : 1 < 6) (by omega : 7 < 10) (H := H)
      have h14_0 : (⟨1 + 0, by omega⟩ : Fin 17) = 1 := rfl
      have h14_1 : (⟨1 + 1, by omega⟩ : Fin 17) = 2 := rfl
      have h14_7 : (⟨7 + 7, by omega⟩ : Fin 17) = 14 := rfl
      rw [h14_0, h14_7] at ha0; rw [h14_1, h14_7] at ha1
      rcases h14 with h1 | h2 | hcard
      · exact ⟨22, Or.inl ⟨by simp [Nat.testBit_or, testBit_bit], ha0.mpr h1⟩⟩
      · exact ⟨32, Or.inl ⟨by simp [Nat.testBit_or, testBit_bit], ha1.mpr h2⟩⟩
      · by_cases hx1 : aOf H (15 + a1 * 10 + 7) = false
        · exact ⟨15 + a1 * 10 + 7, Or.inr ⟨by simp [Nat.testBit_or, testBit_bit], hx1⟩⟩
        · by_cases hx2 : aOf H (15 + a2 * 10 + 7) = false
          · exact ⟨15 + a2 * 10 + 7, Or.inr ⟨by simp [Nat.testBit_or, testBit_bit], hx2⟩⟩
          · exfalso
            have ht1 : H.Adj ⟨1 + a1, by omega⟩ 14 :=
              (aOf_AW (by omega : a1 < 6) (by omega : 7 < 10) (H := H)).mp (Bool.eq_true_of_not_eq_false hx1)
            have ht2 : H.Adj ⟨1 + a2, by omega⟩ 14 :=
              (aOf_AW (by omega : a2 < 6) (by omega : 7 < 10) (H := H)).mp (Bool.eq_true_of_not_eq_false hx2)
            let f1 : Fin 6 := ⟨a1, by omega⟩
            let f2 : Fin 6 := ⟨a2, by omega⟩
            have hne : f1 ≠ f2 := by
              intro h; have hv' := congrArg Fin.val h; dsimp [f1, f2] at hv'; omega
            let S := Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14
            have hm1 : f1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩
            have hm2 : f2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩
            have hle2 : ({f1, f2} : Finset (Fin 6)).card ≤ S.card :=
              Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hm1, Finset.singleton_subset_iff.mpr hm2⟩)
            rw [Finset.card_pair hne] at hle2
            change S.card ≤ 1 at hcard
            omega
    · rcases hv with h1 | h2
      · simp only [Nat.testBit_or, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with rfl | rfl <;> omega
      · simp only [Nat.testBit_or, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
        rcases h2 with rfl | rfl <;> omega

def IsAutoA (fixA2 : Bool) (p : Fin 6 → Fin 6) : Prop :=
  Function.Injective p ∧
  (fixA2 = true → ∀ a : Fin 6, decide ((p a).1 < 2) = decide (a.1 < 2))

def IsAutoW (g : Nat) (fixW07 : Bool) (p : Fin 10 → Fin 10) : Prop :=
  Function.Injective p ∧
  (∀ i j : Fin 10, i ≠ j → symEb10 g (p i).1 (p j).1 = symEb10 g i.1 j.1) ∧
  (fixW07 = true → (p 0).1 = 0 ∧ (p 7).1 = 7)

private lemma isAutoA_id (fixA2 : Bool) : IsAutoA fixA2 id :=
  ⟨Function.injective_id, fun _ _ => rfl⟩

private lemma isAutoA_comp {fixA2 : Bool} {p q : Fin 6 → Fin 6}
    (hp : IsAutoA fixA2 p) (hq : IsAutoA fixA2 q) : IsAutoA fixA2 (p ∘ q) :=
  ⟨hp.1.comp hq.1, fun hf a => (hp.2 hf (q a)).trans (hq.2 hf a)⟩

private lemma isAutoW_id (g : Nat) (fixW07 : Bool) : IsAutoW g fixW07 id :=
  ⟨Function.injective_id, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

private lemma isAutoW_comp {g : Nat} {fixW07 : Bool} {p q : Fin 10 → Fin 10}
    (hp : IsAutoW g fixW07 p) (hq : IsAutoW g fixW07 q) : IsAutoW g fixW07 (p ∘ q) :=
  ⟨hp.1.comp hq.1,
   fun i j hij => (hp.2.1 (q i) (q j) (fun h => hij (hq.1 h))).trans (hq.2.1 i j hij),
   fun hf => by
     have hq07 := hq.2.2 hf
     have hp07 := hp.2.2 hf
     have hq0 : q 0 = 0 := Fin.ext hq07.1
     have hq7 : q 7 = 7 := Fin.ext hq07.2
     refine ⟨?_, ?_⟩
     · change (p (q 0)).1 = 0; rw [hq0, hp07.1]
     · change (p (q 7)).1 = 7; rw [hq7, hp07.2]⟩

def lift17Fun (pA : Fin 6 → Fin 6) (pW : Fin 10 → Fin 10) (k : Fin 17) : Fin 17 :=
  if k.1 = 0 then 0
  else if hk : k.1 < 7 then ⟨1 + (pA ⟨k.1 - 1, by omega⟩).1, by omega⟩
  else ⟨7 + (pW ⟨k.1 - 7, by omega⟩).1, by omega⟩

private lemma lift17Fun_inj {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) :
    Function.Injective (lift17Fun pA pW) := by
  intro a b hab
  unfold lift17Fun at hab
  by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
  · exact Fin.ext (by omega)
  · simp only [ha0, ↓reduceIte, hb0] at hab
    split_ifs at hab <;> have h0 := congrArg Fin.val hab <;> dsimp at h0 <;> omega
  · simp only [ha0, ↓reduceIte, hb0] at hab
    split_ifs at hab <;> have h0 := congrArg Fin.val hab <;> dsimp at h0 <;> omega
  · simp only [ha0, ↓reduceIte, hb0] at hab
    by_cases ha7 : a.1 < 7 <;> by_cases hb7 : b.1 < 7
    · simp only [ha7, hb7, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv
      have hp : pA ⟨a.1 - 1, by omega⟩ = pA ⟨b.1 - 1, by omega⟩ := Fin.ext (by omega)
      have hinj := congrArg Fin.val (hpA hp); dsimp at hinj
      exact Fin.ext (by omega)
    · simp only [ha7, hb7, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv; omega
    · simp only [ha7, hb7, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv; omega
    · simp only [ha7, hb7, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv
      have hp : pW ⟨a.1 - 7, by omega⟩ = pW ⟨b.1 - 7, by omega⟩ := Fin.ext (by omega)
      have hinj := congrArg Fin.val (hpW hp); dsimp at hinj
      exact Fin.ext (by omega)

noncomputable def lift17Equiv {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) : Fin 17 ≃ Fin 17 :=
  Equiv.ofBijective (lift17Fun pA pW)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨lift17Fun_inj hpA hpW, rfl⟩)

private lemma lift17Equiv_zero {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) :
    lift17Equiv hpA hpW 0 = 0 := by
  simp [lift17Equiv, lift17Fun]

private lemma lift17Equiv_A {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) (i : Fin 6) :
    lift17Equiv hpA hpW ⟨1 + i.1, by omega⟩ = ⟨1 + (pA i).1, by omega⟩ := by
  apply Fin.ext
  simp only [lift17Equiv, Equiv.ofBijective_apply, lift17Fun]
  have h1 : (1 + i.1) ≠ 0 := by omega
  have h2 : 1 + i.1 < 7 := by omega
  simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
  have hi : (⟨1 + i.1 - 1, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
  rw [hi]

private lemma lift17Equiv_W {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) (w : Fin 10) :
    lift17Equiv hpA hpW ⟨7 + w.1, by omega⟩ = ⟨7 + (pW w).1, by omega⟩ := by
  apply Fin.ext
  simp only [lift17Equiv, Equiv.ofBijective_apply, lift17Fun]
  have h1 : (7 + w.1) ≠ 0 := by omega
  have h2 : ¬ (7 + w.1 < 7) := by omega
  simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
  have hw : (⟨7 + w.1 - 7, by omega⟩ : Fin 10) = w := Fin.ext (by dsimp; omega)
  rw [hw]

private lemma comap_cliqueFree {α β : Type*} {G : SimpleGraph β} (n : Nat) (hCF : G.CliqueFree n)
    (e : α ≃ β) : (G.comap e).CliqueFree n := by
  classical
  intro T ⟨hTcl, hTc⟩
  refine hCF (T.image e) ⟨?_, by rw [Finset.card_image_of_injective _ e.injective, hTc]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact hTcl ha hb (fun h => hxy (congrArg e h))

private lemma comap_compl_cliqueFree {α β : Type*} {G : SimpleGraph β} (n : Nat) (hCF : Gᶜ.CliqueFree n)
    (e : α ≃ β) : (G.comap e)ᶜ.CliqueFree n := by
  classical
  intro T ⟨hTcl, hTc⟩
  refine hCF (T.image e) ⟨?_, by rw [Finset.card_image_of_injective _ e.injective, hTc]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have h := hTcl ha hb (fun h => hxy (congrArg e h))
  exact ⟨hxy, h.2⟩

private lemma comap_degree_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph β} [DecidableRel G.Adj] (e : α ≃ β) [DecidableRel (G.comap e).Adj]
    (a : α) : (G.comap e).degree a = G.degree (e a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e x) (fun x hx => by
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hx ⊢; exact hx)
    (fun x1 _ x2 _ h => e.injective h) (fun y hy => ⟨e.symm y, by
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Equiv.apply_symm_apply] at hy ⊢
      exact hy, e.apply_symm_apply y⟩)

def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if r i j then 2 ^ rest.length else 0) + lexValNat r rest

private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases r i j <;> simp <;> omega

private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    r2 i j = true → r1 i j = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : r1 i j
  · simp [lexValNat, hr1, hr2] at hge
    omega
  · rfl

private lemma lexValNat_tail_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest))
    (heq : r1 i j = r2 i j) :
    lexValNat r2 rest ≤ lexValNat r1 rest := by
  simp only [lexValNat, heq] at hge
  omega

def adjAW (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj]
    (pA : Fin 6 → Fin 6) (pW : Fin 10 → Fin 10) (i j : Nat) : Bool :=
  if h : i < 6 ∧ j < 10 then
    decide (H.Adj ⟨1 + (pA ⟨i, h.1⟩).1, by omega⟩ ⟨7 + (pW ⟨j, h.2⟩).1, by omega⟩)
  else false

private lemma exists_max_nat (B : Nat) (P : Nat → Prop) (hne : ∃ n, P n)
    (hbd : ∀ n, P n → n ≤ B) : ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  classical
  have hEx : ∃ d, d ≤ B ∧ P (B - d) := by
    obtain ⟨n, hn⟩ := hne
    have hnb := hbd n hn
    exact ⟨B - n, by omega, by rwa [show B - (B - n) = n by omega]⟩
  let d0 := Nat.find hEx
  have hd0 := Nat.find_spec hEx
  refine ⟨B - d0, hd0.2, fun n hn => ?_⟩
  have hnb := hbd n hn
  by_contra hlt
  have hdlt : B - n < d0 := by omega
  have hspec := Nat.find_min hEx hdlt
  exact hspec ⟨by omega, by rwa [show B - (B - n) = n by omega]⟩

private lemma exists_lexmax_orbit (g : Nat) (fixA2 fixW07 : Bool) (symOrder : List (Nat × Nat))
    (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj] :
    ∃ (pA0 : Fin 6 → Fin 6) (pW0 : Fin 10 → Fin 10),
      IsAutoA fixA2 pA0 ∧ IsAutoW g fixW07 pW0 ∧
      ∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
        IsAutoA fixA2 al → IsAutoW g fixW07 aw →
        lexValNat (adjAW H (pA0 ∘ al) (pW0 ∘ aw)) symOrder ≤
        lexValNat (adjAW H pA0 pW0) symOrder := by
  let P : Nat → Prop := fun m =>
    ∃ (pA : Fin 6 → Fin 6) (pW : Fin 10 → Fin 10),
      IsAutoA fixA2 pA ∧ IsAutoW g fixW07 pW ∧ lexValNat (adjAW H pA pW) symOrder = m
  have hne : ∃ m, P m := ⟨lexValNat (adjAW H id id) symOrder, id, id, isAutoA_id fixA2, isAutoW_id g fixW07, rfl⟩
  have hbd : ∀ m, P m → m ≤ 2 ^ symOrder.length := by
    rintro m ⟨pA, pW, _, _, rfl⟩
    exact Nat.le_of_lt (lexValNat_lt _ _)
  obtain ⟨m, ⟨pA0, pW0, hpA0, hpW0, hm0⟩, hmax⟩ := exists_max_nat (2 ^ symOrder.length) P hne hbd
  refine ⟨pA0, pW0, hpA0, hpW0, fun al aw hal haw => ?_⟩
  have h1 := isAutoA_comp hpA0 hal
  have h2 := isAutoW_comp hpW0 haw
  rw [hm0]
  exact hmax _ ⟨pA0 ∘ al, pW0 ∘ aw, h1, h2, rfl⟩

def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

def checkAutoA (fixA2 : Bool) (p : List Nat) : Bool :=
  (List.range 6).all (fun i =>
    decide (getAt p i < 6) &&
    (if fixA2 then decide (getAt p i < 2) == decide (i < 2) else true) &&
    (List.range 6).all (fun j =>
      if i == j then true else decide (getAt p i != getAt p j)))

def checkAutoW (g : Nat) (fixW07 : Bool) (p : List Nat) : Bool :=
  (if fixW07 then decide (getAt p 0 == 0) && decide (getAt p 7 == 7) else true) &&
  (List.range 10).all (fun i =>
    decide (getAt p i < 10) &&
    (List.range 10).all (fun j =>
      if i == j then true
      else decide (getAt p i != getAt p j) && (symEb10 g (getAt p i) (getAt p j) == symEb10 g i j)))

private lemma checkAutoA_lt {fixA2 : Bool} {p : List Nat} (hc : checkAutoA fixA2 p = true)
    {i : Nat} (hi : i < 6) : getAt p i < 6 := by
  unfold checkAutoA at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1.1

private lemma checkAutoA_isAuto {fixA2 : Bool} {p : List Nat} (hc : checkAutoA fixA2 p = true) :
    IsAutoA fixA2 (fun i => ⟨getAt p i.1, checkAutoA_lt hc i.2⟩) := by
  have hpair : ∀ i j : Fin 6, i ≠ j → getAt p i.1 ≠ getAt p j.1 := by
    intro i j hij
    unfold checkAutoA at hc
    have h1 := List.all_eq_true.mp hc i.1 (List.mem_range.mpr i.2)
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.1 (List.mem_range.mpr j.2)
    have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, decide_eq_true_eq] at h2
    exact h2
  refine ⟨fun i j hij => by by_contra hne; exact hpair i j hne (congrArg Fin.val hij), fun hf a => ?_⟩
  unfold checkAutoA at hc
  have h1 := List.all_eq_true.mp hc a.1 (List.mem_range.mpr a.2)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  have hfix := h1.1.2
  rw [hf] at hfix
  simpa using hfix

private lemma checkAutoW_lt {g : Nat} {fixW07 : Bool} {p : List Nat} (hc : checkAutoW g fixW07 p = true)
    {i : Nat} (hi : i < 10) : getAt p i < 10 := by
  unfold checkAutoW at hc
  rw [Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1

private lemma checkAutoW_isAuto {g : Nat} {fixW07 : Bool} {p : List Nat} (hc : checkAutoW g fixW07 p = true) :
    IsAutoW g fixW07 (fun i => ⟨getAt p i.1, checkAutoW_lt hc i.2⟩) := by
  unfold checkAutoW at hc
  rw [Bool.and_eq_true] at hc
  have hpair : ∀ i j : Fin 10, i ≠ j →
      getAt p i.1 ≠ getAt p j.1 ∧
      symEb10 g (getAt p i.1) (getAt p j.1) = symEb10 g i.1 j.1 := by
    intro i j hij
    have h1 := List.all_eq_true.mp hc.2 i.1 (List.mem_range.mpr i.2)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.1 (List.mem_range.mpr j.2)
    have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => by by_contra hne; exact (hpair i j hne).1 (congrArg Fin.val hij),
    fun i j hij => (hpair i j hij).2, fun hf => ?_⟩
  have h07 := hc.1
  rw [hf] at h07
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h07
  exact h07

def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := 15 + i * 10 + j
      let v := 15 + getAt al i * 10 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'

def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')

def symClausesAux (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsA.getD ai []
    let ag := autsW.getD gi []
    let pairs := diffPairsAux al ag symOrder d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux symOrder autsA autsW specs nv'

private lemma symChainClauses_sound {al ag : List Nat}
    (hal : ∀ i < 6, getAt al i < 6) (hag : ∀ j < 10, getAt ag j < 10)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      75 ≤ nv →
      (∀ (i j : Nat), i < 6 → j < 10 →
        a (15 + i * 10 + j) = r1 i j ∧ a (15 + getAt al i * 10 + getAt ag j) = r2 i j) →
      (∀ p ∈ L, p.1 < 6 ∧ p.2 < 10) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ 75 ≤ p ∧ a p = prefOk) →
      (prefOk = true → lexValNat r2 L ≤ lexValNat r1 L) →
      let res := symChainClauses prev (diffPairsAux al ag L d) nv
      nv ≤ res.2 ∧
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ res.1, validCl a' cl ∧ allBitsBelow res.2 cl := by
  intro L
  induction L with
  | nil =>
    intro d prev nv a prefOk _ _ _ _ _ _
    simp only [diffPairsAux, symChainClauses]
    exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro d prev nv a prefOk hnv ha hL hnone hsome hlex
    have hij : i < 6 ∧ j < 10 := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < 6 ∧ p.2 < 10 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set u := 15 + i * 10 + j
      set v := 15 + getAt al i * 10 + getAt ag j
      have hu_lt : u < 75 := by have := hij.1; have := hij.2; omega
      have hv_lt : v < 75 := by have := hal i hij.1; have := hag j hij.2; omega
      have hau : a u = r1 i j := (ha i j hij.1 hij.2).1
      have hav : a v = r2 i j := (ha i j hij.1 hij.2).2
      by_cases huv : u = v
      · simp only [beq_iff_eq, huv, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hau, ← hav, huv]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (u == v) = false := beq_false_of_ne huv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold symChainClauses
        set pneg := match prev with | none => 0 | some e => bit e
        set cIneq := (bit u, Nat.lor pneg (bit v))
        have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
          intro w hw
          cases prev with
          | none => simp [pneg] at hw
          | some p =>
            simp only [pneg, testBit_bit, decide_eq_true_eq] at hw
            subst hw; exact (hsome p rfl).1
        have hpneg_u : bit u &&& pneg = 0 := by
          cases prev with
          | none => simp [pneg]
          | some p =>
            have hpge := (hsome p rfl).2.1
            exact land_bit_zero_of_ne (by omega)
        have hcIneq_below : allBitsBelow nv cIneq := by
          intro w hw
          rcases hw with h1 | h2
          · simp only [cIneq, testBit_bit, decide_eq_true_eq] at h1; omega
          · simp only [cIneq, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
            rcases h2 with h2a | rfl
            · exact hpneg_lt w h2a
            · omega
        have hcIneq_valid : validCl a cIneq := by
          refine ⟨land_bit_lor hpneg_u (land_bit_zero_of_ne huv), ?_⟩
          cases hpok : prefOk
          · cases prev with
            | none => have := hnone rfl; rw [hpok] at this; cases this
            | some p =>
              refine ⟨p, Or.inr ⟨?_, (hsome p rfl).2.2.trans hpok⟩⟩
              simp [cIneq, pneg, Nat.testBit_or, testBit_bit]
          · have hge := lexValNat_head_ge (hlex hpok)
            cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · have hr2 : r2 i j = true := hav.symm.trans hrv
              have hr1 : r1 i j = true := hge hr2
              exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], hau.trans hr1⟩⟩
        cases htail : diffPairsAux al ag rest d' with
        | nil =>
          dsimp only
          refine ⟨le_rfl, a, fun _ _ => rfl, ?_⟩
          intro cl hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          exact ⟨hcIneq_valid, hcIneq_below⟩
        | cons hd tl =>
          dsimp only
          set e := nv
          set cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
          set cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
          let prefOk' : Bool := prefOk && (a u == a v)
          let a1 : Nat → Bool := fun w => if w = e then prefOk' else a w
          have ha1_lt : ∀ w < nv, a1 w = a w := fun w hw => if_neg (by omega)
          have ha1_e : a1 e = prefOk' := if_pos rfl
          have ha1_rows : ∀ (i' j' : Nat), i' < 6 → j' < 10 →
              a1 (15 + i' * 10 + j') = r1 i' j' ∧ a1 (15 + getAt al i' * 10 + getAt ag j') = r2 i' j' := by
            intro i' j' hi' hj'
            have h1 : 15 + i' * 10 + j' < nv := by omega
            have h2 : 15 + getAt al i' * 10 + getAt ag j' < nv := by
              have := hal i' hi'; have := hag j' hj'; omega
            rw [ha1_lt _ h1, ha1_lt _ h2]
            exact ha i' j' hi' hj'
          have hlex' : prefOk' = true → lexValNat r2 rest ≤ lexValNat r1 rest := by
            intro hp'
            simp only [prefOk', Bool.and_eq_true, beq_iff_eq] at hp'
            exact lexValNat_tail_ge (hlex hp'.1) (by rw [← hau, ← hav, hp'.2])
          have hrec := ih d' (some e) (nv + 1) a1 prefOk' (by omega) ha1_rows hrest
            (by intro h; cases h)
            (fun p hp => by
              injection hp with hpe; subst hpe
              exact ⟨Nat.lt_succ_self _, hnv, ha1_e⟩)
            hlex'
          rw [htail] at hrec
          set sub := symChainClauses (some e) (hd :: tl) (nv + 1)
          have hnv_le : nv + 1 ≤ sub.2 := hrec.1
          obtain ⟨a', ha'agree, hsub⟩ := hrec.2
          have ha'_lt : ∀ w < nv, a' w = a w := fun w hw =>
            (ha'agree w (by omega)).trans (ha1_lt w hw)
          have ha'_e : a' e = prefOk' := (ha'agree e (Nat.lt_succ_self _)).trans ha1_e
          have hpneg_e : bit e &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).1; omega)
          have hpneg_v : bit v &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).2.1; omega)
          have hcEq1_valid : validCl a' cEq1 := by
            refine ⟨land_bit_lor (land_bit_lor hpneg_e (land_bit_zero_of_ne (by omega)))
                     (land_bit_zero_of_ne (by omega)), ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq1, pneg, Nat.testBit_or, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · exact ⟨u, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
              · cases h2 : a v
                · exact ⟨v, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
                · exact ⟨e, Or.inl ⟨by simp [cEq1, testBit_bit], by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
          have hcEq2_valid : validCl a' cEq2 := by
            refine ⟨land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e, ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq2, pneg, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · cases h2 : a v
                · exact ⟨e, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
                · exact ⟨v, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
              · exact ⟨u, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
          have hcEq1_below : allBitsBelow sub.2 cEq1 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq1, testBit_bit, decide_eq_true_eq] at h1; omega
            · simp only [cEq1, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
              rcases h2 with (h2a | rfl) | rfl
              · have := hpneg_lt w h2a; omega
              · omega
              · omega
          have hcEq2_below : allBitsBelow sub.2 cEq2 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq2, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (rfl | rfl) | rfl <;> omega
            · have := hpneg_lt w h2; omega
          refine ⟨by omega, a', ha'_lt, ?_⟩
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl1
          · exact ⟨validCl_agree hcIneq_valid hcIneq_below ha'_lt,
                   fun w hw => Nat.lt_of_lt_of_le (hcIneq_below w hw) (by omega)⟩
          · rcases List.mem_cons.mp hcl1 with rfl | hcl2
            · exact ⟨hcEq1_valid, hcEq1_below⟩
            · rcases List.mem_cons.mp hcl2 with rfl | hcl3
              · exact ⟨hcEq2_valid, hcEq2_below⟩
              · exact hsub cl hcl3

private lemma symClausesAux_sound {g : Nat} {fixA2 fixW07 : Bool}
    {symOrder : List (Nat × Nat)} (hOrd : ∀ p ∈ symOrder, p.1 < 6 ∧ p.2 < 10)
    {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hLex : ∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
      IsAutoA fixA2 al → IsAutoW g fixW07 aw →
      lexValNat (adjAW H al aw) symOrder ≤ lexValNat (adjAW H id id) symOrder)
    {autsA autsW : List (List Nat)}
    (hAutsA : autsA.all (checkAutoA fixA2) = true)
    (hAutsW : autsW.all (checkAutoW g fixW07) = true) :
    ∀ (specs : List (Nat × Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      75 ≤ nv →
      (∀ (i j : Nat), i < 6 → j < 10 →
        a (15 + i * 10 + j) = adjAW H id id i j) →
      (∀ sp ∈ specs, sp.1 < autsA.length ∧ sp.2.1 < autsW.length) →
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ symClausesAux symOrder autsA autsW specs nv, validCl a' cl := by
  intro specs
  induction specs with
  | nil =>
    intro nv a _ _ _
    exact ⟨a, fun _ _ => rfl, by simp [symClausesAux]⟩
  | cons sp rest ih =>
    rcases sp with ⟨ai, gi, d⟩
    intro nv a hnv ha hsp
    have hbd := hsp (ai, gi, d) List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.1 < autsA.length ∧ s.2.1 < autsW.length :=
      fun s hs => hsp s (List.mem_cons_of_mem _ hs)
    have hal_mem : autsA.getD ai [] ∈ autsA := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.1, Option.getD_some]
      exact List.getElem_mem hbd.1
    have haw_mem : autsW.getD gi [] ∈ autsW := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.2, Option.getD_some]
      exact List.getElem_mem hbd.2
    have hal_chk : checkAutoA fixA2 (autsA.getD ai []) = true :=
      List.all_eq_true.mp hAutsA _ hal_mem
    have haw_chk : checkAutoW g fixW07 (autsW.getD gi []) = true :=
      List.all_eq_true.mp hAutsW _ haw_mem
    let alFn : Fin 6 → Fin 6 := fun i => ⟨getAt (autsA.getD ai []) i.1, checkAutoA_lt hal_chk i.2⟩
    let awFn : Fin 10 → Fin 10 := fun j => ⟨getAt (autsW.getD gi []) j.1, checkAutoW_lt haw_chk j.2⟩
    have hlex1 := hLex alFn awFn (checkAutoA_isAuto hal_chk) (checkAutoW_isAuto haw_chk)
    have ha_ext : ∀ i j, i < 6 → j < 10 →
        a (15 + i * 10 + j) = adjAW H id id i j ∧
        a (15 + getAt (autsA.getD ai []) i * 10 + getAt (autsW.getD gi []) j) = adjAW H alFn awFn i j := by
      intro i j hi hj
      constructor
      · exact ha i j hi hj
      · have hltA := checkAutoA_lt hal_chk hi
        have hltW := checkAutoW_lt haw_chk hj
        have h1 := ha (getAt (autsA.getD ai []) i) (getAt (autsW.getD gi []) j) hltA hltW
        rw [h1]
        unfold adjAW
        rw [dif_pos ⟨hltA, hltW⟩, dif_pos ⟨hi, hj⟩]
        rfl
    have hchain := symChainClauses_sound
      (fun i hi => checkAutoA_lt hal_chk hi)
      (fun j hj => checkAutoW_lt haw_chk hj)
      symOrder d none nv a true hnv ha_ext hOrd
      (fun _ => rfl) (fun p hp => by cases hp) (fun _ => hlex1)
    set res := symChainClauses none (diffPairsAux (autsA.getD ai []) (autsW.getD gi []) symOrder d) nv
    have hnv_le : nv ≤ res.2 := hchain.1
    obtain ⟨a1, ha1_agree, hcls1⟩ := hchain.2
    have ha1_rows : ∀ (i j : Nat), i < 6 → j < 10 → a1 (15 + i * 10 + j) = adjAW H id id i j := by
      intro i j hi hj
      have hlt : 15 + i * 10 + j < nv := by omega
      rw [ha1_agree _ hlt, ha i j hi hj]
    obtain ⟨a2, ha2_agree, hcls2⟩ := ih res.2 a1 (le_trans hnv hnv_le) ha1_rows hrest
    refine ⟨a2, fun v hv => (ha2_agree v (lt_of_lt_of_le hv hnv_le)).trans (ha1_agree v hv), ?_⟩
    intro cl hcl
    unfold symClausesAux at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hcls1 cl h1).1 (hcls1 cl h1).2 ha2_agree
    · exact hcls2 cl h2

def extraClause : Nat × Bool → Nat × Nat
  | (v, true) => (bit v, 0)
  | (v, false) => (0, bit v)

private lemma extraClause_sound {a : Nat → Bool} {nv : Nat} {p : Nat × Bool}
    (hlt : p.1 < nv) (ha : a p.1 = p.2) :
    validCl a (extraClause p) ∧ allBitsBelow nv (extraClause p) := by
  rcases p with ⟨v, b⟩
  dsimp only at hlt ha
  cases b <;> dsimp only [extraClause]
  · refine ⟨⟨by simp, ⟨v, Or.inr ⟨by simp [testBit_bit], ha⟩⟩⟩, ?_⟩
    intro w hw
    rcases hw with h1 | h2
    · simp at h1
    · simp only [testBit_bit, decide_eq_true_eq] at h2; omega
  · refine ⟨⟨by simp, ⟨v, Or.inl ⟨by simp [testBit_bit], ha⟩⟩⟩, ?_⟩
    intro w hw
    rcases hw with h1 | h2
    · simp only [testBit_bit, decide_eq_true_eq] at h1; omega
    · simp at h2

def checkInstanceExtra (g depth tokBits chunkBits steps : Nat) (isH3 : Bool)
    (clqWits degWits : List Nat) (h3Mask : Nat)
    (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat))
    (specs : List (Nat × Nat × Nat)) (sMask : Nat)
    (extra : List (Nat × Bool)) (chunks : List Nat) : Bool :=
  let clqCls := clqWits.filterMap (clqClause g)
  let degCls := degWits.filterMap (degClause g)
  let h3Cls := if isH3 then filterMask h3Mask h3Clauses else []
  let symCls := filterMask sMask (symClausesAux symOrder autsA autsW specs 75)
  let extraCls := extra.map extraClause
  match loadTree depth (clqCls ++ degCls ++ h3Cls ++ symCls ++ extraCls) with
  | none => false
  | some t => runSteps tokBits chunkBits t (.mk 0 0 chunks) steps

def checkInstance (g depth tokBits chunkBits steps : Nat) (isH3 : Bool)
    (clqWits degWits : List Nat) (h3Mask : Nat)
    (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat))
    (specs : List (Nat × Nat × Nat)) (sMask : Nat) (chunks : List Nat) : Bool :=
  checkInstanceExtra g depth tokBits chunkBits steps isH3 clqWits degWits h3Mask symOrder autsA autsW specs sMask [] chunks

private lemma mem_filterMap_exists {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (hy : y ∈ xs.filterMap f) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp at hy
  | cons x rest ih =>
    simp only [List.filterMap_cons] at hy
    cases hx : f x with
    | none =>
      rw [hx] at hy; dsimp only at hy
      obtain ⟨z, hz, hfz⟩ := ih hy
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
    | some v =>
      rw [hx] at hy; dsimp only at hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨z, hz, hfz⟩ := ih hrest
        exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

private lemma W_adj_symEb10 {g : Nat} {H : SimpleGraph (Fin 17)}
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {u v : Fin 10} (huv : u ≠ v) :
    H.Adj ⟨7 + u.1, by omega⟩ ⟨7 + v.1, by omega⟩ ↔ symEb10 g u.1 v.1 = false := by
  unfold symEb10
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · have hidx : v.1 * (v.1 - 1) / 2 + u.1 = v.1 * (v.1 - 1) / 2 + u.1 := rfl
    simp only [hlt, ↓reduceIte]
    exact hW u v hlt
  · exact False.elim (huv (Fin.ext heq))
  · have hn : ¬ (u.1 < v.1) := by omega
    simp only [hn, hgt, ↓reduceIte]
    exact (H.adj_comm _ _).trans (hW v u hgt)

theorem with_canonical_lexmax (g : Nat) (isH3 : Bool) (symOrder : List (Nat × Nat))
    (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hDeg : ∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (hH3 : isH3 = true →
      (∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
      (H.Adj 1 14 ∨ H.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1))
    {P : Prop}
    (hcont : ∀ (H' : SimpleGraph (Fin 17)) [DecidableRel H'.Adj],
      H'.CliqueFree 5 →
      H'ᶜ.CliqueFree 4 →
      (∀ v : Fin 17, 6 ≤ H'.degree v ∧ H'.degree v ≤ 7) →
      (∀ i : Fin 6, H'.Adj 0 ⟨1 + i.1, by omega⟩) →
      (∀ w : Fin 10, ¬ H'.Adj 0 ⟨7 + w.1, by omega⟩) →
      (∀ i j : Fin 10, i.1 < j.1 →
        (H'.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false)) →
      (isH3 = true →
        (∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
        (H'.Adj 1 14 ∨ H'.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1)) →
      (∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
        IsAutoA isH3 al → IsAutoW g isH3 aw →
        lexValNat (adjAW H' al aw) symOrder ≤ lexValNat (adjAW H' id id) symOrder) →
      P) :
    P := by
  obtain ⟨pA0, pW0, hpA0, hpW0, hLex0⟩ := exists_lexmax_orbit g isH3 isH3 symOrder H
  let e : Fin 17 ≃ Fin 17 := lift17Equiv hpA0.1 hpW0.1
  let H' : SimpleGraph (Fin 17) := H.comap e
  have : DecidableRel H'.Adj := Classical.decRel H'.Adj
  have hK5' : H'.CliqueFree 5 := comap_cliqueFree 5 hK5 e
  have hI4' : H'ᶜ.CliqueFree 4 := comap_compl_cliqueFree 4 hI4 e
  have hDeg' : ∀ v : Fin 17, 6 ≤ H'.degree v ∧ H'.degree v ≤ 7 := fun v => by
    rw [comap_degree_eq]; exact hDeg (e v)
  have hN0' : ∀ i : Fin 6, H'.Adj 0 ⟨1 + i.1, by omega⟩ := fun i => by
    change H.Adj (e 0) (e ⟨1 + i.1, by omega⟩)
    rw [lift17Equiv_zero, lift17Equiv_A]; exact hN0 (pA0 i)
  have hW0' : ∀ w : Fin 10, ¬ H'.Adj 0 ⟨7 + w.1, by omega⟩ := fun w => by
    change ¬ H.Adj (e 0) (e ⟨7 + w.1, by omega⟩)
    rw [lift17Equiv_zero, lift17Equiv_W]; exact hW0 (pW0 w)
  have hW' : ∀ i j : Fin 10, i.1 < j.1 →
      (H'.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false) := by
    intro i j hij
    have hne : i ≠ j := Fin.ne_of_lt hij
    change H.Adj (e ⟨7 + i.1, by omega⟩) (e ⟨7 + j.1, by omega⟩) ↔ _
    rw [lift17Equiv_W, lift17Equiv_W, W_adj_symEb10 hW (hpW0.1.ne hne), hpW0.2.1 i j hne]
    simp [symEb10, hij]
  have hH3' : isH3 = true →
      (∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
      (H'.Adj 1 14 ∨ H'.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1) := by
    intro his
    obtain ⟨h0, h14⟩ := hH3 his
    have hpA2 := hpA0.2 his
    have hpW07 := hpW0.2.2 his
    have hw0_eq : (⟨7 + (pW0 0).1, by omega⟩ : Fin 17) = 7 := Fin.ext (by dsimp; omega)
    have hw7_eq : (⟨7 + (pW0 7).1, by omega⟩ : Fin 17) = 14 := Fin.ext (by dsimp; omega)
    have h0' : ∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2 := by
      intro a
      change H.Adj (e ⟨1 + a.1, by omega⟩) (e ⟨7 + (0 : Fin 10).1, by omega⟩) ↔ a.1 < 2
      rw [lift17Equiv_A, lift17Equiv_W, hw0_eq, h0 (pA0 a)]
      have hd := hpA2 a
      simpa using hd
    have h14' : H'.Adj 1 14 ∨ H'.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1 := by
      have h1_0 : (1 : Fin 17) = ⟨1 + (0 : Fin 6).1, by omega⟩ := rfl
      have h2_1 : (2 : Fin 17) = ⟨1 + (1 : Fin 6).1, by omega⟩ := rfl
      have h_adj14 : ∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 14 ↔ H.Adj ⟨1 + (pA0 a).1, by omega⟩ 14 := by
        intro a
        change H.Adj (e ⟨1 + a.1, by omega⟩) (e ⟨7 + (7 : Fin 10).1, by omega⟩) ↔ _
        rw [lift17Equiv_A, lift17Equiv_W, hw7_eq]
      have hp0 : (pA0 0).1 < 2 := of_decide_eq_true ((hpA2 0).trans (by decide))
      have hp1 : (pA0 1).1 < 2 := of_decide_eq_true ((hpA2 1).trans (by decide))
      have hpne : pA0 0 ≠ pA0 1 := hpA0.1.ne (by decide)
      have hp01_val : (pA0 0).1 ≠ (pA0 1).1 := Fin.val_ne_of_ne hpne
      rcases h14 with hA1 | hA2 | hcard
      · by_cases h0z : (pA0 0).1 = 0
        · left
          rw [h1_0, h_adj14 0]
          have hx : (⟨1 + (pA0 0).1, by omega⟩ : Fin 17) = 1 := Fin.ext (by dsimp; omega)
          rw [hx]; exact hA1
        · right; left
          rw [h2_1, h_adj14 1]
          have hp1z : (pA0 1).1 = 0 := by omega
          have hx : (⟨1 + (pA0 1).1, by omega⟩ : Fin 17) = 1 := Fin.ext (by dsimp; omega)
          rw [hx]; exact hA1
      · by_cases h0o : (pA0 0).1 = 1
        · left
          rw [h1_0, h_adj14 0]
          have hx : (⟨1 + (pA0 0).1, by omega⟩ : Fin 17) = 2 := Fin.ext (by dsimp; omega)
          rw [hx]; exact hA2
        · right; left
          rw [h2_1, h_adj14 1]
          have hp1o : (pA0 1).1 = 1 := by omega
          have hx : (⟨1 + (pA0 1).1, by omega⟩ : Fin 17) = 2 := Fin.ext (by dsimp; omega)
          rw [hx]; exact hA2
      · right; right
        calc (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card
            ≤ (Finset.univ.filter fun b : Fin 6 => H.Adj ⟨1 + b.1, by omega⟩ 14).card := by
              refine Finset.card_le_card_of_injOn (fun a => pA0 a) (fun a ha => ?_) (fun a _ b _ h => hpA0.1 h)
              simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha ⊢
              exact (h_adj14 a).mp ha
          _ ≤ 1 := hcard
    exact ⟨h0', h14'⟩
  have hLex' : ∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
      IsAutoA isH3 al → IsAutoW g isH3 aw →
      lexValNat (adjAW H' al aw) symOrder ≤ lexValNat (adjAW H' id id) symOrder := by
    intro al aw hal haw
    have eq1 : adjAW H' al aw = adjAW H (pA0 ∘ al) (pW0 ∘ aw) := by
      funext i j
      unfold adjAW
      by_cases hij : i < 6 ∧ j < 10
      · simp only [hij]
        apply decide_eq_decide.mpr
        change H.Adj (e (⟨1 + (al ⟨i, hij.1⟩).1, by omega⟩ : Fin 17)) (e (⟨7 + (aw ⟨j, hij.2⟩).1, by omega⟩ : Fin 17)) ↔ _
        rw [lift17Equiv_A, lift17Equiv_W]; rfl
      · simp [hij]
    have eq2 : adjAW H' id id = adjAW H pA0 pW0 := by
      funext i j
      unfold adjAW
      by_cases hij : i < 6 ∧ j < 10
      · simp only [hij]
        apply decide_eq_decide.mpr
        change H.Adj (e (⟨1 + (id (⟨i, hij.1⟩ : Fin 6)).1, by omega⟩ : Fin 17)) (e (⟨7 + (id (⟨j, hij.2⟩ : Fin 10)).1, by omega⟩ : Fin 17)) ↔ _
        rw [lift17Equiv_A, lift17Equiv_W]; rfl
      · simp [hij]
    rw [eq1, eq2]
    exact hLex0 al aw hal haw
  exact hcont H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex'

theorem refute_canonical (g depth tokBits chunkBits steps : Nat) (isH3 : Bool)
    (clqWits degWits : List Nat) (h3Mask : Nat)
    (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat))
    (specs : List (Nat × Nat × Nat)) (sMask : Nat)
    (extra : List (Nat × Bool)) (chunks : List Nat)
    (hOrd : symOrder.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true)
    (hAutsA : autsA.all (checkAutoA isH3) = true)
    (hAutsW : autsW.all (checkAutoW g isH3) = true)
    (hSpec : specs.all (fun sp => decide (sp.1 < autsA.length) && decide (sp.2.1 < autsW.length)) = true)
    (hCheck : checkInstanceExtra g depth tokBits chunkBits steps isH3 clqWits degWits h3Mask symOrder autsA autsW specs sMask extra chunks = true)
    (H' : SimpleGraph (Fin 17)) [DecidableRel H'.Adj]
    (hK5' : H'.CliqueFree 5) (hI4' : H'ᶜ.CliqueFree 4)
    (hDeg' : ∀ v : Fin 17, 6 ≤ H'.degree v ∧ H'.degree v ≤ 7)
    (hN0' : ∀ i : Fin 6, H'.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0' : ∀ w : Fin 10, ¬ H'.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW' : ∀ i j : Fin 10, i.1 < j.1 →
      (H'.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (hH3' : isH3 = true →
      (∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
      (H'.Adj 1 14 ∨ H'.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1))
    (hLex' : ∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
      IsAutoA isH3 al → IsAutoW g isH3 aw →
      lexValNat (adjAW H' al aw) symOrder ≤ lexValNat (adjAW H' id id) symOrder)
    (hExtra : ∀ p ∈ extra, p.1 < 75 ∧ aOf H' p.1 = p.2) :
    False := by
  have hOrd' : ∀ p ∈ symOrder, p.1 < 6 ∧ p.2 < 10 := by
    intro p hp
    have h1 := List.all_eq_true.mp hOrd p hp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  have hSpec' : ∀ sp ∈ specs, sp.1 < autsA.length ∧ sp.2.1 < autsW.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp hSpec sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  let a0 := aOf H'
  have ha0 : ∀ (i j : Nat), i < 6 → j < 10 → a0 (15 + i * 10 + j) = adjAW H' id id i j := by
    intro i j hi hj
    simp only [a0, adjAW, hi, hj, and_self, ↓reduceDIte, id_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact aOf_AW hi hj
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hOrd' hLex' hAutsA hAutsW specs 75 a0 le_rfl ha0 hSpec'
  have hAllValid : ∀ cl ∈ clqWits.filterMap (clqClause g) ++
      degWits.filterMap (degClause g) ++
      (if isH3 then filterMask h3Mask h3Clauses else []) ++
      filterMask sMask (symClausesAux symOrder autsA autsW specs 75) ++
      extra.map extraClause, validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1234 | h5
    · rw [List.mem_append] at h1234
      rcases h1234 with h123 | h4
      · rw [List.mem_append] at h123
        rcases h123 with h12 | h3m
        · rw [List.mem_append] at h12
          rcases h12 with h1 | h2
          · obtain ⟨w, _, hw⟩ := mem_filterMap_exists h1
            have hclq := clqClause_sound hK5' hI4' hN0' hW0' hW' hw
            exact validCl_agree hclq.1 hclq.2 hAgree
          · obtain ⟨w, _, hw⟩ := mem_filterMap_exists h2
            have hdeg := degClause_sound hDeg' hN0' hW0' hW' hw
            exact validCl_agree hdeg.1 hdeg.2 hAgree
        · by_cases his : isH3
          · simp only [his, ↓reduceIte] at h3m
            have hm := mem_filterMask h3m
            obtain ⟨h0', h14'⟩ := hH3' his
            have hh3 := h3Clauses_sound h0' h14' cl hm
            exact validCl_agree hh3.1 hh3.2 hAgree
          · simp [his] at h3m
      · exact hSym cl (mem_filterMask h4)
    · rw [List.mem_map] at h5
      rcases h5 with ⟨p, hp, rfl⟩
      have hex := hExtra p hp
      have hex_sound := extraClause_sound hex.1 hex.2
      exact validCl_agree hex_sound.1 hex_sound.2 hAgree
  unfold checkInstanceExtra at hCheck
  dsimp only at hCheck
  cases hload : loadTree depth (clqWits.filterMap (clqClause g) ++
      degWits.filterMap (degClause g) ++
      (if isH3 then filterMask h3Mask h3Clauses else []) ++
      filterMask sMask (symClausesAux symOrder autsA autsW specs 75) ++
      extra.map extraClause) with
  | none => rw [hload] at hCheck; cases hCheck
  | some t =>
    rw [hload] at hCheck
    exact runSteps_sound steps t _ (loadTree_all hAllValid hload) hCheck

theorem refute_of_checkInstance (g depth tokBits chunkBits steps : Nat) (isH3 : Bool)
    (clqWits degWits : List Nat) (h3Mask : Nat)
    (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat))
    (specs : List (Nat × Nat × Nat)) (sMask : Nat) (chunks : List Nat)
    (hOrd : symOrder.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true)
    (hAutsA : autsA.all (checkAutoA isH3) = true)
    (hAutsW : autsW.all (checkAutoW g isH3) = true)
    (hSpec : specs.all (fun sp => decide (sp.1 < autsA.length) && decide (sp.2.1 < autsW.length)) = true)
    (hCheck : checkInstance g depth tokBits chunkBits steps isH3 clqWits degWits h3Mask symOrder autsA autsW specs sMask chunks = true)
    (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hDeg : ∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (hH3 : isH3 = true →
      (∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
      (H.Adj 1 14 ∨ H.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1)) :
    False :=
  with_canonical_lexmax g isH3 symOrder H hK5 hI4 hDeg hN0 hW0 hW hH3 fun H' _ hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' =>
    refute_canonical g depth tokBits chunkBits steps isH3 clqWits degWits h3Mask symOrder autsA autsW specs sMask [] chunks
      hOrd hAutsA hAutsW hSpec hCheck H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' (fun _ hp => by cases hp)

end OMA.R55

private def clqWits_g0 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,3845,7685,15365,30725,61449,122889,245769,245777,1841,131889,196913,4364,4372,4388,4420,4484,4376,4392,4424,4488,4400,4432,4496,4448,4512,4544,8460,8468,8484,8516,8580,8472,8488,8520,8584,8608,8640,16652,16676,16708,16772,16664,16680,16712,16776,33036,8724,8740,8840,8752,8784,8848,8800,8864,16908,16916,16932,16964,17028,16936,33292,33300,66060,17428,17444,17476,17540,17456,17488,17552,17504,17568,33812,33828,66572,66580,66596,132108,34840,34856,34888,34952,34864,34896,34960,34912,34976,67608,67624,67664,67728,133132,133144,133160,133192,133256,133168,133200,133216,133312,69652,69668,69700,69764,69728,69792,135180,135188,135204,135236,135300,135312,135328,139276,139284,139300,139332,139396,139288,139336,139344,139360,139456,2104,2152,2248,4148,4244,4196,4208,8244,8248,16428,16460,16524,16436,16560]
private def degWits_g0 : List Nat := [1974222,6407055,6407567,6408591,6407823,6408847,6409359,6412431,6407951,6408975,6409487,6411535,6412559,6409743,6411791,6412815,6413327,4434321,4433553,4435089,4438161,4433681,4434705,4436753,4435217,4437265,4438289,4435473,4438545,4439057,485011,486547,488595,485139,486163,488211,486675,488723,489747,975253,1950103,1950487,1951255,3899801,3900057,3900185,3900697,3901721,3900953,3902489,3905561,7799195,7799451,7799963,7799579,7800347,7801883,7210397,7211421,7213469,7210653,7211677,7213725,7212189,7214237,7215261,7210781,7214365,6039327,6040351,6042399,6040863,6042911,3695521,3696033,3697057,3699105,3696289,3697313,3699361,3697825,3699873,3700897,3696417,3697441,3699489,3697953,3700001,3701025,3698209,3700257,3701281,3701793,597827,601923,603971,351043,4283203,114243,343619,605763,613955,237123,368195,630339,1154627,466499,728643,1252931,2301507,1646147,2694723,355907,1160771,386627,358979,375363,1161795,383555,645699,1169987,481859,744003,1661507,2710083,498243,760387,1284675,2333251,2464323,2726467,3250755,1514051,2562627,4659779,1776195,2824771,3742275,387651,879171,881219,1684035,3256899,1145923,2194499,384067,646211,744515,1662019,760899,1285187,2333763,1416259,2464835,2726979,3251267,1514563,2563139,4660291,1776707,2825283,5446723,6495299,3742787,388163,2452547,391235,1407043,2455619,3258435,2480195,2742339,3266627,1529923,2578499,4675651,1792067,2840643,3758147,5478467,6527043,925253,953925,955973,1727045,1481285,2529861,1874501,3447365,3021381,1727557,957509,1481797,2530373,1875013,3447877,3808325,971845,1497157,3577925,6068293,5782599,7355463,7354953,5298761,7369289,6328141]
private def symOrder_g0 : List (Nat × Nat) := [(0,3),(1,3),(2,3),(3,3),(4,3),(5,3),(0,4),(1,4),(2,4),(3,4),(4,4),(5,4),(0,5),(1,5),(2,5),(3,5),(4,5),(5,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(0,2),(1,2),(2,2),(3,2),(4,2),(5,2),(0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(0,9),(1,9),(2,9),(3,9),(4,9),(5,9)]
private def autsA_g0 : List (List Nat) := [[0,1,2,3,4,5],[1,0,2,3,4,5],[0,2,1,3,4,5],[0,1,3,2,4,5],[0,1,2,4,3,5],[0,1,2,3,5,4]]
private def autsW_g0 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9],[9,8,7,6,5,4,3,2,1,0]]
private def specs_g0 : List (Nat × Nat × Nat) := [(1,0,16),(2,0,16),(3,0,16),(4,0,16),(5,0,16),(0,1,16)]
private def chunks_g0 : List Nat := [
0x686842ace0c08188d267e4b276b0f8a328334f0943c12188b8200201f87c22c00a47584218e641a1a105338f6180988052c4da3497ecf97cb83e2b36bd0fa7e821a82c4722ac090085690423e1f0784580148eb08431cc834342150507d9c7b0c08052c4692159f92c9dad982b189b9e87c380052a0812a81321c08f8ac1e1160050431cc8340141f66338f6180988052c4692159e4715ab56645240040a703ebd003e2b078458014108283ecc671ec3013100a588d242b3c8e2b7a1f4fd040611482b0d8ac1e11600523ac210c7320d0d0854147c3d86026200fb319c29621c1a485008319e45c911d6193b589467a5d369c8413f1583c22c00a47584218e641a1a10a82998ce3d860262075bc5887c433499f9223e4ed6f23e9c8dc0522ac15a41041084ba719e9b4a1df0f83c22c00a47584218e641a1a10a828f47b09bc9d6f13e9c8dc7c43014d480626d1a4bf67cbf252ec985ad647468619c45582b4829358908181fb086c5c9a4d89c4c0d1bf860985d31083e0f08b00291d610863990686842a0a3d84d1a7a75bc5e47c431f4e46e029a900c4da3497ecf1ecbf252ec985ad6d323918661813898380d4c8bc4fe1865b3357268f102c210507c40a0784580148eb08431cc8343427b1584cf4eb793c4fa72371f10c053520189b4692fd9f2f9705996ccd5c9a3c0ff0983c22c00a04cf67a46bade4f13e9c8dc7c43014d4809f07037423a1cc3391583c22c00a084267b3d3c5d6f23e218fa7237014d4802e311a4cf27ae49cce0b070361050007c2c1160500e73f0b15cc16078523ac210c7320d0d085440c46933f2593b584d96ce1eb4c6705158d9329c188c04e26178340be130784580148eb08431cc834342150988196ce623499e3dc964ed6d319c1594893d8a7582b153e03c7d4cbd1e430382140217f1584581220f43882b08b00291d610863990686842a4f10649899344b4ad67b1eb4c670514888b9a1504580eb77bb8e07d3f1f010914b218211084580130f9edd6ef77436227d391f010d0983c22c00a475840a10470f6c4c8349a0cfd0e482b93b584c42f4789f4fc6e42c10d53682c2e489347a50180d1209d3815f0983c22c00a47584861004c151c621ecf990693419fa1c9057276b9b41442f242a1c026a85c8d2a930609538271303427e2108b00fa6e3e1b40b0b352042200507c4200a084da0a739b8e4e536220fe0d5828426d381ac14e9371ca220c4828286f36220db0d35828e0a751b9d07f36398d7113782d2210784580143d88100030d085e86e4244404e1003c22c036c34f880009c4211600503e7b75bbddc7242445070d0434401472388fe1f709f8dee3444341cb0f83c22c00e04820134787550a50f0c44a0217311901a10391c41f70b8cfe6f8683b81308b00287b41bb8a207238ce420f83c286b01b9dcae6371fcd888392181ad0d03c22c00a475841c09040261e5469060a6120045cc88e641a1a10adc260f08b00281c09040261a53294630518015c13078523ac212aa34824180045cc88e641a1a10ac034148eb0b45a320559318085022c00a0714ca35404c202401020028c684c1e116007024101880826a51401460c98c38280f08b003812080b988c88c0e199258f6b1f27b019addcef869c81170984580a3500784aa21407448085048231508441f17b75bd8370694602280883c52c460b4a30cf8ec7185906868468ccd56ae3d26974bd7fb4604542317b85bf81009848540f0830d8ac16946112cf8ec7185906868725a2c9e8ed62110358501f4e0b4e26a1a331043b160ea263c8a448e90f2e0686a0834512a26b0c9985be0f65b3994121503c20c36288440d60f8b758c14e461122c388503415098f221a098a81e1061b1442206b07c5ac153271a518448a058cf8ec70e2c2c81a9a1a17e8d19c140d04c79102e0892c172b150a4070bf848541061b1442206b3044cd28c2259f1d8e1c58590353434392d164f476b1409e696765b381e5c1113c720bf07b1442206b07d82d28c33e3b1c61641a1a1c968b27a3b58a06410558ad5441210f84c1213839803946827c202a61b143ec14e60da51844e08e23d6633868f1f33eff8010f454c36288440d61689982d28c2259f1d8e1c58590353434392d164f476b144d0136707b2d9c5c282e97c4e2a0880e520af8e4543261b1442206b07c5ac16946112cf8ec70e28161640d4d0d0e4b4593d1dac5044080e486091603d385cb3b2d9c50272e833e1062b583ec1694619f1cc83432593cb8e53995cb40722a1930d8a2160c611244388e468140d04c785980e596cdd50a986c510881ac2d54b0630898ec70587161641a1a1c90eb4593d1dac772c1e12a561a95172b00bf1cb1442206b305a51867c7638c2c83434392d164f476bd2e9b4eacb0c9558408ac64101530d8ac663884401f16a35127141204f26a7883d062b32c086943c84054c362b198e216b07da489679c504812e3c9e26e391b4644f5c9399c3449a701a26e8c996cc66ea8202a61b158cc7108803e2d46b49137f38a0903803cbc9e26e36a0dbe9c8160b074a1e562bc4a5561023e320a0a986c56331c42206b07c5adf692263b1c4e33ce28240b0b202c1a1a9e4d0661bb42102e5207835a4a4464392c16c32683302ec7652510d5227f082e5785310e46a585c9517a41ab6db46310d4282a61b158cc710881ac1f16b7d22d244c714c9c679c50390140b0686a6803a91490817064b95d15413e322b96ac421930d8ac663b585ad244c7638cf61641a1a1c968b27a3b58a0428175bb2028241a2013d108a986c56331dac1f16a263871c834064354e0e42834d50850503b0846ac362b198ed60f8b538898e641a02141424de98889fc0f41cb0d8ac6638c9ac2d692263b1c1333d8590686872498d164f476b1409c128275bb8fd0d04007c6ac362b198ed60f8b5a4891633d069c093b1dcf0601e8fc823f9bc0f7190a986c56331dac1f692263b1c679c58590353434392d164f476b1408064821c8b1069c7a0982427b3b0196ce0991c917f58600963527970a0bc13f88186c56331dac2019349131d8e2059e7161641a1a1c968b27a3b58a07a5c1c89dbecb670889e03f1c8a986c56331dac1f168806439692263b1c408ac4ccf38b0b20123534181a1c968b27a3b5e574a2813e5b4d679ab2c26473a92d5ab0211041025f1e8a986c56331dac1f1688064d244a993881679c4506a1cb2d9c1423dfc2a79c004f043cc1aeda91b269d0d00df1c8a986c56331dac1f1688064d244c7638a64e1ad02cf38b0b20343534199a11d5fc7780c160c7cbb1c9e63e3c901362c5caa067c72c0d530d8ac663b583e2d100c8568953204e2281c972344d3a370d0e0041a74391530d8ac6638b441aa449ad0271a88f2a44d90c0722a61b158cc76b07c5a20692263b1c35a059e7161640d4d0d0e4b4593d1dac64274e0b2723a1d8d2061a830f2a25c80057c64c362b198ed60f8b440d244c763881679c58590353434392d164f476bd28a34c321c8b13812cab7d819665b3827352412f2eb33a908b85003889745215f8c854c362b198ed60f8b440d244c76388135b3ce2c2c81a9a1a1c968b27a3b58a012264e0e47a3a1d8d2070680068785ca885fc72cb67328282a61b158cc76b0b758d244c7638cf389e585906868725a2c9e8ed6287d17044960b9500fe3d62b198ed616b4a3b1c03b3d85906868725a2c9e8ed628048212161cb158cc76b0b5a51d8e33d85906868725a2c9e8ed7a5146996432048e486ad2110411d192a464c56331dac2d6947638cf61641a1a1c968b27a3b5e9451a604ac95c420382121d1c8a986c56331dac1f69476382c67b0b209c6809b4392d164f476bca8a04f96b3b2c90b0cb807c64c56331dac2d6947638cf61641a1a1c968b27a3b58a064201cb2d9c461e9015cad2410c1201f1030d8ac663b583e2d1c8f464d244c7638cb0a33ce2c2c81e5a013d0e4897a2c9e8ed628201653826ca8272c48cb847c802a61b158cc76b07c5acb6505026d244c76382cd633ce2c2c83434392d164f476b140244c5f363c5e46d37190ba5e2c971f55533b60c60c48064e73315f96454c362b198ed616b0026cb65349131d8e0b358cf38b0b20d0d0e4b4593d1dac500932174bf4e2e3e8f54d373cde4880af97cc85d2fa2db2636b9801661497c40c362b198ed6168f47232692263b1c65b3828cf38b0b20463cb416613d0e4891a2c9e8ed628049904c5d2017d16d96b980c6610587fc80c36331dac1f16a99382816024814d373cde4888100d82a61b158cc76b07c5aa64e05026f2728a03a5e371c413551e190ced8b298d200ce90186c56331dac1f168e46420488f9a48965b399414679c50446d61e5e4f156860266e3920cda2b1312c1a5eb213e8273269d1b81bf1e8a986c56331c3e201934912df679c53834665ff0182c18e5223e410630991c8c854c362b198ed60f8b440df692254c9c679c4503416025997fc060b06395d90d5c3df0e586c56331dac1f1688064d244b7d9e7153270d445140b01328252bc72795a1724f323993432dd3b81fc72141530d8ac663b583e2d19081a4898ec71be3d679c5859053270d4d0140d059a11d0ec723e0490d5c4a96972704d9b8f2b619f1c8c986c50a081be3d942b50391530d8ac663b583e2d692259e71350e5801409270682c6640efe3ec060b06bb107040c362b198ed60f8b472d244b0028cf388488a6a4e33058afbfc0f003ec160f08189df440cb6732980c362b198ed60f8b758d244c7638cfbfb0b2012c03414c9cc1684502cc188028820a8408f845bae16c532a02102910c077c282a61b158cc76b07c5a32692263b1c679c4f2c2c81a9a1a1c968b27a3b58a0722c41a71e2f31359f2a826584f2c59241732eb03a92c3fe391530d8ac663b585a32692263b1c679c4f2c2c83434392d164f476bd28a34c39591004d6704b2c8eb056908820808f8e454c362b198ed60f8b464d244a999e71141a880cebfe0305835d8f812fa2e165e6f2447880df1530d8ac663b583e2d692263b1c532719e7161640686a68333423abf8ef0182c1aec7d067d0f0b95e05f90054c362b198ed60f8b464d244c7638cf389e58590353434392d164f476b14101043e78bc8da6e4bb7c8a9c665ff0182c1e10303906a28b9441e484c84d2ed4863e3961b158cc76b07c5ac044c6a0071269d038686e3814c6914022a8a1530d8ac663b583e2d60349131d8e33ce2c2c81a88ad0d0e4b4593d1dac508a1ca724efe2e4689a7434371c0083484fc7351a930d8ac6638b5127122934972163f854c56331dacd28ec704ccf61641a1a1c968b27a3b58a2cf46fb2d9c1332b0d8ac6638b438d244c7638cf389ed859025bc9d6f1681d4e5a12e13c45d4bb2d9cc061b158cc70f8b5129c389ec2afe719454c362b198ed60f8b464d244c7638cf38b0b206a7d340b9a1c968b27a3b58a012264e100b2f37922013e405a0a986c56331dac1f16b49131d8e33ce2c2c80e48ad05341b423a1d8f20e4daff0802a61b158cc76b07c5ad244c7638cf38b0b206a6868725a2c9e8ed7a513e99382c190f67434665ff0182c1e107c4481c0164792e1296821f190a986c56331dac1f16b49131d8e33ce2c2c81a9a1a1c968b27a3b5e945027d3270583220110cb3a1a2bd98189d9e64e9704514b91a269d0d025f19371be6811a186c56331dac1f16b01a4898ec719e71616408ad06668725444be8b264bd1dac50274e0b20d21041d09adc6f9a023f45153158cc76b34a3b1c67b0b20d0d0e4875a2c9e8ed63bac545156a230054c362b198ed60f8b5a4898ec7058cf38b0b20121a1a9a0a68b47e41a11d0ecb83c26d6ea88a03fced96ce9cb0d8ac66387c5ad244c7638cf38a09859078bc9a07241e8725a2c9e8ed6274e055fc205bae16c532a02023f3a61b158cc76b34912cf3893c2aa0ab2d9cca1530d8ac663b583e2dd6051a4898ec719e7161641a1a1c968b27a3b58a04e9c163e8b8224b15817f3961b158cc76b07c5a3d692263b1c1933ce2c2c81a9a1a1c968b27a3b5e944fa64e1005844944e5046c3f851e6c0099b496652ed38b933269cdb8de3c0afccae578bc996ce650a986c56331dac1f168c8e272419b4ddac6947638cf61641a1a1c968b27a3b5e944fa64e10088185524428131e194bb5526cccb84e0bae45ff391530d8ac663b583e2d4e0f5122c57860e2f179244d445369ba4e1a96cde705c1e136b7544500fe502a61b158cc76b0b458d244c7638cf38b0b206a22b4343921d68b27a3b58ee4e5c5a22aa551268f27609f938a986c56331dac2d600b1a4898ec719e71616408afa684cb4392269cf45936eb71bda3b59dcf02804827e4e6c1530d8ac663b585a2c692263b1c679c504c2c81a88ad0d0e4b4593d1dac50af3cad0b8fa99134e6dd6e378ee7804857d5ec01530d8ac663b585a2c692263b1c679c5859022b4343921d68b27a3b58a077581e41a764d39b75b8de3b9e01211f5a30054c362b198ed60f8b4586c692263b1c679c504c2c8048d44596cde70d053170784dd08e8775b03fabf4eb409015aaf6311063261b158cc76b349131d8e33ce2c2c83434392d164f476bd2e9881446633864818087c8a3d56ac88807f0fbadda7f140454c362b198ed619511a4898ec7048816733d859068687243ad164f476b1409477912007dd6ec4401fc802d1530d8ac663b586544692263b1c1220598ce679c585901a1a9a00fd0e48745cd164f476b14094760c9ca4cd8f14187d8127941cc2c570bae44fe1f61b158cc7195107a8966338e245572b486e200b454c362b198ed6a2349131d8e0924acc6733ce2c2c847868d0d6687243ad164f476b14094760c0407d06c0191ade2f33d9b0ff39039701e45242c15c4017f8c854c362b198ed244c719e71c8343259319cda88cc670d26d662b198ed28e33f20d0c964c54a2ca30542d61b158cc76947638cf61641a1a1c968b27a3b5c1602d612892749a1b02055b15098462463b198b1d8e349859067b434392d164f476b8289c4a0eb4e986c7633163b1c6930b20cf6868725a2c9e8ed73a16c05ac3712a6d342812098462707785acb6732986c76331689ac8ec71a489616419e71423434392d164f476b198df4a9cd36572c989a9241e5c28af57c4f282582ff3a61b1d8cc58ec71a4c2c833da1a1c968b27a3b5ce8662816a704c27b3e05acfbf059f449d33053a63b198b1d8e3498590bf343257fd0e4f01a269e8ed72a24959ec363b198b1e8ec7113ac61640e284680d34392d125727a39b5af4a281d0904ba606260d6f2364e4b80f229256415f9d07eb05d0b19ab259ca7b2819b69f517814d4582b048b47345fda2eb88cc6ccabf5fda2eb88d9125ebfb45d7623972fed1b014997f68d78a4abfd7063cbfd68594bfb45d71198c4e67159a6162f379cceb2b40f612fed175c46631399c5669858bcde733acacfbe3abfb45d71189c530b178cc6e3d51c5fda2eb88c4e29858bc66371ca8c306ed7b1305836d0c5d7f68b4da9836c2c557f68bae23138a6162d1e847afed175c46631399c5669858bcdb051cd47309828d12357f68bae23138a6162d82904a417f68bae23308c2a317f68bae2116445afed175450d14bfb45d71198c4e67159a6162f379cceb2908f421f811138021abfb45d71198c4e67159a6162f367d61f57f68bae23138a6162cf883e308f613db04f413d2fed175c46631399c5669858bcd9d9876611d0274609cc2735fda2eb88cc1c8a725fda2eb88cc627338acd30b179b3fb0febfb45d71198c4e67159a6162f36c13f34fcbfb45d7107021c17f68ba9bc66f5fda2eb88cc1b8a6e5fda2eb883690dabfb45d4d83362fed06b11ad7e6a09a97f68bae233189cce2b34c2c5e6cf0c3c2fed175c462714c2c59dd0775fda2eb88cc1a4a695fda2eb883410d0bfb45d4ce333afed06611997f68bae233063298d7f68ba9846615fda2eb88cc180a605fda2eb882f90bebfb45d4bc32f2fed05d11757f68bae233189cce2b34c2c5e6f399d65111e445fda2eb88cc627338acd30b179bce675944279097f68bae233189cce2b34c2c5e6f399d650fde3f14020abfb45d71198c4e67159a6162f379cceb2862f18afed175c46631399c5669858bcde733aca16bc5abfb45d71198c4e67159a6162f362860a17f68bae233189cce2b34c2c5e6c4ec13afed175c462714c2c58990265fda2eb88cc627338acd30b179b60895a255fda2eb88c4e29858b608912246130446211b043e10fafed175c46631399c5669858bcd87981e5fda2eb88c4e29858b0ea03ac20e0438c10d8436ef783b58ac363b193074c2fed175c46631399c5669858bcde33398dceb2998cd62b0d8ec66935b3f8fbfe8321806868725a2c9e8da76b07fc0600fa1a04c79012be97f68bae21107037a250483408196985fda2eb884c2260ae474ba8d86b369bd1070054112bfb45d71198c4e67159a6162f36c13f1c9c6e8361acdc6f3f82ed055fda2eb88cc399ce723a24070509c57f68bae233189cce2b34c2c5e6f399d6500de2f275a0cda84449b80b801afed175c46631399c5669858bcde733aca4100d087f38bb0dc6c025c06bfb45d71198c4e67159a6162f379cceb298376419c9080944322f7738afed175c43cdda83369b0e203500d7f68bae21030d411be23057820ce287033a0abfb45d71198c4e67159a6162f379cceb2982843f9f9046f4081ed115fda2eb88cc627338acd30b179bce67594c140c35087e8220d128704621abfb45d710ef7a204da6b41a1c02b86afed175c46631399c5669858bcdbb1c2ed41220fe7d3e1c813584afed175379b0d60034157f68bae233189cce2b34c2c5e6d82f4771b8fc6b014a08bfb45d71198c4e29858b75bc9e27c371b40af6aafed175c466184088d934e8e06e1a58d456e102bb5969c2b25fda2eb88cc627338acd30b179bc66731b9d6567f1fa0c83434392d164f4633b58a1307d409d57635c1e081be355fda2eb88c4e29858bc66341f8fc83424d091f1d21b25242c09adf3ae0eabfb45d710d46a990c645fda2eb88cc627338acd30b179bc66731b9d652854099cfe3c4c2c15e8320d0d0e4b4593d1dac5027168241bed65fda2eb88cc350cad639957ec260b0dd6135027180e53534afd7f1e60305837f23605441e8f83187f30982733a0649025fda2eb88cc309d6f17930c26a04e301ca6a390f237103a0fb08ad26b71bee0341a411e7f2fed175c46631399c5669858bcde33398dceb29827e408b237018867f1e741f6832184682b7424dd1371bfa33469010280bfaed7f68bae233189cce2b34c2c5e6d82fe4c2ecfe6e72ba0fc6b439b41984c2fed175c46631399c5669858bcdb05fce471385c66f441f90e0eb3f97f68bae233189cce2b34c2c5e6d82bb373f9cae83f1ad0e6d0659fcbfb45d71198362ecdcfe73220da0d63f97f68bae233189cce2b34c2c5e6d827e359bcd86e05c9fcbfb45d710e973ba8d86b37a210e6d053576bfb45d71198c4e67159a6162f36e4711fdc985f155764e299480c64b2fed175c46631399c5669858bcde33398dceb2982cb676b426c3372133f8f606b341906864b4393d10cf47a4141652c7c368240a881327079572f351b0632ed4818674801c3273999382eb923f9657f68bae233189cce2b34c2c5e6f199cc6e7594f179b998ac363b1980cb676b4266c3f9b9087b6967f1f7ed655c097fd0640bf806864b4393d168ed62869d769e5d6a8f0969c0789812505e2e97c4e291500e53f4b2fed175c46631399c5669858bcde733aca502645026138b05a09b1657f68bae233189cce2b34c2c5e6f399d65305c6ec773c1047a379fd087e03e864bc5eae4a0512a14c107112fed175c46631399c5669858bcde33398dceb29042c6963f3f7ec8681a192d0e8b27a3b58a05a151097178bd5c950a6080bf8557f68bae233189cce2b34c2c5e6d82ee77bad0e7ed4c84281273ad725c20557f68bae233189cce2b34c2c5e6f199cc6e75942061b2d9dad6963f3facbf643417f686874580c968f276b698cc2428502706e2c110840a1a0a0547904272e6725c40bb1daeb3fa201243f0a2fed175c46631399c5669858bcde33398dceb296eb85b30d96ced6b4b1f9fd65fb21a0085fda1a1d160324532a68f276b698cd41824e0a30637166a40a3d190f02859979355ead57110860923f8517f68bae233189cce2b34c2c5e6f199cc6e7594c365b3b5ad2c7e7f597ec8682fed0d0e8b0192d1e4ed6d3090cd41824e0a04222c18dc58050d08020321e050b32f26bf87aaf56ab888430491fc40101f6115a4da620a3091408614590852e2e3d40cb87c82488612325fda2eb88cc627338acd30b179bc66731b9d6532d9dad61b4b1f9fbf6b321a0bf93da1a1d16002b92d1e4ed6d319848509c500dc582210814343c9cc109c810b971d8eb769fd100920f88174bb2a9581240bafed175c46631399c5669858bcde33398dceb2828c365b3b5ad2c7e7efdacbfe4341806864b43a2c9e8ed6d319848509c500dc58221081434152cc16745c40bb1d6ed3fa20123df0aafed1750a582a66635d68d8674506581508b3ae2208afed175c46631399c5669858bcde33398dceb2afd7fc7e7f0190d034325a1c9e8b476b698494aa04e0a0602219262e4cbd68dc6dac0286852112705e6b341e4d82ab95dae8ac5504907c225c2c8544155fa8138cbd6eb0224f272e42f462cd1478152e51e2172311d2c17185d7f68bae233189cce2b34c2c5e6f199cc6e75958fcfe4340d0c96874593d18ced6281309c4099ba5dc6acb666ab57aed86c765b3da04843e1252e502335fda2eb88cc627338acd30b179bc66731b9d6563f3f90d034325a1d164f476b19b4c649c50609303018e0ee4cbd68dc6dac028a4351581446391d8f13c8e3cc22b70a4dc30570e5c5c90fc6573b906e4bfb45d71198c4e67159a6162f378cce6373aca1363f3f90d034325a1d164f476b198c84099ba5dc6baacf048121c09f8c97f68bae23138a6162c6c26048d56355fda2eb88cc627338acd30b179b0f0df54127ddd7f68bae233189cce2b34c2c5e6c442106881e205fda2eb88cc627338acd30b179b608970223ca09c50241303aad360ddafb7c1b497f68bae233189cce2b34c2c5e6f399d65306fd7f6867f2580d064f03a1d108f29a3d20904c331289c1c0bf68afed175c4661a66369344c86132838c4d3169328a815ad7f68b4da9836b2b057f68baddaeec2bcde8f765fda2eb88cc627338acd30b179bce675959fd068745a3d26a6ba95fda2eb88cc627338acd30b179bce675959f19e8343a91b8d8116d4afed175c46631399c5669858bcde733acad5678102d0f04a9a95fda2eb88c4e29858b0e8b354125e797f68ba8301c0d451b23975aea45785fda2eb76bbb0af06610e87639068ecf675f857ed0c885a02d160ac123ba5d30394d2260898cf3282ca,
0x1e148eb08431cc834342160802c0037010a06c01090c46005a800291d610863990686840216058006e02140d84c2704c80211600523ac210c7320d0d08042c0b000dc041213a8446250d81ec020784580148eb08431cc8343420a0b04016001b8c408a51286c042e620680613380190608779c80be02078523ac210c7320d0d08042c10058006e27188bc092020523ac210c7320d0d085401a450001e1160050420a0084016a70da915023178005cc40d00c26700320dde7242020fdc00030161058523ac210c7320d0d08553fa450301e1410828200b070c53c28182704a2410310060c0d04d060602bbd0980583c22c010828021013838622f02034507d4e894460b17310061a09bbc0d90583c22c01082802100709c622f021f41a9d1288c162e6200c34137781b00d078504230130bc1a606a644a9a1388d3624140981c90703c22c00a47584218e641a1a10a82802160807b48280c3104027136943a1c69698f8093e9a99f92c9e572d3524cf27b08289d91d6618a644823070a7c20148eb08431cc83434215050042c1e0c6906cc4140dc38d23533c3e120cbfc205c670882e962b1480e5405f840291d610863990686842a010b0786c26d20a06e2704c83e0f08b00291d610863990686842a0a0085836100f0619c36d20a06e310e1a8f42a98cc252731e07c5e1905f864291d610863990686842a010b2953836d20a06e196f375b877049e2e1907844282152a703e1809310601c2699cd9500ca4a219088523ac210c7320d0d08543da4140703a6dae136ad20f83c22c00a08639906806188d267e4b261e1986d3e9b4f094622e1788c4e0bd07830c40f880241d287422c05006c2440903c22c00a47584218e641a1a10a82802160c07c26c4101a820ce0ebc4d8290da9748301b0c46e2a984c6523cae5589a15f0e8523ac210c7320d0d082802160c31038d22e33c9c175ccc54148eb08431cc83434215050042c1e0806027a4140d99cc4350dda4ff6797044174b148a85603817c520f0a47584218e641a1a10aa71349e170934830128c41931003c22c00a47584218e641a1a10a82802160e84de21836311a4cfc964f29a4140984ef33e8246c6e068c132251208c1c15f0f83c22c00a47584218e641a1a10a82802163d04c301e6269050850ebd0fa6e3f07c4c270481c6c234c8bc600d07f874291d610863990686842a0a008583c18d20a1881c691a99e1f090d820ff6717044174b148a8560381fc3e1410c7320d00c311a4cfc964f28334f04820ce68c43c0f08b0028218e641a00a0b018f41809b11a48567e4b266f0e8783e121b04066ce68f43a0f0a47584218e641a1a10aa693c9cd209060251883241f078523ac210c7320d0d085402160c311a4cfc964f29a4140d84c270f01c4a99188bc600d00f87822c00a47584218e641a1a10a82802163e9f030f309b10f46a6933f2593ca6934b951b69b2d3524c28b851282f823e1e08b00291d610863990686842a0a00858307a0331026d23533f25930ee5349a5ca8984fa6cb0266a3724c201be1d078523ac210c7320d0d08542c1862071a48567e4b261db58dd3c9c4d094483118033a1d08b00291d610863990686842a0a00858307a62071a46a67bff245cc9dadf61208339a2a5140882e9629150ac0708f874261c087022c0053b0267a284c22c00a08414013e071d701769f4e4094438381160028f470031f1de7d391f810b0e03c22c00500cf480099f0e006779f4e47e043c301160050420a00a20de7c381e80cb0304580148eb08431cc8343420a0c1e806c46933f55b40b2fe5d2fb0581e1160050420a0080d00ec75c05da7c441f4e409880c1e11600523ac210c7320d0d08541401d505838cdc94bb272fb5aff68187bbd4f8130d077283309094620206f86022c00a47584218e641a1a10a828027d0c33755920b64e5d6b97aff68030f3d8f8137a068de6c0001fc380f08b00291d61086399068684140166ea82d2e97aff6880099f0308476bbce06f4401bc180784580148eb08431cc83434215050059baac905b272eb5cbd7fb44004cf8cb7e040259413898500904f86022c005005d8ee37bc0fa7e039fd6130c00420108b00291d61086399068684022066eab68165fcba5f20084580148eb08431cc834342150506040c46933f2593b58b43e133d8f48e48698cf4a28d30ac9229009a85519861d0382c5d935b86804380d225f0083c22c00a47584218e641a1a10a8283e180988188d2678f72447c9dada633d28a34c2b582cc7f841609c4c1c4c8bc600d0bf8b4291d610863990686842a1f0c08188d2678f72593b5b4f0583a8b16ba708ac1e11600523ac210c7320d0d0854147b0f86040c46933c7b92c9dada633828a5ab0443a14f8860081fc020f08b00291d61086399
]
private lemma ord_ok_g0 : symOrder_g0.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g0 : autsA_g0.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g0 : autsW_g0.all (OMA.R55.checkAutoW 4131253357632 false) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsA_g0.length) && decide (sp.2.1 < autsW_g0.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g0 : OMA.R55.checkInstance 4131253357632 9 9 65536 383 false clqWits_g0 degWits_g0 0 symOrder_g0 autsA_g0 autsW_g0 specs_g0 710905755573299855808942839333451075599065678344093592813936994840634982401 chunks_g0 = true := by
  decide +kernel

private def clqWits_g1 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,16908,16916,16932,16964,17028,16920,16936,16968,17032,16944,16976,17040,16992,17056,17088]
private def degWits_g1 : List Nat := [6529425,6529681,6530193,6531217,6533265,6529809,6530321,6531345,6533393,6530577,6531601,6533649,6532113,6534161,6535185,7799195,7799451,7799963,7800987,7803035,7799579,7800091,7801115,7803163,7800347,7801371,7803419,7801883,7803931,7804955]
private def symOrder_g1 : List (Nat × Nat) := []
private def autsA_g1 : List (List Nat) := []
private def autsW_g1 : List (List Nat) := []
private def specs_g1 : List (Nat × Nat × Nat) := []
private def chunks_g1 : List Nat := [
0x1e40840bd76e9a9b2b0d60001f408510168ccdb23a70c193439e0401e3e851017ed8a200803c810a22a062b72c90200f1f408511488702000b15ab97ac54714183494a942e2e0000aa509413a6a564b8304479000e000562a504c1336444e1834403b410158a1297263c1b6286880260202b15284a5478438306d1bbb02c15934e688241e50b8278102ad3a40725c35626483c82c060522b4e0d92e1e5894250302915a73a64d03244c80858362c16ae3250b0c383020c8b160b8d8a4c74e233268c0e78174d97ca72053233a4cc9a2021a0652f74e5b332c3c2a93240a016817d001af74e5b332c3c2a932508017837d0050376dda0f2b1d494206003819b7d00506643ca9606906fa01b1425498206432433160b571b2a586a93260a0a60a94fa03160b571b2a586a93260a0a7c024fa53b6ed0a8f80a48182801b0132390fa51c8c489b72068c076be5ee490a5484c8df2f72d899d3240d0863e94d5a335a74e13128132a5955ee47960a795007b01a5892ddba6258a8f0669505db12c3c0960c11ec061624170d4a0a4bb74e18a34a908123260d910cd90c16af2e70e8d30d60b57173a686186485ee59933a5c29c29c8ec169d365ca8d4482644e402ad0e9b1288f18e1322f9b9d36250f982e3874d99346072231c26442176440d180e908dd9153674e171a78afcc1a382cbb43674c8e5443c7d02176e9c352864c0a5c3204cd3e30e4e991087d09a325a74c90344c4261178451737267429e141845e1b05c74d19189844c8056e7490d92d2028505a325a74c9a264842609782c171d2c64d0c441265c11a6e74b120a883019af725c99d2c482a601c80d169d36489894402e702136074d961a880cdcb62e74b1a32310fdf2f72d89133a68c884be38f9737244ce9b1287c68e0726c0e9b32390f8f2176d4b11ea054ed89223c
]
private lemma ord_ok_g1 : symOrder_g1.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g1 : autsA_g1.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g1 : autsW_g1.all (OMA.R55.checkAutoW 4139306421312 false) = true := by decide +kernel
private lemma spec_ok_g1 : specs_g1.all (fun sp => decide (sp.1 < autsA_g1.length) && decide (sp.2.1 < autsW_g1.length)) = true := by decide +kernel
private lemma chk_g1 : OMA.R55.checkInstance 4139306421312 7 7 65536 65 false clqWits_g1 degWits_g1 0 symOrder_g1 autsA_g1 autsW_g1 specs_g1 0 chunks_g1 = true := by
  decide +kernel

private def clqWits_g2 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,16652,16660,16676,16708,16772,16664,16680,16712,16776,16688,16720,16784,16736,16800,16832]
private def degWits_g2 : List Nat := [7455119,7455375,7455887,7456911,7458959,7455503,7456015,7457039,7459087,7456271,7457295,7459343,7457807,7459855,7460879,7799195,7799451,7799963,7800987,7803035,7799579,7800091,7801115,7803163,7800347,7801371,7803419,7801883,7803931,7804955]
private def symOrder_g2 : List (Nat × Nat) := []
private def autsA_g2 : List (List Nat) := []
private def autsW_g2 : List (List Nat) := []
private def specs_g2 : List (Nat × Nat × Nat) := []
private def chunks_g2 : List Nat := [
0xc40a677e3079d307175533d112006205343f1ba0e6bde99eb242bc1c40a689df71d05bb5345225c0e205344f1aeb2ae36e9ac07106dbf008085dba45d665a50c8018c200c982ea41b2d204301c610400dd65a7a00b35165cc78d8c20801b6eb8cb4c1cb0b1e748400da05e81551761c2de0e3ce1080986d200c8c3888ee071c348404cf5c36905026030875cd103873a227a0c2aa00f0219a20d91b3bd45923d005a0d71421b2db055a92280cc1ab9a154365b59850a51576fb652d7344daa7ac9221b83c77db27657a055759b70d6cb8efb5cea49cb236e224b25c77cae7563d74931552e36552c3aed95ce227aeaa623e1c6c9616b5cef3d75134026eb8d9542d38c6b6a68223b35c6caa569c5d85542d5af9dd52c3d70c6aa2b89e82203f1f3ae35f5e814558ed665b29ddf9df5c62ca097b230da2337df3be35c546564123c15fb1d13bfdf5ae2ab68ac91e1bbc
]
private lemma ord_ok_g2 : symOrder_g2.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g2 : autsA_g2.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g2 : autsW_g2.all (OMA.R55.checkAutoW 4131284814912 false) = true := by decide +kernel
private lemma spec_ok_g2 : specs_g2.all (fun sp => decide (sp.1 < autsA_g2.length) && decide (sp.2.1 < autsW_g2.length)) = true := by decide +kernel
private lemma chk_g2 : OMA.R55.checkInstance 4131284814912 6 6 65536 28 false clqWits_g2 degWits_g2 0 symOrder_g2 autsA_g2 autsW_g2 specs_g2 0 chunks_g2 = true := by
  decide +kernel

private def clqWits_g3 : List Nat := [63,159,111,175,207,119,183,215,231,123,187,219,235,243,3849,3857,3873,7685,15365,61445,122889,245769,245793,245825,245889,2841,2865,131865,131889,3377,196889,196913,229449,229425,229457,229521,229473,229537,229569,4364,4392,4424,4488,4400,4432,4496,4448,4512,4544,8484,8516,8580,8528,8544,8608,8640,16652,16676,16708,16772,33036,33060,33092,33156,8724,8740,8836,8728,8744,8776,8840,8752,8784,8848,8800,8864,8896,16908,16936,33292,33300,33304,33320,66060,66068,66084,66116,66180,17432,17448,17480,17544,17456,17488,17552,17504,17568,33816,33872,33936,33888,33952,66572,66580,66596,66628,132108,132116,132132,132164,132120,132176,18504,18480,18512,18576,18528,34828,34836,34852,34896,34960,34912,67596,67604,67620,67652,67716,133132,133140,133156,133188,133252,69644,69656,69672,69704,69768,69680,69712,69776,69728,69792,69824,135192,135208,135240,135304,135216,135248,139284,139300,139408,139360,139424,2076,2092,2100,4140,4152,4248,4208,4304,8244,8280]
private def degWits_g3 : List Nat := [6407055,6410639,6407823,6410895,6407951,6411023,6409743,4432785,4433297,4434321,4436369,4433553,4434577,4435089,4438161,4433681,4434705,4436753,4435217,4437265,4438289,4435473,4437521,4438545,4439057,484755,485779,487827,485011,486547,485139,452373,453397,455445,455957,1950103,3899801,3900057,3900185,3900953,3902489,7734171,7735707,7735963,7738011,7739547,7739675,7210781,7211805,7212317,7215389,7212573,7214621,6038431,6038943,6039967,6042015,6039199,6040223,6042271,6040735,6042783,6043807,6039327,6040351,6042399,6040863,6042911,6043935,6041119,6043167,6044191,6044703,3695521,3696033,3697057,3699105,3696289,3697313,3699361,3697825,3699873,3700897,3696417,3697441,3699489,3697953,3700001,3701025,3698209,3700257,3701281,3701793,429891,953155,955203,953667,955715,956739,4626755,237123,695875,1711683,4857411,953923,955971,711235,1727043,4872771,760387,4430403,956995,1743427,4889155,5904963,711747,1727555,4873283,760899,1743939,4889667,1759299,4905027,5920835,4954179,5937219,61125,63173,64197,2128581,4254405,4256453,6353093,368197,1384005,3415621,618053,4288069,620101,4290117,2161221,621125,2193989,4291141,6322757,383557,1399365,891461,1415749,2464325,4561477,1907269,3480133,5577285,7608901,4811333,4813381,3748421,384069,1399877,1858629,1416261,2464837,3447877,1907781,3480645,5577797,3939397,7085125,7609413,6351941,1666117,4811845,1668165,4813893,6355013,1669189,4814917,6387781,6846533,899141,3512389,5609541,6101061,7401541,6910021,552391,4271559,5254599,554439,1078727,2127303,4224455,2143687,4240839,2176455,4273607,2635207,4732359,5256647,4285895,4744647,555463,4225479,4745671,1601991,4747719,5272007,6320583,6321351,6338759,355655,617799,1142087,4287815,619847,4289863,4306247,4797767,5322055,4810055,7365959,620871,4290887,3225927,7354695,6383943,7366983,4258887,4291655,4308039,4799559,5323847,4811847,6384711,7367751,4813895,6386759,7369799,7386183,7877703,4814919,7387207,7878727,7399495,6907975,7891015,2124745,2143177,2175945,2634697,3158985,3679177,6824905,6318537,2208201,3191241,3682761,4287305,6318921,4289353,1169737,1661257,5331273,3250505,7379273,3742025,7412041,621129,4307529,4799049,6830665,7354953,1661513,3250761,7379529,3742281,6353481,7369289,7395401,3758153,5855305,3774537,7444553,4248523,4281291,4740043,5264331,4256203,2216395,4313547,4772299,3199435,6345163,3690955,5788107,7360971,1136459,1660235,7361867,3249483,7378251,3741003,1688907,1660491,3249739,7378507,3741259,7411275,5854283,3773515,2182605,3165645,6311373,1134413,3247437,3738957,3247693,7376461,3739213]
private def symOrder_g3 : List (Nat × Nat) := [(0,4),(0,5),(0,0),(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(0,9),(1,4),(1,5),(1,0),(1,1),(1,2),(1,3),(1,6),(1,7),(1,8),(1,9),(2,4),(2,5),(2,0),(2,1),(2,2),(2,3),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(3,0),(3,1),(3,2),(3,3),(3,6),(3,7),(3,8),(3,9),(4,4),(4,5),(4,0),(4,1),(4,2),(4,3),(4,6),(4,7),(4,8),(4,9),(5,4),(5,5),(5,0),(5,1),(5,2),(5,3),(5,6),(5,7),(5,8),(5,9)]
private def autsA_g3 : List (List Nat) := [[0,1,2,3,4,5],[1,0,2,3,4,5],[0,2,1,3,4,5],[0,1,3,2,4,5],[0,1,2,4,3,5],[0,1,2,3,5,4]]
private def autsW_g3 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,7,6,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,7,6,8,9],[9,8,6,7,5,4,2,3,1,0],[9,8,6,7,5,4,3,2,1,0],[9,8,7,6,5,4,2,3,1,0],[9,8,7,6,5,4,3,2,1,0]]
private def specs_g3 : List (Nat × Nat × Nat) := [(1,0,16),(2,0,16),(3,0,16),(4,0,16),(5,0,16),(0,1,16),(0,2,16),(0,3,16),(0,4,16),(0,5,16),(0,6,16),(0,7,16)]
private def chunks_g3 : List Nat := [
0xf0140e01d47c41101211f41a1d87c398e52388d0340c640983d8f12445fe0d190f33e8febeb0441266c1705198163ee5202000006013f05581254bd45385306860153d2648641992e4b0087c078318fa401883b0f872b207311a2011c06893071662bf074c8799f47f5f5822093360a3302c7dc348604d0dc037e0ab024a97a8a70a4300a9e9324320cc0409d1e47040104a31f41a2907c394e62348e13c3be08190f33e8febeb0441266c1466058fb800fc1560482af514e14860153d264864198080e9706014c4611c7291a040180809e1e00413f008c8799f47f5f5822093360a3302c7dc9f7e0ab024157a8a70a4300a9e9324320cca30103709c3c0513d0e1124588025c7507f820643ccfa3fafac110499b05198163ee5c180003f0558120abd45385218054f49920a0641980813870010c69081fc02321e67d1fd7d608824cd828cc0b1f71acb8300a6000032381d7e1f92ac090548c7a8a70a4300a8e57a48d3244f030320cc04020270e07d00820315fa068106c4595689b45897200751af804643ccfa3fafac110499b05198163eefc15604952f514e14860153d20619227064198080404e1c0828f92ed981fcc5321e67d1fd7d608824cd828cc0b1f77e0a97a9e932402104ac2bc49a804643ccfa3fafac110499b05198163ef0e1705303a0000647118fc1560482a72bd4538521805446bd20619219066040fa341801013ed91224b9dc7893021f300c8799f47f5f5822093360a3302c7dc342a0b8074a6239f82ac090548c7a8a70c0e57a48d3244f0c83328c0803f980643ccfa3fafac110499b05198163ee55112000064710efc3f2558120abd453852183d2061925086419948024383311e138f61e2870c0a68c8fa34186083f8253f6588afcb8321e67d1fd7d608824cd828cc0b1f72f8aa2240000c8e21df82ac092a5ea29c290c1e9030c90c833010272e03c3007b1ad2b0e14b2414414d1f460971f5a93104a2ccb1124a418f948643ccfa3fafac110499b05c1466058fb8000190efc15604952f514e14c1a18054f4992190660204e5517c5c1801e0f635a56a2070430a68fa304b8fa519d846818d38970716631f2a8c8799f47f5f5822093360a3302c7dc232f80321df82ac092a5ea29c290c02a7a4c90c8330102704453100b52d8b41284b03023e60190f33e8febeb0441266c1466058fb97000006fc3f25581254bd45385218054f4992190660204e1e17e60022298825a3f40ff2f8c8799f47f5f5822093360a3302c7dc0000df87e4ab024157a8a70a4300a9e9324320cc0409c1d238a62a8b80f0be2fcc004453104b47e833e0e990f33e8febeb0441266c1466058fb9704380001bf05581254bd45385218054f4992190660204e3d878a4a881c0a687837cc0321e67d1fd7d608824cd828cc0b1f7001f82ac092a5ea29c290c02a7a4c90c833010274246b0e10a00f97e643ccfa3fafac110499b05198163ee471545c00001bf05581254bd45385218054f499219066020785f17e200a65b1682583fcbe321e67d1fd7d608824cd828cc0b1f7001f82ac092a5ea29c290c02a7a4c90c83301027460110e06b00f97e643ccfa3fafac110499b05198163ee5c10e00006fc15604952f514e14860153d264864199460204e1e17c088d63e8f61c18895a3e4094819f2f8c8799f47f5f5822093360a3302c7dc0000df82ac092a5ea29c290c02a7a4c90c83310041010b414c03e5f190f33e8febeb0441266c1466058fb8690c06e01bf05581254bd45385218054f4992190660204e8e23c20880299680bf2e0c8799f47f5f5822093360b828cc0b1f78708f21c0000df82ac092a5ea29c29834300a9e9324320cc0409c7b1983c4a943860a8218533b1192347d28c6813c1012e0e2cc5be55190f33e8fe9d2731166298c8799f47f5f5822093360a3302c7dc007e0ab024157a8a70a4300a9e9324320cc1d2840c0208727ca329a1c2a02005f83a643ccfa3fafac110499b05198163ee1bbf0558120a840f514e14860153d2648641980813878890281c00fca6321e67d1fd7d608824cd828cc0b1f7861f82ac092a5ea29c290c02a7a4c90c8330102745781b990f33e8febeb0441266c1466058fb80001bf0558120abd45385218054f4992190660204e1b83b0c09e268dc46a3c8e22a208fa200345a0f8299ca1ff074c8799f47f5f5822093360a3302c7de1c2a0348604f7e0ab0248d2a5ea29c290c02a7a4c90c83301027299201b813e37190f33e8febeb0441266c1466058fbc381a43001bf05581254bd45385218054f4992190660204e858fa3402020a200bf2a0c8799f47f5f5822093360a3302c7dc4f8703486003235f87e4ab024a97a8a70a4300a9e9324320cc960106e09d191f46825c103e04a1a8b130dfb7f043e53190f33e8febeb0441266c1466058fb80001bf05581254bd45385218054f499219066200083714c7290e330a6a1827c6e321e67d1f53302c7dc0000df81f06703d853190f33e8febeb0441266c1466058fb80001bf05581254bd45385218054f499219066020f64d9ca078ce03f1b8c8799f47f5f5822093360a3302c7dc37001f82ac09055ea29c290c02a7a4c90c8330103c1ba1c8648f868a2074801d49701808258993e433e0e990f33e8febeb0441266c1466058fbc3800006fc15604952f514e14860153d2648641980813878358700ea183e8d00808288847c1d321e67d1fd7d608824cd828cc0b1f78721900003869f82ac092a5ea29c290c02a7a4c90c8330103c23c6b2883826c1d19ce53988d238080300d1f4686c8913b8f025457e0e990f33e8febeb0441266c1466058fbc3800006fc15604952f514e0785218054f4992190662000813a343e8d00e827c1d321e67d1fd7d6083302c7ddf82ac092a5ea0a42a7a55a86e451190f33e8febeb0441266c1466058fb90f0e00001bf05581254bd45385218054f499219066020f63328c03f23cc8799f47f5f5822093360a3302c7dc37000037e0ab024157a8a70a4300a9e9324320cc0409c3c1b88f484110e01421c5303113100b42d44a0df8dc643ccfa3fafac110499b05198163ee00006fc15604952f514e14860153d2648641980813878358708b23a8f8803e8825a0200d148298f84d920731caad2964711a2cb622df23cc8799f47f5f5822093360a3302c7dc37000037e1f92ac09055ea29c290c02a7a4c90c833010270f0631ac381b88723c9020091568a21f4c42910f105fa0704be37190f33e8febeb0441266c1466058fb8ec00006fc156048f854bd45385218054f499219066020784d8d6ca32a2c2b4a310e0ff290c8799f47f5f5822093360a3302c7dc0000df82ac092a5ea29c290c02a7a4c90c83301006020270e08d460e51007c03c5864423e51190f33e8febeb0441266c1466058fb8ea0abf055812153d453852183d2648641992e0201013932851f24b017c8f321e67d1fd3ecf8254c3a990f33e8febeb0441266c1466058fb800fc15604952f514e14860153d264864198081e0c63729c4029403f1b8c8799f47f5f5822093360a3302c7dc86000037e0ab024a97a8a70a4300a9e9030c90c833010270f0631ac7b0e14b519442405343d181f497311a91d84a2c4b3125946545817f8dc643ccfa3fafac110499b05198163ee00006fc15604952f514e14860153d2648281906643808a48f601f1acc8799f47f5f5822093360a3302c7dc2300df82ac092a5ea29c290c02a7a4c90c83301027044630e01421c5351413e31990f33e8febeb0441266c1466058fb846fc15604952f514e14860153d26486419808138228da242092e4b0800e027c63321e67d1fd7d608824cd828cc0b1f7001f87e4ab024157a8a70a4300a9e9028c921c320cc0409c373948d0204f0803c870140443810512485fa2589707047e1b990f33e8febeb0441266c1466058fb8690c09a01bf05581254bd45385218054f49921906602010138fa278d08f22a208809112e4b03817f13cc8799f47f5f5822093360a3302c7dc106ca187e0ab024a97a8a70a4300a9e9324320cc0402027104974800be27990f33e8febeb0441266c1466058fb80001bf0558120abd45385218054f481464864198081389e1bc3026a449022e2a0f83381e13f0dcc8799f47f5f5822093360a3302c7dc007e0ab024157a8a70a4300a9e9028c90dc870c8338604d0102713c5518c962550b3ec9709f89e643ccfa3fafac110499b05198163ee7c9f000132fc15604952f514e183d2648641992e047063321e67d1fd7d608824cd828cc0b1f77e0ab024a97a8a70a4300a9e9324320cc042006a4eb82a990f33e8febeb0441266c1466058fb8690c006fc15604952f514e14860153d2648641980813a388f22a9112e208a84b0380ff13cc8799f47f5f5822093360a3302c7de1c861f82ac092a5ea29c290c02a7a4c90c833010274711e4552225c4128c961001c07f89a643ccfa3fafac110499b05198163ee43800fc156048400abd45385218438153d2648641980813878088281c2428da244b8824b0800e05fc37321e679ccb7a0816190f33e8fec110499b0502a0485215060163d453bd264864198081e27a9f900489ea7912bc080c8799f479df5330a97e1f732de8502a643ccfa3cefa99b0599906156fc3ee65bd0d024c8799f47f60800c09230154006643ccfa3fa019c6458127024c8799f47f60823803228a63708721889029a0a990f33e8fe80671914469ba4390c44012c024c8799f47f60837c8d3808e36887224880308f7006643ccfa3cefec10ff19b05999004021a8461a418178600a80600460f400406914101b46f9c0439124401805f0005507a2b04c61a0460f456090c23321e67d1fd821fe824cd82e0a33200804358302f0c0a50ce2b04a811990f33e8f3bfb043fd0499b05c14664010086a0a80600419069685b95a178610714b183d2f40041301af51141a0ae2107e731d915c471610e440ad1245a0645d1298d130771384011a1a818fa3d98e9681c420b6f1927c20321e67d1e77f6087f8cd82ccc8001e804350801500c003262b8b20c2b4b72d1e88b42f0c002294260362e2282301c3e158ec3948921c310cf868643ccfa3fb043fc66c16664000083c134021a8f664c18f485e183d40600e070680ba5e2d3afd0c45061881614611990f33e8f3bfb043fd0499b05c14664001000001c021ac190685e1846052bd2f40620a88cf28461301a05bd64508af61cc729b4590ae0f05d15c580382409c5a2845cc2b0c408c7c15321e67d1fd821fe3360b332001581e804358ae0c048130bc301f8a50f9d50e82ec85c643ccfa3cefec10ff41266c17051990010e1000001c021ac190685e1802b1814af288cf4bd0118160504c2291045174591be760a62b8020f4571602409c5a2845cc2b0c408bfc31321e67d1fd822093360a008490b5ec7ad811c1c5e8415321e67d1e77f6087fa093360b828cc80003002010d4a28302c0bde58c1e97a1eb009ec124482f7c01990f33e8f3bfb043fd0499b05c1466400134021a8010606017bcb183d2f43d6110905e96e230064582a7310e440180bf00cc8799f479dfd821fe3360b3320023a010d40009a0c0c230795e97a1eb088482f4b208c5707a2b04c1501f82a643ccfa3fb043fc66c16664010086b060601794a1901018c81e321e67d1e77f6087fa093360a332003262b0982300e010d4200008e7a5e80488b23dea295eb088482f4b72c84615c150f87e0b83a73c88768952481e10f82a643ccfa3fb043fc66c166640115c3b11c590086b0f44916c181805e52c5d12c3f1044d138562821c0087a279ac09f0b8c8799f47f6087f8cd82ccc8022b80435830300bca53603d4184f356a15990f33e8f3bfb043fd0499b05199000460199315c3b11c58134021a8400011c47916f4bd00943d1245af53d6528451709112c3e5e96e594422b88d130101e8fa1590e0a8022805c83c4e37f054c8799f479dfd821fe824cd82e0a33200860d809a010d60c0c02f296307943e0c4397a5e86f5eb00c22120bd2dcb2118d90fcd413c04220e60adbe2441e251b613f85c27c566a0242805c2682a4028490562b45222105c643ccfa3cefec10ff19b059990011c64c570086a1300011bd2f402506060f514af58442416e5917a2b8101e8fad50d0d587283a28278a06a06fc2b321e67d1e77f6087fa093360b828cc80020000238043509a0c0c02f29630795e97a1eb088482dcb22f4460ace53b08714c57004408ac1204c5000c3d1f5aa361ab1a03e0e50718f806643ccfa3cefec10ff41266c1705199001150086a1304000047060601794b183caf4bd0f58442417a5b964230a80510e748ae030021893d0ec58090270f45a3e89e1ec5c6b36d0f87c1cc43112283df0acc8799f479dfd821fe824cd82e0a33200080008043509a0c0c02f8c1e57a5e87ac22120bd2dc4608cdf3708a21c0a05f846643ccfa3fb0411a459b47010e441124711e0638232d1ec0844643ccfa3cefec10ff41266c14664001040217000161541786f183caf4bd0f58565b968247020321e67d1fd821fe824cd82e0a332008042e0020c0bc378c1e5088200348a27cdf368e022089033c10190f33e8f3bfb043fd0499b05c14664010085c004181786f183caf4bd01004cf58565b95a5a0442b0462a80e2045609837c22321e67d1fd821fe824cd82e0a332008042e8302f0dca50ce2b04e82a990f33e8fec10ff41266c1705199000450085c004190685e1b94b183caf48401301af59144f8565b95a5a41c2b0462800e1f8ae199cd15c471611009449168191744a6344c1dc4e86a061e8fa3db54d581c63908f18b6670b8d6128bb957c23321e67d1fd821fe824cd82e0a3320008a010b8008320d0bc3729630795e9080267ac2b2dcad15a0e08c07108570fe2b88e2c364128922d0f62e894c68983b89d0d14f846643ccfa3cefec10ff41266c1705199000450085c004190685e1b94b183caf4bd01004c06bd64f9141596e569682b41c204570ec580943d16c5d0fc422a8102b87e7318c4407606444828f680046481287e10fc23321e67d1fd821fe824cd82e0a332001f4268042e0020c0bc37034a52283d6a9ab6b09465c5c663c2a990f33e8f3bfb043fd0499b05c14664010085c004190685e1b94b183caf4bd01004c06bd64f914159d85b95a5a41c2b8440381020456090263e87a28354d5b584a32ecc0b82ff088c8799f47f6087fa093360b828cc802010b8008320d0bc3729630794327a4208ac260341204deb27c8a0f82b3b0e52dcad2d089838570887b00c7d0f5aa6acd81a0391410417f844643ccfa3cefec10ff41266c1705199001ca7604c754021710e471130606e52c60f2818193d02181d158680987ceb82e2d044a9920bbb2e2806fc22321e67d1fd821fe824cd82e0a332008042e8302f0dca57940c0c80e24a2b8b153048138b43e8b8837605a7580fe1a190f33cef63d021942b321e67d1fd821fe824cd82e0a332008042e8302c0bc370342b984c643ccfa3cefec1016bd2f43d601086f63020321e67d1fd822093360a2d0492e1401190f33e8f3bfb043fd0499b05c14664010085d0606e2206c1794b183ca5616cf4bd00104016bd6f6800461ca6f90e448ae0604c2a8060410a1902409c583d87d1681d173dc11106492a6523b0eb0b43ff000c8799f479dfd821fe824cd82e0a332008042e0980000a0c0dc361108e29630794b62b1e97a02037ce51545721c8900c08030850c8a4048138b00d1ec3e8b42b03a2e7aded7b82220c92761d654c5a1ff840643ccfa3cefec10ff41266c17051990002e751d90085c474181bc60f2818f401c523ae2d2a6482a43084405f088c8799f479dfd821fe824cd82e0a3320022a010ba020980080c3600a0c0dc442188e810b62b0a58c1e5034dc15de97a02c29055019eb021ed0ca2b8b01204e2d1f03e8b80f0800e7bcc520c170e9f17485d339f323f840643ccfa3cefec10ff41266c1705199000cf0085d0606e1605e52c60043d0194571626609027168f81f45c5f40a1010637ba61d0ba830f6739d245118c88901b16e29f080c8799f479dfd821fe824cd82e0a332008042e830370bca58c0087a0328ae1d8b01204e1e8b43e8b81787c3a41880740482b2201ec7508033e10190f33e8fec10ff19a66400010010085c1b11c2216c5604c46114319b82a8ae1a6426321e67d1fd821fe824cd828cc800b62d4b48042e12c4c02006294328ac130f834c8680906810d0c8799f47f6087fa093360b828cc800b62d0b5326283287c8042e1304b7a629830a57940d8a8345f5eb03c195f0951aded4cc172fc5d0bf868643ccfa3fb0410e44814718cc8799f47f6087fa093360b828cc802010ba0200a030da040020c0dc4437ce52d8ac238a579487224571540c00c0821432048131ec3e0392f199302481716a0530853e13190f33e8fec10ff41266c170519900402170041b4181b888719d2761581794b183ca4390c450aaf484c0406515c58090271687d170c616bd6f68dc000f6070ccf721c1d02e41bb6e9bb0379240d8f7c00321e67d1fd821fe824cd82e0a33200218b62d4b48042e1304b830a58c1e50c9e98ae2c7ac1204e2d7b47c0fa2e0640f4cc7b19d0648c3a05c83249d806c9512f8dc643ccfa3cefec10ff41266c17051990016c5a968434021709825c1852c60f281a03064f406915c5809027168f83987d170320792a358f60ba0c1d07fc63321e67d1e77f6087fa093360b828cc800e33a4ec8042e80a030da0421a0c0dc442d8ac0bca58c1e5109e97a22b88e2c048138922d0fe2e896261b83e18c0a3180d0ec3489deb1cded25417098932a0005887b039ee176053089fe13190f33e8fec10ff41266c14664005b1585a9686502409916548ae4312a26096250f9009da7e94a0c81e450aa4c266338dcbe17e1f0ba0b867ca85957d1f0439990f33e8f3bfb043fd0499b05c1466400719d2761db0085d014061b10c43c181b8890216c5605f0685a52c60f28842ac20f44570ec58090270f45a1f07f171410f87710c443193042036498184902ef00e63e0003d81c978b50298453f18c0f1798110e6643ccfa3fb043fd0499b05c1466400719d2764021710d0606e1785a5286515c58090271687d1704c41c2f0b42a3192a7d124e9ba308c250a426398f8c081e2f09fc635b56e1cc439990f33e8fec10ff41266c1705199001c6749d876c021710c43c181b8121785aeb3b01494b1842309428f4c26f5bd8561682a8dc194571645b173b2490363190239abe2bf18cc8799f47f6087fa093360b828cc800188042e0d8442120c0dcb62b02f0b442794ca2601b24de1f140643ccfa3cefec10ff41266c17051990010d0085c1b0890606e5605e52c60f281019bd115c3b1602409c3d1687f1743f108dc169401d83042130f08364988fc6e321e68890d048864147c1ec194940643ccfa3fb043fd0499b05c1466400434021706c224181b9581781a52bca0405819c570ec58090270f45a1fc5d0f98d108771121a828f83d8321df1b8c8799f47f6087fa093360b828cc8008d804361120c0dcb62b02f295ff2a1f6020428ae1d8b21e8b62e87e2000813e01190f33e8f3bfb043fd0499b05c146640100c050606f0185f06c61073d02488e2401ba0d8c8799f47f6087fa093360b828cc8008d806022d0b62b0b58303712e04834a58c1e5022107a4428ae2c048138b43f8b8c00ac8a7ace67b48821c0c0087b038667b8364b92d24c1816e11814c21df8050c026104cc8799f47f6087fa093360b828cc800a003a01400c6830370d9e316d515406e18423d06c643ccfa3fb043fd0499b05c1466400421266301d00aa30606e2d86cf15900321e67d1fd821fe824cd82e0a33200062012120c0dc36792463190f33e8fec10ff41266c17051990016c5a9690085c260970614af281019c571602516c5c60058459cc43910060043d81c3318c86c301d87e0c10849bc89714027f300c8799f47f608048c63fca0065821da1804da63024c9b243b4300994ff321e67d1fd254810380f0646e3f484319863190f33e8fec10ff41266c17051990016c5a9690085c260970600a0694b183ca0405a19bd315c58f582516bdb171fe441cc3e01e6001c0c98cf7940423e280120af0b0f98b7cc0321e67d1fd3e892400c80190f33e8fec10ff41266c1705199001d0749cc5496c5616a5a024f48aa468ac3e40226096f581f0614a043da33a66600c65024c481004931c82a002f4304207ef08a7cc00492957475860132a4c643ccfa3fb0441266c14bd81ebd2f22f2f04c03031c063321e67d1fd821fe824cd82e0a332002d8ac2d4b410a011304b3262b32a2c8300d295e57a4128b42d8b9eb7b62f21ce61f00f19cff2817a5e57b064984ccc01786306057e7f990f33e8fec10ff41266c1705199001525b1585a968090ae3e40217098259d07481f0601a528aa2b0ce989229331c7f9086326640180828bd0c3c21f887cff870120824f73de33be0090f854cd35551ee7bd577c158161f37c9298990f312098a4c35024402668498c8799f47f6087fa093360b828cc8008d8060211203830370d8a50ca2b8762887a298aa1f7fe312b0568800beff990f33e8f3bfb043fd0499b05c146640100c181b86d06c61073d02489006de31321e67d1fd821fe824cd82e0a33200806028303780c3683630838461140c113022190f33e8f3bfb043fd0499b05c14664004540217404541cc704181bc06439102b06d068191841cf408c2395807f7fcc8799f479dfd821fe824cd82e0a332008042e80a0c0dca880c368c1e57a5e87fdf60ac8a11deb381ec154ac03fbec643ccfa3fa6685824116f59c0f60aa5631ff321e67d1e77f6087fa093360b828cc802010ba028303780c368340d296307960e0b4317a5e87ae2b874497b228878ac8a4558aa2087c2fefb190f33e8fa998fb14cc321e67d1e77f5f5821fe824cd82e0a238a623e0c23630835e87da0080a03838a836a338ca318bc0d114492b05515c560201fe54190f33e8febfc66bfe6334c8799f47f6088260a82cf05990f33e8f3bfafac10ff4124385d18c641805e531b406c60f43ecff8890541706c1c249582a8ae2b01003f8ccc8799f479dfd7d6087f82c22c2e2a8a82388f36a30795e97a1eb7d9ff121ec2b0b61545715808f464643ccfa3cefebeb040564505c551504711e6d460f2bd2f43d6fb08ef61585b0aa2b8ac047231321e67d1fd7d6087fa09324cb295f67fc31828320cc088c60643ccfa3fafac10ff41306154f53d265becffc1505c0aa321e679de87a48f4990f33e8fec10060120694088bcc8799f47f60821c882248d2388f031654190f33e8fec10461164511c4791a06aca6321e67d1fd820a52a02b0b00d298280a40c024a0794a643ccfa3fb043ca528561605a06a8a5321e67d1fd820280a42a0310f2bca6404c8,
0x106001808548d6178004f1424f9444290c4410e064000008300240000c042a4c8018bd01c01014a5290a315c1e8ad0741056152032eb000004180120009e01808548d6178461a190031985ebd2f580a0094a521462b9104383d1580e068c02a010840f8f60721e82c0811c459320d867c070083013c03010a91ac230d006004a428c5621c3e1f83a7564038041801227806021523585e118686400c5e80252948518ae4383d15c5911c5b1245d12c4d1380a0407c3f0ac1d3aa0bf014020c00913c03010a908c3432006330bd7a5eb01c57004630ce2c88e2d8922e8962689c3f29c3b1f4c6280497b0cd05f8020106027806021523585e118680303c00c5711c591245b1744b1344e028101f0740394c428fc2b0d2ea00fc070083013c03010a91ac2f08c060041e8ae238b2248b62e8962689c050203a01c1720c6d76f8038041809e01808548d61180c3f0ac43802ea87513c4c2a86511c591245b12c5d801c020c04f00c042a46b0bc230d0390f4161b082399e028041800027806f53d2148546486619008c010680006008d01004020c00913ca91ac230d0c8018bd0045729c030f8a82147e1588773aa00804180120009e01952190d6118686400c6487c5ebd2f580af60922188c008a85310a3f0ac2839e1d05603f004020c0002a403018cc7a5eb014cd088b7158a62a07d150860066028041800027952018d6118686400c0f0aa6607d01bd22b3d6531503e90c440022a0f8f683299a4892a50459180b8741207a83047c05008300004f2a46b0bc230d0cc7a5eb00c1e0222b0f50841c3905882394e1238db2648b25c1b7b3c0195203006028c03008301ac0608444280c0106004800278c6199526485e119901a3d25e87ef58ae5414e428fa2a0f8f6032f6a6692a4e919160791a338301d84a1ea0a11f014020c0090004f18c331ac2f08cc80d22c324bd0fe2d7a62e40c3b4083d0e416208e5384db1106e2389922c217a81b15c4931823e019d07395620084f01403008e80bc23320340246b330bd80c447a4210002d124887a8a8294a27ac5621c7d7b610810761ec191f00e199ee028070cc3f8b22d8b8a00ee114343d1795f5c48e0949019f8000f09e7405e1186864c5835810f4c5a1ebd5172281c82c411c26d91c45837701ce72a44f01403000ab7a82a221e9294a2324760cc3202c070444100909b0042780a01800739105595252944f5054148fa3b0f6f499203864198161e26e95a789f1162f89c0b0708c21e3e0ee6202fc0b39c4f00c002aca9221ea0a8a5289e91d8c901c320cc37008129816028065414a5110a3e8cd0e0f69da709b2544589c0b2722948070140301e1c02ce72aca97a82a0a5e900087290a11f4661ed3b4e1364a93922c4e14816d800278160000a019ce4395654bd45214215052f48fa3b19219066038f6098043e042091881e2569e27c4589c1c02c8c0ee0df01e1847820904627800028067382a7610e1504e509485400e088242080484cc070dca1290a639cec0a8270f07d7a8ab7a4294dd3c0e10f14e4099d017846640d627800028060497b019983410e22408f49425215010bd43b0fa3d8aef581c0f0cd1601516c5c1b3da0cbdc3e016310260a02e41ba64603637897c0b078e80d06b0e8681750e0f5625cc6f238246828509485409e0f1d0118683590c64c563401000bd21e80a3dbd42201c332281c82c411b6709164703601f04c1e3a0341ac301a1635d06f23972174170f914020390f41690166140a10284f0ccc904c127a43f1fc643a02f0d436111df2b057800e0280627814038c61999209c471643a093d21fc4916c3c3245d0f9d0179901b089128120697b01958373d4f5bdb100af131505298c2b0fa3d8760c81d138f8f721a1eadeb811c000cfc0013c0702ce73b08039d01786a119901a03c6600e02806278aa1f01b01c3b163d21b0883743d16958f545cf5c3ef6c402b1483e8f60c81c3e0ccf72e0b791c0007a870740b906ec097c0b0585c1c40018002780a018140381606810239304d992098250ec58f4c3d168c9171d0640dc2207b0f8125ec06f515910421020f8078343e9320802c1c9b5028b9088280619c68b2c2d92aa78bfc072a40500cac04c121f0e80bc353200f06430024bd80c7b13ca52905722087158080343d60d8423816170003689c04f834370200782c6d073028b8671b9031a1038b4070e0f050822380f36d96170d930201780a73956048962041c5e200b13cb839cab190ec2a5e90a8293243301c040144a028930401a12c402f2c0500c018165c1ce558c854860f48541489e649d81980afd1682f9100509a3012608034489247bf40501803074ba2d04d17c87220bb1301f0989e15c0b78165d9745a0980385016018178c8f499205b00b078bb2e8e7130ab2a42a0a40c02c14070920808b3c4933ea4059ce5d97426020498386070aa36092250f10808a30404d9326591c0a10140340b2640c18181508c6483c7395250b0453241e39cab2a42930504390a3e9104301650980317c4d1308821c56278852187d02d60f80cfd006029d0640600497a660920e96e2f89a2188c438164293c2b8a80385d807403019fa014e80bc23320340c0092f44f330497a41d1f4261b9ea1201f118862a0a2158851ec761500e01c660cc3f8b22d8b8c60ed0d0a12d16d2e235e311f83a151d0178461a01c1809e1e87e1404a0b11a722802cc0282388222cfa31c84285003006fd090029d01784664068180125e89e6604c0e892f48dc3ebd40588a42942540f62a0ec2b81c0f00e334581f45b170620f916472827c906ec0742d21c6107a410b2728bfc1f018a1290a62a0b4334b73a02332034150480c0090a4bd13c0e15c1e01c018ae2c19a2d8b81f0f50e0e8177608304f83e1202c7405e4605272282070b2907c9e294a415c5415860303a583f4029d0640600497a1099824886231642408a05c00639c2c080a02806031700e9ce16094fd160900cb228ca7298b82148639cab0c0742ccb1124470401f10a20e85e031ce160c855bd2181922786628880fd340528ca72980621486014b02c9fa120032240c2640b0b4490b20e3a009a806518064f94e530ec0310a4308e44958278182213273952321d8f4992198104d80a3d83a290781b8cc9da704589c0b02fc0528c9f298c91d8060a8852240513c7b0cd3c4e4381990f883a5193e5394c3b00c4290c4480a108183d8b058088738c8f49920183a0f9206f0a46e89c9e1147e780322ca329c862244f1e4203c490483a7395255946150602781a760660403a01ac84511e141f7100c89160b2098480240d3a02d2ad22c06c5194e531ce3210c4291255bd22781810812649d813066598102483a06850479bc6e9f62909c4527803f1609428ca721889068a1441c24092068c262b0af124ae120ad1284712c0d48425193e5394c4310a3b0a64489e03168108b0758184596a2b16c2b8102099209027163d23dc5a3245c1e8f2411881401c3304c328728a2684c9fe4087fc0628c9f29ca6018862147614c89160eb2d0b52d84f0305615c08104c9048138b1e91ee2d1922e0a03d03865198394506a1c8e01655622955084617b9ed7ac2d0984fe109465394c0710c4291206268459c02ca64c1c89b1b8a329ca63acc921885225e9031ea2640e4c9340645922c00276a3502c5194e531044310a6d9c24c9169a2c6528c9f14c8913c6539c643b1e93243300806680c7405e5c1465394c1806c4310a6696e060900581a4cc065018c97a4642e036334b701c48480c73952f50864078e70b1fa11c411000812806124b9580c17896279ce549d855bd404bd3071925c9662f89a200c05193e29d0402208701c43014a510a6217ca129053109a73952161464f95615052f5112f489e649d8198080e8060f80e10128030b0fd09025972598a7d074e72a42c2ac2a0a5ea225e913cc93b0330104d074582680c0209926d75b03a289464f8a65b1682598582c0b10bc4b39e0e2ac0938a25193e5394c739521610a4490c55bd40e81627812f4932761921980803804581622541c06097d135fa11c20e83a73952051d855858f505414860f48166486603808269364c828fd08f60281d39ca93b0ab7a82a0a4307a40b3247d0cc9e01c0409c141f00f65867144381611c0f148e0280e9ce5493c52948519d855bd4150524490e443d264866038083384ea60790c23c8e0804d882a69140e0404a01fc518701d39ca9224ec2adea0a8297a4c90cc0409d1b860380f0149828051ce548fa139d8f513cf4992198a2c48cec50f80889a1e0281c236208381012991341d39ca91f40a3b0ab0b1ea0a829278307e9e91504a324b32b83312c041d027040051f0f86358c62c67200c41441416038521184784e1dc160df8a20a9340e9ce7615618052050c0439483eaceb62d6b4aca240be310f0e3580a28c9f29ca6074e72a40a26885218893b02c7a81f7a420324332500401976121fa12cb32e453e8c00e9ce5493455bd415060f49921981451806d028870549a074e7284a47a82a3b0ab0b07d7a4300a4c90cc0409c020147c1ecc46017e19c73121fa2ccae12c745fc5f189c61e8160284e4f03c8611e0ff8140e9ce549d85586014b922eb96917e1c0442028040284022e01d39ca93b0ab0b1ea0a8300a4757a442324930cc07010962fc6a228722f8641800617f82105e7395255858f50123abd2259925988307c22329163018b2180fb2e0e72ac301d0923f4e5fbf45d04752e01d39ca93b0ab7a82a0c0297a4743243324c0401c961d48a1c8be0285f3886a10b42f8c83a9700b03a7395276156f505418052f499219808138be7f11480920081c62095c2719f0c0789e1010e02207f17c1d39ca93b0ab0a8300a40b734877316a17566717c5c0940e9ce54956f5012f49921980c2597307c223002c320ca650a46bd86517cb8074e72a4ec2adea0a8300a5e932433010603483834e4301d03584b839ca90b1ea7ede92f0b13244b1084124c0668844d38ee438a340d654bd4f499249b9443ad4392d0f1c9fc30cc11a863512273952f5054f49923a128100347b920c1d01d39ca9245ea0a9e9324332f87422cf93f4900680624e23a17e5c0e821d08e2684f39ca9080ec2adea0a8790a5e9324d4717c0e9ce549d8558523a390e60c8602874074e72a4b83b0ab17c2971cbe1d143a09e19922039267c916e1b82e13886b1aa3d1a8e3506417cd611ac169d26f95276156f5052f480864928040f2441464f9d4758a6589602558793a023320343a8790b4e90d488330a327ca67a4857a80c7ac8b089ec80cac158080103d2087b4d00e558993845937c17e6f8923c85a749105193e5310a7512e2517259c0629808761d0644cea2a4ab7a8327a4c929d81b15255bd4f49924a0640420972a0a7294a20b4e921c7d25c493a9de241dc774790d8a92adea7a4c92503202303cbf4161d0049905e94ea1282d124472cc54581611e503c95052944169d24292e753d26483c4a15619010021d62996258095425cb52d04a11d6f5bd413a9ec088a2294a72a0b52b07d2144a1580c0200422c97104c9049e91edea4d2e4b8663185a648250e82711c58f4c3c1fc4916bd517152f5c4b0f9d00486a6417a24844f6406f6959100af1314a539503e90a2b1400607645c4e9a0f692a0699897ce983a032f445e96e5a05a24bf41641c740128334c913c1e0cc66619b05813068c09321e67d1fd7f8cd33200809064190f33e8febfc669990040283a0c8799f47d4cc0b1f77e4e16190f33e8fa998163eefc1ce7001c008000037e1398006f4272800de04e4001bb09c6003741388006e4270800dc04e0001b709be0036a1378006d026e800d804dc001af09b60035c1368006b426c800d404d8001a609ac0034a13540069026a000d184cb001a2099400342131400680260000cf84bf0019e097c0033a12e0006702550007684a8000eb094e001d41298003a02528007384a4000e40946001c41288003842508006f049f000db093c6605851889b321e67d1fd28484d190f33e84f8c993302c8aca31930643ccfa13c325c8f012c4500953309709281612c124cc8799f47f608824cd828cc26924919a661322244c8799f47f608824cd8282c261248190f33e8fe92a423cc8799f4250647190f33e8fec1049948d321e67d1fd248846190f33e8488c8b321e6240445190f33e8febeaff19a66400163ee18402fc156e224c8799f47f608230a44190f33e8fe916421cc8799f47f608224a43190f33e8fe9104214c87988610fa6410a11d8c8799f47f608824cd8284c4098643ccfa3fb0441266c1466096912ccd3304a1094643ccfa3fb0441266c14160929124cd0b048109066058238847321e67d1fd822093360a11902319a2284450b0430886643ccfa3fb0441266c14212042330410882160801100090fc21f8121d843b334cc0d441a84c16846e0a0014190f33e8fec110499b0501219a433334320864643ccfa3fb04012181830321e67d1fd820090bcc1799a6606a21acc8799f47f6080242d305a643ccfa3fafac1066058fb812fc05a133068321e67d1fd820090a8c15190f33e8fe85240a4c8799f40a0614190f33e8fec110499b0501315866a18ccd0ca2b10aa6404e109c000942128001204240002108420003e107c0005820b190f33e8fec10ff19a664000483b0085e1a94ae13cc8799f47d4cc0b1f77e0a7403a643ccfa1280d101a321e67d1fd7f8cd82ccc800098060c5812643ccfa3fa669980d1e04c92a06a81a321e67d0902440a2834643ccfa3fa779ea791204a8169040c8799f47f5f5334cc0b1f7000de3a81e221f82aca97a8a77a4320102700c3c040020741a0e11f870661ed3956c903c82007f806643ccfa3ea66058fb8004b92cfc03eb074c8799f47f5f53302c7dc00378ea7e085220a97a9e9068111ed3c5709007c9152720d190f33e8febeb0441266c1466058fb800019bc7503c443f055952f514e193d20200a1e0200f92c779ea4812a059307b037c10321e67d1fd000de3a827220100e01a0447b57149246008190f33e8febea66058fb8010e1bc750f633110ae2929e1224f920ac850fc03f8068c8799f47f400460de3aa1c198881ed5b245467020643ccfa3fafac110499b05198163ee200a60f16a5b168fc1562589453864046005321e67d1fd7d608824cd828cc0b1f700034860de3a9f82ac09220a97a8a77a4c90c8330108500d19100532d4b62d04b1280808f806643ccfa3fafac110499b05198163ee001bc428690c026fc156048045386419a404b12e0ff0033302c1004114cb42804643ccfa3fafac110499b05198163ee01034028210e006003f05581254bd45385218054f4992190660210a1e0cc3dc3043a8629a329012e19f000c8799f47f5f5822093360a3302c7dc1a01410001f82ac092a5ea29c290c02a7a4c90c8330103c074022a0e53988d23808030a325c91034203c4980ff804643ccfa3fafac110499b05198163ee0d00a0800600438fc15604952f514e14860153d264864198081e04f0c150338f8078808ca404b85fc1d321e67d1fd7d608824cd82e0a3302c7dc05040030021c7e0ab024a97a8a70a60d0c02a7a4c90c8330103c2a01a258f81a880074631554727c682344f238e619c7c03c401260e2cc67e0d190f33e8febeb0441266c1705198163ee739ca0000a08006fc15604c3854bd45385306860153d264864198081e150338f80788024c1c59867c68321e67d1fd7d608824cd828cc0b1f721c000141000df87e4ab0261c2a5ea29c290c02a7a4c90c8330103c09c661ee182a14314d1928caa2380c1f46830dfc6a44a7ecb116f8c6643ccfa3fafac110499b05198163ee0d0000282001006fc3f2558130e152f514e14860153d26486419808038781392d0c1f0400d40e9544391ca181829a32518fa3435261894fe162fd8dfc1d321e67d1fd7d608824cd828cc0b1f70680001410008037e0ab0261c2a5ea29c290c02a7a40b324320cc0401c3c258f82006a51c9f1b88e398671f18b10f83a643ccfa3fafac110499b05198163ee00020013f0558130e152f514e14860153d264864198080e80b0c91f0d144401f07e12c4c00e15f014c8799f47f5f5822093360a3302c7dc000401d7e0ab0261c8648f2a5ea29c290c21a2882a7a4c90c83325c04200053e8f9268990202be02990f33e8febeb0441266c1466058fb9280e80008004fc15604c390c91e54bd4538521843451054f4992190664b92c0200e401307e93202867c05321e67d1fd7d608824cd828cc0b1f70680004002081f82ac0923c940c01d3c0f12649a2600de83a643ccfa3fafac110499b05198163eefc1560495214860151e84d1e64c818489dd9080c8799f47f5f5820cc0b1f7240917e0ab024a97a8290a9e94b260e990f33e8febeb0441266c1466058fb9de7a9ec7900001120491264c3f05581205861a068c8799f47f5f5822093360a3302c7dc00009f82ac092a5ea29c290c02a7a4c90c83301027068100f01d28c07228be050e5398382348e0309f4f51625d12200fc3e09815f820643ccfa3fafac110499b05198163ee0d02000004fc15604952f514e14860153d264864198081e17e1003a4a12c779ec481300584fc1d321e67d1fd7d608824cd828cc0b1f708c4d00df82ac092a5ea29c290c02a7a4c90c833010270f0114251b10038050aa21c53238b52d00c12837e10190f33e8febeb0441266c1466058fb8340800001804453f05581254bd45385218054f4992190660204e1e17e358708c0800e8eccdb104fb322c290a30f623f074c8799f47f5f5822093360a3302c7dc1a0400000c02229f82ac092a5ea29c0f0a4300a9e9324320cc040f06b6698727c58521461ec2be0e990f33e8febeb0441266c1466058fb82000004fc15604952f514e14860153d26486419808138780d17e520281c2368c0808e92c0e81ec531cc7918bd8b07491a042b4401f07d13433f068c8799f47f5f5822093360a3302c7dc7600003009f82ac091f0a97a8a70a4306658866c2a7a4c90c8330103c1ac5826d465688709f83a643ccfa3fafac110499b05198163ee0814800004fc3f25581254bd45385218054f4992190660204e1e0281c03403a2c8921e4b882fd0384c1f8481009e88fc1a321e67d1fd7d608824cd828cc0b1f72901000003009f82ac092a5ea29c290c02a7a4c90c833010270
]
private lemma ord_ok_g3 : symOrder_g3.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g3 : autsA_g3.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g3 : autsW_g3.all (OMA.R55.checkAutoW 4131253619776 false) = true := by decide +kernel
private lemma spec_ok_g3 : specs_g3.all (fun sp => decide (sp.1 < autsA_g3.length) && decide (sp.2.1 < autsW_g3.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g3 : OMA.R55.checkInstance 4131253619776 10 10 65536 491 false clqWits_g3 degWits_g3 0 symOrder_g3 autsA_g3 autsW_g3 specs_g3 1036420518704923971789245042512167130207846434567099010652577208742240304894826660684172762231174682658771147898989087195184170933819064466439929857 chunks_g3 = true := by
  decide +kernel

private def clqWits_g4 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,69644,69652,69668,69700,69764,69656,69672,69704,69768,69680,69712,69776,69728,69792,69824]
private def degWits_g4 : List Nat := [6144151,6144279,6144535,6145047,6146071,6148119,6038431,6038943,6039967,6042015,6039199,6040223,6042271,6040735,6042783,6043807,6039327,6040351,6042399,6040863,6042911,6043935,6041119,6043167,6044191,6044703]
private def symOrder_g4 : List (Nat × Nat) := []
private def autsA_g4 : List (List Nat) := []
private def autsW_g4 : List (List Nat) := []
private def specs_g4 : List (Nat × Nat × Nat) := []
private def chunks_g4 : List Nat := [
0xf3f0460021ae2695b4a1e9a0140079f8630010d715c5693d3444788fc10c6006bb4a2ae305b057a0863001bdac5872641344778704314603a0b818adc8d30c9cf05e8628c04dd05b71148960afc314602ee82db8aac6b0379f8a301d06e5d6a1348f15c0bd045180d32e832a692043417e08a301759469974c582f3f04406f92daa8cd87a4802f01e7e188601bc1656a3d2443700f410c4c00db254e82488cd19f82189655461b64a514f3f043be6ada7a3b30a200380
]
private lemma ord_ok_g4 : symOrder_g4.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g4 : autsA_g4.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g4 : autsW_g4.all (OMA.R55.checkAutoW 3031741992000 false) = true := by decide +kernel
private lemma spec_ok_g4 : specs_g4.all (fun sp => decide (sp.1 < autsA_g4.length) && decide (sp.2.1 < autsW_g4.length)) = true := by decide +kernel
private lemma chk_g4 : OMA.R55.checkInstance 3031741992000 6 6 65536 15 false clqWits_g4 degWits_g4 0 symOrder_g4 autsA_g4 autsW_g4 specs_g4 0 chunks_g4 = true := by
  decide +kernel

private def clqWits_g5 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,69644,69652,69668,69700,69764,69656,69672,69704,69768,69680,69712,69776,69728,69792,69824]
private def degWits_g5 : List Nat := [1950103,1950359,1950871,1951895,1953943,1950487,1950999,1952023,1954071,1951255,1952279,1954327,1952791,1954839,1955863,6103455,6103711,6104223,6105247,6107295,6103839,6104351,6105375,6107423,6104607,6105631,6107679,6106143,6108191,6109215]
private def symOrder_g5 : List (Nat × Nat) := []
private def autsA_g5 : List (List Nat) := []
private def autsW_g5 : List (List Nat) := []
private def specs_g5 : List (Nat × Nat × Nat) := []
private def chunks_g5 : List Nat := [
0x4c9519e02e9cb65e74c9a264880880000992a4460583136f52040264a9119e2205db72061fb00804c9521e246c8bc401020068456a93b43ac8c9a5a40992110000068468b410126cc89c506c91d12f020400d08b5933384099a30443b410400b5934664561b24a48193019c0412c56a40015e6ca965c60c8a28e00046ae5e5c11c2a38c1a282d8095aa4e0008d2e58eae3250d0c682083868f0a056036c40a0258108386811e156112b121a8184003c2922c05b1136541ac0800838b121e40a1902902ad5041a00b8f2c15015db76010710283c02b550960020e60e5b8f2254c1420016014a84e1069f1e39c958aa1cc57a72b0087c20d52a07972c14e398ba7611a8f1aa13962444d9506e1a11dba6ac47b82051f112a600346a13e8023b74e1a963664a982829c1109f408823268ccc1a3a6cc9c1ce088909f2e11cb63a58c9434318111213e80ac16e6c6a02288c5c2365e689824023854ba808b8d18168084499c08308b5933504499834703a631c80449842ed0d9d24255160b26cdce0d28d3505cb33a64b962831304e183505a17282cf0572f6068e183a64721ea378178f22bd72d97933a64d1010b7861eae6e4ce1d1278ae9c1813d79142f1e3d0bc8afc9906ed8e9c1288ab97b03464e1d1c78b116ae5e5ca1a382d1109c464ccd10381cf10b930871b1a205012224374e0c0e1972610e363440a0244384c1bb42668b823c23b096b22648d191088458b9d0ab8d19187844c91d0a30a6ce1d1ac8d191c78258b9d1a31ac16af52a0d9c3a58b8d5407ec172f3a6cd1938392fc9bf72d8e923464421f9c261cd373a48d8943f40a93922c64099f25488cf3b74e189b246432dea33ce189023c
]
private lemma ord_ok_g5 : symOrder_g5.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g5 : autsA_g5.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g5 : autsW_g5.all (OMA.R55.checkAutoW 4129106136128 false) = true := by decide +kernel
private lemma spec_ok_g5 : specs_g5.all (fun sp => decide (sp.1 < autsA_g5.length) && decide (sp.2.1 < autsW_g5.length)) = true := by decide +kernel
private lemma chk_g5 : OMA.R55.checkInstance 4129106136128 7 7 65536 62 false clqWits_g5 degWits_g5 0 symOrder_g5 autsA_g5 autsW_g5 specs_g5 0 chunks_g5 = true := by
  decide +kernel

private def clqWits_g6 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,69644,69652,69668,69700,69764,69656,69672,69704,69768,69680,69712,69776,69728,69792,69824]
private def degWits_g6 : List Nat := [1950103,1950359,1950871,1951895,1953943,1950487,1950999,1952023,1954071,1951255,1952279,1954327,1952791,1954839,1955863,6054303,6054559,6055071,6056095,6058143,6054687,6055199,6056223,6058271,6055455,6056479,6058527,6056991,6059039,6060063]
private def symOrder_g6 : List (Nat × Nat) := []
private def autsA_g6 : List (List Nat) := []
private def autsW_g6 : List (List Nat) := []
private def specs_g6 : List (Nat × Nat × Nat) := []
private def chunks_g6 : List Nat := [
0x40aba66881e77d3061454f4110220081595d33036dca5eab0b32d9500440acae98814b36d1c9865019e0881595cd12c7a40ecda2a86e0440aca6689465048f581602275c6b8d54312aaa428a0780f138d7113b9d99165204903c1709df5ae2d891acabe91e886d13beb8c5b61911e490446609df5c6adb0ab2a2c5284f027e0134cf26d865d71a39c17813d02e26fb3ab36ab86b44f0279f517684e5d599318204f3f028baad30e16a13ff449e4177c1a4143d309a10bffbce0e2298ea9e22c4923179df071161a4131d83f9ffaefc9a42c9191b388b64bc5d33cadf1349d22771b4496feb1e90a3170b6ef1df96fe751a64c67df616dfe2cdaae3a6abf9648efc2e75869971b399f79ea77e16dceaf246e36c34c9d0f7cf77db2b9d5d291c6d125bef9edf85aeaf246e36c34c9cef7d5e48c8690e5c4581d7ea0d78eb29106234f1d4bd9d0699213ee99f8da2e3a9128f6aa2587c5edcf24d171841a1dfe5544b0f89df6dcc38aa8d16ef2a961f36cae71544f117e435512b5ef88047e6e3088eef21aa8954b7341c6111d7edf6dd5512b8c2a5a7c
]
private lemma ord_ok_g6 : symOrder_g6.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g6 : autsA_g6.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g6 : autsW_g6.all (OMA.R55.checkAutoW 4130716748864 false) = true := by decide +kernel
private lemma spec_ok_g6 : specs_g6.all (fun sp => decide (sp.1 < autsA_g6.length) && decide (sp.2.1 < autsW_g6.length)) = true := by decide +kernel
private lemma chk_g6 : OMA.R55.checkInstance 4130716748864 6 6 65536 36 false clqWits_g6 degWits_g6 0 symOrder_g6 autsA_g6 autsW_g6 specs_g6 0 chunks_g6 = true := by
  decide +kernel

private def clqWits_g8 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,69644,69652,69668,69700,69764,69656,69672,69704,69768,69680,69712,69776,69728,69792,69824]
private def degWits_g8 : List Nat := [6144151,6144279,6144535,6145047,6146071,6148119,5792671,5793183,5794207,5796255,5793439,5794463,5796511,5794975,5797023,5798047,5793567,5794591,5796639,5795103,5797151,5798175,5795359,5797407,5798431,5798943]
private def symOrder_g8 : List (Nat × Nat) := []
private def autsA_g8 : List (List Nat) := []
private def autsW_g8 : List (List Nat) := []
private def specs_g8 : List (Nat × Nat × Nat) := []
private def chunks_g8 : List Nat := [
0x7a18a300248174816e6c9680f3f0c4004902d8c8e07aab06f05e7c00813f23021081080b0a10914603a61027e0840b42a665792d8580f3f0848803887de901e7e084247354f11841401a03d0431b0826d383a4779f8a331648f4d71542bf04519b4352a8bacc98c31e8228d3419688410f431a2e2649898218a36ca70d9196983986bf0c51acaaedb86a4d79faf13c2284f3f0475e3ba6be8d20a04d09f82189ba9962751558a614f410c48a0cb0d8c919e82ce35401302f3f0c77d2aa3b26bb8230479f822d6cc964990540bf04d4a84e5f835c94270fc10c74cd5b4bb85a8b
]
private lemma ord_ok_g8 : symOrder_g8.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g8 : autsA_g8.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g8 : autsW_g8.all (OMA.R55.checkAutoW 3039795055680 false) = true := by decide +kernel
private lemma spec_ok_g8 : specs_g8.all (fun sp => decide (sp.1 < autsA_g8.length) && decide (sp.2.1 < autsW_g8.length)) = true := by decide +kernel
private lemma chk_g8 : OMA.R55.checkInstance 3039795055680 6 6 65536 26 false clqWits_g8 degWits_g8 0 symOrder_g8 autsA_g8 autsW_g8 specs_g8 0 chunks_g8 = true := by
  decide +kernel

private def clqWits_g9 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,8460,8468,8484,8516,8580,8472,8488,8520,8584,8496,8528,8592,8544,8608,8640]
private def degWits_g9 : List Nat := [7455119,7455375,7455887,7456911,7458959,7455503,7456015,7457039,7459087,7456271,7457295,7459343,7457807,7459855,7460879,3899801,3900057,3900569,3901593,3903641,3900185,3900697,3901721,3903769,3900953,3901977,3904025,3902489,3904537,3905561]
private def symOrder_g9 : List (Nat × Nat) := []
private def autsA_g9 : List (List Nat) := []
private def autsW_g9 : List (List Nat) := []
private def specs_g9 : List (Nat × Nat × Nat) := []
private def chunks_g9 : List Nat := [
0x529d19f02edcb46070a97224c78480000a54273e05ab338b48933a6c90978100a54233e04b3a3a5d78f26482b808052a13a33e54d96809020403a76792253699891241980003b74d40957060514042d0b008076e18ab548090840102015aa400da3088de190580020dcb768c0a9430fd1101e4403801e489534102dd8100e9020cf244a9a09b02b88920cb02057035485b1164547ac2e7098470302d992e2c30d950688b9c3a35a0c88f2458d9506606ad0013ac97162e3c9130ab18055aa488062d242100409e4b04d9832f8e04098143909a28545a00b35a6089084534640981408714722586012d2241e1c5152c50c1b3228c099af280912c1e40c9624056059af2830ba1264079a04a0464b1d285cd0c30c26708bd6e68c073870cedcb72670d18201d21a29920f5d180c60ce1bb65c4ce9c1278a4040f290cb1902710b59101031051c375c4ce9724587855445ad5a322620a21db7605c7933408f0d6b566c899c341cf09ab466c8d0e28e46953417cb981a1c87c4499c7c41b9d24250f9cb65e8d2a624409884c180e9cb35e5ce92263c2aa04039056b42644e921298100e171a75813223c2260bb74d58921e4419e00b74e1ab1203c88040b80685b35e5c790260922ce40342cbad224098748b6cc971c2e3c8930888074d9c1c31ce5bb43868b8b33f7ce5bb038689873be7a7572f3464e1b1c87c4c91d10d8e1b1277a68c9d10310b59b2246cc8633c
]
private lemma ord_ok_g9 : symOrder_g9.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g9 : autsA_g9.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g9 : autsW_g9.all (OMA.R55.checkAutoW 4131285077056 false) = true := by decide +kernel
private lemma spec_ok_g9 : specs_g9.all (fun sp => decide (sp.1 < autsA_g9.length) && decide (sp.2.1 < autsW_g9.length)) = true := by decide +kernel
private lemma chk_g9 : OMA.R55.checkInstance 4131285077056 7 7 65536 54 false clqWits_g9 degWits_g9 0 symOrder_g9 autsA_g9 autsW_g9 specs_g9 0 chunks_g9 = true := by
  decide +kernel

private def clqWits_g10 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,139276,139284,139300,139332,139396,139288,139304,139336,139400,139312,139344,139408,139360,139424,139456]
private def degWits_g10 : List Nat := [3899801,3900057,3900569,3901593,3903641,3900185,3900697,3901721,3903769,3900953,3901977,3904025,3902489,3904537,3905561,3826081,3826337,3826849,3827873,3829921,3826465,3826977,3828001,3830049,3827233,3828257,3830305,3828769,3830817,3831841]
private def symOrder_g10 : List (Nat × Nat) := []
private def autsA_g10 : List (List Nat) := []
private def autsW_g10 : List (List Nat) := []
private def specs_g10 : List (Nat × Nat × Nat) := []
private def chunks_g10 : List Nat := [
0x154f240177c6b8b2a2c7a090300220279200f7d14c0f41a5d309e1440553c0e87934cda920990e0e202a920597743b923d315a1c40553c8d32a2cbba62c3003bb08c628114c1e385abaa03ab38d9ad02298011b2920dc75344960714dde9814e2688f1aab9e23848a6c3bdca41c4da4581d83c5306e3cf95be8d30a2ab96e2a298301e7dc6dd1b255758d71514cc06038d36eb272869bbe3501b0de7d455661929c1cddf1880922d871b0ca033439b1ef50113d25956c35873512c34e3c6a89e830a2a03808a6725869cae55744f4c46d314d442e30d536a28263b298a6a257186955172d54c53512c3d6cd66a2f79e82613e68badb399e7d751ae5d59931d345d73b5e9ba94d1b4ca043668bae73bd37525973c55cd5f3b677d94b3328b4481e902f8ac9a2f37cae5923eb4556c37576574c4c79a5ada4ca088cdf2cae9998554f306d664a6795d3344c2aa1e82202bc
]
private lemma ord_ok_g10 : symOrder_g10.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g10 : autsA_g10.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g10 : autsW_g10.all (OMA.R55.checkAutoW 3031773449280 false) = true := by decide +kernel
private lemma spec_ok_g10 : specs_g10.all (fun sp => decide (sp.1 < autsA_g10.length) && decide (sp.2.1 < autsW_g10.length)) = true := by decide +kernel
private lemma chk_g10 : OMA.R55.checkInstance 3031773449280 6 6 65536 29 false clqWits_g10 degWits_g10 0 symOrder_g10 autsA_g10 autsW_g10 specs_g10 0 chunks_g10 = true := by
  decide +kernel

private def clqWits_g11 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,8460,8468,8484,8516,8580,8472,8488,8520,8584,8496,8528,8592,8544,8608,8640]
private def degWits_g11 : List Nat := [7455119,7455375,7455887,7456911,7458959,7455503,7456015,7457039,7459087,7456271,7457295,7459343,7457807,7459855,7460879,3899801,3900057,3900569,3901593,3903641,3900185,3900697,3901721,3903769,3900953,3901977,3904025,3902489,3904537,3905561]
private def symOrder_g11 : List (Nat × Nat) := []
private def autsA_g11 : List (List Nat) := []
private def autsW_g11 : List (List Nat) := []
private def specs_g11 : List (Nat × Nat × Nat) := []
private def chunks_g11 : List Nat := [
0xa5427467c0890ad169258000a13a33eedd356248d952c3c88378102edd3100792114a48dc25800079225029a2c46eb894358100792254c060b96044c3c58100912a6320579836f8e280803c95312324099a3a2140408268b403256695193a809102621e0008056a90026eb89161f0160808056a901a285df8f6058e9918e04eda805480b38286632408176e9c35620802140008e40a16c659942c88b9a3a31a040a14410b951adca0b48468cd91c3674c9a30392100b466c969130403ac3664906681025452e6f147845848d9606c025009500c012c165d028c9b2c50a98146044088f2a60a0030072d9794203c12c32589015810ad19891892ef57b91e582982957a17ac5ab876407920278cb981a3a388f99070875ed9993206879704804f56b01a37a45eb41ef88f4d8d3a716932224e24a9b38346357362228addb1b14486b9bb62674e093c3350d7b92640e991088660e1a7904e991c786791a44ac5c3a7640c190cb85097326c4cb9c087081cd142e2d7932009108c1c342c62d9ad3460e13201ce1dfc227021b26e5c2a201a28d0e9910586b571414221042b22e481020bf64b4815fb7604050603768c0d172608f00ebf64b4d1926484220162e742ae346461df93247428c2be5ee59932474b170a97cf4e34605c98433e3a6ce0d5a4c9093bd2e58e8d18d78bdcb62648e9934212f0e3c5cdc9923a6c4a1e1a381c9b03a6cc8e43c
]
private lemma ord_ok_g11 : symOrder_g11.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g11 : autsA_g11.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g11 : autsW_g11.all (OMA.R55.checkAutoW 4129137593408 false) = true := by decide +kernel
private lemma spec_ok_g11 : specs_g11.all (fun sp => decide (sp.1 < autsA_g11.length) && decide (sp.2.1 < autsW_g11.length)) = true := by decide +kernel
private lemma chk_g11 : OMA.R55.checkInstance 4129137593408 7 7 65536 59 false clqWits_g11 degWits_g11 0 symOrder_g11 autsA_g11 autsW_g11 specs_g11 0 chunks_g11 = true := by
  decide +kernel

private def clqWits_g12 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,34828,34836,34852,34884,34948,34840,34856,34888,34952,34864,34896,34960,34912,34976,35008]
private def degWits_g12 : List Nat := [3072149,3072277,3072533,3073045,3074069,3076117,7209885,7210397,7211421,7213469,7210653,7211677,7213725,7212189,7214237,7215261,7210781,7211805,7213853,7212317,7214365,7215389,7212573,7214621,7215645,7216157]
private def symOrder_g12 : List (Nat × Nat) := []
private def autsA_g12 : List (List Nat) := []
private def autsW_g12 : List (List Nat) := []
private def specs_g12 : List (Nat × Nat × Nat) := []
private def chunks_g12 : List Nat := [
0xf3f0460021ae2695b4a1e9a0140079f8630010d715c5693d3444788fc10c6006bb4a2ae305b057a0863001bdac5872641344778704314603a0b818adc8d30c9cf05e8628c04dd05b71148960afc314602ee82db8aac6b0379f8a301d06e5d6a1348f15c0bd045180d32e832a692043417e08a301759469974c582f3f04406f625aa0ce4a1eb02f01e7e1880d9bc155aa4913c3700f410c4c00db254e92280cd01f8218955946d960a514f3f043becc66a2b69e8a00380
]
private lemma ord_ok_g12 : symOrder_g12.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g12 : autsA_g12.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g12 : autsW_g12.all (OMA.R55.checkAutoW 24744948898880 false) = true := by decide +kernel
private lemma spec_ok_g12 : specs_g12.all (fun sp => decide (sp.1 < autsA_g12.length) && decide (sp.2.1 < autsW_g12.length)) = true := by decide +kernel
private lemma chk_g12 : OMA.R55.checkInstance 24744948898880 6 6 65536 15 false clqWits_g12 degWits_g12 0 symOrder_g12 autsA_g12 autsW_g12 specs_g12 0 chunks_g12 = true := by
  decide +kernel

private def clqWits_g13 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,4364,4372,4388,4420,4484,4376,4392,4424,4488,4400,4432,4496,4448,4512,4544,312]
private def degWits_g13 : List Nat := [7455119,7455375,7455887,7456911,7458959,7455503,7456015,7457039,7459087,7456271,7457295,7459343,7457807,7459855,7460879,5095831,5096087,5096599,5097623,5099671,5096215,5096727,5097751,5099799,5096983,5098007,5100055,5098519,5100567,5101591]
private def symOrder_g13 : List (Nat × Nat) := []
private def autsA_g13 : List (List Nat) := []
private def autsW_g13 : List (List Nat) := []
private def specs_g13 : List (Nat × Nat × Nat) := []
private def chunks_g13 : List Nat := [
0x12254c9c0826108c2400c00912a7020883c7460d1322703bc10c00912a64e04812330444860218012a64ee5c3738bc8932474d897811805c2f00cc7ac564941680c003002c56a010140c4c9664b023000158ad4102915e192cc980863358ad4366a6571025196046006acd702684569b24a8c982019e0012a025001000c70dd7821e45696246ca8360104b550060c4a983258d8a580183c12a2004a98220120063068ddd2d543ca192c4880168104a468e2a14a0820b3c08a9866604c01041042ec010c20b30e59af085088059730e598431768dca08b8b2ea501f7e85a37289163089c52989846640d075215cbca0900c2e7d48b044621c59f1a12e307051a10791785891b06b1ac189636348346133844797086083183a243cb3b2e4ce85505187c71560edd0f245c99d2c15a7d49f40d1b9429f18554ae66d88932068e075a0187d48b04548b36c40d1c261da7c6346eecb8f20689824821838ab076e890f2674b960ac3e317366ad09133a44d9c12b1c7d021448dec77d0c7156ee8d1918f187d021448e4bd30d1dba2868c8c73d867d021448cf4968ddd1a3231b24fa04254c332c96cecfa12a486f5f433228db47630d25f3976f0c1b33088120c9906a2ae62646162933514cb52e3c11e2c072e19af3a5c98544080c8cbc6ac4d171e4c8025c07e51735206631a03970f44f49c83b0049c6e6842043a7070c1a0e59058b9d18318cdab4326871473f8ecdab4346471e3947ee1bbd2a58eb99b52668e883466ce4a09fae605458c5c66ce5e3f643c8014328cc572f3a5cd0c3c62715c333afcb8f0a88c40d138ad4e921078a5c7930438ac972f6070b9a167168934472d880f007888932d8871a371e400262224cb49c4663cb8444444b4813341cb11e3a70d4d1c2e2cf0d9315ec0d0e3268445bbb7440d1324744260b262b98173a7069c69b3ac1b933420d009325cbcb9d3430efdf3c6c586f9f167ad0d191c67ce9c353868b8b33e3670e8e18e6eccd9d3858b8d3bd
]
private lemma ord_ok_g13 : symOrder_g13.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g13 : autsA_g13.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g13 : autsW_g13.all (OMA.R55.checkAutoW 7154941795392 false) = true := by decide +kernel
private lemma spec_ok_g13 : specs_g13.all (fun sp => decide (sp.1 < autsA_g13.length) && decide (sp.2.1 < autsW_g13.length)) = true := by decide +kernel
private lemma chk_g13 : OMA.R55.checkInstance 7154941795392 7 7 65536 80 false clqWits_g13 degWits_g13 0 symOrder_g13 autsA_g13 autsW_g13 specs_g13 0 chunks_g13 = true := by
  decide +kernel

private def clqWits_g14 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,133132,133140,133156,133188,133252,133144,133160,133192,133256,133168,133200,133264,133216,133280,133312]
private def degWits_g14 : List Nat := [2548117,2548373,2548885,2549909,2551957,2548501,2549013,2550037,2552085,2549269,2550293,2552341,2550805,2552853,2553877,1761697,1761953,1762465,1763489,1765537,1762081,1762593,1763617,1765665,1762849,1763873,1765921,1764385,1766433,1767457]
private def symOrder_g14 : List (Nat × Nat) := []
private def autsA_g14 : List (List Nat) := []
private def autsW_g14 : List (List Nat) := []
private def specs_g14 : List (Nat × Nat × Nat) := []
private def chunks_g14 : List Nat := [
0xc2dbaf042ae999b65859550a80006385b702e853b322ca34b98f080c2ebc2f188ce1018e16de0acbaadbae1ac080c70b6ebeca9ca1a63c51754b8020587080040e37db289d7965e071b54d780044f4043fdb5cb8c68a2ab96f04303422ba59cdb61245019a006011df29832468b8c3480ee0174c19d17153c4402d20a2e7a61181a660d050f0394966415815d3322828c1ea809037db2485ae645b3d5583607c6fb649a4e8b222db84b05aa194ee36c9345c3d55c469d0d5420726d6b9a2e303b0e865a0e40f5d44da095ac32d5421d22c6a7aaa00c38865f8e74bd310724408878e09c44f1fa323deb545b3d558347a98aee68b6e127f4f5d64dd14a2a1eeb9904210f4f51604bebf01dd6aab6c2ca14a39d7da3b35945cc41cfc0eb4c38d9c73937486a771b449410f47224cfbd308b632bd75e8d24d96883fb8dd7c734b23ae36cb4733c
]
private lemma ord_ok_g14 : symOrder_g14.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g14 : autsA_g14.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g14 : autsW_g14.all (OMA.R55.checkAutoW 20346934107200 false) = true := by decide +kernel
private lemma spec_ok_g14 : specs_g14.all (fun sp => decide (sp.1 < autsA_g14.length) && decide (sp.2.1 < autsW_g14.length)) = true := by decide +kernel
private lemma chk_g14 : OMA.R55.checkInstance 20346934107200 6 6 65536 36 false clqWits_g14 degWits_g14 0 symOrder_g14 autsA_g14 autsW_g14 specs_g14 0 chunks_g14 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1.H1 := by
  intro g hg H _ hK5 hI4 hDeg hN0 hW0 hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.R55.refute_of_checkInstance 4131253357632 9 9 65536 383 false clqWits_g0 degWits_g0 0 symOrder_g0 autsA_g0 autsW_g0 specs_g0 710905755573299855808942839333451075599065678344093592813936994840634982401 chunks_g0 ord_ok_g0 autA_ok_g0 autW_ok_g0 spec_ok_g0 chk_g0 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 4139306421312 7 7 65536 65 false clqWits_g1 degWits_g1 0 symOrder_g1 autsA_g1 autsW_g1 specs_g1 0 chunks_g1 ord_ok_g1 autA_ok_g1 autW_ok_g1 spec_ok_g1 chk_g1 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 4131284814912 6 6 65536 28 false clqWits_g2 degWits_g2 0 symOrder_g2 autsA_g2 autsW_g2 specs_g2 0 chunks_g2 ord_ok_g2 autA_ok_g2 autW_ok_g2 spec_ok_g2 chk_g2 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 4131253619776 10 10 65536 491 false clqWits_g3 degWits_g3 0 symOrder_g3 autsA_g3 autsW_g3 specs_g3 1036420518704923971789245042512167130207846434567099010652577208742240304894826660684172762231174682658771147898989087195184170933819064466439929857 chunks_g3 ord_ok_g3 autA_ok_g3 autW_ok_g3 spec_ok_g3 chk_g3 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 3031741992000 6 6 65536 15 false clqWits_g4 degWits_g4 0 symOrder_g4 autsA_g4 autsW_g4 specs_g4 0 chunks_g4 ord_ok_g4 autA_ok_g4 autW_ok_g4 spec_ok_g4 chk_g4 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 4129106136128 7 7 65536 62 false clqWits_g5 degWits_g5 0 symOrder_g5 autsA_g5 autsW_g5 specs_g5 0 chunks_g5 ord_ok_g5 autA_ok_g5 autW_ok_g5 spec_ok_g5 chk_g5 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 4130716748864 6 6 65536 36 false clqWits_g6 degWits_g6 0 symOrder_g6 autsA_g6 autsW_g6 specs_g6 0 chunks_g6 ord_ok_g6 autA_ok_g6 autW_ok_g6 spec_ok_g6 chk_g6 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 3039795055680 6 6 65536 26 false clqWits_g8 degWits_g8 0 symOrder_g8 autsA_g8 autsW_g8 specs_g8 0 chunks_g8 ord_ok_g8 autA_ok_g8 autW_ok_g8 spec_ok_g8 chk_g8 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 4131285077056 7 7 65536 54 false clqWits_g9 degWits_g9 0 symOrder_g9 autsA_g9 autsW_g9 specs_g9 0 chunks_g9 ord_ok_g9 autA_ok_g9 autW_ok_g9 spec_ok_g9 chk_g9 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 3031773449280 6 6 65536 29 false clqWits_g10 degWits_g10 0 symOrder_g10 autsA_g10 autsW_g10 specs_g10 0 chunks_g10 ord_ok_g10 autA_ok_g10 autW_ok_g10 spec_ok_g10 chk_g10 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 4129137593408 7 7 65536 59 false clqWits_g11 degWits_g11 0 symOrder_g11 autsA_g11 autsW_g11 specs_g11 0 chunks_g11 ord_ok_g11 autA_ok_g11 autW_ok_g11 spec_ok_g11 chk_g11 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 24744948898880 6 6 65536 15 false clqWits_g12 degWits_g12 0 symOrder_g12 autsA_g12 autsW_g12 specs_g12 0 chunks_g12 ord_ok_g12 autA_ok_g12 autW_ok_g12 spec_ok_g12 chk_g12 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 7154941795392 7 7 65536 80 false clqWits_g13 degWits_g13 0 symOrder_g13 autsA_g13 autsW_g13 specs_g13 0 chunks_g13 ord_ok_g13 autA_ok_g13 autW_ok_g13 spec_ok_g13 chk_g13 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
  · exact OMA.R55.refute_of_checkInstance 20346934107200 6 6 65536 36 false clqWits_g14 degWits_g14 0 symOrder_g14 autsA_g14 autsW_g14 specs_g14 0 chunks_g14 ord_ok_g14 autA_ok_g14 autW_ok_g14 spec_ok_g14 chk_g14 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
