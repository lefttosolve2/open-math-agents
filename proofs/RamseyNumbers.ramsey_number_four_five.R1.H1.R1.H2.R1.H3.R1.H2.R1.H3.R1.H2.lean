import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1

-- Resolution verifier adapted from the accepted proof of
-- RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.
namespace OMA.RamseyCubeBlocks
def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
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
def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
def replay (bits mask perChunkM1 : Nat) (tree : BTree (Nat × Nat))
    (stream : BitStream) (steps chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some tree
  | n + 1 => do
      let (dest + 1, stream) ← stream.next bits mask perChunkM1 | none
      let (first + 1, stream) ← stream.next bits mask perChunkM1 | none
      let (clause, stream) ← runChain bits mask perChunkM1 tree stream (tree.get first) chainFuel
      replay bits mask perChunkM1 (tree.set dest clause) stream n chainFuel

theorem replay_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps tree stream fuel result, tree.All (validCl a) →
      replay bits mask perChunkM1 tree stream steps fuel = some result → result.All (validCl a)
  | 0, _, _, _, _, hin, h => by
      simp only [replay, Option.some.injEq] at h
      exact h ▸ hin
  | n + 1, tree, stream, fuel, result, hin, h => by
      cases hd : stream.next bits mask perChunkM1 with
      | none => simp [replay, hd] at h
      | some d =>
        rcases d with ⟨dest, stream₁⟩
        cases dest with
        | zero => simp [replay, hd] at h
        | succ dest =>
          cases hf : stream₁.next bits mask perChunkM1 with
          | none => simp [replay, hd, hf] at h
          | some f =>
            rcases f with ⟨first, stream₂⟩
            cases first with
            | zero => simp [replay, hd, hf] at h
            | succ first =>
              cases hc : runChain bits mask perChunkM1 tree stream₂ (tree.get first) fuel with
              | none => simp [replay, hd, hf, hc] at h
              | some x =>
                rcases x with ⟨clause, stream₃⟩
                have hcl := runChain_sound hin fuel stream₂ (tree.get first) clause stream₃
                  (tree.get_all hin first) hc
                exact replay_sound n _ _ fuel result (tree.set_all hin dest clause hcl)
                  (by simpa [replay, hd, hf, hc] using h)

def blockCheck (depth bits mask perChunkM1 steps fuel baseMask importMask : Nat)
    (F units known : List (Nat × Nat)) (exports : List (Nat × (Nat × Nat))) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask baseMask F ++ (units ++ filterMask importMask known)) with
  | none => false
  | some tree =>
    match replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => false
    | some result => exports.all fun e => decide (result.get e.1 = e.2)

theorem block_sound {a : Nat → Bool} {depth bits mask perChunkM1 steps fuel baseMask importMask : Nat}
    {F units known : List (Nat × Nat)} {exports : List (Nat × (Nat × Nat))} {chunks : List Nat}
    (hF : ∀ cl ∈ F, validCl a cl) (hU : ∀ cl ∈ units, validCl a cl) (hK : ∀ cl ∈ known, validCl a cl)
    (h : blockCheck depth bits mask perChunkM1 steps fuel baseMask importMask F units known exports chunks = true) :
    ∀ cl ∈ exports.map Prod.snd, validCl a cl := by
  have hstart : ∀ cl ∈ filterMask baseMask F ++ (units ++ filterMask importMask known), validCl a cl := by
    intro cl hc
    simp only [List.mem_append] at hc
    rcases hc with hf | hu | hk
    · exact hF cl (mem_filterMask hf)
    · exact hU cl hu
    · exact hK cl (mem_filterMask hk)
  cases hl : loadTree depth (filterMask baseMask F ++ (units ++ filterMask importMask known)) with
  | none => simp only [blockCheck, hl, Bool.false_eq_true] at h
  | some tree =>
    cases hr : replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => simp only [blockCheck, hl, hr, Bool.false_eq_true] at h
    | some result =>
      have hall := replay_sound steps tree (.mk 0 0 chunks) fuel result (loadTree_all hstart hl) hr
      have hout : exports.all (fun e => decide (result.get e.1 = e.2)) = true := by
        simpa only [blockCheck, hl, hr] using h
      intro cl hc
      obtain ⟨⟨slot, pair⟩, hmem, rfl⟩ := List.mem_map.mp hc
      have heq : result.get slot = pair := of_decide_eq_true (List.all_eq_true.mp hout _ hmem)
      rw [← heq]
      exact result.get_all hall slot

theorem append_valid {a : Nat → Bool} {A B : List (Nat × Nat)}
    (hA : ∀ cl ∈ A, validCl a cl) (hB : ∀ cl ∈ B, validCl a cl) :
    ∀ cl ∈ A ++ B, validCl a cl := by
  intro cl h
  exact (List.mem_append.mp h).elim (hA cl) (hB cl)

private def stream0_0 : List Nat := [
  0x76e18ddb1d03760bdfd80080a10021b803749940402d7ca6ec1f26945a579140530ac71dfe0000a41502c9bc37af24143c83e4f7800403809014a98c368224c4a3160fc605ef26b08ae45db04476ed09fd88e10e7a0fc1f10540a04338b10469122b89072e29a19c90dcc580040380a791251eb726e49fd9f23de0a814086716208d21f47120f816b8a70a724373fb000e3c4438e3a06fc179d10f21682e9db70c0a5fd800807014f402a0507a4d20887120f8fc086716d0dc506e3927a4004043d479c471e700101202bf93d07b0473fa3d445c3f1814c496cf926b19ee3c2038e494f781f02f0566b9ef0003606bc15bfa000c59feb160010101d03f7f09acc0b163ce2398b0000540a0d7bf900100dfc9ad3a40fdfe2624b66c06883d054998f43fa7f6f78003dd7bcf740040306d022048008060c01ba54810000d51a834c10a038008060d81c1aa80c001efbb9772002024054928fc43ba3000e8dd13a2,
  0x809015febb132a678f3bb20721fa059f23ee7a043bb408eecc8b82b34c7702182d4767b843117000c597c1a322e5381d25b22e0020284908e928238008070120282a050d058b03409211d1da4a10c21d2040b000690d183a62c0020183406af1dc6a5419ec5867800807012028520a8165ca1bc37a158141e876823847b973d60adfe1a635010dcab4272c1c8e4c0a00100de3bde06a1f4f702d38a6c839bb2392ecdfe000808230481e47f6002024051281f9ef0cf0740ec1f9b645a0a4be22f686218f81ef05ae3cddb8e050744eb06819e000360710c0728be000807012028cf11c21cf41f83e20a8143f9716218411a4078e2522b8a07210da1b420dc728e49c70c833c004033d6791c9bfb3d07c9da38f110e3867b91724740df82f0567442d05d38ee1829860052780dd3b776c33c004037f445c14a6319e5f132a6b764ed9d9bb73b671c298cf00100e02bb80540a1fcbb5348e45fe392684929fd83e,
  0x47c21c44a0a4108e03f1160000f01e84e35a6c00991600031ce680a0d46c82121d41e14882000806164a8c091845492730406633c0040380ae01808300a666d941cd5f0e1c3c833004cd04288663831c000580ae1450a0c600100e028c62a030063c09700411ff3fd7f0fcdf5be57bef19d8b90718ed5cf3883ceee1d0bfb19e0c41983832a9501a8c000100e02405814d044987e19e8802b14f0aa45c191e94c065c1e25561a4586780033c980f5a406200e530000806e25201f308ee4cd422805f030d3916078e4533260724580ec260001012028874807bc4224000100c1c83b07c6a11422d05e188361e3740e7cd8808052e20e7386712e284438b3dee24004038090152a19e6020a606c0e05ac08d39bb2f8111db03a45ad09dbb033d2174473253d200202bfe7f07b4f59e71222212040e0000ec1f22d60618a0680080823843b10620000d39ac079030000283d80acd41a66080e41e02d35867800403,
  0x88955329b2308354bf00a02e94d1f24507c21c44b024701e54188210a8353007e4084100040435a940498943d21a90ea110a47a40040480aa0c431e907c0f5302414aa21dc3a080a41f90ea372ba209c222221a1e82d314014030ef1e90008410795d70e000078106429800040537094c080131aacd12a87a09cc0cf48008090158e38235a14940a111121a9419ad00100e0240510a2081923d62621c071174140f81e8104a2c84c21ad001012029160781092aa653646106a97e01494d1f03e112c099987922c0020240522c24d9986a43a8442911600101202856638e082920f0d4ccc4488d47a458004038090157c3280664100a1ba398458d90424a06b4e700c0266e01f03d35c944c210d642c7442904001012028740b883d0806a07a1393498022e24c4a290500588a834e6b061cd68008085b4ba3594e8644a800048492c411170010120280a02e459289841aa94c1f1ae6041102107a4ca738bf013,
  0xbe12694e4820002a8592a2750048025e866ca69068126a40040380901588b8010e2242c0510ae3601919f008408d54064ac0c4bc94f49cbd0808d800100e028d80710182380900441c021c437a978cf9060a853d32a1e25a1941f03d37e874d581c4167f18d01e0886a4133182f09a8b02220be7a43f27d4f82086c000522a2c411e90008b93495e25a00201c0480a318189aa012008838046026f52f19f20c150a78c43d20e4d582d05cc6821a1d0bc700132410746bdc53556b0e20c50d825a9253883d1b00020212a2469c13998a714002023556b0645c400025448cc5a7070e001312612ce59c004056309acbc2410010150f06537e8740e03c416c682226b2f091d8c03e0326acd481e3d200201c05206018029047001602b851388008f48324ac30c8114e4bcbe01c10400100d80838608978a99e900100e024050600d81b99b18c008808cf6025482b0538103208210249a0cc8b0143747a41e042,
  0x880982d17e3768c11102d05c1702f1634167640f10d216c55ac35332042c0012a24662d78a7125842c00405716c252819721607199a0b3ee18c118264828c198a5509a2201eb8645c1882680080a11986a3804c110dda3005a18d99b8b001015a228f114e2ce40600be8897d83c07a0b48b9fc5f6002024050c4d182725133061120826470110ddaff05a18d99b8b000940cb90d48200202405704be98209312853c0190681260882a41466e2c43c10822109281a60387f0fb90d4aa0f51aa341048cc004053508a02d30205a07905c110000f91b2530943492ec1000101202c0f46610843a5034ce2c0e328666218319cc0167383105d45c0f41f251692890aeb8b0006a132a280144b42d30207d03c004050846992801c6667f0432910140b9c538b07c1291b38b0008903305e3bcd243103d45ce2c0006e0ba779c500080acd03022e07a0f9289ac21aa44004056087e51988607a1390122e05c18983233,
  0x49abd01c0008069401c1962049586214f2069397a14d0700020183606e66c880000b01442b9c418a00201c040600c5280325e2978620c529e40d26b7e10e224220580ae7102200080a8802a05937a710023154421ec3d283520d083617608ebe53281634c0f02221f0e6d00bc26a22103007a700fcc7102082088000fa1f31049c000405696698d501601c74c399764e08941d3404d65e0bb00080901443b886aad612498a2ec5d41ea712ec002021732da9cd3818a4e0002028430880f135a1f2f01cda034b0000f81ca693706a13290e62a000a99076081602b2205e20006194f49a85c2c0573889400022042e1510b8000a21491024d0009592f0c31860006124e49a31107800184408a74095f0414610003165cd38b502ea6b400163316d41a5987320001a735830e58c0040480a6b4d325041e2500c06a5065744307e4108340815d000a00aea5107a8d51a0822ba0020240508c1092aa3861a8dd1425d,
  0x420954d925d1aa6101097e4d27552283e35ad39ac11f2ea9d8858008065e00199520c0cc0680920a5da0405629a850068008090157a85229a950620c821687cbb32c39021c4485301aa3c3005f3aa4a816a693f83548ba550780340003d07c888950008090144a1630fc200c812a43a65d2e05e01a07148b4566682c1703d0ce079172922f8034004038080f0210365e8878cc25d25a1681615f2fc0f98124525462da82712584a80040480a1588683d07c661289844821092ea282fc1691f24560421c449901140b4fe28f6662083106651887c0040480a8b9348623003486aa654aa1082719960607086a4249645c469fc21a002021632464ad3a2753224340040480ac244388982087cbb1c80a6bec4a10b4b865c0e1f73f84352883d4688d44110b0010102b23309abec4a21f00100ccd8092ec1590a04429a0cd079780007517a0522ec0010a3040a41100040301001c008442200e0190335e2978a7903,
  0x29e24c61a5e06467885b9134c574f5a406200e48580005ee24d395d00042c961a823442c0003908e900960006208a0f59e40b40bdc99d8724468004056020a606a404be790c3393686e482e9d92160020199732a0c81983c3300e20382c092bd02a85637a7090a85e07000201c050a4145e6916700f3821310450cc0f205a0d622de79eb7a00bcec0490000a8140380b01442ba153841a41c0008060e024bcd1b0109e70526206a0f208b79e7ade802f208154ec9d80ba0e00021e3a2168820005e8bd42a8d800101202c0a6828804987e29e8e1be25e086534d4251234124004038090141b40a6828804987e29e8e1be25e092534d42512340e0004038090141c1041b00c01b03718c6a40680220283c1990b20c00d2a11618832082a140a4e0a07a333a824c3f0800846992e01c66618d98a92016e282e80a39ca44068000a6158e4116001010220532a41592a1d46fc720620c820a1484388922c5741e042,
  0x1201010b3210d0038e59780010120281701442c6381302a038811b8374100bc3834161e443b3450221085800809014498c330693d0503d07c241909780010158187a604cd06190b6668383503e42294c230d54aa42c004050b814999086504a04443200801290da6507c3492990b0010104989563830c0004e07e955298d50700020180d7fcff5fc3f37d6f95efbcd78cee5d8b94720e79d41e7742fec1c030062ee8c815f2166182a85629e30d2f0322f0ea4a99bd384711d53d0052eaccbbcf79c698ca80d001010f21e610e1fcf8997000654328c54500e6071a705a654004056821f8f815d32a002024051262251f99000100e023f87e86f1bf1bf0a821c44bf7440be8f59e47ec19417bf55f269c1c98600100e020283d023847b973d679015b9334c6a1c883c072e55c9384358e58df82d0acc10ed8732f00020240580e67d888871127ad8b82f07c6acaf800807012028520a2ef126b80682eec2a856,
  0x1a8030051af3641084080080a350d71af5f804c351b86660f82411c4ca6c8878d4001010230424aa9946a9841a89a49111c07cc086a0001848390e24f0b81010d91c0010120289311223c61983638e094488d0a41e43d31341cc0c230420260540625548c6c8dc1ba3080f82032142c47085994324d688580069cd608f9754ec42c0040480a42cd90422f048009b030f449008302668128242533008d8400810fa81c408008090157c328248845120520b8128243324a6218c029246c1f8920008081a8e6814374730200680b8ce50b03d4a684cc016222e540b1924001012029b80904801ea55308489812240181a981b330286e8203470d01c0ef9200010143c87a336ccd818140186e8203484702043fa0d244000612f84388383d05c462c09120400d4e0d2791b218480b6924244d3937968240001a934c2404800040480a24c4488f186819c128911a1483d07b47a83908b03026054061b84146e82403d,
  0x708c74c998b2160c8001f438264cc598d0debc99f17b2c60001c91c19632c0040480a0fc1d9b845a9a40f06f0d6438d72650869284708750e540001b20723508e0cb23e47c0040480a24d9d0866861e43d34260c1000a9ba2380020283f1a86e11682a01e5f1a188010cc886a00080a32da10400866e8d7815196002024050d41e57eb432382184002a502c898308779003cba3ca3e84809219331632dbdb56322de85189b6b632c004037964c092000808d65ab9912400020281b1a84708f8406841a83c97244cd0cba086100a04fbb273ec62cc990b4c4d688611f0006e93590a1949888f8008090142183c7d6c75a13840f21dc37b433262144028164421cc580464a04d83174216d65ab991238000659666acbccb890b0010142083f0768b437b270fc201260d400100e0240533631801001202e0067b010a65482b4091900e04083341c8708e0520b8174c1b324362502004c4701f8402921020004090b,
  0x8a494004057d6c180081523e66cdd11c0800e5a12190da350001b20723042083f1a86e9168150d67783d05c45e304004038090148e0c123ec18d787a086d0da108010c1a836a8124a21de4102494f28920c926e4bc9b2bf54ca945f8c1000c88f805c0287249280080a0a80a8133746e02003d684e103506f3ae47c004038090140d8c16841a83c86d686200431f73eca040c09610ef21253ca07a491c210e0e8724810c926e4bc712bf54ca945f8c100100d133061964dc9793657ea99528bf21c00202b616c03dc658008064dc97936570328002db5b8a744c8c9001014200433749ac0a0152147dd832620fc200b396452430400405182535c411f02c540658ca4ca100858c96840c83697207c8a99d1744de625aa27724a0c80026b3743280a92060c5d0650003709a48710b0010148e032506d08430406866e83d01560c0c800403809014350790da0c97ea2a6860f0ba08010c481913244f221cb180f,
  0x7d2f0cb93641ee371f52a45462cc5eacf0f0002018e8260f11522a314e5c8000c94863284b8e81b6a915eaba156324004056c8a4c4b8f7132af44b8001d039d52171000d8d4f293132584000c90d8cbd9287f192001f5b2e0fe3049d1391b63a15c3c453ea90558c9001015b235c6c6264608008090142083f076925349ba3706000a00f4c0041359c60f01cd0da2b078585309ae2141e00040480a5442cb82126250190c102c3242083f0765413598149891c430875020c8004051a81e864b432382188fa835026c03506d790f28921662d03240029d53c3bcb400026ca99528a32cc000fb9f53e003c878008090141c8c923e0f8d822d0781bc35b3e11c928202474d660485a651920020240567421944887790495e51a43604908125b2c610022b424b41a8368c91b459c379663ae9980790f63e324003841c6b0d542c116859c0021a4d6590b180080a0a80a8134e06e83f040524825a10741041a9c237f,
  0x37a708070163246c80c039374c091234308a040400867089e43808764a66000405324c80e10910b8a49448881220004888010c43c488003740500a9923847602e21b45e0f81d8393706d00f1940010140d8163ee6c840039686648004050a41c82a1c26806f40707e3ee624004050820fc1db023746e1a1814020200431f0306002028790f4a0da10860806e80a01539ccdd8183f0766e12600f0fe7dcba80080ac71c10522a66f5df1750f05ec3c87a684c0c200153741e0004052f6a0da1085080a24dd08a02ac78bd80080a1a8391c201c058d9039604d0c42896502a098f3c8794490bc29e5263dc6e0eb132b31532ba5943fc4607d3ee5ec000e41c4a98bc0008090141f83b3709240809011c21d812810f21e8428780f000201c0480a224478c311aa05448790f41e04824907ec0d0e013780811e0bc32e4d907b8dc1d6f115cacd5482fcba8008064c0b8bc42e200201c050f0f990e3037cef01f43c1,
  0xf00001f03b0729a132a2d1a4579c422a2e8588900d20010120288010ca04f808705e051811ba07c101250780000c980b040b20c80040480a5482b0530641e0498942ea60c8e06a506d0843040512d0cdd0877900500aa90794c0c3812466c6982e21b270a787b0dc6eab04a603200100e0292f270dc9618f62700020299b7006f4bc29e5263707b135586698000da1c6b0d6094c2f00020291c0260a80a9b837467c2008010c5e11d9f65026f4cc03e12cf21128cb604f28cf124238000a68522f05e00040480aa25a188707c0e59d21c3644940b19f00100e024051002181f9f6674a044b03307c0f443bc8604891c23ca2485e0871cc0e85e0001022f0678eb8cb0e05e00040380ac0ccc1940b8148a6840122050e61e3204040109b83641211234323811443281504f20443ca2485e0cf1d75b6a783812e134e11610f61feaac8e0001c84d95319e0005e14f2db1b83ac4d2c254ca945f97800101202893,
  0x478d0836a283520f4d695e60a9ede43ca24869c7b2a852e264af0005b8b89550a334e0020206f38604dc307434e5d04395e2bc0020194d35a1bc2f1c11ce4c0ba2c20b83a1c31ad00100e024050906a0e5830008d05a19c110c238439fa6c6d90779c100004cf005c44c5996e2db1ee265612a71f872c003862bc7040040306ac14151ac70cf202e3ca3b6490d6adc5c4aa8519ad0003d877aa835a00201c04356a1c739392602395f9ac001015b23651ec6ac0040480a8b92506f11c21d439a900100c978dc5b86a00040380a1bc3b0740bc0cc1f02f70aa3ced88010c059fd15e5b83bc6e2a71f8b096289a2bc00201c050680d4028024f666c378742e8d71b212e13226953ac21f869c004031ce4e49813a564b085497400100c9793726c599560e7144b04af00080a0e41da280d61b51734207c100d21a302a4700040480ac04299520acbe0de85268224c690780f21e9a11ce080054dd0780010143c343,
  0x40c82417825376101a106e35084d60a105842284b3646422bc1eb62476208d40001f8a9d528ab4260020240516c2f1b5b6410e840000fc1e0a9d078001be37171209001014151a4350825c308a12cd907b2c15a43f05f0b45606a0000743c076d03ac11f83c153a090003c8d6a07000704ef8407061b8f331f08a0f5131a40ba04ce1a060010141538334ac80d408a6c8a247b079582b0c5f0bf168ac0f300080a930dd07e04c7dcef8008070149c93034e8a0e58400866e91301404c1d0fbb400fc72c000e80ba1d0e19cd39604cd203d63ec84179cb0006b5608a814aac8e6800382258ba01437472c002261d0704e587e3ee6b561ac11682f85fab01d0002024054981149d31f580af8d688e578b045a1cb000218401f0382000178141ce6e96084535ac844b2c270c3a0740001fa3d9599ad0010120285a0dcd0948040276238dd3715340507309964caec3f1a7001015a189610a200f802f0286ec20840,
  0x80a050179ba080d08369e65826a0452816c8208578f66c4c843383d43c691108000de1ac38a2028c050179ba08287d909dd08a058d721f001014ef840082d090f9f763e7743f0452d0898a306728c00160aa85862d11000080a5185136e54e3bca3000054e18d588a43e00201c052484c1e53c85022090ea2d34e0fc9c9cb0d0878e69a407ac84179df63e1010e800026054f021e0010120286f0d6a1c470e73be1009d24a272afd5f2b81501f8559f7560ac47ea1d00101473814374afc2013949439c0040480a218e0896506a041286d10ef21e51244127995fac15842d90b00042683c339c93cc00160ac24206a00040529c5783022d07e6a0d3a093cc0bc129bb080d083720642683c339db2bc002022c1420b08451ab50ee104714457e8180040480a705031df080d08370673cc7dc3f28d11c21d439e600100e021242724c0d3bca790a1c472bf1ce2a0529c1568af85f87e5867dc7e9a70010142f1cb,
  0x1e6518000f81f4a6d5b134206002019392604e9592bf150204001d03a41943c00080701202bfe7fafe1f9be571879dc6bfb02a24c4488f632800160150010141931902a1f80a8000580acf60320010120283236e2181f8153ca8084108771e9f53fb8e0be6f00a80080ac88fc85471ee38df9d20ca0c80040505a0b98d1b436010c0a800807015f580678a0148188178e0c018815002e002b8586020140040480a315c003200841c3c0550b2d044989428c14caf152412a25a18870720ec691a46fa054dd0406841b50caf724a0580a80080a858401c110c7d80a281506f2036bca248825111e6582824004050f21e9a10403740500a9cf2bc0020291c7025790b34343a8250fa2d07e8d5199df080d0836a20444518e285d28c00201c0507e051f58023366e81891c080885a10960da798d4235001015109df4561018fb424441b560ac31682f85fab04660001e8453488783a06844c8ac000f61fab8911000,
  0x3cef1dfd9973d022c191ec05a7b83ebde3e41e1e43c90ea0020240502a0240190620a8258c8931284798d1c10808c135929378150a70750446dd0583f10e8099182e0fcc192616407c96c3a80080a7dce007e0be1d43b24c6308b90a03b07cc192d9150ea002024050c818cdf3260a85383f24c6300ed8302e22a8092d88707c91c94800809014168200388590131b10e0e41d9b4466904a9abf582e205b11e2524ad7491e0003e91e8f80e4a6c399355008fc3f2410001e114065466bf47d23d1f0a6c3206326a8fd1f07e07c9f94021c0be8cc004055808347a23f0010151724a0d850156a3e00040d1823d0010155fac116a2d84fac21142211120d546ab8a70ad5bcb748aa330001883228e4440020240510c200fcb2261c21c2a07842cafd6089f16cb304527d4fe17d0b00042c0899385f4fc18d1810342c000dbb2507e0f81e8600be18983a8060c09c31b00206858004031ba3789729b412001612bf,
  0x3f27ec390871108f4df25100101202a0d404c6c438884826f92880080a1d52831a0808c03206360c73c1fa2e36e17c113360ea0020240505a08119b1b100218fc88749618d1823d0746f98308a110889280002529e9258000720ecda2330010141700b0eac682026b3726898c1810720f932a2825a1d40040480a0703a88010c7e4fd8871106f91e8640c6a1094875000b095fac116c6f8002804fc17c948008090141031b404c641c83b10e8cc3a8008090148f0750aa15c2cb8005007c0d008052ff9fe9e77f665cf408b11c0c8e81d20cc1ad4801a001012028530ac161c002803e068040297fcff5f29e737871dfd9970a4168f408b11c0c8f61d005a198f71d6520a0c3e87010c7c99a88823c00201c0480a1d5c00070520680f8287fcff5f2bc671879de3b8d7f665cf408b11c0c8f602d3dc1f5ef1f271ee38e81d20cca41a117c080759180680ea0020185118c0c43a8070520680f8287fcff5f2bc6,
  0x7a6c1c31a10981742e0486006840040480a7790520110e9440040480a24c3f37c0a4784ea062792f20fc8864040b4173333bc768331de0000240400320c4148b40929a8502a8593a84480040306cf7c8090620b0203a8008070120281a7be0080090100641882b804a81442c0570628258c8931281d43e1fc634218201aa4609ac892334981f8c09b90e61c94001a000748dc8650868903706c50088c3b03f44c6e4001b44ca0fc969b9000cd99b8762560001700b4ba6e4d11810760f9c426836e4ac891202240020240503a0290120b10e6a8004038090144a07c0ae1601681c040f7cd525c4120d01a8544a271c058654667458d87b0d82012f07c00101202a7e4f421c422024bc002029fb41a2192e8000f0970004050ea1512b31a3f8100432300c818c399cf5000b80587e41a1d40040480a0b4102510168cd8d88010c9e8fc87210e8f55fac137c2d45b09f11022951a224ac002024054a22004327a,
  0x1102053f06e4509a87d0de37c2040026a6bcac89a26a0006d0890544607381d076360a002287b3b0c08328394526d0004043689c4e80690ca9ed4022810e22033839460c081d3030e29a0df0fa1e0ac1578b7368002024054bc8c01d1a46061883b22e4fea001f3026361b8430963f221d341be1f43c1582af16e9c40040380901519878636c092f14f10c5f11830e3f28b81d0871106d1c324b1021d8372684c46f9ed8fa7b4f65ec1cc29c9a9af2b22686d000137282b6d579344d4002018de25ca6daf29c16a9a0003dc37c3e9592af282988004056027f18d0860807b9181124be0b805b1b3460e41f2284ca4b52f80080a978dc80a6360e41da284ca6909683e4be000dca333720003186439cc0d4003f0be8b92f000808604c126b3dc00039872500448004038080681807518c449ff3fd7f0fcdf2bc63cef1dfd9a10580c8f408f034002022510500a4f408e11e7ac169ee0fadf1869f261611827088,
  0x54c9e40040480a0b40e1bd4ba9a8e10870d219514039636c0840060368c9d928234ee002024050fc9d99331a3827dc201ee46018d3a3233a021c0c9f534608cdc81e6360e41f2654504b4dc8008090141681c3849a8348654e821c442284600e420302494181341be1f49d45bab05685053b00055eac8a0a750010120290110297cfe31a10c1018c24c0160ed199a40140f93524710e2040040480a0b40e25d4d402c439b4100c6c1d9a407c91d250404be000599b42246d0000b34e8978e81b40010151803a080c0cd224a0ec0f93fa80636c084b06e0e29a0df0fa1e8abd5b0b31660020207e4be0b40e1b44d402c438881024482a1cc102002028814e8740ec0634fc92c36086450c6c1c88100019c342804e8000320636909c40008139878c9494f0c01b8e81d20d29a0df0fa1e0ac1578b710200202a023f2219350008090157f9e3398180a722e1022198da0207221d1427e0dc2040040480a7e587087,
  0x344e6c770ec5384b95fb9c022001b3b661fc6e400140276d99530bf3440020240528ac0c1fa4945c2404385f65a718319600001d8321c028a002024050720ec622654b2688d211505c96d0117e11091862000807012028940fc2181827464c7dc3182664668c438c4416c6c120f345010d120604fa9f04110a0001b82023144810c1e2656924b43a03f6063cc0003907c9951412d188002024056300984c34410a9301c83b4509949683e4b26908a82e4b6808bf08a48c2600040480a219260390768a13286525a7081f09834821c172021300020240563224c4a08137a150a71b94ee7f18d1c1080c611824c0720ed140653840644c08e10e8090002e03c690db83e1020020240541691c1f2593484288a8244b096d350c81885f931a441142084c1c60e817c799402983a9b3960130001ba36d1e63cc001402984ed700ea00100e028630dc9e4e01460be3789812e536a654b09828a3a96b098000500a613b,
  0x1f84f4001c01f650499b6c52e3f48500054eaa07e8fb00100c6f0df25cb5169a9716c378002ba5702d8a0aa81bc00201939260db15f8fc13a0020240513024c4488f6882344a8c440453c1710a460105818760c48b858865450298548ec15a2b86f09d1f6b716013a1300013a93415aa70568000fe248f89f21d83b93ab5f2683b0001a21fc3ed66a752742a40040514c90c9f13d4ea2b86f0fb5a2af4548a60006887f0fb59ab513a8a614c00201ab959c4c0d10008084459d9c25164f876090564ad85a939162b40588006cc3f86fab9222002024050c8581a230304c1041f83b62c9251726936a240438600be600889f96929b04103c4c2cf0ad90a000a1543065188002024053f8c6820230130429a20851043118d82e2c00441fa4945c240438600bea28318644bccdc3f898000c0c3b064022a15918650fe8a12184302200201c0480a2204381100c7f0dea4341692421b98450e64329bf3d2181cd1b9,
  0x398170da8003a271c2d246001011ff1eb38221cf68553b27302e1ed001014e3a890b47b4001c2378154da800806f09e09f03de0bdc788871c505c939135e6b81d94f00100c1a9d137e1803085d45ce181f94100100c1883332c3e8004030ae3182c0517da708de8317dc19434bd00a8f09140ae0722612e3827e01f9f79ef3e22084c0004fed103f0ae0002604589532e7941709800100c4c02932e209e7bce35c0b4f69f00fe260004038090144c3df7e8e00178570a2c6cd71c210afd5fb9f97ec21cf209800100e02b1a3f8101e09a37802600040380901483008006e002b8c60b01441888100441cde85429c2601681c04a708328694500e4d71bb604c6c2183a0c08b8570931282012ea76102002024056882584a88568c8ecfd9f910e2748514f0c83e8570fc1be230df0ae000db1711372822ed662b01f43e8000fd6d83c8a0b256d41f47e800194b705d93d15a2b8570001342ec5e29c1760016a2cc,
  0x30e588004055ea536040386061742e2924fc0018637c080536041510708c18185c4b0002024051129951406d25a1983721407a0f81fb3429a0b816c081e65f9902451143cc00405688e0883a7d666960fe08210a6d4338665248a0211d7486229962020aa0b90a3030ba6d40001c05a664212654509ec9685507c8518105a4fa002024056587544386c51e9ec002630aa7617a85a4c6000df9d10b498c004053f8ccc4108536a19c3322808475d218880fecb1860550808c12c0008081041fa3045845c2a8590d623843a863ae002020901249092183f37600202b3b0849951406e25a0f9c29b927edc1b90fe36a00201c0480a205ff3fd7f0fcdf2bdf79af19d8b90718efcf38fa71afec4c380053028cbb41116e4c3f14f32c6641e237470208201f03de0b4439bb6160f8408008067b58b391780e48a79d73a07683114f0006d4a794f001014d783f0768b4d717c05ad0ce09ed000ff8da9ed05e9182a9d9,
  0x65017879bfa01678cfd8670c8221a404a0808a1329a325a0f879800808108232284cad14bf12d1148e81f0f3001015999fc0c6219180400cc3543705d450c191280b398cc4a70600fc8b91c04807a93cb295c1ac5a4b734a4de4846b000698d49a88d61ac00202b04524cd03f02e4706958303d0c48b86a80080a108232384501f82d2920cc0020240532c08c49889688e099609511a41c2aa024fabd41714d8100e1818640c41751822e51e1001e83e120675a48263981799e1b927c4fdb82b51fc08c0040480a6d44a0230380b4cca6a08411843a284c61994806b0d8bd58114d07d0212aa531aa08c00405382ccc118550c6bd51814d081021860c80fc43598a7e07a09cce823001012029c83a8cb0838871e682c211992460b811b340c08b81e83e64208c002580fc9f8c39510ce951c414d2465c0b112300101546a920c061c0040307e1381a214424854379700008983a21507a849349622405c137272,
  0xb89b13e1da3b9512c11ba0b8004036bad9c9709c1feb05570f905c001782ef2d60a400024044e10f9076110e180e0008060684083018c071de8030340020181c7fcff5fc3f37bef18f39991f4f1c14bfb084118168520b28500e00080614c2b15222c0c1d61993780a5d694d32f021d795175c764e605c05200201c047f0eb0cca2875a0b814997116ebdd726305a7ac4708748a7e04102d00100e020957f0fb4499de0fc0c91bb7c3320b82d0494d4755f73ef7e00b80040380afe1f6bfb688e08468320460b8ccaf54f61242d3f07dccd1f78853f22540040505c0b4cb9fc1040b80008d12a65cf282e11a002024050d61b42aa9065821c1180020c0208b01c0a41650a01c00100e024050380cc7d10100502199038126250d200b05c974d187e0801311c01c0010120282320200a041d46645441c0c81262510a0d60380b5350871e61742d30645002c2125d35c1f82504846c070004053b0cd181086,
  0x4383206e8823f27ec4388a6906f83d8ff1e8dbc640008064bc970dd528374004035ec714180220506dce18624380f5a3b490f6400004030720ec181b203a07cdb9c307c1890e0fe00101526040074c68108c80f63cce2b47044114e1a250e2320000760e687112b481143cc7c0ff3444d89f2a21e6002018ee26c4f86b2955804b879800807010d10d614028497ab8582239000f9536ab84e0ee000a555209c1ac001120456921d839a1c1023e07fb6f55a2b064000808254470874000b84093610200202a4a1942549f2a21bab055f8b512a001b388b1baae1608b512a00151a9413822c004036ce3fc1712f142b047ca9b56c4d0408008060b9608dd25ca50170001f2a89518b905c002024050fc4499123010c2081d040634080d9039636071921f10d221d93a70044070000183b61940e2254481d83da80038002020450386e0e186c0c4870171f210e220653860924f876aa237c3740e0006d0d9c80049
]

private def stream0_1 : List Nat := [
  0xa824c4a01c102200430964f4448fe37d3f21ed180201ba21c1d040364928df0391f04f8919371421951214426c070001c73921887a2b256ea88508a1000ab54c0be268ad8a20006b6a889a13e000ca4059213b61951293655ca6070923000d6db08e124200201c05190f80d93e1072c6c770810181001d07620cc688003d08a8edfd082030190329214481ecbe2806e6f88a23e35344b9f208100100c7c0ff1daae54c12e242001b9b6d288434001c739219032000692d1c3d906001012029b749408847087400400002246920f0798000406a86400080a3b98d8400740280631a70c870d91ca114194fc8811041ec360c810200202a4c4601f8890ee001011c32251140f021b470e68c07987f4f8239000221907807c0ff1e868951136190000170ee26c320004054480f021b496341cd1803a70c228fc8821023e07faad56e4f8408003780707f0c81002199101c00101202b1b4981001d31a2001d834873,
  0xf63e09f0950ece1071b5f268add5b0be16a0004ab860ca02ced89500101440b1b102002024050c4200430962249e91807b0741011e31a1ba0805aac15846f85e08e10eb2d000e30c40007c13e0d21d8e28e36be4d15bab617c2d40009570c1a4329c53b609c348002888949b09500101202862634101180ee0e41cc7f336044039059bf11c21c32a870c4002024050406c81cb1b1dc0401d04036e70c40a3b4381d83107120c7154504501c21dfd27004e1f90406200100e023c007a374830760d21cd1288112ab045088e10e8007182e1020007c0951fe4d94c1442681ed6027a0fc254002bf5822d85a89f54628400404782209e1bc412a0b84088e10e800408001f03fd512a35862e44a80012aafd6087b16ca9040800808071ff3fd7f0fcdefbc6762f50f39c37f6f5c4089311223cffa000580700040380ae30191b8608e35ea8547ac6f0f21eb71c209c79f83f2ed1fe0281020020240500e02582319,
  0x656a1c0b85e37e4300010c3b605cdf85e38a46c4b1be1f883c782b01504300040504cd0c301e040e8809c9cd236002018670086f0dfbcc02e06ce985f0e870d133ce08ac84400964f8e19e790c7a2430004031b84c06faa91be001e91461f8a9556139218000de9bc0aa3f8000590a86f47c8007be0040080080607c140077fcff5f9be57bef19d8b940647a2051b272ec11ca8530ace58e38b9001012028510ae16180b81038ef4023be20401c82b04632150498940c42e447087102c68200b64600e4891b21006a84a80080a081001b20440381c9b716c0fc200814388ec3b086636418060457f4204000811ba200430962249e87c87b578254998766be204000f91c64f87c80070c48471ac11f02544a80080a2e505b1a03a100d90b60722e4004050406c81c8b60742e42021c4b48ec3b0866364188d80c08afe93090c1720005a8dd172000772301004485b00080a0e82024a07a2044008612c4493d1be,
  0xfc1fcd92490860fd21921000e0c3507937e6480b01b7046c98f8720ee11c1ca314481143b80080ac709987e1004d0203420f61c94913600101202a48498d001f83e0909650e2444ca590bf25b268000fb1f401e4cc00405218ef541b42104214201ba030484e10393649941090b3fc0f84521a37c1a09d9c034c48c00405236931a187e0f481124a6007e0f50e1210009c0892600208698a03c236002028790d41c8e10170306c8f1839074d0cdf0962180020192e2603694986e0003b47faad54c29c1d00080a3e47f3410a6e0580b040aa091ff3fd7f0fccf39c337e1f835a743b60900040480a37c861c107423843a892361803722e386e0c1f8403be6e81f02634880c12024000cad438160bc6fc8d80080a0e8ef8394501b435a900740020283a080e0d2506d450121a18602427140d91b37e19c1d00080a178df81b3eec7c3f04551a8983a1210010120282f04a6e81d0406841b4d4a2809043047087,
  0xa6d094184010c6e89a26b0de8b54803f10ec8d4487e0f49318303e22a96c4200080a7014026b01e0a83f1b8498d001f83e60c96cb21340001a8369d03a405891800809015808530ac5483712311c21d91a8126e2103f2890f21e9a10402689301d8394388a81f06c45a2100031c3fe2080b1fd26e00202b404981cc1d9c06060a89a00080a48da093426cc983b87e10010123a4c6800fc1f21c0e8718d3139276afc918000d41e4c91d026c0020240526c100dd0183a01a94188626e4cc3f2484984d01f83e304870b1a5b2680020188226e0d1de9d409401cd91ba0427f8451be1e8531602c35721f85789e4e8a849b80080a9303f2744e086930010078c509b80080ad092506a0f20fccc1d01428701d03e6044d8004052a64d8918770805394193710a48c004050d41e43918945e8692483e29c00202b26520a0c411210720ed329b22160581f1c24348703407138ca28d308a2766f89b80080a48526016,
  0x8a1f9131870ce59400405054c80453641de3d953ac15862fc7780080a0bcd70456425701508270c228f787e2c4d91078f65825700016412c704df0251f876c2e06770c84c1513915074d5a05f2c800202963686174b29640540980db203b622833b2a1047bc3f1626c83d960ac317c2d05fab02c8000e98f10bc115131650010141282f3b619d130456420a80db862b8228411ef0fc58909b645823d8b200037477c12963000c7d9082f1e20020240538e0585008e10ea049a0861047f9951f104219c3f1df274b01b48f114000202b646c63bc9a000140258e09be1e03f107ab015028000405686174501ba3be094500002681f8b116813eaf95f8b7552a9c778a00002804fac313e0015c2bf57c2b0560002724e95f1620007f99088a054e18ae00080a4559d1ef3e00f44502f642e1815134000208f89f3114079c3314054115909150001582ab0120400202405048ef4021021081642a951608d0491952,
  0xa807b033701701f21a25c00202405498d0c3f1ee0f4168e90162169c0dc08707e7c98182a2160000f26035c0f021a1c4ca0fc8590b00100e0240526c1a83c9d00360580c1b23740e51234360411440086074c74f933a12c21cdf12e25eb140d8008090157c13a684a0c200862b80e46903e3647b8dc34048e0782e08739c80c15164001015263430fc1e82d1ce3a40a80b1f70426b99083c2b800201c0480a1e4351363a006c0b018364730dd0390b8c091234339c0e82288010cc74f909610e32cdf12f27400182381602455de80422a00201c051f8101a10a00da37dff3fd7f0ffcf39db80100a00915001012029ba04a704b18394501b43585a520a24438fc00101202b420da6a51403f0902807e08e10ecad438162681782f939654208f7a3b1001f81e9631e24e8d6ac0576b045a0a00005900b11512c704df0f041e3f0542b01f800202963686174ae1650543bdc31621141f8f791522a000789f7,
  0x7d0931f4892376fa8219b302c5a10213b28c2480040412001dff3fd7e6fecf51070010120288412622447b411a4150290f9204a04021371080000f8284003480040480a2e4810840a4d048a9520a642c021072a05441d8391a4218401c13dece81288707c6e9250401080020240505ed08201ba26c9ac439135123483d05a4323480040480a1b435079454a24e385c10e059491d10fc0bc0f1f505e00202950684a0c200862c6540004050da1a83c9c7686058e09d10425400040325cbe0691077fcff5fc3b53ce730dd3b876eed88380080a0483cb425061004316325c001de80400800202b436042184001205e7c00900080901485923684a0c2008625c0ec1c93610ea243d05a45442c004055204d835a1a4541709b00080a931a187e3dc1e82d1d202c541153060860a8d71f70424b80040480a06cb23425061004310b0764b8251653640f89b1b810e0790190b0008690e05c2ca002028d207c7b923936,
  0xfcf55ebbc83def59381130004146124e18400075bdf20241467c08088548758008090144988911e80416009400fe0858001d63dd821d40ac3ac000090643dc0040480a54c290590a8839be2f60ac458a932c77a010439058103ad0501001e754ce0790780f5419171d600202b881001f87583e3340400781d668670d90790f40f02704a666845a408c2da5ddfd12031049d370eb001012028920f25cd9988c0406fcd916d0849ccc88eb07a0fc4a9b01d6000cd27224c3ac004054c06710402712a00202b85524040399b86920f44900080a060073313801cc4600080701202830062255c000110825048107492d048103f0a81487c859388ef40206e6381c84488f5024dc4200080a1c81c83e364ce90e0161041e8e12040d407807a903ac1c03900080a24842896506ce98f0720d41e5411bf448230653601ee3ad5d07200100e02801704925a18521f21e43d3bd7ccd0941a90438c0df38401041b01e82a,
  0x7e6f95d89e83ce669da08e11e0fc1e9e41ee33c3f07f418209bea3c0a814c201dc340ecdd90050009c1840cf00100e024057003084a09020a3accd902004404ea32c41433c29054112c05071c82a40cc082543aa6103ca555060f01e917184000758091d6002020907fcff5f9bfb3d441400403809015992014141482c854112f4c0e822428838829162a4158198104a86c8ea9010841e4ce28307a45c75800807012028c2204441963df004404438893a833ca98520a8c05071c82a40cd2a0381d68298e0101147558f0790f402da41ba080308004051d66e0081d50f21e941b0310c02d069ba0fc1011b0eb0010120283d07c3ac211b24ca028bf1d548a1e43d08a520cfc360eb0010150886a520ccd418861d6039fd1ae0183ac003846421c0063031d60020190b1ee3ac198c2226158299d40a4165070c2000f7c808c219e3080040380abd82914d3a8cc867bc9184ff9febf87e6f95e33d43ce668f13c7,
  0x4981f9931330302088d8620001a83cb023306fc5083a3241880040480a3f8292f86824e941b4210c100ae04a07c6c8dc22d03c05827887406a241507a39c13c0040380a13c1a2476021f82c0823ec0a8e707a0e0a2444051298dc9ba8f609e002019f1110144a613b0ae4bc6e29e0b000161ab915e2794f057001015b89be1b814400404748e95d33a75dabb8c5045000c118085906a0020202820e07c038b93d023c0e0000a215c2c0c570201c0e3e5034002024057001442b858602e040e3bd008ef98cb041262502a06201a0d4db83f4381d80d08e10e2058d04016c86c1c9123642006400d0010140801d3640e45b31b0802191d835001015059b80406c8240b60808ec4108520cc6c2280c3600380c1dd4101943f27c6781b00d0008090140d0dd16c0342008e10ec684080d0000e41f1b236e0740d00080a2d82031a0402d4068008070106000d0680d40281a1083186100133641c1401f00e671ff3fd,
  0x434a243988a380c781501b001012028860c406da10403748683b83b4385943d0740dca25401c010e1f8d32472724ed5f81b00101202a4c6861f83d21c07e6e11680f0d87d8f91f73a4228438180a27409d8f00d05a153aa81441dc0040480a1483106e0726c81d8164387083d06a512d0843840520868381123801f8d32472724ed5f862000a4d4f1351ecaac3280080a0f03b249704c701f0520ca1b81e0008090144708726ea043b00080a1612484007a6e832a8329c430328001042149091b4c0060fa865001015a10772181600040480a0f01c83e3646e00b01e01e1940da836842182020310e91c3f0582662081e000809014290f938470035068506d0843040406d004387e0b04cc4106500101202862036a0da1086080d0d2607a0fc0f0439f205403d819b807e0f0004055204cc360823a4059382600200f18a03c001012028520dc18843b230fc201263430801e5a106200101431283684218201ba,
  0x10e1710ca890b40940040480a4b97c03b0720f91681b0f207843a4a0806e92382604a1f8fb81b00101544a8110c0780040480ad094184010c6e81302566c7dc3807e45491c2d08751206c0040480a0d42981b0b248da0b42506218200080b00ec251b202c7401501e10ea243d05a4540200040509e1f9a00683800a81e17860c4ec3d06505400202405498d0c3f07a09e168e90160b023843a873e41bc1522d60c0fc2c00080a9c0079335207c8fb88a0de1449d8f02d0aa1538a20b000202405646a004386f52013c0040480a3f80403b0946c80f0875121e82d22a01000202b045201bc35a2a0f417144a1a6802201f0513704ec0f1686704e00f000809015263430fc1e82d1c7010238439f250e0a837b0645a0fc0400080a0214806f09e7d8f91f71141449d8f02d0aa1538a20100001503c39e4ec78168550a9c5104f001015b9b711ec0f00040509e0f19d01b704c703b05210a9243703f0b08702007a,
  0x20a7b085816000c10ea05604200201c0480a1482a05941cdf17b05622ccb1de80477c21c44bc002c8280e8220206c8ce1d50840f43d917506058004041281f84002102c1e40b0008070141a33302ca0c460200f4f04d901a7861087c0213340fc1e8487f42541080080701418036044040e020e41a1cc7a2a225ef101080080701450b71262068004051240f99a19a02005800403809015c00013360a08381f00e070f419c7fcff5f9be50661304708f3ce668679a03c83dc3f07d090831a18826741503028f01a00201c0480a0c01880d0020680e10202c085a0894010ff9febf87cae78dd1e7048101cfba122ad09d005339872436808001012028520a81647c9c477a0100406e12824124b1c07e1c8108008090144988911ea20290541f2a040213702c002028080080902934122a14c0d9500760e41286a0f20bc369c138e0840b1d101000202405684a0c2008637458c1302566c7dc3787e45aa41a003e,
  0x807015998ff6e24c5608af1782e8a3aae0bcd1da48500720000b8210ac154813814280248583606c0020240512841599009012002028f76640d941863460a082004c0fc8e01b000807014428820628702084e05e86c640633b8ccc2d0346683fdb8931290b04578ba55c1a1a3b490a00d80040380adc898ac35722bc1a00080a1702ea305241002607e4700c40003f09c670cd02205e000e41d4008084000590a48380b800807012028167be008108540a4165072140ac0a88b32c77c21c44bc0520a0d99bc178609812094106c710508a10a040161d50841e8361b20563200b93040a02ca31ba276105a40160009092183f05800202824414c700808a3aa1e83601a05629c9daa36904f0120008062181207a0d80681593014e4ec5288b672b003f024000a754f2931320ac0006a0f2844ea8420146c815000806f10978260010159a00c014040d91b807e0f42409269222038386048000880160420b00482b,
  0x4c8b84a18220010101104e08ccf5c300c610c28070183e46c44386c0b40c0c2a614d856c0c000808608bc85a0b400201c0537cdc49886c0005249d9431dab7d7095a0b4000048227be031c303f0b416c081855fc6d82fb840d83807f8e458a0880040380818807818624238438652625215eaba1541b0004056e24ec7a2c91c63696d2d9228194004050b0dc42b1402763d0bd1595b2b186c862001010180382aa55133a643001091a05b0010120285b0127e4fd0875208d02f8420b0e11b88521fe5e8c28560b40020193127e5215d058001015b8940276b81718d00ac00202030232998bf0520005e8c2ae35c8b806884f001010bf179304b84250008060c12a26b2aa0c000404338c201100e3e67c4438220010159a0390c68c1490400981f91c04800100e028396e44c5618af1782e8a3aae0bcd1da4850072000430820760c41d8000b4180ee1e203a07400405068cd01c863460a482004c0fc8e01d800,
  0x304089353bd0be464071f10e450cd882770c0fc2d82700101202877590b116497e1b22696c2ba15e1c80040480a800f908e2fca402fb8409ce18059b1286b98582c61c23655d05f0010148c8760e6b11648990ca0020240510e5e548022748d39d298b326e99bd1914da9e1d396a1ae55d7602200100e02b746e22f098ac10b4002029491f04ec7f85a3f2ef4080723c2614be85f0f2195c300c3e44643b0272866c40600009c0fd829b62321d839865588264328005ca984a0079001012028303041c8669594ce0fdc300c3e4464139b12861dc3b2c8592b10bf91d134b9c3900080836871ad05b05f83b80080701202873590b24bf1316f2ddcc787600036871ada0e6000113a4070d39c318d018440f911904e954d8846286891a62e12b41c800403808168be9852f4b80559404c2608252e11a6b88988af57816800404060608bc8227480e1a73a570c64cc5ba6018de9bdb0832242536ba70b4000aa954,
  0x1ee030003df004008004050aa40804a142163dc0eb320760302e03146020020232018002024050902584023208014118063666168101492763e0ee0180181c8c285b2fa9a9de8650e66083b0b4156b5c060008090143b08e2fca41bbae12de560c62eb0ec002020302306081126a77a00c3287216850c55aad3621dc7a2646f0568b63760e4000ad9595be1dc004040ec5f8392e617c1c8002d059080071876001010bf2e66ee2c0c618f5d01c80040380a36898ac90ca001bcb7731e09c0040403009cc285b4d41d9de8733041c85a143156ab4329b10d07c98280b09ce180c0008081c9001f22fc36570b7719c63d73b791381c8002c758cb104f076000464071f10e41c80026c2aae91a6a4e198948210463664209434f0e60020217a0b66082f8b42862ad56ae02b6568ab2570b60020184a5c234d7113157aaf05e05f00101136155748115a68cc314645290796f41085a1815d48e4c705b00101018118,
  0x1c7700500310c209c28603c20a06d8e557eb044708750e1781b14a4c0c84d20192e07682e803000ab1598af06c00201c050404c8d42c1114529b226015e691b103f0ce8b014000552a9c5514254a89c338200004ec1880c44e19c07000807015f61fc7dc0a03385e44e10c189ae0060386dbf2708b05f894a040fbc01800807010018871146f89893255200c0014927650d538310010140b053030018018db5820805114a5962f161096668980301e20500020281f7d60184b3340c2180f10e54c0acca3820001011611be1482f0472b350e1bc0f80080a00c32b645822f0a3ac212ca25300610c0788018002760300c0008070104388a790f289200c37c4c4992a902c000a4aa754a2ac06000807010040c601a0300091005e01c0f82820eff9febf37caec4ce1e83ce6681e88f11ced0678323c81f83fa0c1048f1be8400a6150d01dc764ecc03800807012028160660d829854702031961d411200888009,
  0x37ca044384b00100e0240573a019f60207dc36df92c17e2fbc0f89606e51c1f8e53c482c3788e50e14c0040480ab555988e0dea1c1f800642064d70424308a4338743b40dc0040306e08154aa70d42a952828001014018133b8028141241b6f281ebc85821205c14a4702003f040512834a5860016051909e166603c0c9a407e104b822c0ba19ced0030010120281f12ca24301e11caafc1b08e0bca1c240001502941eab017e1011c2322942196183d0002d055840464218412b907a00201c0507a10ccd9325822e0a52381001f82033441a52c3000b028c84f0b3301e691878411040a014000806a9d548aa2844c552ac10bc51d1484300100e0283b6660f4990bf16e1011c2322942196183d0002003f2c008000153aa90402a8a104c54a8a42f03d00100c7801454e6e8990bf16e1311c0800fcb001d80080a1ac36b833c2050099ba082130d22380201f84020d02600202405096141991ba0160519986d,
  0x4382004304e46e2280500b13628c5fac501e001532aa1c4521b080b000aa5529481c4d8405000806140198060da05806028264afd6094a1e4c74030005f0c080800600100e0240506ae05808330b2cc84989400612c099dc0140189901f5822e0a52381001f82020d29602c0a3216660641b9ae082108d222901e1bcf08030002fc5b8404708c8a508658607c0040507610c923b0220f286dbc858207c0f28112c0184104609851c271ba07e02c5209f0a6394d7ab93c23a438aa000c002024057d6018882380fc834058141ccc7c2005357c0fc472875761bca11e106c03c341a44301040300014827c590e55407843885300100e02843552a9c988aa284b05528bc28eb091c22912c1f83406f41a860f0a1e028104d2b1f01e10c0003b76036c1e83b00100e0283b706aa5538282622a85a04c54a8e18f8671001f8203315863d41d8008070120284b0a06e8058146661b4071dc01414c992c12940dc4b085,
  0x100140280040325e4c54f01300100c5b8bf17aa99552b727e2bc98afc422b0c2e08644a7380581000100d54aa52624fc579be5f8890a603e586aad118860e0ca51280a01400202405128be10721b020170ec334
]

private def stream0 : List Nat :=
  List.flatten [stream0_0, stream0_1]

private def exports0 : List (Nat × (Nat × Nat)) := [
  (929, 0x8000000000000000100000000000000000000, 0x0),
  (930, 0x800000009480000, 0x0),
  (952, 0x1000000000000000000000000000000000000000000000001, 0x0),
  (1029, 0x80908, 0x2000000),
  (1030, 0x8080938, 0x0),
  (1031, 0x60200000000000002000000, 0x1000000),
  (1032, 0x60200000000000000000000, 0x1000000),
  (988, 0x800000000000000000000000000000000000000000000000100000000, 0x0),
  (1016, 0x82100010, 0x2100),
  (1017, 0x8a108010, 0x1000),
  (486, 0x810000000000e1, 0x0),
  (989, 0x200300000000000e, 0x800000000000000000000000000000000000000080100000100),
  (379, 0x8024, 0x404000000000),
  (1019, 0x400000000000000000000000000020010406080028af, 0x400000010000000000000000000000000000020080100081100),
  (1033, 0x20010100090000ff, 0x400000010000000000000000000000000000000080100000100),
  (789, 0x2048284, 0x20000),
  (1034, 0x1000090049040084, 0x222100),
  (70, 0x1040000001000000, 0x2200000),
  (1035, 0x40086018, 0x40000),
  (783, 0x280028, 0x40000000000000),
  (1036, 0xb000b008200, 0x840060000),
  (1037, 0x1001000041089041, 0x0),
  (575, 0x200004108000e, 0x40000000000000),
  (197, 0x6020000, 0x10100000000),
  (198, 0x30006005704, 0x100000000),
  (278, 0x84000000c500000, 0x4000000000000),
  (607, 0x6000000060000000, 0x44),
  (902, 0x40180000, 0x400000000000408000000004410),
  (903, 0x4000e000000000000000e000000, 0x800000000000000),
  (300, 0xc00000000000c000c400000, 0x2000000000002000000000),
  (488, 0x8400c5000000000, 0x4000000000000),
  (905, 0x80000008820, 0x500200000000),
  (1040, 0x10400e004e280b08, 0x200000400),
  (906, 0x3002070046020302, 0x801100c00),
  (76, 0xa000030420f004e0a030a, 0x801040c00),
  (588, 0x809080000, 0x300000000),
  (534, 0x108090c0000, 0x100000000),
  (623, 0x42000000000452, 0x4000000000000),
  (196, 0x602, 0x10100000000),
  (271, 0x20602, 0x1000000),
  (67, 0x6000e020c00, 0x100000000),
  (373, 0x108000a090a, 0x100000000),
  (297, 0x600800080000, 0x440000),
  (277, 0x1000000010c, 0x40100000000),
  (215, 0x2020a020a, 0x100000000),
  (259, 0x81808284018, 0x200000000),
  (281, 0x10010e000c280279, 0x100000000000000000000000300000800),
  (299, 0x100200000108000e, 0x2220000),
  (348, 0x10000000000000000000000030f000d1802be, 0x400000000000000000000080000900061900),
  (350, 0x100000908017d, 0x0),
  (389, 0x1000a0908005f, 0x100020000),
  (399, 0x9080000, 0x1000000000000000),
  (404, 0x10000000000000000000010050e000d1882ff, 0x400000000000000000000080001900060900),
  (406, 0x1100000000805b, 0x80000000000000),
  (55, 0x40200000000000004020000, 0x20000000000000081080000),
  (194, 0xc000c00, 0x5000000000000000),
  (289, 0x30000300a6020700, 0x440000080008),
  (287, 0x80008a000000000000008a000000, 0x800000000000000),
  (291, 0x0, 0x2000000000000000000000000000000000080000000000080000),
  (201, 0x51000000000000, 0x40000000000540000),
  (202, 0x48004810400000000, 0x8100),
  (269, 0x89045c91c88000800, 0x440100),
  (286, 0x300009000f000e10, 0x600000c8108),
  (211, 0x300089048f000e10, 0x800060000080108),
  (292, 0x7040410007000612, 0x804840000088108),
  (358, 0x97001202820000000, 0x40000000000000004),
  (270, 0x3046000000001002, 0x0),
  (357, 0x80000481800000000, 0x40000000000140000),
  (359, 0xc0000012c00000000, 0x120),
  (192, 0x8002a012a00000000, 0x0),
  (352, 0xc0028012e00000000, 0x0),
  (150, 0xc8029010e00000000, 0x8100),
  (200, 0x879918e880000e2, 0x100000000000000000000000000000000000000400000cc8109),
  (369, 0x920400000000, 0x100000000000000000000000000000000080000000000088008),
  (368, 0x900400000000, 0x100000000000000000000000000000000080000000000089008),
  (378, 0x1801430e8f000e02, 0x8000000000000000000000000000000000004000c01000a010d),
  (372, 0x300003040f000e02, 0x8004400000a0008),
  (386, 0x100043000f000e02, 0x8000000800a0008),
  (401, 0x300041000d001c02, 0x800000000020110),
  (403, 0x300043140f800e02, 0x800800000020108),
  (144, 0x300043189d009e02, 0x800800000020100),
  (413, 0x80000401800000000, 0x40000000000144004),
  (414, 0x7000430c8f000e02, 0x8000400004a8108),
  (283, 0x10000d000f000204, 0x200400a0008),
  (371, 0x900104c000000000, 0x80000000000c81008),
  (424, 0x30000c281d400000, 0x20000000000),
  (426, 0x82008210800000000, 0x2100),
  (427, 0x3009212800000000, 0x483108),
  (448, 0x1000000000001006, 0x4800000000000000),
  (231, 0x4130018d70df000606, 0x80c00000000080908),
  (458, 0x30010d50cf000606, 0x80c00600000480908),
  (478, 0x7000000047801602, 0x800000000000800),
  (526, 0x80000082800000000, 0x10000000000000001820),
  (527, 0x80000014800000000, 0xa0000000000000000000),
  (530, 0x80000083800000000, 0x10000000000000001800),
  (422, 0x30012d4807000606, 0x800000000000000000000000000000000080800400100480808),
  (517, 0x10093001216800000000, 0x400000000400100),
  (423, 0x1009b001014800000000, 0x0),
  (485, 0x80000082c00000084, 0x10000000100000001800),
  (230, 0x11041000007000600, 0x80000000000081008),
  (541, 0x4c000000400, 0x8008),
  (540, 0x70010d0c4f000606, 0x800000000000000000000000000000000080c00420100080908),
  (543, 0x20097001202800000000, 0x0),
  (542, 0x970010d0c4f000602, 0xc00424000080908),
  (544, 0x970010d4cc7000604, 0x400020000481908),
  (554, 0xc408a000604, 0x200020c00008),
  (564, 0x930010d4c07000604, 0x400020000481908),
  (349, 0x1000010407000604, 0x440000080008),
  (49, 0x3001000000000001, 0xa00),
  (20, 0x104020900010b, 0x10100080600),
  (119, 0x80800000838, 0x10000000000),
  (258, 0x68200000000, 0x10000000000000821600),
  (325, 0x10019041000000000000, 0x8040),
  (520, 0x60200000000, 0x10000000000020601),
  (533, 0x1300106020f00493e, 0x48000101000a1600),
  (545, 0x4c0040000000000, 0x800800000000),
  (572, 0x68206000000, 0x10000000000000021600),
  (573, 0x420010400e100d400000, 0x10000000002000100000),
  (574, 0x40014081000000004100, 0x10000000000000001000),
  (576, 0x17001060206004100, 0x10000800080040021600),
  (285, 0x100000100000a, 0x40100000600),
  (296, 0x3042100200000000, 0x400000000),
  (445, 0x1001b041000000000000, 0x0),
  (562, 0x8008820, 0x40020000),
  (586, 0x3046100200000000, 0x0),
  (591, 0x130010e020f00890c, 0x800000800021600),
  (597, 0x1300106060f00090c, 0x800080800021602),
  (603, 0x80800000838, 0x10000000000),
  (604, 0x80000000004184, 0x800000000000000),
  (123, 0x1000000a0900090c, 0x800010100021602),
  (425, 0x5000000000001108, 0x222),
  (298, 0xb00010000000b000, 0x10000000000),
  (116, 0x0, 0x100000000000001000602),
  (592, 0x101000002097e, 0x800000000000000000000000000000000000080000100000400),
  (416, 0x20010100000208ff, 0x800000000000000000000000000000000000080000101000600),
  (273, 0x3002000200000000, 0x88000000000),
  (493, 0x40000000000000006800000, 0x80000000880000000000000),
  (605, 0x30020e020e008204, 0x8800080000),
  (609, 0x1b04104e000000000, 0x200000000000000000000000000000000000000000000000000601400),
  (615, 0x42264200000000, 0x10000000000020401),
  (617, 0x800000000410c, 0x800000000000000),
  (624, 0x9000000090000000, 0x8800000000),
  (627, 0x3002000200000000, 0x9000000000),
  (178, 0x304306820700c304, 0x100000a1481),
  (435, 0x304306020f00cb1c, 0x100000a1481),
  (606, 0x308106020f000b0c, 0x8000100000a1403),
  (628, 0x480000004e000000000, 0x600000),
  (629, 0x30030e020f00030e, 0x8800104000a1401),
  (630, 0x30810e020f000b0e, 0x8000100000a1401),
  (632, 0x401800000000, 0x10000000000050180000),
  (233, 0x401800000000000000000000, 0x10000000000050180000),
  (324, 0x20000200a, 0x818000000000),
  (351, 0x8000e020f00b20a, 0x18400080000),
  (440, 0x104810481000000000, 0x4800),
  (16, 0x58110e028f00930a, 0x800181100a6c01),
  (195, 0x838080800000000, 0x10000000000),
  (272, 0x104811081000000000, 0x4801),
  (176, 0x48390ed208000202, 0xc84c01),
  (417, 0x40104019000000000000, 0x80000),
  (165, 0xc83904e088000000, 0xe84c01),
  (168, 0x10481904e000000000, 0xe84c00),
  (235, 0x1824e20000000a, 0x108080000000e20400),
  (172, 0x400000024e200000000, 0x100000000000e20000),
  (156, 0x1841084000000000, 0x80000000000481800),
  (221, 0x188851202a00000000, 0x620801),
  (250, 0x280000282800000000, 0x2800),
  (265, 0x80840286a0000000a, 0x620800),
  (316, 0x80149814000000000000, 0x1800),
  (186, 0x240200000000, 0x81000000000000000000),
  (252, 0x840086200000002, 0x20004000000000602800),
  (173, 0x24002c020c000000, 0x80000000000000),
  (151, 0x20010000070002ff, 0x8020000000000000000000000000000000000080010100080400),
  (249, 0x2000206, 0x8000000),
  (320, 0x800008180800c01a, 0x400080000),
  (581, 0x1c0000403c, 0x200000000),
  (492, 0x100009000b108236, 0x8000000000a0400),
  (334, 0x20000000000000000100309000b0082ff, 0x200000000000000000880000000000000008800001000a0400),
  (442, 0x810000008100000, 0x2080000000080000),
  (470, 0x80004800e100000, 0x4000180080000),
  (634, 0x800090800004108, 0x2000000000),
  (367, 0x40204020000, 0x81080000),
  (390, 0x40c0018000000000, 0x400000000),
  (101, 0x70000d801c020000, 0x800000201100000),
  (212, 0x70004d809c021904, 0x800000800000000),
  (34, 0x1000010000000108, 0x22100000000),
  (140, 0x100000000005b, 0x1480000000000400),
  (44, 0x20010d002e22025f, 0x800000000000000000000000000000000000080000100000400),
  (40, 0x12005a00000000000000000000, 0x4800000000),
  (72, 0x10c010c01000000000, 0xc000),
  (45, 0x10043001828600000000, 0x22201),
  (213, 0x10040000900600000000, 0x40000000000000000000),
  (220, 0x20600000000, 0x10000000000060201),
  (237, 0x7000060247800000, 0x800080000000000),
  (199, 0x5000000000000108, 0x222),
  (242, 0x6000621042000000, 0x40000),
  (255, 0x3000000019400928, 0x200),
  (261, 0x7000200070000000, 0x80000000000),
  (99, 0x24000000ac, 0x800000000000),
  (268, 0x10003040304000000000, 0x20400000),
  (317, 0x2040006028600000000, 0x820000),
  (323, 0x2100000469200000000, 0x10000000000000820000),
  (160, 0x10013041820400000000, 0x0),
  (104, 0x2008000c68282000422, 0x10040000010000860000),
  (181, 0x3000060247800000, 0x800080000000000),
  (184, 0x300101000d000408, 0x100000300),
  (0, 0x0, 0x102),
  (248, 0x200000206, 0x80100000000),
  (253, 0x60000020e, 0x100000000),
  (222, 0x90800000000, 0x10000000000080901),
  (57, 0x421800000000, 0x10000000000000005010),
  (109, 0xe00000000, 0x100000000000a0005),
  (267, 0x13041030a0d000e02, 0x4001c0000021000),
  (306, 0x2442000000000402, 0x4),
  (290, 0x80800000808, 0x160000000100),
  (257, 0x6000600, 0x900000000),
  (353, 0x100c1000000000000, 0x80000000000c80000),
  (171, 0x4110d1000000000000, 0x0),
  (158, 0x16001000000000000, 0x440000000000000000),
  (307, 0x80028012800000000, 0x120),
  (240, 0x7000000070002000, 0x800),
  (354, 0x7000000047800602, 0x800000000000800),
  (238, 0x97001092890001000, 0x400000000002120),
  (159, 0x130010d081f00060e, 0xc00020200080900),
  (251, 0x30000d080f800606, 0x800020200020800),
  (356, 0x30483840000, 0x200000000),
  (17, 0x1000430043000202, 0x800000000000800),
  (3, 0x0, 0x804),
  (209, 0x2028000000000008, 0x300),
  (262, 0x1000000000000, 0x2000000000000300),
  (246, 0x3001000000000000, 0xa00),
  (266, 0x2000000000000108, 0x1000000000000200),
  (260, 0x1000000000001, 0x2000000000000000),
  (206, 0x42000000060456, 0x0),
  (4, 0x1000000000000, 0x100000000000100000000),
  (27, 0x101000d000408, 0x100000300),
  (52, 0x4000e000e00, 0x100000000),
  (68, 0x20e00000000000000000000, 0x10000000000000000000000008000000000000),
  (80, 0x1000b041110000000000, 0x101),
  (86, 0x40096011010c00000000, 0x0),
  (59, 0x10003000310000000000, 0x2100),
  (29, 0x8410c00000000, 0x800000000000000),
  (26, 0x30000b0c0f000606, 0x8000402000a0800),
  (36, 0x3000190c8f200602, 0x800020200080800),
  (7, 0x1000006000408, 0x1000a0000),
  (12, 0x1010007020408, 0x100000000),
  (25, 0x10003041930400000000, 0x1000000),
  (37, 0x0, 0x100000000000000000000000000000000040000000000040000),
  (41, 0x30a0e020d08, 0x140001000002),
  (42, 0xc0000012e00000000, 0x0),
  (35, 0x43041130e0c020d08, 0xc0c40010c0006),
  (43, 0x8850000008100000, 0x80000),
  (22, 0x402060000, 0x80100000000),
  (32, 0x90c00000108, 0x0),
  (46, 0x4020402, 0x81080200),
  (51, 0x40006011410000000000, 0x1000000),
  (8, 0x1090000000100, 0x2000000000000200),
  (28, 0xc0000000c00, 0x400600000200),
  (56, 0x7001d30000000100, 0x409004000),
  (47, 0x60000000000000006800000, 0x8201000000),
  (73, 0x8280000000000000000, 0x20000000828000000000000),
  (78, 0x61180000000000000000, 0x40000004408000000000000),
  (81, 0x40000000000000026a00000, 0x20008201002200),
  (85, 0x400841001000110000000000, 0x40000000000000010180000),
  (87, 0x8011000000000000, 0x1000000000081100000),
  (97, 0x400140009013110000000000, 0x40000000400008891181083),
  (107, 0x1000b041110000000000, 0x1000000),
  (89, 0x1000b001910000000000, 0x1000000),
  (33, 0x11c0108081000110046860000, 0x10000000000000020010004c0800a610000000),
  (94, 0x8080828a001000000000000, 0x20000000808000001000000),
  (90, 0x40000a08a005420042860000, 0x10000000000000040010000c0800a611000000),
  (114, 0x420000000000000046860420, 0x10000000000000040000000000008201000204),
  (38, 0x1402140210000000000000000, 0x4020000000000000),
  (100, 0x8000c000000000000, 0x10000000001000005),
  (118, 0x80008180000000000000000, 0x8000000000009800000000),
  (1, 0x0, 0x802),
  (6, 0x1000100000001000006000408, 0x10000000000000000000000000000100080000),
  (11, 0x80000083800000000, 0x10000000000018000000),
  (23, 0x83800000000, 0x10000000000018080000),
  (48, 0x82800000000, 0x10000000000018280000),
  (13, 0xc2804800000, 0x10000000100018080000),
  (31, 0x80800000d2804800000, 0x100001000000),
  (63, 0x40810001000000000000, 0x802000000000000),
  (60, 0x130010c2010060000, 0x10080c00000008000000),
  (71, 0x18013009092800000900, 0x20080400020400000008),
  (39, 0x8080000092800800000, 0x100001000000),
  (58, 0x80030010d2816060700, 0x10000c00000009000028),
  (30, 0x13001000010060000, 0x18000800000008000000),
  (2, 0x1050806020f00, 0x80000000000000000000000000000000000000000010108000b),
  (5, 0x83041491c06800600, 0x800000000000000000000000000000000000008100119080040),
  (10, 0x40088004c11c00000000, 0x81000014),
  (14, 0x810004b1c06860300, 0x808000001000040),
  (15, 0x8a001431c02028200, 0x18000800000001000000),
  (18, 0x80000010c00000000, 0x10000000001040000),
  (9, 0x8b0414b1c0a028200, 0x10000800000011040000)
]

private def stream1_0 : List Nat := [
  0x9c2011752a0010b548395a041d1b83992794900042d6b63963134e7e21e9f84fd6b60021642d6b74903d06e9fa21c3ed2a07f4ac4108069ea44058096326a030040406d6c0022e4580ee958008570b694035810c39a780301c024fd9a69c81018952a00021841227a500021642d0fa6b4050103f74aa9752c67526c2852b672aa15281725ec483e80085ad394101010c6b41fd248c01ed0831907603cd65240010b216cfd69e21c058ff520c65cb0746e0aa89e5240010ae1603161cd6c3d06e9fa21e92121a4cd6c0042d550a9497b121d6030fdb39a5413a9200085ad39ad81010c6b42703f6e08b9084601001e148b5b0010b21683e31c6b40501069c1e8374fd10efc0fdbf18c54a296871a494bc520c2a622900042b53aa708f0b25814c4000b5184a9e980008570b21689254caa45791e1544bd612c4538c4c430e01d67b297800a554ba96d2c9374b4000881148fc1e83c076c6512a2d0f0209b952e,
  0x10b5a7282020214d6b4f50e0fc0588a6714b40042c85a0f8d681069c1d83d06e44a80c24cb434c025a789510b26d3f887a480021591da591800042c85a248498a44ea1ec3e34e504d60080861006b4fe03f016c64520008590b67e887a562084034f5221dc3b37069d491ad8ff4ea0021642d07d13cd680a020d383b07a0dd3f512a0310efc2974b47e326e3152c14800215c2c85ad34490931481f53a87a0f6d394101010c6b41fa10062c700580f3f86b04003b45c1f40042b8590b67e8877e0fc6312750dc1c630530a622856bac023c9d40042ba5ea995483115e47a942c48c000216a825202183986f6e09d5ad85ca60e55cc93c4ea00216b9b72c4f1ad8008570b5ad87d0f4e55d591e020b08d693c07f1803e8008590b67e8877e1492953f10dd4b63107da574b01f882101375a7a91016024301a84061003e80085b4a18734f01c024d61a608e1010cd2d0010ae16831a50c39a780e3f6040d69f8,
  0x148cd8ea8903f403d5108911e2344a27f50e1ec3d3193840fc1ebe835a8e9f5010080facd33eca068158e92d258a903e80085ae1d495131b837448abc63a00216cf5544c743d87a756a0a922a20010ae16cf58c104296c110ec1b90184034c024ebb4f6300404a885674a053f88c82544e09b858284a554b1d0010b42b03e35a041a70760f41b912a030932d0d32c0012d3e2109510a38561b3870a4f5510008570b216b581122344a2874fe1ec3d2a2a48705f43ea7d6fb281a0535a0fd8e80f8e0756828703aa0021601163aeac2803d11223d042050ee1c23692d1c8a7d51aa01668140042b0206b41fb1901e6b01da080ee6fce93e80e0fa9f5beca071c282d240010ae7c03e05cfb6279ad7de0283eb193841542803d7d06b1f54447d7491f6503544a515209d544000a292c9f74900042da494b83d87c69ca09ac01010a6b41fb71632204059fc6b0002968760dc80c2204034c024eb9cb02005d9cd2e,
  0x8c91e0079ac3ca0018e4600dd1da3b83e8c800216b6b5201d1a94fc28aaa9548f68c0000410868d4d0c0042d0206b41f36b4821b8f2c786d92700a01f3967940042d104218f2b5a0788658c46b686a746c9e50010b21688811222940a829ce794f386b3600840c86039a7940042b85a0c01882b03e69a35b8593610020b431ff3912080e54d194e50af0e8aa9a18009c06c0e0060687191a18008590b42b8569f138db53a962f3c4490938f22901f03f6d61c4e9c7b07675502b398fa0a1b633a0c8229ac4828fe188e980085ae1c7b2c45854c1ac00085a4a84a88a6d93b43247c0c51fe40b875843d90280085881435aa211c21d428730f0c749547e25400240c8463a0024dc86902a880042c39c8144708750b3b039c7a40a0024348093681400024020ce4ea80085a8c8cc0860220a007b6c9da190219d336c1ac30a1b3a60027747d35a040520008570b216c4131c00800ba8a4e1583e855a1017018c60,
  0x632fa81400f7d66b1f603b07940e38b3b9f63fe6bb5a0010b4f28559c217272b5a7e01f23987b504eada033610a0f8d68116a6c6440839484794003f066d1c81c83d6306b0073f00010b216cfd8e91d443bf036ad0df886e6d918a303ab6320f8089ad7e00021642d0206b41f36b0ec1b83d1d936a07c0c9a606edb10c84366e2167327f10ed68003aa3cb19233cfd6b4fc06c3f27e27940042d9181e83db16754a09d5ce010c0f8c71ad022c701c83d4846b04000d3d119c0042c85b3f63a887686db01b83934d19e3006e0e2c4e3646b8ccd686bc68330d68004eb5814c1532a95882be330008590b60781035a0f81fb6b0dc1e838cfd10efc120bf18c5191b60470786990fa3202807e36468866d1a1c84310635e34b370e8034e54640010b4410866b51aa322a655319874c640010ae9846523846d6346a000b00590a1539194002a65523a45543353849a320008590b639c749fa21df83f18c4795a1b6c,
  0xf81ed8ca0f0220a007bea35a6e8fa3eb0ee051f646f254000f2c7207c1ecd6b190227940042b8590b40840a4806b41f1e511223e2f88d50e9fc3e07b41cc641dc0b7d40a007c0c7d67d206bec02b03a381a78dca4848922246af0d380085b1c9b587c3ca00215c2c85a796084f18228802e36a9c62489548c9fa21e09413828aa63eb6c06e0e5ad0710dd1994e29d154a985ac652540027f9b16b40021681035a0f9b58710dd21632aa6584aa457aa90010b5d4c791480f81c36b0e31ec9547d6d921e44b5a4fed6041b399f722e984832540021608711526d9d530050b10f4339a424edad00005a0409509575b21e44c8a2540021642d62e6c02ab6a1253f9100008570b216cf83ca2484488f8beea99b2874fe1702ace11061f03dbe89cad691020f632fa807beb36efb0385038e11b4f28008574001c03d7ce010d69ac01a6e83ba0d440fa8383eb7d940e828e4540a79508b34400021581035a0f81fa10,
  0x486a40540a62c018c950440a0865d700a34a4d55496d49853c6314e5d2b706ba0e000eb09504041c4a80050e2db4692180085858085a4e48a51c950008584aa8716a21545c8500085a8802204e0a089030066434d380f1cf32290e86b4f4400021642d10a25441528002eb8f4d162844d42980b10e3e0d399b15029875aa92da584e9a4c29e318a725c486b70b51021acbcd640a54860021650e2d45817894729c9115480085a8803322409a8ba940805228800042d69c078e7991080839964ac452080411d6a1a195100008590b44388aa2aa407c063758dc0a11350a6135b9219448215071a7a1c2a0b510b5e291ca3a0e0005b4b0a4c4a253c85a5c41c0021650e2ca5a9789e50005b4b096449874c0042c255438b5160a3069c0016da324a80042b06547a07bed008fbe7407d05c0bc9505a0b6c5c3e8008570b216ba89c074c95093120da92005c0aa0f58b9b09e2fa272b3634e7944488f8be23543a7f,
  0xa08fa9a7282520fac0f3ec86469a8180c02c101074433f411c1d80e3404a80042c1268383a870a05414e30f814c1dd50a0e0010b40f432390a080600e10c6b0fc4520762203a337a2c20c7fd0a41c00215c2c85a166282067520c42ad0b69b3d09520e0c2179079cf0a006c0f34e3f619847087452cb11b080104101a64d931005c950008570b216a0e09a13a9422e69e201488600be19907b4e504dc00f0830d94287fd0272a23a1e93427a4795e2c21742b55720e0010b216a240c019907b4e5041400f08310ad3e850ffa0421e1eb2c472100100476546a80b20e0010b6862f1440891070600ccd380f1cf254d3e8692a0010b21688512a20a94320a2c508298871f090d4810a2c018c540a62541110c98802c6949aaa92da930a78c629cba56e0d7254000c2a204400021684d09d4a11734f100a4430066a1abc40042d4481803334e03c73d0734fa1a8380042c85a2144a882a51459131420a63e04390a,
  0x69ca09483eb7d940d07093108cd8fd08a10a03806b4f53c1d43819ca0a054cd1f5074029009ad0ee109b8d1372aa805320e0001022183b08e6814f00041c0240a9c83341d43803aa05415008a714c1dd50a0e0010b61919c02c100d6a0e886cd8fd03b08e2162220e0010ae168860680d4203e79e200ce72063fcd384008806329e95d15a0c6682493a26a054062a053ca850711e0e02f18c2c41fe8380042d3f87e0071ce0004a9219cea3b3c5102e98b64a80042c553380034f203a09a049db5d223e6f8540b6738e70008560bc189855d200215c2d862679d402f882aa40042b05c0d22092a25400207804486000044f39ea8800042b33cc6a704f203a098031a63b66e6153d77b0f683b9ce7b27380022000c0200212a0b8160e392a0010ae16c1f82b03e04c08055405d402f9ee8800042b05c614c4031088100c499c0540a80042b8590b403008008ea01712a8a271dd28570ab4204388937881818be8,
  0x6a4eb07582d02c129aa1d834a2082793a45486d50145622bcd4f16131e0021616f2d4bbd7c14f6220014f24b2c8bcc0042c3a6a78b516f2065357baf8182a800025049840c8180088e9594f0002c6599261630001081d1a531e090c78008570b154ce089ca7979b5a8b61582ca0a74b12d880879c4171f43ea38c79c3707a3648580a0373387180042d504fadf6503528a4d490a73ce00215c2d23671a7b99c028668da83a0dcdad41290084fad88bec0d81d281b6911079d0b070a0aeac4e09d540718002a358629dd58008590b4211240720f27023e75d0bcd608005024c434913ce4c441aba3ce0010a3110e0036291ac62200215c2d2364881b9af42cf9e0507b0f502db5a825210302087081a66a0700c028a7ce309c13a1dd501c6000c682e055370d68002f30b2c2a25af3000c69860555e60021582f06d4054f0008570b21682e0693a227c4174a0080088711271c2b85c0ab420de317062fa2823ea,
  0x50760300666a6709d71cc6d6a427d02d0700e49f0ef75a66c4313164e0a4a69602c29548314e28e96d719662364955f0d30001bc3802d052051501cb2de5a5281064929546314b1a034cac15a6040a4003051a634c0037a6ee34c69800a02614c78560b338a2598f0010b216ba961912c2a8586d424cc7bd96402091c03c318888329c20440a0f998f0010b2168871150ed0e85e7b2198e00230491f4f4291100f640042d504dad484fa10621432b6c384514143963123641d2ba3103a5ec80085a63d900801048e01e2220c818d488667b0dae7e145736e587b18f000d48f982d7b0002160871150ee78a1d0bc63c331d80460923e9e899e200c780085aa427d36b0c61949f18f0286201d131084eb01202848a760e63ae6a6530a69611f83bd2c92707863c002a021c9152714748a00216b6c10cbcca614d2c29652a90629c96cb79665dc49c9cacc24e0015016f21c9457980049e934832a000063cc4019,
  0x8570b15016a340be0a794879d3e4a5cd52b0550acafd5f4470d0000856298562ef29c5297391c25146d5e9a00010b0699a50704e8213ae3360a0d004a49c40ca69602c2be17b8c11a6000b696f53c938000ef02872ccdc3c2620e82102824eeb86980085a3219288310a8e01b99143a0502f32a3c4201488600ccdac69b951b2b087b0af1782f9ec2ad0d83200042d28a4c5cb2ba1b234c0042c85a21c4543b3228740a05e1a6321b624e0d4198e5a9103e070401e619000216b6b5213e8a2b961b2b105f0af57620d410636a4d5016a4e0010b2168868fa8c9d202d04672cec86c0d6c6d484fa0944f8778c8298534b016153c964b784227466d7c1451900021642d5405bcb50c82a2418a71474a0c09e71454633557793a2b0550ac8b0602988ba8c80010ae1642d490320a524e6048c4278422748c1261455f146ca411b79ce80bc9746ee320001696045157c2ef158c080019b052109810008570b216824,
  0x29a9417b8c1052000b1a4c490528e30008570b2168384620a4b09602985352aa5928e418a725b2de598c78b05dcb8c9c91b57c0a40042b5eab949c91b57c63c0042b1910aa14c1f813021e44341a6ba6273cb31e0ba278c80010ae16c5b42a1602cce83b0199e536b792120d298f0010b5071c6a3b3c469ae989c8562dba80b33a0c7ba9190320004e10aa34c0042c85a855b50581266e0640d349e8741bc3b47021c6400085a179b626207819833a226d693cd024f0010b4ec291046090401e84c400216b951b2b087b0af1782f956b9a114cb1ec1280c4a912780085a4f8a2b961b2b107b0af574ab04186a50418daa35205a6800042b8590b4428951051f62b9e00460b50e8873b0178330676d6a09484fa0c63f09f0d30725141e3ae49c940143ac0743250d96a3406949d3115f02aca794879d3e4a5cd52b0550acafd5f44706980049693d268c9192000d00ef340002161612c0530a6a595f04e928000,
  0x2069318a14f052000aba694cc440acb14210002161612c0535282f71824180042c63d3f0140191ca3f09f3ae3980e0d2af31de534681272c2580580ac5ee3400020e46c9212d906210b752aadc1a02ed6f0d00005b4b79664ac9200042c85a8894803b11c21d1b2300010ae1642d1260e41e28249ceb9110d40c60a0d000f7584f8a28e53540e9cf93a2388386ca5059a324b496a5f06a8001843049c5360d41a80021591c236b150700085ae69ca8f73400021642d6d8988330676d63d8d02225201284708746c3d80042d72a365610f615e2f05f2ad0d8d49aa02d1ec0021642d10a2544147d020761d223245e0b43306710ea427d06327c3f072829072515d702801ec6c2524e3549402113a19286cb53115f0334b4aed13e2bd668290010b0149a564c1089d038436eb81400f6361292720e2c2580a6a505ee30414800206790e320e0001940a0ef3960a5d723005003e87b1b3c8129271aa0844e8e99c6,
  0x14a0021642d11538014a160790bcd636748224c0700d0926980a1b50dca08f3cfa7d6218419457d8e59aa5031b22743a4fb7563400042d0f61e9482833ce1c1f5beca074146c3ab13a399cab531ca0a40042c85a34d0ab6a0b33a02c093634ea4dc0291a0208430958fac7c0802d3b0180332836d61210ea300bc18c6a83c076c9114cfc0500647e3ae398910883211a274cb7a5628e539e73746ec5e00c8000844c4d28ef24e4400042c642440e9b06308609bea6c2d4344ac3094bc5d0688001043512718c01eeb8d53249f80647e0e5398911831572b254c8825f262355800d50005352290834a1092200007413cd28143964418314d2106a8001572b254d2f11000053ca42442100006821d0bc3d86800085a1182418c444dac078650cc709310641a00021642d0520de1d84810edad1c0668fa760118290010b50e85e1ec254428828fa0a41182d3b019833a306d6a08d50631a00ec1d24e1a84218314d,
  0x5382a0532afa432b8a98008590b4730e434c0259a83c0726b0079c20f2d51440874824f8a2b9b2a63c034a140746900a8ec3d8ae4418e4000ab0e58ec2a60021608210c3553bca74ec76043c3ba564f8688c15703409d06a43849c0042b2383606b292220002168d51cc6987200966a0f01c9ac01e035aa0770f21b4ec3ae398058453345084f8418e01c80021642d8760dc43a381cc00215c2c85a69804b350780e4d600f01ad503b8790da761d71cc114a10418e023f3756108e27e8d8720001c0e11508e41c0000948e05583800042c85a2084309594e7613ba7602021d9a43b14a4f8688a81822c1532b80d44e90e0d5000a695b8dd1a20015c2ac1583400042b9364708dac614a00215c2d89cea00c82f06c6380c8008570b216c5b0333c5f435a0ac16505215896d79f505c10e3419b0939ce200410a56d8a441e07735803806b540320021687b0f8a09483eb0e0fb281d051b1374540a714ca8d6b0a5,
  0x308002168690db03c029a643c9f81d0803487f00a8176a46080042d2f080036a7e4022001d9ac40803c3a9c201c034fe3520205e00042b8590b41d03037081c3b8793b002808353668228240424528e51b0800782391f178000208432772a6002160e6412698380690123553ba7c10621d3c0e40010b4403e33f8f94083e66684f94d297160354000d53fa5bc2e9271c854d4406d0ba0021685d10421a53a323b01209f0d14122a0608b00d2a982e80085accc731a64120242e86966a72c0ab3428a4f9562c41a02b653d210ba0021591b23ea4d4d0972de001aca8410654c0042b85a2084322f65049c8d8d758c3900042c85a440721271aab09b02880781dc3c86d3587626ea8401e040470833987099a0e00904fd1b0d50010b04388a93649c0042c1042546ac9b6ac21c6a80085a49c721534000e9008773b00419a13e1a2340608e40010b2168690da8062928810f0ed209a627c0259a9457364a1498dc,
  0x12eb46a9fc072028c116f0010b4ec0106681209f0d1160305562b80d24e90e1a50010ae1687c2f05bc733e234c0259a8390786b00798c30435653a7e3b01e4083ae6682284e9780010ae1642d9ec0d01840100a0116112785cf30c23cd528e180cbe624820c00be5574ea1f18ad94e9f95087927f3751b08e318002160a0250b011b08e3080021642d1c81dc3c86d3b00280835366822824238078275021780e0b0a6ea1c11c8d89413f276a84bc0008564706b2942f00021693e28a344540b05a4ab54b89d13a00216c0f00a81d3f04a1006b10200f0ca7080700d3f8d48080e40010ae1642d0ba1f0a98e43085e0880e67c4b08939a64700241c83c35803cc118c7c6f95f32941404a16023611c174002784ee20cc60008570b4fe96f1ccf89611274128bc380691069e1f1be57cca514c8a0308002159843fa5bdf10e41c800215c2d2f0440733e234c0259a83c0726b0079821aa9f93b879106eb93c08a,
  0x1ba370402bc13c000c10a20008a0992ad574a5c4f09e0010ae1697834c0259a8a23ce2747227e7c43544e80085a1dc3c9d8014041a9b341142744e80085a1a436c0f00a8787227e0940e4401ac4187f0078650ce04110b346a41080b9a43ce0021642d24eb09179e71067fc3b8793b13744723627e608688dd54227c512ba14400215c2c85a0ca078057523913f39924e399f10807c67f1f28107ccd494a1821e82809fabf46c238ff8008561a436a1e1c89f89f8397c4f8d063e50caf994ca939d679c0042c39605daa0799ba2391b13f304374922b831800149a9713e6080042b23e35949a9a12e25c000481cc7fcbc0008570b4bc1aa2de49d1c03c35803c4e0660ee390733e23185bc0042d3b049c082386681244e1a60f2025aa18202e72c4e0008564706b11f5266a80042c58449e6e98411c8d89faa3526a844e09c0001a436b5443c8700b84f074690c10008570b4d286694e1dc400e42de399f11a6,
  0x1ab4c109cfb588100419284228b4b78800d8d306a8002781414ea0f2504a00022d6e14849d16f0010b5afb872784fc0042c85b3f5a78870163fd62396a144f041a2d100d30e70603843900042d09a13a041c745cdc0020803f8d30058090f01b0e61d19c81786a8008570b21687e0dc1ea07cfd69e1204380b0122781889d61c7f83000e0ba730fdce4144000d32110802780042b0634a90684d13a0021642d58417443c9b9ba2203d860522a044305d0010b67e8610f4d39ca8102782bc5e0be452d7d568800d8d302e8008563608f52c53ac386b8480010ae1642d032f84010017501682a05b752c5c1b3338b6c68498570ba25c4e88210c54c4aca70f8760d281058449d61b3445e2f82418459c0640042d2de2743307c3b06940501058449d9a22f09020cd300913c1a436a1e416d502104f02e6904e8008570b21683406cf1c010013e4cd5a333300a0100818c02ecd1aa0510f269a6e88e46c4fc5109e,
  0x160d38081ad09a139b822e0e62014834c11c21c36236250100580008570b4389cf412fee10009080ff21134f2f0184580834fea00450b00010b4582c224ed7542a284681ac398800a611da62210201399c8f4a42af09b0b00002c03598246814e92d261600021642d10e228c23a81008a8c10470a0138d73ae0226080042d9d4d30b78103f66100022a45c11c26b2d35ccec0b9820010b0940871142c058000846ff612bfe84cffe13c00850e74bc00085ad8dd305002a7ecb7ab99d439c580805608b8a10b00003b6758e35385bc0042d6ba9fc419280010ae1688210c0d6942265041349387128482690135150ac06a8008563608f1215502740042c85a1218b85d1aa208433424fea084386e0f44a03009d13c844048446308b8a29311a0a985385d000390220504344a00022e45a228721ad09a109088e40010b4080113f67318c80e63014ca2a11a524c453aac1c8002168a269ca08080e51c86b42f07b,
  0xa4a4a00042d3f86b44004d09c8b86a8008590b441086a50255131ec09a21c939ad3f65080880da40eb8540e30a0ad5d60631600021642d69c040d684d09d4a1173701001cda61fc5201800580910e7454385e0f60021685d160355a71285040404307b35a1342737045c1cc401d46987f00780e0c0024df05d0010ae1642d4263d02013f10ea40399e70f6630079f81002228a8e5a607fc8f2a853a2603d8009113ec41a2d278aa14e8a33fe00215c2d0800d20780469e02c0498c0c06f5a600e1106b28a8471fedc9ad9e70007458e1840a0125b818c0000240a9a230800215c2d9fa1ecc218227e479ca93f0010b43986c3a4d30078806388a4281840010b49fb5f584e549e182000395c413f27e0021642d0de179484fd10e4a00042b8581c43d06e1e93f418887412354205284241246a80042284c200f40010ae16b4f016024e889e0c00c548a091001010905308e8b06a8008570b216cf87520c44e8d5,
  0x4fece0438e111926d9c945262ab1530a71c200216d1370a49870ab91c200215c2c85ad344987a0acea58bb1a0e20c44e9cf01239041086a50d582984d10e49cd6942021480fd9ec1504a006ab00c818d8f135088871094ae1c800216b4f0c8810eb12824e39072000250630a104d0d748110a1c15029a589280010ae1693f05e0c41b40f00a011a6b5f1aa8e43181002214c261d6672660068e40010ae1642d3fa0c48831a0dc1e84f2001e93f4048440e221da7b184022084303c45ad09ab9270e83903d0008570b216892112d343e05750f4222f8313ce00215c2c85a155a68921261742b3a962ec681889d0f61c4e78093fe79c081ad1aa1369405d0010b43086069e2084352844c13493a1c2844d6902b01507fc0042d160355a78110c8758f38620d67fc9414209b48110a1c15029a589e700049c9fb5f3fe000c61cd24e05c9fb3967614cf380025147ca10a81c6ad4c60005844f0a1aa8a464fc00526,
  0x34c200fe34c39c02c0489e86c1b1009ac6b63fc3b80085a49c41cfba603fc3834f0ee00215c2c85a1702b9fe090818188a712424ca9b4e504040720875201dc44080a2a69a538e51066fe7dbe81fefa9a7829052002169ce3f07f1a600f0121de1b201358d6c7f8770010b5613952786b00022d4560ecd30008590b4490930fd021a20489fad583e08069cd30c10771c80021642d66c385a728214e040428905207e8078e4122228fe1ce50e0261b0a70010ae1683489ece00086e0a0a4100874384fa0073ea69e0a4720008582244788d4668d4200e10010ae1642d69ca080808510629cc123350ed583b8400746fda62367d0204473ea05229c0042c85a21c451271ca7ea7d80f1847d475ad45a62e0538008570b2169e71c81f02b85c0ed420242060621b901840074699008093ae72d8c34f0200440b83c8846b0708934eb3f44308266e21c4535724e1d0a29316334a5560a70dc0021642d66c2144aa81,
  0x2741d00042da573404018b5220580b85e0c27ecc81c20ee1ea6eabf1ea2e49dab25882d43e8001e53ad51a9f1621e80042b85a4708f3931eaa8d4f8b1168b5c3b80085a7c8161c20ca18511a910780ec4023945c0f83a0008590b43700269c199121bf0147083286144675148b4f0780ec4000945c8b42103e106d891c99ca141a8438fa1e237a58ab55942e4370008590b41581a958d3c4385e0c2874e104001468a508491014ac370008570b014c2a85307e0ac0f813021e843435e6f0dd98b7a22002f0279fb17443bd33ccf4815cca0ba0000280300e6f0148008570b21687d2543220781905c0d227c419d00080085d0dc0a5a6892126d38081ad0e81598d04e40218831a005201004708746c0640042b8590b4a99fd5040c48807a10e1d1480770e6395009ac0e800215c2c85a2484987e069021881fd6ac0103d110100d38fe34c3040243609e0f40021642d10ea403b8e5359375008740e800216877,
  0x2763d45cac45642d4de0008560c574a0f07e6b40042d304d386f01e30400216866448609a7a91056200f432302e1342103e3346080042b8921783098203c0c4269873040010eb1c0801401f99a31205cc10008570b4054d91bd1246406669e2011202b8070120312a09c1351712a0010b07243233805c201820ca7509508e10e7c0950006387442806a45c864249820010ae16a2308e864350bc80e479cb3901e24a8004b11f43695b2b85882f05e00007e0fa688e40010b216b4e056d3cf943610ea406f00085b1243329119000215c2a85307e0ac09810fba1a4a5054fbc538008560a61542983f05604c087dd0d0154a67de1f40042b0ba1602ca060aa1ba1542983f05607c09810fb9dac3438062d874c876c19c2003a9a8709f78278651583a0008570b40180700ac39a103110c1b83a0663820ac0d34f3161782021d0dc0021642d4487003a0870fa108c581602e7ecf4080522178309c20ee1ea6eabf,
  0xcc18116a90a2a7443192c1f0eb10602034210288a481a85850a10a185449cf91e418000a2cb5a285910a00028442829a0c0006442004933682c002f107d0c9048007ce00c018008561d121cf30fa1642c2060aa2827001d00c06215429812fba1a02a94cfbc500008590b453803684218501bf0cc19da702b03c068f934f94221c2f08011082502040092cb4419a645a83c280a00010ad0eb0d0628240042b06279d0e8403ce001174ad0a08100003e07f2b4de0008590b60112a3040b0129f269e21c2f0610ef0143350269c3e4798f8034078151bc62a1018986c758141079e7076200d08a047e20c4532d6e21245000034cc84419e70010ae0186607cdc60208a5ace5c790a05462800042b0626b586a0f0801401eb247582003623f74c20cde000864ba43d00085b3cd121e735a624c2844334058f41fb1001de6e87a378afc9d0770000fc1f20fa562003bcdd3783e0798f956e79c0042d6727ec3d2bf,
  0x19a00215c2d358e548f114000830f510c0010ac189a6a570c8e6b1c6342281f05007a7aa8b3ac2ac4b0101a10804c688a481a8584862147443085ad0f4b8df0a451c19a4508abce6103340042b054c7c189a6a560f9120602c8c702803d648c88101640010b21692a3040b25634f10e19267a900cc4a80008042c62a3e9e8304094c50008570b00b01e0560aa560871108718f83134d4ac1f2240c05918e05007ac9191020314002160256481102803b642628abd0e2d441d2d1640010b0b210d4a6950b51570005d4ab1574de5580042b85a2180f18269e0942f0610c8c91480440a019990a1a44820c3104e806da18ac0480d2a88f0da720e5c9ba1c0010b21680a254218f61e902c078158871107a90b20c0bc184e8a160010ae1683134d4ae1903e44819830515520735d712c0c61401ebac04068420131a229206a16142885a8939f23c858000c216b43d2e51c2d28580042b85b4a104a0b6528902803d,
  0x1100b25607e0010b21687e077021a734f1c934416191092c710c8650d4188c10bc22a4e96107e0010b43206130401d0d34a75c1888ab97922b10609ac0010b0470879580b18e0653a406c101f031400215c2c85a0d0e398a0d020d031ac10e7c8f102c9b3124b222e0a013a688680010b4fd81b0405919ca2ca561102804e332e981606a65ac54239ac0010b216a2d088140271a46260b0314ac69e21c3222b304455612c472e304c500085a4f09bb903040021602b034078ebcac2c81783086410e2211752b45889e9412a0881402708343ecb42392a0001341f4322c800215c2d068048039c73a88ad16a90088140343ae4341888ac911f2e5dc89372540006d39172e4dc8a80085a2004134c3f819815b4e2180021642d8046289508210c7a4f608702c078159640143351228d0cb0d88608a34d4a1048cd0010ac863ae0620fe1910c0010b4330605210d8318cda504310488a6dc8fc8a0f91e6e5d6b137,
  0x60b01380a2af286874a82c1460610b92ee628638a334e31c002b157a31c638008583586fabe2cabc1ce94f2eee70bb800314b3080348332b892a2eb18a69c0014e294b9ccc8001784dd589a71842e5889071be31d5e98a2db46d6d14e20e0021650e2c05957814f290b88c50008564784c0c7a2031c0042ca1c4a8b00cf5d0bb063a545c4314638005ccbc8a392a0010ad5d91e1314416610720e0021650e2c059573af25e031c6725420e001642b91ac2f00042c454684abd0e2d441d2d07e0010ae1642d6988909534e3d82183407e1062f0439349586281603109a664340000a00fd149340010b4fd81b0402f02205009c8a89a02c350c72248470cb4290c9821c83e8350625622f0004ac3ae2202f0640c31258a982436390312b11b43ec752bb26800216934266e407200085a00cf43ac45d020008620c61081f1ec51267443049432cee2482c17800216a2d0881402718a4567ec0d8203d01f8d6449,
  0xa1c434b6a5c2d252230bce22e4693089f0010b0b516018a42d560ca48e95ca38c70010b1898ac2d4580858c513e400638ab19491d2b94713e0008696d4b0baca70ca001460519995989528890d18e0005a8c2a303140050e1965b45600085858085aed2da91d2b8c413e002160440a10cd8987e34c8adcb99363e4dc239355923586fabe130b79ce90d2045e8bcbce6ec9a92e8d20fc002161652cc32c4c0008570b2168890d60183f1ec4e80ec2a19363e11c9a8c715827d58898214584b690d18432d7696a19e9517614f23cb803f0008582244506b0d81a6872742d45828c4f618af30a396529c065e737457a280ac1592a82617e898000bc9780ce29e950628008584f09b89f18a584b690d1965aa8c2541843297609f0009712914f1960021650e2d45828c0c218a258661485e0bd0658c50003146f8cc290b7d780cb18a001722e12963300042c5985968dade73a3146617979ce792e95518a00216107,
  0x51aac40d0881b43ec751ec358aec418ac0002084352b44e29c0042b13e0c426cc83306580509f0010b2168a305804e5608713e8742f34f630208431ec03462d894080040283519a3d67648a29007c4b0a29960766986a15649ce886396013e002168496306884f85e0c8185d981a51a88cc10e44347b04406210cac4d60da1f63a841abb13e0018c9980ca0ed118a30010b430066632a401606463027c0042b8590b521cf314e334860680c0199a701e05606a564a110e22148204a2c190319641f23e1a78860fc0c429942326c7d0584026a4b18a2b02148b515b970a04ddd72c91ac37d5f1e51304356f07e0010b015c322581f9d622d04027c201350926858a03d158eb8b010b2d5460628b917c5b486aed4a8400518c6598b9cb287e0010b1239485e030c6216528ebd976b8e17c2f80042c326c544f8d42ac9386396a2c0315d109f0010b287161744308a2b7c4b8600b4ba118e0001e83c75c27c988c7
]

private def stream1_1 : List Nat := [
  0x810009485157586683294507c4b1120ac07a0f18c99604a048001561a8938563a21580021642d0580ada71ec0cc2191203e0d821e679fb1010040e22d00a20d15099186dc9b10620d800216449057474c59853d1114619612c0dee231802e843932b7e22430c0044a29293128905186000350724322f80004c07811cca0990010b114a3910012667a3611c1b00042c85a1002121d4481783386669c0480d02b3972b18c34f0d821db73ac52022a8a94526204d8c84c2ac351270ac73ee8853099026000b094c29a964560001324b08331149a51de737313200215c2d1041bc1702104ac5e173cd3f06580983c644350ab24e8100085639f132298962506226712690179cdcc0980085831dd11601580021642d0a6136642248100082f86600ad35a702b958c604386452017c0042b0a01104f8ac06213a6419832c0284f8008590b45182c0272b0438a769e1783206143a88cc10e4694a410d0478021ac311a2,
  0x56709a71ec3f618c423db780a283521e0808e9e0bdc784f75e1bde788f7de2be078ce78628008570b46d91e728310003c458030c0042d69f3d4428053d87201181a3b27acc586611944dca3951f82e80042c85a241479e9108214f902c056c64e134e0a018c332914482441fa8a4661a82021e14000215c2c12424c500139c009c0c0078550a60fc0f7dd0d04045d0fc14022188346fbe79ca60260021602700ec9116a2e83e0984198b3c078421087056c88d70990fc0021642d0fc27c09a2e100208860ba78e21c02cac0580ada73390cc091488c80c8070ea0130010b6678666e0a40318ba0010b51c9f20580ada70665228903083f6322580042c85a17c0986c024c60d105e0c8ecc0d21d446015a71ec9581984308751a8907208045a20c560da5612c44b0ba172b2c0980024e4ea588c11d4ae8560008570b46d11e562e40780490010b21684943a179a788210c8b4f6095024068f49cb31621c35062,
  0x25e3fa5c2d018e1a8f11c10c4dc9d603c252091118656320fc96d134482046732e194070a298d156001b098b15670832867446890df83b07c090c80ab00018855a230760f01eb72632184558000ca1906350a6324f47f05007a0fe66b986e4eb06712919a328760ab57a2ac0042ca1d178b39484b23380016e208b6c6680085aa3c329c263218c3205007a31a853ac88744c97824976ae4638f13c87e0408cc0010aa14c1f82b03ced4f49a7321b68c5001380138070310aa14c1f81e76845c5d1160021642d1213d40280769aa3e85d1d188196641866da3144488f11a250709e93e40b18c9c20a00fc1e86444910c6304027b44c97a1d122ae65e8a11fc2c9682bc14c32a8716b8bc95ca38a100057cb616e5d43280042b768f3ddb3d176ef49dcbd4774f55ddbd673831c0042d72ce507f0c60010b46285e0c8875a11c20802104282c88662cf903b034228fdd07042624628008570b45008a6de1405d02c,
  0x9bc8901e4a747c2006a0000af2c01588094e7025780a1a400216cac3d20240582b10d2719a4d807c33c0042b064330d8408002016188cc0010b12199e03a01c1319c3b70ec470cc0001568ea209c22ac0042b8590b41703440d1042a8131422ac6680500ed368ea20189320c336d19e62c0d1ec69c214418664483484388a24ea3e218cc4761941d9891a83087eac414200216a3340d334f903e4760b191b19102185488d20010ae1642d08810017034a3a8742f0d210e22893a8f0cadbc678d43123087e0fd3d8b10428cf0010b5cc39427a3500042d3d220c429f2a140b4630fe69c4bdc486a1a400216a8f0ca33cf48851067c8160cc1980021688a24edbc1fa240ccd387e3947304f4678008570aa14c1f82b03e043ee76b0d0653aa440618c583a080eda6a4567de3340042b5d3321f7cf394c3280042c85a2244788b69b47462805188020f4cc830cdb4468851c27c81682c1982ac1d04043a1786350a,
  0x56aa6c7810c0013a8938f1274b04858008560f8170180060153f4ab3241c81d8ac43c4280042d44819a4d0801048f92103c20e00215c2c85a3f23eb3407c89033067680201992420480e4dd3190c418c161b54366dd11cac82cfcdfac1820221c814ea270ae9608e820c0020cbf6836fe20e41d7f3079fd39c20400215c2d1b646c6d2b55343c89c09a55cb607410100008c15ca19642007e0008570aa14c1f82b03dfa3e97910d0dacc7796fdc36c598b531813c5d87220dfb45c7ea3500042b0ae2ac6a44106c330660008570b21682f198349218fc00f2495490119f27c43b341a80f86a00085a4065602b362cd03303e4484040042c85a21c6a03e070cd12081e0340ae49b3507926107c9b24e1943388851c404002249bc3503383941e3500042b8550a60fc15811085f743410129c7e1bd0f46721202684476e118fc0010adf7c8e86a3f00042c85b38587408002015548cf10e3506903e6683480042d,
  0xe018d0db7209e4100001c404128cea070f286c8288347aa3888904224199bca666a643cbb24b608588820008584588cb784d85a8af1792e0c1c890008570b0069146c49cc6d91f1b447039105156ad5a99391148f4889044cc448ba1762e4bfc8280022c464ae26c20a000821054ae91cae904000c0dbc10f224000891114da984b81110013a8780f15884500042d2148f81e10e00103c028050010ae1642d324cac43c3b43a1a4dabb30351f4f63343f64301c10d084cd50d9071012504190b2363688fa9a2180021690a0720f111a3e0ca18c4008875cd041090c0010b5210809341c8850634f69e84190a000dca6303a106d88850000ca9e93d88320e0021642d990c2c6a00700a418c932b10e41c1c10d33e0b41610c8fa7b19a319146200210650ce1e5b737234688c4190a1460021683707887520a230d210832a1b21a00215c2d0580ac02b433f6c64519ec6681943cc947580f84199e21636c8d8da,
  0x958218413b2650cf02b9121102948b4ad763241d84b275e4580042c85a0f815b3d36421c34cae48287648047964c621486467e458004a178e08e59c9203d24c8900085b3791211210043a5706636406a3e9ec3f6cd0f43350820840e21986c9ed3d08321c002169054852b8411120010b64eb4010c0ad9a90e0010b5122426642184134393a08c0d0663884140042b8590b41903620a410863a53250c443d1d9e62ae1d9af43a1a5089b507406a3e9ec6681088510e078201119e821e18c88a7d2e65d5359040009a133918222000ad95a4dc9c0be90f001380038186150a62d10c0010ae16ba89c009c038188550a60fbee7aeed5e4434870201e5c5d42ae8e2bbb887a670c89dc9e7160dabb676e414000cc209380038188550a60fc34100e8e2ba1d3381a6799b52080021642d86264995cf3a3a21cd843b218875d1869104200dabb30347b0fdb3421c1088203c44619431a1b40e13c8200033e0b082065,
  0x47c198338b96e22dc450f91e725d6b1381720021683e086905d607916e3ce4babf2703d40042b85ad0d9a1fb07d0051223e6643c81e1af36405e5b1e836686c318f56382e46d11d236a694aa981343a09c2d81e4002799981724047a8008570b43306736286da01066382e410c921b446da91b553418c4d89a5304e0792d855c3a07900016e2004113128ab045c8f555c2e400080104b016113816e2d960aad15a2dc004f320c418000cc0ae6bc9680006e45a040022324a44004122c0021691a3d8cd04303e4844a40002b961286514920152788d00085a3302bcde1a40fa51334232002169194492b82082b034cd4e20860cd2742080085a7b0fdb3410c1059aa190580721b27a4f620c208008570b41f038066cd12082b0352b19a88810c8ca4e8a51f245cde4956301c88c9182320003286475c700051190012c4918b9530ac09991800123ce20ef95c1a557ab017245c0042b85a4381c03e66806815b35,
  0x10ae0c3f5204a104449b2584c552aba1843080042d20e198fdc9a3873741100a75a6541c945078869624962623015d2ae1063ec6fb811800004001a056c4ce21cb9592484449e9360287c0f992aa683306737837e4d2a332aab4930f50001c03927c1a4002168cc0ae34a53ca2448cd01f0cc0010b496a1d0d22e40d02b36a6ca5622003d23a49493110c4e4db351f03e64a83953419a569244f84c55607017200216b433d0d00f31e16681ca008210400f8d81b544805e5499667a4284403975c1e6630b910649c790b90005149638a5543b07900085646c8e8da536a54760b90010b45cc080043c89491a072cd0fd83e47ccc81e00a9386600d81b0010b4660571a4466513343f60f80db329380287900085a4b50e8691724141f3340340ac89335172002168391e4068159b536444a561fc44123a4931393c0945cb4167c1e47a83e21a8c9078830c69ec5c80085a8911f066079269078f50010b47aa24,
  0x39a3080042b85806e7002700e0621542983efd1f73b575efa61a3ef7602022ec35770080133413b678c473b267eec4319af036002664c70400021642d75006c470879587a41602b10ccd01f2240402ac6792d036002168201802019924278e0dc1ca1d4781a4418c20cec658e008040000d928402e1c0391f33e06dc0e0c2000d019e8661800021682b013020011f06692701f1291012b85c9c44f205c3cb1c07a88cd48630407081000095c19d8e4a939a0fc1e82002e6a45c8008570b48b01b1002e604002198874690691eacd0f61fb07c2186122420e300330df236369c14a970208841b357000e498a1a036002159c482cfcc7921918446c8e8da534a5498acb5942d8610000723e06121a0f2a22631271063c8e482c0392707900085646c8e8da05c061c0b7f52a228418f84f40880502132a7248e0635243e0003ae3501e404a9b3923b07c00092528c100c091f059f98c24320e64e21a0441e5aa0df,
  0x97f2fa60cc015c3687d4e95a42100042b05c0d1030a30010ac8220605e06c660a31573849699e03a0180c42a852fb9ebc3803600204002002678660008590b461192656ea0cf0879e66c06a0a31980b0cf83707887511b310e018c109c91460021642d198200678370720f10eb19446904348794226ce6303a08443c889742ea5cd390cc0010b4cf82b3d8cd0fdb433d033d1210e95c874850cf0002202103801b474d849a75c8443586a0f284c6fc9b26a4e957cc315033c0042d19e67c6602b1047b19a1fb4840e0213194221e4349b31be45041b6e1e43e878b975ac4ec66000100b056213b1e400215c2d2363686dab05342c4598b45ae37c0042d06e0f10ea3e4821a42121119e00215c2d33e0acf63348fa7ecf42420701098c9a30f29f44190b236e0c760f05903300000703009c8642a85307ddac34101175dc0c287b1001b8c20013d59f9dc0cb0d8158c20732718cc8d1840021599b630ed9103b7,
  0x9886f05d8f959eb385e8bb00130658cc52462ed4d8bb0008925b02435c6541e0f50010b4678851d80b0169986680f01f2421d80021642d3f87c811824112cd25b03e4483b00042d3d67b0118cf0010b4f488310a7c81602d6326619a03c07c909124b996c314000070310aa14c1f7e8fa67ac3498e2d40042b8590b44908911e22cf8ba86567a68e83240c0bc424f41a66c062b6d1062165d1f205833c5a8691e4a298c88107e0f41c9e34460903186432b368420008570b50e8371eac654603f07a20511a403c6788318641d4dc87c0fd1d8519582d097a4745a9011f660cc0afc16a000bf17f5f84040042c4e49bcbd8fb000e354d9221f00007d0ea97a3a8000790ca19d11a2407b2fe5f4c01ea002168cf0d23c98c83f072908678000ca19d11a249783c80042d43a0dd210386321e4328674472fe608ae1f4b616912b19e0021642d1213d4420084813841ecba6da214f902c6321e43386544912034a1d,
  0x72000610bd96c2f4003535141ac610008561e43383c8a40b80386433e2d62401c0d2c3c6f8bb9882a4542c317a00158a9b2442ec000fd1e0e485a80085a30803b6a9ea3504a8008561542b8ab9c26781301d9e4018139db3390a9de3bf77aefa6d9be1180021609303606c0042d07215c55b339c001cd842a83efb9ebcf504c76ceebda86e0e40042c85adb5b53aaa3a880d80b51183504a82c05acd0f603e106215124b7048659994b907a0e511a4035218c3208e10e0726d4ba1801a4328816920e40042c85a3505d83e668068da86d0d28741bb35630688428950c810cf4a236e021c358df9363e48c0950010b2168bd4482145db353e42201c8876de9007a8bb0010b2169ec6507a41188735c9001e0bd0010b5990cf0482165b2423e40e44536f1760021642d1213d52003d18a229b78791d82311d8bb0580b59a1ec07c215124b69722300042d1ea10821b340346d434a1e06ecd58c0850c8ca261463,
  0x101175dc0c517a1f8650263b67a0f188e056221911df0960ec4332912a000c59860743280042b42a669db3b7394734328c50010ae1642d761330131db3d078c4702b76477dd88863887143505e520a08e486317a0021582e026c40e382703001ce242a85307e0bbee869069f7c5d83329a0c18b12a00215c2c85a0c81a44b198ea00c0078550a60fbb57910d1e58801086722bc3b64021c42000856880424573230f62b1dc76d160420008570b0c432076c21e2b43b10800215c2d05e0c41b03908d02000ba838e04c2300085b320233a800e0741342a8530d0ee880056c7cef88608c000099c700e0600ec2a852fba1a0ca08c0021582f0634751018607200215c2c85a28c4201b0720c81b2371990bc4388c08cda9d536d43a880450693606d40d0183d864a240830c6191454520ca06c0042b8590b50302f0728dc6642f10e231b53aa6da8804a88a9c46481e19f0580b4ef1ed3f6cd0418bd4480e02123b,
  0x56184d73190700b00042b05c04cc30740580600398b1950aa14c1f7dced4203b686915a6a3ef0260021642d074d123eb4e3d821cfdc0105869a959e811420c2102107c890303190a00f511a2a0c619289b72a14720a28f15ae0b00042d1b41002204243a8902f06a0c1428e40d41e344dc82d70c6515b9042000844c5a2a0d61a83122443b148320e41581246d0000340acc59c80801790e83a0010ae1688210033e678bd0c03b01d4a10580b58cb4e0a01acc4a113983d20b3f30bd061fa8f020420c6d0db23cdb9cb0631e2ad4160008570b48a50a1b647878aa85aeb54530f00010b4118249e2615a71890d60e90883a0010ac764a10580718c83d0a0315118830c70d9d650a2283f88f11d5503b00042d046091a706b1a80f42822375818c76000436c642002c43a7202f0d40000fc1ea3f18a002169fb3f008c5e8008570b44ac08002ea0e382e0262540042c12ac580c02700f0aa14c1f76aebdf4c34,
  0x99e201151e834d148320e409330c938a61512c4108008561c41a0240420f667ca10c01ac8a21b1b64741fd200420004008845411c1e83b75c185b93620c40f4001e810133c3006b4361401ebac4461cc1a0008590b44488f68822c190008570b21682f062020e3ce003001cc31c483f3d4131c53b61a83788f11ca40160008560c81a03642a06c0042b85a06c2a8540260b01a0366d404c0042b8590b41036a6daea8170a1a3aa1843889114a3d1002c30c0a4038630c80e8f634e390214418c607d10e83c52058000978409768743503e0003367a82c0010ae1642d05e0c40434d9c00601380730c6161542983f3d4134343b71744788e3bad2c15c363be1fd9107e3c60f44c84e110eb91286004000215c2c05e0c68e83930c23c0408b9eb3d0040008590b44909308c2104ad1d9e604dd401804e01e1542983eed5d7be98682022ebb80401f8650130010ae16093872fd01802c7600801000042b0fa1fcf0,
  0x3be064000190060140985b8a61582c8320533800c02735f0aa14c1f860ed5d7be99eb0d0108d37c86ee2e81a036ee01602d0260021642d0420ec2e81a50c1bc43a8f05a002158599333cc1707d042000e01c20c00680042b85a04c2d0580b80c80d82c0353800c00704f0aa14c1f7e905e183b575efa67ac348ba0d1dc0217c80ecc30ca3161f9db4187ea20040bb7204db5d536a3bc4788e08305a101c2c5599204c0042b85a0b9f13e342ada9d84cc0760021642d91a098e21c53b61a83788e5200d00042b05c1f8220ca0a0880d20240010ae169b235eedc313b6366098c582e42adaa658210010ae1642d9a4ea0e3d096888741751d44021c20186316ecc0d1fb69c7b01a093686085d1c5410133a6786b4361e1039b3076091119fc0ead6c7808307a8fc0d0001f43c5cbad62760f40042d6db10d478831140ec1e0730c941d0b8340010b04309304220cd308099e18035a1b4223141080004284435862,
  0x11a8e00c0530a40641489051e1958ca0f01e190fa0210283a5a3aba5725109c0b271231c13b9d2a251ca724604e00014810022c64328613ac0840680e05a641aa2ba09c51277b890c40a40042d6bc638ec0670ccc650800f05075831864758d501082b09c0b47b8295a8e255d1f4316388a082c56073c770290000b01a39c2b0564aa263058000a514f29c9241a00015e2a95e82d0000b49b04757a0b0992f92f844cbfa6e058001cdaba2640b8001361c4af15e82c15ae70a714f294b792510905a000ac1592a8bf932113058000a19447360ac0042d1d21500a4e000d13ce8286574aec3294455c31d1408165c4d82382747ce757d95128e5f0b8b75052000a915a2b09801380085ae59ca14404200215c2d2423606cad1032000f71ef0280600042b85a00c029929c009c0c00730aba61542983eed61a4f58b66462e88c06eee21f82b336115db23276e0642a05a8b46d4da4f30ca7340380085adaa1d086,
  0x436198ec03d04e18d3d9271ae3596303e0005006893e1682fd0cab01a40f4003c76aa0e1068979ba4f8a00d104e00215c2c85a2484488f8b60bc1b027656ea20780489c1682a05b0047f82bb501282351c4ba0a41441603b6321e4328673ac7600683d2424806b2b51a2a6c5b0040000f9d603d574510a0ad056a38c1e80007e0b4e783d5884c8a19a371839c1e80085a510a083d5a2acc7183d0010b034a03512d149813211c3a15bab357a2c41f8008570b048030330a24068693a00f95d2b9282510592b007c0021683e1d039d5e2af1222b8a0abe5a42a41f0003467d49809107ab055e38f1640f8000ad1baa6c1e8008590b40780a0167f0fd1d63b0240320650c6199aa20801813815b453521a4e7a8c71837040b834504dc9910058e3601d94a29e5412503b000b656d968076000cb99802003ccb1d83ac138330634100b0004e004e614c340f00809c0042c85af9e7880689cd782c858370155a8094,
  0x1061b46b0d8240a684d09b23e1bd018660e539152ad725c3c56c05d00082031ab5272e69570eb0de0024d8eb1feae8368008570b42604763887c0780b0d27e0eb21b1002203804395a72d170509363589029a594b2c5b05d0003ac72a9554c4902800085a7384008895c1259a80b03e039d71cc6927582580c1a48b997bac3ee18c418500cc154910d624aaf824800704e00758550010b04388a9c926c6b0d71b0a48280000a414423bae6e2d980780b0e4758e5815018cbdaa04a0c683c2480085aca1191ce08a2002149d08c0021642d0140418e3340a41151c33510e024fd9d101c1a5941cd02e7dc45083948d88390440010b2168861048c917b280a211443c9d0809f4450440ae1d9ae1d804e09c0042b85a1081803545e9f4ec00a020c70fd80d7581109394007a344348b417eac0220008563586b920536a6963146168b30220000cc1ad088420001b41f0570ec1f0ec21912f374a013e1a210000211,
  0x4220d43f00001202cd407f0010ae168353f8200440d26a872c061950868042849b1ac4814da9a5942d81a80085aa153cb5f0d2200fe33201202c21c9c4001f80042c85a8e0438740fa002168861048ca574a708a8443b00085acd40480b0e015e539fd1009081c1a8876660e700e0207ec3a00085a73c34a1108a8c99a04402013021b321002206927d93620c7f82e0e00006b0d852aa589904c000dc10b8720880021642d04e1102b85d3b129c401fc01202ce11ce01c21cd5a3808e130d40270010b21680a0207099a05166a8e0070873f61740042d0887602ea380a4c700780b3ac6acfe0471008d90fcae0941c10da0f39610c319956a8030220008570b21688708c1742884566a1080480b3a21a4e68741ac4814d11f4068661c87001c7582e8000e670a4d0803ec20c4506d6a61d00042d01c030e71fb3ee220368830e600215c2d668904249950bacd40480b39ec70e106909e0e0e6a2e1007d8fc08a,
  0x39e1a50187e0e6004e6b1909212ccb22e1007d8fc08a1061b46b0d82404854d06f134198394e454ab5c970f15b01100042d0ce1e4228100021102704c664200440d24fb26c418ff05c0040042b324738070803ad269170630cc9f6478830e63589029b7004c83980002c040e69c40ce1f80042b85a0c040b2b0a21499a0103b01f98c8790ce805ab04e100cc81800085a03c059d63f818c402794fc1983f0008590b443082a508999404509a21d01a310d32b8441d810a210278008590b4cf0270f21f8ec0106681442288110e7ec3e335038038f604f0ae73c380690ca86189817758d48250be04e0018743b12e1fdd38380d2200838d242413c0042d48413c1c3ac3fa4524a08307000215c2d10c2082283345e9f93eb28114038429401a24f85a0bf17cc615807c0f80024d8d61aeb18428002803445a0bf5602100042d45e8e0430810010b2168670ec1f4288526680403f08748211c3f9fc1012ba53a13,
  0x89d0200102705e0d8ff05709e0c0438153b002826b3501273c34a0308acd00b010398648e200e0ca7580100085a144291986328c920b340f211c0b010346110400884facc04184d0d27108384d0010ac3384d2424806b0655603454c0b109a00093d261deac06093057419c0042b092484900d656045c68aca16213400127a4d48877aa7092002158440d27124a065106228eb04b660035a33ac0e5370778f3578e3c900d626ea6c220006cad90270440010b40a85108a13501a4295c2000a8008570b59a2324821102904702a0280b0106321f83c8670d32b835a8b4032804008a09326dcc9212403589bab0534b5c598150010ac778f3578484902b0092002168750921bcfe0801112ba56a0302a0d40a80001612ccc08839c1d4000790c6c64eb00f0de0000580966012c0036639e1e40481551672c418754f40540019239c200444ae95a80ce201501873c399f71a420ce4a7a0c61240042b85acd40480b,
  0x858c8d17010094c811608704a0018a8140440880042c85a0dc23c3b44421c32065522c704001164008c0021f0ca185111d6094071b29cb0c4088004f1046988c38610bc0dd0f81e0010ae1642d3701602e44c6bc8280d82f99021dd1b0a9e2200414cf02a14c292326d61c4359cf0280743c06339a6d80781d000a2cdc883114034141ca6741900fb4603a00216a426d81383244436c0540001d04c018ed8060001582ca0a01200215c2c85aea02d85a0a800921cf3656648cf43110ef9c179fe0ae025d1b0a100208e700a0a61499a2414640580f04739e1a4061f737220c450790c6cc1b89d60e4089a3002000094069cd3941940600085acd52100e09c758318646e40280042d01214c29334a509051901e08e73c3480c39c0280b07e39a1e422009000200440d209602c31a7b4f420c060006a89f40608368c02c0042d33e02c0480e39e7eceb0690c619101845a508c9b904e44a1f8398090010ae1642d,
  0x38803c0042b06c1801e01602ec8cc744f41e0518c880066854fb81f10622a6b38b714d505c0f728818d5a0170010b4748e85b0b549c01f000760303194340a00f9f765e20c4504e65c2019184401e790eb0636a80ae6b06d1d23615400f0010b4e20440c6d526b4e41d2b5dcb13808800215c2d088484900d956ae589c04400029c93d261d6aad572ba1701100042c85a21c4481489e72ce224103807ce544d32018da882b106229a2cd61004c9cd9389d43646c2a803e0021642d39e050c58316bc21d2084708876035860388735b300f110228fc8310000da67880110c8e26b6602007c06861388724310440001ac301c439a0441b0008570b2168663b008c40323020c80438889ce8b2268830ce11c909201b2d99580651dae40188008570b216831522da43084e41ec666781105024043b2c04600215c2d06c06c331d803c08c1105e0d4a444002635067008822000050e581c03e728f406505073413000,
  0x10b4290516d68c81100d9e3322258663b0078068008590b40744b0cc7600685e0d4a444002601ec8c0832033821c23a4101a0024e037338044078008590b4e781401ac650f8280220dc23988312904218876d2c804000d0010b4328615227584001c04c189aa02801a660068008570b017cc87ce0c42f06a01e198ec023100c8c0801664072c4380e89a0380042c85ad7843a4108e03c0b823100c8c08016
]

private def stream1 : List Nat :=
  List.flatten [stream1_0, stream1_1]

private def exports1 : List (Nat × (Nat × Nat)) := [
  (1327, 0x80000082800000000, 0x50000000000000000000),
  (1319, 0x1000000010060000, 0x4800000000000000),
  (1322, 0x3042000010020000, 0x40000),
  (1321, 0x3040430416020700, 0x800000008000008),
  (858, 0x40006000610000000000, 0x21000000),
  (163, 0x3000000047800606, 0x800000000000808),
  (468, 0x3000000030000000, 0x888),
  (673, 0x1b041083807000600, 0x81808),
  (796, 0x9b001097800000000, 0x1800),
  (516, 0x130010d28ff000686, 0xc00120400c81908),
  (855, 0x97009092800000000, 0x2100),
  (834, 0x3040000000001002, 0x4800000000000000),
  (466, 0x40180000, 0x40000004418000000000000),
  (41, 0x8003e, 0x1000200),
  (543, 0x1001000000000000, 0xa00),
  (578, 0x0, 0x208),
  (744, 0x8000e, 0x8000000),
  (461, 0x40c0000000000180, 0x4),
  (857, 0x4000c000e02, 0x100000000),
  (354, 0x800000000000040180000, 0x2000004030000000000000),
  (258, 0x400800000000000041180000, 0x110),
  (784, 0x42900000000000000000, 0x80000004800009000000000),
  (671, 0x80800000000000009280000, 0x120),
  (983, 0x7008300000002008, 0x800),
  (200, 0x80800000000000009380000, 0x0),
  (609, 0x7000478000000602, 0x800000000000800),
  (398, 0xe420e208021000000000000, 0x80420000),
  (453, 0x4008000000000000403c0000, 0x4030001400000000),
  (245, 0x70014f0009280602, 0xc00002802000901),
  (415, 0x10009000910000000000, 0x8100),
  (525, 0x8000e000000000000, 0x10000000000060000),
  (559, 0x3000194009280000, 0x40000),
  (263, 0x8000000000000001a0000, 0x8000000000009200000000),
  (164, 0x1000b047000000000000, 0x60000),
  (207, 0x42000000429000000000, 0x10000000000000000000),
  (208, 0x6000000068200000000, 0x82),
  (223, 0x200000c429c00000000, 0x4004009c),
  (229, 0x5000000001080000, 0x2220000),
  (271, 0xe00000000, 0x1000000000004000b),
  (294, 0x10013001000000000000, 0x408000000000000),
  (338, 0x1000100600000000, 0x4800000000000000),
  (420, 0x1000468205000700, 0x1000000001000200000a),
  (425, 0x20600000000, 0x10000000002040003),
  (155, 0x1001700146860d088f00, 0x40001000204000a),
  (150, 0x60600000000, 0x10000000002000003),
  (71, 0x30c02000200, 0x10000000001000009),
  (157, 0x8180c080c20, 0x1000000),
  (161, 0x70000b0c060a0f00, 0x80014000100000a),
  (156, 0x90800000000, 0x10000000009000009),
  (366, 0x16001002c00000000, 0x400000000000000068),
  (375, 0x1000100010001002000000000, 0x2000000000200000000000000000000000000000000000000020000100000000),
  (243, 0x83808080000, 0x1000000),
  (387, 0x42100200, 0x1022),
  (122, 0x3000190806060f00, 0x80002020800000a),
  (175, 0x130018d28060e1700, 0x4c00100409000008),
  (212, 0x7000000006024780, 0x800000008000000),
  (318, 0x10013009092800000900, 0x400020429000008),
  (395, 0x130010d7806060700, 0x10000c00000009000068),
  (510, 0x130010d28040e4100, 0xc00900209000000),
  (295, 0x130010d6806060700, 0x10000c00100009000068),
  (224, 0x800000008080000, 0x1400000001000000),
  (421, 0x2442000004020000, 0x40000),
  (109, 0x30010f0406020200, 0x800000a01000401),
  (199, 0x4080090000008820, 0x100a00000000),
  (221, 0x500011000000812c, 0x400),
  (428, 0x82040200000e, 0x8800000),
  (118, 0x70418fa40602210e, 0x800000001008680),
  (121, 0x8093e, 0x0),
  (443, 0x9000000000000000, 0x8800880000),
  (486, 0x20420c2004020012, 0x4000001040000),
  (2, 0x0, 0x404),
  (276, 0x2440244000000000, 0x10000000020400401),
  (355, 0x938, 0x10800000),
  (385, 0x40014000000000, 0x20000000000021400000),
  (227, 0x40014000000000, 0x200000000001600000),
  (307, 0x200a000000020000, 0x81800000),
  (103, 0x30030f800602098c, 0x800000e01000601),
  (187, 0x500053000000000000, 0x3),
  (297, 0x240024220000000000000000, 0x2200000000),
  (408, 0x8002c0000000000000000, 0x1000000000003400000000),
  (202, 0x420000000000000042900000, 0x9000000000),
  (151, 0x42900000, 0x2000004020009000000000),
  (166, 0x3040000010020000, 0x4800000000000000),
  (158, 0x30010f0006020304, 0x800000e21000400),
  (94, 0x1000070006000304, 0xe18000400),
  (152, 0x8024, 0x40400000),
  (189, 0x20042100000, 0x102000000000),
  (107, 0x30000f002e120304, 0x800000e11004400),
  (17, 0x30010f002e124304, 0x800000e51000400),
  (171, 0x1701104e000000000, 0x408000010e00410),
  (149, 0x7088070066000308, 0xa00000400),
  (159, 0x1808cf000e00030c, 0x2400000801000400),
  (185, 0x98014b0002024306, 0x2400000081000c00),
  (194, 0x10011041000000000000, 0x100000000000000000000000000000000000),
  (195, 0x800090000000000, 0x10000000001000801),
  (197, 0x1004800490000000000, 0x4800),
  (205, 0x40000000000000006c20000, 0x40008281080000),
  (170, 0x1001000000000004, 0x80100000800),
  (251, 0x30010e020f00030e, 0x8000104000a1c01),
  (257, 0x1000100010001001000000000, 0x100000000010000000000000000000000000000000000000010000100000000),
  (266, 0x170d1000000000000, 0x408000010804040),
  (262, 0x42041200000000, 0x4800800000000),
  (4, 0x0, 0x408),
  (279, 0x40000000ce200000000, 0x10000000000000e20000),
  (64, 0x30430e024700090c, 0x8800100002a0402),
  (182, 0x10013041821000000000, 0x802000040400000),
  (209, 0x1042000200000000, 0x402000000000),
  (184, 0x30020e020f008904, 0x8800082000),
  (191, 0x100a00020000100a, 0x8000000000),
  (222, 0x10400e2200000000, 0x10000000000020c01),
  (203, 0x9080008, 0x2),
  (162, 0x60204000000, 0x1000000),
  (241, 0x48390e120e000202, 0x800800084c01),
  (233, 0x4019000000000000, 0x4000000000000084410),
  (206, 0x1084000000000104, 0x800),
  (180, 0x840084000000000, 0x20000000000000002840),
  (186, 0x24000000242200000000, 0x220000),
  (193, 0x9810880000009000, 0x8000000000),
  (56, 0x1001000002000004, 0x8000800),
  (201, 0x2020216, 0x20000000),
  (188, 0x10c0000000000140, 0x800),
  (196, 0x4c0000004000000, 0x80080000),
  (57, 0xd080e02030a, 0x201001400),
  (7, 0x100000200000c, 0x8000c00),
  (31, 0x8010b000600000c, 0x208000400),
  (26, 0x90800000000, 0x2000000),
  (49, 0x1010800000008, 0x1000000000000400),
  (35, 0x300300000e0080de, 0x10000001000500),
  (25, 0x20400008284, 0x200000000),
  (18, 0x1000100000001000004000000, 0x10000000000000000000000000000100000000),
  (6, 0x10000010c0000, 0x104000400),
  (23, 0x838000000000808, 0x100),
  (24, 0x808000000000000, 0x10000000008000109),
  (32, 0x1004800490000000000, 0x48000000),
  (42, 0x6000600000000000, 0x8000000000068000000),
  (45, 0x40016011600000000000, 0x20100000),
  (44, 0x12021000000000000, 0x1100000000000000000),
  (51, 0xa40000, 0x100000000000b400000000),
  (40, 0x10001000168390f00930e0e02, 0xb4800010d),
  (43, 0xe0293060f04, 0xc08000008),
  (58, 0x1000048380e02110e0f00, 0x10c4800800f),
  (62, 0x128110ec202020800, 0x100000012024000080),
  (3, 0x10001000000010000010c0400, 0x1000000104000000),
  (60, 0x10420e9240100000, 0x10000000000014000082),
  (61, 0x30478e12481c0600, 0x8300014000007),
  (63, 0x30478602481c0600, 0x8310114000007),
  (65, 0x80008180000, 0x108000000000),
  (69, 0x70440802090c0180, 0x800008004000000),
  (84, 0x21012101200000000, 0x1010),
  (79, 0x401a00000000, 0x10000000000040021018),
  (108, 0x1f051000000000000, 0x5010),
  (92, 0x5000820401080300, 0x400008a),
  (75, 0x201a00000000, 0x1000000002010000b),
  (111, 0x70412c0a490c0d20, 0x80801000400400b),
  (115, 0x7041240a490c0f00, 0x80801810400000b),
  (117, 0x3000000a090c0000, 0x4800008004000000),
  (124, 0x7001240a490c0f00, 0x80001810400000b),
  (52, 0x7041261a000c4380, 0x80800204410100b),
  (126, 0x88200800, 0x4002),
  (128, 0x80000410c0000, 0x800000000000000),
  (131, 0xea200000000, 0x10000000000014000082),
  (132, 0x1000b047000000000000, 0x7),
  (123, 0x3041268241040300, 0x48000000140000c3),
  (55, 0x170c12406410c0000, 0x4800080004040),
  (38, 0x30210602090c0f00, 0x800010104000003),
  (78, 0x30010e02030e0700, 0x480001000c000003),
  (47, 0x70080e02030a0f00, 0x80001040c000002),
  (125, 0x81000008800, 0x8000001080),
  (0, 0x7041041241080000, 0x80c81a00c10500b),
  (74, 0x8020000080200000, 0x4002),
  (110, 0xe0082000e00, 0x210400000008),
  (72, 0x130010c2810060000, 0xc08000008001020),
  (102, 0x170110c2010060000, 0xc0800000c101020),
  (10, 0x6002641200004000, 0x4000000000004),
  (9, 0x60800c0041000d00, 0x408000004),
  (11, 0x81000000810, 0x800002084),
  (1, 0x30210000010c0500, 0x800000104000000),
  (8, 0x100010c0000, 0x40100000000),
  (5, 0x2021000000000000, 0x300),
  (20, 0x6080050241000402, 0x408000004),
  (28, 0x30200502010c0602, 0x800000104000100),
  (29, 0x70000f8098040602, 0x800000240000880),
  (36, 0x30020000100a0002, 0x2000080),
  (37, 0x30024a1000000a02, 0x800000120),
  (53, 0x80800000810, 0x108200000080),
  (67, 0xf051cf1810062808, 0xc0800044c409101),
  (14, 0x8080820, 0x40020080),
  (12, 0x70210f00010c0602, 0x800000744000100)
]

private def stream2_0 : List Nat := [
  0x386140143ed29cfe8089887ec001dfbc0782fd825ade88a70c448287dadd9fd24b08a0e57314e0a0044c424b000efde08063c0b96229c30da544c40118fe538403f354af44424710360307e8fc18d201238591ae92d258005a4b082bc80000efde03c10fa22df898888a70e3bbee6bc0a01547c0a4194a894e2fc6181c80e3c06a0c58841181664030c5ccb08889151b491e3f800780f063fc655cc2242c8550a08ad713f607320c4008a902620c5b5e022060ae96301c0f98f4827ec001fd484903160c602003e6624080077ea84c902803f160c6484000f04f63ee08316241800782780bc48179e17cc63ee67a200453f663c08ccb99810807e40188316c146b8dd606fd80003f904081fb3f6000f04c418b0312095cb051c2360632539040006b90b607208003bf780f04458280540b9f69516ecfe8c598879a0600884207e58cf629b072200452a57e62124047160a3f47e0d748f204000e218c94627480,
  0x29cdd8d23ff828440899061d04f49f2803da4649e80078048499a003e83a0d20001e24d0cd00078277c208ed4e27fcd218f318668e3a9a130ffc7291021a948830af1510560b9341e263c002654a43112900001e04cae271000f001e2a72bcdd9f980f130631ff9de21e44086830086ab80aaa352503478c1783a4ed421ff000f00999215083c4004350be0f0c615e01e3b4003bf782099fd01f90863150a2b0501642c29a796a9daf0113ba610453ff3bc43c880d91c80c13c24789f1fc5e9954e29806d8bd000f005e9f73f44cc90134832a008c8bd000f009d13b27c3c4ff9f81da4d05e8bd000efc7f0f74a89e0003bf508a04548b64a89f87b8bd4f02f4003bf78065d8e03f3f44e89d93e3f07fc9a0ed5087c8548bf50245d3f25417a3dd3c47f0007dcfd1203f4000632544a62dd3800077ef01e087d112114168287e284115a1e3ba1282c8305c8b98ef08211865e0011021a365381dd000efce2445,
  0x7e6030cd137006001e09df3ba43550a522580004508c3bafcd508ed000b85131cd130ffc6cb0360445c6080077ef01e09880a063da208a182a9cef3767e600c172711da63115bff3fe1809385821e441490154ca3598e1212664809a19a48890c1f8b413e2d8598b03fa9ea17a831782fcf900300051a27919242481439272588089380028c4ac9520428c0020b9f827c464003bf6ec00d4d1c70ae158792993a40b49d1a489f05cfc0281d07ba0e9f13e42f0018000860c18e14e02a3c8003c1078a68e3c3527a8ad3898c6843c89d1586ec691ff9f93ee440830c1244465400b4182001e013e2770c49d00077ef01a033f7fe4408310d232a84cd830794078cb9372424cc9a27f2447ecfe0f21e4001dfbc001a6549b9212666689a1204fea08911191627eda4b4a3de94c7434b1ee311a63112320013299481a4e8fb9372449fc9b8002744f93f9f82444e80041427c7dcfc8ec4ca001df8287da105f99d2,
  0x1888ec6d000780f045e8893d6f2c1da8d86ab99fd1880aa044de94e0602f4003bf8ca1181d82f2a00b8210bd17a0023d27139c540a585e01a0314f1a1020540003bf0703b4171dd8ca7882347a0747382f29e046041560ed000efde03c1112f2cf598f4508b42f06b336c6112030118210608d861243880a511f68ec6214b29203cee80077ef044008a31876dda827060ed8cd98f76eb9a0c0118f70481a3d10c80b1259b90bc4b13830c60a428c78000aa140e699b000abd5702331e001e03c151a2f5fd0891da7ac2303b37a1782aa28316228062ae2589c1863052143b4003c11b035d8292c000f05733cd0a0154c41bd022f4440224118210608d861243880a511888ec568af4ea3b40030360043860800783194f104605e6f4eb0551008b45e80077ef01e0a4b110780ee08208a0e444bf67b012c5e8036bc0440d9632ba0b81e00f5246302b8650c03b5158c13bcffc6c91025843c9383021a10d50b1c,
  0x7a51d876ae40500b9f6b767f4b346d2de3b812c420872f1124f244a08e11a280da000138249781da001e03c11122306d22a0bc1c4e20473c021043c4b18d139384244a02c06d00077ef05678d81fb090899e05ca210608da000f058530e1c43600022744619060800780f044b4758eefc5e94768f2124019b75b412c440bd08a0e5734650aa140448c1078a34debfa310044b194e01a0c1e89ec10000c003c1372c61af0111827b0403d10305755680e1085f1f98c100010c182e12985386086662e6144201001c654d4080182001dfbc131803c0817c79a658402241183046c30921c435f10fb1888ec60800782b942f98c374cf4768bd1b5194f10460851e93899b45a200cc0150465945e80077ef01e08893d6368a828d37afe82f228316200061980269c4a70281b40001804629d0d408b182a0001dfbc105c0f8c7a2845a1782819b448c60180461182100894c182ab4078d81b4adca5b091be4392d0fb,
  0xc6781e70840b2161119820bc604003bf782f49cc002352b358d88c0500b8d31ae30277823846566781f408431863c04981000f04ef2b43c021cef000014020d31a6000efde08410726c83186858889c0c42b0c01795a16e8cc774438fd33a9592c8cd7d89a0ef00060ec046b9dd000efcc08450726bc3186858889cd8018534584389b360e3f489a563020006b8cf4808fc8a1b3000f05599e010821cd098f30207807161302000c781e01c0240e98c302604000770d088cd080077e11c17290304165110630ca605071b3342f31843de21235c7e248302001df8d96023f48a9144a0920561a1000698d181231e001dfbc0782fc46d0927fafede94761dab911502e7dafe9668c1130250461e45bc11c2305d0bcb94de85f7dc368003c11826dc2c9c408e780420872cb12c630e24b29452a0a8182000d31a3022594003c10bc17567a271b0540f02e51083046080008a0e489c35836540003bf782ffa3bb47,
  0x5686c80c0633107bc003c13c0771548470820e4c080d5686c8b096e0fe18c3400401cc554d2cf0b2182331e119a9a5343ec302001dfa5660e3f4f080077ef04f784708c785599eb108cdcd09b01b503c0e0172a862006863304f382c8da000efde90da2a8030069820b288831988024450d1bde1f830c7ea3646a91c568da0003648a10948092053114000efd838fd22893d240ac228001dfbc10520b01680401c00566b1b35c68c6d01208e620f0063364f3a2f3396770dd9e0d649e368000da81e550b080d3de001e08da516780f588410e6855a1b00140341f95a1b4001df83936418c2b988360060b0a9a366165838fd2269586d00077ef04018da6327b82684c090604f19dc5560a01739f0086b9e900259a21c421e47d611c2345156714807a9b31818001800780224c0981000f04251de564fea1c1ee000efc270490500b8d71de000efde098181f039e2154352b358d80d01805c460282c2620d7047,
  0x44018af179768cc59907330eccc1100077ef045c3fa3e2b9017443170001dfbc16360a017181294f49bb22a8ecb34f70b30961a837a2036e62046059022710fc8471087805c0007822cc460985bc7902f04708cb94dea9b0befb8c6081020a885980077ef04a82e53c07ac4208716617c2f18c446b3c08064046360a69881fa0fc089bd344165ef0bb1682e1270b3000f04db8590b07e57344b18c35528a4f4a02cc598003466880e81e01c608fc80008a0e4a73f6022178c42cf2a0360a8000782c6cbc04b0d41bd6f1b73105e44605902208ce21a308e210f01ee000efc1402a81e018a4b99302001dfbc16327b8f884d098120c0acd6366a4ee2ab0500b9c433610e010071ae3de7915984601ea6cad18c8221806d2d41023680004d09812201c0e2f07c4003bf7826a566ab2710cd84602805c6b86d18110821cf7ab33e262031bce446178c08007820480b818346f495a00908c631f41f1000f0422839,
  0x8402b8003c15680340518b0b01642f2eb5360fd1180077ef040d812308ad03705987c11975049100fa03bae97de3798210a80a9dc7e09c840888003bf3111c40d8121fa3f1612470b2930c58d715c001df8630d02e0c400f0260240d96108c1394d9640bc62c062ce1091c47e8ae09c000272ce36086806080316166260ae4449612b10909c0006cbe048e4451100077ef047e0c348e8d8568af15c9d4570007e913485202000f04228393dead0d91aa03618cc41ff000f04271880c66bc1cab33c0368424110922002c0598e476cef0c35f2bdc821ee001135f10e53bc0000980f2fc368003bf7820215a0475667800908409c1602c9b089861031c701863f11b2471382b457a7509c000c64117d22005c00077ed782480f2fc18e380fd1863f11b23548e2b427000822630403e942e124000da7e22e02484a3bc138f8822044000270498ec5e20781900cfedda3ad742e65be360790138003bf09af4a07819,
  0x4fca034925c4c17692e000804941421e64a4920c22543d57613025ec4c9780024a3bd8a124000a214392423e308f98c2000230422c25d41b911000782e611140f44e55155a235667acf043303462031a2610838c4600d015170c5ac32fc1787180077e31c7e0c346c89c003c15680ec718e30007b8404111b404c04bdf30c898003bf11821112080822368098098e91b561ac22be1dc2f06e7de37871b0449a424850fc4b438c0043e42f1c82c2240001141c96136402031988446001dfbc18d71b0ff9eb3c0acc2715401e55cc60423b6200d3be503c060ad18886818cd946e30ae89bf3a46fe2b87e8fc1863151b09c44417cda85846a37085a7748a405110007828c880a724ee37111000872fd06e4054a04045700009c6c8571ee1010446d013012f7cc284e0008690c0583dc001dfbc1108230f70ae4468882303b7d0630078130131d0af9850ef0ec2f0803160356106e7de3798210a80a9dc7e09c,
  0x116a2e0c31c6001e09ae5680c4de8700e31c86e8000b0309f085f8c31882003b8c83080000d01c308d70c78c30942f8c7000f01e087e6ec5e21fc115682e04003105ef8cde8120ee18148a1636d18c63800782128610c73c11641c8828b0f846100078222208ab417020017a267c22102fa2438231c000c208a0e4ffc2b534208c443e184001e0c333c07ae08ab41702001da267c22102fa24382308003bf7820a0171ae09438de931581e2003fa8a556552089ff6ed1ccf02b33d61001d81303462031c742be5e4210580ee5d4c300d1ba888638fd1f88a5262367d04248509925c3093bac21bc3d47b0f4406504798ee1de3c0fb0e7262a184c8001dca1c770004024a0a08f32483b9431362627c87a8001ce3b8fa0ee0010f5f00de2149546e80077ef047e0fd18e8d9260991ba424852771bc3d47b0f44064a079929184494778f05127d88f8c2000f0097a012424cc9a9421e64a4611f51ea4c9898f5,
  0x2b4a3421846094620f78633d631cd907730ae89bf3a46fe2b87e0c346c2704e8c2184002312e90be31c003c10b01dd1a90b1b89153b901184001dfbc167c03c082b3354114f62b4680d09a28b9170569468300947fc5c80068c2092aa571b82e4003bf1f63f061a36170001e08498d4accd504507203632ab40fe221f206b3191a22b8770920003905f0ca6fc3580001e63035bcb093184410880bef90248007830445c0807cd16424c291851900400a01a118c416b3c90f81f08a5d6f883b8e530c9686b3f28b890c2f8841722c487ad848a4487f260092001dfbc105cad1f304608a1c0e09ad87d1c8c20778b6fc0610000be180df070000f05f09ee8b017c42039382854249eb4481623200808117c2480078231cb59a7100fa5f318b1846b835c6184a17c358007831646e808014f8cc41e40d6228e38e330c1c02f4600d6001dfba26fce91bf8e78b838c618c518817d188e3000efe1c8841863f17c0e7,
  0x742640ae080072f44f0099000f058c9f109a130240992c0e7c02178092aa4440ae31803c082b33541141cab43c80205c8b87965a45888a7c443c88420092001e09ec16210c251880c6a480a31c0b08a44243a162001e03c112c0e4ad28d094620ffc35060f84f6080172001e08ae7ccfa45ca8d852f2c61008015190be0460c01dcf245f15c001dfbc1004ad0230450e0accdb1bf35a36a1f3e5308e89bf45b748dfdf10e711485461000782ff9f09ee68e1243585f1080e50ba155667ac2c0da8c455c2303b07070a32463172001e0880172ac5f29a7010028610b87965a421846162128571880c62b80017c8d21dc5880015c0e4df8601982c42c8585d62b8000801047186e9122209612b0b11b89112b8aa162001e0ab33d631c2c07730c331d137e1ba2b8894581c69111a10815c0006b080104c212c0dc15495c7180046a8d8840dd0003304025a4ae4385509e48a330003bf748dfc570ae000efde0bc9,
  0x16044cc1800a0b98238463c07ad4d8848fa31c003c11488b5f718c3761402a9bd0841045c94d3d6fc06125521c4306fa494b42c052000216fd51da3815e308003bf7823f0630fd18891d1c90e4762b457a75172001e085218e330610650be5f80581129ab38c00420a07b0ef9e8173130423f418c90539275148290003c1456b942c8455cc330003bf7821982c02a1845451522b5c462c6305f0185f8a68d507e2c54d9c81c40e522c07184001e09b737a17c231bc3d810463800782c1515ae231617c0617e29a044211803d81408530c184001dfbc12f012d6f3d036f114143ed514c55bb3fa15c200413ee8f011c232e53d61943683b310044610742f2708060b13511c2033f80e8000378742ea61807074000efc7e8ae15c001e083b08011c07810008f4d6f2b830c2303a2ce384031630598982e4572564aa37c523dd1840008490a61e2e4002564b04245880018a319208ae000f0607c0e00c605da3ad,
  0x77e0a01704129c044099883185c02843534871c9ec148643a0f80e7000efde08a451e370f5ae53c017cc63b571c388400e337439ddb38f5ccee1c803b080eedc895e8f6190dc85e1dc319de3bd726ef9ca3101c6001e0b0c60a428770000a062008bd12b80301c14d79a0bc1899b1ce001e08e35cc0ecaf0118f6f442b80c030b48718000a01542c9883164b1c0baa0186604f1cd07e101e68e3000efdd5b838543f1f52471bc2785aa6313c001e0ae345afb828055310044ae0381c46e4debcb1c40005683029afc06125521c37c5a2494b42c0710007823186223921c8ed1c0af15a9d4568007821141c95c5cc044281881b8000663ee0be31c003bf0500b8520801bafcd5114d11831c21297376370520007820540614e7a20e4f00dd000f04cc1930265381c9e0108f4406c800a0164c412c8e23546e00077e3f07ea471aa001e085218e6f4db8460beb9972850072620a601118e001e08cc2921942f97e,
  0x79654daf0111e8630dd3b571c0c1db38f336b9916c1808a201dc3908f66f0f5bbb722190e685e1dc319c939377ae51df3101c2001dfbc10a417c149532f8b9411845072b98ae99b0360c0cc1ec1003d0003c11c21fe06088322780228391e83d51598c0b23d8133f92baf2c089531c2001e015c650994088152424ccc415e32e0f04c1342b071dff90d20c4413f9222727ec7b0001e09c47a8000bf2113898c1e8001e08cc18e17c4018c67a3c06e1e03d63cd7303b0811fa3d8110ae191e89cd0301796912c1dc3bc630e1222968708007821402a8591d07904f08a1e60001001f3303c0003bf78262cc412c702ea80881813c0fd5c82330c15c779121f89252c8bb4b43846db0513c0012424648e2d47780063c66c1189e330278000500aa0ec201cd1d0001e03c16ecfe87187f818221f99e03b8260228397ec39cae2654e20449a133318620af05f2421401e3ff38ea68831103484353f9222727ec71800,
  0x2aa987b0001cec409592a408814a40f400048c909f83ee4f873800782318622671be001e08c208a0e632ae60aa140c40115242b4403f319cf616d00f1986302f8ad000210ca2ad01a338003c118e7b16d0ce3180414f03015a539f810f220435268ad0001ac330df5a008e002d153c4408688c1e4c353990f1643391d8ce00006c07aad108b38d400c1be001e09eb5ca17cc601001e3084019633003061000782fb916ae30a01554f04315aaddf80c24aa4385a0df492968580c2000efc1402e7dafe85c87f818222041d37e61141c8987ec39c7180078238cc601001e2e57322d08e201528b9000efde08500aa0a4c529b022118a70393d6a941f88056efb8f60b97e101c6125521c37d24a5a1602e4003c10a438d7304608e6f54d9e05ca7ac1180e0be194c5ade15c7202c2ce638b4846084404778402a51c6001e0850310044a70395ca17c329b730a164071831c6001dfbc11c7040a4bcf1c2b6946888,
  0x3d821021b17638198330007a06204f81108aa4a328bc318040be0c70b22004509e39c278003c10cc194280cc5ca5f14682301c0f18e1623720fc5e0007827ad7285f3180400794b2b60c41803f5cc7b0dd40b1003cc4f800780f05fd0ad8181fc4400f7e6770f02da318230228390a417dffa2b1a24407b0590b02753281102a35890933268480c431c13e668878af38e9fc911393f62740010d16827c9383c5346904f80039271d2283f07843c4f9173fa90d3d0ec1602f0fd42f3e42fc4f800780a48738fe2022eca33101883c8c4247036274b199a0784660b91c2769ec4e80020c2c0540af82a66a0b9010003c81e10f3350c08c8f2000f00458f2818f18071372664d075a7f3f84887900078051880b1024e6206ca47176274cd41627c4ed428bb000f01e088820c0f0efc3228cc48a214540c4040010d1683f89398848e3647f00020c0f21913a2c69f0d20fe000f04413f13be4346f8f4392a4818043,
  0xa4000bf0650aefb8402a57e6f446e81b8e0b486a859258268003bf782385cf8e379e274333d90fe22007aa13b87816d18c08a0e42905f4561602c89e220268688267f23901e10f13e39c5a83021a7347a0c61ee28c452aa01c654cd10126e198003c14e499c518a24c466880c178044f9428a3000f045a9df16a000e4a93060044aa89f00027c4d0e716a2281810d554038ca901176620e68110360f0b189a000f009b9332683accd27f21e488fe0bb000efde007d8b055cac2107840f1a415524f11c018d949091c5a8e41e82ec7b8bc16a0013019532e36c5e00039271d49030796044aa89f000aa0181c913439c4d000800ffccb89813c001e080f53c038119a8638231ff90d220404688f418c99c4d40248e279329341e23ad3f90f3f84884d0002c46501f40d4fe4d89c9fb13c001e089f08a0e5730550a02783318c0203c0be08018e198003c18b03317297c62ca34070230200f0dca8c022f44401a8,
  0x244001e0a67242001e0a64240001e0a2d23e001e0a2b232001e0a2a224001e0a28222001e0a21218001e0a20216001e0a1e214001e0a1d210001e0a1c202001e09ec1fc001e09eb1f6001e09ea1f4001e09e81f2001e09e41f0001e09e31ec001e09e01e8001e09df1e6001e09dc1e4001e09ac1e2001e09aa1d8001e09a91d6001e09a71ce001e09a01c8001e099f1c6001e099d1c2001e099c1b2001e099917e001e0147176001e014416a001e014315c001e013c146001e013b13e001e013813c001e013313a001e012d134001df8fd132001df8fc0e8001df8fb0cc001df8fa0a4001df8f9096001df8f8092001df8f7044001dfbc0782f15cb3fe784d1da44470520b016c488a800c4833504425824bf1132f4a3b0ed0e819825bcf5bc6de228287dadd9fd05208a0e5fb003000f04f5ae53c102036988022268a70ae0a420152bf38e0148003c17dc1483285f30d1f0070233066a02c858108b998e202,
  0x28e4a82684c090e7c021ae2f0128012cd090001dfbb63e6001dfbaf3e4001dfbab3de001dfba43bc001dfba039c001dfb9b378001dfb8f36e001dfb8a348001dfb83340001dfb7f334001dfb7d332001dfb78326001dfb73322001dfb68320001dfb652ea001dfb612e0001dfb5a2d2001dfb582c4001dfb562be001dfb4f2ba001dfb402b8001dfb372b6001dfb322b0001dfb2a2aa001dfb262a6001dfb23292001dfb20290001e0b1928e001e0b0c28c001e0b0b28a001e0b0a288001e0b09286001e0b05284001e0aff282001e0afc280001e0ae627e001e0ae527a001e0ae4278001e0ae2276001e0ade274001e0ada272001e0acc270001e0acb26e001e0aca26c001e0ac826a001e0ac5268001e0ac0264001e0abf262001e0ab4260001e0ab325e001e0ab225c001e0ab125a001e0ab0256001e0aab254001e0aa9252001e0a75250001e0a7424e001e0a7224a001e0a6d248001e0a6c246001e0a68,
  0x8e011092b30ea03cc607c000f01e08893ec780238411e6748450784227dc0008842483c34080410fcc421f6000f01e0988034544fa87c1107da3284708cacc0d81201e3c4401db3ee241058758de6f43e00077ef04f5bd1076038dca9b30c1f82ba0e0c26cd780fd1f8930fb800780224fa1f6000efde03c105878079039082224a70f3024201ec1f5000f04441ec5663b02280d5687d0003c1036048079303581184008a7a2c78071ec000f01e0aab1121f0f00451da5860601b0f8001e08881da7ac9787c0360ec9807c000f0422839082530f6012016200cc0ed000efc9781b0244c0a60463721f8c580c0f8201f98848e23f46a8fc49835c3e0000b21610907e0001304208c900845048590ca8343e00059c1602ba0e4525f82f84c000f01e0c0f03405c951aa1120680036c62a128003bf780f0401b970fc1f47b0280540b8ee07c0910ba1e4102a8e6000848000121f89817daf49fd47659a3b424000,
  0x763b4003c0782224fa1e03ec13cfd8510a87fc0798c0f01d5081f4000f620620f1007fc0029c3101141c9f74e206c092922c61a01e2103821ac3098c3f6002060ec260034fb80077edb0bc3e40c21e03a86c38262105b81708e0cfb0001da14cca04f538620fa1f40001442a1f6328001b62bc2f02103a979016030ca0ed000efc1402e3f0129bb3fa0a613c3e0671da1442a1f71e519495088008848a88750b6118de87c000efde03c11da010a89fb1e51944404708cacc079fc12082c3a9bd5367203f05a01c60d043a274ae9076800783044f5880076fccdc8840b4820fe000780f04449fb3c011c208391e6229088620f4700fd8001107e8fa07a31482008084822fcc401fb000f01e092a1123b4f00470825847980d1146a90881b0c46007680077ef04fd0880500b83117e300068091515663b47680041c84508058118dc5f9b6f6da7e8004107dae7c021f8000f05bb3fa0f81442a1f71e519495088,
  0x1207d8fe2b307a114e69e208010cb580c330201b69e76de211b8a080b4548000050765ac07185314048fe00073e014e6a9508c1000916d30a038028003f80f422a0539a1001896d018038a91860860487c998100548003c15667ac078403f87f0003c01128047a2020a8145019ff7e603c462110c41e0c681b40a7001c83706c5990080007a114b3a050006d81d8363808100008010483d01800404844311c137e0d901000782230453f33be20c1bc11392a480781406010cfb95208c808003c13f4220ca0620f46fce0a0806c21159bf301e20208a01000db18ab6e3e8dc0790886e2169042121081d4cb9760167d0003c0782225fd3f31188250888465a1883d1e06587d0bb06c0f0a48e08363e80019480b2aaaf8e01bf0b60c56e1f4000f00fa4651e43b4481f62f014c279fb4161443418c4140400788030a660058ed000a702329e39a0381d96b3f6000360754167d8000ed32814c27a9c3f61187d9cd,
  0x39a1882020e420ac02c05d01c5f1110007802251007a0c4849041c137e1d5d2bcb3bc0d946ba225e1f8c298401c098c1a21000845072101182282c06f2f8038081a84400010f0540a28483a85b3185f00821e000f00f646543a7ed0e09007a0bd0592f0d003c131577ca200ed8430707250f000780f04449ec43aad0131aa5660380c17a0fc8390f1c106d161069871003c0f60000be1850698c1003c10f0004380ec1e8fb43a000e59cd08c870000806dadbdb887e41a8382f86b3820d81d8fb40c001e09fb5386215a1ec0306a8f600077ef002536c6dcdc1b887e402240449f68ca5e0188760ac1a42d176420821d105b74ae90e4a02000f855d86901c5e0a906c0f0184781c1792f2d008000f41a4312124101d42dba52ec6fdd11de0d2000bc06c3ec1e030b63310705b135f2e0548003c16ecfe8b00041da1d8339f409e806329dc1105482a0514248210185b10865c0616b076100dc8ed000f01e0952,
  0x780f04448ed1e8b4d54be408e104f716e5682300794b8ce6a83a8613ec44d6c9b314ce11f49a03944401c8ef49858c650a84bf0345f4138347c09f11d1cc9f4768007804cc748ea400a0d3c8be17c002021af14c31481a474982c02ca2e14c002359b4296001dfb711104c0f73e10fc11c4218b5ac4bceda0701c0ec2001201e108343e92c87294bc710c23f0619b346a3b4003c02a84a84482d09cf983e0f45a6f90238410b81e0e904e000dc44405b0b88483e00077ef04c40080345842392f3c03ee042d83b6dc41d87e0847b8c588442efa4e504e0c31c06a8fc18635d1a84e000efde08630d90f8d91b435c0b41c9ee3c10cc4220805a001e087c1da55154b9f0082210104f0a68783394b0a8145092084061d42d88432e5f0bd821042001e02218ca88c481f6448724e682f07a52c079fc2ae0981c3e53ac200a580008c1001894f01c5f0c287e0b4e88e32083bce9512000444f2c1794a446001e09c1,
  0x406110238413a41d43c210002002042123b61d42d842376110003c0310068040ed003194790471104bc07c2c08c05c481f64166f637801000efdaf0fb0766e43f18b1aaeb9783b375eec9d8017000f01e0889266ea8980881050cd548412dc3cc0480f114c79689aa8ce830061137587bc009b637017c008007802440094b6d41d430b6b384b381f9b30882b01685902e72832c7c380825d11de74a004000392200600b9c03ae58d2624781a34c650be827068f813e23a3993e8170009317809b1584411e9ca0ca2b00029a5321648824c48e35ca580078211c978fb81003c1d8403586e44507e63c62c07133000f009516111211c978fb8660481d8403721f90718b09ceb9069f2100ec0edbb20847286abb35e03b4000990e8355260d71aa0002f8652fc138003c06d8db9b804e0084cc4482d1daf983e0f45a6f90238410b81e0e902d000621c08081da3b4004655a87582384225eb600785f0c2a5c99800,
  0xa8144e90750f0840008002c6db03e3e67c81e83c1d243c0007a07c2c615028a030888000036c6e0db8b180077ef046904f35858c238418ca4c0b708801277cc308a74482508ba50c41e9d21c01a4001dfbc025f020730ed260010b1c2c120118fb1c85366f40705a0fc60d043a274ae90b1800010028c51ac000efc7d93310076c1f9631151941d9b90b48210932d0eacb0e429b654029949842c6001dfb1e4128440532d0f4cb10907530872194b2a2c6001e09ac34e0600718a266001e01542542260888a422188c017e0243b4000090266187300077ef01e0b6c1cc1b03a9f65b2840480420c41e90b1af35a8481688855277c4546741240c89c0474a915d23a22fc618690d2000efde03c135c6c82d02d08e1041c8368ca748448ac008a68b780a01e614d53a201ae9094ba511082073000782550b080d010028d51668da2b0003bf810b610407e0c4e01bfb7e3065f8c300e05a0001684f0a600428854,
  0x27c2d0000ea1d27f53c91a44e001e081a0106fd4900b0246a8590618b04185a0580b2b394d08c8ce440878cd83e2c05a00044c4406690615e6e12690d20c001f80c31889711300041a22a3391019a2bc540d749a9085a0b400091d230b419a001e0a1041c8443a858114231109df220435398d719a99d1c0a0164988590005fafc062221000f01e09636d88841c8458ca224690774368691186b11822154c67220898319881de328830af3828d8308d20006fc30c55318898002122601b804188446001e08d27d21a031a1a42082cc41ac118eb1d51303de220e0aa90c319cc64661a4001e08d237e22154be40be184c64564e31a0d50d2000f049800a3583483643e552f91094561a4001b88d21a4001e03c15663d0078886e21f8c580e1a41dd0d2124202103720b310241d63aa42e7bdf49c1318185108007801f94f0468ca4c0449ac43018c422071a4001dfbc00500b8008670ec3490004708319444a1e,
  0x6fee00e300044e201b89e70b4211041b1000db0b1b710fc1690432d74acb0831d65a81896c205010611d11de3646c41f1a8000efc1882f8c8724c232a652418003bf78241827b4d358d41a79fb4687a43146526084510082110260451df06e725490433b42c8c500901c6a0590007822c8091aa164000e09bf06c8d00020e420161168007821141e9cd382888200625608450820e01c0303a85830aca5149dc1182295a9e90867a4003bf6e289cec08c108754eb32a208cb17732e65e8a4000c51869752f104208001b7b6d44e001e0c333d6ad01d84039a7ec003bf782db0b18d23b8781f20620f46fc1c83706c59c799c101022836184412e89d2ba420c000443710b4f850407e0c4d75479bf6b85a5ac98330c0386900077ef01e0b4d538349a804f0a6d3cfd9ac311194983811130cc41088072aa45a068416841c2458706734e086120c630079aa018c716703f086230ebc6781a440668ca1ae89e0d417,
  0x1a832c68232196001e099a06ee00efa091142e80003908a7005c00077ef005c34d09ed40298510a8d3d0197d3a6750948893622a54cb1a078260e546721a43d2724d1742a4000450722a4548000ea1e10811a0006300480f1d803006a9a0782a5131b821e44086a4d1520002dace63882c4c03e8cec78eb90f22010e06a4d15232c5b13e1d43a44e9fd4f44685480083505c9f13e00107d220b016c9205b00041e849db8750b66322ebb55327cc1e1ca362000442120d01d42da083191744231a2fa001e03c12c6db03e3e6552770f00897c81e03d98c16803c229aa01ac754d4681701dc2dbf022043e100b8000a658d42611919c5a000780f045a0670ec2c8480893ed194ee08835013cfe2b34681141e86239a7881f8432da6c4071856fc718be9e922c8d977a5a15e2a08ba44164001e08c51889b53709c22e8ed1b0005e430c6226347845cf480077eca8cd32c700cb88232f5dc768003bf0fc168e3208,
  0x7f878dfd01f04c224aa1571521dc2984a6d858d0d37110e8043f02100025427a1d26021d12a2c0fed98ca9756c82a40004a6d80c15e2e8118254003bf780f041402e3f0129fd05309eb34c40871080680901b2a2b055a06808c82c0b890042001dfbc012a25810b9869a008009600082c88d0a90ce1d8683500a215027b4f406352040881e44a4448ea1d2700e386207884516a211146e08790d474bc4620010002e81b0392cedf8041841d40010283d08a020c218d6fc048058091743b0749b6372188202113b0260748000b646d8e0ea1d24794db1e07c260ec0e90000fc219fd3fc4988f00082e4788d9ed23600107a120b63509f4653ac0f4dc1b90863500008a422188db03d06c7009f000782acced80f2f66340500d2d60f81fa9b1a8001e03c16d858df307c3c03c8948897c81ec310b81a07005d0366fc59cc20081a000102808308635bf0cb0122e8d783163c720452f11863103325c49c45868000
]

private def stream2_1 : List Nat := [
  0x3183a4003bf78022446028710e256c1d942e685c503b0ca190c4b8b394e306aaf071a3400002173ee64aa0210000846811a1a84b9fd0072a85e0288540a613cc60f00205f02da0b4241fc1080077e0a01704108e128288543a4350003c0782340971e3786fe8038892a8aa46a05309e875100e929446c783c92ae038549aa04c340002276e246c4387f44a46c003c145a1f95a3ce04c194340ec7b8061e498904046c0003e074705700610be630780200201fd8e17c0fc1a1e70e9000129b6163578dc443a010fc350003bf780f042382805c7e0253fa0a613d669880345441c94e02402ccc2271a03c84488c354b3c0680e2c2340003c0782dc4439e40fcad044ac7030340003c15663d01091a1a04b80381f2f063028821000efde002805c7e02404a7f4e54278510a82c8c600f0264a8448eb01a030c2068424b38438d0000f020781a2542247d8eb038034a69892c21082d83b3702c8003c0782085593c3,
  0x7826200c01a024ad0d183b012630309c20844514c3de1aa084003bf782085cc0025640a01701708211c5311a0b81442a1d202e001b61ae7cc170e905c000f05668a60a613cd61615685b84c01059e298003c0782db0b19261e44a5698891186a5f0c676c8034899615685b80200e2d6b3cc407775452d6ca0b0c26cdd60a660e7bdf4b663945d48803919a75c650a881a2fa09c1a3e04708e8c04fa2980043e0d8a68b5800780dc4420872603e03f00811281cc406324c001e09e025e05c8d0d00a814c2785123caac0200f31805c003c0782224f59a96c85d5b320d76ed1045343236a64c63b50127cd8f1d208c478003bf034070c398967c16da01bb236001b61ae0b816d0921a10e340003c0782b34420871a014c279ac310ad1c08125821a10820b0ca241c21eb3401000b9cc3941080b80078058db63713b6b603f0421d262c4488c40e684322233103400901d346340003c162aaad6a39800803c2f861,
  0xe47487000077ef05669880305b89816101215c438980ee77c470e0346cddd13593aeb58ef0396b40d82f3a6398d6dd3c5e750bb804800670ce907207676194700613606cd839e1226380001b41ab19a1b8e000018c361b43640e459000782128fc0537f43adb200d260584b70100ae3503c21141c251b31e82ea2ac002cf59a2602b80077ef04f012f3d62142b85309e084288ab0a800875b646cad9906a0e6881e1a191e236aacc600f042001dfbc13f0fe8758b275cd90061513e4d95d836676483503a0e1281a03c189318048079a329c5345f0c0494bc0700de1329d5378a7156920558001ae425240c0000efc7e10276693c5f00060c4246ba4814c001df8a60043ad669886c821c09365582d983420e0ca83410894042001df9f87f43acc43ae6c8068f93652a2ec1b30d5764ecd780a6000efc2536c2c60096c3711d63a5b23656cc81d0c0650ae18c4388c41a085a207868646cc600902668c2b800,
  0x31432c451b34aa05c003e17c8dc45580077ef043643e3646b9f08625a80842dbe65b21082e0473d6cdc2033840e835d288a748c79d100a01c5fc5480002e1045c04706c7485600401ca68c296f59ea6c040141145a07c83f042001dfbc07821f5b212f3d676cba8da084d98ab92d40e034453a559ee90073a22fe05c003c078205c493fd0124b8f1bc3806fe8039545522141085309e2ac7636401c5d5b320e40e1a032a0d128c781f840164080ab9873180603c0a9012000c4818260a804387b4582c80001f04c55c548513181e108894118b24558007801f4f8978094db0360755785e44608704055c181e606e0e0978262600bce10610ba8381080077e0a01702108e104558021d6d919b0090a613c590e041c845b30942ea3e4048003584c0b085701c2c8003c16d82c9b20091c0839b31753d02384a1d74220e41b0770e2178e62943f2061d13292c2778aaba6656e9e2f3a85dc0240045e1d20003d878,
  0x4188443f87a0fc7909f021000efd072071c01e83135d380d71ad3592fc618070e9000f04f02b36e28b42d0210c4084003fa8862c8000211062050905b1b43b4998210008303fa120b6b3c6d00e1da084003bf78258db602102eff45612e786fe95488540e825b30946cb111b2017000efde082809400875b6466c0ac208a940e825b30946ca7a05600011c214798a9000efde0a19422ce04a3373d01f4003bf7823ecf039566e2159c207056001dfbc07822247b1dc0502196a0f80c411d6c021000efde08ab0f41880bc037f43c2073152a8aa4ab828060e7db89e37861a410887234f98ca98d01c060ad15607405c003bf780f043ebd23927a97436a06e2284636b25e69d5e1972c60745595a0c40ac1d1c12ac1b009176042001dfbc125c3ac1402e710cd96a1af62a6b4548170b6469f32d9084170239eb66e0fd9c20741ae94453a463ce880500e2fe05c000170426b0208470ea584b71c501c3a4c32cf,
  0x220104238a91d2825b30946ca7a074800056440003bf780f040d09011282cfb20c1ec771558930500b85939f0083e02392f01e35c2685b0a2dc4de9bb44e10ceb01a000efde094733e87d6204d73ec9593862036049930f13082042d1d637c1081f96a09a000070ed0b615028c4631a0346b8000343d8973c3806fe9fe1544401883d03e29433c070108883b0ab88a04c0c17411a0e46340d0007925681001f0600c41fab71c08d0678007960f8e09b638416c1f0007925281080077ef041402e1646a5c436466c0840d04108e3a5b33653d033c3d0621c02e0e01d806c6d82c07e2122616781a000f0508a1045a2283a9bb3b8758cf9e437a1440200e10e628be1d87e67a4899104ec35c67a494d82808ba5e19e001dfbc11f6accedb370840fd9c20e1d21e83103b2046d82d91a212a6d4b01a0340000f00e03a608848001da038c017e024408001863140487680077ef0513b64042104238e96ccd94f4081,
  0x2e001e00171d6248431f61f00094c84609e14cdea0b8de16c01000806fe8fc059000128681ae7300096698b10e1f80100077ef00070170ee14db604a5a80083005e0b224842a0d8767544a32b346ca994817000efdebb6a3ec82ceb21a054dacc62990c623ce9ad51a041229aee0b2001e00170c61a10620b1242144a20a0cad042c85144a25c7c0470e70449982180605c0033e01e5714f8f90801cc003c16d8164ea8470727916b8970b2001e09b50847a09683f01ea7c2c80078005c27a0c0342484289440e82828a1f44a1744ba995363e023017000efde082a4167d94ca9b08c7904b88344a7582d8730846ec0d00078058c253886d8b51b880202e248431f61f06d14d84602e0000bb1510a85c2c85d4106d14d88708c6954d00802e000f71f612e6d14d8f808c05c003bf780f04048760ce05c2781a124ff474bfa25221503a09762251d844475ccd9d79103d47a020809000efde092e3520b9b2336,
  0x40e1601f8002f01b03091a3968d01792f2c20980480077ef01e080101222c48bd75567701402e0b2e7c020020ce1d81f89210a3ad04a0766c0384a33866e3e42084208013d0505130cb1026aef5dc34c0100077e3147ea6a4d634c268006d858d6a3710c4160da8400007d83004f41882c1f8eb10c3e039847080118b600f09a5bc2d8436e27591383f000efcde9c80b61682c183410e89d2ba40e6001df80e30aa6d9487307e2187c04708c25ceb017084754b788d10803cd29e72b2e05c1b8570c270628fd11e9ac2d10746c0fc003875de27000227102dc50505a0b6ee9041ac588ee4420f176a7ccf388f5e8bbc83897000efde08c51fa9b13589c20e34d2188f000f043980e28e23c3a8773c8614419d602e1081f9d53d02341f80077e118202290b41602da07588210ee9d822a3f441af411e001dfbc078222df69510180b0231e412e20ccb873000129b61ae3647582d01730861405060000df9949da,
  0x3ec468c3bac396d79d53ab0c0001dfbc106e02427b500a61a4ae86069cf0c1a16104c6a8ceb6403c061b297a6cc8b5038846341e8311c051c0d80480010c1807808f4681890722d422174be08a888f940f0600001508d05131a5ec1305b7b2848478007821a4a8bc37960d0b08263540780c29451c5e83122d0d2000251636d80240480077ef004b3fd7860d0b08261d8385b20856ca81db3037000efc1b8ab786024310340f45d0b91c07a8ca1d105874881dd28090003ec9783404c5844680044e200410608811121102f6e2fdcb085a0600790929b0ea180003c109ac681788c2c28241308433a21800151796134300f0549024462114121883d0844683848d05104c6343480044e2022007c6e2705168620c0000e58542341450198c1e0134003c109458db60ab1e00243d0760c45c8ba328080f6444026024670b088a0680bc18b1e5603ecb310906e16ce48370001a4200002de0c0e40373343edc03d4,
  0x142340ce8a20d81d48d3d42045b43480014430c62a052ce0d8e00a20001f0690d00003ec9783418603cb3bcb2dea681800a536314000120106106180077e6be04c2d06c230b3a09010e94c23a4744288003bf6eee69aa37837857dbcb9c6aee7611af673c284003c0112a704307c4c69852e0a212e001df8c369ad4da935169f02616c241182183d0760c4bd4d78a12068b8488005384683d872533098430002a41283d0760c41a41f86c0ea469ea2341f61a4001732ec101bf3d901e0481f9677960fc003bf6eec89f9b78646231bcb246f5079ec37b1a300518afe1428f8540d646e5d836069000f00b012a87efea0708911a024338680c6c68460690a68450606566acd0430967faf0c199cc53a5601033030e024000867860cce629d2b0080c3b5e660218003c109a0f01e9512c2098d540c7b40781831e10c001e03c10945e4bc36c0401804b3c30660d0e61617960d81316f33a0c0429e60d2001dfbe9,
  0x1f0304419e5662d0298a80d2001dfbc10d2c842984f122c7d900a185b02446211412e94420a80f4188622343546748d05101cddd9146730ade191ba26f4c91d237b3810048b41f15e2951b86900003c580c4000a708d051532631e5bb502003ce531e33c10cf9c67398edc8790d0b6bc51d0c4150001e088210025c99a9c358040fdab430ca791a034028188f42110862315a8a1000208400540a283c4b8007822444b8a10f4188541aa3310309780e0188491a0750b65f04880077e03c580fb8120d1ea1c00ea35c73995114825d2884749079d10d13083951f0a81fe8dc2d8583062a000234234144c681b40a59ce003616000204c1e1a28dc540b047c28800220422fcc460a1000200410970f4189018724684cc9780f12e001dfbc144084116b773f50443ab786ce03d10b7a3ee4bdbd8348027a0c810d6d2bec4b800634a704611a0a814504a03318211ec00f122001e09636d82ac3489112e1883d076,
  0x30a3c91302906605cb689801a8443107a0d67017d18d14b0845280002e3e08b20515e720e490f0a81460f8170008d92d11745e8c0698af0003b4078542343106b8624202a0003c11406a9599988180307c03d40a8880c054234144c218d028050003c101e2a03107a1603ee04834066f50f29c00ea35c44195131079048d174b070ef2f574461072a2e1fe9912d8a0140001df8294208443a8d72da6541a03313079454000782c694e054234144c601001e615598143305f4d88a8130284003bf782208400972663e14e33e02003c1a20630ca78ceab33d0df80a0436ee8d1a01c6638de0313410eade910b7b21b0057d891000f04b1b6c1562443b0d00f418909a155a8859ab85b0ea57cdf83f6a8314ce83618659c1f80077e0fdf9b22108c8d09b2407e001dfbc12a4c694e0860f01ec3907c318a640800f33ac8a33b23130c9213c28122001e03c11121a4338680c6c694e2101181e03d87231884901810,
  0xa702885431883dda80f76e4bcf983d39409c0008012e7f0c529e414a70979c64680f4be05f3c42bc8c1162008f00900078258db603f0e41d83380a0160200906233a84d913242920200007c1106a07c012000efde0090052219082113c459c498330103e0c20126fc8502d9c60100003e1a8024001df97662a6615e82701651dec97308002c003bf02430cb38860c4b510a82f700701bfb7e3086140500a000844498f805e0f56c0860001e82d3714281c800176094e880916705e3e049a114121883d3a5380778090007825e18d29c532f983e18c02003cce92f6eec881e19329259dbd3246f70a50a4010f62197b4284b04886509816e9981f800782050338680c6c694e2102341c83da9931884901bcb02003c4c088398728cec0c8ce10e1331e0a6050003bf7820fdba85309e24450b74028dc9b9c2d812758190333ae5b44200e150675bbb2201864ca4b7a648dee008a50ea469682340c4050003bf,
  0x26017c0008210089e2244001cdc43f22d41a1ac32a0730ae95d11de04e001e036c2c61280a0961ecf0c1983404e1b03a85f0e4f503105d41c050003bf068c694e9cc118081e58562de1843c1c512a1c42fabb0cacd8c3b37702ce9c1b3b70877464b3c5e017c0020779c23a2005f0000d019a0e422178389c50ac001e097802e1d908a1957a229b301f34e5d5b2027000f04780ab028f0cf183402e1b03a861234705ea3cb0f45bd8d06012a2311a07125ef3a0f3db1a2050003bf72a5ccbc0560b4188bb1c07a8e882c3a440ee940b8000241b03a8612347050b3cb05f0280a0300ce1d83d1c938a0c80a0000c0c691a08c25e0989808883cf6c68814000efcb99780ac1683b00b0c45d81337e31af9435b7f7008250a88a024001e03c1564258348141207d80404f0a682d06068126790138342da0381f98525edf81e8400247896e97c0c4ddc06193330de5bd0176f6bf6008080007182d84000035c0783f,
  0x77ef0001029054f5c04b9f00802201bfa002248480893ec3d80904f0a6831058930d03e01a01f04c16c4797c020004002243927341903605f02ceb12f100099f28260001354cc2207853c9780e03f1184785839e07c0036c2e65e0780670ec048bb211436df84985b028048003c138c7901a014000050278530023d9e18860660d0138750c21e0e13d47961e8a8b1a53a230102e82de0c00080004e19c37027000efd08a0e114d9a223656c8218000620f41a4e28510b65f0bd8100dc000e0a347964bd4d0260d20014cbcb39872c2885b3185f008027000f004b0270ea7d88d2106c6185b11c12e0f2daf95105e004780690ce1e91a3d41f6004001876341962c2340644bd6f8261184c043c1e7b63443480077ef044108073e01201bfa6323e1b5212880dac3d07b0dc7b00082a002000138690be3c0338620f423d1a1c11f64bde583404ca681380009aa65e5869000f0516a112f8038762b032a0981a098,
  0xb016de70120002084009788072db88360fc8b435a0d012000b1b6c0940083607501219c1b8ab2341851a002000eb5d4ba17ac02c003bf012f0c1a0332c2730120361d8af435bae6c81e0f9365760d99d9004766bc0048007802588d1cb156af81b03d0c21acb0972048020763d90fc011782f31b6024003bf1903dc77a3520a010003bf2e6d5cafb5500419c2d17606ee880b3e11d802c31364786d941a36638085cef3a5004001df8020ee011e18342c2090763ae6c87c9b2bb06ccec9f3bb35e0008003c012c010783e1010058121762c218df482f31a72c3d804000f05ec99d0fc1f0e78080000d019961638090cb40c0fcf9d79af01b6010000022c209012abd324658023367860ccadb384302304231e40e0c0340630ca744e63d5004001e008812caf4cb1980fc7b83e01c118210e797863c81c19c3c06a0c0340630ca744e63d5008001e03c10680c5581ea12c7b84631e03a6615f0160d05d801000,
  0x3cf0c198860680483107a38a024000160c48d0478971e00780021145a228be440888079b8be544e3c00b00010c0d03107a2c21a41285b2f8048003bf7820240b0127860cc430343985841d036048094358ec33aa6ce8b6466cd959bb666748359d88a03a3206481f7d41508690e04c215378aa4904145392801200173a1210e0980001c8b007c003c0782259080f002423c329cb43a5ec1e0362c2a5c1202533af654d87e0860c0e7ae72980721b084024001e086806e3c0093c30685841202533a5f02c05b79c058003c111e72d0e83c06c584e482404a676064460fc8b503c5810874616830024001e0a27012049e183410c0ccb09cc0480941d0361d86754d86b6c8cd8e89752b6d999d20d02ccec4508503a32064bea21a439378aa490414539280120019e2f003a000640c91de9308281c0000ed05b1c0febac3dc415e632064a4860e4140b00078025804809000f0434037012f0c1a161048094ce97c,
  0x75aea5d0ba331c5c41180b74a1acef009000008bc82304002c3c061386060002190161a80580077ef003a86c2f208c0a8200161e0309c17960bde48292de0c0b203806c7147d81212c3d84a8712eecda20b37884ce99d81d136089198120001816faba2e8230422b883cf6c68812000f01b5210432dac4b05d002f0c7b3f11181581f021016000039780161b004ba97fa6208d009000008bc82302a02c3c06138602c003c07824650805d12cb79e188c0ac68d5b0a906002c003c00121d44b179636f0c7b02302a1e0462b60ac68c180a901200055952012001dfc0f032fec0315e8eee09c238300e001e08790de70d15861004001dfbc0782c6400c2e878550950290542244580b2c10fc0388d00414c278090ea0483383742046830a34002001e03c1024f0d58096234874e79610480940c3d978e8480900077e0cc430343981e03096106d161ea02404a3b19b01866ef1d9d01c676cf17801200002433837,
  0x6ccce99d81d1f8354630540a26340794d1809293a8de01c00034019020040000113101446a18754a04c1180077ef04a514e6ec0e47a1eb108f4503b646ccd940c800780655f9b3612c441668d4020001dfbc144e0380c8200a81444b8d43183d0f5bb510821d0920f76e250f99d208cc78118103125340894e344eb9b23363e45d59bbb06ccce9d933b17c074600fd18c49c0700077ef01e09880225381c8f43d621043b7103c258d136466c5d59bb666743559d81d040001dfb5e0fc62d9b0d566e0759d33b03c001e08180a81444b8d43563d0f5bae6c8030069f22eab38c4a9a760d984281108cec8a729b17cf705314d032001e018859a258fa88259cdc40607e316060000120d06200701129c0e47a0846e281c2c00e00016c6a3711e8048003c0310b34088963ea208401856e208c3f04c30603807000782845070810b0dc56d9df08202c003bf2c6129b6028578f5c04bfa81c5e00c0750d8048bcbb4,
  0xc821c42208032001dfbc1310044a70391f6781e8b6466cd94adb666743559d81d022001e081b0a00609c88410eb99040450c8b940c0007820902c1d445611c1cc35030001e03f359a2580a80044e08c030150360640c0550f08389e85e08e710030000400600c0007821a836a2b036001dfbc1036350f02e50a21504b8fb04a030438845cc09d9bb363440440a98902a0019c33a1dccec6301d04e001dfbc1356eb9b200c75ed9567189760d98428117648a0a70be128298d194d7b8030000240c86ad9b00c220b381280003606c003c10368a9668b30360004388419882032024000efde03c10b61601482e00c465152e212c2080d86d03c62003000782b69b8823000f004b0821482e40d80077e13c2980e0ea0646e9890225381c8f41f6f45b23366cacddb333a41ccec3c01d1aa03800227020060100190001e02a05142220c40a0f020001dfbc101c08c6e94e0200e4c48f454a3ec0dbd16c8cd9b2b37,
  0x3bf01c0186e8110a81440c13d1e87655287831803c0994d7a21099b00d3747419b9840b609c320878100300300008211ce8018000efde03c10580440a81b0a00640c0470730d57321041c2604b1500220009e8f4
]

private def stream2 : List Nat :=
  List.flatten [stream2_0, stream2_1]

private def exports2 : List (Nat × (Nat × Nat)) := [
  (1151, 0x6010400000006010, 0x400000000),
  (623, 0x20a021000000000000, 0x1000000000000000101),
  (624, 0x8180800, 0x1080),
  (299, 0x40014000000000, 0x200000000000000160),
  (410, 0x80088200000, 0x400200000000),
  (188, 0x70210f04110c0602, 0x804000a04000100),
  (215, 0x8008800890000000000, 0x8100),
  (356, 0x8830000000008800, 0x100),
  (192, 0x98210900030c0800, 0x40000400c000101),
  (398, 0x8830000000008800, 0x1000),
  (434, 0x282800000000, 0x400000000028000068),
  (421, 0x8820000000000800, 0x4002),
  (384, 0x80002, 0x8000300),
  (504, 0x8850600800000810, 0x0),
  (217, 0x81800000800, 0x1080),
  (493, 0x2442040200000000, 0x400000000),
  (111, 0x490040000, 0x8800000000),
  (106, 0x8180000, 0x108000000000),
  (176, 0x10013041000000000000, 0x20400000),
  (203, 0x5040110001000000, 0x404000000),
  (198, 0x50c0010001000000, 0xc04000000),
  (219, 0x40000d0009080c08, 0x214000100),
  (225, 0x70c10f80090c0c0a, 0x200400185),
  (237, 0x1004040414000000000, 0x40400000),
  (231, 0x80008000000, 0x400240400000),
  (238, 0x42000002ca000000000, 0x0),
  (239, 0x3002000000000002, 0x880),
  (244, 0x3002000008180002, 0x1080),
  (193, 0x70410f0019000e02, 0x800000a0000010d),
  (205, 0x4042000040100012, 0x404000000000004),
  (172, 0x70410f00090c0e02, 0x800000a0400010d),
  (222, 0x800084000000000000, 0x10000000000000105),
  (187, 0x4022442000000000402, 0x20000000000000000000),
  (2, 0x800000000000000000000000000000000000000000000000000000000, 0x0),
  (33, 0x0, 0x30000000000020000),
  (72, 0x0, 0x50000000000040000),
  (74, 0x0, 0x90000000000080000),
  (81, 0x0, 0x1010000000001000000),
  (101, 0x0, 0x2010000000002000000),
  (115, 0x0, 0x4010000000004000000),
  (152, 0x0, 0x8010000000008000000),
  (153, 0x0, 0x20100000001000000000000),
  (156, 0x0, 0x20800000008000000000000),
  (157, 0x0, 0x22000000020000000000000),
  (158, 0x0, 0xa0000000800000000000000),
  (162, 0x0, 0x220000002000000000000000),
  (173, 0x0, 0x208000000000008000000000000),
  (180, 0x0, 0x220000000000020000000000000),
  (186, 0x0, 0xa00000000000800000000000000),
  (190, 0xc00000000010c, 0x0),
  (216, 0x84000000000184, 0x0),
  (224, 0x1004000000001104, 0x0),
  (226, 0x808000000000908, 0x0),
  (227, 0x4008000000004108, 0x0),
  (230, 0xc00000000001c0, 0x0),
  (234, 0x840000000000940, 0x0),
  (235, 0x1040000000001140, 0x0),
  (240, 0x4080000000004180, 0x0),
  (241, 0xc0000010c0000, 0x0),
  (242, 0x84000001840000, 0x0),
  (243, 0x1004000011040000, 0x0),
  (245, 0x808000009080000, 0x0),
  (247, 0x4008000041080000, 0x0),
  (248, 0xc0000001c00000, 0x0),
  (249, 0x840000009400000, 0x0),
  (250, 0x1040000011400000, 0x0),
  (253, 0x4080000041800000, 0x0),
  (256, 0xc010c00000000, 0x0),
  (263, 0x84018400000000, 0x0),
  (265, 0x1004110400000000, 0x0),
  (266, 0x808090800000000, 0x0),
  (267, 0x4008410800000000, 0x0),
  (272, 0xc001c000000000, 0x0),
  (273, 0x840094000000000, 0x0),
  (280, 0x1040114000000000, 0x0),
  (286, 0x4080418000000000, 0x0),
  (287, 0x10c000c000000000000, 0x0),
  (288, 0x1840084000000000000, 0x0),
  (289, 0x11041004000000000000, 0x0),
  (290, 0x9080808000000000000, 0x0),
  (291, 0x41084008000000000000, 0x0),
  (292, 0x1c000c0000000000000, 0x0),
  (294, 0x9400840000000000000, 0x0),
  (295, 0x11401040000000000000, 0x0),
  (296, 0x4000001040104, 0x0),
  (298, 0x40000001400140, 0x0),
  (301, 0x800000009000900, 0x0),
  (302, 0x1000000011001100, 0x0),
  (303, 0x4000000041004100, 0x0),
  (304, 0x4010400000104, 0x0),
  (305, 0x8010800000108, 0x0),
  (307, 0x40014000000140, 0x0),
  (308, 0x80018000000180, 0x0),
  (309, 0x800090000000900, 0x0),
  (310, 0x1000110000001100, 0x0),
  (311, 0x4000410000004100, 0x0),
  (312, 0x4010401040000, 0x0),
  (313, 0x8010801080000, 0x0),
  (314, 0x40014001400000, 0x0),
  (315, 0x800090009000000, 0x0),
  (316, 0x1000110011000000, 0x0),
  (318, 0x4000410041000000, 0x0),
  (319, 0x1040004010400000000, 0x0),
  (320, 0x1080008010800000000, 0x0),
  (321, 0x1400040014000000000, 0x0),
  (322, 0x1800080018000000000, 0x0),
  (323, 0x9000800090000000000, 0x0),
  (324, 0x11001000110000000000, 0x0),
  (325, 0x41004000410000000000, 0x0),
  (326, 0x10001000100, 0x0),
  (327, 0x20000000000000000000000000000, 0x10000000000000000000000020000),
  (338, 0x8000000000000000000000000000000, 0x4000000000000000000000000080000),
  (340, 0x100000000000000000000000000000000, 0x80000000000000000000000000100000),
  (343, 0x2000000000000000000000000000000000, 0x1000000000000000000000000000200000),
  (346, 0x40000000000000000000000000000000000, 0x20000000000000000000000000000400000),
  (347, 0x800000000000000000000000000000000000, 0x400000000000000000000000000000800000),
  (348, 0x200000000000000000000000000000000000000, 0x100000000000000000000000000000000020000),
  (350, 0x4000000000000000000000000000000000000000, 0x2000000000000000000000000000000000040000),
  (353, 0x80000000000000000000000000000000000000000, 0x40000000000000000000000000000000000080000),
  (360, 0x1000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000100000),
  (367, 0x20000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000200000),
  (372, 0x400000000000000000000000000000000000000000000, 0x200000000000000000000000000000000000000400000),
  (399, 0x8000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000800000),
  (400, 0x2000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000020000),
  (402, 0x40000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000040000),
  (408, 0x800000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000080000),
  (409, 0x10000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000100000),
  (415, 0x200000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000200000),
  (419, 0x4000000000000000000000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000000000000400000),
  (438, 0x80000000000000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000800000),
  (443, 0x400000000000000000000000000000000000000000000000000000000000, 0x200000000000000000000000000000000000000000000000000000040000),
  (461, 0x8000000000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000080000),
  (477, 0x100000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000100000),
  (494, 0x2000000000000000000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000000000000200000),
  (497, 0x40000000000000000000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000000000400000),
  (498, 0x800000000000000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000800000),
  (71, 0x1080000, 0x100000000),
  (73, 0x200020002, 0x100000000000000000000000000000000000000000000000),
  (125, 0x6001000100000000, 0x4400000000),
  (503, 0x2080006, 0x8000000),
  (505, 0x3041900100000402, 0x10000000000000000000000000000000000c000200000004),
  (403, 0x2041000100000402, 0x804090200000004),
  (510, 0x3045408100001002, 0x800000000000000),
  (501, 0x2021000100000000, 0x30000000000),
  (499, 0x30018013090c0602, 0x100000000000000000000000000000000800050000000005),
  (514, 0x1408100000000, 0x802000000000000),
  (515, 0x403c000c0000, 0x10400000),
  (516, 0x8000c20, 0x50000000),
  (4, 0x8a3008200a00, 0x40001008),
  (507, 0x8a3009000b00, 0x40001008),
  (513, 0x70010003090c0606, 0x100000000000000000000000000000000804010000000009),
  (517, 0x7041082109080000, 0x100000000000000000000000000000000806000240000000),
  (539, 0x8c2008200000, 0x40000000),
  (540, 0x10408c2009000000, 0x40000000),
  (543, 0x3041900100000604, 0x8000000000008),
  (547, 0x60018a1108000606, 0x400c0000009),
  (123, 0x2001000100000000, 0x400000000000000000000000000000000804080000000000),
  (77, 0x80000000818, 0x108000000000),
  (67, 0x3003408112060000, 0x800090008000000),
  (44, 0x3003c81310060800, 0x800040400100001),
  (229, 0x881000000800, 0x1082),
  (427, 0x882000000800, 0x4002),
  (354, 0x400000000000000000000000000000000000000200000000, 0x100000000000000000000000000000000000000000000000),
  (511, 0x3001000113060000, 0x100000000000000000000000000000000800090008000000),
  (541, 0x3041000342800000, 0x1000000000000000000000000000000008000c0000000000),
  (546, 0x60012c0141000d00, 0x100000000002),
  (544, 0x10003045920400000000, 0x5),
  (204, 0x42000000ca000000000, 0x10000000000000000000),
  (549, 0x10003047820400000000, 0x7),
  (506, 0x3040882019024100, 0x800000000000000),
  (550, 0x400000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000002000200000000),
  (552, 0x20410015044a0000, 0x10000000000000008000000000000000800400020000000b),
  (556, 0x3041100100000000, 0x400000000),
  (563, 0x83808080000, 0x10000000),
  (261, 0x100000000000000000000ca1008000a00, 0x40020003),
  (453, 0x6001081108400000, 0x8000000000000000000000000000000000000000040400000000),
  (181, 0x6100000e6b000000000, 0x10800000000000000000),
  (281, 0x3001000100000000, 0xb0000000000),
  (183, 0x401800080000, 0x14000000),
  (185, 0x5801101040000, 0x8000000000000000000000000000000000000008000010100000),
  (202, 0x1a00000000, 0x80000000000000009a),
  (317, 0x1001c035000c0000, 0x88040010000000),
  (233, 0x5c21109040e00, 0x8000010100003),
  (211, 0x20000000002, 0x100000000000000000000000000000000000080018000000),
  (91, 0x3000020242860000, 0x100000000000000000000000000000000000080000000000),
  (165, 0x4000440246000000000, 0x20400060),
  (189, 0x51000000000000, 0x100000000000000000000000000000000000000000000004000000000004100000),
  (191, 0x4000000242000000000, 0x400000000020400060),
  (86, 0x8008c0000008c00, 0x4000000000000000),
  (223, 0x42800000, 0x180000000000),
  (170, 0x3042100200000000, 0x400000000000000000000000000000000000000000000000),
  (42, 0x1040001111040000, 0x20000000000000000002000000000000000),
  (124, 0x1043900301800000, 0x20000000000000000002000000000000000),
  (168, 0x1840000, 0x2010000000000000),
  (171, 0x1841801301040100, 0x100000000000000000000000000000002000000008000001),
  (177, 0x1001000002000000, 0x8000800),
  (236, 0x883000008800, 0x1000),
  (257, 0x883800000800, 0x1040),
  (264, 0x600800000000, 0x8040),
  (32, 0x2048286, 0x0),
  (61, 0x10400028090c0000, 0x2400000),
  (206, 0x300000380a0c8204, 0x100000420800),
  (214, 0x823000000a80, 0x200200001048),
  (271, 0x1040001111040000, 0x20000000000000000002000000000000000),
  (25, 0x28298421030a8600, 0x9000010008000000),
  (88, 0x2080000, 0x8000800),
  (155, 0x10021002100000000, 0x800000000000000000000000000000000000000000000000000000),
  (114, 0x4001821182040840, 0x240000000001),
  (76, 0x300104210c200602, 0x800010200000800),
  (142, 0x3001000100000286, 0x800090200000800),
  (95, 0x300304230c000480, 0x31000000000),
  (194, 0x421000000200, 0x1022),
  (161, 0x4b047403c10000000, 0x41008),
  (150, 0x1000100000000, 0x802080200000000),
  (159, 0x304b80310d080e02, 0x800050200041009),
  (113, 0x1002000200000000, 0x400000000000000000000000000000000000440000000000),
  (9, 0x100bc2130d080e00, 0x100000000000000000000000000000000040040000001001),
  (62, 0x823000000a00, 0x200200001048),
  (63, 0x6001001108400000, 0x8000000000000000000000000000000000000000240400000000),
  (22, 0x40020340080606, 0x100000440001),
  (85, 0x9041300100080000, 0x440000),
  (94, 0x3043920101000706, 0x40808),
  (133, 0x1041900100000100, 0x8000000400801),
  (19, 0x6009081109080000, 0x8000000000000000000000000000000000000000040400040000),
  (7, 0x300104010c401106, 0x400000000000000000000000000000000800000400000000),
  (3, 0x2ce200000000, 0x10000000000620401),
  (27, 0x2ce000000000, 0x10000000000600c01),
  (28, 0x10041004100000000, 0x100000000000000000000000000000000000),
  (30, 0x2c6008180000, 0x10000100000600c01),
  (37, 0x2001640124000000, 0x4000000000000),
  (21, 0x3041920100000306, 0x100000000000000000000000000000000808000200000800),
  (0, 0x1000101080100, 0x100000000000000000000000000000000000000000000000),
  (1, 0x1040010009080000, 0x220000000000),
  (6, 0x1000108080800, 0x300),
  (8, 0x41040301080402, 0x100000000000000000000000000000000000000000000100),
  (10, 0x1041900101040000, 0x400000000000000000000000000000000002200008000000),
  (17, 0x1000020001040002, 0x500000000000000000000000000000000000280008000000),
  (29, 0x60410c2100000c00, 0x40c400020),
  (15, 0x1001800100000000, 0x20a0200000000),
  (34, 0x10401040000, 0x400000000000000000000000000000000000000000000000),
  (38, 0x4041410100000000, 0x40000000000000000000000000040400101),
  (26, 0x1040010000000000, 0x22000000000),
  (20, 0x4420c0000000c02, 0x4),
  (24, 0x1001410111040000, 0x400002000000000),
  (23, 0x418001000000, 0x18000000),
  (5, 0x10410401030e0e02, 0x10000000000000000000000000000000000000020c000105)
]

private def stream3_0 : List Nat := [
  0x9869313c1598f72284188112e044dea756350b01ea442501a0192796e0e4c0046c916744aec7f0ca038aba75000db02704f9842902810785a60cddadf01b15d252e107e12023cc13e27443208b9366e1d88803f6001b589795eec4838006d8651474c391420c40cc08162900036a6d6db01502c0611b6024a8256c7a63096118248d64a750c1ac2985098a290e708e7d87edf6888546a7a171071f62b55f4411981ac00183018038fd8951045b0fd800148220429cc3a6fb03218d0ac7584ac01020e38af05c148002009fb000da81717d3071a80880d018cfc524c20b81e4e8a7912a23a00bec01c290003ad494554a42780901902818d2be1593c8867d804200a4b12ae4c520008729e02e85c1102153ac2e7d81ac243ee7daa8ce624b31c358838648011b0fd89515e8ad0b8a40d6000270524ea740281ce12a23a38ca77d8578084a7000db13aa783cc044440852e85e8d980e7da1214f24b1961714fa75,
  0x3a6d89978686cad91971a509097cda0246585699597a6b6c0d6fc6860ab81af3065c4d8171c9696e306008cb1a2839060aa1688c1970006d8841194421670040036b6d825e47c6f7771c0af1af7f80f6000006d4dadb624c58456415897660045f70818006bdc13ed036fb80036c10aeedbcadf018035f69bc8aeb84e91cb0d21a0acac439ed58213598ce67a000006d800cd61af35c2341e9d0250cc81946233cfb80008810a00d0931a914de56f80d7db0c62bae13a2e4c0180007a11c9b3ed000748e586572600245c6c396194e8a12000da9b62c10567edc98a40a614083c2d3066ed6f80d8aeb85711d13a4b8c45b650f12dcafa4a1dc305b103f09011e60ab46c86e12fc2c1003f86898b01cec50905a26a21865a0e1542d1181fb000da9b605272614c2810785a60cddadf0180362bae15c4744e92e31161e25ba4a1dc0fc24047568b18c742c1a20382d1354f232c4320e4182a85a230726001b5b6c,
  0xa130d2492b9841e03c9f151e7502e09750c654468318ea66c08c0511f14060aa1540400018008a1144804500003346645119a0010720c2033180036a6d80ae2442d376235a99af07a11d481a332b29c3c3e32bc929b13fc01ad90b5b6510073a618006d87c4ea85d94e00245bee0f073caf080824e09aa0006d4db042888398a41aa043982d4cda2e08ccb7da797a6a6001b5b6c12f02c443cf35f1201ec8b7f81e0af448000da9b61d63e72e42d3652bc62db1364816001b536b6d8b08ca24c12e0adf715902200cd7c4807afb645933036181e7c15006001b536c10a22001881776de5b2b5b5be061f69bc89915dae05e0c0b85af4132bcff4e5b60266d8a4b36482062c2b003000db027cc29880f423c4d7c6222459e27dc001b584e0a4fb82985065e9243c48f3aa25c46c2d65e001b536c057002169bb11a740ea8782bccb99e1af07a11dfe499494cf406b3e2d674c4032f000da84288805d2e8af1cc,
  0x1dccbc004732d809098833064695970006d6148271f10a6141972495821e2479d512e236169f1000da9b582b246b256432e0f21e2479fb3aa25c46c2d65c001b536c4825782d3624210b4dda2311acb8e81d535e0f423bfc932599b20806ca74d970006d4d88fd9830f81e181adf60ab81832e23a2b8db288b96ed90771a55680cdfc8cb92e97d0720c1a2090550b45888c24e223000dadb60973ace28418898246bc1ea10000da9b5b6c3a87484bb0637660d82b033f6001b536b6d85656124c8f6bfd9835602225c15bf24ec48d209fb916234f89d06b319ccf03234a160e895d102d6d6f8187da4da161bc10b15e341cd5c4d78342e36c12de4b0c183304065a10447108549f1000daa38875664751988603249d8002413f6fb40d818714576361fb000da9b642c3782253ac6c1029d8b62df048b80abae20d0b8e5b8ee832ada0b9fb0011fc32c082ae0f40742c2ba226361f1000dadb631e3f6cbc01853,
  0x6f31b24531a65c001faa4407b0c6160411129893001b44600028b1e00c7c5f58a40bc750eac4c972266064153e2001b604e48d1e8c90117e417a371d435e1981ea443e2001b536c0067c49b0530a0cba169bb44692495ac19841e43c2c911a750e944c59129d709955c00c63aadf336044bd08f8a030550aa020000c0036a05648d64ac84461e0e944c0b811ccaa23000db197a412bc4c42d0214f288c46b5335e0f423bfc368654cc44d2cc23e53864100739118004467ecc18645be07a5324a08e88c0036c8169e44435435e0f53c8000640ccd2b2f000dac4bb2e4921e43c1d465c001b502b2471516444865c1e43c1d465c001b536b3289316102b12e48e2a2c826c170301d226c00120c8b0bc57997bee2b20449b4737f08402b136000da82c0548f6744ae9a07e422dadbfd030d71f69366bd0b1b008592c7360805626c001b532e09e1602a1593a2574d0011102b7dfe96c5c0091711575c615a5bc10,
  0x859132398890c0758e995e6cab91b13f76c8fe4c5bf80ac88c0036c0a217a261d43a522c2386f3c4fc8f8a120001482719233d1e9233f25fecc008a764240f499a448f81a02f15e7f8041c514e4eb1b04595d2e640c0c4104aa32c42ab4206001b50ee206e50818006d50c6160421127c42f2115c31b17031a312b7e450327808480036a0560b817bad00cc48af1d12ba5218a3626cab7c0c2ca0d600db22e04c4dd17101d312b8cab05696e3047741042632e212111668440048b3aa5398d08d049228b61f10007c58f2127d62911183d08efc846ca70c0579fe3cf819054520006d50c61644c1102143015e826d8a069356ca20408b646f2cb8c581801903dfd223000da82904e8f6918c93300229d99715e07ac25fe22379e1a1093821030ad3ab0a6a8c320830e198fb95030f4240005fc1687c401f70006d43b881bab6a8001aa08582922840b1a424848003b19142058d2756a800218c2c082225bc15d,
  0x79e5540da11000da8272e46c466db23653a6e280dbfc2aa0f03419d20e001b502b2043f0810000f21e0ea103000b910840b0b42255e10200014a4784e2bc8402d189314538190102443f00036a6d92bd8f31f5e841c521390223f0813205eac857b3823c50d00d87861a578aab0c6121922f19b148001b640b5831cc443cf5026bc0dc8b0f0578aac120c80eccd9020012be47c6f09c66caf47082406c1e15533a1a07e0006d40ae00448148001b536b498b08158971480bc2904e2071e8ac9921dafc97fb304ec4d82f15e1f84090e21a1600bc0036c8586f0448fc434a7c5746c3ee7e4a70d41f8002459f15784d8003eb42488c9b03d05f2e4301d405e001ba15e5c8ff1c544d81813c2a01048c53808c6c3401041782f0010b22643111218020c4d2bc13dff0545c89180882f29c624120100644989b0006d52fa3602e05eeb403312328575be40a628de0304bb422b289b0fc1daa7c178006d412023bfe,
  0x67e040078807c45acd1b036c9175b2b063a23b80036a0a4138838114227596228b10088cb316b110c0d6fc5d5c0c19712e396e3047740156c33c678006d50480783d2450b1bc888606b7e2eae060cb8971cb71dd0655b417446001b512e4809600785a3acb10401662d622181adf8bab81832e25c72dc608ee802ad867907000da9b61076c502d2aa230b522c08ac4018084c188d11097cd784807a68ccabfc6c8409b29cf3a21902e956204001b64c0503228443b14aa0009aa5801e201c13b111088c0036c0a413883811422758e7ac4204200063fc6f20f4d79070001683418931455819024020499088006d4b91b12be26a040079020b41a0c49566c8059b296d3a620083800588758060802d64080036a6d625c5210395e578812e46c4b049ca4602241caaa11336d91b29d379e225fe434078168ce8a4000191089d4446844000180365ad230006d8748f107010a7c5bc94e2ce039118000b522ceb064,
  0xbacf8e88d10001482721133a33c0036a1680ac5a0000f21e0e905c0d464c658006d4db0af2e46c4cf0678cb1a23b8089026ca25447b642f6950bd18b07ad6d81adf0b4a3e4dc688ba191af3066c0ff64b20c41c350550b44602d00036a870b85702df2f460c4288d8580f423bfc266654b581094e1744015639c1908100026a9619f81001e2009d96b090c0cd1c5d8c8c199f1d11dc001b536c3e6a404acc109011d701b05bed4cc18d1000da9b605209c32ce71d13a6b84402e05be60cb58887f86bc1e8cb00023c4a9cd0d03b808a542f65e9adb035bf1a22ec576bcc19713605c725a5b8c1839005098cb1a2838550b446032c001352b40400a17b1dc001b536220433e059071dc16a458115880913aa232d6c0e2eb063a2d9445b644be68c240cf0002104033f5166e0320482ac658d185d8c87459f275000da9b614d67ea04c5cc00d6b91b1089110d92454302d4d956f9ef8aeb84838006d4d889aa58,
  0xa41394547a33c40970c575be5ae4508019e1602bac53a6568410ff548a8c820ce820338000c3182ade208ff1fe000771f211a408000ee548a7c7f8ee00030d5bab51fe3b8002bc63433c0036b12e07e08b8a103228e8c6c634af05a0006d6db02882f1689256099c09d12df58970bd22cea1d53c41984c8853980bc0036a6d8d9c158b48970c21684e8f66482f1d53a44d84588d5c2efdb32e05be5a8c00846c46f5b20b4000dac4b8a409d1ecc93f20bc4d85a000328848520006d413cce47a3240ac2f1d26be161af2bc4805398d2ff023229bca466b603a341348620f4178006d4db25d0036e80bc298501490c2168411965785a2e46784e52e81111a33c688366a668ccab3d94ecf8e89e10ba1692699d048190ab003000da82904e3a066cceb3d0d0cf8aa9d348c200688006d833c68b535021692699d0485ed2f88f0870e0caca70ba190ab0cf000db1a9a810b522d6219d0481912f95608668ccac64,
  0xdac4bcaf959044520006d80bdba0a485aa38dd84e0a43383a9021ff189991ed3dc234178006d40ac1aac1256934468205244f819102000da979a4905648d20af2208bc4671020ae160838ff65f18949332116234f60ce000db03285e860b0a460ce9366bc2c2df10c7ace608d1085a8838003a47542b88d1fe7b631332208001b52ca19c15c7f9cf662cc8810002047c94908d19c001b589719c650520600b8748520006d4924158a4168578520006d4138290ce0ea9d87f9d40561816092b592b219815a048080ac13e7e00f01928758c234670006d448d64ac8660568120206e63fc0036a4931ec15a419163385a15e19c001b63f00ca179ddc8c3250b0de37411248e364a472609042bb72d80f0409bd19c001b5b6c05e3384bbbf85b0c14704e0a4648cf05c2040bc000ce3292e4301d419c000270753a8648300ce000dac1795e5c80800f8ce33813c2744b12ef51e782f000da9b602b1690b61828e,
  0x48c378000d191e1e1df9d511a22c8227703e3440036a2bcb919e01f0404107f9d53a03781583548a344088d10004082d15a1bc924ce8411bc001b50de6c4200b596648cc0d6f88810d1762bb065c47bd71b6596ed920e90c92b28d281070863780036a6c474c47b656c843020ca320e10d628e01bc4286fb6d5d6bb176aee5de390728e123a484e38de000a54e18e1224a58708001c8474739c81c8000e29ca224bc073296216390001101c8394700e0000390709c21c8000e01183843814aa961ce380001101ce448e2910000a60e40e123aa5c8800058c6d0710e807a41c83800247265978472623887410c220a60890e738a430001bf53242c8ba9821800083a99220431e9907000394741c43924487400022645ce31c81ca41c000e21be704df10b1c40004688b3d87bce9ae110115cb5adf208000c514e3120840803208c498810006d407cb68ce9141686782b06ab052288d0223447f8003ac73c400ce,
  0x11016a321e167c3780036a1c4d88733656c862cd185a08639423c4c264040970111bc3780024d492104728000c8378aa84148cb10728de0007446f85d370654218e6000da9b589367c23e1833d39868c400433703940008b3a274d708848ae5ad6f8e4000754321cd1c44b80814e2e6b182d086084b1071000022378aa9560829180848a2453002d2c493823c430321be6b4710006d4db0820e06c43881583506cb04cda4d89b1a42d0886ca784700001c8388ad2400b43880036c94ea3e5199549211c720006d4379b14a30ba745b2b6431668ccd84308e984740e222038800249246905978de37037c6f0006d625dc53d41c2001b51046c47406fb656c868ccd83608611cc49320b4568740e22203800036c3e70e0403062d7175818df000da9b290c5c8d89b20de000138290a485b0c068b741bd23c3c3bf3aa234459044ee07c688006d40fd2495e49469415ae46c407c10469482411b285a3a074cad080,
  0x8e6e38121680c8001b614805e190288cb09e740e78940cc6cc5a47a81e1ac188282f25906884819a668178003444a42c00e29c3440036a6d833415ca953c6b19a8fb1eeccd0b46210acc13a0cd000db0618c083a30506a2e1f63340036c19613a2485e3aa751478940cc6cc5a04708092560bd56aa580658006d4db0e79d00cc2505a1cc366d4a3d06b07e0a0aaa6569e045a897e32e2163626e196000120162ac2d000040062b0c9212d8100d0358002bd04440c7339c13c3200095e140af41105e001b64bb5941adbe003776f40178530a034465b740c81e0e928f0b8100ca803000da9b63124925798a02b5c8d880f8204822d09185a4f30c0d90311c868ccac6994ed94e88df0ba739f186407a736160860c8001b5b6c1bc1e43c10398432ce928f12eefc2e4303646542104748ab04cd88d0766e0da08f1bf140668c13ee7e0808cb000da9b615e5c8cf00f8201c30c0d90e41c037815836582395481a3,
  0x7e411c18a524a203c688006d41acd882b06a0d09ec120185b4358006d4db0d60873a67599f05a67a62cc484e0d6001b536c0c8930159ac7e4224240470d63342884e196938e79590621a17fb300224889246201c06d9995d2aacd42c4a980e30060aae45c3ec320006d8a3cca05e19a000af2e40d615027bfe49c740e70310202092886b000da9083628e674db2b640d60c5fb9230d6000659b13161ac2b99f0d60002705233c32c0036a6701059ba412ba15c358006d4db029caf0a0579723620d674cd99d66ca169b20640800c52925101e190000cb3366c49c84e0c80462498b27a67c1a05d26653807064000da8158fc31632c000877145940786b0000d420a4149216908064000da9dd82f0612a0178006badf21682f8e240e2485c0c0682261d48d0190a3b366b60bc0036c0c8144331d51286cc1b40f08e6b0e62c110a190003390c918c1fc2e10ee284196503ed24ae3370c8000d8bd7084105ff131,
  0x606c15831d23961a42b0003a623c4a9cc0aa1a433ca73100bc0036a6d6db0018931222299cbf605e1901502c060e8895c6b358c7843c2e08e1202b4718921802e1a1670cdcae8530f2758018006d61ac6f0d112c9e0480560a263925c6c01c5742b0006d4579b1010496150eb1d3398d942b36431815800251914c6a3615d018034bc8de0003442898e4971b00715d1a20023515e67e04007a4b4c29482a0823a63440036a0a6140eb1d32bc169b2b62318d90358006d4d75be42d0c91c4819940b8680aeb5c66cd6c320006d4db0a406463c1ad2602b358fc8438470903781883f1be15027a4e2b2344123300223819880e6665759a85895301c600c155c8b87d8640005e63f81b5863800015e39c344408d100037ceb0cd0a21982724e2b2044aa81b03c4a86f8008e6578688df000da865bfe624758ca3147fe00c2bb5d340575ae35b1bc002578530a05799e06b1a29241f13d0185a0b680f0d6001b502b,
  0x51cb08270760ceeec738b41c22002b0d10d637d738282aacac6f02b06a0d89d24a07c2940036c35f2454408f1bc378000590f4754e908d116c1a2eb033005a80fc8a4dec68738006d4db0179cc5ced9c478861bcd981583506c4b0deac5064d9065a926c4f6c46a4b300078708006d9270d7c8c8b0185729d53a4235831808bac0c6f0006d414c2802f100158688e10563781b25d0b4234730a51be4e41f03a330294000670d30d4730006d438a188df2720f895a4a34a660190e54be6540f0772d67347208f63ec8191324784ab1550dd14a3e1020a5000184312931ca001b514d6c403db23658681dc271d5294184720000ce1a6260e2000dec6f0de000da9b61af1c0a043b06709d1d2490613a27558308d60a5a9818e10001542d0df1bd1d6481912720e870000022918aa8df000188309fb3aa2346f000776190358d10000bce983611f134e606705e000401660ac1ac0002803e57c320006d42204316a,
  0x96217c740df2145192c32b07e3803b06232a17c003bb0c8598850001c214c280ff208234458843a25a9833038ba41c0010120465430ca72080001b03f0866b48100009c148e81010002182b1cb1087343b05d32a10c1f9b81fe0002a8e80acc698c3161c2001b60a51bc3f16128e7761d8270e71683846f000908c555dcb11bc378000530a00bc7e00010c7302c853635210688000ce1547444b6352102985005e2940036c14ac555dc849623782b0e828c37d958161a2b09473bb0ec1aca10fb0500d41b4b44a07482b86b0010b248a88335270190fb000db02f8d11c01d8311958ea0d8d78d1000da8701460560d9a7a5d2722341f1cd330d49a88e00010b23a8e0922644ec0611c00002a8e61d0001b502f0bf12d610760ceeece61466a4219a7b512cc6681404358a3780036a6d81c839b124d67718a2e190915d6f96a11b2d4ea8760bea3e601950aa380200df28ceec973f154ea847505f000da9b60a5,
  0x48ceee3a90c0007c6370ff000da9b5b6c12eefc2f82a0580c23692b8d72a07f88c1246b04310b13060cbe80d022fb483a732aa14c2f8006d86cc2484820e7303d8590f463c858000ce1543498d20e001b60e020e3fc709ac1f62182b03d92872c422843d61747f8006d4dadb609705d27a18bbf9701101ebad80801e4e42f3504a24a0951000448097d519008838001c23ec220499280f64e1983d41ec3d3063ab17446b033063fc0036c35f298442df3063ec000e01f70ba188471c0001b60e01f86b21708608611c711e43981843105931e3ec0036a6d81ac700309506be530865be730c187b0f4234ea8e0000da9b58440920b81ec2e9390ca352890fc2543d9cd1c00004331a3981646f0006d819c2a8691c46202204994e6f44586b000db1b737c3641ac6f05f584a39dd8760ce3818aabb28c158b332b02204c7d97006d2d04a9d50be0025c1011ce234458841fe37cbe16603e38000107908c555d856,
  0x7b23b4000368612bc850df8ea4980036a6d8eb4de1cc06c0d596ac5520645303b72581399601b272f6d959a52ac3918fc5f644c91e12ac1ba359143d915c298ff922000daa458570b4460309cb3290c4c832d09c0d41b32c4c0edd95ca02a84840036c35e4742c85309e1e95e1e377622c469ae076910cd01106411a3a95b6f0498c001023a001b61d6230af140bbb09d248d71d3076c2c39a44334fc22f01108c78d84c756f0234c011d00122c2d06132923027118000da88b82b2301ec3b0623ac6543803689445c000ff1681e8309d6398214b625e9140d18d1900b44600036a2262d07f87a0c2758e632d10a5b24531a0ae168c819465813995c8c324558aac3103c0fcaa3b707810a19082102a488b8000f61d8311d63106502d113000db0338550d2398711d23a8c858d0660e1212450ff3664402031e63e4322f98b218000a714d048040b411000043029bfe064118d390c000da8e9b656c8d88af94d,
  0x8011c658332584a423336372208b416d8fb1d9dd8cd000c6827c0f9150c4b416d080d263b3fe7771f48c0006d4db0669d68540ac1b431230474201210c2754f10cb0664b01a046372208b68df8244e066800893230271210001409311d000db03b06250c45c001cc3ac214b64739152bd8d479230138668cd000daa4231557651a4d4b15a8d3c0b061398758b696c6a404c42c663210202d1d32be75d3388b244ebc5f8ea44044c000ed5e6d69a72f16a0991822638b2c1a2eb5224f1987680022e3b43d8760c444ceb1950e00da250ed000da85a11d0563b42c8530f478c4588d4bc0d01a99a374118768003ac484769e3116234e9a5e0e60d01a99a374118768000c273076b523286423304e068d3e4625e4c055446828244b08a7c1a1812b8408ed000a8dca0db2440020d0c11810f61f0b315280c600006d4140e61d365a22c9112658a6459603b657264ab0ed548a8c6e8ed000daa0d0c11da8061f0dd,
  0x6d45185a1cd69e9b1a94663206460405a0620cc852832720ac820001da3fc820540f42d0ea88d1085b07f8002081d82886232a48618c3079e20c320df8ea4100003623042a160df8ea484000b42090c6183cf10637cb608d3aa1864810c3220e81d93927007c820008ea1003201f8104e01d90c000da88c10c2da37cb608d3aa410e68615bcbf8ca9915fa1388ec5c5ba0ac1ab7b2744b01d45607cf616d24a1b6bec140e47252806395470615e571040012642805a1c8f64530ae70e7fc720006d928cd7c8c0772648e80010021082118000db01b04307e6bc2390c10637c9d139083044cc93e07843000047226e086f96c272234322920a04300036c112220dd90c0a81e87f8ff0004303b0628966541f83608644cc43b12d437c2d3e2942430000801086e0898001683fcb60611082008099507e10cdc10c000154348e63a47507f8701da001b610c2263b48bc2d3662d0668590a613c3d40f23075618c35,
  0x3990b04306b0001842e1d20be001b536b6d817c6682a0580c1d14a88d64ad8f04212c230491ac22e430358ff084001b61b32161202389031c92c8397d3061640f0112aa430000420d63fe1642a08e1101ec2b33022c2a07a3aa10800088112ec4c1c8a1000358d17d0b2044aa8ff00019c2aa550d6001b606b1fe6b08584210aec4210006d83fe160470880f4de9981161502c87a3c63fc00042762234429cc39a1507f8006d52298d46c916164e58613accb64805a8624107f848084645bc32c2a8cac210000a214a39c39208001b54aa4966640732c29ecac7f8001c41ae170490d6001b537c19a3fc8bc2d79e20c448e88542d01590c2d05b24246b28ce59a48999620443090419a001b536c22f0b45a1682d8d244c9d539a1e830afe1bea197e90c09d2c0c88285f85557d90c0000d8864312180007fc8462b1ae58c9a0c21a46f9465a80593616d2d804c468882081d83a07032a57c8526972a0787f800,
  0x6f6658671d623a0f044888584ec60893005e001b5b6c12eefcdd9b205e3858ac840ad2c4740a506c3f017800859240528768972e4ca8781e49ac840ff18e50ca201614a0010220640e2ac7f8008a2a84608f20002952eac211a1e0ea8a5000384790361f815029ac277639c708006f66543a8fc0003c82a0590a613c3d06b505230790006d83c82885232a6526103f0861e2519133a4a3d830478bac0cb516b11a3f24e13e2d204c790000766d047c50182a81509001f8001b606b2306be480a55849743c08d3aa3c8003bb8545980f8a5973308ca4a30f1288eaca111a5a8528006d61b03aca391928a4787894225cea96a85a234528000ac210431cd0d60005282f0d60da42315962655bd87505e001b60fc06a0d96128e7761d83a8e732c1ac0036a0d72118ac6b962378179cc858b9c47c9c8b00ed72c0832274983305606600469d50ec3347910854e0bc00452546304668001f86516104e0eceec73c8c,
  0x623983d1cc6a42163317e69e5540c01b254398000610c42d0ea0e662b2123f4b108c3ec0004208c16427b1a9145b4b43491c263dff0401cc0002404306603e3e92977729470800398214bf16c022204aa81b58611c201b536e0ec2319a08c002578532d873042842000db0338550d238a169171ccc68ea089643212450663664402031e63e6c47945f21062c668460a6ff81e8006d4dac2102f12c2304937c22e0a81646b8540f45285c0de1a8f31e73a01404a9ce05e000e588e10c74638850872294000670aa41c528440b862e1c85007a001b505f05e0a8160309511b63592b14ac781e9031c21643d1883a81d4178006d9240de42c1c0221e4bb130620181c718bb0e5830e10007583787589a336070fe182a7c700006d4dae5c0971c20a8184041c01124803d2512702a05309e045421cd2b65444688401c5a81e8001c03ec708000ce154c40a5000db01790332819c36075321230c91d43780f81f87a,
  0x36610c2383607e668cf1b10781049f2e41e44206685909f3018ab1962e0c00036a6d6db18402a0580c25446d60f0a895b1e10e6cc8584910a6854798d60a258470596065f4e99d60221ccaa030000da9b602b07a0a81603085441c9588708e6cc1580007adf01e8006d4db05a10c0560a8160309510a89588736642c2408531c5f82c8113ac55655018056001b536c6f86c87302b084c54a326c9085b595cb1964119dd86412850839cb60560025914639a7543234f6a41c9f846608c0008b8b42181084a1013ab12430842000db0d98360843ecca0613a8400230420012bc280530845a0b690a3ac03c9e85a2be53406842000d54b010c0006821ac6c200000270fb0664a47e00e8fa559dd8112b63ec001762f20607e00009c678cd0310684b07d8002ec5e40d8e10001082305909ec6a451682dad247099e3340c4200343561180042a7e445c448fb168af624b491cd1ca3c0e6000138212853cf230c803f,
  0x120bdcecc5b5f410c0036c1d12c4208160225d992ad18c115594ad36550ddbf89454cabc4e3fb084000a31450de170ed041000d85ad35527cdc5b1c696ca0f40036b00c065dfbf66c2d69ab8916b2d8cb14676ca4e234819000da9b5b6c830d018887f0fcc4c15bd105e064030226c2d69a734507ac564504b0940c0f41f00540b02692c253301608450b01f49796e07e2014802b000595bc83d000db02584a51c0c00036b126245de02f000db1d9b7a3d012c26484866c68158006d51a99fb126292e1d682f006f7df2007046055e93616b4d55dfac8684d41be3716fad49a8925266d0d64b445940ad34c842c6dca4d028810500018006eadd81882b0000ac01803000ef403404974e45be02f000da9b5b6c05e24c4888a22e0ae38c490c21701805507a0b21510710e124d982b000da9b637c3c4c68818e210f212451a0366c7607b1c08e0fcd8841256c6db78f219a4201e8006d80c1be103898754d0094,
  0x660060123312f26d84c048000da8242fa0c21897caf71cc400211a13400e02819f0900005a0fc2ec250088183a055427900000406388941683f07300008c1642404e0a4406389cf1082d2598fc656038ab048000da9b635d05ad6e1bc68106250f405a0a079e50adc08ecbc1904233e120001b84bf159ddad92e211c001df866138230006d5211aeb150829253547108451dadc683401e4819493b42400b2d32ceb49688410001bc3505c3ce1080035d082d6e3404210ec6a360550b27582d4b3340cae38946082001b5043084b44070558aab4cec9da65a1682b997340cb03bc71656558210002ca5a006043000da8eba675f40317c9685ee1080004110ec6a360550b2514e601610a5b0208000864ac740420821da38b4f022058bb16d5a203e2a93e5a60c8ec9996a5198208006d4dac4b043022104338554cf0cdddafa4babe4482f72ce10c0036a08619c2aa67866eed699755a4b4421800082058b6176,
  0x37011cd1adb0480e16c97e5882601a9af18c001b536c0f6dfd953298c0c94b2968776c7c0b37e27a53d9010206e40cd69af3300e83d800830d02273fb182fbc4e0cc3eaab5110af16e3550e97e1201ec0036a6b6d763404818c21c3dafa0c21897caf71f80900b00c200558730423426801c05033e120000670aa538211a13400e02819f200001b5b6c20019c2a8693d21ec2984f34112ce784212c198710f22203d9ddbb62a2e143d8006d6db0859e90b21ec2984f0f46822584212c4005a16d1e5131c28f67184000004e0a51c4730b401c5b08395610a538089e577614cad90b000da81692b086c956880e8c115594ad3654119bf8550b241e27437182fbc4a2047f62b44e0cc3e887cb884218ceed2539518c000270522031c4ab1cf128cae59907001228240876351b02a8593ac16a599a065614a388e62ac038240006d4dac240670aa3a0230965f418a25af90a0bde1a08e104fb0e83bb6685b938333,
  0x10e20cea9d06fc2616e3bb36d158b72d9200001b5b6c1cc5a0120fa7760809f4a20640e125c710846854783612d136258531f40009e837496938298793ac3e80009410e594eabbb6fc3980036b08e19c2a86908c21e1b85309f12c4b0e21e43d9573b61f4af8238006d4dac23c7109c148808b439e2503d882914738730733be3ecf30598d80c81c0963ca66465c2c65acb01a031656edcaa047000db0de9ae06c3ec7d800634164f28854bc5f808a430786d6190311cc001b50752d05b095b25052c9d94b2a6feab83d885120118b68590b403d5913e13a0c81c21f3330b1c187b000dac2504e256ab4f2b3f0a71c4f30962da03c9f0327fc6647b87b000dadb604710e7a42984f0f512c4b28f1e43d9db2ae57c3e8238006d4db0230596467a5910940f620e2585a0a03396e0c627a11d3932564eca59537f89cac47fbfb182fbc5b8af198ab50e97e12011c000247880809584727c0c8238006d4db01b902,
  0x758ea07a198000273ea33c6681883a8650c41e25e1681d4701d40f4270000811050c149037082001b536b1262444504102292560c7108411c333255a2c9d693295a6ca9bfc4e1823e84c09910e40dfda4c198271dda222e22ddc72a40a20440036b6d87a42984f498682259cf7760de07896772e3de703876e3e80016802c59c48085206595263bb0cc001b5b6c08e45d471a2498258408370901b4301cf39c671d70510cca78cd0f71f27d0238006d8a3c7903837a0c4843fe19a1200009810640e25847000da9b584808ebe8308625f2bdc7d48a2004408c0678e242c8084e168208e79ce2ec384bc8730223ed2183207067961896120b08e63bb73a165210f71e6aa4088006d6db08ba8e12d0d47944c0b233548108230001b64af0a6141481d30660c4411b822e001b631a0aa166361d63981684290b340a4147037062204cd1b736a0f0880006d91c4808b41045f92f0114860f0de9b506242c00094,
  0x1fc00126249582eec303b975c0e1dc1210012bc29850206cbceb4303a69242d1001043b58d04e0a4755630b4332a0c3083606b265628384c04880dc1a182ab21f0dd1c83b40036c980a401b1000003b0804af0a614081c3086ecbe269d64921881b05a31c3b00036c51c2047d0482001843d43720000126249582eec36860772671d70388c40c618bb8660ed1e715a76e1bdc7900000db0270521d89265f875082930ce47b3ac7507d1bd777188300386610c4ad118048059b8020562e81b91581b23e47b8654103b00036a19819c3a8b42012bc298500b50c1979d36346381b035332209629a5076980910ec23a3b0000411383e92599933d1881883a6610ca1883c230981dba6258407a551000c322d8d11d75636de3a1e1662a45aa0b200001b641a1828988e8006d4ed07611800054592c60652ca9bf8fb0b2c69540c01e6ed5d5a034322cc80000706731968858c2aa1958572a83ec0036c0720dcdc8fa
]

private def stream3_1 : List Nat := [
  0x22023599c2c66a4765489c000db0de99a5840f1dd8fe3cc17c5a3b71bc2ce1633323acd6548b300039c4697c58a6000c0fe000dadb644b12c25c418811fc3e9928488c01e830b283d21200036b6d82499908013825cdd83716614c281d311e730802490f12fc290f289aa3c669082000002a8672004000036c51cb086585209ceee31031082a4998432070460598671bc66a161264964a09291d0c23b61f8d641683c7b8b3000234739d358ab9c0f458300b94940006d43b03a92569a39da62c5694549d00f74068106d126000475580ed0f4a8d628da24a00150ac31b03b4001224923b03aab02b430dd00f9432868598b3000170301d21d8001b536c1d8d3476b4c6943f8270520823e8cf0318c46f5980382443886609c3341d44683c168395db95113800124ac10ea234ad2c60484880036c51c2047d0482423303d0690c30ee268cd39814418b2d33467a30cc265692ca814f03ceedd73c10aeafd4f8fe,
  0xc4be4e89d05ee239811cb6021558031a2dc3180036c51e1e1252490d2394cc03e2160f16e4565b24952ea5f6a7310120fe24c31847a6072836cfd1f51f00f800380396a74e68f70e089c7f8dd24c001b536c3c21697b0c65ea4417a0c6000eec322610483f93011011e7354e9cb0e03dc7fa181ba494002a06d23e1b429d6cc21a349706c4440000f51e87e90d0dd15e8607f0001820fa0dbad0568199f8ad4ba97da98fe8580f80036c1b48c8590ad4622b40029e1f23dd0d1f515e42c0036a18306c75a0687c37457a271fc0008084e39c208240006d6db024249498b04238961182604e28e8601702705251410418c322302cd4f29f1f211c0036b0903b04e0978e3308239cf0de11c0036c51c138809e611a2700036a6d61203b10109c19c2088439c3e9b399e334d981d031864d91b109c12c231614302302cd4f4a91f23dd9aa156662419897c6601200036c186305168b3000dae1891816625c8589c,
  0x264f8190bb0e01d1349db2be1919681e72b184cc047000da8cd32c65a764e688d176001b50600db1c4e786f8949a56fc575c4b8e5bc1b75ce1126328764c9d928b2000db1472c2376eec1b847164520a10550b21d86fa924962652b96a06207925047000da9b60ec0d81d4f328a69ad31a51442820900b370040dcca183a0aab04468884c25c598462666cd6548c18363ad1438b164001b50472905082a8590ec518e619a69ed49a8847000da8360751d8a28f303169ad31a51442820900b3702860e82aac111a984142c50b0e7dd0847000da9b5b6c62b228800470a72bc281bb0900dc8b8842260c4d183807c2304c37e582eec598c64943503110b0b41547f198604c05800d311ca747b8f84307e86d0bb1648d01f0002205f1502a22fc34c6980058ca906e9fa1a82d4a69fc0b4350000c60f242c7f1010aa1aa1c1cb11c3180041b1662cc0004663442c001cf53c738478f97468547b8fe000da97d05c,
  0x2060dcee26b0d4c1982b032d43009f03851e1d94989511a2648c2b254c2847509d3f23000001301ede4a18e8180001b58977331f81e90372d1c07406128c05809a6c2d857c2d3af3ae99dee3b014e001b536b16411d24a4c582d64760a712f26a088c60da4f99399c064c95ac3562b0194a1b2b02c2eca487408e001b61bb8961d4361493383020d8f443429df38d51b28c8538006d8e80780f93fa3546ca32180001b5b6c9622c84b9bb584a381bbbb0ec19d4919a1a6255968868c25999582803e5189f0750be1b01c118078540cf1af7180c46021a4a03e5d00b200076ce62e113315cb52df1a6001b549a0d2184590c60dac9d929437649a00b26c2d85b43a86f11aeba253cc53e3d0590006d4ca194abb3b4ca83a86f6ff12934aa65be3aa2bcb75c4b8c630001be519958164d85b0b681327c0c85d8700e89a4ed95f0c8cb40f3958c2660590006d611c4bc9a164522588610d237ca332b02c5f8b6a6c,
  0x60c0900b4308ba0dd81b7014ede4b493e3b023c1c03c0b6461479af33a0d86025f050b1451bd65423b474c3f1aa11c0036c16a3b5508e91aa38c7f2321f22c4518b044f0f4550f117a2f14d0ba2344711c0a300081d028af1d2001b60c1833068618fe3fb0f5144411c62d4550f916089c5e8bc5342e88d11c4702d40041e21e3546c90d46c38c0036b2003a51c8bc1c6ae54d91b1780008d1192388d54e0e31c60011f11f200ae55d10f2000008d1195708d4879000004588a41f4783f80012023c8f51d8bd2248e85e80011a26562bd6564a846d8c000003c0fa5f4d0234538006d8352588a73763001b9466562c8310760ac1580036a332cb1969cd1a62c8000561640e09f0560001547431a1a8000590df28c159958160260e06a26b2d7265ddbe22852842d0b2000db1478e21be1c8a332b02c3503210a2da3782b056000da92e93906266226c61132cb4ed9cd3b21c19414464ec946a0006d4db076078,
  0x7770459493e6540c81c37f1606f1c43ae51f3085886f71f2dd71ae25c0b7cb5b9079a198003892dab10ad4097162c40036a0d81d638cab3a8ac5acb586ac568ac0166e0365d00651ee80c580006d8d3446c6569415a180371541e0280533aa7482906a51e0e0d199b0621580044b524148550006d6db04b903498eee0893e0640e02b1bc10a6c01a8aa0eaee1d7056000b10ea024242b18290aa000da82b06f0d473cea19c66448598852244cc02b0006d44f9c99d2064484368cb8e2561993306621580036b6d921023896118248dd856492b04480aa16628d8306f8ba525818162d211c0036a584fb03cb255a25263045502cca56997a654c0dbfb0554cc18750a3154001b502d06e159dd8b3146c1a2eb032d4240b48a76561742e1420b215459056000db0ec8550cec68f00a70009a65badf5c715d710a3000974483ec5a3155699d90aac68eb856000dadb60470ac925608780f23b0819dc4d65244b86a,
  0x3c394d816b1382c060c1b40c2d4001f53f43e0580001ba36d14a1d8342700036a2d497581adf60b15d832e28710e9718690c32dce58c183623d0344f822340af866000dac4b08c1250c0588371302403302d0a014c5809c05a000330790a014ceb1d3398254339b889a0c4330006d45a92eb035be2cd82c5760cb8a5bae31620004c09089b0dce60360c4154c70b00001d83390109c7385a08e12a730b6099138001b536c05ab09473bb1661d86586709c2d0cca9e3cc3dd7d29d8b6bdcb416510c0b40036b492b042b0961182484c43006e198280531c074c4a90137113418856000b0a2589c16632c3605c53ca7c7c8660003b02b0668600dc58078206140299d20d42c4291d5132254e98560011301c19b3460c4588006d49305509c8962cddd8996b21b029075196d623db562b40900b3700400e8ac0b00ca790429652cce35c63a04343e4580005867481437258a2c00036a6d6db04b866206c9526460,
  0x6a4544d835164af61a7c6018e551943830aeaa05a0001322365516864ab4630455652b4d950fb6fe3880007a0b20e94998e11a264b426264ab4630455652b4d9537f1b23006b0dd880358003d6835064ff8851ee8846c8006d4c7d90321644aa1923c21a0000142624942643d1d517a0000781f2d1018468613aa07c000530a0cbc6fa4b3322d45a8008600dc330760ce139259991682f4552c2196eec1d03f1a05a85881e1ce92833000132234598c01ac3347687a546b146e8d0000db116c411e8334001f93ec3dc600000a61406f8b54ba5b08506b1a22f40036a16a754e686110ad4885351272d3c1883a2ab264d801e2d62705841b83247475b4d4411947234a2a42d40009911a74ce609510a330b405a64ab440818e8c1154a695f652b4d9537f550e1c5a8006d8a38280530cc2f0850e816a37c4c9395200fc330006d8214442c019a731480e20d2420790bc0003a06fc302144e52f83f330928d283a,
  0x12e2d03a16a7625b16f81d02c0182a05929c018000060d2154ea1d229c1c0030006d890caa9561be388718620a24ec98b9500c0e94843111315d70ae2870b8c45cb7836474030006d81d03d0540b2a3cea9e20702344293e822e14b416702c1d0000bc0e83a03a0001ac37c5a8743302f4198513321d00036c1c438c9c831074a41250e579e2260342c27cf606dbaf29ec9463c607063fd0332843e3044f8b05481d03a000776eea0883127c0e01e431274f88120e30000dc19c317740e89c8e2000db0468993d27303088586b22c6b0001781405eb2f214e085a9390620e8d1a4a1cb0b0033d8138f64580a61368185a8006d8eb40313972ab181d290346e18449af7b036dec8b014c26d030060006612183102c4e4b686417a001b536c132234170076247ccf49cc256c504a86110a0a4150119167885a8006d419c3b04e1685b0b68b503e4f81c039862678cca4b07e0f05eac41ac9286f81e1c473472885,
  0xaa001b543006e144818e0196b09490998225a85896c27cc0c4591860ae81830f01f2f99120e90a2001b50512d497581adf942eed82c57262c19711cb3a4b8c4307896e59a0d41b832e31100510001443c0503aa2544c9d30a2000290cb584a481889511a26619118560b15590da0a2001b536c98407e1828e2061e0281d251ec181c30527ca358188f2d65a40981f000dac4b9030e81a45a0bc1ac07dc102402c199d70287965400f8002da07c2886f75c0a1e585572854ca82df718360380c957e3d10401f000da9b602a75b019d931227cc958a0388c011d94329168ca85e37f35e475ec3c84087e85486f000da9b607a03e7345e13e5b00e01cad78626bd6319a5ac0d16aac40de2d4a7b8103e001d729f7983d05a8002d45b16f81d02c1982a8b4000748ea06f0e8001b615729e91028b258c0ca1949e9654f3dbf80f55e4f8608d5160871e4066000da9d741127c0e218ae05c2b8a5bae30aa001b5866,
  0x7bef900382302ad85ad35568cc997c36302d1822db3f624ca17d3bf6e2c51b281f8d2594b4348044d1c980060002098aa662c21502908086e07c0036b830d018887f0fcc4c0b030908c54b2a686341f42684c5220580036a6d6db01502c2471adbb82205e12c089f086d229b905c09a174678160aeb10bb045124200d227c0bc09d3d816000dadb60161245b8ba88604a4902204925ea401d08424e9581b816000db00b0862e8094924c5092fa14808402c001b642c2dc1244029002c000b29672d0218088006d4dadb602b67ec480c83d6284ac1501107c11c2b02d00c17c0b04f0f41502c8533a47543a33b12e2559d43051cb087d4630ceeeccd19e66e39c1d16b2d4790598ed10aa855826d18e0180036a6d6db00f8670ea1482705112e40c6608979e1560882827c0e01cc3135e0d56202402cb18a809964a5aa303035beca194b058aeca9832e26feb8c8ecb702c002034a027b27c9f0370486696203c,
  0x5fb23525198014bf0ab2fb04a001668be046001cc903492cbc3b24b012028af815000f44039da0ee07c3424c3b32c59681500e0002d47e3ae07c0001529f18595815000dac4549a00e1f03d24c00e001b536c00ecac0fc7e2061c811b2f30404c0d42627222c189a50710b1ec0d71920903b0d439a66596b2c00e000ac3aa0c60900007c0e4b7c0b81c2720c4d28388630b22b8355c2b89622e30b52ddd2823000da9b624c4b41d86a01529ecb1969cd1162347d24e014025cc2590160f12f01f0006681b83327865ccc0170d45440a8006d801c0ac443040dc0d137272e55c903a8fc40c3949985807d633d80ec35c110632b0349ed21417401c003d92a036c110006d4dadb608b11a068128192fe74e13ac17c0b944b8e87c2b98a82e85d205a0d4191848806dbd903e001752a002c0000b81c724e548187c0e526597937078b112f07711ab180a800012028a80637361a034ca12b10a00d007000da9d6806,
  0x6249258a0ec0f21e03648430ea853f82d08a3a482c9c45a8a85584c00040cc21da0b412c0036b127274238006d625ced0770ea1a0c29d96a5199a79562aa028220006d4dac4b08c12509192b27652ca9bfaa617c0f8ec8a70c6b055709813aa8c1f000120238be8c445685c4f03e000da9b5b6c04a0b658a7e4929303a86c05861cac8456600209f00907c7684b8939385dcf31e401ecca2346209266e23865726220ec05805a001b536b1142341827a84e1c56fa7d5c0b8971cb78363bc5f1fd56a3f41f0006d6db04b80939e75199462336195fa446092f16430897e694c180006d4dac4b08c124b08f302c0d8610c305905a001b587c0b6c68eb9d81180940036a6d60aa2289612e01c12cb149293247807000dadb60154983503b025114d3416c650ea1b1a51d62a320ca788902454cb900b04a0001583306292c9c80995a4fa2303805a001251980140212713906e0ea1882b000da8539da5b0bf83aad7,
  0x3b2614a7b5269ed44180006d4dac1683e0982299432764a1344b8309341e23f0724923503b1850aa6981c49334a124168000e4f281a0385006952405a7380264414e0aa001b549a0a292560a4c0da1d44682c2b2a01980450604f8180006d43503b14f656150c2851658f759688d39a1440036c0e81b43ac832a2758a981211202cb9054000da8c298465920596c91398224288006d509e22adf058134288d40ed27481b9930816a50a804961141b9a586212426800492b043a86c91e2365098708a4fa4e17b02854ca90080a2001b504d1a81d8a784f08ed3da935130a1d436280906114a993e0281340036a39a7a846ae1352b8027800492b043a86c11b284c395108a0609f153028030bdc4310a1340036a0891161202c64ac9d94b2a6fea985f04c560134502490ea61d039060980006a0a70ec0117f0475fa7683a9853091702bafb2a85580704d000dac258930983503b49d098001b63bf93c8fc01806,
  0x12c25c0a85830c18426c7e05a0540036b1d91c448858000dadb60621a81853f9d53bd2681c075122250c2978074028041382ae5d80a04d000da9b62c905405565acc046131260621a92c4309d53bd2683a8942f0731d300a5b0e54abad7330b556b015000daa3f39920708816b1f5e8184d203885917d7ab225ecc9152bc2098000ef1d80b40b40036a6d8055260621a92c4309d43ab2683a8942f0730050085b055dcaad75aa6616b01500005647cb14920540036a6d601c16bd1060228460550ac09426c4584e0b00e04c30c1b03a95a00e0006a07693b269cc9033086142d04c500330a9ca1110114069a934af88260006d625c26c9a09a001b536c2a2e5c3606369e618c2c660ecd48e69cb116235709a95c0b7cc14260261580036c03405cc1055000da83e47e0f0c48c33141a81d8c284c058f281d0382732140b83627a134000720f06981c49134acac249508ea020260006d4dae120973b41d43401f,
  0x95a4f8aac2302854c2d4882103d9eca0415c314ff801000699e50710001f0390780706963a849096001b5325008c9d94329654dfc0084b0e2004001a60da0e02d2483ac0244ca4b3520dc388006d4db01700100ab00ea84b8861b4d304e7e61681c0e927d264081082acf65020b618b0f0258006d40b8028017940e09f00f846bd06845a5ec004002c1492f44378552b214c28158348d88048398d2b19b28993a61c00036a6d6db04989111473c808992f0e9a4187339c690ac3656c8d883780031c6301c86d0006a5ee83731c1a80036b11a22c4548b7bafa8c7066000da9b5b6c2ee9684502c1d8605818150c2754e908d60c6a58285b000b052488d038154ea95a2b21782d1a431c0e40a8006d4dadb648400eb4e2aad102a228460ec09a25e4d0610bc69124ac130c0c81c05511a0a964a5b498b2e3f07c5986c011bd81ae7f8560ba04885069007000da9b625a0540b0c30621a818423c9a09a001b5c24,
  0x33c4f9570370123108395644477c0a0c844280c428b94bc828848bd000da9b602c6822da41a5c84a23c020bc0001402d06d16c001b536b6d825c498b43031156f82c16a1a0338b30e02d0004a6071270e69cb12ab8617c5716a001b536c5a63b0c0c550e0c0d68861848754e908d60c6a5828b4000b0458c830fa2cc0481d27c934228b3000db13d49812a23614a5c2f012407c46166000280780a67544a8993a62c40036a6d840e389d40fb20d6f2dd0ca19c3d0cc1620b04d446793280c0865000db01c3c527d208049822b655c0a15358900d19a244342684d0006d4db12d3e11120e09f4820125c92715706e150d4b25132c9df9b281ec3a5e420418a2ad130b1000da960959498b656d99d08a4f8cd8090cb27c47c4690cf184c8887e65cc328006d624c48c71140002440f6210810540c53fe2780004935711822c0627c23c0031a113238470007a2154a887d0001b4390000e20041c1a50931d42a808,
  0x704f804c82496558ad837656050d482b1782f44c8883a85cdf987a1ecf20749534082ac51325878c9d94001000da85f099110754b987a5e80ad7a89e5ec0ac0036c4b9238a703b63e2362f9d56421e84f0be0002f1a7812132222119cd3aad483d46605665c4f05717a001b648e4b89041d88d39a7544287a13c2f00036a0165e592b27652ca9bf83b10aab4628c83fe0ec00418680aa2440bf18a420fb21e8802dc1d8000a014c1d8017ba224429cc002001b502c11e1d43288f000db03806707720c3e88f4b89283d0593aa1a84c88f000db02805316c004ea0cc112220c0c453526aa5084506f2652583f02e91c1d8006d4dadb6091114280381cf20219c4a0bc5a715568978014022419760a014c2d0b62980b00680b27a0dc1b03526e694d583b0140005e0bd0a014c2d0b639877c42b2135517c1ab1f27a2f8a714d0122f0003d102e5285f0006d4db241a5c84ac94023278eeca62332a0800e23ab7f,
  0xb01c0338613aa750410840125de2288a0592f0008006d72be41c2911f0940488a49c3e8048006d6db04b08c2ee1140036b00e0ae228811072be41a4c85219c0495749ccac7d03791c2384888a3be0ac0036a6d80b0158a00eb1c65f87419cb78404830f4b752e2c12b21256cc2c8acc684299d8d8115c999b056001b60650e120c3388f0146041582b000db0408838529724104988c23c0005316c338328009401f62302b0700249f02b00092d3d0fa1040ac0036b126244451e70907983980a000dac4b00700e001b536b6d825c49a5a3020b16f8085a715568c241182d4760670e00200000716a1a0338b30e00200036b118248f30480a001c0036a6d6db00384e0a4b296480112c2304917788a4056882c5a4b4cf305039c254f3c7116c0040036a6d82d0050015a63b22a8705a2184ea9d4916198350992f0022418500a62d8163ca0711d4d2801000db047a5a0021d432801000da8380670021f641c89,
  0x6e124059514980483394f016000280530161552324b2be084058002720fcd28380162da161d611202c0003506cf2805ba80d0168cc14a1a106c7a8b07567dc5780b000da8448997b0595632f40160857a9585ec19c6802214c02c0036a8e240d990cb2a2cc598049000dadb6091140741389e71281a21281b03096c9e03806e6641d0cb0a014c5b1a506c05c0036a6d6db12d02a0584ae35bd10a41380142408ab7c0e0171140542d87d2a41e45b015000178308603480ac0036a9140a8958150fa54a5fcbd02a002298ec02a19c308b53a92f00a8006d4dadb63100fe969bb82a04c001b0b5a6aad39a4b450100259f83d77eef9e8009000dae0c3406f41298887e6260998a811012001b536b830d15a5af8004f7a32af90fed01b8afa69a205cba680a01389f808000dadb6424302228010006d4dadb634158e00800b100feddd2d02a002001b536b6d9061a03126280058a8529141380402b5a715568845,
  0x3a938098000a014c0b8613aa234b516c09405c0036a582924d208d0aa0e41c15858d119b12e5042d917315a6caba05b05a3a6ba5e508802cf60758d255405c0036a6d92bc408fa498938658670c2668eac8b3a40e84698e60c6f01a3054bcc0c10980026001b5b6c016206578834985443394f02496c1c4320806787d08a02e02c0036b016228060500a640c2493901a5ae2216a07e0dc469a558c404ea8380b656124821026549bc86816c1c5ec0d704402c0036a0d2664e683c6a4214d5b51360f61a78222a02986b8b815c271e18e44082c0eb2052a43cc5609b1b88002d8795344708c90e46e16c004218408f83c8002224548f23a0b6001b504a2d8548468680b4734ea94a0dad482580d79454197b4f332d440680003807495a4b65e1280005548c924af8672a00480a16d092001b607d4985443394f02496cb68380284f80600002e5a00580c086075cd08903056ca50530b4758058006d9110c116a,
  0x2b0186438db7b22c0533d609400072ac64920842a95807e0005b1d43ac0ac448388580b80036c1072bc40c8a1f50940ba4c2fe32c9e9820ce184662e507f22e55432635162112e790e36c6921b555068110006d6244809cf1281a2128182d00880ba4c27a1841b99949d2a8cf0350746ae230270b20d06d82e08106e0d44045e8045b818000878600dc080000530ae880a784d82e000da9b602e05809d260cc398d49a8b4f2a815c1a0db54706d17a2e1b826c55a0a04e001b52a18343a9012251b80d00036a0a014c2d0b639c129b293d06c6941c36488cd880d9582961858fb20642c89923c2552aac570af7b20880036a95e2064504802e9302f13d06e665270cb9540e96181b1c2084be0180b2c6a1131f640c89923c2552aac540ae15e8286e21e45f06c0c0006d4750e635210ad461134f63e55190057644c91e12a95562a0570af4120600001e03056c0b8006d622809817498184ea88d1165a8b63ea,
  0x48f8c7c0ac42603400012018e641284965e12c06c312d4088468680ceb18a9158042034000b2286cac110000dc18ca1b2b024e6424b2f0962ca188120000496a0140302c92744403a0480003906e4fa2201c030000b616d176048198372726621883a024001b52682d0160098180c6089260619627524d26b1cd094e601b5fc4e57e831330bf01d2fb28c55c0e3a704e0de55013000da9b647e098e6416c228320ac3087c59c0c878838492664fd1af88c285679f65a03cd00ba41ae088000188fc131cc82d8320ac3e0f13f47dc4e818000930338619627524d26b1cd27e1281d27a0de5519904e0600005d0c4520a381c02600027052016160098180445a02524c0ce184eac8b0802244c8432d402c0036c84a05d2313d3045a8ad93906e638cc8350746ac1a0db08106deb22e45e21455b9e080001b536c0a014c1704a2d45ac9e83606e0d4d283807e6ac4cc2575074c0d8680b4cf8cc9cc67a2159e16f,
  0x9543ec3d0591b2a84603c88808bc5b8140010180816d2ae050098006d6db041881914330028130640e12719a4b6038084aa84d0a44881b2165f02c8fb00a001b64324b20cc0824e026001b60530a12bd979994960400715f4904f01c03c01e96c098360361694a139562b10448dc7ac300078001a0534098006d82d8d78cc11203c0036a1401d638903052931588cc0ce225e788001f27c9f03207066865c2c078f59620c01b80340036a0160a81612b8d61482700c01a14c284af901250058006d60344888a3a073c4a06884a05c94837954638ae85701a0002a95b0fa564309d59166387d03710422e2216803a034000a01d81d03c07d018001b580b62b1ae420131140324d00d0ee1d9361dd2909300e08d0ab1f83e3992d612e161a47b035c090d2152090058004268505d0120003b0361030180300036c01a178158610640e124a4c4d496e1881a8fc1f046939858b19ec03106a35dd63a90b49341083f,
  0x4140380039d2ce3287ba2c01e0007ac1b18086c6e80e000db01c8377760189f1bb2de0804396837a208068000b41cca694e09008008168016001b536b6d825c49c3006e01524a4b0ce02c460923a0254e70506ce678f3366062b4e2aad12de218e5b068bac0cbfb626c90c84c0842d40140000b0a6140324230d6344058006d81394919e12a0c5f4be503c1ad2e00b000da80280b524255f4be560621982b06726744028001621e25f9d22d4c1981c5d016001b536b6d8230491d012a73828367514799b30315a61802e4555a25bc528675822212e4320500e1b224f6c4078bf805000da9b5c1804cd018931402a2584b80b64ab44024608aa4ad942d3054ca59537f00ac56421da03e1dc3a868026518ec93e69ed48194663340100036b0a413806a490ce03c0281327c0c81c24e33467807014122740e7aae1283dc7807b4068885c8dc4140140036c2d40504489935ea4deb07a548e0d0fa2613e050000cc,
  0xda9b600e01e240be3308c4ccd9aca91d430d112b345a3707b89b
]

private def stream3 : List Nat :=
  List.flatten [stream3_0, stream3_1]

private def exports3 : List (Nat × (Nat × Nat)) := [
  (914, 0x1051004100000000, 0x8000000000),
  (1024, 0x540184004c000000000, 0x0),
  (1190, 0x9041110100000000, 0x800000000),
  (1221, 0x420000024a000000000, 0x20800000),
  (258, 0x3001000100000000, 0xa0000000000),
  (581, 0x1042000000000002, 0x4020),
  (206, 0x400040004, 0x400000000000000000000000000000000000000000000000),
  (237, 0x8841884100000000, 0x80400801),
  (163, 0x1001000100000206, 0x800090200000800),
  (205, 0x2001602100000000, 0x2000000000000),
  (202, 0x80088200000, 0x10200000000),
  (99, 0x428000000200, 0x1800),
  (228, 0x9000000090000000, 0x40800000000),
  (231, 0x1004000000000000, 0x41000000000),
  (256, 0x8021000100000000, 0x10200000000),
  (257, 0x8024000000000000, 0x40400000),
  (221, 0x4001001100000000, 0x400000000000000000000000000000002004040000000000),
  (274, 0x800000088200000, 0x4002000000000000),
  (259, 0x41484100000000, 0x2800200000000),
  (94, 0x1041000100000000, 0x60800000000),
  (254, 0x40080000611800000000, 0x0),
  (164, 0x861005100000000, 0x1004020200000000),
  (224, 0x6028000000002008, 0x1000),
  (251, 0x6028000000002008, 0x40),
  (267, 0x2021000000002001, 0x0),
  (2, 0x1080000, 0x0),
  (46, 0x8000000000008, 0x40000000000300),
  (24, 0x1000104000400, 0x300),
  (60, 0x1000106000601, 0x0),
  (65, 0x2028000000000000, 0x24000000000),
  (69, 0x2c000c00000000, 0x200000000),
  (262, 0x2021001108408200, 0x40050600000001),
  (64, 0x40880009000000, 0x82000000080000),
  (203, 0x7001200100000000, 0x40000000000),
  (249, 0xc0000001000000, 0x80080000),
  (279, 0xc1000000000000, 0x80000000000c80000),
  (235, 0x1041000100000000, 0x20800000000),
  (71, 0x21008100000000, 0x2010200000000),
  (172, 0x1008860000000000000, 0x40000000000000004800),
  (266, 0x28000c00000000, 0x400000000000000000000000000000000000000200000000),
  (197, 0x2043000b01000002, 0x800000000000000000000000000000000000000020000080001),
  (210, 0x53401300000402, 0x8000000000400001),
  (211, 0x1000000000000000, 0x400000000000000000000000000000000000041000000000),
  (177, 0x43c21382000402, 0x8000000000000000000000000000000000000000000000400001),
  (232, 0x20080000602800000000, 0x10000000000000000000),
  (162, 0x10043004300000002, 0x400001),
  (166, 0x1a000a00000000, 0x400000000000000000000000000000000000040000000000),
  (169, 0x8800080089000000, 0x200000000),
  (191, 0x80010000803100000000, 0x300000),
  (204, 0x9000848000000000000, 0x480000),
  (207, 0x80009000d00000000, 0x40005),
  (213, 0x3041411100000000, 0x8400040000000000),
  (115, 0x3041100100000000, 0x20000000000),
  (16, 0xa00000000201e, 0x0),
  (5, 0x7000000, 0x80100),
  (21, 0x10081008100000000, 0x2000000000000000000000000000000000000),
  (34, 0x0, 0x80000000000020000000000000003),
  (36, 0x2000a00000000, 0x400000000000000000000000000000000000480000000000),
  (61, 0x3400b04000d00, 0x400000000000000000000000000000001000010000080003),
  (67, 0xa400b02020200, 0x800010000000003),
  (70, 0x1801801301040100, 0x100000000000000000000000000000002000000008000001),
  (78, 0x853881104020000, 0x20000000000000000000008000000000000),
  (83, 0x3041c80900000908, 0x800030000000012),
  (80, 0x3043480b07020908, 0x400000000000000000000000000000000808050000000003),
  (47, 0xb000b02020908, 0x400000000000000000000000000000000000010000000001),
  (84, 0x1040000000000100, 0x220),
  (85, 0x1043080b06020928, 0x8010000000001),
  (44, 0x3006100200000000, 0x80000000000),
  (87, 0x3001000100000000, 0x30800000000),
  (76, 0x1843020307000900, 0x500000000000000000000000000000000000000800000001),
  (101, 0x3003920106020000, 0x8008000000080000),
  (105, 0x2442820406020000, 0x80000),
  (108, 0x828402040000, 0x80000),
  (110, 0x1001862106000d08, 0x440010200000203),
  (111, 0x1001862106000d00, 0x10200080003),
  (112, 0x3046000010020000, 0x0),
  (113, 0x828402040000, 0x80000),
  (124, 0x1040082800000900, 0x200),
  (141, 0x2001081108400000, 0x8000400000000000000000000000000000000804040000000000),
  (157, 0x3047c23c00000000, 0x50080017),
  (159, 0x1000100000000, 0x40030000000000),
  (153, 0x3043e83806004f00, 0x18080002),
  (176, 0x1001800100000000, 0x24000a0200000000),
  (180, 0x1041801101040000, 0x20000000000000000002000000000080000),
  (181, 0x820002040000, 0x280200080000),
  (58, 0x704b823d00004000, 0x400000050080037),
  (6, 0x1002900000000, 0x1002010200000000),
  (9, 0x801002900000000, 0x42010200000000),
  (100, 0x2001822102040000, 0x2080200080000),
  (142, 0x1000881001004900, 0x802000008000002),
  (68, 0x908, 0x1000000000000000),
  (0, 0x7000500, 0x10000080002),
  (1, 0x800000000000948, 0x0),
  (7, 0x9fb, 0x10000000000),
  (8, 0x6000503, 0x10000000000),
  (42, 0x6800000, 0x100800000000),
  (22, 0x882000000800, 0x4040),
  (51, 0x10003003900500000000, 0x6a000),
  (45, 0x3001c20107040000, 0x800080a00080000),
  (23, 0x40000007000580, 0x80082000),
  (17, 0x2800000468000000000, 0x10000000000000000000),
  (11, 0x3001002100000900, 0x30000000200),
  (3, 0x7000d02, 0x10000080001),
  (4, 0x180210f000706, 0x1000000000000000000000000000000020000102000a0801),
  (10, 0x2029820100000206, 0x290200000800),
  (12, 0x280800004f00060a, 0x8000000080080800),
  (14, 0x8683b08100000000a, 0x306801),
  (13, 0x68ab8a310000048a, 0x1000000000bae801)
]

private def stream4_0 : List Nat := [
  0x9a0ec85609d47a2b0000cb07131caf88485e32c0037f9640c636b4c69e6d01d1d68a20a00f3a18a42104628775ef7da839a1b21f4530cb1ec8bcb585c196001be88e138638c4b27618d019430d8d6ca5a1b0f688c45cbca27bcebc0037d3e6f7db539a6d232db39756a0000368692fe6000fb4f000d3d3c06b33ad401c0332beefe1788633a001bf9b49640c41d45103c0a13ca947421743e88c10c6b4fd89711d274c4b500008ccce99d000dfc2b85496665a288372bf0be58c850bccd5a78006fcdfc2b0520700d819bc09b457ceac2f03c250cb1f611421623233000dfe69cb23669e81883a8a20a14a08713825cc818e0386740037e6fe264478958f12d8faa78a161b1052bd6000c62fafd327430d9a7a2b826c450873206380e15c000df5bf83a3ea66d1981d05021642cca2b91199ab2e0ba16d969f265824cceb4c8dad3da849518eb787c8fb4505700018c03e57e87091316ebe868cf1f30d119a33,
  0x43af25db89c3448cc0037d6fec141e30436e63418b27528ca194cd14050d07807b43aed50e8006fcdfcae06b53e5a40fd062be0dd198951367d4fb0983e868a2006903a0a13f15c000dfa4bc511340a0c709813910d198005847ec3d98e000df5bf15c13226a17cc9916a84afccc4014181bc6b369145a00282cae85b388e6d27cdb515c000df5bf15c8887d55083612a07e64c8b2bf331002c23711ac4808e68063a643b364eca59415c000df9bf95c97e23c4a99d122224c9c3c5fa0780fc5f2d4c003da0a2b8001009ff0c0674001683e27ccae0980b90519a95c000224494142d0001beb7e9b4590b40590ba1e4b39906ced19b48cb6d47ccf915c12e2644639f4030503285b11c800658003666c8199900007ccf9097889334ae0006fc2684b44406d33c658006fadfc29056a14570cecf30f13266c478916d3865a333aab0a590318dad31a79b4075144142941062716019031c1f593b28653055d8227,
  0x2a33e3e8754620004608866b1d900a25000dfd129698566599a969000dfcb499666a22045a018ec8940002602ad71d497c0e21fcdb03181c5a40037f0ce1b035ba737680c1ba9304c055d28cf752570c387f36c0c60715c000025d415c000df84689073ce71d00cf000dfc378787e87d6564e76165d98532660f184db06b98c5d04601532c32c0037d6fccbd98082102cca1db890921404002a900b019a84c158001beb7e9fd40684bc000eed8a43916b4cc5998ac66920065cf30de1e0ae07953e5a40fd062be0dc5309911e2544989b888674fa8cf60c261db9d260a0c58245231a05d9397f65018d94cd18683c16a0a60007d26444388018c0badb5a89c8798cf000df9bf9d69931441423314c268b419d53a241a30117929ca363496948c5d88cf1f2894530001ed0d1a5a31462001bfbc0959331001b68d624018b4052859445a877bee686c8ce8682987b2284541d05721614c001bf37f60d25c4d168,
  0x2ce19c363a730e1fc2e1b653cd4668ca1462001bfa9332c0dc4408b4ed1da54231000df5bf37f12c23575aed158624b482a114a48cdc2f7b209a084514ec0dcb48006fadf8b488d6cb21db23634001654fa0000080215bd773127e3b2258f934433c11400002053a30bf2cd00000538e94134515400de81169000df9bfcfd524268658cf1282361dba58f82299a82704d1da288372b8a814e50219e0019a88c010d70cc95c0f21666317e4fad181b49c2b8000dd9ba81e0d90027d0f45700037f91e570b4a310d81add3a033760dd499d604ce946796453617e3e27950e0d467800756eb14d8006fea7d50996536056159674628c40022566b0ad508006fa1943cc9a466594c83996ce7c9b4b6a53e001bfb796e2dadb3361a00bb4b48006fadfdae2f42b8bd97c2f99b85a43c87d0ca641199968f8230ba1f26ceda9b495c00005413175466001bf9697388c56ac2b406cd43d19677835cb48006fe894cb193,
  0x58c44089a572260009011b40098d310bd17a000719152223992b2574b82f05e0001d84812f20000022045c769506ea68ca033a001bf37f0f21acb388f12a674c9c7811259c0037d6ff3264d02e538594b3233606d180fa93342659500370381ed4808e5e67cc1b0921113c4eb967000df9bf96413223c4a993538cd58045f5fc01cb38961151d8cd99004e5a4dd2c006c2213d07a8267d43396400017c2f1fc320001be8790ba164be9903e4d9db4b6a2d2002220362ce5a61588b1111da68a017481b0b38002ce224c5b0402a5a6059f14f4170139f24f226c189d02d2001bf8670d8c1a303b73e81a43196a4f40700f99f2d2001bf8790ba9e813a793360c44d9d02ce000b4bd92c880118c440f21664d0364f459c13b0302a9e6210356180727b1912c8001bf09a4008000037f8888c5e216853605549c4206ec9cddc67950ca5188002ce634363278ceca5d24d1536001be82e0550be15c878888c40a826,
  0x19e33c0037e6fe2567ccb60c821e2329406e09813a7e1cc001bf4a60a8256650e3000dfe629a298ee8443cd319e001beb7e6ff2019a0cf7a259037cf30f059c5f89911e256221935391e0448600c8f10c5cd153c054630f02d487d0f0d017e001beb7e6ff325ec9662c6a700fb656c8d8c5f89a2d11101b0e3526a801b87b5206d9db83a17e0001401553a6358301c2a2e141aa1d2bc38c0037f91f22cdb2030626744819632aa1c140157be578ab1651b235c19037078e9d1541688a3cc7c8fb15c2b606a004761705faf31b82f45e2d38662dc742ca1dc3bd320be27497d3391c17e001658ef59439d2c12b16e971298bb16e0005f8e322a444730bc4a4959da0b216c475cb0bf0002fc891141d82f56311a23c47d318bf000ed05925b4b44b8760002262c859a1a23b0d1658ec24046c76a684c02fc5f80023e47532a66276474000bd22644c0044f31c87c598bd17844c8a2c62344788fa634000016591f,
  0x7a2bd4038b717a62a6498f8a2c305f0371cc75586b0e61e7e18887b9452ca1a0c7448b847d8b7000df84d08c961360dc1fc3230be63031074070af1b495a1a5c39ba942b45670d01cc001bf37f06c0ccc51d5134232581fc3233194a01c3752b5c38be000df9bf89911e254ea9938f12d81b0891307d02a1b875c0c4300649781ad0a09b88ca501b8274fc2f40002802a0785e0bd16f3245b8006fcdfc4789531664e3c08917a0001c0332bc2f00037d6fcdfc7309a742e96584d88f0238dc34e5e60c5a6960528559a60371180f0b597788a725ef81c1ae364c68b70d61f5198b7000df5bf37f5f80e418afb05008dfa2c13ea8a94a2fa1362204a0831e63e47d8ae15a8bc2e3501ce3705e8bc5a70cc5b8e85943b877a6417c4e92fa672382dc002274390d07380031d1107307b9640c62909c5801ac3ea331cc001bfc9e9b062cc98891cc001bf8e319f316639b80623994983788c21c41cb61c60001401e,
  0x15c2a2792f861c1a86c041414bd0d8000645ccc420360713d1722d20da3b19037433c0037d6fcdfde8bd95ea33c5989a9610bc6c02802a2f1d0ba59652944703196c9e6291562c0d383e88c074d34e4bdf88ad306b8d94543ed1785c2da5adf90b3000df5bfbd70551094999106e0713b4212d29e82a47606c6e86c0006fe7541b27a04e360dc2c20629e62909c5801ac3e85d369278d683a326bc00acd9316226820d71b292a6a8f61f68b0598a04742cc0037f0ae1513ccb330e0d62129385ec301bcf63761ac6c0006ff21467a9306e38e220361b09e8678006ff2644208698e762590311c60001401e19e15c2a18719e001bf9968851459ab2706f19c6c3290ae178fc493a04360004c59a6148dc0870631186c0006fcdfc4c88f12b3f65b4447a20d97a8074f409ccd88713674018a790aeb005e86b1e63ecda23c18c3626a0be000b79668c717a001bf37f0f13cc5bcfd524268658b7000df5bf8e3,
  0x9b6318780c58668c11c8d20460002f2c15e26dcfa89c038f7cc68d71ad41c520a91603d2450b60462b9e722b1b8862198e31ca9488525c4b2e305c1292744e1748230002d4740b659242a1c25216c00095928262954740006fc4609ea5e16c0009d13e2709845a8006fadf87a8fb1062544a08b13415c2a02304009d15bce4728a4c32771b83f871cee1ca0a52910a16a2d9c613827c4e92eac722e08c002534ae42c718006fa1acba86596921c4716d62718d8ab179b63c219a395ae3486c0002dcbcc2f4873202716086b0ca5d44f8006fe9e86c4b207ea50ab2791180e94389e0d61f42e8e3588270471951408f12443213f3504f00013c399be08e8e87edefb7a8fa35cb84830b83ed16a2f1602780037d6fe655963138d0c51973153eec5c2e4db1e10cd1cad71a4398004522bc6ee3e8e358921c4e08e1408f04f0f34542780037f1ea3ed10ad815e3491f241140280000d718cb40718004908f04f09e,
  0x6e0cd3ed0306c56c118000af3dc2f0542e45b8de01606a56c19800639191e8b1b00f42d3d17206c5a63b1ba062001bf37f17c2ce2809a0472666288698e6e13e83104ea501180066f1a5c0b3619e054133a50460e019cc7178238fdd0291d096151bb0d608c0037f0471141b9d311c7ee8109e9653c01883a2ac08c000570a88ccdd86b13c001bf89e03208e594f0062a504628706827c6b8d616a57a810d290e7ec4808e140920118006fa1581b8291702d9d0c8711c194311f69068c0798fb15c2a0520b04788ed178e816a2e82d85c8704ce4525659044088c3a8723ad632602342d40037e4b8ba9c610d2764f49f8ba4a8988951394d42e80037d1a4de99647465adf1970e64603605c00006e0e1d096d11ce985b0006fa0adef89f120238328625828442dbbc1e23c11c89f000df643ad05b03c44f8000ae150119905e53ac1a823000df5bf88c50e0d41a1bc13e0dc6c0232dade989c748c6df18ab17,
  0x1222283f0846dca8844012538208006fa0a8163d100e5041e0006fcdfd9a4808ead7000cfd062a484d0cb3501ae4d03c128235d2c3b04c09d9a88a8f8a4e3b15c06e0c40037f91e19671a339c465a3e03c000df5bf37f058a1e570310de19cd41a60f32681e04111a228cd9f232009db517e8e2d9c188006fadfe478659c68cd499a106e1218648d9c45d2703676d4da4208006fc26a6f83c000df9bf8310782684b4919fe6683586c6186a4d42b40882424814e0f6025568310000f03c5089e6ad82214f0125441b1c256622e3b03c0006a035c9a34c27c4608a1173a0e11c44661041e45129c12004c8d2a33c01e0006fadf9bf9f2320da84447f6d2710cdb67078234ba48fa0427c0037e0f21e8d49a85681127988811653a648099c60c44809a9fe670098152ee5400b8488a40c400078a111d8d3951352104188006fadf9bf82a17e1597b852670bd85b82312c250469f596c25e1f82604e0c67ea93,
  0xd82e01b848a04a52439fb10e22e750b8000dfca11d602a0d8bf1ad90e16e810623ee5edc6844038211420b8000df5bf82c8bc298fd3f4a04a1c1b8443acb04db88b07f1485b8006fe1ac5b82a0af3de7dcc63f422c329c446611149c8e0900a80037d6fe0b81547f8bccc45c33390e7ec18cae90b3a5d299a054001bf87d0ca8ce782934f21205c0006fadfc5b82e76d3c27206530321cfd82795d21674ba53342dc000579193dcfd1420ca8cc5b8006fcdfc4d0967882260e4ff9fac327b06b0d82cc5b9419c806cbbcc916b40d5329411620d0a1c261d188598000911163103f61c6de5404436a2dc0037d7882cc5a8b764f1fe2908b42883d948836507085980009010622ce40360d81fa754e80242214c16e001bf8540ae6ec1b844527114db82607e9fd3c81b16a001bfbc49926804fb271411fe780418a422ce12148ceca4598000f73d4fc1c261d188500006ff29943cf08fe1062908c10622d0789f,
  0x13f2847da185a22bc578006fe65a0a01598a519ea03a16a0003587d98c8cc41c3d7d822c598006fcdfc4d096788755490367a201ca0835068104478958772d8448983e81505eabd4143ec4f86061c9ea31027618a50cf89c0400796014a0d60e95d841000b85670c713e001be9680826384c41964eca194ca83ee1040037f4f409d3ca940aeb084e09858106435b0c41b18987041000df5bf82c50f0705982a054001bf37f9fa0a84a08d9e6228fa99a87f3dc3602604f1fd4997e06e120a71d8026210c882a000df4154c9959362844780f05d9db36f64cdb00436e16a6dc2089f089148a708b012708a8836054001bf86b0fa5d11997a52604c1b94e16a001bf82a1702d63f8b70d82e8a70098fc60549ce40909b93d4520b60d845abe0540001b8380886b4e285b9f8e345d00016f3c1370418a49e44608b0b88505b8000a815e7b9bb9481105c000818506720b89ef232408b59fe2d40037f9e0604138b7,
  0x1265ea3ec06e2404f1fba042780037f50e2305b8543213bc5c0004e660413c848a41005b8006fcdfde88bc2822e05789411b2d8fa8970d82e8cd82715e001bf37f15e264478953ab0ecfa83606a1b285a7a16a09c5ba790ba2bc0037f15e1502bcb09667562883506e6f0578006fe2bc358d632665a0a08e02a098fd97c0fa2bc000b50ba33e439f10ca22119bec8a331663cb23660e86b0006fecd4b948504f3a84408b3e666c480b50006d85a8bf67a33e43c6a17c6e99d86c0d20d057af115e0023b05c0b622e58bec19e0019a97290a09e753d4116102290bf000e34dd08c06c0d62927a04e2f8003c37842f00050b2e49e8be85b06cc0e621ba174001beb7e9e71e03c09569c7e9eccc9958504599b616ad35b035f6bcd30bb96b15e1a45b88c8ec6ea54034110b045c00071ab023b08b16e001bf8af8f62314a47604c6ea50c4259cb44680af000dfdc43f481917a5fb315807559988b0460c63b056,
  0x8425f4a34180b60e562af136e1a1e2ac320cb91738d5066001bf82504865c42a150c45cd5705b074001bec31046da1adb860520bc18394122daa1036910a50ca298806ce14198006fa08c1482f060e25ad3316671d4290562c40c40037d046ce401005052e48150006fadf9bfc3197e0b4174da8bc299fa40c158d6d98b330460c42905605410457cfd8a03701d09411a7d5d282604ea4c1b833a069f4ad8360460006e0d81700e9b008c8e0d785b8573207f05a86c0740005bb4c17c1ac6b0b7001030579b65de2fe3688c8ecd385f1f50d82f80040c1963700037f19664ccb01504c0e81d0006fe27a420371b8a50ab27910c0e9f61b61381f4fd83a000dfe3d8350d674cba08e0ca7ec6e0006fe505438cb6b82305c0b80009b85c19090e0224245206f1ec205020d7318dc17406cd1a4e0b8001392840b81b02305b9900af266751fc1101b0f90d8000dfcc999613c0985b9769082181bbeca04240fd8d8,
  0x160300400a704574ac8360725602080015f2ea5617815e001be82315e0bc180b8010028069594f45762103914c1181b1782a70983280b8807ed4508e15e001be82316e0a4178303f721e2433d66acf2429ad08c7104e09087e2e0000650fa5e45b8006fa08d9a4800520bc1848f790194578006fa08c1cb396ba0a4178300961502b8913f721e2436066ad7e429ac35a115fc9c41202980037d0461b43282f0605e4d900d07e574488006fa08e4002905f338d304b000df5bf37f0461f83317854a0bc18179958234068082bb154ac87307e0e4fd1b20da1040037d6fcdfc11bbd0540cc1482f060521ed0210300141d1496e2d9997b301042059904607a51e6cb897833023a83490a2544184a95c82d77a120b612c26bdd0c2600d9868066001bec31046d6c184c1074001beb7e6fe08e060140440181482f060de5b8b6b0620cd97b301042059947509482d7784d09cb00401893242544a083896185c383a,
  0x460a4183920821ac3c8af17c370728d81ad0fa1f89c10c710208006fa08c0680a1ac0a4178302ba9e8428363803580037d0467ccfd82905e0c1b507d0ca38d3c97c6ce02db4a962f4698d988896c1482130b6142b63d176530150091871ca001beb7f046c1c089fb530c20730e535d0b02f1aa678cf99fbc75b2409213e014a2b5100ad00008c72aef36216e79086108b4a1a8c3869136272231523940010720c8dd218c31cc001be85e0a80b677b3c67ccfde3ad920e3e111a201983940037d0460340402f060574ac83f0726c8718006fa08c4808e1ac0c14aa961b002c6c0006fa08c2303d05e6cc6e0006fa08cbe82905e0c004a708860f4431c41b00000680a881108be8121ac0024033491e2fc0048b9cf361779740fb3845f0006fadf81189411b3cc5782905f0f80443f12e21a5b1fb900196718af000df41199905e0c0059594e00e4578006fadf9bf8230820c05789411aa9432aab3f625e5e99b,
  0x66a231afc8535a1181b1c439a240530006fadf81189411a0bc184540ca7e8fdc5812e0665e95903602c1c95d7040d8d985a96a6b59eb3c1de001beb7e6fe08c3f0662f00c15297995823406ce454e564398391227e8488006fa08c358eb0f20bc180dc1d1390ac83936612c760521de3c0ae83f06c6c9c10570171fcaa8e8000df41180d0180c14b09c1210fc780006fa08e5b0467b43b0fd82905e0c03e8652b238cd94f00800fcba875386d1a58c99107271c50ee20441d690c318b139f00ef000b65698c31dc001beb7f04615016838358cf19f33f78eb64811071f090911a201503b40037d0460a41814979402ca18ec0001be840eb000df5bf0231282367982905f0f86e0e51d02184bcb63f720032ce31d0001be8237770fc1815933203405039016575c115806c3a00037d0460a4181498ea06c294b628e7d44b8af084f28e68e5000df4118520520be4b1b306a0e4dc0570a9264de1c50762bc0037d,
  0x46148148301de700e6885084f705c15d02003df297e018a6032b0490e11c238006fa0b41703806cbfcaf95d6000400780c7165f54c29668c3be4e0ef000df4118871380a4181c41e2001be8230960a4178300a49c1a3304016a597889c534108aec9c936a623d0471df220e00b810a3c00037d6833e1a1c8510ad119a8b872e3a16b3bc7c832083234444914588ef000df411b000ca11c14c5f90c702410e810a4191c2351522c90b84700008c623d01d00002a0573f22e00037d6fe08c1482f0609e8d980e02057ccf83b10a714568006fa08cfd9f305e0c03e8656d438cbe2796ce02db4a965e212cd988896c1482130b2bac2a4d8ad5311e8530006fadf81186f9e71e03c02905e0c04acc69752b1f2aef7fa0dcafc7e0211093e80c08cbc4488006fd3f4208e812229a561789741943009411a7ecc20970192f8208006fa08c77b396ba0a4178309c85641c8a609715cbc0b80ca034fdc872bb1201fb60,
  0x6fe08c398308aa7c58600d018c8cbe296644c84444661d08165105e6226c587c621ac001bfcc65581cc06aa7198001beb7e6fe250468e38945f07888a6cec847420515b199b4b226d4c916632515a001be82305e6c9384b7016bc43985e3622b4001fa8b01cc3b80f30c60806891000df5bf0230d61e4180911b811c4c88f72aa55778937d67c97f8576012019a4d208e001beb7e04611c1482f128234569fb3e72d83eb6a34c38cbe4716ce11c0037d04625c534c60520bc180ad072730ac83806cd057f95f686c00083442fae5db3b466d3271b54d6412b68d1853198b6c568006fa08c2582905e0c02927068c02c56a963807141b3415fe5764e343600e2da22048f4e5c442db5b4330568006fe216428b88febbd4d1a20851fa78c895308102030039917c568006fa08c1482f0609e8d980a01257e2183b10a714530006fa08c530d81ac2b4180f11e13181c95908f2019a49a3e45f1b53678e211c0037d,
  0x6c07ea2c1fb901215af86a01e6b2779ad8ac114e008e08a001beb7f0462b46e02905e0c06407d0bb160fda0701e3c59a95f14d10e40485070238e00ad000df4118d88b20bc183670163c53caf152c7ecf98880cadaa389b3084324773e120441e2d2161903200005e0b66c4648006fa08c040e30520bc181590726982b8538fe2b40037d6fcdfc1187e0ccc744882f0da38c6c2798b202c5684607a12c2a9870240245289411a25c4529940a101901c863e2940037d047108148306182946489c10ea54e108c61a3a18730f944c445280052ea663c88c8483a083216434334648006fa331a1297532d063c88c35d090649067c12ec528a5000df41188e12021c148303ee7098730d198001be8230e6178fb82f7c2239673a053232483223434334648006fa08c568cc6ced8871af105e3c53c8730ee358f89866cada807b648e2a60d705e7c2e808321a42c2a4568006fa08cbe02f060021381590723600037d,
  0xdf5bf0233ea7f25882912822e774e47ec60005847000df41182905e0c276cec9c89c8bfb82072de805c74300df0361f93e86c86e0838f4714228006fadf8118410520bc183405fa00ca404714a116564570ef2d436cce1191626c1fa9012145380f11a1c8350582be609fc80e4fa1040037d6fcdfc118771420a4178300fa1766c1fa55681c4687201ecd4c215f901214073f94fa1dc0037d6fc08c538291422444608611ad0a774a76832205080098d1643900d30829c0037d0462184609163b079e30290612d59031f7a66f41bb412bed0c04b442fc9f5cb80b08c0da2d8a35e23e8648a10012e8321fb12e2440037d6fe08c3307e122c760f0290601c1f2b41684d0de320c688c804308c72ec7de80a38b6f4c538fa1560dd122715b88e8af8cd0ee2850d07700088d110a31682851c8a3000df5bf02313223c1845752ae54c83eb5fec02254470aecd6400a5000df4118a515ad741482f0b32d436cce,
  0x86a30ce524289a3f8058006fadf811986060034c115d0c20fe2a15911b390508006fa08c5682906003450cff293264059c506e0eca980b000df5bf82363aab0c3029116de989c748c6df18aa0662ec802f4db63ebc61a8c303690a26cff1fcf4c568001c62840037d14211c2f07314edf1bdb7a30c60c06847000dfe2620611629c001fa08e1a02380015a29e2c8a101b2667f8a1000df5bf37f116270fd86808e7d82f09440d391be17f6f6de8568006fadfc11b5d7762e0c802905edf1bdb7a1425fdfc86835a81dafb60142001beb7e04629c1488b1387ec341f612820e724ee7305fc1b83b86029c0037d6fe08d562153200a41783001adf0aecff6f6211bd0a15013bc1b83438a29c0037e11a242721fb2fe1a0508006fa08d7e80314a0bc182789581dc0037d6fc08c2282f06000d3c4ac8f0254228006fa08e7e82905e0c2562788241482b0570a86ec238450d8370a481b0173fe4c9c506e0eca9845,
  0x6fa08c1482f0605641c9b207e100e2cb11925b8b68091ca001be8230a80a41783029206e7fc791ac7167247a2b26c81c8d6000dfd778c815e14872cf00cb21cfd8f1142240f91931102bc0037e11a359d2c7f1ca002204e4040604718006fc250468e51ac001beb7e046cd025829060bac1c9599c802046ba5190001beb7f0461f42e8470520c0fd1fb0a63c45089074a64e81c7f66a51e428af500f28578006fadfc11829060a58e208590acd4cb19592408050800900cd24d047000df5bf37f0460a4178303509ed770570a81482b1bb08a1b0fa9fc96225045cee9c86581b83b2ff098228006fa08c6e02905e0c02294903651e7fc9938a0dc1d9403640d4228006fa08c178309d93b6721597045fc1c8130246c94c04008a001be8236b80bc18501082001beb7f046ce5e033a63a0bc180414f6bb8228779fb2b13c4120ae150dd8470161181e8dc364285bd3138e918dbe31589829d8b88b138c826db1f,
  0x72a24df59f25fe15d804806693746b0006fa08c5f0305de3582384b1900e40415917c001be8230a51fc1482f0603203e85d1427ecb90f114c040afba17f22146b0006fadfc1197c0520bc180c84f2710e2c7a022658460883e43200037d6fe08c42086060e84f900f0266594b088190001be8231900a41783066812d5b1c5076178af9720122f80037d6fc08c178304f69e25647812a2bc0037d0461141482f06052000cfd15e9e13dcac08a001be8230d61e45782905e0c06e0be190cd025ab638a0ec2f15f2e4024578000a81482b8e51b0020c3813012bc4b905e190001beb7f0461057783017c11c258d8072d9cacb69022da8cb1f21182f80037d04614a3f829060e94508be1b0a58e2013108e845f0006fe240f99fb110194cb1769302f80007d0ba7ec50890142002798be15e001be823178f0c180eb08a1e4358dc15e358258c80733fcac81608a001bf0540ae358290e59c80580408d9fee946b000,
  0xee001beb7f6c2d88259ae83c155b21b28f2d947820c930230cb0ef000df4118dc0520bc180a61903600500868c5c85795938a0e4431b29120fc530006fa08c3e85d08e0a4178308905c4fdb3590a7104600f14c240afbf914c000778f31b81dc3b8000da164fd1710d403cb78f400011c2b8f3000df5bf8230cc1f81482f0ee1181e9b234c3be4c8f00112622c9961183bc0037d6fcdfc11c7a0520c0ac83f2ba70c0709411a830450973283c00037d0460c14a8be2b20fcae80e52e2704844a1de001be8230ee0a41783052a2f8ac8af072714d91a690a0fc7295d3200384388333c1dc0045366a3940037f0112622c9961162f80037d0471e8178303645641c8af000df4118c80520bc180082b20e4d91a6081264e2877000df4118770609ec228006fadfc1184108a0a4178305fa00ca400115e1ac3c8d617d2b037cf30f139d77cc67ca231fe99606f1f8af8410002f86e0be000df5bf0231320c177a95,
  0x620610d8b0f619188558006fa08c6e02905e0c0a49b236606c2115d14c001bf37f9c806446aab8a8194528006fadf8118660fc0a4181782d9150bccac320236720af7fb3fd4a81d11735cca4ee10628c0037d04733836cb50b25b01483090b160fd0665041a8fd8882de2400918b0ee001be8237a22f014b9208a001beb7f046d85a02fd0060a5c900108a2947a077958aa8080660fc2981ea7135d1ada1343894d104608672e65851c5b15633a1aa36020001bf02314cf94d74a7072250469cc14c001beb7f0460b41746b052d090608c10c658e280f06e57c53000046298778c80209c41e810000df5bf8230520bc181590726d077846118244431967c4714078372be3bc0037d98d1643947f3086c653b726e8dcc778006fa08c640080520bc1817e4e3164080862be7141d810000dfc0880832d164460c80001f42e8473f45c429872924610070a6000df5bf8230ee0c1550a60cc1f87783d072320ac808,
  0x860eccb4261e0001beb7e6fe08c6402f3643d446993114220f90ce0003c23cc851b93fc7281b0bcbc4640006fadfc11839190cc418159776cce7201911402ccb0a6000df5bf37f0460a4178308ea1dd3daee9581502b9bb190338531b21e03d446993114220f9077000df411ce40520c0acc7a07e70c7a8006fadfa42c991cb3fe1f1900bcd440b08d12020ccf01d92661830b7a3eededbe0f0000df9bf8231de338230f01ea234c6193114220c818b2de04c670006fadfc11ce40523d18937a6f6df10ab997fb0c01b8f50005fcb786890e3d00037d6fcdfc11cff3340a40b01b11a240c89cf52e2200ecee30cfd8090f00012142b8e50bc7ea588681de001beb7e0472b198829060ccca481b9ff264e2837918700a988d027390b797f90e1a0670006fa08c1e83b0520c0a49c50371e67f8c8000df41187714a28c1482f0605641c8ab1b8298d985d1e614de545366a285404850ee002562712f0c0e64860,
  0x19c9f41c8463621aa3c9c4110f2c688db45c8661a872000284350592de5c8048a1000370788a60a62863fba5142001beb7f047261561fc05e0c0ac80a0729f4b91b2192108530006fa08c178304f09ee560a3000df4118770520bc1835c14c294ac8391e02ae560570a83d0518dc3642bcd984238a5764281b1cabc42f077000df5bf8230da1647782905eaacb7c26012048ac046070714de47a1e8001beb7f046aa8bc02905e194332ab3f47ec670f41566c8da0af1b8108e28c990a394558006fadf9bf82310416a5a86a7271e4148301185bd0ac260122393e84606c710ae8880367065f0941e80024004b99c2ac780000ba11c29c7f2dce940488e7423380037d6fc08c178305dc9ee564120ae150dd8a619c3bc784ff87c0580d88d1203d1bd0096f6a5dbe0463ee29d7885b14c001beb7e6fe08c78029128234c9bf974a2280400a320664ac16f0263c00037d6fe08e720291e8de9bdb7c42aff446037,
  0x622222514a89421dc0037d6fc08c4c88f12b0ed98abd0520bc184783eaccc1ca6c0d8aec6e09358071242b351921741f9b20e4001bf0540ae104478958f07d685845000df5bf8230572b25982932c040c805e11622a58bec0820019a97090b0bc080006fadf81180b0520bc1832f66020840b32712041e8bc02911d5ed04a876e4c402c0016001be8235df0f817830098129b080352acd1df0803fa0400037d86208dad82905e0c198b33016104080459fa1ddc94c21461ca560f31421b42c9fa2d81a83316f2e4024058006fadf9bf8231b02441482f060564578391e06c82a03f14204c09009556a60328462d9150a9299320235ea087142001beb7e0465c22b1860526402f00a0107e832c5411a238e1bfd106678508006fe0224c0b75562440037d6fe08cbc2aa0520bc180660ca7ed559fa0e52019a0f056b3381dc7e2be1c80037d6fcdfc118a10520c048cd80e42359598465464dd2b278ce02005159,
  0x6fadf9bf8237a22f01482f0611d4a08520ac114390771466d81c946606054cb0ab2e4cd413c8585e6454181c08063cb008d06ea00228006fa2ac158dc3682cc2e05b9482ac0037d6fc0acdd03606a2cc4588839a7c4468b3000df5bf0230520c0e22c0108218e688d93c846160b3000df5bf0230d80ac149f53f425034c4219e6ea5083459cb45788d0156001beb7e6fe08c3582b0520bc6e0a32e409c534b63f62503e865466f94cb0b5146001beb7f0463c41483033623848414388cd6428a60001745182602a5f0518006fe6585085b146220459f2146001beb7e0460ac1482f38828c329fb5e121c4389411b0fce88270802e8e68a3000df41182b7ca298519b157e0e4424b283428c0037d06c0d416a7a4f209c530006fadf84a08d05a0b85d4fa04ee94518006fa08e634b10520c0459c4142001beb7f0471e2738789e60ac1482f6de7e8599b6072db8a330302adb0cb1a12d633d861ba8c40d187ac1,
  0x22c441f219e001beb7f04628c1483032c2844605b3e4220e20b58f321e78062174001beb7e046250178303a20e4da1b13641085a8000460540ca734e20e4518006fe1c82b8540a41585186b1b82782f1fa142194cb23313c001beb7e6fe08c5982905e0c0cb2ec8762d40ca3302a234de5027040d4fd89e3ae2404f0006fa08d9a829061214e208b1107c8598006fa08c1482f0606ec518b316acd6524850d8710458883e428c0037d6fcdfc119968760a40c81511aa88b6bf6624dea77474106df05c0b5000df5bf37f0461181e8dc0520bc361ad3f87d65883412870e720ab06e5b4cb426166001beb7e6fe08cc805e3eb2c4148949c828c559969dc055fb0a3000df41188c1160a4184ff384d45b93276e719dbab296eefd5bc2ce156001beb7f0460a4181c5948fd8cb015146001be8231b80a41783038a6dc200393641dc0037d6fe08e403340520c2090470973381eab60bccd4cb4e646619439000
]

private def stream4_1 : List Nat := [
  0x6fadf9bf82332cbb21d82905e0c00a81904c28c46b65704e6c363643f4d8e8106216cfd989cee8c62118ab179b70d619c4e89a3480c8006fadf8118f00520bc1805c3506e87a42d1180f8da0dc1460d8e688d88406e8195507c001beb7e6fe08c3603e3ea7e8fe029060251b78693506ee724723eee39b688404e3d8cd81511ca35fb08838a3e1fa8d77400f8002e085c3ec7c0006fadfc1183e784fd0cb4423f53c01830c03740a312f1322c3d88ca218cfd4613aa9562207f8fb7f68fc540f6000df5bf37f04665a1d82905e0c00a81911ae6e43862a047ddfb0849dc3d00037d6fcdfc118c90520bc181fa3f87d44609432d392783fd02afda810f0000df41186c0bc324da02f0846c8648006fe1ac3c8dc1743c24033408ecd4cb1fe4661945d0006fadfc118520520c051996118cd459c850fa710fd97312009ccd8f0000df5bf37f0461745d02905e0c029334096714e203b19e65a1da3311b40a438ba,
  0x1511d9fe88c0806585b0c2000df5bf8237e87d4fb830616210dd30a07ec205b196884d45863078c46058781c622bc4c8ca2184319fac2e1103ed1da3d1502a00037d0460541302f2ac2d80037d0472b1778301962780037d6fe08c4f2ef0600fa40334824cd43584732c7f91986507c001beb7e6fe08c290562e40bc1802716c0f9d28dc174234471fb0fa6d81ca7002a658463351472141f0006fa08c470901e20a4184438340800494411c000119b83680e45d0006fadfc1186c0d60a4178303f46d8348392e00800494602a658c8b3590a2d80037d0461c82902905e1582b8542e45c0138200120f8362f1963060c881513c001bf97c1b80545999607c001beb7e0463ac1482f060279778ba3501482b1b60720f80cb351192145186c3ea7e84a0699c85b4b7009040bc4c884602a6b5f9819000df5bf37f0469c4da0dc0520bc181c438a220201f3120734cdbf906c6ece0c091c837cf012d87077c51800,
  0x1ca5be42b126f4dedbe0a73f2710450467d8e74d6845000df5bf37f046178c80290607e83b84532d0ec0a8261968cc4696130d391bd3f66f73b9be0c873ab046e045000df41188a1162327e9fa05e0c0509d758220e5883d3a10041f877000df5bf37f0461a0778293ea250509969dc0541b83b2a61140037d6fcdfc11b2f1042055283009d0ec26c121001296003e000df5bf37f0460a4178307122b198b3308b3f44f01907c28c391900bc15c2a0560a52c43b9f50d6250dd8a132d3b80a83b06e54c0c8006fa08c55ca40602840037f1963703b9961421dc0037d6fe08d7782905e0c0610a3900cd0d34129340f4659c432c33c518006fadfc118560a42e8148301b828c2e8cb32c33c460a13891d86488416a0e60d48735e1945180002a098be0cb000df5bf37f0460bc181b60729c00a99611828e3b0843620fc1b1cd11a7de43c23146001beb7e6fe08c3386c0d60a4178303ea7e8db1a81281a41c856,
  0x4c66c208006fcdfc330653f721e2c08d12e098cd872000df4118410520bc1808c8ec6e8c23516e51cdba4c990f408313ba6f8211bdb7a7f4ff8e21c51100dc1dc023e300d790680b4e3c2c0a808a001beb7e6fe08ccb43b0520bc1801504c23643c7da041043885c36c7dc1c8842a73b81b841000df5bf82330cab01480f024ff41b83b2a61040037d6fe08c228bc0520bc183d12831d42a0570e52b020cb332d1600806832033c4608a3aefb01a035106744d9039020001beb7e13223c4ac1f0ee0ae1d9900bc1c84508b94875c1a0720005bc7281f90a6303b8006fa08c3282b0e40bcc805e0b2228459f53a075c1c8353652f0370720005bcb881e0e4001bfcfd9581c82a05708a1dcb64532de19832b123f6aac1345911822a7fc3e618330228006fadf9bf8230b26402f4ac0520bc181fa16e194130278a86584688c117108ebb5161805e000cc33c6c84183d3881dc0037d0460a417830376114b6453,
  0x520c20d9963421c586476374c3587b119450d4630c75be1c829c5d558344390006fa08d150307f06d8390006fadfc118640ca1882c02b3420a417996a04c3038bba8ec6ea2583561a21187bec7a8e418888806f006511f136c16a51858000df41188b1180c160071000df4118159660a41783028c14c1c9b60b0001beb7e6fe08c46b54056f4403b310520be2a43b6661c8454753371d8141ba8b0d4c1a0350c818a81352808609be37a6f61140037d6fe08cb60e50520be42c2f2de154311fb5560541341814c1040037d6fcdfc11cfd5545e01482f06010472aa39012144604511b3244a02055684e550150c33a4481533880f4100006fa08c3102905e0c0dd96f624de9f6c749c8df1f744c040024388587e20800037d04619832caa0520bc18487120fb0e21ad08c2500037d6fe08ccd82905e0c0130278b1408313f92de9f58937a0b11d0fcb7c08a001beb7e6fe08c39030082114464120c93262c08d,
  0x4b22c4228006fadf8119321c80bcf34372609312724d1641040037d6fc08c9192205e0c1e6833000dc18c2e8040001be82304c0901482f060660a34182564a4960393c607c0037f5491204c06240c0640037d6fc08c1482f0605200c02100e090c91496f2dc5b309508c51dec2c20682614428606e0400037d6fcdfe188230660a417830016fd20601907cd6d98b33020081e88bc8ea5042089911e2560f845876c802c31f6202298f47633701d878260e06e96030d068fad861850c5408c103703e528058000ba16432c0830ab4a110da1a28a0380006fa08c15c4b05f30e3b05c1161c4eb9d00b20d41c9b20b0001be8231ca1dc1482f0612143117102b060c59c41261140037d6fe08c2082b052c8232b1e08b21c2c07216e1f43682804e658d08cf618fb0444763e52e625b48108250380ba7cb068208006fa08cbe82f060d193d3478346b84a0006fadfc1188b1180c0eba1261ac38440006fadfc11c1e,
  0x28d0613d03936e1a02083320409572ae655e364128006fadf81192324448417b8308a001bfae38bb1705a04100008e1a8fa20492c198006fa08c9a1262640a4181dd04a0001182404a061ec17355eaa1780370b62603828e0b00da000334fe4c8724081a61061b8e208a060000233c27901c845000df41182f3c07987d1084ac95d288a2082001beb7e0460a41783079b0dc980e23c67741c9263c20cc0037d6fcdfc1181f00c625092af5e00a4178306d62142d870774160109462fa9e81c83b21e6dc19a8e21c0da001e2288a2c720b981079a1a8d52601052824f15c084000450420840028550c0dc38000046161fa022030f601ba8e800a46040d486a114228006fa08c1e8340525142c0006fa08c4832f05609c03bf40520bdc4b6b2891241b84d066a381b40008a6c81c8fa75a4ac9492c3c61140037d04643c2282f0603f0db10e3c44c8721e43cc388228006fadf81184105e0c1e6c372603892624d,
  0x6cb4e811ce13086c7d0ae4888c852010000df9bf88f2d00100c0108286584c0260282dc020006fa08c2b06b0607ccf8898120c3a0c9d76191880c0006fa08e258306acd54081d71200503687d19e0400037f4272a8fdc580e8098bc814000dfe37352832a9e2109802a098c68b790b27a554ce0e88cc080006fadfc118305802400244287ac30082ab424c3a311ce0726d82986819e0100037d0461482b03036cb081cb8a61b2bd87010000df41181504cfd00582905e0c0a32c00726d82985294eee20344b584184020006fadfa188236b60a4178306602059938902804177bd17800f9b0804006520018006fadfc1184c0a21281482f061200d438966a13902814000df5bf82377a0a81482f0611d4252ef8928482704d0c2b00400106c201001948020001bf01000c6240a0226f2dc5b5845324e1c4a8830320601081f0c465ddd0980200001281904865c4c3ba0301880c0006fa08cb917d0520bc1805a,
  0x926c054b84634abfd7e979042b406d8f797607c0037d6fe08e1a8f25c68986d8210000402a01f11222c67c590b21b40516f2e267009010000df5bf82354665a5a8300bc07c491f13e6c3833462852738088392b207c0037f046aa4090d80f60661aae35c43480f8005a0b3c69019000dfc3585619e7ce7a99612436009195020001be82377a014030297240140037d6fc08d7782905e0c1e8bc000e5063ab928180180243b1120400c89503f1503282111675ce803f072aec5b0592e20100037f8a866c3302704c5cc2c85d3e4084000230d61495eabb07207c0037f03282c32caa8b00541318b33021c0c8006fa08c358567b20c1041f141d2e9bb0986eb065b93733ae33c4e05d87e5c813819000df5bf023056b0038c3f05e09c130100a4158db03971472ddb8360309e84abae17a1807d89f020001bec4264eca1949f79500600037d6fc08c15c4b80f124178600c29e8b905c80b021690957d64086d038,
  0x485134548a44461380037d04629c2631d8aca3c14b200bc5e649b138caa5c268461069fce184e1cc3125d84c000b3c654bb20e4191b84e000dfc119f433cc2583c6138f18d8ab179b70d4618c4482909130b02002b92384d0001965504c000df5bf82363a7c8f99f10520bc308790e6c3a4997a85261986a9768c048e7046556f3e3627f0f6d25a50457c230c6232048489a328e620e2b8df2401061140034b5981140037f0d72d55608b07c001be823900cd01482208f3381234804b3243e3019265e94bafd08d17cd283300036025c6c68c0940037d046804f98290c21cd591ff2f40f5a134034ad04120006fa08c1482f0606a26487c9bb24d3e29708c0880037d6fe08c0f82905e0c13c4c90f81ecfd9f80e8c38374938c4a5c231b73520e42a0567147395589232a03c0cc262f20840f8001e60419a48099c33c0f81f000dfccb01f0f27ccfd8920f66546c01203e001beb7f046a8c0f8290bc1d55acaa,
  0xdf6649f861c1b9868100a815e7a8568b003cbf9860100200037d6fe08d9a4800520bc181c39baac4d48378d6ee41e95f686a5dc500f688270cb3975ba034742f25a0418080006fadfc1180c1ac26df586b0b2bfd80447418cd42bc80018000798250a80304c09c3f20300037d0460400600d52e0a41783007c33c740451247e4fbacf61cc34264b60ac20c502d31b061d3c90719a858060006fadfc11b349000a41783099c100678981387c8fcb480ea094fc2b59921b958c4a8d60dc3cb432bed1007b9732cb516e8e813a2890c025000df5bf823066a5cff82905e0c1a42b104a0e03d95f3f603c3caab080000330653f60cc0037d6fc08c47b021200bc1801f674030068330a815c202789921f13e49308ca5c0f80007c33c20040000df4118450520bc180921707dd8730d0992d8290561067ec501c30ca370c3a79080c0404a9709c6c0bd2ff5fa1000037d6fe08c2f0ed1dc6a881107678cf99fbc7,
  0x5c932c060006fadfc118080520bc184752901502bbda00f3f67fa953353900d8902b2040a483908c0314b9cf03a248fb80d0a45e6550610d06cc040003007d02f00e14e0340037d6fe08c00c41060a55860087b406c0b4fd334040ac89007203425b34900088040009921ec3e1f82ee1b8080000be1fcff33501e001be8230a815c17830018028cf29708c9f03e05e01c6ec0796c2f203406800012028bf9860a40280037d0466794b82f060118aca7c0bc03a550a76f824a3a1ce6f40fcbfc0101e001be8230ec1b03d02f3e66c8490f53f220c070006fa08c1982f0186794b84601c158359f39ea248d91f91ea20c060006fadfc1199a2f20a41800d52a5b0480590bc5dd37ca706cf24579c312420cfc80e000df41181d9265e41783e0f81ea5b1b23e63d4490833f20300037d6fcdfc1181f3340bc183405fa038062780f81ec04095136fad7fb0001ecd2404dd9bc830040006fe1502b9f94182625b00f,
  0x61c22d86c3d38632c41cb63e805034007000df5bfb586ae61c1319601c33c038006fadfc11bd100e5a01482f0605040301e0272cce719661a0d01a81819ec39879bc4f2d65db9f86231bc139448021b6513578430d4638c60bc924db8d01f68ac030000460e41e813026001bfcc99ea1ec2b2a50282400f0006fcdfc4b40c966684cb0cf1162e1ac80e07c1b43582702efbc098006fa08c178303771bc1db575e05c03405e36e0380037d0460ae060067a2cc4eb82905eccd8683406b1d58730f0ae034f89f73f0c45acc8e0da1ec344a28de31c633574945c02f1b70723eddba2b288340030009fe5a2213d100e0a00acb303c634c34a60ac0340037d6fc08c478959fb0ec1482f7a201c44c752821502b80c01a0398600c000df4118303a075c1cb0d396edd871f701c001be8230180ac1482f3ae7401a8340722d8e594676e7de201f40261b8a51bc06e0340037f046fac4dcfd17066ddb8980732d8e93cf,
  0x460b41c0375df10405b31052d45999c301020e5c4b63e80e4bc8140c21a0d981f000dfc0a80e06633d1999602a001be82305e0c0dd81f39c73de4a8c61a108aa01561cc3cd90183f0c45be0689451d21a8c66f52a5d516d1f63f42f22b1622a92301500008c1c83d2a80e14b82703e33cf99f187a1851981f000df4118178b20c0bc88b95514c3405e36e07c0037d0461b0339b706005c0037d04601c178303aec358730f3ee7e188b161302483dca262a7c61a8c60d01b6549bb628c4cc397004e1794b8461fa6ddd50fb4562c45524600e001beb7f046078480070260a41783002e038dd8891246561e81584c5181c00952e01c0037d04604ce7bc939ca301783001cc3421015376c3987a790307e1888176f9006511546f70d4633aa6f52a4801701f6179158b11549180b8000460e41e80700e0000381301c01c000cb19f0f4098000d60f82c86d7e8098b880e000df41182905e0c0dd83b00ed64fb8b8,
  0x25481602b000df41180105e0b0a8828000df41180105e0b0a7827000df40094c0580940037d00252c16022000df41194a05207c0037d0460a41814902a001be8237240a4080006fa08c1483028e03c0037d0465141480e000df4119440520340037d0460041482c2840300037d04600417bb6016000009050100000090400e0000090300c0001190200800011901006001beb7e6fe08c058290602684b0036b4cc5e233300a010043f4818030033345d72000080f8826698600799c0358730d3ae2406783387a8cc008003e2808490753ee0340037d0460a4184125693243e0909266a54b84600e001beb7f0461502b82f0600358600633401c0dce4020038ebb0d61cc3cfb9f8622df04c0929447c61a8c618a1b4344a94606ee3a37a2da178091cf792400aa0fb4562c45524600c001be8230720f4181b7024001beb7f0462400a82f060224491968787dc5c026024c39c130d03e6ec070334660380037d,
  0xdf41180105e0b0ef084000df41182906077440000046e103f8006fa08cee0290fa001be8230520c0ed87c000df4119d40601ec0037d0027281607a000df4009c60581e40037d04671414877000df4118290607103a8006fa08ce18290e8001be8230520c0e1073000df4119c10521c80037d04670014871000df4119bf0521c00037d0460041482c37c1b80037d0460041482c37a1b40037d0466f01786b000df41182f0606ec338006fa08cdc8300cc001be82336e0c0300006fa08cda8300be001be8233660bc2e0006fa08cd902f0b6001be8230020bc161ad0b2001be8230020bc161ac0b0001be8013560b02b8006fa004d502c0a8001be8230520c0d4853000df411c120601480037d0460a4181a709c001be8230520bcd304c000df4119a40521140037d0460041482f05868c210006fa08cb002f080001be82305e0c0af83b000df41195a0600dc0037d04655c17835000df41195605e0d00037d,
  0x6b6214000550aa002188556b67ec2a800046215c21080fc000118017981440004a0a210825000046e882e8006c2014280000fc1742c84f0001242804f0a41240037d046bb8180b0000df400aec0582bc0037d046bac148ae000df411abe0602b00037d046af0180ab000df400aba0582a40037d002ae4160a8000df400ab80582980037d002adc160a4000df411ab605228c0037d046ad4148a2000df411829060ad0508006fa08d59829140001be8235620a44f8006fa08c00829058ac04f0006fa0054482c13a001be8015100b04d8006fa0054302c130001be8235020a44b8006fa08d3e03012c001be8234f40bc4a8006fa08d3c82f128001be82305e0c13c010000df41180105e0b13700b00002c083390040080037d0027c016093000df4119ee0522480037d0460a4181ed116001be8230520bcf608a000df4119eb0522240037d0467a814888000df4118010520bc161e810e001be82305e0c0f2885,
  0x1b4000338d91b200011bf90640c8000d21b2000690d80003486b8001a4358000d21aa00011bf71a8000690d3000004220d01a40004686211a0003506a0003442c0d1000df4118017e00bc6880000210c3b8d0000fd0058cd000df41180183c0a41802c7d43280037d04600414830058fa4648006fa08c00c1e0520c0163e8190001be8230020a4178307ce0d00037d0460060f0290600b1f301a0000440d03402200218b5b3e631c00023002f8c628000461182c8c4000dfe18aac6b636d690c300000446058086230000bd1840006e0bd0001085e000002f6c4e0000aa268000550d40004e0550aa001bf43110223c4d06a0d2d6cfd069000dfa1888d90ed6c468000842e8000237ac2e40037d0460041482f060f54460006fa08c0088c10c0a4161be10c001bec3168ad85a035b688d05a18b50003dc5a0b4000005e90b4000df84106310a18c000851640002a855000214588006fc20448055120002189fb,
  0xec0003b05e22a0b80037d0020b4174f405a0008a9150001b86b0000023583706b0901200037d0020b67782c22a00062075228001be8230520bc184e5226001be8230520be71912000df66f02e2220008788f000204408006fc2044790f102001e00ed21e001de80221c001ae00221a0001d10b0003e88400008841c000fa20c00057b3520a0007a904000c0c79903000df4118019280bc810000a44040037d047238179000003f87f8000de3f8378000a43f80002307a1dc7e00095837cc80d80b037c0002308c0403007808c0007b0fa000df4118018ee0bc7c80015ccd0570000943e00000184e3dc000101ec001890f31ea000638f4000014798000a03c80037d0460041783083a3c00037d05c0d81c1d406c000220ef000df41180182e0bc768006fa08e0082f1cc0000084839a3900037d046004178307fe38800023002118220270040a0048440002186f80000210c138020500246d8006fa08dfe02f,
  0x8c4df187210056001bf8230020fc1301d03e6781585d070e018c31905f1898730f62328a1ac3618c925d50fd1f6919158aa04c001be8230021cc5602905e0b24288320a7e411037124220749193d00bc0037d0460053f82905e0c01603f384afa4286120a7d8418b88b222c1c0370445002eb80630c64490881d2464f403f0004d58d2692482480037d046bcc1485e086224441172309ac8b10a3b822c0037d046424880293b422400092116224608880003847010c1081780037d046004748ea2320bc161ef086001be82325e494938293b20dc0013c26e4d844022000df4118010860880b8290600b01c14d03a0722c97906ef4e64caa1e01a1369b70bc0700037d6fe08c0083960a0c016017608aa8ce01d2f32a83426d36e1781c8006fa0042682c21e00000843130260000cd132000118cf07a1d41e8001d61e0778530f0001978491040000d8020ca002720020c8000328640c419c310006fc2644110f,
  0x1d1581cdc03186320a4130836344d4fc92424a4d9348290010a25b1f62f2184148006fa08c008880520b08c8873ce7a4600260003746f07c0fe2005d81d000e018c8920360000e80930e024000160720700d8263f60502b0160000ac340262ee0980037d6fe08c2d06c0520c07296f90ade8e1474
]

private def stream4 : List Nat :=
  List.flatten [stream4_0, stream4_1]

private def exports4 : List (Nat × (Nat × Nat)) := [
  (548, 0x2043001300000000, 0x400000000000000000000000000000000c04000000000000),
  (562, 0x401800000008, 0x1400),
  (399, 0x6001000100000000, 0x80400000000),
  (230, 0x60000000600900000000, 0x80000),
  (59, 0x2000004, 0x8000801),
  (34, 0x1000000, 0x0),
  (41, 0x2, 0x104),
  (48, 0x8023, 0x10000000000),
  (57, 0x1000000000400, 0x300),
  (74, 0x1000020200100000, 0x100000000000000000000000000000000000040000000000),
  (182, 0x10000004108, 0x140000000000),
  (190, 0x3040100200000000, 0x100000000000000000000000000000000000000000000000),
  (219, 0x821000000000, 0x20000000),
  (234, 0x3001000100000900, 0x30000000200),
  (235, 0x2010040a, 0x80000204),
  (237, 0x80008005800500000000, 0x5),
  (183, 0x4081000100000000, 0x80200000000),
  (231, 0xc000000000000, 0x1000000000000000d),
  (240, 0x2000000020000000, 0xc000000000000000),
  (203, 0x41008100000000, 0x2000000000000000000c008000000000000),
  (166, 0x80418400000000, 0x400000000000000),
  (172, 0x3001418120004908, 0x400080000800205),
  (70, 0x1000000200000000, 0x100000000000000000000000000000000000440000000000),
  (226, 0x10c0882000000940, 0x2200),
  (189, 0x1000431000000304, 0x400000000000022),
  (164, 0x1000010000000108, 0x40000000220),
  (205, 0x100088000000092c, 0x100000000000000000000000000000008800440000000002),
  (144, 0x1000431000000308, 0x40000000022),
  (178, 0x2001401520000000, 0x100000000000000000000000000000000004000200000000),
  (206, 0x1401100000000, 0x404000000000000),
  (141, 0x2040000020004108, 0x8008000080008000),
  (181, 0x40100200, 0x1400),
  (202, 0x421000000200, 0x1400),
  (31, 0x2100210000000000000000, 0x10000000000000000000000000000000000000000000000000000000000000000),
  (64, 0x1005800590000000000, 0x0),
  (19, 0x9041110100000108, 0x400),
  (23, 0x10d1000100001100, 0x400001),
  (4, 0x0, 0x101),
  (24, 0x11081108100000000, 0x1080),
  (32, 0x1000510800000000, 0x10000000000085000),
  (35, 0x8053401300006000, 0x1),
  (61, 0x1000400000004100, 0x400041000000000),
  (76, 0x98a5418900048800, 0x40000000000000000000000000008000000d),
  (50, 0x9001000100000000, 0x40800000000),
  (9, 0x448000000520, 0x200008002),
  (29, 0x1041000100000108, 0x24000a0200000400),
  (18, 0x1001421100000304, 0x400000000000400),
  (22, 0x40020200000, 0x11000000000),
  (17, 0x242000000000, 0x100000),
  (0, 0x8000000, 0x0),
  (2, 0x0, 0x21000000000020000000),
  (3, 0x0, 0x81000000000080000000),
  (5, 0x0, 0x18000000000010000000),
  (6, 0x0, 0x28000000000020000000),
  (7, 0x0, 0x48000000000040000000),
  (11, 0x10001006, 0x0),
  (12, 0x2008200a, 0x0),
  (13, 0x500052, 0x0),
  (14, 0x400442, 0x0),
  (20, 0x20002402, 0x0),
  (30, 0x30003002, 0x0),
  (36, 0xa000a4, 0x0),
  (38, 0x800284, 0x0),
  (39, 0x80008204, 0x0),
  (52, 0x80108210, 0x0),
  (58, 0x800680, 0x0),
  (63, 0x40804280, 0x0),
  (65, 0x20600000000, 0x0),
  (68, 0x1a00180000, 0x0),
  (75, 0x21200100000, 0x0),
  (77, 0x44200400000, 0x0),
  (81, 0x60200000000, 0x0),
  (82, 0x240220000000, 0x0),
  (83, 0x2c00280000, 0x0),
  (86, 0x802480200000, 0x0),
  (87, 0x28400800000, 0x0),
  (88, 0x820480000000, 0x0),
  (90, 0x421040100000, 0x0),
  (91, 0x821080100000, 0x0),
  (94, 0x4a000a00000, 0x0),
  (95, 0x242020200000, 0x0),
  (101, 0x4c000c00000, 0x0),
  (102, 0x68000800000, 0x0),
  (106, 0x428040800000, 0x0),
  (108, 0xe000000080000, 0x0),
  (109, 0x1006000010000000, 0x0),
  (111, 0x1a000000180000, 0x0),
  (112, 0x200a000020080000, 0x0),
  (113, 0x52000000500000, 0x0),
  (114, 0x442000000400000, 0x0),
  (115, 0x1042000010400000, 0x0),
  (116, 0x2402000020000000, 0x0),
  (118, 0x3002000030000000, 0x0),
  (120, 0x2c000000280000, 0x0),
  (121, 0x9004000090000000, 0x0),
  (122, 0x4c0000000c00000, 0x0),
  (124, 0x104200000000000010400000, 0x0),
  (126, 0x60200000000000000000000, 0x0),
  (131, 0x820400000000000080000000, 0x0),
  (137, 0x212000000000000000000100000, 0x0),
  (146, 0x9004000000000000000090000000, 0x0),
  (1, 0x202, 0x0),
  (10, 0x20400000204, 0x0),
  (15, 0x60000000600, 0x0),
  (147, 0x420040004200, 0x0),
  (148, 0x820080008200, 0x0),
  (149, 0x240020002400, 0x0),
  (150, 0x42000000400042, 0x0),
  (154, 0x1004000010001004, 0x0),
  (156, 0x8004000080008004, 0x0),
  (157, 0x6000600000000, 0x0),
  (158, 0xa000a00080000, 0x0),
  (159, 0x42004200400000, 0x0),
  (160, 0x402040200000000, 0x0),
  (161, 0x1002100210000000, 0x0),
  (162, 0x2002200220000000, 0x0),
  (163, 0xc000c00080000, 0x0),
  (165, 0x24002400200000, 0x0),
  (167, 0x1004100410000000, 0x0),
  (168, 0x8004800480000000, 0x0),
  (170, 0x420042000200000, 0x0),
  (171, 0x440044000400000, 0x0),
  (174, 0x4000400000004, 0x0),
  (175, 0x400040000000400, 0x0),
  (72, 0x0, 0x10100000000),
  (78, 0x20080000000, 0x440000000000),
  (79, 0x0, 0x108),
  (73, 0x400000000, 0x80100000000),
  (80, 0x7001d30000000100, 0x400004000),
  (125, 0x60000000000000000800000, 0x8200000000),
  (132, 0x9001900000000000, 0x0),
  (143, 0x1000100000000000, 0x408008200000000),
  (176, 0x9001900000000000, 0x0),
  (177, 0x9001900000000000, 0x0),
  (98, 0x9000100000000000, 0x800008800000000),
  (179, 0x83800000000, 0x10000000000010080000),
  (180, 0x10009000800000000, 0x80000000000080008),
  (133, 0x1000000010000000, 0x4800000000000000),
  (184, 0x40006000610000000000, 0x20000000),
  (185, 0x20600000000, 0x0),
  (104, 0x0, 0x808009000000000),
  (84, 0x1001100000000000, 0x4400008200000000),
  (153, 0x1001100000000000, 0x4400008200000000),
  (155, 0x8000e, 0x0),
  (187, 0x20600000000, 0x0),
  (188, 0x821000000000, 0x20000000),
  (193, 0x821000000000, 0x20000000),
  (139, 0x3040438400000700, 0x800000000000008),
  (194, 0x14001410000000100, 0x10000000000000001000),
  (195, 0x820400000000, 0x20000000),
  (196, 0x90800000000, 0x10000000000000009),
  (198, 0x8011801000000000, 0x0),
  (16, 0x40100200, 0x1020),
  (25, 0x3000190800000f00, 0x80002020000000a),
  (51, 0x7000000000004780, 0x800000000000000),
  (199, 0x130010d7800000700, 0x10000c00000000000068),
  (200, 0x130010d2800084100, 0xc00900200000000),
  (201, 0x130010d6800000700, 0x10000c00100000000068),
  (204, 0x20400000200, 0x400),
  (207, 0x3002000020000000, 0x800000),
  (208, 0x82840000000e, 0x0),
  (105, 0x1001100000000000, 0x4400008200000000),
  (140, 0x3001000000000000, 0x8008c00000000),
  (209, 0x3002000000000000, 0x800000),
  (210, 0x3002000000000000, 0x800000),
  (211, 0x40014000000000, 0x20000000000020400000),
  (212, 0x3002000000000000, 0x800000),
  (214, 0x3002000000000000, 0x800000),
  (215, 0x3002000000000000, 0x800000),
  (49, 0x200a000000000000, 0x80800000),
  (216, 0x3002068000000000, 0x0),
  (217, 0x420000000000000040900000, 0x9000000000),
  (218, 0x80000204, 0x10000000),
  (67, 0x204, 0x20000000),
  (225, 0x1000070000000304, 0xe10000400),
  (227, 0x6008000020080000, 0x10000000),
  (229, 0x20040100000, 0x102000000000),
  (236, 0x1001000000000004, 0x800),
  (238, 0x204, 0x20000000),
  (53, 0x4c0000000000000, 0x80080000),
  (241, 0x0, 0x108),
  (242, 0x0, 0x101),
  (243, 0x8011801000000000, 0x0),
  (244, 0x0, 0x180),
  (245, 0x60000000600, 0x0),
  (246, 0x282800000000, 0x400000000020000068),
  (247, 0x400000000, 0x80100000000),
  (173, 0x200000002, 0x100000000000000000000000000000000000000000000000),
  (248, 0x80006, 0x0),
  (249, 0x60000000600, 0x0),
  (69, 0x42000200600, 0x10080000000),
  (222, 0x3003008110000000, 0x800080000000000),
  (251, 0x3002000010000000, 0x100000),
  (253, 0x60200000000, 0x0),
  (110, 0x40200000000, 0x12000000000),
  (254, 0x60200000000, 0x0),
  (255, 0x40800000, 0x180000000000),
  (256, 0x60200000000, 0x0),
  (257, 0x80000, 0x800),
  (258, 0x0, 0x110),
  (259, 0x0, 0x180),
  (260, 0x400000004, 0x400000000000000000000000000000000000000000000000),
  (261, 0x60000000600, 0x0),
  (262, 0x204, 0x20000000),
  (263, 0x60000000600, 0x0),
  (266, 0x1000000000400, 0x300),
  (268, 0x201, 0x0),
  (269, 0x200, 0x100),
  (128, 0x0, 0x8000000000800),
  (142, 0x1001000000000000, 0x800),
  (272, 0x3400b00000d00, 0x400000000000000000000000000000001000010000080003),
  (273, 0xb000b00000908, 0x400000000000000000000000000000000000010000000001),
  (274, 0x1043080b00000928, 0x8010000000001),
  (275, 0x2402820400000000, 0x0),
  (71, 0x3006428000000000, 0x0),
  (213, 0x1006000010000000, 0x0),
  (44, 0x3043e83800004f00, 0x10080002),
  (45, 0x820000000000, 0x280000080000),
  (117, 0x0, 0x800000000000800),
  (97, 0x800000, 0x100800000000),
  (99, 0x1040000000000102, 0x20),
  (100, 0x2, 0x2040),
  (129, 0x0, 0x1010000000000),
  (119, 0x3001040300000904, 0x30000000000),
  (60, 0x2003401100000000, 0x4000000100000),
  (152, 0x20400000200, 0x400),
  (151, 0x84000000000084, 0x10000000),
  (270, 0x98a5418900008800, 0x40000000000000000000000000008000000d),
  (27, 0x904144012020012c, 0x1200800040),
  (33, 0x20080000, 0x8000000000208a000000000000),
  (54, 0x20080000, 0x800000208a000000000000),
  (66, 0x80000000, 0x40000000000000004400008240),
  (93, 0x80000000, 0x4000000000004400008240),
  (135, 0x42000000000000000010500000, 0x0),
  (136, 0x4000000000000000500000, 0x10000000000011200000000),
  (138, 0x8000800090500000, 0x195600000240),
  (145, 0x81008100000000000000000000, 0x10000000000002000000000022000000000000),
  (42, 0x440008100000104, 0x100000000000020000000000000000000000201200800001),
  (21, 0x100000000000000009c5144813000090c, 0x100000000000020000000000000000002008081200800641),
  (8, 0x428000000200, 0x8042),
  (26, 0x81008100000000000000000000, 0x2000000000022000000000000),
  (28, 0x20400000, 0x100000000000000000403),
  (37, 0x2000000000000000010580000, 0x4400000000),
  (40, 0x8c4144a130580908, 0x600000403)
]

private def stream5_0 : List Nat := [
  0x478c28c8bf5c16121c87000a3b30e3597bd0f8bf5848f21d7023c0088733a7ba20fb0932b3ef23cac61da0a0afad13b97a1e3e61d870af00221b786508c26503be87bbf2de1df0a1c3e8b85e8b22d0af4c8af0022105018264ea3294d4f8d01d21e2521dad10b8701a3e4ca000cf251da2dc9400221b7b0a2b0ad8b82309424897953549432c2804d7c4ad092e8d12e73d25000891dbf25dc330b700221b7b0af082309426090b74db3c4d49926400b78454f4655014d0827ff1028da3cbeffbe8b8b6f254d002de537100a22ef2fbfefa24769dbf154d00223633c4069995340036eec1c14036c00886dec28db08c260906b1d2e96982d48865ad14dbf04c36c0036c5e50afc0e8db0022188edec2a0fcae0e094260902d0bbc6f1f3eeebc836d090a20b04e906ec4cf311ea1dd0745d2aae6298c9c5d632308bf5c16121cdb,
  0xb493f0e8529f80e3c8f90548700221b7b0a9a4230942621dba1c8a66072b060140b42e36183c144228d0b2d2f615fb0dc0651d14021c0088450bb4a38080c804f9800a300223b7ac017c5eb4aa64fc3a14a7e3b0153c81142474bfe626c5b3298a600221b7b0ae972b098180b9830f850392ed8721ea4ca300221b7b0a7924e08c2421caf2d2f61cb0679db8cacb27983f0b6cc494a321c004e13e1d0b4003072c800885ff790b279de6cc8b42beec1c1402bc0088ec0ab45eb683a660b40030acac2d0b8af2bc00541381d0b200333d4a9ee883f28ecc057b5be7c83bcfa63102048281ad80e3c452bc0023c6b1d337502670a065da100020a30038f4e445196a642c8f00221b7b0a718db094261cb064802d0b88750afc0e8870022188edec284c790262be8ba1de77453e7487487aab8766298c9c8717523f3eeebc80fb18,
  0x9c8ae0022188a23b7b0aac34b094261e0305150db01e7149e4a99e6cc46a28c877c804e14dd37c0c6f4a6d22ead85ab316c49d30b2b800886de7d02509a8c910a64d133320a600221b78b02b8b108d312980088623c29060907261c0b030ed28c0093a52d1a661c8870022188ade0c43b0e026815ec21dee13390e3ba8072bc38a37ae8201dcfc130008887b1f2aaac38321c008888728c4ceaab01be6982405013961300028e36b4f3e8f4a30020901404d53961f45f50ca30022188edec2ab0e0faa08c2509824cae9e9b02e7fc4c6e9819181805106361831cb051090bac46503140bba020da8f3ca0013000886dec2a4ee782509ba20e120a7c420b6ac6f2b2d1418132f91300088622b7b0a1e237094871dca38d6dd21c0088623b7ad38dc26014046eb3e1f5401eab49799928c00886deea8269b1ce21c05011bae585e,
  0xa990b632cced6a913000888782d0b1cde6c1aea64248f6301023c00886de2c44c09b04ac9436f1e30d8652b92f82405a290a7844c002d43b3b6978ae0022188adec28788dcb19b0b409b0473aa6740ae73df20133e2c04c1d06b501301942d4ed0bcdde378655a2b3613000c288f057410c0b02c00019c69500b100221c29f4130247cf04468302c0741ad404ac65ad10b9f2a975102c0c4c003574e53a4248f1943aaa4152258c3e5a827ca05a15831cb0002dec2a6298c9a57277230895cc89002234184cc12a62c4b02b874edb11e30ae0013a23c3a054ec2c4002c07450065ad25e3b0b00013a23c3abcaf42c0006f83a3b00c0574623c6b2b8001c0695004c0022188adec284ce68230985e0d45f452057b02f0a82e7ba947be9c81c020074a2bc432b87b1f2b00d4007c3472bc00888ae1c6d31d47dcbc056fe8470bab,
  0xcb39d17ed2a983a9f8131d19603aff3b0a3c002f4684c00221b7b31424260a41004c113781300223c084f146b30f40c069981aeed390111e90917800a78b1b0f042c8b4bd88fa9865b050b13015178ec3e67e0384c0004223c8f00223c29ec65ea642dee0d6cc057b5133413e8ecaa6f10c1d42c18c1d3bc13000888831785fac0782ba6cb013f2c6ada7aa61483ab0e7e2c8654ee5c1d083001404e4742c80088623b7b0a130aeebc230942609126e002f0ab2c4583010adb0f5411b327b590dccc3a7fde40ade679f7e6b262a04c1592b8b709a20cec5fd5e03015280d920c008862288c788df32435e4799e72d13f144ae0022188adec2a9e2c70409426092c313042459f0e882d0b88f7c403cdd8a0a00bd366c1bc4c0022288c782d0b115f701d14052065b048f00221b7b0a2c44c097040bc2a46c30cdc8f50c6c1966c,
  0x746ab7488b000b1ad29e3e600750891785f22c3d2d0524eda91d1096a09f17800b0844129aa6b88c22d5922c00d07241783dad4ef2485e002dec2a6298c9a9d09a00221b7889099301d1a82809f5616824b0f5c89200288a3dd7809d9b208900221c926f8060220c007c06b0f538dc109114896a0a027d585a092c3d721780020c4cac05eebf801b724b6c4c0030a0b430cb09b00222a78b1c12c317a6cb50761be09012c1b0b3e1089b17800b7b0a2c704978fad04ef3b00f0c0110498c6f02f26c00886dec28b17fef60942417842d4d1602c0c0b42e62da2cdc9b23eb41945e002e3038f926c00635409fe020ea8fba20031cc33e9ad5989b23c00886dec28b1bdab2afc250930472c36196a642dc905414728ec3e5823bd2a038300482f62c5e0022188a23b7b0a1e26c8dc23091ce1305e2c8b4bd87e74122c12870b430,
  0xb7b0a2c8b408c2574287cc86d1f87dc1125a982d0c2a35085c9f8131d19603aff28cecc002f44813002220c438815ec131ee1785f0547baab98ac09b0540088b90e3ba8070e2e9a5a080773f05f002221f237056fe1780088622b7b0a8f635ea78a0973eb74779181f842374144c00222132d31c477824050109acf85e0548c20c7d502db50e729fc5f12a5ec932519f8205400886dec290a09824784079fcf91e46c20c424f1e37892a4bc2f20c0088623b7b0a74e00e85979a679d62be0908303849129a317c443dc2f6f00b20c000e836b069713ee54f330ec88c0026c22dce03687054751f6db50d3917c4fcfe7f0301500221b7ad3cc90a09a9e2c6c1054f9801d4227381cd090498a0bc2a6f84ab08420f5ac691a82230ed86740540088a231e26c22dce036871787d500b21e84f9799917800cfb32428071785e001d0,
  0xc80004d52cc9d0a1c1500221b7b0a04cb14f59a5082309426090650640d500b26f474808500c3093b448b582ea3f43c22009382b3e899324cf34015a58d50a33701b52250982dcac2b73a32ccc5ecba344b9cf4060022188adec281319c3e1003dedf5512eb47fea6f07c0018142642309426090f31dc44f0e4e8c1205f42e330154cb39354b3018002dbca2dc15000350c815815ec04dee10defa70af04c000543b05400e4c320c80088622986dec2a0613023094267b1eee51efa7207004af1083d04edbd302a0b99f44eb01ec77b4c7d1cd3c0150a4b9e37868a04c008862288ede1f07808c26435ce04c590c471b4c9a22e874907d1d53904c00886dec2a374ff4b08c267402d0c287492f60c4050100dc680e9a27e0305c6f59c1f83100223b7b0abd83041872c1142a985c28cec9f82f46b006acab2f6b80c40088623,
  0x180600221c28139f66c090360e9ce10ad70185e0d43b1647e1b77a669b81181903403b40ede8c5b01800886dec281320ed708c241f86d6693dd41b8064650bc0348835d0c9b2d0560d400886dec2813500b2094267607a141d7d799a066a6b58480ba88d0dd493b7738c1420c0005754a7a4ee885e0022188ade04c711ded3094265299301404269816a444285aa10800886dec2813018230903b758421647e1b77a6693d11aa6196d016d22d04300180088623b7b0a04e206f50f0942687c308721d10ed6136d0a96f6cfa680200302d9a3d7961c85b41b43bab926b56a5a6422105900223d6dbb1c80e41843000135494e055d0196870e0420007a1d35edc04d0ec00ce26ea21d40e000886dec280608c2405435bd8b44883f0c80600221b7b0a14023098240c9224946d6f42bc211d0b8350030a04c3026dbdb007ea999a,
  0xdaef5d3eeb0c1bd23c00886dec2813230231184da96d0cf88f1a2501b8309a34100c5bec7094608c0030a50dbd20c5b0c066dafa53be6ebe41262c8f00221b7813a638309b7ca5c5bb011d852a6a44f58448c0030a6f5430c05b14335b94830022288c1365c3a0d8351d86fb4593419e001404e8c3500221c28139b0247fdceb5c4220c351788c1f86dd999a6e046a9803b405be44350030a04d436f45b14030232f6d3ed01188c00013a7c357fed713446bdad0a948c9a05b00c0ba999da8835003a593b0723000886dec281320c5e0908c1f86d6693d68c191942fe0dbc16c8300221b7b0a50143094260905b141174836be0ef519db802c8f23000886de0d48308c7e1b53d196cfe0c3216c830001350d40a545be0c67668596a9ae2948300223b7b0a04e6298d756d4a51640004c155494ea54650d4008887c1e237132fe,
  0xa6f4ed4f3e0a5f100ee725000886dec28133b8f8095c371020715bb46c302500004c8f252ae264a00e4eb11a9f50670db84ebd48f0020901404d00a000298e0c9900221b7b0a04fb39fc251a06ed8b7c0c182918ebed29f9c0980001325039a6098e0ec0b40ebcfba7014073cc940022188edec2813664f9e0f7c08c269406e74ec0b1b283b2d00176f03b3e6e9011fb7595e402600088c132529bb5fb5438f3080940022188edec28136642309426092500b430252c0b18ecb42090176f381ba3cc0e1fa114f62c85241a464bc88940003a0d88f86e188420a82607b548f0022304c8f4389805c203cc8f00221b7b0a04c9208e500c09416ed8c2771be0f326000c28130b7416f5eccb39cb41ee0e435ed068d9a9feb8940022304d4320c5b1429ea6066daea443c1b02260c504693a9fe88920030a04ed72335b506c6a7c50,
  0xb420bcfa0c0211c3d59a1c992269ad31f0f5595f27c380022104dcf0b1d0c9d3f7e04996df72640004d9ac12a625000886de8dde42d0b208de723de62b9250c89b15832000651a6b423c000185213006000130d78ee83a80705fe99901684e074f114800888130d47b23c761bde9250a32b439264527a0f62c1ff7928b0d40088623b7b0a04e1a2b42309824148553d941d7a7e7fe191e6929fd4b2c0170800c069f6139ba961f5bda673f8667c9217ccad0032aa637f2c00004ca0264eb11b5f5047913a7fdaf599c2f52b400886de04e1a28c26af4f67fe192b2920e51fa637f28c0004ed74f67f1e4ac00013264a00e4eb4f4461e67e9fc2005cf328c0088623b7b0a04ed12643aad0364f023094a01e45041d39b96d7a6e0d721c725046a64e970e0b0420c46f270c02c35c9400221b7b0a04c94504a009424a5457bd517,
  0x436d77fdce0e2c016ee650c94a9ab2bac7e3d78bcc80b73ced7408b975b098c3800221b7b0a04ee508c250e09910d27b4030608380030a04dff738a36f483758380c06766b04066a562c3800221c2a9f092f5688ad00013b949bcd4b166b04066a562ca30022188a23c28131f0788dc24bf90d9f5ce0d83a13ed70c8711ded3529936fc9a035c27eaa76a4f1705fe2849f7f567a386b4a03200221b7b0a04c327583b28ec016ea5252a63c4f57dcad2647ecc9cfbf48b7e46b98a637e32e9dc302851856cbc0c80088623b7b0a04dbd43c2675012754ed7c8ad7d0727cd3073c2b22d1998a63e4a772b40004c9a6b70f6bc9e275692b40088623b7b0a04c38434230949910ed0a95820c3b04946bbf4a3000131946953c9900049c113f1a47e74332a1c430022188edec2813811396f50f80c257e60d0c0998028f0e043ed25b,
  0x2636c26e9fd88922480088623b7b0a04c5209426202c0b18553ac51b42090176fcf88ba6e7fd88680b43037e600210e3c5ce7ddcfcc87e4ea2c7e63fa3518148008870a04c9820051126e53ae09015f20136fcf809248f1d8aeb7dc304eb267e5f82000088623b781352dad08c25099f47ce48a55946a8a424800b7a7ed769fdba39bacabdb68398880002dec281313c3614ac016ee650eb2cfb621ba9b0c0802042a46052000132033ee9f8bec4032040088623b7813bad1ad822c988bb5b576200815748000221b7b0a04ee5094a3b433e14a9bd89820c0520001314b3e9b69b2485200223c2813148a3b5ea56f4833bc301998b43c1214800886dec281312704bacada7c2509030bd5b86f51b899f1a769b9b4be2af3e578a928c0088a2304e7d1704f0d8381d86f53d93529061e5e01249a6ada96b48a0e00088623c2813,
  0x82405012490f7621b879cf89bcb6bddcb618a8558fc38002dec281327b621b8681e430cb53dc11429e85582404dbf89cfb41d85ae0a659a030c2780088ede04d9952ebf1249e9f8443d8a46b6839889e002de2aca455d63988a400359dba70bd5f013a9ec937c27800886dec2813b445c13c36ad025da93cbaca34e498b5e9b83449cf89e918a93a4e70c1e082d1b8309800013cfb10c5646028e72a400886dec29916f66a08c250983001404930ef0381262ca300221b7b0a04c98a6ed74e423094260909ecf9c86ed8f71c30e22a846e3aa1421710f126000886de08017c4c256e4290ad1b2780088f0a20d91d75076f467010309b8ef6ec112600088623b7b0a04c52094260e43a12a983af7c824057c804dbcdfcf88b15c0e24b621ba7e43855ace68739cfcc87e95e3e279585508a1480088d9950dad15d946a8a415c00,
  0x170011c6d32688ba1f321d47d4e40100221b7b0a04c31004250b4300545416e9bb4094a99bd3807e1e8f13d412cc8ed61287a825d22e769880100221b7b0a04c43c9b2c0900c068070a4150ed9a3c4d91fa0b04732832fd834150022304d0dd0646053ad4184300333ec2871add04e0310030a04eb64e7b07e430a35bd7dc093c4150022188adec284910eb70042309424515100fe951f0319b00100221b7b0a04f4ac839b1082309ac016d14a9ad0c242f0bb8bc641500c0c02b1b6f4f43b40e1fb926305f31677988c4565552280a002de5aa789885f0022188adec287c0c01508c24495220adcf1ab28742af05400018320f4008862204c320f4381ec711ded39f6096fc5c13c36a5c9aa9d4a64f6a7f9c27e9fd7068e4b0320038ee83a80705fb85900e44e074e10f40088adec28130e0521d86f2609e0e44aa60eb8e272,
  0x210836e6c0200221b7b0a04c0208c26a71ef2be53c8040b005b682d045287e2c8b00e633cdb0286a156c7f00800886dec28130f03702ad709426008152647e0c59ae3d420b4598ac74b59ae8f8a52116900800886dec2813054241c87a9a49a9b8052800d3cec016cf18454a04a14d0e910be5d455aa1001500013e3d9a1d0599b9ae294a75a41500221b7b0a1401508c24008991b47e489420b7b400800886dec281305423b00a000a69a78725099aed0590b48b49687008008870a04c15b40241ca695289a015cd3cdcc725cac2397975156a840054008870a04d3d5099a7344d035cc3a5c972b08ca02e0540088623c281365ca00904b9a47266859009aeed4a53cdaa93840ac40200013179521000a0022188edec2a370640d02002094260926943c3b1c120165ae0b8a5d0daa93840ac402002220f69ce51ef0284f,
  0xc400886de00826a5ee6b005416dcd029cc0c47269dbae1a4e008008870a04e69268056b0f3725caca4c6c2f929dc310030a04d9a164196b9ac6f0a5240c69dc0a00223c2813e78a00d43641ad302872668598adae50819295aa10325dbb0c6f277140c5234932473562c8fa956c11882568020022204c7c1e237bfa7d9b1ce004021804f184410c4711ded32680d3c59a1e83b151936a54a284446a80100221c2813c73250903664ea76a5fa7f8a127dfd5a55359dfb30c6b4a43b00221c2813bbde44ff5e0903779c7ab5de6056c00eea5035bb3d4310b6114573884c728514a0c40088623b7b0a04d0639ce909872041306ec2d0ec0088623b7b25da82309831034154190f1c8994901500223c2813a90f56ec2dce0729a49a6af0d0c49d2856f58b0c0c40004d699dc86c315f0c40088623b78190340809906c447295415,
  0x88adec2afe9b023094247380adac151c477b4c9a6fc8b0edcf0d9efd3110d243f028008841352993a9dc27e9fe705fd4b28e0ec00886dec28137903b08c25092eb10aef104600d93fb5de7798151c0679a525010305fa260540088622b7b0a04c5b151cea5c230980ab5c77b3ae6afec6266eb1f860e9124a980ba1cf53b5d022e5d6c26302800884130f539e52e27be0d8308382c093c44200013c119adc1420680d77c603a1de0f5dda26e20ec0088623b7b0a04d519f42509a34e3b8db7fa8072e1e5190958560c40000a1884207e9ee09b01de980200222bf8021ded3a5ca00080088623b7b0a04d0d08c25099ce0083a17514e51ef51f9bc802f0a82e518484f2e6ee144734031c9cc3cf1a0c5c902058728dd47410abe316306a44657d800200221b7b0a04f2150ea608c26093861b48748a573cc30905c9461ca13728,
  0x9af7f198440022188edec281323015099c9a1b290bc2ee9323ca04300c40134086e9386f86a1f87241f92ba9aa05400c6b1793843000133d4e9034150022188edec2813e68a008c25098240d8060290e05443a936b0c78349d2611b670c35ca7d074b51702427d100a0001339ce9040430022304e9e1990ca681106f143ba4e103a20c400c2813141ec505ee13435caf830b8666f13ebc040e97ba0540088c1302ad7b940f3c6a43d414e974293b77404401b9381ab52cd0270b0663726e0480a0022188edec28190942403d42a7eeb45d07bdc0f00221b7b0a04c0f08c2561735df0080c3b4382d003c0088b0a04c7b1a0660f18d6f26e0c00803d8bc50119824ea66c0de53e0fc0f0022188adec28507b320094244f1417b87613402caf830b86623dbc4fa9502c185f80a000310085c13c0a8620ae9ce19b2e10740200221,
  0xbf8031704f0405b15297b3ac6b62bf1833ed88651b83da6c30d30810ab1d00c0088c13dac103c5f705436052a443810003697bf4cc783fa35387e41500221b7b0a04ed7a90f508c2509014055821083090c1400221b7b0a1046039777099426ec0c02d8a1f830634150022188c130410e05436da5efd331e0fd383b9f97ddf80400004c11e51efb9008de3b4112d005400c28131483118041d5b35de3340c324deb5c4b427d1008a6c449aa4604400886de04c0d068230942604036e529c7bee402378ed043b2eccb34100001302b947bee402378ed043b40100003803c0a00221b7b0a04c0a08c250983a1779b45394a71efc82e45193cc242f0bbb8b3ad87344300d44730083cc72375c9042866332813511b676095c030022188ede04c0a0945b15297b3ac6b63097373e7329b0550e11011020dd3d42f72729a180a00043,
  0x37c08039be9b47e1c80daf6958532384c03002dec2813dd9aa9364a03400886de00c2349c0d7bc030030a04c2d0c00510dec3cf540200e7ba6d0080373a8703c4d3c4126f18d1587edd22c00c00ca32aa38567f13c03c0088f0a04c68a786643c0d0200e134f10498d62c300340088e33521f003400886de04c0a08c061844a0f4ebb8b947bc057c804dbc2a249a11680a0039c0f0060180088ede04c0f20060d5841bbd41525980bc377c29ede32413aa40440db5c0a02800c28132839a3ac350dc0f0bb6eed29f03c0088c13056cc3d4f30524e0862f03d0e9ec3110383eb846d700f00013ecc370f33ee94a0a6e4edde2fe1c40def359cc660540088c130501906c44432cc198f3e0e4e087658bc1400222984646f39a8183e139ece0deea78667c26f05000886de04c038420a8260881dc0e9e2d915c170810002dec2813,
  0xc28131bd3da6c79dcca30200e180f06ec120c18d02000886dec28136e4f508c260a421b9e3a91c0f0001305e4e086d39a0f11aa5401da96a09f0340004cf33d42102800886dec281398a632ee75580a201c0000e108250400c00886dec2afe9a4256fc04268a0cf85c13f6b0ec36b89efbbf99cd0420c07e60a5e00c00888021ec1000e1b862077958e3ede719a8bd100200221b7b0a04efe08c250980aabac6b00ebb436f015f2cf88b00c511803d7bc07df45710f621b808038309a26d031ce02e876812415ac561144c042f0a8a6374030022188edec28132029bdf4230999910f620200e0c0f19b41273a876812415ac5611be0bc0700221b7b0a04cf3d50267e80700c0d047810a84303a6d73a8703f330e44d16b1d9764117c030037810c0e9b5cea1c0f0e45ac8411000687be7f0f00d00221b7b0a00e11094260bc2e,
  0x1244a1e67e5066a05eb9028093d80b062f339759024000fc53d903d02800e704c0dc3d020000193c01800ea25a01c0088a2304d971ec0682405010a0cf8071286116a7226f620180088c13a6d3d1e7736640e1827e01c00886dec28133ac2509006c104a124799fa6a05ed7a6cf6cf83f45f6e03c0600221b78064f425098799a80a05e7eb5846dfd3b1980600221b7810b442309426bf8070db9b12f947be9cc705cda92310408015bf0128470ac9b280300c00b4facda842c12eb020004f0501776a4f47901c056fc042833e0203b26807002221ec080200088623b7b0a04ed341c2309426092d7a6f3e01e940caa81804103c176ef888ea4e084e601c00886dec2813cf9ec02b9c094247b9fa0f4078ef1345c2c09d2d01c00886dec2a4e09696037517edfd7faa72700701c0086e188420a82607e9e371325ab541000222,
  0x98247a9eb190637b7b79c5970cc348d390e3ba0e36dfea0160725fe72c786103412bb1969e65477ac43f10002421bc0bb63b599bbecabc2db600c00886dec286b1d023093bb61b100b828c501d080da6f4290acd60080088a23984138184c7b1ee004021d86f8680301d971ec06af4f67fe19a480502055034389fb947be9cdfec30244a3ae60010430040004ebda68f6508431e646062b902400c7c4c0f4370200088c1302009bbc3c180414f6d79f9491e5f09aa9e0140403b7dc680500221b78130f4ac08def128eb67b6f8a3610240004decc7d3c7b83d0f13db5c799a805010f3dcf547ea007500e9f848dbea76a7767f96b7f68e697618a6802155313b282240800221b7b0a04c06094080340b0f40ae51efa72e23da070277db0f99ee40410c30039829a00c018000deef03400506bf124601a1440f40b000139eb04,
  0x9c73ee521b86210828330d01e3542d0c120c58478f029c48274738425497cec080022200405990cdbe8070022188a23b7b0a04c0100c7c08a34e438ee838db7fa80581c97c23091ea7ac637b7b79c4d5e5218b1d510d02da7845ed316ac4290ff123d01d2a19c585601e8882a88e6196e188bc5d0060022188a23b7b0a04c0100c051f025098247a863ede3d8d79fb76715473e86e188420a824330d0450781f9ae66c407a1d0620b43026d4c6eb1613829c48276f8040866499584768066dcd4348d34dc0400222b7b0a04c01318c4193b7a08060022288edec28130066298c64eddb2014008862288edec28130040393a520841d094267a9eb190637b7b78f6dd89cff9aa7acfb9486e188420a1886c0cc1e07e6bb1d529b7101cc67194450b4305314e4831613853d6829610b593c2f2573b010008862288edec281300425,
  0x22188adec281300403014080082309426091ea7ac6418dedede3d8d79fb76649c73ee521b8621082a090d01e07ec73f9053569e1886b1e0ce0b430ac5526eb161002901312074276207a1a589944c02a1b45c4c52a88e5e1795dc96004008862288edec281300403014081dc7608c25091ea7ac6418dedede3d8d79fb75519c73ee521b8621082a120781f3f50e3569e1942d0c2b1ed3161003f84dbd9459b854c00080701a17858020022188adec28130040308c25098247a9eb190637b7b78f635e7edd
]

private def stream5 : List Nat :=
  List.flatten [stream5_0]

private def exports5 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 52) (baseMask := 0x2950001029502951a971893189300051892029500001a961a961a9702940000029400000295029400000294000019450295189202940294029402940001fd1e00000001400004be079d178bc88f0057940018400b700fc7106380084000f0711840bc8cf00fc71185a328cf009f8a200d51232000000860002b0810000080000040200a2eea20019122809df4b01dffff677ffbf7df0003f09fb52db500080cf8500022000f67eeade6df0003fd9f34cdb4000f7fffabefda0003fa9fe5bdbdeff97ffffffeff000f7ffffbfedb000039010a12611400117011a167010001bc0080b4087000e000ccae61861ff3c0c465af9c69cf1bc0091300038a0e86cdccf406007fbdec6ad7f9e387f102000000040000005ac608195ffafef7fff7fe2417895332cdbdd00fdff7bc71e9dffa4e36bc70e95ffffffffc76f95ff) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 59) (baseMask := 0x10001da97da9718931893000100001a920001c892ca96189608971a9200000000c8920294ca9600000000000000610295d8920294ca97029400000000fd3e000000014001047f8717f38a29e6000d8000581002e00fc713679ae94b00ec715718248cf00fc711650acfcf00df90011cd123200400000008401270010028c00042cf2f3c5076c917f2b0963589adffff6ffefff7df0002fc9f55adbda0157725e1543a000b2fefe154390002f59fe5adbd000d7ffffeffff0002f59fb5adbde98fffffbfffff000d7fffffffff0001390b9a1371108013d019a1360848000000098618618000000008e1869807dec6edfd9e79ff5b68000580000001aec011580010807facee5ff9c79ef0040400401040003d02440238600bffffffb7eb15e7885332cd35d10e4ff7bcf0e9fffe4ff7bc70e95fffffffff70e95f7) (importMask := 0x3fff1effffdffffef71fdffa675ff5fceffffeffeffffffbefd7bdffdffffffffcfffffe1f)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 67) (baseMask := 0xdbd31b1300531957001119130001000bd8921913195600520014095303121de4005200520317035200100056195619611bd719d203961b53005200520052ed363000004000001089871ff4026da5ff000004000000200f8711300b68ef00fc757138208ec00f8711610a4ee700df86059cd1212000000000000094100000000000000d27508202c00003f58eb5edbdfffd6ff3fb92b90263ff96852dbdfff80000624004000a30727af0490002f18f15edbd000f4ffffffb7b0003fb9e15edb5049d0ff9fa86eb008fdff7fff7df000101010a00213080115010a076134900000000841640000002408061d6680ffa0bfcf404307f0020a00000040008800a11091c6000242ceedaf9a49ff0000000000000000100400606200bcffbbda0cb9697895332cdbdd14bfffffdfffffdbe4ff73810e95bfe5fffbc70e9577) (importMask := 0x3efff7fffffffffc857119e8899f010082507ffdbdff61980461400080040a2b63b12224000201100080468811e49005049000004000a84f84483d28b)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 57) (baseMask := 0x1b570b53005703570057005500550009005203530b52035209560b5303101df71b5203560053031200560052005419611953095203560313005200521956fd6e04800004000000018006101fe743ff88b101400000000d4711318be8e800bc042188963ebc5fc7101b80084200df82058c03220000000000000000000242202200000000262000000001c88fb4a93dfebf2ffd789210d3f3eb97f53d3dfff2080381c000000208020480000002ff8715acb4000fdfffffe6420001f79fb4fdbd8f0d2ff9ead6fb10854fa0fa5fff0000000400125000000140000105000000413000008180000413000008102007ea06fc869829f7080810900000000180810900000008fc2ceede28420df02000000004000000000000000007dff5b9e06ee417895332cdbdd14fffffffffffe2be0fe73870e95bfbfffefc70e94f7) (importMask := 0xfffe2277effffbfbbbdddfffffffefdbfbeefc07f7ffffffef137ffffdd7fd312020a009004e08cf0010001900520800002bb49073e1c002a40008004201decef7279aa0021068502050819c085618514b102c4ca8046004ca9507)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 57) (baseMask := 0x531b53805700570057005600010009005203530952195219520957030210770052035200011b0200000056004400610b130b5203520053035600540956fd06040000000800002d06171019e522ff64e000000000000fc006188063ef007071910024aef00fc79481986dea00df8a078c812100004100000000008550e0680208000152e0680240a3c16888358db4f595af1de09490da63f296e5353dfff000001801f7000c0db00805b00003fe9934ddbd000d2ff1aa96da0002d98755bdbd400afdfffffe5b022fc6e8bfdeff0001110500125001805340510565011b100290902800460004290802e086700bc0ce818b8841874ca0090000000004f900901000002176a7260669820770000100a0280000014300102a00084eb4bda40fc007895332cdbdd14ffffbfffffffffa4fa6bc70c94fffffff7870e95f6) (importMask := 0xffffffffffff7ffff7fbefeffff0901fd9ab38155860efb3cc82a3bdffafed303ff11abbc0ffd64f83c0bb010400000800100407ff76e79777f4ffdffaad8019020fa07800015008e64c180ec10402202003a13781a1f7891061a40004100000406a008c3d6821675)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 358) (fuel := 73) (baseMask := 0x353004344d70353000100010001000903520001095200520352000100001077000003560053030200000000000000610b53095203520353005600000000f4240000000000000203431400040000f7000000000000000080400001e08e00f07151010000074e80800200448000898000008900000013000000001000000000000000000000000000a100eb82440000ae1e8eac8200009bc16b84850d10fff00000020202000420000000880000250910dd95000425694a845a0002da8fb4b100240bcffff94000104c014808c5240000040400000281800040002000001800000000000006000000010000000008c048c1a08800040280050000000010380040041009303022ad8861800340000000001000240020000100002ccfa4b42ac00207895332cdbdd147fbdffffffff3a847048450000c9fb9ef3870e9537) (importMask := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff021b40528170cb814b26d59e2510900a000a301c0e040511c800a3bcb8e3e5603f83e07c00ff88c88000178004100a08000000004808110200140100070e00000006c00c000f40005202100c400002000002000000004701084010002200000200000080004000021)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb5 (0, 0) (by decide +kernel)
  simpa using hv
