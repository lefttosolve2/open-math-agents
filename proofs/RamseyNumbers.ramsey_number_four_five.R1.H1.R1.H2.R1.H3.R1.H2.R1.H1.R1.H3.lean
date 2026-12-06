import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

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
private def decodeClause : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, bits, signs =>
      if bits == 0 then (0, 0)
      else if bits % 2 == 0 then
        let (p, n) := decodeClause fuel (bits / 2) signs
        (2 * p, 2 * n)
      else
        let (p, n) := decodeClause fuel (bits / 2) (signs / 2)
        if signs % 2 == 0 then (2 * p + 1, 2 * n) else (2 * p, 2 * n + 1)
private def tokenTable : Nat := 0xa28b18004000180090171800901b1800a1271800905a18009030180080201800903718004000180090041800907f18009056180090901800904a180083cb1800a02418004000180092c8180090601800904f1800907c1800907d180083cd1800a023180040001800903b1800800f1800901118009069180090761800906b1800a027180040001800800a18009093180090721800a0a61800907e180093661800900e180040001800907918008038180093b81800a36e1800905f1800908d1800a01a180040001800900618009096180090511800a0c01800a1701800800d1800a1cb1800400018009014180092c9180092ca180090411800a0e9180080181800903c180040001800904d1800905b1800902e18008032180090881800837c1800937d180040001800a116180093e01800934a1800908a180090441800836d1800a02618004000180090711800800218009034180090751800a18f1800837f1800907a180040001800937b1800902c18009029180090131800904c18009022180093d0180040001800902a18009095180090391800905d1800a1cc1800803d1800a3cf180040001800a1e7180080011800a1b1180090431800a0991800936c18009036180040001800936a18009025180090841800905c18009065180091861800900b1800400018009049180091881800903318009057180093681800800c1800901018004000180093671800902f180093e11800a1bf180093b6180080201800904b1800400018009055180090921800907b1800a1c31800a175180083cb180090161800400018009054180090581800903a1800a14218009089180083cd1800901218004000180093df1800800f1800901e180090981800a177180091e11800a087180040001800800a180090311800a01d1800a1ea1800901c180090911800934c1800400018009005180080381800902b1800937e1800a1741800906a1800937a180040001800a0b518009080180090191800a329180090831800800d18009007180040001800a1731800906e1800a1fb1800934b18009061180080181800900818004000180090661800908618009078180080321800a1a11800837c1800a369180040001800902d1800908c1800a17918009068180090471800836d1800936b180040001800904e180080021800a06f1800a11d1800a0741800837f1800a046180040001800907018009052180093651800906d180090421800944d1800903e180040001800a09a180090591800a0b818009028180090821800803d180093ce18004000180090091800800118009085180090771800a0ac1800908e1800a3b71800400018009035180090531800a0ab1800a12c1800901f180090211800a0a81800400018009081180090641800906718009050180090151800800c1800a08b18004000180090171800901b1800a08f1800905a18009030180080201800903718004000180090041800907f18009056180090901800904a180083cb1800a04018004000180092c8180090601800904f1800907c1800907d180083cd1800a10c180040001800903b1800800f1800901118009069180090761800906b1800a097180040001800800a18009093180090721800a0731800907e180093661800900e180040001800907918008038180093b81800a0d61800905f1800908d1800a003180040001800900618009096180090511800a1f41800a0da1800800d1800a0621800400018009014180092c9180092ca180090411800a1db180080181800903c180040001800904d1800905b1800902e18008032180090881800837c1800937d180040001800a107180093e01800934a1800908a180090441800836d1800a04518004000180090711800800218009034180090751800a2781800837f1800907a180040001800937b1800902c18009029180090131800904c18009022180093d0180040001800902a18009095180090391800905d1800a1e21800803d1800a10a180040001800a1c9180080011800a09b180090431800a19e1800936c18009036180040001800936a18009025180090841800905c18009065180091861800900b1800400018009049180091881800903318009057180093681800800c1800901018004000180093671800902f180093e11800a063180093b6180080201800904b1800400018009055180090921800907b1800a1311800a0ad180083cb180090161800400018009054180090581800903a1800a19118009089180083cd1800901218004000180093df1800800f1800901e180090981800a05e180091e11800a048180040001800800a180090311800a06c1800a3061800901c180090911800934c1800400018009005180080381800902b1800937e1800a0f01800906a1800937a180040001800a0c318009080180090191800a206180090831800800d18009007180040001800a10b1800906e1800a1e41800934b18009061180080181800900818004000180090661800908618009078180080321800a3621800837c1800a1dd180040001800902d1800908c1800a03f18009068180090471800836d1800936b180040001800904e180080021800a0c61800a1171800a1ca1800837f1800a09c180040001800907018009052180093651800906d180090421800944d1800903e180040001800a094180090591800a1dc18009028180090821800803d180093ce18004000180090091800800118009085180090771800a1561800908e1800a3cc1800400018009035180090531800a0b61800a0e21800901f180090211800a1b21800400018009081180090641800906718009050180090151800800c1800
private def decodeToken (packed : Nat) : Nat × Nat :=
  let entry := (tokenTable >>> ((packed &&& 1023) * 16)) &&& 65535
  let token := entry &&& 4095
  let rest := packed >>> (entry >>> 12)
  if token == 2048 then (rest &&& 2047, rest >>> 11) else (token, rest)

private def decodeChunk (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, raw =>
      let (token, rest) := decodeToken raw
      token ||| (decodeChunk width n rest <<< width)


private def stream0_0 : List Nat := [
0x1009ada82a130fb27a4fd5acb7bb5c2cc20135b3f350746534cb0afd056c94f1df37265dfa35eeaf4af044c560b1cfcdadc4dc915fa9eb95e57a6b53bef1b73f26b2dee7f543d069ea147212bf01e91de015f8b4f3c38b9f51f56be81edb81f834e10e02eefbdbd5d9a443ee6b2dee8fd43d3df6b596f7aa89d1c90229efb1a97c930348fadac2dbca103f9cef943a3a9c1b4a964fa9a6504544a303e96b2c0f796de3b460815f4348a6548e4f9dacb7b8cf39d021f33596f73f03f23ee05b12696ac1cc2032c32dacb7ba0450e0b598d14413a17e59813ad94fcab146219ed19e26d8909bd5ee5aeccbe56af02f51363e46da6152605bc260db4af52e042abb5a2f02840baed0a16846550c68f8da8ac8c88c5e97c4d28827428c5f65f6d2b42b22a062e62ed60861661c188188db4846538520c20c65b69614632290614,
0x38c6abf0541c42eb2deee794d02197b596f765e7cce9b9ea50a808eb8d70fbcfb8700910fbb4e537fc22b5b3fc68cc34406cab97d55d95e1390af0b30a8960960b4b28b395c95cb596cbcfbdefa9388bbabcdf1180d6704fd541dbd6d03943d57fe7660ddb6cbdacb7bd3d021f769a412bf596f757c6d1811f9ff8376b602b6f6e8f97f8fb2f32f6b2cc3ec9e93ff6c6d86f335779d946f596f722d3f66814d70fbb4dad900b4661bfc3ff7bea55eecc904ead944057e9c03fe2203fd3f31671652b93ff6dfdd55eff9a88089c3982fd4ec9b81deff5b697b949109625638b39fe36d3df8d6f57f6d78878a78ad7f657e5802a2580d2247f62b019257857c29a7f6d65bddae166312d6cb1c59cfedacb7bbf502dae9f41864a7beca6e06edb7f4d2702727267f2d34632e4987f0d2327ce7d248e7eedb4bdc978779c11fb3596f7,
0x638b2ca00e703e04fc50c538600e4ca5438c38dafe0385fbb0c18e681ef2a049f02d0601acb7b8a70bd1933943610c70653f99705b89d96d9ce8c00c707197a071b5ee415415b670876a30031c3265e8326d7b9392832cb13b1430b432e38406565b597697b8ef12f12d3f640001ef256055ce10d844154173070a76a73cb58b208989c8b79ca04f29b52685d66b951d434a32e3465ce60a252608d74261660860a1d41c65ce1d4d34823e5f0742d330616802b8ce9985b6d2e84b3465d0ac0101eb35ae85fb92124c3a1691c1982f830d3050df4016bdd691c90b5a0036d2524424520e30b48a14a004e4e45af728627e724718db4bdc778979cb96935ff90aaf9acb7bbf535b2013ff5050ac2d747a4779e721f0746eb3d84de3b2eabee5ed95f7d4a701c42413b41ddfe276aecaf45513bdb4bdca70b3832499dfbea55f1098a98b18aa0c6e304bc4b4e10e44b4828d3bd6ec71820a,
0x1383860ea10310516018e11530812b1292502cd6b9839f39e44c4844acc14639b45dc65aa671697eee7c581b6925e8001d4d32e3461c27f053fee9249405f838db697b9091086dcf7d729229081ad20bb1393f913828614f3921031053953980af1692831682d324e294b38580b58e339401e288a71c21d449633833e5c249f4d208f98b07536a3b8ccc18d071b4d28cb8d1925870b5eea0440c414500e5ce542ece4c53c38cfe0385fbadf0bb6ada3a47ee48464897838db6992b6c0a7b7661cd373df7f488b94e10e00718c99b81b980f796c632ab549c94b081882940077096a000a48ab8c70651cc1cf2c82262de73413ca6d49a1759a1d4e5795d22222a19421a72a2de72c13ca6c75149a17194d7f032e31c1c2fdc8a9869280948c735c31c28828cab48c8ca9f49238c9b66ee44fdcc10b2c38ca0064ce3053838da4e4e14a0c2d04ece18cb819596d5007381f034a32e3465ac496276326d2b02ae,
0x37236f3ff36c3719cd65bdc070f7f65823ea9dd3c8bb340a6b869b5b3fc187a3176a97de38438042cddff0ef110113b2ed9faa1a3b30e6efe55fb15e1c40ac08689c9639c29501c507c05806730f3bd29e2ce57ee5755eff82ecf9bb9c40bb6bfd2207bdb2ecc2edacb46065e9dbef7bea4e22ee6f89046b199c13b350542ffcdb0de77acbb4bde775bdb8cdae9020fb15f037e5585d82c60775de5379b19b79d99070c9a837ff7a071d074a70137ebb571d70cd0e311310910824e524520654b484e42ed3bdb48ca1955aa4e4a5863840c414b38be90a99211f17e25a11369217ee930979718cd6da5668b61fc8c707789787709694b2001c98828651cc0898b79cf19a61c5f4324194d24225660a19ad2d219a19472a2d02de728a6d698529670c4a22c24329abc8be85f8b39ac645b05384acc1c5b1aa0440c414638b684344544844acc14639b692ae29e59a73825a1d459ad272,
0xd65da5ee653df7e3587db09b79d815777cb67ce40e0b596f76a46a846001adb5d01ec7796c24ec198ce11316814f2143775b7126f3b312012069be1c01acb436d2f729e41c1c638235ac15ea07dda0716812012f0ee12d38413e1463802cd2d21217ee930481a9289405f8b49b51dc6660c00b35a5a448187eb9217ee75c93145dc69784e8b5cb783dc4f8a18481ab684e8b8064971a5061f4cb1f4925124890960b5ee480485fb92b18d24c31919825e13813a3941593173920d113d3001206ad928113e25e6ada13813a3802e00ff2df1201260eb24c0d23193173941206da5ee8805a03349457191c0aa66151b1916c12f12d38439213e1533a71686da5ee910708738a77503d100b4066928ae3238154cc2a34ce4ba6322d81b225e25a70872427829274a19629a382d2d25be5b45c01662d8d20a1f04fc2d2d24024c4984bcb8cb435f7aee6bbd4a7b596ffc7b0ddb89b644dacb,
0x2d57a386776121e201724324ebb1b15f15516b31041f5c39da883184b40fbb76a60e6102fc2fa3404cc60ed49248c336610d7b9981973042d337ffb97d2fa19225a0df16ae5ce485acc1db692ae2922b06182d7596f724012a3922956dae80f796c24ec3ea8b80a372071aeecdb0903597697b9205ffde915d52d7bf7f65c80a3e3b41b602ce09ae8903596f739ce3daa1a91181f2035b47c3846ba03d8ef2af8d841bbad378659b78f6654dcc4e56ab841052e11cac10c14485fba4c16ba9405f8648b90bd4278c15a66065cb4dfb97d2f2304696c1971982d37ee5f4bc8974295079922f82e16a662671922d36bdc7194e07ac116c5d9983b50cb20e014f66544e56ab8413c2930ae42ebe06485f899c975fb8cb6ad21217ee9305b1b697b8cd2d25477199811c26725d3190d90db16c12f12d38439213c1493a50cb14d0cb6b2ed2480feddf8d405da0db0e08f48ef2f6eb432240,
0x1acbb4bde764ab5f1ff53ee6e7240a92beefc6afec734021b47212b0b1e91de65c0adbd3bd65bdc0f792553b1b09b78ee3305f64f6338d3437ae6fed4468d76ab47c8660680c20c2da95c99c478ab5a5f462c97094c47868dacb7b9d134f71e7388c0fb8ea1bada3935d096f36303a763610ce36f3e5ff8f61bbac0aa589bce1064d071ccafb533303484982bed4cc4ce4ae69753d2fa31624cd4cd19841c28af89c8afb45d05a14987b84f97f9770ce0d1b6d2f750070a2be8547b8d197197784f13c1d05e82d46c1c91758b5a72e5c57da66065da9ea7b6925eb54a194294b375327226e70a52617416e13e5f85d8338d4f4af85d09d85b97e1498ce04f976353d70a1ee5261465e45e21d02bedb4809951c21395aaa58414c24a004b4c1c72b0441d261238cda0facbb4bdcc5bf72fa029efcf79bfbe60fefc666fcfb1d0217995697229ee7d4c7384f11f91c9e6c1,
0x5abefa6f3842248a41440c8c0b38ac9b7fdd1f3533303484987a4d65da5ee43bcf1e7447fc4a9ce34f306bfb9b9dd62ef508c0fa1d2bd329c365b7a47146a841443055be5f7aeee90dc4b486346252aa5618d699854771a653a469b51c65db8a6b2def85ec9ec0adb6b660acc5e6bfb9b9dd89221181fb166b7729c23ef1c03103702120962f0b4723ec47c3fa75abb161b714439138a24c24f40c6f98834cc2a31553312b9c50699a52705ae60015488d429c5349308ca0666065ce284704e0c64e50c5c3a0344b80b780bb916b6328002ee29a94492093835103d33032e5b26c6d7bb843821033166cddf692211ca2efe864cc2cc40eccdc84050b59641e620db4d7ec357f8c8d522b53330348498620d2fa3162be61ad7bb8338214330b6a8338513b2cb6da5efef8d54b16594a94009009fa161941e4fe27616e5061485e61d01ce2d5c61cc8b68afb596f76c2502206240,
0x75f06534de620dadb4d180c6b5960b86e7690505f596f762005d089855fa7b5b2cc02facb7b90dd7e7bcb04f19ad0c6966827d4709729c03ef215071109ada6eb300bafee6f988c481c9bcfe8eccdc57b75a32605c6612b9331fc3531a669494094a0098c9c9b0eb5cb78e5511c2e35cb7c0be9a419824c0cc6b2deeebbc926305b88662f71f80264836e1c281d16470c64e4d8772872a2b21d01a27241645bc05c17d7b9441463844016afb31739439569401382db61f70eb68b7c4e82c8e002c9b697b92f12d0ea1593843941463936de5ab8e3196071bf753bf275d289922e3a8e8b2387fa63219820020a702198d5da1985be5b4166198db4c2a4b43b83a83bce88bc85902cce54e4c330331a5f867c98cff5b79bfb571c632c0e33d23f275dc31d68828a00990c98abb533303484987f4dfdc819829672a32386327f22ae2941d47445be1b62aedb4bdce5ea90dd64e4f9,
0xbbde6c7c59bd058df182768ecc9bc2557e020ca1b8aa332e80a27cd7b93e13d38413d6da5ee4bc3b8b00e10ae04f9019a41081cd446617788c0525e0b30b03862dc13e4056da5ee4bc4b4e114d93e2fc405699f4452da23ab492afee91d011a661519975c69705f867d00c978b784cc4f84f4a504cdb697b92f38413c13e2fd2cd0b9403690410638610469f51685ea07b713b35deeef6838e2881ceb51f8023261c27e881b081260dc24f4026bdccc2a3580238c3b193953940d115930039213d3f46da5ee4bc3b84b4e10e004f8b34b01acb7bbee02ed747a477863597029ff35b3102ce8e9e457dee57de3843807f87e646245c9bbaa2121a3f4365dfd37ec580766e55c409c89b950017d65bdd97900a827b0497e64de17621bf62113703fa5efeaeb4868cb05410055771674048df9b5f9a6fcab723f3691911a72693cfe9a9199a248247126247a540568af4541ac28c043,
0x17681d176e26a8bdc0420b1970aa660b78b64fd171c45c016e057a6fd65bdc9f2f3634ec609da015d6ec0ecc9bc3b9008ae0e00b23b517ebb5428c4de82d01145dc6b0151b0212626425819c2c06b2deed7cfd84f9acb7bb8a6464f97729e4703905912ddb5f3523541131b95e6c7d2b04ed3afc5d1c0420b26f5477199425c2de13317c2b82b627f0b1647acb7b9c71be2cb5f3525e6c6c13b480802bafa54deebe8cca105ae35bc330a2d5c15b13f85889f3597697b92f13e3845ea8e0720b225bb6be6a46a8226372bc8ee38013c1da2b875f8b01082c66151dc6b349719197e19f2fd647acb7bddcdf0e3965af9a92f23b8c13b480802c0638020a75c9f3597697bc0138a13e12f0bf3755dca791c0e41a81644a410d7c44dc5e945fb596f737c38e596be6a4bcd8d82769010057599774add4ecce19d7d199410520b285547014dd5acb7bb841060be3533b5351256e09d7,
0x85a12307acb7be46d8591eb2dee8c08c54f7dd0205fb596f7c8faaffeccff9ad85f96682ffc4f46b2d029e655d8184e315f089a008f48ef1aeb4643e08ce37829c1dc8194f95b857b23d1dc1de56e226d6ee5701dc19cd65bddff19d6d039ad1aea83796be7ff597697ba393b236f7beffca998d2cc35d095f805fb596f7c8cff9ad96682ffc2fc6b2d029ebd55f0f48ef1aeb46c40fbf04f629e497f86e27e6faa6791eb2deefd48e8f36e44347e2a7f0e82c7b65ae183bdbadb805fb596f731adbacc35d57e3384f46b17ec8e3eb0137dea8e0b2256be6a43726a8226bcd8eed8276881ceb8084de6e232833032ebdade2d920b5c751b800af2dc19f19c253647acb7bcdeec4c2b2c594192f64f644c5a00794f20706e258bb6d3a0fb1a21ad1379c89ba9261238bb26fd32833032e238c3b192de3950d13756b2def79b1a76304ed00aeb7604de80459372,
0x32ed2f79de47df8d5fd965af8ff89556eb9b9e9ecab6123154fbc9eb96e28721766d84a88a42546419b5a3bef335432c8f596f7adbaf5e6c69d8c13b419815d6d408e0ec1d2a6f104094b7a36e24164fe26656c1dc20051805e0691c4a84612aae012a6ab640c1725448e604954d012e95b36a3330b8d2e18106c89313215b355b15c07705888013f96001748e23023c9557013fb4ca0cba8b4bc580d26651805d2388c08f2555bc4ba340266d328330b8d6f146347707689994601748e23c9552e9810be099b4ca0cc0cbaa3b8c9992e16f2225f900c4cdaca9cd32bacbf381cef15bb596f74626c2e586d9571448a4525cf544a8c8caeb2df41b78f48ef00a8c5acb7bd6da69aebaafa17903f2c369d8c13b47143a08b815d6b9bb6e2760e95d98db2f686082ce900baad24717c18911e25d32bbfb92625102facb05ea7def982fd91b067a477997c8f4ca07,
0x2782805c05f475674a9c9620c22d04e75c89c329b2805fe722d7b9390bd5aabe8ad0414e45b379a224f2507eee09a92892448537eda4b90cc8cc0cd3934cefdd2e86c8d11ad18016f0969ad35601c305f29b5fa6b4d17a1665f0580d69d6d1695b36d2db24b302260d5463597697ba8c13327f26f7bea55b10895f4d621c3759a0924eb95c286ef488c60cb30810eec27adb4dde11693fb69f737606de29e27a3581f7ab5a34522a00eb671881d1f80230680c5806ee306d8192618324c1836896aa8f88b49c11f802ada072c040cbf8c19249ad36030cc2e31556f1603597697bbb22767bf553ea68a45401edd825bbda702b86b2db6ffc1bab66b2ed2f71abfb2c90effd0542a762e6aa27470518d6593326f32a1bbff2be8449fda496da2632ba6325422266d6592a1de10dd69bc4a9acbb4bdef3634de4ec75bc01da06eefceecffc85778254d,
0x16316231864e8b70bc3a73000c90d13a90bc6e4c010d947dc30e70a00828073920675436e2242201e22385ac7716fbf74ae4cc1ae6958b9d5b275c01678cd16b7562a05af47f9c01c08cd0a017a18005286cb493094133273b6982e4f8d6ff944ee9753334fdc9312e94f3939c70ca09321401df3a23aa16314b14731a2bd0c864e8ff3811321052f52f20b34e744f5747cd5b420d9505fd19c9fe6886805eda9a637ee36ca74a02e43323346b47225a09cbff5fe3f1a6fdd339c30990828a51ffaf7b549c8e556820a2944ced48e49849e1a61a6d5c84a013cc9d7a8a535c51c107facb2e433233433057fc6b7fca6f2670fff73d24ba79a9dc30e70990a01fee88bd07785285894dad53ff6d21194814e2bd047af7b549c8e55e456820a79e9ce33729c0f71487dc10b90cc9ad08e055330334632d4ff74ba3441b21b67225a09c8d96b8614013c2ff2d06bdc9cad514856816e,
0x6e632afdc05e7ab272b559d12e95a078b2718420a54a5f415c178db4bdc5e2d527256818455c1ee1cfcf2aa29029c578178d1681465e45e21d0184d65da5effb90518fcfe7d4e9791d928785496852051879a32ee80207ba72fc0ec16315e586c44e34585e7e9993fe6edc4ed15732ad4db9a73fdccd1e6974ffd6e4434abea739bfdb99da0cd3f732a4ba79bff6d22f0ff2aa29029c5787febddc31c28a185a05b85d15717e04fac35d8178db4bded52725687f92d0ba29d3ff5eeff1cc7b95705a051a9b6125e83347fedaa415fbb0929d2f23cccd1bf14614a4b45f474e2ec1be2c62d58898a16a0611ffadbc8b53708dfedc4ecc11332c9a2cd10bd93313186da3eb41d28ff6adc09d68a009e1d28a68b08a916132742234d1f24c8184746981767266ea0847596f7332a2cb9393c966e0880e72ce543c7e008db86c9c30a00818789d508908816b1781dc5be34e5fe146744,
0xab5399ab25325c11e1286b283b074adbdab0da372291b600b8a2e5d99b890988901755a48e2f835223c4ba1e6d65bdd13108bea3ccb2738439d171eeba3220250a7bef43808e6ed01b4346e47c94b0d34e66ac499e78c93863851430b40ba2ae2ff09f586bb8325b45bff533a03564ac4ca23c296d65fa4c6dbdd29de29c37ab66e46e452adc05c52eef92246663a06e205d569278be0d4b274ba250da2ccc8cd13288935a75be9514b56441acb7bdca708700fbcad8d6da3c9a7bef43ad6ffab8d34e63cc6ac3cdadc8dc5375af46c9da1b987e655fba670f36bde6e869e78c93861953850e650c2d02e8498ab8bfc27d61aee0d96da5ef6a9391caad02f0604380308e40524560af0325a59c594574c3c309af71845e255c1d01ee798e62f1a9189245d9e7ebde8b2e4e4dfe8b0eba9ce66ac2f13708db89da1b98ca807564e56abad2b479effdb4bdfdf4346e4178768,
0x1697142ba011ab376d7acb7bd165c9c99385dd2f4328ff2e0099b8068712a2919916125325817b1260af15e19a3800b13156c88a34e43a5208d5a2919a3a825fb59142c425faad88b46644e05748651f8022c24a64b02f61b615e2bc33470016262ad91386d862bc990498578668e002c4c55b22c2d6045bc1dc2bcd6005f833470015e1dc5b215ed390714bb0136c2badb4846e9c4b44e0500a784e1afec5a17a81e84453d7654c7b1f508b713b03ee54dacb7b90ed6cb2ad85a053c555acb7bb6f37234db2d6c551acbb4bdeeead8d6cd92e46e44de3593d047c981f764707b145fd4a91b89f745a33274e25ac39536bdcaa0a98b31630a934a018017e29b2a0d4b44ba24229cd65bdcb7a34346b621cd6ad8b37ab235dca6b597695184de192efc6afeccc0734b3f521f463cdcbbfb7214b6b2deecd1763cd4f7dc942872f8304017683aa0dd16dc8924b91e6d,
0x2c4ffd1bf7efecb27ada3cb9ea7790b57c82b1c2e4ed11d007567809d576d34024bf5131088bf8df596f721dad9655b1f7858b596f74086baa7a3923f6adf7964f588782e8dff93a98bacb7b92a36127f1e91de35d0144e9d852c53553ef2a83593d155365379d98a9964c6fbd3db8a87fa809ec1b65d98f596f7760319ec5d9041611b6298297008b1316371fea1d5104a9d08a57bada1329c0af18f4b93933305b215ed65bdfea548dc484c45071c03438951492f8ff2e008c60ba4724f40e551b849431eb2def45f265c8af98d8e4e0d75fb9a71ad15e0af19a3800b13156c8c7b6957fa54bc172c248e6689546a92894068897eda68be4cb912f3343321a9384aa69dfba5215015e1a23862c025fa96c9846884e1a4505844e1773908ff2e06cdc49891c93d2a8dc24a1146dd9041b602e91c4792a91824a25115e326585bb5c7f97031a624c270d,
0x11d2aa589aeb21a6f1616b2dee7fc4ad3ee6d387c4ec1d5ad95031c06e8357e4f43c90dfca9b596f76d81456540ecd216e4470bc9ec37cb12a763059718e9a98820d18a59568be0d228b48e23c2302a41ee26c70a2a0d5e07ca2a4db4e16feb93a447c29634629a25eb554314a3f8541af7b7b840fe14d68cc2ad14b6b2ed2f73d4fc0fc9891ac9a75b05bbb22d2293bc12a16eb1f298d11477e357f65c90dd6cec8acb202ef5524a9cd1dc367e886d77d73cc4ea7fe254d65bdd5b92f0ce5ccb0b3d06b85912bef3eea49535ee9d8ef4ef843c291436f11dd80b7d595549ef08441004e003b8a68f0c5beb2dee634d7cfecb2451acbb4e4689f4a64c6adc979ea6585d4a1277efec830b3973d63d75967a4779974bf597694bc8a1ffa37efc6afedcb39a590d9eb68f2e7aa1f1ebacb21c3759cbbfb1c21e930737228d65da5eefb0c5,
0xcb0e325b26117e0cb6b2dee053dbff19530553b576ee10dcc4144f0a4c2a84d4b8471daf77d07ee4726de3bbff1ed531cc04ca80fbd6d547b843b510575d0b89caef075c235ad65da5eedc833b29f727623f3b03bb3bc615de8b13492db759ed78f596f719d32e725467d6596216331c06eaff8cbf34e42a43c77b5f967698b36ca975cea8ce8e833eb2cf58f68c334ed65bdc67779da62cdb2a59890661c85ae29e7712b3c56f828009a15519f597e7cb9eb1636b2deed85e26d952588439eb35f68cc3f4a24f68ea1d815fa792821e35f968e8dc9556ca761626b2dee49e4dae0b19f702d0e9d9c72f6fa9542193b372ce90940820c10be28bf3d2308f08c12e0d58a907b89b1c289436feb93a42503042f8a2d248bdb6425356ab862947f393db4d544f2146c29a8b92f5aa50ca8858dacb7b9537a512584c701bc9eafa1521e3bdafcb4ec,
0x6ad1a89caeeff1a62449cc5e05e3596f7219612248afdcd3c4aa3023923136f09782777fe6ba54cf7791cd3b0ca806d5394e11c2082984bae85c4e577608838d33057ef07d65bdce3ab56ba029e616126f21135f22609d3b3ea7b41b66e40254f468b4fbd3ccaa87b55c209e15709a87effa2d1f353278d7bf4bab4e845246e45abba3e6a65f060945a4624a5866a435c6556a9353842f613c22d6fee4884e08f9a7ab8a6d63fe97240f2363343304c029c34445ad22056c42493eee88c805acb7ba1a36f16da6fbd3d531ce8732ab55c2082984b568d5777ff9e34d399ed692e576203ccd75b2a755acb7b9c713326f35f224e3b596f721de53b0b09124569e2551822fc135a0db541c70cb2a690485bb9c76edfa5eba0a2181d538a008cb0cb6be58f02751a99a451691c93cb490105e035035c62476465579b549a94a17b09e0eab7f72444c24b62fc3a8d19a,
0x35309670c60c90bf05997a06535f27b438ce186544144c8500939b71576a633093ea4e32893ebdc65900aee751a997c1a419824624a19c0d71891955aa4d4e10bbcbd828c32dae283345b145dc6ff4974805acb7b817b27b6b0608e6a99931955aae1041440c7a07b472a1729e6e5008044d4a4d4da0d6a65f069066054893c6487a1bfb92217d2612f519220d68e320d0cd2ce2610b318c19217e2f42016be5e91fc0910f6b4d680f9b8f11e81d46a65f03306906604d4a4cb8c28c7a1a4e4f95c23d0d17838ef196126f3356145e3512456a438ed65bde045e1d9892754db759e854a1135f2249e1ae84e9d8d954da75b56c6de45246467cbb9ac4a8f446a1d17af71f3b04ac045e3597697b9332be9acf28f24f1888d7b8aa6909eaa8109cd5f93c6b2def7ff79ce1d513c29e0ecc8d7c7acfb08902a7626f21a36f2117d4c4b74f6ba220a1df754c7332ab54e570820a612,
0xe11093b51483953791180f47c6b41e2d4c7e6084d4b98c7d1966d5d289fa864b09093532f8a2ca512792386b8d61798b037f72442707884c2232c9cd1176979059865b5ee8c031cc2ffc0554d3d2b6253ec18ed3ea18eaa89cfb0653596fd8c58c36ae140ae187a4a0c40c7b16870618ed65bddd6434de4491518382810d75794ec3ea49ee5760f7d49edb8927d7bc09f63b31dcc9affef48a76aebb241e820a2864f9baa6d5c32ca749cb00638ca8e5194b549ab537082f834833020a5de48e60a1ae49f5ee31c728ca5aba9b841981891053050c76fee488328329ae185004144c831da99981893050c76da7f724460a4c2a2ee3a8cbf12a1768cd8ce29b5fe1ce5fc25e18e28e29229062618edb48e31577ee328984e186546306485f85004144c8c14bd0bc9458b025419b19c2ff0e72fe12f0c7147149148313160696039d0c40c70c76bdce5b55c20a008288186506537531982ae,
0xfbb4d5363c5db275ee89aaa76365537947fa2345686760c7d65da5eef197779256c2666ba7feb2dee754ecd7fc9a7915029ae1379f7698149995344c4223b293ef6ed4399955aae10c5841427d5a7650ed08c79bfcd1a9fe34c6ad398d964ef6ac746a3e01e218247cd4cc10be28b1f9352a52e30a331f54e72a2c0cb1356a66085f145ae30c16be49c9fee0834c72fee48939af276bac746a63eb2dee31c3289d8894de266c2b5d56a764dbc8988445bbdcddfd08819cba554f57928a48dcc770c32a20a280182ed499088b533522f8330294c9dfdc91130b273583445da5e6294a6c73a8b5fe4a8b0c88b6d24bddaf6ba8f9a99a917c19824a0c1693276ba997c5166a4529daeda7f72444c25be5b4c9cd60d107387d17685129b5d6b0fb528e292290626ed75cf9ce8608889c73b5d7bdaae10414c728063ee4be7274b01b574a27ea390c96131eb7,
0xcb7bdffdeb93a039a2ba7144b86c047e4ad3d1f91c9b7b86051ccf48f6c7ebdd12fb09bc9d88fd85a7a1a20550df71cc7fa3f83bacea9d8bdec7c1f596f7a4acbb112a432c2a79c723040f05d99af2ffefbcb4d1ce27645d27839ad41f54e1b6a82ba3908087c9981d42ad24faf7449610fdb6755ef63fc702d4073c274ec6caa75b69b3e36f5da9e3e7203fd59a0b1e71102c7eb2def494de59266c2b5d21133509e053b1d9affef44c39cfa8fdb7a9efbd0e39808ff436a7dad9b9f28f9a9d165f091c9292a8ff6f5384a49adb9293acbb4bdc6a2f1415949f258fb96a7deecc3f67f6a45a7abd379022ef857dd959931b828793acb7bb443b00153d0f484a7b6e0ed75123f1feb2deedb24b261ee3b016e9ed70c7eb2deeecc9bccf266c2b5d3b009e9f438ff5ef0393efa976668a24b6d8ec34f40a,
0xf3e89eaa7d819db193365f596f7bb2c6cbf9c329799565ae216fed4f26642241e4247fe6dd486d112e538475c4727581bbf544a8fcecc9c89b9552ae7eee093e30d5deb2deed8507f4ecfab76db759253daef597697bf6a80cd7c82030443817ffbf1ab335e53b066a9f655f6de640e5dd9c85dedffde9148dc77182d65da5eefb88c153ef18218ebb37a372640014627fe3ea9bc73ff2bf27bc674ad74904773ca732763bdffd65da5eec7aa6f1cffcf18a148235895399de9d8796ba57d09af6840c18f80a5631dacbb4bdcda1939b0aeddec7a762a67d4f1c904f18305b697bacd05fd9f71182a7dec7aa6ffcc2ec0438178e64e78c77a412761f576bbb7ada0731facbb4bdf260fdfbfb2cb1edb75927c67acd7d0293b5009d3b1b2a9d6da6cf8dbd77cb39083edffde86089c5b49f58f7666e44bf2ce418fd,
0x65da5eed85e7bcd8d3b0ed13784efb0f00eec02cfe2a043bf3bc2be26b5cdb3dff2d0e3cfad96a09bb551bc45d1e81cd9dbffbce710e14ed9d65da4f5bcfdf8d66affb644f557d8470e5fbd727345741bf3eb2ed2f74d277a6cc55359e51e49e310e90a2a4b67341b18e5cbbc23a3bb6ae874e012b67596f756c47e408a78c76b2dee6325412638bd96d1e780ca803cb7d86dea1e9effea6f18a0931c16d1eca8d7e5b724d7597697b93326f79d3b0ed1e01f61dd9df9de15f15379479278c9a9ce549ad1190a2f7e7d53c7c37b5a145ee6bb691cb662a9accc8f2952f2488cf19e7d7f6cbb1d8385ab7196a508ae53847fe81f9cdc328fd4f40a7dd5b13518facb7ba6f31e6a9d87681967b1f597697bf9ea7dec7679da3662a88ca9bc63ca3c931f5ee1938868a4ec638e58faf7b94e1204329d8396ca222a6ff794,
0x954f0073e2cabbb5f15daa009c01c3880255d7bbb31955fed576a708eb9053221caa34a402a9b5ea6f715da9380f6ec0a18027006ee1dc222db4f655f42b6f3b020a3bc75ddfba57807828027001dc4fa7861b2db4bdd5378eeca15e3120aa7e670832dacb7bc558b1fb0fa86598508a9eafa042a645115d65da5eeffc7b6e054ea4a1985ae56ec50020681d1194e179278c4441c9da27e0f60cb6b853b35aa329acb7bbc43c513335f2767ae2b0554c8a3ce810456c895b82a4e126ff318e8ae9f634440b676d2f289bcf243978c444446a9f3eb2ed2f744b1d67ce6585ab71eb025b3df8d50618e2a51e7347807401b016bbec23a1da50e7f4fb5ab12c169effa701fc496048ed415b8ec8009b15818fae1c9f8eca094523bd20a1e270e5142827ff551151882a6bacb60d8faa51ecc8744738781021b017d83b47da1cfcdd98e82fed9d,
0x4003221491581353982e916e19830c2661901356a8013a0b3217147135160692b1217ee97c521ab7cba464066099851daf7768212daf8aed4e1c5110057f70838813c206a6e5523e43a64475274bb9352900e10a52f92fa2f80e54aba5e04a46aa591356a800f413a0b327c11511a3e924f2e71854aba4344844acb58350694954455ab7c6aa5026119710d6da48287c0b494a097884b6d2ec0a16f9934aa335c576a8fdfe008e79c026e3b83e8d545a49f4480f0cf04efcef0384638b68424421fb92b12139810d1153150cd6d25d9a6f7ff7b573b575d9219110509a88f94e51c5a4334335b698549794794687a08fb6d2334b80ef17777e7827864fc26451a23eb55935be19ad324b8d280a3b69b13c23e23ed1b664f5364f7f7312d4c9ab5720cb8cc13092a08f8ce16b08fb6d37319af7c65228ab87096d07a3453f384a00991e49469e32d54c25be32423e3181b65ae1601445ac5d633819ad,
0x810581da9400124ec83c09da6c5185a16b9491481448bd0a36362f4db49034aaf18f24f29c3a22f5002862da292cbdce255d95511255d7f024430ad19a3142524c09575967682f44fc50d2a9c55fcab8910c588c8c3812614ed48f36e27614e5fe5fc1ce14ed31627e41e27614e5961c9902822ff0b702a5b45a98768ae0a728f13922216e19b19c2d60a76a5525418a16e699b34ab5c4d5b69a09034aa5b43929244478c792794e17eed11793565e55ce704892aebddc61cc8b68b6b6feea6d0890384b6c61c4a44709344d5adabb326e5fdfb9da8ab81248883cb2c2b829ca3c4e43348884a46289812aea552d819b0cd6da5bb14034785e49e3111072a1429c2f4a24e1c51824e985eb596f76c28ad06f27689d8eec033ea19631a4083ec3bd7e81c4448c03643347b2c095484aa4e12e59bfccc989aa2ba399e0714b036d2f7daca438aed4e1d7f2883687081e22062c025a23e
]

private def stream0_1 : List Nat := [
0xe1c2f861c6a9782542481980ec6a602e919818769190cc2572660d00d06bdca389f8a189d8b49c20732c0e2a3c830da00f4fabf89f0f415728f18b1901cab74bb86705e9b696ec500d11e8e14fc79278c42eebb093875fc4f05f0830599d98b00a416f8a38d528edb4bddaa08488889788f8771c219100fbd7ae8f22a65480217cbfb6f3b31ed0e89d2eeea520614be86a97840d2c88e088b5c01c38f6455a45464c444a90de0418445b692f46de3db76280688f470a7e3c93c621775d8493eaff4d8b33b31151156da4165e86e47388ff793d1112073b3715daa0094213e9e187a1e09b19dfa06ef10930a4bc2f4d53c7d9100feba3dda8bd346c8cbaf7598aab742ccac193e6c508aa5ff8e12e54eef9cde048a063b6e8147d86147d55fb0b2440a70f64aa46846499833115db4caad597f04bc63c93ca70e88bd400a1947a0f2da292cbdce255d4442dc3363385ac2f45b03144c026a,
0x88804bd36f5bdaea4cadbc8e4d3c7387be18e6581c54e07ee28e23e1dc25e70820c70e27617416e354b52fe564d4062907a8f28d0f445750e3e64d8d40a38f96fd0a0d532432e24448e35752a1290d00c934cd88f0ce0bc17b97e8c58d012e0d5d72872c2d42d4db498e0f42812801061434464d8a3cd8c51d078d35fcc81a81240c508f0a48ac9d00a3b53f13e8830c736d2f730a2ae43828e31632027628670817420c16e4fa13e1e851e6c683e12478670bfcbf8728e835018a14915839c30c30e0c81476bddc61cb8b58c535771240e584e9bc35423e2ec797a6b2ed2f72543b454c05e3bb2afabe195e31b79051de0efb591175ddf9aa23ef00f051739c21227a1dc1da550222da90d9ce6d7a6f0d508f8ba569006b222d7864fc4fa13c20c28c510654264212db4bdcfa865b6f5b32b6488aa5220e10e73e7371a030a6de3d97a12f11f38432201fd7478ec21c1605fdd76b290212,
0x1acbb4bdde2156c70ec87690ba3de5b09379358dd8f5bc472f2835a55e4aa5e310b0b67809767cdbd6d3693811c22e25a1ccbacb7bb5f12b79a79da305d800b13d65da5ee7ac5532e765ee9a0220335c2c565fd8c685f9171182a43645d99c25caeb8901f38189bc625e778754053b2766442bdbbd3709f13b9e41fe39507dc43462bacbb4bdf2eaf8ec89a919899eef686913d65da5ef7677915f4ecfaa65efc6afecb24ab5f2080c15e40f029d873c3354fb2afb6f31c20906e3e705d743e8aeb2deefb88c197a960db08caec4c341ecb1ea9997597697bde53b0ed066eeca9bc7765e31d81208f27d4810b244465d65da5eec78af7e357f659255afa9f79039da27600b3ccadbdcb390479b65486ce6a2baf73df669554ea416d34d41176bae473438e2997597697be5e2a4abb153ef2076a44603b44ec6c2817761d8,
0x27359384f9cdd108d13596f7dac9567a44243410a3fe77b3f43846080ce7a7b7fe4d42f4d7ba6565fd8c6b2e3ecffd0557d0895b93b0658f2445af74ee54d5b87db597697b96312ad7c43bca761e416a9bff3c72beaf8f1882833f4fafdfa3c233549dce6836dbd2bbc02703bf5edde182eec99d482a9dad201b79272b96174f6d235f9a410cfacbb4c573652ab366376efc6a33f1cdc17265e9a67d2892ffc658c584864ecc9bcdc87ac97c2f2cb6cd897d65da5efef9b81da39d0a98e2867ac5b43ce5a3a55757439fd53c4be2ec0cf07f06d861f2a4443b0a456f2feb6de43ece1ca5c4d8294ac45febdc7f07c94a9588e3222d7b94d2a75b1d8d28628870ee57597697bbb212ad7d47a7b9dd800be360a193bfa7acb42a3b477b9f596f789a67d28932b1e3b042cc55fa7a6b50ed3aaa3819764a7bec995b658c9bc65,
0x3d8a6dd3d3ea37a8164cb94d6af752dc06b5b693b235abdb163f630b701434af52dd8328a7493d148007de31e40deb6d24377bc73c6241549c27ce6e8846b5acbb4bddd889521bc73c674d3b1de869b5a411a44a9cdd3d3cf4fa7b5513a344e7acb7b9f912c4fe53ee77685bfb2c9411630153b0d120a62a9d6da64703ee5cd12738581d08a17af72c44ec829a26b2dee7b02f64a09ae0b1166160760d07aa436709f356c47e4d434ce7b697baa69d8ad8ef4ef0589acb7b9eb1632765e4a0b596f7e3e2cfc0db2bfadedea51e9a73977f6d4b1088b597697b92a1f91114a6b19cfbf1abfb22b33b2cd4a3c952c66be39a39010d8ef2eb0ddfcfd10d807ae7dcc105816f699f2a9c12b91d5f6f228c7d1531c00a08a3d65bdc678c6b2e8c1532b97a1a22160aaffcd051088e13aeadcb24ace6214e09cf5ee9dc9a8add79,
0x900d2a4d511d9a23bfade3b51021fd6a9d2d94467f1a609458e5260d58d31258f81c295214e8d785817fa87d2862761ce3e0d7ba9d2db14341eaac7bdaf773cb2bb6b1c560e7e982516b5892c4ec7b5abf8bfc39c39da66c4d4b5898c4ec7a1b2b9bd24024dd9afeed48f2043de5483822863043545ae19a4aa1b01aa1685ec1aad4c04a826a382d2e424430249837ad5b65b2354370db4bc726e3c624d200d6b596f7255afb6b1090d0d3af7b4e034eb2ed2f7e9e6ca55658cd7c4af8cdd9b0887df8d7c59d8db0888dc172864efebb040b7b760afcd2a9bc73c62331dd383828f4535caf4f597697b92a35d1e925ed8405e9f7e357f659255af886eb35a3ee4ec77667bbdde99990d1de3ded739a2ba0df4f6d20b3c8fb68de39e311991e0ef527341b4346debdcae9c06b5acb7b98d0fb68fa741593d8249ad1f727633fea764ef7ec617de576e0616206,
0xa50ac84d129eb2ed2f76ba2543d24be535881687df8d5fd99d9141651e4ab5f1c81ddd7cbbf9fa21a33300bbcb702999a75ee33d5251a3018d1d54ae6959b94e12066ff33b244277d0cb69dc4f8c2c9c489880428046446834c99945d0f62318a1407f845c1a414871226e1604a84c0694bb16b85034a88b395e069354e9c409d8b39c485236d2214e0140d107de41e312a06aac32ec5345ac160140d7ba9d1ef2d914313f1ae1a82ab0d20a41762571f00e72630a00df2ee0a06ad613b24b2630d21292d71c51025fdda8693597697b9825171959f5e6d261fd8fc8d525345c7f87362ca73cb315e0fb95d8ac0a89278957e18a18ad109a61ed2d638729d0b01aa6b2ed2f715c38c7b0fb8d6a233fa3f810e8a2e03ef20f189009354454027688f6d343a2e447a20fbc83c624024d5115009da23d53a3de88c9d8d514fa23d10d0f43e9bd2016da4fe3441f79078c4c04a8,
0x55c1fc666384bf809c80e6418e920447655a7c9220f93e74c128b2f848c23c2304b82a4356204db4fcc9686a90087c9d75334c3565f81fcd4a84c046a33a1f2db4bdc7a155a1514614a83c7cbe64b4354804be06b0bf161a542ec3a8f223b3406ae0fd38466601bf8e6e961247626c1f2db492d7cc6a90097c0d617e0d32c34ae69768b2f8f3c6ab743a23d00fa9b2c442a644dc4ec2c08d4a91ab58e9c233300dfc733a07490629a2c76d3f337a10eadd28d49b8f18f2021db4a9a2703c809e536f18214a846a4c033a10e982516b9493069821d65bdd4f0fb94e8828a187334ba48b3f44e021c57458a2b8d0eda5eee20e4052469d7790dd6584868764828588e9590193f6b378479ec3b57d6fece0efdcdaaca4ddba7acbb4bdfa669cdaaca4952c66bef19bb68443df8d59d9b522294d040da91eabf5c9f82193bfaec13c6bdf89b672b6f1fc1f2,
0x2a5dd8ef1dedbc8444f46b1e493cf611e079bc008f26bdd53adb3b22823f567b0d205b8023b017c55e5341dc1e4d1e81e4ffc5f36d2f7fa8e59b804ec8b707beed354c8bf79c43711b43a5b987f0979c20829c38a305f08707a09d15491e21583f6d2ab10ab4023c5dcde8a417d0d80ce92892c88e08735ee2bcee8a6ca684154d8be0f114614429d2992a90b30fa13a0fe0a539e2a91b11c2dc2555863f9ae79a658691ce7eae72e81b039fb697b9ce116a720425e8555595487a08bd03da011e11fab7569022f6d22bca6c414a74dd9a23e80fbc83c62356ad4d04f29b5321fc1f22e43023085ca204d304a2d731728d307f347a07c14e857b6d2f76de589ce1b97bcd64f48f76668074bb54013800ee0fa1003772a129a3c32a43c2095df1de15b06a91615315e37a1a65b223283f54f1f680e9756b1db4bdea5990e736b6de518434fab4df72daa6b125e70883d54851a1514a,
0x2df0c8326bd45294d8a2199516bacd2d8698c289a37c6b0370bacb5961b4ba66993a500c869a97efa98b06f4aa6900507eda5ee3d0cf92f0ee2ab42ad01ab69070080267f6d2f0ccfaca9e3c241fab74a373403b326f1325fddf1fd15399c9de04f85790096d3f7352d4d9fdb4abf19e3ac9d974aa790057f6ee67076677c7f41f07784025b4fdc9092628b4cc5b24ae36085c528cea0f2b82b621071e5862b483f5cf1ce1c586420fdb4ab611056e009de1149de9df356f08e003b8f0ca695bd7ba232a6ff794146db4bdea6e5654e11130eca6ff3fa96d1f95b1f754d00a0ffd8ef12f3842a90a342a294ab8354d00d28f96acfd1a408289d1c3843acb7babffb6f9f76854db46b507c8104239a993a4580519553f7b697b8f40f6684979c2155851a1514a6946a9a017c07cb566744a4ed495d7f7fc35e4b283f5eecd4f983d991271e469aa7279ec23cde0da005f3acb,
0x52b328f0d017777c6a98097c17e8703d7a6c04a4674964efeb2ed2f782986efe2ff22bdeb5365344bdd90828818788a229ba3a9d2ae36f13a0b339fab236f5eeac8d0b893092a895b57bab2562424aa5ac1a8d5eadf2611b06af6d2f767df769bb42a7078b012f3841050c82ac42a8f17ab405df568ece1c518cfeda5ee2bca6c414a74dd9a20fbc83c623c1322a90ca3a5b99c38a205836d2f783c778979c2082864156058215bd60fdb4bdc7a38eaa50aa3c5ead0177d5a3b38713a0c86da7eb27b3d5621568003d1e356dcd5776621c160d204f7bb31b43a47f11eed507eb3edbccfe9d81ec16c5136d2f7fa8e4ec8b75b54d9ff793d1ad9c1d99d3d2c013800ee0fa10041ea1cf0cfe8f08ef8ef0804354b64cfeda5eecf9c20a212f0ee2a942ad01abe95c020099fd7babeb183f3677ca6ce9d59611403b326f2373402292265fdfd09919c954882ad5194160,
0xeb0ef1c177e78087eb2dee8114f77a3036f3ff43c3787ebbf415903cda0d77f1827dc8b9f61ddab9a8a6eefd3783720dbbfacb7b9edff95319ede1ed7cd486e46f01ba9472488e18e6581c54e032677c0f36823ebf98e0f40f53632802811430b413609f0ba28f1571ca62c64039d0933887ed061e079f611f70dda0b018587b08193f21fb697b9470ee12f11f3841060fd1150b41aa2e97f2d46a02b23146fd4694787a1dfdd3bb93e7596f76babd4950f48059e057cb471b63ee8f6de390e580ed49cd33006fea396de6667defeb91cd1d9d2f9d65bdfcbb947a68cbfe6d56538be3f8d9d8db0fc242dad4d95a7317a58c97e6fd7acbb4bdfa67e47a49792a12fca2702a763611f73bb33dde844f9a0ac884513ea393b22db3eec0cd86ccfbb4efeed0a9bb33333a5383d62c10044bce1ce10414cfeda5efeb25e1de70820a19070e558a6e15,
0x6863bd7faf754d660175fdcd85b79d81df81a0ac81ea7359b736a911ab8bb433515fc968297bebb6457fa4b3384b0490a8c97b77f9b2332d5ef57a495396d75321272a325e8e602a99061ee8a812801455e75eff554c66397d80cbbeb3f5d57fb2844828eb3a63acbdfd74660b40aa7bbd1c9b784a7b6d8e639d65da4ed1dda8b0f3bccdaafa7c7efc6a1bb1c0e64f13d57d28788e17f87eb2dee7fc4a8cc174fe4dd810639d65da61fd3e3f7e1bb1c2bf0fd65da5ef0f7f6efc6ab2c706d862afd4aa61b8cc16814d414f6b8c12e4e422e8707cce9052c3944a6f3ca715e48f59e30b68510fd65da5eed7d79e2f5d378734284e83dbc63082213b03c919f1a01960db06c91385310730c620a5a92f12e39738416b1453922e909e39dd15b450228a82ee5e1e27aabec7a5df3ec5987eda5ef0f31a54d5f57c,
0x16f596f78296d56ec0c79b322d3cc55f4d64de255ae01649aaa3824e63acb7b9edb605ecb5c2a74f19bb30e63051782eb2defa30df2cdd0e4172af8a98cc168114fb98c145cf98a58708d19d83a541c2327483182d55129cc5845b3d62deb2ed2f76be2c275f5d3a1840cf8d006d8bf12593106f0cd8b54a878c792e18292f12e39738416b1453922e907705d65bddf61af89575d3d1c9b784a7bec8e6a98cf47acb7bf4fead747a40b139e40aa9e8eca21a2bbeb2079b31ad4f02fb86dc7985844f8c58fbd9dda2ef7b64afae9437cd51192880af6c2cfbeb2ed2f74346debdecc8b4f7682c22558598b0808978a1951043ad377e82b26d17f668440bb8cf65d4346debdecc737683aaa969eb2feb45cbb040b5fa27d25849bc844ca93c54fd7596f7afd5f57cd1a1120a5ed90aa7e6fb8584798454086de48877e2f41596c8,
0x3973a31643efb697bddd6bbfa9615738412412618b68cbe87e1c294989c8e585d4007689697e17597f0cc07286c17217a04f043af728627e7081685fc5265fe1d015c2d4c5347af7fab850f75aaa4ce103f1f5d7b94313f3840b42932ff0f77d7597693b4776adfb28557dde18e18f3bf55b7f2ef1cefcf18f008922a84d65a1c7ac98eb2ed2f70dd5367f1dbe33059b32c9bb77e356a0390bfd6facbb4bdd2e7fade1ff5efc6a6d807d4ac98e8ecaebcab760d9d3f93255ae0935549d1c21facb7b82c4e796be255000f929ef11c16de7602c20dcde05569339e182b2eb2deedb02e15ae1827a54fe3aad9e347e9199ff68f7934dee0e8f596634536a60d957205d1aaccaec0c784557cb088731d65bdfd233899ff40d974b627aaa3868f596f77f66be25626add4f816de3fe0df2c1773390e951c3ae8284b24a24c55a,
0x8a8946063e2e39bb45489e708b2216c010efcd6bbfa961571d212411912618b17d37c4fd7acb161c06be27eda5efa352c70a7082721f850052625a85d7e17f0750728b5d7f597697bdfd4b35ff7fe737d7cfd67f93ca4003a2e9b4f26f1f90e7f5708442d19159607e1c291814985707f8e585c5536ea004b4bf0bf8660394b905a89e39716a16f6bf6d3df8d43b36c390a9559d209f6dff96dc81deda5ee71dd367a3786fedd8fa9e3e2ef1839b643c975f853a0c984227b515fdd5b9105921200af24b25e1da1dc24c7081f828a52670af28ae0f73971b516f16b39439a39607653042043c27c67067c94cb895188758186f86e93184fb7e6b59b55fcab8920930c5bea27eda5ee213a0bfbab7220b2424015e4964bc3b43b90a9263841450fc3857954985705521772edc96416f2d13960aee983ac390c0821d33833e34a5d4dceb032620dd3a74ac8ac1cd3cbaf7,
0x3aa78c75abbc73c92a643bca02c664544f0b5023824234d372230193096e70057985c964982a869066068033093c91c631c19781522181361892e0795f20978771bf70072e2c82de2d6628abeda5eed9179eb92f0ee20b38412ca287e0933ca2a866039093c91c630670bf8e982e443ce5ce585bd79d420414bdc2fa99895c6306709882a9b691a89fd3cb9b61bc2c9b31f537d9f9da052bd23319683f452a0faaa24b0937995f79ad1d052b465a0f83f5ee0b63f6ed5d7f6aa83cd6dc8dbceba7a7a41fb697de3aa3806e44de42a0e0d03abc6401114bef24c2385c2279031a624c83f6a333013c4c64cc24813cdb4bddea2f6828f4ceb4868afd54d65a053ca99d71d53c602f6ec7a6f3c93570d011786ff004c2294d55031a624c14ad32ea8e8b13c4c64cc24814ad2522fc632726c3e8b952db0d11322f409e6cdfe688427ebdc0bd93db6f0aa98cc1627c9bdd3,
0x3cc22bc92a6c28c0911c3b71a06aebfbac0141eecd031a624c83f6d265c660471196327266eac3e8a810b73952da0e80d725741fb69fabc6666df76066a38ed99617d75eef1cf24a9bca11512d508c11763febaf73db6c0bd954c660b4de22a251818f8bbb42d639d4fce6f7f52c4722ae3a432624824c3162fa6ffd4e335eb2c58701afebf59662279da3bb08564067d427cdf760b9767ef6aa13ed6586e85bbbef59fde336aa13edb4bdc4acf6fbb01d11c76cfdef00d54efd17e1bbc22a2158f54c43acbb4e661bbc63c7097596f7ec9ec373c054dbe3331593eab95da2a4c74e38e8937aa78acdc63b693110c1f57efc0f5912fa52633d9a081fe37eafacb7b9b609f54f8dd6ab6be3a013d56fe8e025d7bf4f2f575903cfa8e12a7de6b7686de434d99169f7b4742c24f4aad5f597697b9bb1bc37ea78f3a0,
0x166f53843eaf79adda20f3886de474434019169f55bd9da16127a18eb2ed2f7a93843a059bf9d137f8f78c7578e79254c3721de5384660b3aa44915a692111c1a81b911822f73326802bcc2e4b24c15434833034019849e48e318e0cbc0a910c09b0c4bcaf90b81996fc979c01cb8b20b78b598a1d76d2f73d98f65b6a98cc17494de5944915d88e39181bec7ede2ed44ed039dfea51c1b938f0dc013c62423c95e78437b697b8d72e27daf13feab27d4ed1078a53b05cac9845a7fbef69bc5848c8d54494f442201a6c1ee5559591d2ee6b27a2d04ae00a3e2cd032462fe2704a499c93b69154cc2e359a5bc25a166d14a6f8a56da7d2334821f678c78e83f6d2f783e2bef7a24646aa14a16637c22bc63c73c92a6f28295b697bb6f1681ade32ee95bc73c920e3ac012a6f280b63f6e2c1031a624c166d32832e7e8160db4bdce00ea9f79379e310a88489,
0x33f06cc69da36ed5d7fab9adb91b790d1d74fbda7a55f4ea9b913794e4561488abd5f597697bb5b59de39e3037b697bf561776657db554e07b73307d232e6aeabc013c609e3c970d5f59193012a0bc2afacbb49bc1da06eb2eec0342abeef06d17741442275877ebffbfaef00ed48922edd22120a2ff3d7bf64f6a98cc17575936603dbe37815b69bc8922a306df5f7688bf0d2211c8d7afed4fce6edc88e4910fdd7f52ce19573b53160e649062daf9266bfbd7d7d0bb5fd65da5ee6ec6f0dfa9f9cdcf28373aa2c202b722248afdd7f52c67a4882ae708dbc5c920c587e1da873526eb92621768dc285709c94009697f0740b572472e2d6abeb2ed2f7ab94925d7bf7f639059e5b5c36dbc885b322a3a3c0555af8b0ac6768efceecef0ebaf7ec9ef96a98cd1d03baaf0db6d80781c50deb2f2e1b7531fa9da3bb085d7596f7,
0xa7a9f79aded9b790d1ee1eea9fb322a3a1613de26c70db82f6a7d65bddf726e7549bd173cc22b4336f30a3029c937fd1b510fc1036dceead4d6c1bb555f52c71414bda9f5eee18e116ae8f5ee3f051440ce14ad56ade76d2f71de25e56a7081f8faebd92ad211a80ef6325a0a42fd76c824e9bc549d547d13e94de8feb2deed7ccf47fcfb89bc635b79b915a8a2edbd7f8fa3835024258c968290bf5db223fa4944982a963d65da5ee7695bbbb3c72be8577878c41442275877eebbc03c12248aa11b2212db92f3493842c8ef0fc3412b51dcc7596f7ec9eeb754c0adb1982d3791245460dbb515fd1c1a81b93871f768420484a925b6a498494d7c2a8d7d36637659abeb2ced2b7adf6d235cbebe279bc1b62c9b337fe757f4ecdf71b78d7f3dabd55129bc755ef35a3a55f6af17e1cdfde6b474abe9d524426f1166faf7,
0xdb1afaa7df3c82cf90ffb83c736a5ca253d33d53d63d71ac979c22963f0dfdb4bdf934f229a498cf663044bc50c8d8865c33bf5d228a21453e8548e3566f7f6d2f7f7e8eebc720fec79058777f5940049ecd129be820f4c7f7aa678e0bd63d71ac979c22963f0dfd7b06e835eb2dee76877813e386e7fc831982f938ceb2ed2f78cf4dae8ef0f22731ae7c7dab75389f52fb8754584c404f8d7d4f5962c4f464a286bdaa230b0e64055beda5ee904d50f18f1cf204307dfb187445f4f4f47f8710cbd4fa83c2a6f3ee41f535be917828c1cfeb2ed2f7753fbda7cd4fdf9ac0f59a2b1e3b02bfb322aa75b82cb09af887aaa385fd7272029f1e8bacb7bf3eab6f9c872efedbdb30ed1d387556be4007582ced1a828b45d7bf664aa9d6e336da6f0764539055b3c3536dcd7b97abf4dbed7318fac81ea713d55a194fb69,
0x2a5d74563c910ef9347a57f6ea9aaf596f7498cd533f093d5fe394d1b5266b9914322558277bda4372b23acb7bd140a3354cfc3b3c74f2609dd667e945d7b877c9a3d7676ea9d17597697bf4cfc8f20b13aa67e10f6fd156526cf78c482480a959d78e7902183e4f9a2a70a74a782dccfd65bdcb089f1af9089668327fe6fe0338867c0a66b3b6913d209e32eef1cf200fe8a9d29e1053554080d95807a880cd17719ff3b696de15379e3926f1890090552dfdb4e5fb2afbc72113c616124124ea52028bbc195d1821facbb4bde1eb37a2fcd16b7efc6b9b13d5513e96ba4702929af7daa6d84bc50c8d8a8917cdeb2deedff7e8eabcdbb035f6cc8a5859bd65bdce42f5e5acb6f35f6cc8a58547d65bdced0ef10ab8eab29cd86e7fcec0c700ba7c9e9e47817bf7f597697bc640b856db7c5613,
0x1b2bf05040f88fe8fd4de0ef82cec8f2939029d65bdd1a1a33862bf109aacf900f36c6be
]

private def stream0 : List Nat :=
  (List.flatten [stream0_0, stream0_1]).map (decodeChunk 11 256)

private def exportData0 : List (Nat × Nat × Nat) := [
(777,0x1141104000000000000001000000,0x1),
(792,0x8021010000000000000081200000,0xf),
(195,0x6091400100000000000000000000,0x0),
(762,0x88200000400000000000c8200000,0x1f),
(993,0x20020000340a0000,0x0),
(994,0x4180c00000000000000081800000,0x17),
(160,0x284000028000000000000000000,0x3),
(748,0x6009000060000000000000080000,0x1),
(303,0x4081000040080000000000880000,0x7),
(996,0x4211000040180000000000000000,0x1),
(194,0x4018841000000000000000000000,0x6),
(206,0x8100000024020000,0x18),
(156,0x100648000000000000000000,0x3),
(715,0x60000000000150,0x8),
(785,0x8000000000138,0x0),
(997,0x8008000024020140,0x60),
(998,0x5000000008009000082040000,0xd8),
(1000,0x3000000000009000006020000,0x78),
(1001,0x4400000000000000000090040000,0x18),
(105,0x8600020086004108,0x0),
(1002,0x4210000000000000000082120000,0x40),
(1003,0x8418000082040140,0xe0),
(1004,0x8018000082100050,0x20),
(1005,0x1408000006800000,0x28),
(1006,0x9401a4,0x20),
(500,0x2010000000000184,0x18),
(1009,0x800e01f6,0x600),
(486,0xb0001010b00001c0,0x40),
(1013,0x104000c0008000401,0x47),
(1014,0x1000000008009000086060201,0x583),
(1015,0x220000000000032000002120000,0x78),
(1016,0x110000201100000011200000,0x27),
(964,0x1000000000000000000000000000000020,0x1),
(1018,0x404010c,0x10),
(1019,0x100000460006008000401,0x11f),
(1021,0x1040000048201040,0x1c),
(873,0x610020006101104,0x0),
(1022,0xa2000000140,0xc),
(843,0x608000024200140,0x60),
(696,0x2100000051007000000000,0x87),
(814,0x800a000000000140,0x1c),
(842,0x32002120000,0x18),
(1023,0x80009010500050008000401,0x9f),
(928,0x30000004a00090000000000410,0x8f),
(383,0x20310000056100000000,0x118),
(402,0x100000000000d000006060201,0x3c3),
(404,0x1000b000b0000000a000,0x3),
(224,0x20000000000072000000520000,0xf8),
(226,0x200000000000720408a6122200,0x7f83),
(233,0x80001010500050008000401,0x9f),
(717,0x2020000024280000040800000000,0x3),
(186,0x364842202e041144,0x5280),
(334,0x803401ac,0x1c0),
(360,0x2001000080110000a010,0x87),
(704,0x10000000000090000261a2010,0x703),
(721,0x20020000000000000408240a0000,0x30),
(359,0x802400ac,0x40),
(363,0x20000000000000408261a2210,0x607),
(722,0x280000000000000440046800000,0x30),
(771,0x20000202800a2460846802200,0x11fc3),
(772,0x20020000a0080000440824020000,0x138),
(773,0x3001080000000000000038000000,0xf),
(775,0xa0000000000140000001e0000,0x30),
(774,0x10000292145be07087e9ea20c,0x23ff701c),
(776,0xa0006000600040008000,0x81),
(661,0x8000000300138000000,0x47),
(398,0x280000000000000000046840000,0x0),
(418,0x2000000000000000308410c4004,0x3c3),
(684,0x280000000000000000042844004,0x3),
(41,0x40808000a0601f9,0x1405),
(287,0x4218000882100000400,0x101),
(350,0x30900000001b1003d6939a004c0,0x40025ec),
(714,0x10013000304120400000,0x3),
(778,0x40024002c0028000000,0x3),
(789,0x80084008c0000008400,0x3),
(866,0x3000000a100a2000000000000,0x87),
(871,0x1002000000000000000030460000,0x0),
(905,0x401a8018,0x4),
(931,0x2000000000082410241800000,0x1f8),
(1020,0x88000000000048040804c00000,0xf8),
(914,0x1000001c5008d00c9000401,0x40ff),
(177,0x3021000020014200060264220000,0xb2),
(713,0x8021000001010000000081200000,0x17),
(916,0x88200100010041000000c8200000,0xf),
(1024,0x400080008800c8000000,0x47),
(203,0x280000000000092000002120000,0x78),
(396,0x520000006020000,0x18),
(783,0x1700820806020000,0x48),
(413,0x4000000000004006000012061200,0x3c3),
(1017,0x1000000000000000306020601,0x1c7),
(259,0x4000900090000000d000,0x87),
(1027,0x20000000000000408260e2204,0x607),
(389,0x60000000000048204020280000,0x178),
(316,0x808000880088800000,0x47),
(317,0x104000c0008000001,0x23),
(884,0x20000408141a30000c9208002,0x107ff),
(205,0x40804281400100000201,0x3),
(274,0x810680000000000601,0x47),
(190,0x40a000026020140,0x80),
(474,0x810024020000,0x18),
(181,0x202000000000000000030023200,0x87),
(694,0x8c0000000108,0x14),
(152,0x40808000a0601e9,0xa01),
(306,0x50106020000,0x18),
(499,0x140806800000,0x28),
(695,0x94218815100405c4,0x6110),
(386,0x9469bb1b3aa645ad,0x789e2c41),
(693,0x130000002120000,0x30),
(872,0xa0000000000000000201a2010,0x3),
(897,0x20000000004080000261a2210,0x607),
(341,0x10000008021000081200000,0x47),
(210,0x202000000000000000006160000,0x0),
(148,0x1080000000000000000006801600,0x87),
(32,0x20000000000006400b6169200,0x407),
(34,0xa0000000000000014001e0000,0x30),
(193,0x52002000000000007200000000,0x1f),
(262,0xb000b00011000000,0x1),
(271,0x520420042060000,0x1c0),
(273,0x2000000004102008241800000,0x1f8),
(200,0x95199f590e8681e9,0xd01f041),
(242,0x9518f79847ce854c,0x1a03a221),
(333,0x4008000000000000000060182010,0x3),
(339,0x91008a1092000020,0x110),
(340,0x1100c20820601a9,0x2101),
(348,0x611a810c,0x9),
(349,0x4281000040800000000000000201,0x3),
(70,0x940988000a0601e9,0x6201),
(151,0x85180c00828401e1,0x4801),
(176,0x1100c20028601a1,0x1001),
(183,0x860006820000,0x40),
(265,0x890000000148,0x20),
(98,0x808000a0601e9,0xa01),
(275,0x5200c0002060109,0x301),
(107,0x10000000000000000833688080a0601a9,0x9a301),
(297,0x8000a0601e9,0x201),
(330,0x200000000000092000042964004,0x703),
(332,0x8008100890000008100,0x3),
(337,0x4219000040100000000000000000,0x0),
(335,0xd3c28e082f8e83c5,0xe7e053),
(338,0x84088c002f8e87ef,0x9e0485),
(352,0x9001840800000000,0x3),
(367,0x9100990009008100,0xb),
(378,0x308009a1f8e0284,0x7fe01),
(295,0x9649898a2f8e83c5,0x687e053),
(354,0x880800000440,0x14),
(422,0xca0000006c0,0x10),
(73,0x100800000680,0x18),
(467,0x200000000000000040824282220,0x387),
(468,0x100806800000,0x18),
(315,0x1000000000000000008401874226020140,0xa1c0),
(454,0x9000006000600,0x30),
(187,0x100000000000000000900888080f0685e9,0x126485),
(524,0x200000060080000460824202220,0x23c7),
(342,0x200000000000092000046960000,0x380),
(15,0x50000000000000000000300c2007220100,0xc0c),
(14,0x100000000000000000900888080b0681e9,0x49a45),
(43,0x900090000104018c,0x0),
(61,0x9408980882143140,0x3100),
(154,0x2c01a040000,0x1c),
(50,0x100000000000000000900888080a0681e9,0x24c45),
(97,0xa2000000004180,0x18),
(165,0x100000000000000000968898080a0685e9,0x5118c5),
(192,0x2c000001a040000,0x1c),
(9,0x100000000000000000800808080a0601e9,0x5605),
(80,0x10106020000,0x18),
(82,0x1410000000001104,0x18),
(198,0x8038000082120140,0x140),
(92,0x1001b00100000000a000,0x3),
(138,0x8000600064024400a002,0x81f),
(153,0x20006020642244000000,0x3),
(29,0x100000000000000000940809080a0601e9,0x26a05),
(85,0x1000000000000000009021a4310c000000,0x120a),
(87,0x1304000002040124,0x2),
(201,0x28003000300008001000,0x42),
(216,0x8000000000000000c2108d310a060001,0x11391),
(217,0x1008000000000000000046840000,0x60),
(286,0x10000083808080030,0x10f),
(268,0x2001000030010022140024220000,0xf0),
(188,0x1000000000000024016020a43b04801060,0xa3101),
(204,0x8021000080110014000080240000,0x18),
(364,0x800a8008100810029000000,0x11f),
(308,0x405000040110014000000000000,0xc3),
(365,0x24000000000000808080a40000,0x30),
(166,0x100000000000000401f1feaf2baf96167d,0xc0ff18320d1),
(388,0x20000000000032000002120220,0x1e3),
(99,0x21000004114054a42be4a60424,0x11e0106),
(284,0x100000002100000411d174ad2bad861424,0x481f10686),
(276,0x62006200410000000000,0x1),
(207,0x1000000000092000006960201,0xf03),
(390,0x2420000024020082000004a00000,0x18),
(264,0x400000000000000010000c01b80008008,0x406),
(277,0xac0004c0,0x70),
(397,0x110000c0110000c000,0x3),
(361,0x400043004300030000000000,0x3),
(401,0x24000000000088000000ac0000,0x30),
(400,0x62c111fe4738628e5324,0x227f7082b),
(91,0x100000000000000000000808000a0601c9,0xd01),
(100,0x408090002000658,0x140),
(103,0x10000000000000000000080900130e077a,0x34028),
(122,0xd08010c0018,0x80),
(191,0x8006000600068000000,0x87),
(235,0x8008002892000008100,0x43),
(71,0x940809081f0c077a,0xc3028),
(24,0x100000000000000000000808000a0600c9,0x681),
(62,0x2420000001300000,0x5),
(127,0x100000000000000000850809080a0605c1,0x12701),
(250,0x8420082000000108,0x0),
(377,0x20210b0100000140,0x18),
(239,0x100000000000000000040809080a0601c9,0x4701),
(272,0x4a98080f0a039b,0xa3829),
(320,0x8010094800000440,0x14),
(353,0x80000000000000008110882102020000,0x280),
(417,0x80000000000000008110890102020000,0x288),
(72,0x8000000000000000811109080e0601c1,0x14701),
(102,0x40809080a0601c9,0x2701),
(416,0x4180000010c0000,0x30),
(428,0x1000000000000000002431302104800000,0x888),
(439,0x21000080a18080000000000000,0x3),
(444,0x20000000000000003202120220,0x1e3),
(448,0xa1000040110014000004a40000,0x30),
(487,0xc5000060110014000024800000,0x49c),
(230,0x340000019400000000000000000,0x40),
(494,0x8021000004212029000028000000,0x103),
(512,0x20000000000000003202120220,0x1e3),
(171,0x100000002100000411a72b70b22e961408,0x134c07e02),
(196,0x8100000011a62960f22a120401,0x1120fe3),
(163,0x100212061006020400000,0xf),
(209,0x4100002021006020400000,0x10f),
(159,0x100000002100000401a72b70f6af96162d,0x94c07ec839),
(75,0x100000000000000000a50a8a480e0601e9,0x641c05),
(115,0x100000000000000000040809080a0600c9,0x2181),
(124,0x6020101,0x3),
(139,0x2008210021000008000000,0x1),
(140,0x21a439700828009028,0x407a),
(212,0x80000000000000009e001e0000,0x3f0),
(248,0xa0000000008420000084a40000,0x40),
(144,0x60842008244000c,0x428),
(174,0x112021000000002030,0x87),
(267,0x2000014421640004402060000,0x1f8),
(189,0x90000000a400000034,0x47),
(22,0x100000000000000011a63970baaf869228,0x10c07d916),
(162,0x1000000000000000008011ac2027020100,0x4004),
(112,0x80000000000000008731ca108a060201,0xac0e3),
(161,0x1c000004184,0x10),
(2,0x100000000000000000040809080e0600c9,0x6301),
(3,0x890800000049,0x49),
(19,0x840801080b0a0099,0x3305),
(11,0x841889180f0e01d9,0x107805),
(46,0x4000000000000000000000000000001,0x0),
(63,0x84022442,0x40),
(74,0x75800008e06b14b,0x1f081),
(88,0x843881080e06b14b,0x77081),
(93,0x3200000000000000000011400000,0x28),
(114,0x1000000000000000000006801680,0x8f),
(120,0x6001142024,0xb0),
(111,0x1000000000000044010211460000,0x1e0),
(134,0x84188b480e06b1db,0x63c2a1),
(136,0xa00882488e043000,0x9a0),
(86,0x80188b080a043040,0x19e0),
(77,0x94180b00378e15d8,0x19a048),
(137,0x81188a082a042442,0x71c0),
(142,0x80808000c080400040800000000,0x3),
(143,0x80060006000000068000000,0x87),
(145,0x1141005100000000000001c00000,0x200),
(146,0x400000002c006c000000000000,0x8f),
(147,0x900090004c000000,0x7),
(155,0x821023000000,0x5),
(169,0x280000000000044050007c40000,0x3c0),
(170,0x320212460000,0x100),
(118,0x1000000000000000000000080924002428,0x200),
(13,0x80188b190f06e1c9,0x66a485),
(175,0x200004000c3a38b02c9a08203,0x1078fff),
(178,0x2000040800082410201000003,0x4ff),
(37,0x80188b110f06e04b,0x199249),
(56,0x9488800906800000,0x50),
(51,0x6060203,0x1),
(57,0x80188b110f0663cb,0x664059),
(67,0x1000000000000044050007c41280,0x3e07),
(81,0x3104170017c66280,0x15003),
(89,0x18440880008008441,0x41f),
(90,0x800034403000b8008440,0x207f),
(94,0x80009000980018000000,0x3),
(25,0x509000006020000,0x38),
(42,0x10000000000000000024290a282e002001,0x88d1),
(36,0x84108b1809008008,0x48a),
(44,0x100000000000000000010041004100000000,0x20),
(35,0x4180b18030e6009,0xc001),
(5,0x100000000000000000801888100a068009,0x2c45),
(10,0x501000006020000,0x18),
(21,0x100000000000000000a43182280c000000,0x109e),
(17,0x200000000000000000a4a1082808000001,0x80f),
(1,0x100000000000000000801888180e068009,0xa185),
(4,0x851888180f0e8009,0x8705),
(0,0x910890010d0a0029,0x10c5),
(6,0x581000000008600,0x2c)
]
private def exports0 : List (Nat × (Nat × Nat)) :=
  exportData0.map fun (i, bits, signs) => (i, decodeClause 141 bits signs)

private def stream1_0 : List Nat := [
0x1c6549fd40a39e726e4daedbd4aa2c395fb111eda804e25418e3d12985b7ba5814db7a8e84d2c447b89c6a0d789f8f3fad59cdb901966dbd4aa28ecbf513cbc114d479dc134542c4d28f97ac5745808456e40b2658becd7525fab5c1fd40a45917e493a015ec522cd660c60e799165ab3c69c63455988a4db7c0fe4d796601263073cc814d52b9518daca0e740d60493fa576572fc9fd6a3cfe69d029027f5babaab014562d518e04ff084659b6f52a88ae821155b3ccb16222b0b92e35f63197f078a4a992fd4d38f00733fad7f1e6989302a2f0af6dea3160e40b2bed25fac554586dbd445741089ba2fb555ee22c36dea5511c9eb1321a9e2a9b184239d0f15c2ba084556cfb0e2b0d320e13613d8384e9526dc4dcc4121c658646e0e2bb54aa2e48e40136163c0acc24e122b0c5267b1d2b7137310487196191b838ae,
0xe00e125f25711c0f22600a30ae26c0c569ca38c3b03849903b1aa2c9cc9848072ea95459321c64c1c6db7a954466275d440e60d5c11c96b3c67a9eeb5c9d889a9aae1373e2e278d28e708706c88699363c4bc4ae1c6228232e0c51a1c1a00a19a11a08950628aa1440e526668a6902c418ad2b82a86928022c42a8db7a8b2db379f3b0a3825345737ca59e5c4b557aebfaae73843f819a53697e00ebe12637f8a638413e49a034576b146680914db6f5289cef656e44a66faaca59ed41719aa10ea626dc55af4a94daa572091d7c24c6fe80881c338ba534530e4867b0dc5d2a536dbda811ca04d500ed4c7b18babe26235314db6f52caeef5fe80a6a83326a08135403b5344f0d80db10d2532536a8c4e31e0e311426b44f691f12026d44e68e4868b5015a6389a312316dbd457d9dd9b544de5565243af03070145c4ae062efb7d9fe3b8e73,
0x9d6faf5add2e69c6d00364cdb7a9544bf1675f22daf969e8e0bc8dc895d7b03f16b303977c59ca9812f6889aa1fc733906c66c8d8a5f6a94eb8ea887d2b712576caeef3ae3aa3b089d5ea4f411bb6dea551a3ceccb1b526682674f953280463ef839435e7ced96595414d46df67dc66a87395aa4106c4e8084cdb1372a39cd84b906bcaa34e90f1af650db6f52a8af22532371deca314eecb045f8ef95c055c0e90e9a0f524cd7f4068b9432e662e8b3fd79a52851c06657113cc784343604509504cdaa255050c570c7845044c950360c6913c9ac9b5636a61764724b4039436a94872270ae36dea33913a38284d2aed1e720551aa314c27a382851c9132c650db6f5184ebd1f7700993ce67218b049eaf20b984cdb6f5167b7d5653719714e6ae1525f98fc67b4c198dfd01a2e898ef8c52381ea056a0c39a562d7707604f80c63c,
0xa90d8e626e2914c7a0e94e902dc91c45446092c97db6f5187af81c14aeef7747e03bd94ea8eb8363980a4568a687edbd47cb4f6845e44708b2bdbbcd798583a1ef48798b3953efade052fa22f987ea9486396e244ce944f8f5bde97cd4cd218bd781ec1daa58797e30734110fdedc47add2c3f6de75475c95c43617247a6c9e57774590d97e4533aa283c14596dbd451b8c57c0d79a29852b92faf6d04d45e5a7a382f234800ebc0fc5cfde91672a604be2227f7c9c83c1458690c72d4c89827d3fdb7a889d30710c7289827c1db5362e8a079c804da435a0965a0b545a12281219b91a2b547cb4f4706e4684db7a8b267969e8e0bc8c1dfb218e5131a984f9a0b5839e912f035207b5000d8a275be60edb7a897d3e5839e084f7ab076a9546281d79219b9205993086dc4d8dd28e67ac5f553028243313d6d99336dea2f48c4952c5,
0x48c606dbd458111e1da97d9c53aae75937a8be50a431d50cc36e940aa4711824b0e440200cca8fe8f1ba3084a43121e5ce286754a4d690804019951a523e2fb6052e69460403690d52a8b67cf0f69076a4868ba4be21b453d537123c3633920e6c3d29eb5dea629904a1fa93893491c2cd179b6f51f3bd21d73125def6efdc89cd7af58b88badb7a8b2634253fca8e0bc8d057b779af30b4810de922daee6ba98a68b8390bd426c7b281ebb58b690d814bc4301eb387f593068b8d0ef728e516db458130459c598b4db7a8acd3c825c26721161aa56e244ce944f9267adefbba033486a95838ea8eb92ba9243618a67a6774818a9d89e811c73682db7a8af81c14aeef7747e03bd94ea8eb8363980a4568a664cdb7a8c5843dda97d9219652f9a29ea91e183af6ef35e6164c87e9d725739230b076dbd4aa3dfaf81c14aeef7747e03aa3ae,
0x6c62090e3203230e44626dbd8f226a0604034a4db7a954581ae6793a4470f7d4b8233e6a0948136398d7a3428acc34253f0f4bec3781fdbcae34fddd3324a46355116aeb1ccfedbd45ac19f319ac2f404f428acd4c25c59f83ec33fb6f52a89e512764744758450c924ea1a91ac9ae1ae84ac04d41e9add9f48c6264a44fc7eaede4634de0b3fbcccc2026cfedbd46f538275e606db7a94d41c2027733a4f7d49d13821d91248a948d3602f4e66918de09f6f24a4d52b0322b7a44b99a4637827dbc92935c510711584a749b6f515ea34c8ef233cc0d1c100f66ebc7086d87008f380db7a889d3fe7050fdb7a9544564cd088eed0f3465e033e95df81deee8d6075d53139ce8b184948a13b9d21d537106fa5617105eac9c4eb281cead645f8d70fd8d7cc60d802bd52a8b72373238105ae9fb1ae0e91ac8e9362f804ca8d291f185a9769034a,
0x22d8fe093588ccd52b0ebce13a56fe3b3ee380db7a95461121e700eb6de48d818f37384061e94fb105b67efa95f08c4319ac2f404d8efb07f2f62f8b8d6717775e4caf430c483091ec3c1d94626dbd452b72870a8a013c3f03ec6986d1698205840db7a8a4679b9c20385394257527d9140278e281b45a6081523db7a95852f03d2b504431f620b34fd3b3f7e66d4c7fc59a84206dbd44e0a281c1366278ebd530e91890811946a003c59b623ce123be3cfb16436919826560573c45082863c2281be0553f923df13f9b64656a9586052fd2a521f61c2477189b6f5138035e5f061704a98c86064bc0c621c069e6e6749191b6f52a89c033ec297818c48863cdcd1c0e93df5318ce09e9ccdbc0fede46a09f01e2d1516904a456a0380d3f23f005b4cf9231b6dea5513828a0704d989e3af54a521c24768e08ac7d821e95041b88736e6,
0x38f6dea5518d238cf373e3d8647a5b8d052a4e3db7a8ad57a7a68157fcad681834124816e3a98d4e3f23dcc062ff1c646b18d9007287393c99794288a0e34b038f6dea3ef84c718e57b2e3dff872a9b05f234fe8d6d52b0ebfa55fe414c8e3536dea3b313c5aa3743cc8f1f1a5b6f52a8b9043e33bdf531a0704d3c79b9f1ec323afe96e38c441831b4da8204d60e30fedfe6719db6f51d989e32a79e3e44aa1aa2fe0560c686dbd4aa3198c7479b9f1ec255103d2dfda8105183ab6989e01516a33b6dea551fa9c16cc4f1955aa3e047c2606aff230395b04e11a809293d5ce6290d39ac1ac9ae1ae91c1af80ac608a04383606363c63a22863ad6c0630630db7a8f1f1d9c2009a878c2140d40d6dbd4aa271919879b9f1ec2551d2f2efe828c1d9ce4d3973ee4726fe3336dea2e1070403b313c349ba1f341ce038f7ae,
0x1f12007a6a733b8e068feb8daa31ad0271da1418abc46a571a068fe6e9e95fe22c6e46f3230e811952ab8da4814a8e80c224e46f6a95448706d991a952328dcd6a039a22c0d2ff1ffd26e91ada2569a2b4676dbcd4169b17035b6f51d989e32b733caf52381a4e32058e8a4b9234995db795439018dfe3493b9159a67347f3505a6c5b1d6dbc4a7351586a0b4d8b4eedb7a8ad51f032a52e410345509e4637f49a381a6f58163a8ce8d64ee3505a6a2b2baa22bc91c938c8c2dc2c847c9fc9ddbc18e411825027f2770af0af6a8ba446c0e627e2760af46d691f12025146c6b7310483aa5511b021c21a4e46462308d6db79d61ec1f718c8a21450d5c561cd1a82d362e33b6dea30346bc8fbb38c3589c9a518a06b6475e7089e5affc130a009d1fc20570cc6fe898999252c35d6dbd19cab296a02e457238dff14013a8263f840ae1dfd1318397,
0xc580d660db0c51eb346a1b6f52a89e6e690de7759d73120959570438e70a5f01f98d1e362471ccbe8f4a040aafc71db6f52a8d4b1220b06d8205657a5614add784f47a41072283a83c22a6626576dea2dbcdc0ef4dccbe0dd0ebc278dd48f4e44dd8cc4caedbd4aa2e14e08c2be03f31b6f23c74bb141623ddc73609e9014e3b6dea551a3ceccb17d9ff82614013a879be1fc2052aca59fc3315aa2e2354bd7a691a3864f91a79247aeb04a262b93500ff32910c450548f6dea551bcfd64a91d1e7665896071b2ab8c7047f0ab292e45aaf4f4d028c6fe999245738f4704f2059c7b6fc8d3c8d30060719f719c240d62ce39a9b73a16a015c394718709ff85735448b018c78384380a9a8511c0f22860ae0a32500ae6dbd46e6798ce4705ea4825c655949721b96be47d371ae95498dfcff9330592635971b5c80aa35f22637f4cc92b8c0b,
0x31d9896036dea541c41612f4ad74dc4d70416b239c7ec9cdbab6dea2611459c17be7f34accc8be98748c6662da4ddd0598eb493b78c8580f7ac06a8517e2bc40a5c92b0c78c62c7494803a9716ccdc0bd278da694456a087469a3d31d6dbd4a5f5398e6d8ca15a6f4bb40b47ad13cd99f93af1f654baa081e355cf1b6dea551a3ceccb1b55f6e3cd411e9c80aa160b5e02637f48834a24edd33350d0291582911b6f6f94b3d5c0b8a73d797e6334a60c0a8f5b6f52a89a817e2381542c16bc04c6feafa3d1a4e32058eb6e69445cada81ac84ad70d746a1b6f52a8ae36dcd288b95b5935c35d095a82067338c31e85809731f63168f5b6f512967ab81714e71a463482350db7a89c691c2243d7d9da964e38e09819c104f366ebd52c088f0632fcd41218d7a3b4bc09c231d290c19b21b6bd6a71edbfceeb6c232c7c48743008ca350,
0xd4191edbe2bd93543c6db7e47b94f26a065bac7393a665bc8f6dea551159c667cbc0d6079b9bfe6a108868cfc078cdbcb00dd4d45c7b0b3174baf014163ec5caf7d4fa7670f599c0b783e32e837934d3ed4c8b1b7dbea958598ba5a2ae520b28531eb7bb9833316dbd4567f6cc495b943b909e3af44a1f654a0840c06e1d32b304f9b756a9587a54163ecf7fa766e057750a5784b8172f999a500d98b54b733cbba3bb3bdf82a5811b79059ca3a561580db7a8a432382f53bb30ac03766dd988f19ba98ebdf5318ce09e97025ca63d6e60c78db459845d9ff33702d52ebc04d297288acc4dd4c755395c3d35940b5c3e335d3316c6733eba102dd9ab0c6946245662a98744167145ccab9a504198b54b71c6338243d7a607337c66f03fa2a2d027e3ede482ccc5b45c5c3d2e554ae569e3285514f1b567f6b0078cdd4c75efa9308304704,
0x6ec6b0017288ae82638282465c0f2fd0fcfe664dd9b6f13b9464e551037f61c728db7a9544ef6575f9e8e8f8d40bf4c501dc0beb5fd898ff97b8cccaa47e77c8b905728db7b3109dbab272a881bfb0e3766dbd45d7e76a05fa62881fcdfdf79d40ffe3072f899c36dd5b6f5182637c662d13d94ef14cd41014c39b6f515f62dc97b3f5bc9e02fd18fbe0eea0779a35caa094b3ee338c73cdc876f644a9a572b6dea5517205f02a8849af0bc06edd752b00b5477cc173c151f0f01b1812e7839b2c50e3c84843349b2f2e56c3709d1a89549ac06dbd47235f62dc97b3f53c031f7c1cef346b011d9e502970102366695aabd51f91edbd4aa3c7b09542aca4b8ac38d291d7b3d208c90e31b79d78be95a810533293afe2c06dbd45ff14013a87c132052aca4df0c6fe5c4b5402cfe9dc678d7ad4c2b30e6478b30d209a99d799,
0x3a5ad4f63de3f1aa51e85594d86d41071cbac867b0dc48b9d2c2a308f46dbd45a79c83ca7143d06bc55123af31bfa0245320724c7e0e218a206f2d93549a9ec1e055faf115fe5c97f893323f8f468e6028f03ae3f1b6f516eaf3badee0d51a818a26a09bfa2e3c82cd3131543a85da7324dea20e48c7c48d5e2d4dd7332b8dd99721b4003de7921e82d21f81fcfde1525c5261e8d5156c26026a2685121fc52e5301d6e559607f34b6b932cc43a4e6d5292612b1232871236a95446d88706c88699607987589087b07e3ff2561fc25c4e61f8d2d42dc2d243e2d2db3b497269cda9cc3d03b4cb89ac4843d1aa5d1986ca83ad2a92132d2660b228a0f41233372a013d0f46b323307eea29a36c3643cc9cc3ac3d83f1ffa8a12e2736b351380f62922a10fa0f668f40f33350f36c57b2833c66ec67aaca598aa32e2139decb076a0808218e645170cc9dedd9b6f51720,
0x22a78ccf5ba7202466a08182465afd23e1fdceb55fbea889f3947c6595427918dfc4fa2e80c48db6f52a8ae53760f441333135831486eb6b42466b2679f35eae7dc87681481d7f1e8db7c571af1236dbd449198bb9bd59f457208ae0185435e47c9aacc18c1df510234627cbf8c5db7a9545a8156d3ce4115d4f0185435e5fa8586283fe2efeb5571c25cf370da3e5eb33cd413077d4626d189f24ccd22aa2491aa877928488341d69547378a7406c81a081a1f16d2af2b14de37d0b90e2741236dbd4aa277b289db907e07a1a8156d3ce41e5011fc5fa7b8628bfc24aa2ef27810b8f17370dccf077dc7d43ea255601e0a0ba34e649a3e22e4492fe1990eb4aa4845a4f25090f14e80590514344ac487c848350528abc85d1bed639aa83640d940c79a365f56851225c1e8db7f9ef2cb6cc09541aa18cd4f61a9aaf8b88e26a47f354a431cbad171b8996d961,
0x36dea5518a9e37649199eab296a0a8d5ca0eef1fc042fd23e30ce5063a56de6e22090e32c32370648db6f512466a0fde8a4c08f9394ad730aa0c491b596d9779541b32b918dfcfebb84c1b6f52a8feee406a8bf48f8e3ce0d39dbb095448a0cc61c9061efd29fccc87edbcdc44121c658646e0ff7db7a8b2db2ef3662a857231bf9fd018e2933fbedbd47f303020cb14d7e91f1ce7f370246db7a8c133317eec567aaca6f56a05aaccf56729048147f1e7e1c393dc4d4d518bb6f515ba7201e8a780b149184f9ccd6f5a2acc18c1caa10217a84f9f517f346c5db7a8b50316f2cb6cc09546bef53543173cd5809660bfc581ec5db7a9545c818abf4c517f849545dc2c2f52d55c78b73d486ef547c99e6a0983bea31368c4fa2e6691551248d543bc942441a0eb4aa39bc53a03640d040d0f8b6957958a6f1be85c8713a18bb6f51,
0x9cc664bf83ad2a9212353c94243c53a00d01450d121f2122b116e0d414a2b021746fb5aa80d90f33932b428912e3176dea227ce51f26b0e4551008bd57280f16b30bf8fa9a3a1f6dea3e777665b66475e550637f4068bfeed41023f86a8715353d85983c0ab93575e2353893f9995ee952382402324bcfdf47407699209ab6df3913c983f7813549a9e075d8b17faa4bfc49991fff7dfdcd98fffbedbd44e41770e2a8a4c1aae44c1fbedbd455652d405c4ae5fbd47072605fa7b8a0dc639572c3726500872b6dea551a9610993423e1aa4e5ec9209ee8719009060c34cc5fa53bc6de6e0cbb731ef3741ca9a49883942fd4da590e56cd4bf59e872268d51f3b2db37b48291d789f71acf54dfcef901baf175fe260db7a8b7d9f71d4feef70bf4bec6a9352fe1c9ee9678f784fd7bde68d7f317fbedbd47cf796c9aa1de2411b34d7ae27e2d7f3f7,
0xa28a48831d2b6f3711048708699192d072037d13e728a0a49aa540e3886b26b0514db7a894aacb895c2475e964bf41ba7423e4d62a5fc3910e1beb9e72b589d1aa551b8d5c120aa7b263b1914f191f1170d299fb130ea323c1c734180dfa5cbb711048708699612f3830df54583482ebe5cd2920b5df7b60cd2bae965b6f518105ea329eb398f42c125763f2dcad600382058477a86a630a87db7a894b3ee5a8fca9983a010f46dbd47231e862afb71e5b92f67eb793c05fa31f7c1c26c72a83bc75031267e8dcf0e31eca6762ebc11a667db7a8b1486eb1cb5a2f516e594ee8acc5db7a954598a0996f1ac232d647cc48c8ad55e19fc16e6dbd444f9022fe81d99bd59ee407049e4279236dbd458b653b9230e53902f8797f7a1d7e9ee1a818a2ff092a8bb8045eab94078bb8cdc2a436e799d1f20efa935257468b912517,
0x23d66ae0ef47c73bc12d841c6fdb7a880f89c506faa548234ab1a872f03037ec473239346dbd4473037f293420e2a78dd9a1d7aae51e881001d152091eae06e0ef73a3e0e66c24d2afea1cbb0520b52f02d4027ce54907e740ae074c52e4055122637f34a406260cbc5d4c0ae287d5158260ca557d72e45704e86a013e8791d7a5913423e1346dbd46e51e881001ce78b9aafe50fb43b08e62c114aacb935f22904399b6f52a8f64f1907154bc08e614b3cb915c2a3911fa5941d7e900906133d2b6f3712981048707336dea2e405512262b08694b9883080545aba662e714768399975301ccd52a8b230e47069689f44342dc9b0a61aa521c24023e4c61cc4d24d8e0c73347305b92d87335459019187214bb6dea295948f42b81e34e7352fd8888731a1f54aa343b086eb04e40551d9b1c4c8a78dafe5dfdad2050193317,
0xc70cd1474242d639bda3c611136411440d1004f4002d455c55414621c1b26701e68549695a92cb544ed19c19ca15440d29629a42c41e2be29ad42644028ea1f4a58a9a008a9b4b68b310b0a591090f88306fd5290e11f4de998769a8acc34430dbd23170e66dbd46152010d78375fa3fbae1698a04f13c345cb8b62edbd4aa3479d996315a6ac6bec5becb0763db7a89decaff8e609ec6b04c194aacb7d75702e25ac6a026891d7a591a517f39a3e33dce1dd46711074ca0158f6df93e5cf521e733180e6793469e376507152684bc0b5058dad0ed0aa1748a43b57045277d8f6fe809174ca8a1da6dbe04287c9c6f3b426884b885fc9a354aa28f59ab82e63bc7e63077dc47cd887647254737dced117b2e769b6f52a8ceca79f67af040458707a1f6dea3e51bccb17809a04e52ab67ae140441c6fd7208486f7f2688a6268d51,
0x17e8eb9670ff71ad542d54b9d8a0f71df2f547c598f99461fe10214e3a04251031026a0f16210221521d16c10269471464251466a964bf52db5a1e035918a042b569deca880fc078c83ecc55509dd1df52ae88f8498aae2b07955a1428dc7546186d15916a2991034d2837917e4568db7a8ae6201517f29938a354feac1be76ca372ae6a8bf323e2a16ae620151567f94cc5ce212cb6dea55158269e530f2b16475f09314b26e4138fc3501d7409aa4d5660f03aeb45527b8f48c5c8b81b75a3d8540a1cb68b306f42c43e4423182c419e18e19a28e8485ac733e24007b478c2226c87391440d100b495715505188706c99c079a1525a56a440d29620a2c841e43428e540db7a59315330d52056712cb5ee2f2a61a397590d15933366a780d4dd72dad154a590e67e5d6b38965aa5511ccf3bad8b9171670eb8f7036eb47dce729aa1cb68b306f42c43e4423182c419e,
0x5a25b026456c58062e92111029628713c2891321326a954549943892143b49709789294f94b354aa24c8490a504b84bca7c4c9aa58a1c3e83e9b39739f71f1076335fe5b0d52a8b2e32c0b210e2642c06a95453399608715b360418a7ff130485afc83ec5db7bd242a79d57035bb511d754b4f1aa43cb10c6a6b573d8440d4cc1f86e443ad3ae59c2c441edb7a89462fd1d72ce16264f0087ff185a62813c4f0d172e2cf836df031606a85f96268e4868b8519b6feca981a31036dbd44bf165102099a69988e09ac0069e408fc1d982055c65c275e409b6f5120413e8ba981f039ef5a29034275e8fc9d970b4eb47c62860cd44febafe102698acc1033be549036dbd4aa34f56a20431206a97c4598a2e2cd52f5318d88e6d8cd90409b6f52a8b511872d1467af719e04d4726a9168e3d0a4cb3fafd1036dbd457010235f93c2932dd78b,
0xac062b9d173fe5b45123aac9c36c2809d289e339b88c3209e810e0e6a5c47d8a7d6dbd45d75aa84d29f7914504ac3b512db78ad493cad695a9d564e1b814045148ba7d6dbd4543e75688c230034a38af1ad76dea2d3c68de562acabe75c890a317e8ebbdfad6ef493007c43ff8f1da99170b90f621832e86cb60b348f89b04884c8c58e9c2795f1f71f10cd8ba86c88452c86daa98a9c414338868415ab00ad89b1b6f52a898fbe24b8e640b3451c25bb8bfcbd1d1f0d79eaa72e799f83a79f17cd2f0f488708f08f934935867c7d516289ca3e4d4bf62e59a31ad76153ced92244cc80a8a6bbd26b5224db7a9545e92ee6b3043aea9f3ff77b03ce28ffe27c110cd5027a0720f10e0db0dc27d2601121126a6426c1120b70ed26020f6f063ac51a5c1f06a1d2ce1d7315078f8196c5db7a898a202fd3158e138107cd52ef1f75a9a97e7b88b9a3,
0x51354bd4bf9cc283142f56dbdd6b946bcb95ac701c292e06dbd4aa2b3fbf7d5f0c13ae63ef6aa3207c4cb80cfe6c070910c66827c097e4adeb03cd64e76b63e26be19a96706c8c438d80988989aa55165821c6c04c852cd776f3b66b513e52c8545ca5c03dc59fdfbcc12b5db7a954472436b46b299ef5a2a5e05660c7de648ba40313ce1172b5b2b387b8881ef5c0db7abe1de2cfbcf026a393548b45bcd52a0e2aef4ab8a48d684ab592966d6aa58ee8ef3ae3aa4cc80a0dc5356ba9f4b2448a59ad943a59c3dc440f7a7d6f5e573bc57cf7aca1d2202ce56ba77b2903315f8107156b454277bba1d754a7d2c980296292796b56cf9d331b91a098bb6f52a8ce6b015a9d506d039ac9ac0e28ffe26555aedbd4496d2734cc5d60173ab552c52cdb7a8fbe8f38a32a01ac0698a37259186278ce52cd64cf3a896dbd4a78cae88f4fa,
0xb3443da7ff7ccd1668bf21edb7a8f64b6c7c94f015f0c7deb2779a31a9be2c60a11406bb6f51a2808d60597e8e359a3202fcfe66835d4ba3dc921698271edbd4aa3b313c7041af7ee3cd44bc46e88a07196d8f479e02cd1c239e024bf8ecd798019187208793b06bb6f52a8bbb79db28f090cbed159ab722c9af30717e30a5cbf8ba59a2198b711ec74a409b6f52a8c3c8118abc07054ff29be35856abf4cb8b785b63c81a4a78027cd6903c63ef5ca6b23be3a0257465f89e8bcc5d8207e065cd5c065c5bc59fdfbe988af860827def28c7c43aee3ade6ade32e2d109f54b303e232e69462ce1d72f5516057f21484f3fb1442d3306f5f46b787790a5efa9c59fcbe16f36dea5515a25ca59ca93ae7c45eaa2c0acc64f0a4627f85a60b1465e7227acd32032c2b610e0df26432e6a9545ce87908f93a86f93b21188b640d52a752631169d5b6f,
0x14105e86536dea5513cdcce392198e8d19f822adbd39a3c3d5256c30297e94c1a218fb0fefb0325b6fec96d8f69e8a03463c092fbcef1c53468b4a602782c1b6f516063828a075e5e02041a97e2cb51764b6c79e018c252e8f8428d28165fa38fc46bb6f511ab5123c38c2ccd62aaf9d721e37c58b1554ba541418010cf71890eb8bf3205fad98b018acc7e4770a72219680a20367b052d439082212140ca0c94192a90dd12111026e0d746a0830a39088a7350c90d0b606a350413293505519cdb7acd25c7791eb335e36a886a2dd90673e6820213708ed3688a0a70580908b59cf90c90b86a05834a90b59520b5b4a59fc0b1a8723029cd2de29c4321602d62a4548160d2de2d84382ded2942965442c6d4322d62a429c43055820829cd83483683873e2d844443219c2c682e4da19cd3ffbeb25c8b35f931304320db7a8d14c10bf0c4d66000321e5fad989e3021b617e8f,
0xd52aa54defb238e685c87852c33ca98a9c2e452da548554864868564555a52c528a9087c56c555a548560a90549ae1840085484c554411a62b9c9747acc779fb8c98caa2188f8751cb1278cc0bb3e6450410fed058484548560a903bda41059ca8c411a4605ac6401b2b02d843805c5b8ac8aaa0c0cc35cf90c8ac8c834a90ac15110e0aa8b634b18a588f95301716e22875c8302b22d6d3aa0d9837e604c11fb8c48c17391e6546603a861a4d14e6dbd4aa295a4330a5db7ba55ce41831288db7a9545a9362be07051923bbc733d06c98739a2d36102c6671490d184a121edb7a8fbfe27f8862041ba12b121f8755738c4c12183f339bbe3ad5718b9218370c8758421aa5d8bf311dde399951e83648136dea2c54ee8a843312a5690cc4902eb9cc6eb6dea551f7d4a9fd65f8608c54ee87a577fdc532fd0e6e0c90ce9847616de234d8f4afb4189bebf744498496,
0xd52a093150e7d76c633a21fe55f877b6dea5511de192b99c71e4b895e0d1921baefc115cba8536f23c23dea8d292b63b0c0f4a60c7d8d77d862a3d2018e6f923ec44ab84b6c0b192db7a89c12f03036cdc12281d784f1810fc2a5d5ae8f05f98ddf06b19460d069f98130833a35e724317d4ebba541f0ff10039f2151470ef6c21181408d76dea2c51a8b03513b52c97e0c92ce251d791e22b3534657cebf9ee2860032890c2762428c80a22458acf6dea2ebf3b122fd09ee99e2c54e9447cbf8cb43b8329aa551a9bbc658a9d784f8a64786244863d7cfdb7a8ada34f3f04550702c328e28600420bf443cef7a477412b0220e75566ef8eb55c6c9d52432e71e80cfcf7483045fcdad25925075167b6f519cca2066e94538a18be38a1de30459fe47717f9738c183641052c92ccb4cbc618aa7a0b3d2421d42963d049449e154a5b4c33a22aa22872e2962b020c552296,
0x2093151c80e7d7d1b6319c10fc625877b6dea2e280ab6746bf4c54374375aa53dc7243d486998c27acdc9d2b7102bb014d774a7a428d8ba2486eb6dea268cfc11541ce68f0ebc3562a74aa9756bb8a0dd3562dc1833bde9087bf302c082571a14df8baafe8838ff0fe40a8d74802046ea043c4fe408375a5c86047f200d5294625f7ff3027e1021d5f13faff2fe1955ecc34983d09bc737d91c6eb6dea2357141ba6bc532570260460d10c7f1aea0720e3ee3c5b6f517745425fa12bf40dd1814431fc6eb6dea551f7d4bba1e92fd0e7efba611c8d362257d9f84dfd574449849449630c9b1e250c5a47dff7f93881aedbd45781818e0a281d791e22b350889ec48e487ac0a432db0cc23a3bd52ead71a8ff19d75dd2822d5860cf4d0211db7a9544a3089ffc533a2197f26f8181bd331c3640e68202137c4c805423bfbfcd8662c7f1fe,
0xa46dbd4564cebf34518257e37c70458c5140b0c96d4bab5ff23fc604305b6f52a88476ebf440d02cd3714afdb1bdf5239a6635412bbbb42c9712bcbe8fe337da88e4d0638e0c6bb6f5184438c5d0210812f68043f8d74f3b37043f03ec0dc67305d611db7a8bb52fb2c8c90446beb7e041c551e0811ea8fc1893aa3975a430c131554b5dd29c5056519001082fe0ee2503a43bcea857b5bd07c6010843457088b36ac3065b845a7577bd2365571cb386258a06043aa3d062040e7487ca1dc29e2b23085fcdaeb74944967461d415edbd446714ceb1de57b5df73d277484e7cc7cafd3a63ec959bdd692612588d85e86089b15280049a25025e25a52627a270536182d51698944efcc90de7204db7a8b1220e3aea5219dd06714cbf46f1773f9710ef6dbd4aa3eb5f07aa8a04789a8ef09ec48e487a90d219b186639adb2d940faf6dea5511baa91de,
0xcc1973f89f2ff17151662c80ad8cb039c37c43898cc5db7a8fed646a324408f4de76cb090f4d472ef875d7b224bd5e09f27a4af5d7192d4bc0c5c35001f7713c06b7c449b6f52a8f94cebae7617b21e7a43d621f4ad68dc4d64dc8f048ad7a89f40a5c801aa8c1a3e43db6f51f2fbd6928b5c00198401e8fbd5cd1e09cc087b6dea2bf4409efae019d75e139690ec0bf315a8204d30e6aef909defebd166707f204db7a8d4bab5df11e09038ceaf513fae324d5860cf4d02325ab81efafe1c209f0c96a95f81071565c6b45247746b240e6b8a46f658f2d99d0d76dea55115f65dd8b6c7af81a34503af4946ac0c32429102cbf4408d8c39a0954b5d336098b9204e04bd0c90fe2bdb7a95444f5d65d0efe05c938f608199026dbd4aa2279b37045aea9756ba3d336098bacd798604c50c90067091d9f674adc44121c1b06462304dc4e4148,
0x6fb5688bdb467f03c64b6dea30372be409cfec510b511edbd45780e0a9fe537c6b014819262b65dd997e76188e6a3935459c8162edbd446fa23bd4e39cccf5bae000c05751cc1cd223d52a8f968b029721e59c0121ad135a75dac8739e08f5ba56e26e42090e39e364c8c95895439111a76447aa5f79d13535ec4f91600f716f0a5b790e76dbd4aa352ead77a43d659678240e21f4a03bd44f6e24b9c237209f22b0df6dbd457e97018ac7cd472ef86a8b3953025ed0a47f62eb14e32f6a29feee14a04d5f7ad235375f4627c744079c217e27c0f35010d8bb6f5131abd5f3339c7b6f51a9756bbc12075ea8f827d158a37c71b051c245d8bbd72db572fe09f1c227923cd81c90bc15d221b2e7b905439d09908c37c37daa55121c6581e41ceabc254241169d49d837c39da810c8039db6f52a8b15ac08006abe067502325d735e852
]

private def stream1_1 : List Nat := [
0xf726740ed1a6c2f409e2728cbf5fc5fefdc5dc48ff3831cdb220676897837c408a50ce83e43f5b6f511fa2246282fc7a86f347008d50b507f8f9897c2d87eee52ec19be56c87eb6dea309cbd1d7d8be62bd0fd697e3d5a31bc6a81bcd03c153fddcb887ab56a1d6a3e62b60b489b051f0646c490af5b22507841bc50e27827051c1bcd1f21fa1bc2e222024a53c1bcd1ea1bc5321bcd5125a25e250528250d8b8ce951da1b64d2248d13daa3afa3338609ee1feee5c4449aafc400d41d7a9f789ec5843db6f6a633a31f7f5c800842057f0d784fcbb142d435e23db7ace10844643c6a85fe4e5e7fc597b42d3abe964ed1605f20fe5ed0b4eafa443db6f5188cd50bfc9cbee53f89e1698a223d52a8c87242632469152ead7055e0903b469b02789d7fb838b9fe0e6d91033b46461be2046745281f2c9d52c2a490a20409aa55127872627e520248,
0x20325e044e62629180a145630cf41150737dc8e8a1b188f6dfe5c93467e041c55491509dd1d5ae81d93b6fc9f3b647ff921a663723710a41af3bda0a2cb2754ac2c709f4a95c7ad7b77d4fbc0f6f03fb795c74bbbb8a0322c45c5236dea5513ae7a4bdbbea7df0a8c7098c901eb27f3e02e22f8886bbfe501a2ed54290bd13588d0390786e08706d92f140295172fce89e275c461aabc47ae79ccce8087e883c338dc3ee148db7a9544e29ac0522151847e3921a6635a3723593714cfd29c81eb517ded4c3fdb7a8bd21d754fbef63f6a65dc9adde23591faade04e422333be47fb6f5157e6a0eb89f396a85e801a5cda07eb6deb386a90311edbd468bfb39059c99eb77c98d0ff6dea2518bf475d933577c47ca9d8ce5f31a818a0842ef71c44ff02f9d93a8b83fc959f7c8788407ebf311e4edbd4aa23f552ead7,
0x540594848abc87c348580e6caac85d07ed6aa0288cfccec500289b6f512955d057dae32e27ba5ac6a0a9eaae904e1a9eda01b16c5db7a9546f5349c142251e77150efedbd4aa339af019f315ac0d1b2626738636ba6b23a06b877df8276659075f659e4edbd4aa2539b84455d068f3b2e45703197e4398accfe8e318ba99f2ba500967b6f52894eeb3c9346899ce18d8a1ac9808e82aac5a3ceefeae109bbc9db7a8d8dac1f80eba736b824bf535e755ff0e3167f711c6f49362ea954ec4d4abad6df6dea2e84959fc078b85cb1ea96111573b6a089c4c2cf6dea3a138c59cd9967bffb34671439c89fbdc38c12eef92fac9db7a8edec7088b315c3d8b653b90364af83f020e2aa84ee8a24efa9756bce711a0709d2b614bc08fd2855a0800c1857aa569a2b1d5187d29e83710e6412390e6c54b87eb54a99710404,
0x4461a0e5748287688808d9568658661d61c0065b54a36ce79174aaad14910569473ae3a72d6405a9309249402c83b5a59c574e3884834c34daa242125b8ca38a40ae8808829e21d59c00769d619e06589699db9517e55449c56608f95d74e7327882ae210d1b088e7541b872e28070026c21220268820ad1d0e0d9507eb4829e655ce643b5a4902edc7407686d92736fb77f7acdc65f4624d4c7fabbe5d6b3387e78674e5ac6936dea2718bd0b2738f9754125b2058c86dbd4742d371484438c3905e859f7ce7226e1cf9bb97d0ba6dbd44a31ee11717d9da9890eba0aef8e98c70273191a14695a4a2607062e89a511eac4d31408a4738f9812144db7a95468f3b32c38c5f6d09a7eaf710e4256297e34f1544252b778bb0efc6e3a941a7dcdd0511d70d46998b62eb1431306c928d4740ea4288ea10786c6a6144d51c5ae644941c90875a5573872e7b02c81a2190,
0x6a95330c9114b598c43b1683ae0d515e16521021516114c15a0d71df3da1141114380b310e0db2b234652bda8f833d33e5abdaea4b2aa1570b36dbd476ebe1140ebcb138c5e859f7c65872eb2194639257e348c71c1a4724e0b20b32656df54aa2e790e25d32c706349a8086ed773f9710d06c4731931c706331b0e88247e4f93a8cacbf3cc2503175a8f8ba31c641aa04ed388e7b85da1ea618fdc15c880ab108b8cccaf764762686196d6a06245301fa92d7ee28ed17787f4f71a681fd266ec321ab2f5c7fa2cbb3f62e9afc03202e828911894fc3abb775f2ac709c4143e1ff6fb6f77834c3ff8e2e17b95d8746286a0624b1fd58e13db97b2ec1fdf7ccf6fab3cabe4bea93778847dd779aa0c61e1a98c7b757adbe9ce1d472bcaedbd452bb1bbc1a61ffc619a172c7ac71fa1a48847fa7dd779aa0c5d6a3ed4c34db73be57a202e55e21d38a40658a8287,
0x1144af8c13adcfc1738c58b973100a3eeb40b72c3ac61a6a85fe864a988a5ad070c621d8b41d70af0b290a8ad06b9ed08a088a1c19692585b88719f89dad528056eb1edbd47cf35f6ab3ef97e1367e0c50c48d41d5a4ddfeabd0600e28839e2ec0fbada2f824e232c66339c8921fa88e3a0f9946824a111204780549c35ea889da62553045c48674c76a82bbe31c3ea5dc8d0a360a03260014164db2b137b6f516a238cfae87aa8b87e025ed76dea3257e05f662469e5913b4cbf15f12180be79803e20ca79faa3daacfbe32c5f8349526bbbb058a04ed312a0329802d2198a80a6bdb7a89803e210038a22e78c42450095f75f05b45ce628624318fc460d26dbd45f824aaf88ecbe0c48e98ebcb113a3e2430240ab35018c5432db6f5138c5f675ed0c95ee3eabe0257c63f0628b184eb71fa5ce3175a8fb5320120c0cdcb176059aa4c7dac4276ba7410f0495fe166,
0x70999315a818a189890a558ba732351f13c914d41eb3085097ad641889107ea960ef1509084851487ce80ac4528544d28d142e85cabce6caadb5c6f07aa810e0d90f60f372ad1cd244e82ba9d41fa4a44adfff2bb6f511389f72afe62d8ba394ab6a0139af6dea5519cd7822b3534629cdc2251e76ae0c197e5b21d7da1cacb9bdb7a8a3b649ad33e574bbe7753028cb1c221d72f83f018d1717a0d520aef8b353ef37a57a037edda2ee5c45f47f73077e71658863b540176fc18e831c2600dc64ea4d25c0dc6df6dea54cf95d33b32c35440231839d41e617f63db7a954532705089479d9fc3bfb6f52a8bbec5844db9ac8639758b758d67dfe557c0d7a28184660a31b92bf6e27dce94f60d7b13816d0f2afa0c73fc4344472bb6f51eaaf439244cd197c2280660a31275fb8a0d0137a278ce16edb7a9545a88e33b575ed0b4f29844f95,
0x33433cb58b20bb3da46faa31b8aec0cb2e28d3afea7de7e04d8b017e3125dc72eb4cd21baf14cc542c1b6f5138c3c675e5f015f6dea2b3ef936be1d9418ef315137ae78a08169a936d40c50c48ed1779296c6ba72fa2e23a0fdb1c3e4fe5f9851223d431c6409bd5290dd64db920d030b1c661b9066dc4d51d2e8ceb1160bf26f6dea55113eb2ba5c20e0af56b065ca7ccee79cb591f135a3d6494867ff13ae6a06285aa5ea850bba6217e7b8f96be8d63a37db7a95468f3b32c3c683ce317da4bf52d9e041fdf339de2f83d968ca682e7971c1fb6f5183ef5e1c1333146ed6027d9956a354e55a818a1577f2a862635e04c1fb6f5290dd6d6993b5912372bb6f517b83549ac3942f095f0bb73ad546fa52ab7ba4e885f69fc33f8e1edbd44ef6528c7b835435cd57c1c821c9173cb092a8bb35e7ae04f8bc85c69b1523ac3c87bda3,
0x1f10f7117346ef5c76bbe4f4b8faaf9c73d85b0cbf1f6dea278cbe1e5a7a981462ce1aa1d74d4bf45c755ea7086b075d8dc5d9d5eb8ff0b4c1628ebb15d754aa213192756bccec5cc509b02713f8326c6f88114a07c99d08708f08f9359d75459199208f09bdadfc5eb85db54aa22ecc503203289b0631f75a5983c03d826fae13638fd2d1549321211ee46e4907c48005354396d0de59885887c88463031c33433c51d0905a8b59283da3c659d55088a1521c6708df5457fa37540a1f932da1bcb310b10f9108c60638668a3a1216b7b478c22220452867225c8df4b11669eb89bbbf10dd26e3194d7907398c7cf90f00fb89b8bf5c661363aff0c8689c4f9c8bb26c1e003f1bf5e92c584d9623ad1320bb6bd71781fc9bdb798fbf368b85887b86bcf29a3f1628bb6a8acd660f001febb165486c908730f70fb9968a686fa872045282da2cc25c42c44267218e,
0x1c229fe573ce5ac14c0a31809a818a38f0a05ff1f6dea5513b9031461d768d7c1f80c68319445c45228e0aef953ef3d28dc4e95b0b1f831966dee95060fb9f2335d5198cbabf30464347ab50c6c330331aa55173c87141866b4552404b4198d4bc4b8234196d52a8b2c31c10e0ca6a9506ed17753ced638c4ae3160abbad1fcfb8638cd9f62201e19d39e2868864353092786d863b6dea2659928b875d39af435031468c5d9da2eebe05f862571a0df35775a3f8ba3c019b0fd1f76dfab97a558d86da37db7a8f978e5fcd62a43c8b82ed1b89c4f9c91226c5482ba35fcfddcbc18c703ef1cb345f8eb44c9a3d52a893637c408a503e4ce843847847c9ac31dac503d5a38dd6695f1f40bf0c63eeb5775983d85b08604d843626474e6a82be3e23ee19c6fb6f516b8de2d435418c7d6916c05d3f6f9b956c8671bedbd457a2679cb503140bb689fcb8a9377,
0x372909e3b6f5160cd1978273eb96ca557355f62e2570f1dec873159b112741c8504d2b5f6926862b5071f6dea2dae4af019f4e677f144f1f276de4ccb04e3c5231539ab82ccbf3121fc75df2b9ce44d5c0e9a0f632972001e3ebeedebb16bb9a986f8faa551482849a52385fc0e80d14cbf8932b889e63c1b021a2284a8e3edbf3779b1c131aa1de2687593b6f514a65e4cdedbd457eb273707c220b071d8185759f5896280fc17c1f822bd941af438c3a631275472eb486f1f3cf498a9f2331de8a646c7ddd495236244318f8ba7069383090009ec4b44bc2c8a4c92c4e04f82a4cd1ebd4a04981841644f875d73c6bb1779fae40b68fa033f162a5fc23e74a65a1dcf1d53028c6243aef5bf018d0711a927af6dea22b5f071e7aa13d7a26beb45cf3fd7b6f51f5af81463120dd38f10f548bb1127af6dea2eab3efe8ce0af5,
0x1f3a0edbd47bfb2a891dfcad14bc88e1fb8fbba3be573aa3ae0dc0545377fb6f51a0c2a30a575ef8e720bd1efb1c1503ea7de7f2f88fedbd4aa3dfd05da9219652f84eebcd15140c48720bd0431cfbee491360e6e28bc61e0ef7d2a6701e7ac2e47f6362e249ddd013bfd22bba3be27527547a045446092c6bdb7a8b2da88d51449a129fe560e470bdbbf8e7217ab1c276503c153fd497b50743b8b644c21f1f6de68d39c4cc675d93b6f52a8d1e76659939b3c6e3af0307652dafb66f6dea2d9bcc2a1aa2fb4d6cae9bd598b32d6048dcac1da8156d3ce40b30e7d7e2d8080fbdf1f5b5b2ba5a6b379bdb7a8e49e371ef30a9e76c9aa2fb4d683c33be4edbd450ea826b69e7202a8f2c8ebcc6fffb9e020324c6627ebaff3163505eea47f0ccb127147fa0edbd4609af5662f18ae5ba720fde83a52ab6a04e8,
0x7a5c09cd1cc3f3b6f52a8e6e2b479d996306bec5bcdedbccf9ac0d4337b6f52a8faf37088eed92d9f3d07f2c0c2bbb52432c89cfc18908639f7e1517c186aae76e43904ae6e209defa503cf59bc0fede45c54bbbb8a0222c24fd7aee8ef95e266ba93aa49cdb9e838a06c5fa2992f0771a997f36b4961d43027a8adfdfd64cf2f7f4f85461f9d97f37b4ae3ae6e44ccfcedbff26a89f40a8fea58e13192fcedbd4692b3339c82f47e7df1ea3d90d0385bbf3b6f52a8d2486998d68dc8d64dc4d6029071549db7a8fe5e90e2bdf49a4edbd4aa37ab844e6676b06b26b4219d73d23505eea7df49add100e3f9efed668b3047c97d5dcbfbdf3f81f49db7a95462afc0ee8ef5e86b4a973ccef44856b23fb581c577fb6f51a0acf7e7057ab8430334553cd33973cced61fb4703e2e38cef675495d16549618548228ca3082fe,
0xe40e1070403b313c34ccf07598c5bd71c027936f4768e1fbd512955ad51712747a7a6814637f6223c0d0e6492d40eb15c470fdedbd4aa30890f6063cdcff295af830bf033e90de76de75f4ac4875c82c7d82531d4fa4d617a18e137d86f03fb795c69fbba2c3072ecfedbd4aa2eedf5ecb3edbcebe95058fb2a7df188633585e86384df60fe5ed7197c2cddff795af24316850619fdb7a8b826ce281d784f2a4fc0fb0e31f11c50369999290ced4f48cafe744f25bcb051591680b93b6f52a8ce6bc0797fee79b844c934657e271531b951d019f125ac1ac9ae3f3c79c630baf5044af8c7e08395bfa6a7de6348e4bb0f9d082d00b37aa5516ba47044c6def4f4a7d941da0fed644bf93f04ffa5233f3b6f52a8b5d35f29d1291317918c1b7bd3fb21c1b83ec429f828474a360d36114dc284f2304e4a0ea944b140838de47e1ef6f0,
0x164b50aa3029f13713b29a35f5459d99f8a023fb6f52a8ecc4f23494e7fe3daa169a06a68bef98b3e48688706c14213908c3e7b1b1772302324a27cea8a472841135df54aa2434438a109f839149d8bc2302324a2eff585180217efe8ad7e04f3f6900d985f04cc9190ec8e8bd35385cccff85b8fe0b3885a6c5fe754be775b50305a7854186dee97f7a19ad96ec1480e28af61effb3d98b37b6f52a88adc7bd79b67e8f3b32cc8d23fade64a960719fb3cdcf8f61fc9497146948ae35c6dbd53d2a0a33faa52a872031bffe5335c624b6f3afa5418d0e65bf472fcea89a51c1b79d71a119953f9db7a8fe7f6e40e1070403b313c8d29c9a667462839ac1feedeb8e10e023b6de470fdedbd4aa252ab2e28d25aa3f8f4f4d028c6fe99927f3c7b0c8a795c60ba94704146dee97f3a2b9b96a075fe76dea3fb,
0xc2edbd4aa2972fc849c14898dff66278b7d7b4cea433effcfa55c86e29cead5f20fcf6e763c297e5f992b0509914498dfef669419adb072765324a677bd2967971547231a507b8ea4ff905037279941a050cbfdbcfd53316e6d864dcbd2bfcbcc0b93f5200b785c94a4bf32644e78d29b763d2e23329192ef658f2d9e03070731c931467e1770a33c9e741f9d2fc84c898dfff3f5bcc95336d864b76375feda804f1a625c9c9d52a8c671cd3507cda7a2763f4aff17f527fc8280b5e6c5ad31fd5da163f21a21c50823263e64a1c0b1e9d92d242e8abcc0b402d0abf1783b43902f492c5fed255fd3723e23fad362cc59aed507640b8590ec71783b43902f492d63d5290d10e0d847d38852ac7a5044dca34a3049843d8bc1c82324944964901681fea9546a5051f2434438360a109c446046428c2949c91f,
0x44d12aaa8c0b550b77fcc8686c19113887205e12db47b6f518292d2017d3461957e3be91a95beb8c4f29382ecedbd4aa33b2497e1c14889ebf1a3db7a894b3cb88df245f75f824edbd4aa379faac94b3cb8aa35aa37c9183dc763a9cb86fa56ac62e6e2d0abe41aa9fc02c5792392708988a05913f9674eb186a1621614cbea667441b85b0d30a084bfd2df64f02c7b6f514bc24e0a1c8c6fe99b56064b6b26910ac55f8ac63863263417a59db7a95475fa3b9029e42138184a273081be2cd562b357454606a0598b1c2c868c5f321a21c67e25427624c51e59d8bc1dae0fe7b6f51c9c297e1c134d4264766278637f5be384a9f9afc56c325b9df64edbd47eb79bda66192dfcec74537c348855f3ee8daf9ea8b532d32cc085bf47046057e16638bc1dae0ec7b6f514b94b3cb8a3496a8df244fe3d20b384,
0x305b5d6d865618d2afec7913063de9efb30503a407677b319d5b6a0ecea9473057b9df35037837909696e207decd0e4a744526309ecea95b619ec92defc15f459e48012b4cc4f652cf2e234e919adc6a48831d2b711048699107208c12d8f7b6f52a897e48afc3ee27a2520c2e64d7a5a2b711c5104fe43571b220e411825b1ef45b9a83b29007350b6cc94a4ff096acbff676bf4ccec94b3cb8aa3929b948c1eab71b0d31106ddec5dd9d8497e43918dfe45b2c34d4c80cba8bf14505ae11c4765a780faa9fcdbbb3aef89a321d97555f8d8d18e411824b7675454213d089b47ad34b3d9d196f5b0c9b32bf1df1d048d4fbcc4ae33c0bf9fdded58b3b6f51d1a5d20216d99294c24bf0e08c6ff22764d58bf1527f13d72347b6f52a8a5c93a38497e1c12fa18dfe450117517e01681c6f8d61456b25986b4,
0x3bd9515b276dea551e3d86052edae17eb795975b507a5b65b34e59e6b067d16ffcb6a6caf32d36b2a49c135c6adae98c1af9676dea392b319cd415bbbf65748aa0a59e5c46e551c8f560f71d26c6780744b92fe270b38af9acedff9699f674b6dbecb5515414b3cb88dc962a47aab5149bb8e40845f05e928aefaa2940a0047c31094421d61a62e0d9e76ee91c93831045094577d1c823049649eddd2392705f889941067bf347e89ecf6ffcb62e5d4afd8e7347fb8ea7b2c287590becea97a5ecd5e8eff6e257d84882f989c56546d3ccfecea9545bfd0b082f33e68a434438aeca110b23263e64a1c0ecedbd47b3e775b507a5b61959ebff2d6818ebf027fef6670585c2eb04e82ff4359ef4edbd45b61959ebfb5631d7e04f3f85ba05b3cdf367b92b3d9ece9ed5e18339e9177d0cd2961ab77f,
0x1ed1ef3bdd68b8d356519f6fe62b30d4d6569a75f9d8a12211394922ab1d25f0562fa97fd4e121b47dc61bd69ac78ab1d69a87ce694b048f779952c7506c50d3d61814bb6bd775f9d67e96a06d86567afed583963a0c4f5fe87213e4bedbd456639fdb3cdf073bab9ca272294d507b6f51fd9c10e76dea5512dc16e56b0a2b3d2ba7a2535a3590e4d817b3262a8313e52440840ebf96f54b29f04973563d150d71c5bc296de477c7bc19bfa922070e76dea3e5748f425705d61814bb6bd75996eeff52dec1f966290967f5f6dea55159ddc73057bb5037816cdf386cf44a4543829ab8a9252c32de477c5bd52b4c4a8a8894079af5d4930a8305c5d2c8b715c64121c21a2fc7208c12d8b7aa2a0c9e82c40ba5b17fb6f51293fae61c55170babe4c9b213271192e7724b7386d6889577d,
0x94f824b7d463dcad601bbf9ef4ddbee410f84a5602f21719c85db1f4a5bf71b7f437c50cb0437aa5bb84c4e901a2e8988bcd6827b5920706f6dea295a0137e2e8993563cd5827aa561e958f7f3de2a89b949715c722c7d63f1432c163edbd46ee7dc830274d373f9ce418e1334a63edbd46ca27c8b08bcd357aa4fe7ccb145df6b782659e4fbf97c125ca67bd5bedbd4aa2894d695bdcad60036b2c94563e6bd44f9cf994085babff2ca503ac665dd385a2a56faa5e0cd58f259ae22a37800dc4d5a96196f23be01edbd4aa2d6897c9bba2b1be5ea2810f13a6b0cc94aad029ac8fa9a8397d3add8d1524b0badf54b3530d8f25ca68a86a4e2de14b6f23de3bebf864d5ab763c898325f78677a2edbd4567365b4bc16e5a2b3dc812b01a786d630947dc7523399a2bb16f5b7d459da1c2c67,
0x79566fbfbcffaef6dea2c7bb826f2ba566ffa568b8fa853e7f1ab85dedbd46e56b001bb96f0b3a06ddd94aad5caef6dea25f90f4aee50163cf584bc879ce40caaeeef6ffcb9b89f595179a684ff3b1431faa545a40613e2e81c8e4d64d6937d7d49b94aadbeae55343c39df1ef62c337f6a6bbddf6dea30f4ae6e7af158f9bea95139171ad04facad648107aea87ce7bcb0952c7eac6fe33e2e6ec7d5cc72a6e3584bbf3b564df62352b198904c56ee89880d1763f58fc159bea31f54ac323d29865b63f0566fa85bd329eaeb34430f5c80b88a60ba5b2a829559712b96be86b3c5bdb7a88cf7fe586c4e8b6e41af91482f3a2e314596737a96f6dea252ab4e86a0bd44fb2a2d16f54bc5ad816fea7608cfa905e760a2e36eef37db7a8a0c594e0af555e65a8037b6f51,
0x32b73ce5a811c91d1bf8d213c3ee6a662c26a7c8d810d27131f6dea55144a382129dd1c91d3aadfdccfc0fb987a8f57a98896f6dea5d7e8e61c6acc763ed8d200d597e1278a96d57e2d4199f1db7a9545661a780f73ce667c5b501be57e4d4ca043444c4709bc9f093c29c5bd52c660a8ac895afccb502ae13cbb19ab454f63a56e22090d0db32878f6dea55194f83774bf8c3277d5371c44c48a6af7f60caec2c691559c9a667fa9f724557edf9be23935835a35925f6b734afaa401ab3ef3563f8f4c7de7bd77d52b1eabab99da811c956df9541f755e22f921a1b665063eb1ca55725b8da81678c6256165aaeaae6362ee464460944c7d5164448e506a6eefb6f5138269e12a312397558fa9745444a7df4269adc3277d53ef8898920c55d2fa694bf1f5adf6dea345addb78b77665759864b69a01b2dca8b499,
0x316b4cb487fa95ac614efc8708686da3e9c4284c7ea95799bf61aabc45afdf9b910e10d0db47d388509afb0e4dfaf33fdffaa551eaaf33ffa6bdd8b5a4a9614efc8708694208c98f9928701dfb6f52a8c676bea76ae62861062e6ac476afd7b9fe659c7ecfc65044b4a54a443dcffdb7a8d8cb69006acbf06349cf600f69e598abe2dcf3999e2271443f1c6c68c8c88c1288c7aa55121c21ad1f06cfcd004983e4a41e3db7a9545159129bf6b4b1b551ab454f63a56e220ae5cf33a3235942dac1200df2bf63ea5fc5d77f3163864e80f013377a5f58e695a134b1120130d02eaebf0bfcc5979ead4a331ba18e16b19db3fb1f58fe363e9542cf2add7ac785baca556ae4c7db7a896d182abd538247212baf6c66ac8c915aab4f16f686db3a0f1d34a639ef18954b1f7c6fec755b501a71b466716d4cc7d52b1ef25b,
0xe10b411828151f54aa2c990d10e0d92a6a0d1f146e0c8c8a089c89694e19e07db5fdb7a95475fa3af91c117e44c8aa701ede678b3f99a00ea4f5ff2efec5ca7db196ccc8a633aff2955a745c6a7a96bc4cd5913196ff32b58ef31b0a16bd3f1b567cdffaa55164c868871538f8a314112d33d29112678f54aa3dfb26434438a9a8347c5508c896a000c7b6f52a8c66e340261a6a6872a9abac662cdf24f8ce9ec31177edfae5afad69634805f835649e2ac45996fd4514faa531bfde09cf3946021b5ef2a713c8d25fe6a86fd869f23604349c89c0460ffd52ced4ed5881cc5c09f1b7f5ffcd7997ba278b59853ead531e7ff981f1304ea95446c08688713899f85189d99b18fdb7a8a402fc1ab24f133d803d662af8b889c577fe36beadd34f46744cd5af2ff77dccf89180fa886d763da717baa5bf88b0d55dffaa5,
0x795f535c0dee331247a3f75e8bd1713e40667ec536bf514913a6b23b02d402766267c575dea943bdcb133505ff9f816288a645e2df8a1995d230ef8d69c5bc296de4b3b6f52a8acdd9c671ec323af2930db7bc7a575dff9633e2d2e695e7d7c057fbaadf9f714ed8d7e0d5a2b1913c9cb146bfad3c830abccb5046778a0560b1f6b734af3fd404d5a6a97dd09a506317a7f4186ff328e403a279394743fea5c975b3f98fbe0e550ff30a2955d0cc90cd31653a7fa1b6ce88ffaff34abf80e84d2c34c44805578982e226acbfd5289eaf6d1a0dd2167f58c3fe80b1c074aa1aa8a557d56fcdc96a91584affdbfbfe16d93ac3a23b28ca3055ea6abd55e65fe012955c94cd31747ccae424ea76ac6107cebeb901d52a8cef96c448ad0e51349fb673425d7e8f1b0464470a1147d4904a2,
0xd84acf2ad57bc13dea9
]

private def stream1 : List Nat :=
  (List.flatten [stream1_0, stream1_1]).map (decodeChunk 11 256)

private def exportData1 : List (Nat × Nat × Nat) := [
(1105,0x53100b004320,0x41),
(405,0x4040409,0x15),
(1033,0x51801b113800601,0x1201),
(560,0x212013000000000,0x6),
(1028,0x3001220800000000,0x3),
(1101,0x8016001000068000000,0x87),
(1106,0xa040000082040000,0x18),
(226,0x10100090008000101,0x47),
(304,0x1004100490048000000,0x3),
(235,0xc111490048008111,0x3f),
(347,0x8006001000068000000,0x47),
(322,0x8018401a0000,0x40),
(339,0x450c0148,0x42),
(461,0x12002120000,0x18),
(566,0x85c04e020000,0x298),
(598,0xa0000000000000000000000044a06020000,0x90),
(833,0x80000000000000000000500085000000000,0x38),
(836,0x800000000000000000001000c5006020000,0x180),
(975,0x411421810001000,0x114),
(1114,0x70421000000000,0x30),
(1117,0x41000010d100000000,0x0),
(839,0x60080284007c,0x1c),
(10,0x8400000000000108,0xc),
(465,0x4c8104106800000,0x40),
(770,0x408000006020128,0x0),
(593,0x881002842240,0x5),
(1122,0x41a000036060000,0x180),
(1123,0x8408104106800000,0x140),
(1124,0x200a000000008088,0x6),
(1055,0x8448924106060140,0x4880),
(1121,0x120232460000,0x0),
(791,0x400000000000000010011001100000000,0x20),
(1127,0x85008240270e050c,0x14a01),
(1128,0x85000000000a040e,0x142),
(1129,0x4000000000000000000c180600001802045,0x807),
(632,0x600800000000004c,0x5),
(1100,0x80000000000000000010041004100000000,0x20),
(1131,0x8010000600168000000,0x87),
(1132,0x13428704168401020,0x3f),
(630,0x589981090000600,0xb00),
(1036,0x981090008080,0x1),
(1126,0x248104100000000,0x28),
(579,0xa14082040000,0x38),
(572,0x1110000030003104,0x40),
(796,0x4c0000084080000,0x5),
(896,0x4180000090061104,0x0),
(482,0x91000000420,0xc),
(781,0x8448200882040200,0x1d0),
(816,0x4080000010c0018,0x40),
(245,0x2004284821400140000c084,0x3f),
(360,0x20000000000021c0000001c00000,0xf8),
(626,0x400000000004508000041080000,0xf8),
(251,0x800000000000000000090010b0809000401,0x59),
(303,0x9030000090008000,0x0),
(308,0x2001040104000001240,0x87),
(376,0x120000002120000,0x18),
(243,0x14400000050e0169,0xa15),
(627,0x120000002020202,0x30),
(649,0x10000000000000000c210000082004201,0x1),
(657,0x301202100000000,0x30),
(662,0x8000060086000000060,0x3),
(475,0x8010000000002084,0x7),
(473,0x8000000000000008002021000028000000,0x63),
(338,0x40000000000088006400ac0000,0x3f0),
(332,0x40000000000102004c010e0000,0x3f0),
(613,0x1041020800000000,0x3),
(663,0x9001040800000000,0x3),
(600,0x1700000011040120,0x81),
(685,0x85084e020000,0x178),
(687,0x9500000017840522,0x803),
(692,0x800000000000000040180518090c0000,0x8b8),
(325,0x9001820800000000,0x3),
(540,0x90010b0809000401,0x59),
(693,0x80208021880008000000,0x1),
(727,0x1120600012466000,0x600),
(249,0x5100c18011000000008080,0x3),
(495,0x8000000004c0000084c0,0x8f),
(526,0x80019011068000901200,0xf),
(619,0x80009031980008000000,0x1),
(538,0x1100000000000000004411440000,0x30),
(703,0x8010200a000044a8,0x1e),
(661,0x400000000000080008011880008000000,0x81),
(628,0x40104019000000080000,0x1),
(813,0x80000000000000008110890006020000,0x288),
(354,0x5000000510000005400000000,0x87),
(366,0x104000000008300000082040000,0xb8),
(205,0x8144a1000044800000,0x4),
(211,0x84000000000300000003840000,0x30),
(362,0x5000024c1009203542a020000,0x58ffc),
(363,0x8500000051000082d082040000,0x20f8),
(399,0x84000000000000030047840000,0xc0),
(259,0x1000000000009024006420401,0x7c3),
(337,0x81000080110000809000000000,0x87),
(340,0x100008011000083d403c40000,0xfe0),
(254,0x821214a0,0xf),
(240,0xa600000086900000,0x80),
(255,0x2868204,0x4),
(225,0x10010ca806800101,0x61),
(32,0x8508900d06060000,0x1640),
(192,0x2b061424,0x34e),
(39,0x41000001104,0x18),
(172,0x108000027022428,0x420),
(230,0x401918508865101,0xa0c1),
(222,0x2000000051007008000000,0x8f),
(257,0x82000002021000028000000,0x43),
(270,0x110012100a068204,0x4c4),
(295,0x4000000080200000c8200000,0x4f),
(27,0x410000011040000,0x18),
(161,0x8510810107020000,0x1a2),
(252,0x408200820000008240,0x87),
(210,0x20000000000032000002520000,0xf0),
(236,0x80010000903100000000,0x0),
(207,0x82a400000286802c,0x48),
(178,0x6000160212466000,0x200),
(165,0xc418800906020420,0xb40),
(182,0x208104100000000,0x18),
(63,0x518000002060009,0x141),
(113,0xc0000004c100000401,0x3),
(117,0x4090000010c0000,0x28),
(170,0x902099000b028101,0x847),
(194,0x401040184018000000,0x3),
(198,0x40800000428100000201,0x3),
(201,0x80008001880108000000,0x1),
(202,0x44000000cc008800000,0x3),
(204,0x410140000009000000,0x13),
(34,0x8009000b00129000000,0x207),
(49,0x88018210902100000000,0x100),
(16,0x71401800000000,0x61),
(44,0x41000087c10c020000,0xac4),
(3,0x800008000a060029,0x41),
(33,0x20200000000000000008441481104020000,0xe00),
(2,0x8000a060009,0x21),
(5,0x84000000010c0028,0x62),
(8,0x4c02c0082040000,0x30),
(22,0x20000000000000000000148084893040200,0x13c0),
(35,0xc2084000c20000,0x10),
(38,0x1000070d160400000,0x7),
(43,0x1046000000c000060,0x8f),
(46,0x1044060516c500000,0x3f),
(53,0x8000d000500050000000000,0x3),
(61,0x1000070f140400060,0xf),
(65,0x800000006120a0204100000,0x21f),
(68,0x1046000000c000060,0x8f),
(26,0x80102060000,0x18),
(66,0x2402000e044a,0x4),
(69,0x840c0c5990046612,0x5e400),
(76,0xcc0090040000,0x38),
(47,0x1000090f100008040,0x3),
(67,0x141011040000,0x18),
(80,0x50184010c20000,0xa0),
(81,0x4882400000e0569,0x101d),
(94,0x8400450000004100000,0x3),
(102,0x88100d02040601,0x781),
(101,0x80c060c4248,0x582),
(114,0x808070e4248,0xa02),
(126,0x8a0406064200,0x120),
(125,0x101c092d100008040,0x43),
(129,0x4104c0105104100000,0x3),
(130,0x410000202120400060,0x10f),
(133,0x9040904030000000,0x2),
(141,0x80218020f00128000000,0x3),
(95,0x900444040000,0x6),
(14,0x448104100000000,0x28),
(48,0x14140414040404001,0x40d),
(64,0x91100000110000a3,0xf),
(71,0xc400150242000000000,0x0),
(78,0x17084228,0x182),
(96,0x8310900100000000,0x32),
(88,0x20000000000000000000540084893040228,0x6702),
(136,0x8110920182000000,0x90),
(18,0x4010000010c0000,0x18),
(20,0x41185102040471,0xd03),
(30,0x1551700111040470,0x8101),
(21,0x200a0119,0xd),
(52,0x540020013400029,0x401),
(62,0x28404c040000,0x7e),
(86,0x40e000d,0x41),
(93,0x24000002028,0x18),
(98,0x80000000000000008411900140080000,0x280),
(56,0x80000000000000009511720192040000,0x9800),
(28,0x2400700000006408,0x10),
(45,0x42801a000000,0x6),
(31,0x4a0002060000,0x30),
(84,0x4200470c4049,0x105),
(97,0x8000001060a04080c000003,0x43f),
(15,0x4605041450e4449,0x8205),
(7,0x2130821000000000,0x70),
(11,0x2070c21011400000,0x500),
(19,0x70000011400000,0x18),
(29,0x224082040000,0x28),
(36,0x160030013400001,0x81),
(0,0x4008010f0e040d,0x1603),
(1,0x80614a0106040021,0xc93),
(9,0x844002000f0c0068,0xd86),
(12,0x8031900100000000,0x2),
(13,0xa040000082040000,0x18),
(17,0x8441600192040000,0x300),
(6,0x80107a404a0a046c,0x3105),
(4,0x420043084009,0x1)
]
private def exports1 : List (Nat × (Nat × Nat)) :=
  exportData1.map fun (i, bits, signs) => (i, decodeClause 140 bits signs)

private def stream2_0 : List Nat := [
0xd38c980b9b33a850d34c47859edd76213b48efb0cc2542216faec58c4dab94eb53d23664494aaf24d59ce4b028ed8721c1d85a133762097d244e6ae44b5656b5aeb4512d89acf1555abd425691df70784bc9da2b27ae6cc87809844d3dc46644c1e691df7b3b3fedbf074f501983cada4f275fa15b7f48efb8405fa15bea1b864e699f592abcca114b6e7f75883cd0cc0d0674ee255c683add880f17776725ecc666d11744d6a7a4d58097d26ae80ed82480e83c83a84484884681cdb660c1d6f3f59296f1960adb3b51bfa4253661688487907c744056ce91df70851fe4ceb85743c9e0f9132ab095b050637f842848d8441fc184237d64b039b328844d23bedfd2112f30b3a03849bc2418c2366f9315e4e4b62460895e11367e74963ccfae698fa9c9ade23eaaf91091b0846308d08902afc3dce3ec5cc4833844,
0x2492cb0de229691df6b416709824d9a16b615acec4caba1abd016c6675a9e6e16348efb25d6ad146cd4309b4f42b691f62fbf4ecfcf8cc0659e13205957fb44e83a3147a8c9e0f5b6267d4a1abd016c67548a53741ae32e16de15367e9384cdd9b0423c59c8aab6923de5678db7cbe91df701cdfcbd6e2e9368a44e5d884c15864b7d7c9cd10d981283b3b027ee4aaf47ad5b7f55613344344dd8fbf0548dcd5cd587c53777484c04a0dee17e1148a614a1424a435969552312486f21335f69b8cb03610a5bb1212194658850d23becd98a556133265aa5a092996c6c39099ac04bf4d35039b2dcdea33287b835683c94cac248ec435d8d23ec5f7081098bf48dc2b6ae8506ac68ac9cf411289d9704a0d89acf7bfd9a623d3da6ad7632fa477d9b314aac2664cd3d6392a3b6ad8817632f0339e5f496c4cbf0abfdc277d64b7b,
0x10f566a4364361004cb8464649ac90c844646a5a477d99266751ce71f4783aee4e9f43159a964e649aeaeac5bd2515995667b39a3c6de9eb8caf41c1f1a96fd64aad139e993494d30ef11e26f4fe4df50c934c6ff098dfbcc2e0a0e90e10e82c7373a2cccb797324adc5cf18cbc54766fe9922af17fbedc1cf889709c8f0badb7324dd8afc1a912daf0f896f1afa0ed58fa976d85db6ae46c1cf56096c63da4499232210936424119268d711432b192691df701cdf4520c99256e2e8c889dd72dce6abfd9b32bc13c57b64666049beae4ac3cdfd23bee169682cec04d3409d9c09fe6e6ccbfd5199664c1e4b93ead8498708739e91df70945b844ebb163131df564bad6158d99a68a55793373249ce4b02c395190e0ec2c649a47d8befcf80c5fa15c2a23735742c35656e2e7c4d1489d37774a1c2d2acd9813c5850852452954872548c,
0x1084fa90be4ce826e761a477dc3eef33859d21d04d66fc9ade1492da48d418211e8937647a3dedf2b3a4d5fa824842ccf48efb19a4e1008b673160855c2331242de8bd26ec6e47f6cc125ccb6898fe9f5830324d6cc96f6ac8d9d3bc9b9d772743599a636760f9130b7ad9a5b7e11a1f9b81324ccce12732d9de56e2f373e66febac181d8494c6708709a199ccef0ec26e8a56762455a27d27b8c110b3ae2df5d5ead0b388d1ab219a930a0d90d839e9685bdd892f667ccd1478c7c51744f5dab0f49ab9068848a5a8a599d6e2ef707c999ebac1816f5e456bf48a5bb19ccef26f9997659d8911e1570a089f4b041e01ee42d1b9ab9ab0f8b6eb8c836340546899613388f333dd892f667c4d147ccd58896ae3d246c04a210e7436c234c6be6bcccf48b09833499e030459d89216abf499218cec1d6a39ce3e77875c5bebabc5359c468,
0x10a0aeb76251c5212a90924633209e454a24575ba71fa2bc3fe1fad2b62ba6e03fa2b6d7d93312f33a12f6bea2f86dd5f03fb36c324d23bec97b3ad51bb278565ba3d2f394a25880c9b572547685e91df7064dfcb92eb70b6c989c23125e4dca092e6fe85b7d88a9d637f612989baed9d32485c2f48fb17d81fb3b3aafa53666a412be63d435335465f48efbcbc235e61e079bb1b912eaa7f82462444b0442db28945bfabfa41842f7d3b3624bce91df77f31cbde66a6e5e9d9afc23265f609210a6ba477d9d21d81d01b97a766bf0c4c8c935859cf65e6f97d5fa46495599196815464d65865e05519346686f128924a5519ad8024881403e6d4824841bccaf48fb17dc124244211a642daf11e7406ecd7de9d9b6123d0e6741a477d9d81b96cd7e1899567796369257a129ee866ac698fa8761a64cac9433bcd8248487f434c,
0x124b73acbcca0378749a60cb3902741ad38c5d9b818fd46649a477dcd67ebf42bbb859ee15d224c198ba066eaf3f8dbeaf2785edfcc66b3f5fa15ddc2cf70ae91289c1b46ef3b6da48d3907fb814545ce92accd4037aab09ae715d695d496e545414d06ee9370db452dd3bca4c9837a56c64872064d0729cd86dd6166fa8b9d075fb0deec76ef14afbd8fd19d14a16314706e5521266471c22a13c53a0debedb55386e3ecbc4549c8a7493c4b13c880638660f70fa9471c78b31c4037aef56429cdabd19d3541922cdf5173a0ebf6649a477dbac424de0f736f075c61fafd94a1631473e819232f11529d2a711009d2a50ae554850649bb19548499908a9f894e84f324d23becae9a2b27779dcd315eb3fdae715d69921dc4ac58c54af6209bbba7ee06c6b9c8ad7284d6656ceb10934c83d0c7e8ce8a38a40ae8a519788a95394e88804e9528572aa,
0x22626c20c6f89112c9ff7c6b549f99999d0582234f291d5fa5fe824e9c171aa696f18066c5136162898b87ddbd140f34e18414e4bbfd2898f99506f25f3d8d10a0911b11ba0729e33db9aa1ed20e17bb13b019915190f01af0511b024ad7c299ec47e9e720fa8ef4b4340144d23bed1a00e28896868060c610ef29c96b9930de7b1e7b1d3d10b2741edcf6851360736b4951c7d2d35f6fa8fe94feaa361eb79db67408f44603784649bc35c1d8c826709f0a225f0a26ec59419388488f06bb728f5a477d9180de1190dd2cd379238dd86b86412f93384f91e35a720736afa8e3e5d8fa94f7f4ea9dd1b188bce8d1a8c8afc60cef2934c32692a326c0e6e73a8cd323eef3ae464d32444fa4ec2092e6894761a47d8bedaa91b97ebcedbbb159d006e52138f9931b831549756698748424479b90ec6b86f13012e8500ec352392485183bd7da6326f077b9,
0x1a61d06786741621d65041d6d798ce27a4e91c8c9a4c96ab3b27d7ee34da89f49ee12eb53d2160d23bee2344e16087e6e06a39cd5f071a69bb486df56b5593a0f256ea23d6143e2e4fce4b59c2ba1a6d60215af219d75ddef14d3dab09af91be4941f390fdc1d67185bce2c1a47d8bef661befe073739abcee7d5119ab34d1efe6d21b7c9d6eb2623d23bec565746e193ace6de2be7bd5a421633bcc86a23dd8bec8492f1944e821a4d84d41d085e98dfd80856bc867477ebb1606f762fb0dc2dd6a4511a91ff922b3067a2cd996727257141bfcf63354840199163eeb478109a7b2be944245c41c121e96dd80223212916441b21a44d81be2444bc9ca5938c38d0f815f20348ebbe44ea2475f6338d30df26c404447a90491836433eec5f6979090c818cc319f96d7f7fbf31f3e8e2b9147845a28eb0f60f01370cab6f631a41b2,
0xe7a3f2a6978c84096853a13388cb43afb4f20dce893e93199388688c88c1536786686741624f2d1ae1927aadc8aa9f5bb130fce626b3ae61445a35277a630d739ea9c0925eff01dbd50a52796ec48f084920153d26eb54951534c6d3d23be419e96b05128f6906981bb1f7d139a7337020388cc9096eaeb45bdb715aff25f6cfc581139a718bb37033788c967f1b757aff3a8acb78bb34f916a90711e91df6623f9f8666a2c111a277cd1a336038157d4739a5941cbb0d5a6e834badbead6eb27c9f9eb0930e79d2eb48fb17dddbea2cd6757d33baea34f1bd1bb79f1980c8af5e12a13297a3c2abd23b15d56a965ac042b5999d34f75d1a348fb17d86f67039b57ce6777d43ea2ec356f9bba1ed1a15792b9d93edd8722be746421225e1d62204d863e1d0f9eec5f77f8159c5ba8af9f6eb4c8c84244bc3ac4409b0c7c3a08d1afb664,
0x13185092f23048c142d7db3a4091300a133c2741190a16bfe07f628860c6117aa2923523c26d3270d70d76ec7ce6a435c8b498d024979183d52460a0235690e2a68a5bb7d5b451e975d0f0f5b6a5d5d68511ff922b7a2306cd996727258f8df09249d438c38d0f815f2030f86c0d2bcf69ff028333a7d8278d7d91e34e40d66e040696951ce6af15c7c958510eb8fe1123af04883476f39361dd168d493186ca9521a23223054d9e19d09809b348efb46646a3707d430f468c97ac2c9b348efbd5edf27256d75655d6a9e479a97c89f4e85d6a4511ff922b3065fecddcccb0d5a4a37f9d100f4907b73d6d0eec5f6194c0b9e85101b7e76ae0dce89ab23e7c429a296de4a4d87b098c9fc4f0a0c4ac478979183186875f6cf0ce8478479bb126026c24a4ec4f427826cdd89e96dc967807b0839b9d734d0a6efeb8ae4a2889e460cd25e761445a3524c61b2,
0x4544ea47e7e814a7e246a7e4faeec5f7f592baf9ece89d172fee3e0d048d4529f5d23ec5f7c1b5d2cdd9bd4aa4255b4ea3dc3a246a5202c66e642e2aae0f762fb25e4e86743a224a46a1ec2909bd0b9b98aab83dd8becc68ff33a465e25e0546f06886b92d8e41deaf0450ce10f93d7063b56a8ec09d0a933a1521477eeab0aa4f0c40458855c83835da520548544a60549a7448d4aec80051c51da82ca5c5548d5a3d8520528808ab8a800ba0069660f31682001d169a3426f7075782ecddb9ddf517c24a8a8299ee6eb844d9a3dc588aa84c1a54c5a0d043e1a455074bc578778d769ec4a8a8fa925b1acb0cd69531542a30a1693713e5aaa19a1dd8caa424334919f3da5c8fccbb34245199e01360f87a60689e2e67ac7b0d73ae14faeef928a120faa87923afb1ae5a4bb15e1c511148508e80e893e93199388c88c19e19d19a058850b7628d5e730645c3521b2,
0x3ee6e37f9ec668cfa8b337669ef49dc4b1f69c579ed3c10fe10438d21a1550bf691df7728a737fddf5166fe86edb3f49dc4a7f0d38af6063e46223da1d8a78ed1200d10de1361c83bd590a385f90020f1482b02a22aa54a83f4ff106079900347b8a409e90d10d8aa8a3b47f07990289eb63eb9c0af062fc5284d9bfb9c8425de52ac9fbe91df71f6a29fcd5150dcb67e93d95d1ee1fc34e3491f26dfcec583b468c7784803347f3705ce1d8e0ff7d66065e6641541dad22a05468b83e0f4b40b11059c68aa876346b8b18b285f8fe90485384fa6d50383d53a22013a74654a2aa1aed2b02a671a19ad46a2cc2be3fa17ed23bec7e6308135cccdc85777b3f495d1ee22774a4d8af62a78a9bbba0cd34979ec65d877972a2b3ea23cad97386baf6af107390fab3232f4abf5d0546f068b43f52c446a1e617e3fefae91f62fb82f0715b1b5d2cdd9101bd7d613255212,
0x8efb69c57ef481e6e5049557d80de91df63f319fc0d4d4dcbd3b30dc3c5898a85369a3bc94aebdf4b2159b81f512b5eb0b1a657a34a77fbfbe78abcdfe086874123069b66eee9ef8ae75e2a91af02bd14aad591f3a4ac402f3b8b16bef0af14d3c89c773ff067d46ac4404388366425e1a61d067467816215c4f6db8eb41e2b9afb4d863e1d0e0f57117095707e8acaeba5f7faf1557af7f7623ff7fcfa3b4f3c51d340b2ccffb7059dfc6874d20b848392aee7bfa477dfd60f34882cf39d6706611c9b4d1fca48a333766923c03dfd766e37c96f665452f4460ddb3fc7da7b83d23bec577707d4ba96f391180149b81bb74bb37ccf49ddd688f18898b913bcee290483b42fc8a9253463a271a2aa4164341ee83f5d18ac0aa85fa1274482c8683dc2fdb1f3dc5ce1d8e0c5fb48efb83e4a2fc75cef34c7d4599bb7a4ee2562e3da22c1fa47,
0x3aeef3c00c9720a67b3b9eb495888fd0f9183aab0be4d690fe6e1c7bd4eb10d9eabb5232a564752012406a10db488855486434d1901944ca4ce2323acd23bec56fa86e17a8d342e17a2c937164d23bec0f372824aaa263ec454eb0d5b7d3b33f8164d592b6dd9568a3e475eb9ed6a8a4fed3d1f31484f1c59345920b10d1d48f1957cc44a6223e4824f3a46e30e34e8c5985a06ac780e208403d02c9a5c8afd4ceb037ebc7d8b10d37cf1548d8b1c623ee347212578258e1fcd4f5827b47b2e4d158b23ab913e631145492b087511f77ac00b26c0d2bc5918886f3dc9581859348fb17dc57cec588991f824162370a7895300870a3891212ff15b949091720eb0b2495deb1c2c9a4d8f05729c80eb3f014715520014769040fe21a21b1551366b303320e610e69200e012279c88198a049fe0732d54ae7fd9c99ba1f164164d35753778eb6acc2709162d,
0x1c83c10e06c7d699630e99070a48b18a50702a347c48a1a81c0d22a222484a8f762424978c72a72621150e0698ad32c671e0f09164d23becd98f9156523f7745ac81a32c1fc7a8e73476810fafd761737a962a85e91df70b329ecfe1d6a0f36662062a81a5794f9ddd38e3adf592bfc3d576a294cc90bdcac5003ba546f1ffdd8bec64884a04934097ad52647fd3e19b89c3eba477df5d6a9158a64a6cc257ccc9e051d457068af0c9b421b3d510e0a542f48efb5fa15e4f0bf7e6f53ab3b9e30a68dc8392f9d1dbdfd23ec5f7efeacee07a3752fced5cd590be2bdc025150a4fe24ab2c7492ab3252a3790bd23bed2e8d9a4a5264d0bd23ec5f63b5eff15ee04a8ac78c5207a3749737e734c69c34eed8de1153de25e1097bfa855ba3e41c0293265aa929957c0e906f2554e6f7f48efb91fafbe6ac1bd9fa61e2c8c5c75c4584023c,
0x370372d9fa4f67f0d24e8ce3013d23bee462f5b49b453dd2273be090f4bdfebc2c0f5384d8b8f18f887e65838a78792c0af97d6552422284dc91d9b84c27ac059b88d7607ea7d23bec579384f8af700929cd98318dfddd206870356a7928b23483d54083fe1bf9c27afb3905393513826e0d80760f96b2c229f65549247e22a13c48a270d7da6e0d80cc2610d86ec484a0d09789f2d550826add8a9e043bf1a949782f91090c70aded3ea988b09b591024e29f51595f251647bc7aa0de13e7cadfe03b14a1c0dd890941a12f13213527c2771380b2691df66cc7c852131f98bba2d540d2d3194d58192af925d7d6552284dc09ed2acc8379f5d23bef670b3be4e2b5bc3689bfd78af70e70539b3fbac0d0ce79c700590fe217ab39dbe39a5494b50b598e999067067348a88811f0b5b76242431cc709884405a9be716471871a2d42d61c0,
0x29f48efb37a42b7630304dbeaf6fec3eecd006ba477dd6c8a5c84f06e413d23beda88a5301129d3bf691abc1b95d8ae0ec2624720f20fc055411bc612a3ccdfd23ec5f7df8d60ab460e1be61e8e455ff1dca704eb7fa977a9c2645498cdd688f3d2079b91bb6de091c89181f60577b34839ef3c8e8a20adff9265860d9b53e91df7ef84faea78bd6cf916f9f31ee00fcd84f48efb538b22df3dd1f23e601f039b32853e91f62fb44fa5170f400f6aea5b560b2692dd6b6efb08ac8c08344b2b0b53aaca45704d92b98658e286e90f7465662b02987188fecc12e2056c82457857c3143e482884056441111b8729f762fb54467422624a25c65467e19288f762470424e39b3d2c41ee42004e9833493a338c42f4b78c00a5d19a49c614fa134548bd6f8a7c813d82444aaadcfa67c1efe91df68a8bf5762b32630072214429,
0x39621e221757846c348efb7fe3cc5ca1929b8d80f96dc680dea1f778bb8d690dc8eeeb0a71b0d22cfdafef3ac14c377aa219043fc0d0326464994341a47d8bed740c528ffb3723ba65cb00e8cc8ede77f814a4840ec823426c58c35ef1f2d23bed8a974b6f76e602b37a28a1b03723eefdc1cc506c37627772c03a151d9199791799a30a20698fe434978ca5174aa746d62134aa529c1650d86b765fd133def241bb0d1ed04d12eb0fbb602192d23beee514ce43c7378fc1efef646cdc5afde51cb0ef9159138fb113ab450164d23bed8b1bb1eb8d9a96f28e58878885d5778bfeabd34579dbeafd8c6b7f824e1d55131bfa477d9bd216b64b0c9e62e53acdd5f0ea8570733aa2f367f3723703b97216ec557fd23bed741bb15e1362c62a4c08fbb53c83c13ae9c52b21c14dfc6356fc1270eaafe8898af8aa9cbb0c63f6dfd23bed1fc7370,
0xfb429bd0662b5b258b22e51e62beea75d37164d23beddf6a214d591df26e7fcddfdbb1800dc92376a8f9720aca3859348fb17db7dde2c8fe9048f58340afc946c3273666a41590922621e5cdaa2069139a99688f27d537f7b06dfdebd8d6896726fc7596212d822aacd5f71f63df7b7a60dc6c348fb17ddca299c878e3f357d6822438b9e4e6ccd5089cd48796a63ea1a0d23bed0a19eb8b24955f2121b01a07ae366a5bca39621e2217578459348efb7fe3cc5ca1929b91c0f96dc680dea1f778bb8d690dc9d60eea71a0d23beda698aaec57b737a238372039dd8f97917999007408e348fb1a5fed9f3042f062862a314f7c1d6985812c8fb97c8eef3e0d2f238d23bed937ae366a5f16bf90bca3961df2274dd10112ef0870425a477dd6db57b265b513be1bd2224dcf3172a1f76f24a1c59872d21be1b941f8f06cbc8c9e91df6360f5c6cd4b794,
0x340631b034e34a81e39b92bb39601d728ecaf9b77d462aa78d06b6c6c15f0ea857775761b0d5ccdd5d9bb056af82c811b0d23bec681b669d026e4e5807476dba2f1158a88708d195195873068348efb6a2e3ddf20f459ff36919b90adcb00e6e08ec77a7afa31510e4dc8d0688c492b06f06834e2ae55c98ce2387adf30687f0dde360fe9048f58340afc94821f11a905642505cdfdaaa233ec4211a6625f523eb44411a477da14de833d716457e4a3615b8ba4cd99139e506c348efb1b03667ae79472c3a0442f38d8692d728f306c08e1bb36f2ac20114eb0929ea8820551b0d7f8636f3bc9349125691f62fb30462ef3d13e93dc3ee3723accd9d03d5517e743495758a826471a4b9b8deb94ea361a477ddca299c878e6f1fbfc2656e2e6cc89cf282c9a477dabd34579c59386fe90495557a2640c55cd2c669137b95f5057e3fdcdab87a47,
0x16513c691df6fb8c59fbbca3152bc8bfb3720392e20cfe0eb107a47d8bee9faf87aad839d2aee8330268e37873015bea3d414415f1b81853970d331f1080c810d2962a80f720f7de4b84b9a477dcabfbb4e18401d2e6e46f5fb44abcf71bb36e7584d5a477dcab778b58a5a469ab8cdca0ee580725cdb9dd7c94f2aeec5e2986bf762c229080c80ca25e99899c48d0f93340909e26a53e873ac25cd23becdebf7955bb36e495ef3acc391513fb6025f23727d43bcabad3c7b9080896025f259925691f62fb7d874079457feec5845fd9087bcdcbd32aac55dd6038e494be54f9575fe1eabb514a492fdf46406513313386a091935092b5cb056bc94fa1cdf0eb1ff7aa95748efbe1abf259546a67c6f44b3cc1a03aee5cdcf72101bb11289caf79221c2346546561cc1a0d24f9ec6424af87542bbbabb4abbcb9bb1637610969a019d0ac6c348efb33e,
0x183691df6db1c986351a014d5f0ea9cd24a2bbb99f16f1fe04dc0ddbab4f61f4a3b182691df6b9e5c213741f51bc1e468348efb42a0c681de6086ccf5cf295fb964878b4b4405ccdd3377841e91df75b6d5ec9ff8dea6e798b950fbb14e42a1c5ad21842bebec6f86e460449e3c1d791868ee609a477df0da295fad8d4de868348fb17da0cd99a29eb9e51cb1dfd7a5a2179dab8a39ab1728f27c5c3cb43c3a631a0f48efb1a077f5dff8848f317285392abe8328e37272c03afb23b43f6e69c694e814f53bea5c683dc5fecd38a3b51d9121e509ab48efb21927f726a879bd20dbb36e51c608893dc3ac41eb177ef080453ac304d7f82ecd2ec3dc28e44947691df7ef3cc14e8bcd9fcdc9cb00e774765e6218aff769a3ac22976690da7a103f73fae95162b7308396f14414530a13c1dca3b762420978ca7064349d14a9a76b53854a,
0x81a6ec67d5e895fb79237269203c56080591d464a1eb90eba477db6dde3603537a259e62e51046ddbb0d7373dc8405d214d132562e26a8a9d334f1fc7428b7f8839f71ddd70a20c1b6b2b02943fc208d2aa08c95306d28828adaca234738741990743762328b5a5fc190d27452a21dad4e1528b2b6bd7363fc254a48c1348e026af9ba0c82355ff1dca341a477d8653017418a91298f79274e3cca1da4bf71582cbfa5ddaa3e6f0f20f0572bf0155046f184a95f20f48efb6fa0deb0681df4136689b9f27159043f92d23fdbfa477dae796e707d407be91e5ffe744a34eb9bdd1046ec4f5aabeb65efb8fb14177c57c26116f7cb14dcd168a4fbb34a208ead3cc118c98c06ea83bb12101904c84cc1ba304d23beda28f5aaa252262bcc10c1bb304515e18d4cfa4a34069502af8b37d4376ead3fd28ec341a60904509845e5b052be78eecebb13ef,
0x7dbab26dad6ed26f50fbb1abbfaeffcf6474c798b953731f15438b5a4b8cdf0c3b8e8fbbac23ae91df6c99bd43eec6aefebbff1091e62e50a6b518b929b939601d7d8924395593d23bec96324b9479829c959384022d24d743b7653d5ec143e5fb31c3eec6a6e5058b51d772c03afb10c97193d312a2d4e3e5ad34c55762b6ecdb9acf71124d4c5d152490ce98929a78fe3a145bfc41cfb8eed1851060c4f05605287f8c9ecdf964247b8dd9081d78aa255e89c67cf24438468cacca8398325a477d865d6b66f50fbb1abbdeca6e29ad44959375d23bec821ff8f31729d76b19237a87dd8d716b5171ad275cdc87c9cb00e77db9be29dd76b6138406ec35ed7a477dcddbb0270406f5d71a8c9691df6eaba4c5429dd8af6edd92537a359ee2258b89aa2a4369e24a3a6fdcff45c1cfb8eed1851060db595814a1fe3ae91df7376a2,
0x3bcef873eef7ddcc000ba6b86f88975d23ec5f6b2df757ac8b9b339e2793b26d482b3c815fe07c161edce0f01a988ad50870dfdd8abd692e6874d50d4c7d4f98cad27961959c314028d5109f680ba89c8957364f48efb3d6aa898af44a8bb26fad0443582c37815f54daa2fa459f8ce926b3d8a78f95d8d60b2f7d760d93d23beff6ff78e8bbeb0d4de0dabab17d22cfc666b3d8318a7a9e2fa477da15d4d99eb9e51cb296c9d7f21e2a272204dd6ba2fe76dbbc66c8743833ea498fae74cebbb1955935ca78e7d23ce6fced5c67cd59d7e13ee43ce598ce9993d23bef17fb37adac82110110a103af491b0a2f372aef9db669db5e98c9269cdb77a2c23111482348efb81a64cde86b8b77f5d7290e1108f3c2c9e9043266b8403dc44e44b27a33ad5f4a92dbf386e411b43ae57ed6715f15d5a1e327a47,
0x3ecdc14ecf5a4374d23ec5f6af75e372b0c0f77326a953b2ad186e8695058e146085785157a94612e0d40d532a2471081936ec606e50e4c4217aeec62a4b8350cc448c46446c918998978ca5961f812266374dd8d3f4698cd7a96f026a14f8e438aabb1963be95fdc8412f81230885ea748c86e9988cb3687a78f932bef326d23ec5f6053667ae68a72c794a5bbd103ced5c51cd587c537e5bf617e01748efb02d6db537a21244a44e94d4279805d74e63d2f43ae94dc84b48efb02d866e57772c21244a44e0581748efb63d728f300e629372121926ec8a9bd23a25e0b084b76229b4d3153174952edd9b73b9353ae10e2a4925c68c1aa664228246242484210308266254b55420c535f6cf0cd04b4611bb124c26625455a278d64063e24625cdcd81512913a5305ae522062ff7b581748efb74e63de4b17fb37857bf80c96dda69d59eb333a3702fe,
0xe2b5728fa92f8bbbae4c08e2b62a4943c28f48efb2ddbc29e8f5b8e58a6f6125448039b921f79db651cffcb6c3a9a47d8bedd398f7943cca9adb6aa171a1f16979bd866e505829ad22be5de4bd726a24f9ce2bf7839080ca40234e3070dc7e4b76f03bc3e9d4664518ea0dd26333528114054eb0d16a7738ad69c60efcb782c271cc9b48efb326c5a5cdcac382c03ddce78e2b9629ad22be497af53b73b93532a49f796b53a8e8c3449f7b2a5bb4454d4e9ee1f516e73da458401926885a457c14cc7d792d976e7735c539c56d493553da319525c1a8654662236b2eec7cfe7c675f65a79ec1aea6a7762c1dfbb4612e10825e328350998cc56524681287c99acba47d8becde88b080324d102998e4a64cdd9b74c635c479ba1dcdcb37fb5a4dad9e674efeb9a77ee42032871464daf545d82af1fbb14be048c22ca464994715a47,
0x1011fe12a52427d4103fe2c841ea9dd50bdb6e6b37c69e3f81748efb77d12913a5305ae51b97eddfd23bedd398f794692fd9e62da454dcb860702bbe776ecdbcdcd642429b1734d1d334f1f51bd5172530424a2881a677f48efb77c925b06cc894c58ea87ad24d67e48379016478277f5b571212e1e814eedd9b7539add61a78fe05d77c92d40f5d0145e0ea8340c54c5949e3cdcfc9e41e08591de8333af102e91df65b05e005a93667ae68a794ead7e7977946b9451d53a47d8beea4752b62738ae19bd32dad1ded70ad8d6c6321d0e94353a79943a866e89029c94e2b5265bb7835e1c532e5377b0786a192a2470f76279943a85af9121b00e2b4750a338ae58a72533443c3a0eb9e61d712e53f79e50ea6bf818d4e668669a477da1e21d75c0e67c6e59b3a0d23ec5f70986f4d68714cb94dded7067cad8d6df93190ef9087407,
0xa273784bc160c93761de6e61d772d583a0e325ac348e91562c7b29b9875de0e64c325bfb85d5e6b6ec85f48efb77c0bc337219279485f87a89488129f9db6b9451c325a477db1ee9d8bfd9e61bd3889cf71130beb9670d12913817c3d23bed8f74e3cc03f0c4ffb85f6e776ec2123ea9b9bd5dc5369a62e2f492acc9a9d62a7f1a63a6a2ca20c1387a477dba03154546491d0de20b12f0beabdefb713e98c9274c661d702e9af96dd8c54efe91df6192fa77f5e435b472c3c9b92e57ef5fa47d8becb722a1c21d1bd3bdae1ad1ad88703a84dc8a30199f10f48efb79274e63d6d1a4bf67985b9162a6e46f0074bc166bc0b71cde081bb35fbb16d5ecad337d79871d30a6d24279290cb08af0a28b2123fde0eb5a5e5a8ea11429b2a314d42ea89afd60e5c81d41b864a63c21a2c8d63ea548687535f6c989a49c82782c9a83,
0x3fff7526e0f1c8fa9dd8fee96d585f076937a9d23bed0b53af3667ae72c794a590e93c3ead7e79c9ca33cc7f96e3f81d06bf762881e76db5706ed59cb3eee1e817865b85fc8fb2d7e79219ee10f762881e76db5714735617c1f74decba477dc0bfff667593ae517e75faafa4fd9c33790f0f48efbd7f0eca6e50b9ac789bb15fafd23bee1321737a85f48efb72cb28c91ae92dd8424c34af3787d66d8fb0f125d23b2e92c8be9a1da229e6343a212d2da5ca31825da5b5a7a9c7db48fb17d9adfed55fb5d03185caf3e324b78eb4a3db5a79b80f1691df70986f10b8f125c64a0b01688c325a5f8b95cf92d970583c5b8b0197e2e53a773e4b94df58d0217d63dd3a173cc038c9524d7cb6eca1c5357b6b4f928f925e0b0c3ae361abba9c8acaab818ecad183a83c45785145197ad975c807d880901875348efb84c,
0x511a477dd54f564d5e899530bfecdd8a20b09cd0532c8929872d15c7d73f99f54ef3eb334a30ed77c1619f25cff4596c524b2366fcb8f97b2ce0b0e4037b1961691f62fb9f9ef223706576dc1621d25daa0de0da9f49a90e79a98a2348efb1922da21c2ee6867c7f8137685f48fb17dcdf97e7bf617c3fa1b871e17d85c849acaa47890e9aa0a20b08a331f5ccc2a748efb2c23d51191308a5c9cb7345a214d2f2534a59f1cdc0b0b5b7058b109728c25914b93977714d9592fbcd1a8b599ba161691f62fb613786a47cc6a628cd1f619278e53b6cbe0cba6e6314cd1a4a511a0795d82425a7ad55119ff88ab6c3edbd52de9efe8c1e581dcd053476928f16fee04648cfa2ae69e7e5b5854bfa54ebbdf59ff88ab6c325bb18428223de7d66df065721a1d7edaa1234bbae30b5335242faf1c5f8fd87f9b99f39a10f48efb,
0x1a6b6fcfba9bc1c7a477d81c4fe3456025f6a969c4bfed85c5bc8f720a7725637075859d4ef9fa562a62c9bbba456c7438ed3ed2375ca0a99d424c988d172eb871accbd20e5c471d0572a27a2a282ec5667839c71c671e97b2cde00bd106a0e58c86464da55453855c83885058c528440a80a7429509d4bc25bb88d20ae5457c40454481471ef04b76dc162b4573c4bd6e8dcc27196315120c41750c1b90e332617c38f4c98ab8e314e14a54838f762ec44984cd6aaad3391c6504abc71eec5078b10a510a0810aa9528529d88930998991570c9b5c41ce8b285e90285eb4bf0db1fb0ef3762aa9d23bef5ef59526cd1373b27939e5a90c60a20b200fc5bff6b5797d16e2215cf979b7345e234e77ebf762e707b6a63c06a895d0e8c637627d47b8d4d2bb5421d164691f62fb2da5b695d0e9aa1a98fa9ce00f7fe6cbe9fc39695ad24959e6a0e69e7442
]

private def stream2_1 : List Nat := [
0x2f03ee14da6a4bcf9a91bb34a4489c09c4460d7d6025f6f3a374549d36edd86f8d73ee14e4a6a5f522827ad74057b153aa1f94dce378c2aa42e4162c6274d03ae63012fb7bc81bcec54305cb3f2182ddb9ddd60db19e40daaf62aa2cdddd3966d85f071e4680082c554305a58c58857086085d919030462bbc12050ed5ca578488528a8ccc4a811de47a3f83cc4f47fc58c71ed8e2afb4675729c80ed1c6489919100b920020b155647a58c58852885ca8055c2e5a3f83cc4f47fc52071e9dcb91fdb232c62a2400c8f7624f486085c30455455c8002e4528a8ca81919c64984cd055543b2274728c8f5f6d0ccd050471eec49309f156a0ba7197f54c1542e2c0497a9d6f23dc82c177c4225fc5fda477dc176edd93714da6a4a97378449252fb39a41755f45fdc152f058bd4c05e744a3a41748efb37844b012fb34e4160ba477d96d17e23cfefd93762a,
0x26e6b62e62814da68bc0b63df254ba3b36f1bc79ec64918208e6d7b2c3314bbe47a477dbaacd9e6e067477779bb61ff6305a477dabd8abf745f19bc7f96c04becd39439f92da17b25d67e777432bc01b81bb3c11c85caef7e033a29c2aa31e463b45c40a92211029f0af4d92b91e9c680191e47afb78e5b66bb6aa1adb8d0f3714d8a98b9a6a4a8ede7182cd8dc7d6956645e823013c6d8ee9a4d7d7d9210dc0e42720dc6b1f3320d51116af910330a7d48a19099186f060b48fb17db5fc4239b2fa572579bb72ddfdbb7601cee29b4d314586c5c6e86dd2531b842f73d239a12e0d53321231761083821335aa4a8a10d7d23bec608891a71126f0d68d733e69277f2d1d053dbc951c1afbb1f3b5d1b9ada3f498a925ae0fb98a8532f0dbb76494d4b8f2228046be91df7ef27a449bc35ccf9de8e8721b792a38112691df7e746e8a93a6ddbb2d2d7,
0x1ae2db16c23cc4dd1690ee9735a46ccdbf834e0c17bcc748efbfda9cdd8ee63aafa2f8995a717dbf6d7734f3c1c53adcfc8b25f7ada4ee9ede1439961ae95732b0c8a1209afa47d8bed790dc09263058c1ced2f24223048c9debec57a762b8e126c26a1234ef5f627a6c1190a50e525e0af6ac44e84f4cc8ec4f12d84fdd898a5e48501092439c63b91cec718571c24b84d414631d23ec5f73b318cd1c7eab67e031131239988680d99bfaf3d465884065091a1f2662686686744fc15e9dec7638c9702bebec738154d84ce58e47a477d9bc25e0b162986a0f07d36c5b62dccba477dcde873cca7994db1790dc3f6496bfbf967e4b68456be9cf3163773a23ed2cfce91b5f48efba96be462ba840fb76ec9b9acfb98a1a68bc0b62ee97378449ae34423d9e6335a144cdfbc60aa758ab971f3f25b4448afa477de46dd9b7,
0x13edd8bec6592f2108cd1c650f71a6cd04b44a4a00d3d26eb559b93d0779a7a477d914b737869eddbb26e29c944f91c1de67df9019bb00f48efbf3b9a2361244f8be96939f5a63705ec3521a46959008c88d93804fb48efba2f8acc061b819d34668ddffb89f2f423c572da73213ed21a1be64015f762fb8181964bd391371a513ed23bed5f45f1370e7cd01dec348e863e79bc1047dfb2c715bdbed3f53e51d92cd3ef26b11039e2ba5224226f34da7ae68b50c59ef31d23bedafb76ec9b8a72526af3b9a189bc09f1dcb746c45a5b65b44c6248db25f17fbc1635f762979085bc6db44f92f8b82c5a4472f1a29257904fb76238c5b45f4275a4358e433ce000761ddd951b8a548c08c86a92488420106da1f66c13e25a27e25251050825413edd8bec7709986592f6741b6d7d8d50db2690d569957033777b0c7237c68a651c6dadcfc8a6b,
0x11df6d73cc4481d42626ccf5d4b15eeae4eff2fa2dc1a4cd8a6b4925679a879dcd1109afb375cf2dfa869376365440f3b6dab8a39ab0b68fb91eb9d1fe18af69896fa36ecdbcdc5392a2221f36cc748efb57beb78d14d00dc0dab9fd1ea2022536dbb36f3744414e4a63a47d8bed1398e452debfa943a9db543d764ed48ff6a67f02dc654fab37ef5e261877b5f48efbd1a233eb2bdb7451c636afda5d23a9ddbb762244de4a29cef48efb3666bb1f48efb79436663cf32a5aea10380cf71a216d96d39629c958f43a631ae1acb611e6b58bfde6dd78de16936b67a363f80c119d3bfae69dc78db00f48efbdbd3d5eebde3455b2376bbb4da30c6c735033e53bbcb60d74960d8fbb1f3b9a4668f4563f4ac13b413e44c3dabb89e32ce7cb5105863462dc4b33b60c0e5802bcff448446057ca40c7d05473935865b52103b,
0x7bcd99eb96c1cb0f35fadb1ee62ff7492fa2dcdaf0fcbcda213bdcd0cf807bef94cf2337fe57b04f69f59b7e20750a2119f1ef39a72fdfa477d9e62db01d427b86bdbb764dc5392a1f79db651c6ecff5efd23bed5e899e3fb3762c214dcd24a67c6a0efebacd1eb505b1ef35b066bd23bed8e6ccf5cb6079afd6d8f73f78ba496e61f36ef5e263e91df73b57f8b4e31cf2333783da5f67d63404bf3e5f9cb14dcd24a898890dab1f48fb17db1fab453cc1c6a943a72ce296cdc3f73f319617bc537349299f1a82243bdaf07360db09af98fa477da2570d13816798b6c880a1f3b6ca38d60dd9bb36eff463a47d8bedafc3311996e7936637894d96d69a36b86b6509e535f76289529a65eb910297e76db57594a39ab0b68fb91e5f91fe1f0f48fb17da270ccb73c9b31bc4a6cb6b457e8dae1adbc5b537c4483f06bc6c06be31d,
0x18b01b087064418bdd880cd6615c73564af54329ef2105cba339115815514c2d6a7003dd88ec7bd6ba971674620022041c53c1eef7e95815514c29929c09d54eb8c39138b11010029e20e0f77bf762fb7cba315815510114c37c8d1528b48621c399a092094a1555635ec2c7606b8b18621c39be9148f845ac44e94a1bfbb15ad4e1e1042dfdd881f0a918e80d128acdfe0c28899f2750ea4b59581553c42572a509d00f48fb17db6ddf85fcb514162253be0ad6639cc7e94c29fe0dc9f2eb8750ea4b59581551512572a509d62f48efb1a06febc06c77ac64cd66cce73ce4ed49452883182c82fa2dc5725781fcbcddcf1629ad22f134e21d6d72567bbcc68846a0f4dafdaaabd133c7de4252bc2e6b3de35efbc9679d1afb16efe8e687bdcbf7efbc718f00f78d67b2e45f6e5b9a7bf78245a9f7e91df7133d4d998fa477d80dae62d10c7,
0x2ff2fa6d62b24c5580144741667f81fc9761890eb0ca0c800e4ab0cf92267522de2b02aa2045ade20c48a9aea943b04218bd6644b015429870678426dc38c748a86b9afac2cc9044df9de0d83887a07762036641541b2814aa7cae4878763f2b5a587bdc68af8ff09529201e95814c2997bf7f2d54ab67cbc1c694f8af8b30830c19093f3a3f0561a7544292fceec7365bce8ceccb590225838340eec48a8fe032105c96f3a92d6560554a94a7059403dd89fff23ac3b0031b24aa817c90f7bd6b7881ae2b029428a3fc01efbd4f9c585e05a0831090c1bdfa5603f1a71ae2c6f7eec7365bce8cb59583c40d740eec4070750243c6ba97185ac07aa78a7c4186bdd8e6cb79d196ba981dd880cc35790f2576656b77201eeadd18c3815762b05791635c95cf111d80f48efb7148121c372c5b1111a32a32b0e662f62a49f3b4f1fdcba8b22a,
0x689b5d20250fed43b4598923f6faa1e0bbca6226a1d8062df62751a3e17638e47645a4229c0a944f5235122c8992c129868b83ae28e44710ef298e2c4d43a61f1748fb17d9080c84668f371ff2c6519f559b31fc29c1ce6dcd302472daae1ccdc310500a949f9ca5544f6a347c71c1a830f48efbc5fa5126e47b9fb5f424c558021661e6ee3a2c57491443ae7307c95f3a638b62f46c16a056b35823127cd25cc1d30af9c58c3d76a8fa3e8b85eb4e62e9f3f655f30b018f94557d317b498fc94ebb37c9ba639838d15f42f4c28c09f524bb458f91fd80007ac5d8b3dc76a8ff2e8b69247f9c931560021c2446622ec1c21904cec5ea95c5316ed51fe5d16d259b47f9c931560021ce3a9c910761988bb00639838431cf921e92b8d2930f362f762d75afde95d25d7185786beba32c01551512172020f300f7638b714,
0x29b0fc1b97068fa477dddafa7ecc28dc889aeeeb8e44ea445958102705d654061ca6c2e8598531ab51a51814e54617c40e05e9b82b421291282b04174a1a0b05d23bedc51727d4ea45611350afa1017ee8e6e444dc32a04c82ca614db3245b15c41511c78af8ac86410814a8b128fa71045a9b6acb31461274804987dc17afb94c8b5362ca2982ccd5a8c24e0b29e5441544c91511a2a50c5387334342129267532a34d083144a44a0ac099d51222a49a7dfff17c5441544cb4234113902f7624c849850ca1499dd89080c82546af783299c139114c3bdc40c32bc2be190536ccb154a95085b8ac908387bb1e0916530a6c59c308a64a70420274909c1d3822987102bc53662aa215914f2104a7a47d89ce185444a81ae9668fe3f9f4780c3201d62de29822d4da3bf796814f21551f59519808d143a555e7249ce2857f856a2e444591336aef29889a9b13713d4a64b0,
0x1c310a8a60810ac909b83b4dd268b7dc53bca43d4de98039810f15f7bdc329bd38222e922115ed2ce85c553762fbf3e3279943a997bcad1c594f0af855148bca31c90093b3c33a17c9dbcba5a05888290be9663920a76ba92c03fb14c15810229b21647653ca64fbebef5621bb21e7dcaf0b48b390214494c8ac8ac14f3b515448049d9e19d0be4ec21db55a019b89d927d7dc519de8af8b407f90394d0ac9f7d7db6aa30a6cdb2d02b02b42a6748488ed4551201f76786742f93b3efbb124c67a67c2727df48fb17d96616556fb2d44b376860e18a3862462c564b3f3e32695205fc2a0146ed605921aef5d49fd8ac08110b0ac8d25a0598a64a6d1d8875481460518d3a44d777523002b022e92624e00a6c598531c1e0eb2a33111b59748988b1bad5a8c707567b730aa4be5c8a0ba477db4f6de8ed342b59a891f417ce73844d776ea72275222cac1b5298,
0xe8bdbe6d800dd9bfc71c21baa3b4979c923b0dac7644c93073431c33576a6577bcba3f9c922bd47dd5dd885f244cea4e00560a6d47d82c5d248f97e7edb7f61ed3cd247ff39268e738cc4cc0a2f914a1525fe56a3203ea75216e2402982b02aa2026fc3f48fa1ed25e7249ce0eb3e4567d4ea4bfc6403b0350e31ef22e8fb0f87ea270b0fa3c3f57228fcb69a15f07ce49adc759989981448d85286898012595631cef48aadf48a5ffed564ac3ac704895d28c75254a9146242dce188003f858ca3cabd2aa2a220254c16ed23e15e77d36f921e77639aade924598902efa859d0bd6fa477d9eeb76a273067caf0af8d9b4e8543d85348455befbdc30a58a994c817d300580a4d37b8577c3821d644a22e92c76d4c4b6f1d9130a33ea30024c1f70aa0dd0c75da8a29915a0af691df6be9651c2fd91f414dd8dc3826142a83742bcefa6c8b7302be2bc,
0x3d33f03ddfb3777a47d8bedaa1a99f308200f7fb7f4975575a44c7d844aecc54cfa9f3f558f918951669cfa99b82cbbd23becde90acfdd9b33d739652f175f8ce1eb95d9ebcaad14cfe91df6881b5bbc3ff27c5eec5131109abb6b6ac7f9f612b43f4975b6ec75a44c7d844aecc569f3f33e558f918951669cfa99b82cbbda4c7ceb957a477dbca1b337631ee9d5b75a3ccc597fd957d1814a4544d6f0f67d981988528548911951a68922b511a21d660049618e55a453bd9fd23ebb77b3e2b6ff2ddaa171fedbea3000a7517e7248ec7ec730709601f243de522daf1b4001ee67f48efb6fd248b14e01d17b7cdb001bb0e151df243c2a9e56feb813eeea444c560a6d47d7302be71a2982044261e81ee1662de4147cb7f59f5d277e5fee5bb547f37c71cc1f21c2ed8a779c923b0b00f921ef2916d78da000f733fa477d9c15248b312,
0x14d857b48efb6ee99cdc8c01d488988b2b0298bb5362a015ed56c33022fce4939c2264b04a61ce5897624c0c708748fb17dae92ff38a2e7f6600ea5059339b933e5305602bbb66071c5091a2d6554a70d7dd8913116a6c30859ca70a6442027490977a541e750913116a6c2bd33032ef3b3fa477dacb3ef58c7bb378739b53520adaedbe0c9eb4479afcb22b78fbbf12b3bb11cb7d0e0fa9aa1a9abfdaac113eb2250e6b73c96470748efbebf64d01933c98c1643bf1ff366ecdbd44c2feaad7d23beeedae6cce7c9da90565fad149f3f6fc7eb7c4bbeef5129935e0b9c9f7b36832a598cda9cd236b93f48fb17da1e3543533e601e884ffdacbfd25d55d6913112a9f3f6fd6eefbde256623efa8b44d7d23bed5789dbd16624db37067a466819badf473279c72571f6fe91df7766cce7c9da9056df43cecf5d0e9931b0,
0x30a7527022b02982044262b217cb2a8f9ccc89bd23e226544536628be6beda791fb77541665123e17cfded6738f92267522b02981f853622d8a9b8a894d9593a1537a477db771b91853a911315814c0bc536408e2084c578564a6ca88c517cd22eed4d8a805e37630515e7103362be1ea2bc536546cc8e728c108389537a477dae92ff4032e5feea46e46145605302bccc0cc445433c9402cdb052261a871094c7a8af14d951867a729382bda2bbb82eb3e2cdfb69e5fe5110c2f45785d0599df77fde6cce1fc29b59ede16a243cf9570a491f1f70aa3a602ee18df96615f2012931050cf29f5df48efb829991b930079da4acbcb1c223ef2d87773007522982047104261e8bbe9174914ea3be4878553cbe5d7007ddd48898ac14d9f7d5d25fe85f2ff6664d25e7174d56c67e93fbdb99c0b36b4f23cffb77546ba88848f857bf7b59ce5dc898c01d488b2b02981f8,
0x174d19017477e76a8ff2cc7c7ed8a72da1782c00c511643d52a64800529c7dcbd8ed3c7b87f0896c2148b8dda48bdbce31552e2cea440057cf941c254e70a486434b40b11f9862b48d09b5cba915814c15529c46fbb1a6c62bf6ebdb5bf83002fa2254bb759a8b1734e3aa11f0e866d725d85b0ea44204595810215529c1652a546e280454cc8281a477db3e6e46303b1734e0c53303312892234f0c56b8a0c52da34917b1782956645b0010e0e613625709e10f09d4093a93871020c56936b9e5bb41d434f79dd488bdb8e82ccac081267226bb8dcb2862b57d08707308d19589bdd895579cbb0c48408a952a37d23bed7497f8d03f6919b979c0ec44438a12341cc656a6f7c6afb442b142d137752bbe9b17467ab83aa1893b55249bfd99c2891f0c43863a915316816615f10f2011fe12aa651b90515937ea74a80a79daddf4ac0810a607e1d305f1098ac862348efb6ee372,
0x7d2e1f0fd23bed8e857943666ec63dd3a16798eb5c7ecf5e2ad38d24be80384ca7aac7cb8fac5c4da8407bc731655a71f20314062e7148fc0ae5a79981a4888093c1f1f48b098ebd49b0c50348efbf4a24dc9d7a17ad38ca80d731f69269e24c0c0ef8d5f46056222a2616ca9fddef95cddcc5a6acaa3e7600332fd98ebec87a1647cef4d8bb98b007ed4e61463a33c8f30adbfec557f049c31d69e39c47f9e6728ebbeae43aa1fd4ec007fda7ddc500641dec5cd39c7146316606625124469ee3e91f18916e2cea45a059857c43cf95c9fe12aa64d2452454de739a31d2b01e43120431d44bfe3af0c86b4e0a31891663a5b05e07fe5b4f0a3698c6eb68d243155263a438cc9b58a31898eec57497f9c53f6ff8d38439c766215224414a65469e48af39fcb616b1747167522be7c9fe12a738525c7d2b02aa298538,
0xd2dd4305adf76244c458ba10811a24271f5fed34a247c44c2f0ffdd8b8a415981c71989422a4b58ba3ff48fb17df1cde0de9eb1cec736a87b5218e4f3cb6cb20c600fc9b9a1d32ad50d4d93a477de4efad92ff5de55d6efe1852fd0ea57c9decd7edbd81e0beb22536fb279679641892acc7a477df1deb2b6937ae366a5b963ca62f8fa477df1e1e63366aae4e2593c8b098336883c05b0f19ecc69207dce8bcdb4e71f64f64dcb1eba978b93f7c6aff650a95c9ecf5982f6bdae4cc1ce3ce8c527ea25116130bf5b0a489748efb12b9faa6e48814b778aae91df64b8175a44a22c2653cbf6883c05b68fd27c6e6875c63ebbbef67b5a228e5983765998f47cb6e6c05fe9af0f9525565b1d777ded4e69863d4298faf153a055d1663a477da2640c3cd9b276a42fe1fadd95581d23befa6dd877,
0x1aff7e45f9e3f75acdb4e32b47ec8e46623b22638e49a85dd908a8b194ebcfd4a64b0536234749652a551f64f7fb4e7a5127b8b68ebc6b5cb5b25a8e7d45ffbe357da2158912b90b98ffe5d1d7692bfdb006d6fe0a28f3197e47cae0efa4be4878fb8550176fc8b1887165262be7feba91c60c452693a70445a4d24a24c2c4bfd19e18e7f831e91df71967cdd9df47a3ef88458024fd5c85cce5c657692b600332a2f9eca47d471c27cf96c3a3e9803a911749298a3d1f51f198ceaba3f60451eb9119fdafa2ff6d6a273844c47dcfbe5d99d48ac0aab0aef2987fbff442ad89591694ca6c960e92ca23454ac2eb3eddd33bbdd48ac0a61ffcfb3028b310a92f532a79e33afb22623e4dc4de1cae7f5fe600e21452bc1ea5fe5122623e17c5365461f4628cf0e72102511593ff763197fbf622b1c61c7125fc11d2b7a2b4d28f3e4591f3eeff,
0x2a22aa013de9c74de3f37de591a2e573a6eea4ed00a9021551512a50a53a5d8ad526e395c399c9d80a094e14388b2d8cd9494e9941c76bf9b299be95814a1fe20c15f55f4aa8a890b8b314c94e04ebd7a432f46f27c9133a9158102155149780c5117eb2a20114a22a70042e40454616829d54a53a13a01d3d9c709d0a91152a029929d0bb7af48d097e7abcdf96039b08faca4f6b9d014ef1cc161515241554a14a749153b13803873b029b6658ba14b629d38e22a54a2c62ca2d2536ccb148b49e3fa18e71e3deafa19f788ff5a20cc19f44d8da70c733749df1f6472afe4b4437d8a0e3958912e29afa3f36b90b98b97ee28e752dacaa8ac07e3cfbd94c77e734a6c44de7e9c1117e7d1ce6889bcfd23bed9fbdf7eae08f2f43767c9133a915814c29b0c216715029c29909e09d25c23f732c54bc65e22aeff5c719806388a92835fdd891f12d12b9,
0xe69158ff2ce38bd9de680b3679b833f7c4226c097d1cf8d119a208bfbd23becf579463cde2873cc293fd17cffbf4a24f71a216d96d1d78d6b96b64115a873469f3e92027c39c53a477db2ad39e327844d79cd0dc08ab95fe2f667fef48efb6925f41ff8d15ded386e1e9449ee3af72d6c96a39f30eb2dee8bbe357d589a211245655f39b5cb4d314764ff27baddeb98adc661fb24b0018d44bf3feb492e479f36add9bd23befb27f93d72b98d34ffbba5fce4937839a56efdb0018d448f8bf21e4d819649c9cf6a2aba802e29ce2dcaa9215f1ff4a38cd94eddcffda7bffcf2977defaec1b1447dc50f7112d383b5e2454bfc69d001631bc3282f6d7e37efca7693571ff9ec6e691571446e03b4e0ed788457f8d78a66e315c122a14814a7495216ee2c85c55453a57c808440f95403b22a82df4f6ea4e2c44057ca747f858dc1d,
0x348a4b84075a4bb4e1e02db53d9e0733e59ebdd0f966a051cb506b4b359e91df763
]

private def stream2 : List Nat :=
  (List.flatten [stream2_0, stream2_1]).map (decodeChunk 11 256)

private def exportData2 : List (Nat × Nat × Nat) := [
(1052,0x30000011001100,0x30),
(82,0x41011040000,0x18),
(1053,0x8250421082040000,0x80),
(1057,0x80504611820c0028,0x1202),
(489,0x100000000000000000a360600180040000,0x9c0),
(417,0x821000002111,0xd),
(1061,0x2040000082040000,0x18),
(1068,0x9820082002208,0x84),
(416,0x88010021002,0x30),
(424,0x2080a080a080800000,0x3),
(449,0x4e005e060000,0x338),
(77,0x9031800100000000,0x0),
(459,0xa0406401930c2400,0x1000),
(477,0x8402000a044a,0x100),
(486,0x21000020a100002080,0x3),
(498,0xa1000042c100000201,0x103),
(92,0x84406001930c0000,0x600),
(90,0x60420042000000,0x30),
(80,0x48420102020029,0x201),
(87,0x8240060083080009,0x181),
(302,0x40000c00040000004c000000,0x47),
(346,0x100000000800b0000820e0000,0x2e0),
(252,0x40000000000aa000010ae1020,0xf03),
(348,0x8200000082002101,0x7),
(401,0x60006000d0020060,0x21),
(465,0x4002480248000002080,0x3),
(146,0x80218024600100000000,0x0),
(147,0x20210000700100000000,0x20),
(471,0xa0407e01d50e046c,0x115205),
(572,0x8085a4658184000120,0xf),
(601,0x300090026060,0x49),
(161,0x401a0038,0x4),
(425,0x8000000000000000a000b401410c3400,0x4000),
(62,0x81000040a100004020,0x3),
(175,0x100000000000000000e0406001830c0000,0x1500),
(561,0x10000f0b10000c020,0x7),
(563,0xe00064108000408c,0x45),
(604,0x1a0028001a00000,0x10),
(607,0x3004300111060000,0x0),
(488,0xd0000010e0000,0x10),
(610,0x800000002840a0408800000,0x11f),
(631,0x4100000801184000000,0x43),
(636,0x100802470d180400121,0x801f),
(285,0x624000005e040000,0x15c),
(298,0x1080000000000018,0xc),
(552,0x4000000801184100000,0x47),
(47,0x4000000648344002082,0x81f),
(160,0xa0000088200000888000000000,0x87),
(247,0x80081008100090088000000000,0x10f),
(303,0x5401100000014000000004004,0x10f),
(464,0x800000000000980000001a0082,0x1e3),
(564,0x84000002840000030001840000,0x18),
(337,0x40000082040000824400000000,0x8f),
(204,0x8000000000000000a8042844004,0x3c3),
(235,0x10000000000094030043844004,0x1f83),
(236,0x20007400740000000000,0x0),
(511,0x204000000000000000002860082,0x3),
(190,0x280082da0b00639ee146,0x8ff4033),
(167,0x380000003800081,0x1),
(173,0x800e620fa10ef806401,0x86789),
(210,0x1000057910090c000,0x38f),
(52,0x80404400410c4428,0x500),
(176,0x1c0a040,0x6),
(234,0x2120000005a,0x40),
(269,0x20007000700000005000,0x3),
(309,0x1000000000000000030043805080,0x387),
(369,0x1024000011060000,0x20),
(398,0x90443f40738e706c,0x19e4051),
(426,0x80205401410c0428,0x100),
(469,0x18284000080800205,0x21f),
(537,0x410000802180600000,0x87),
(538,0x80010000901100001010,0x3),
(138,0x41408070a100002080,0x803),
(371,0x410000202120600000,0x87),
(361,0x12412001224100003,0x81f),
(362,0x20010000005120500000,0x87),
(205,0x6412795135104153,0x8567),
(89,0x40006080608000002080,0x3),
(223,0x800762afe597d802163,0xe5b27),
(311,0x4010000705164400000,0x80f),
(35,0x24003001411c0000,0x100),
(99,0xc000000000014000040184004,0xe3),
(125,0x4003000304134400000,0x40f),
(171,0x1c2108000c001500110014200101,0x1f),
(12,0x8010e060009,0x161),
(30,0x344a540011060408,0x4e40),
(39,0x60080000004c,0x5),
(42,0x8010000000001082,0x7),
(59,0x8400b01196820108,0x0),
(283,0x144a740031060408,0x3880),
(215,0x60180000400c,0x1),
(294,0x10000f0f100000000,0x0),
(292,0x82c0e08082044000,0x100),
(373,0x80010000903100000000,0x0),
(308,0x4480418106020000,0x0),
(326,0x114000000320,0x5),
(33,0x8408324917040405,0xca13),
(207,0x580010060000,0x28),
(385,0x2000000000000040436063200,0x607),
(231,0x8000600060000000e000,0x87),
(386,0x102000000000000070006020000,0xb8),
(248,0x8010000004c21440,0x4),
(259,0x68361000001140,0x438),
(277,0x122000001140,0x18),
(131,0x84087201160e050d,0x31083),
(217,0x2401700100000000,0x20),
(49,0x1c0000000004184,0x10),
(301,0x10c010c010c0000000,0x3),
(315,0x4081080000000000000048800000,0xf),
(387,0x80089008100000081000000,0x3),
(405,0x809000900080801080,0x10f),
(446,0x88210000000041000000c9200000,0x1f),
(441,0x8010300030008082,0x3),
(458,0x1000090f180400000,0x3),
(462,0xa200000082140000,0x20),
(239,0x8011050100000000,0x6),
(463,0x841345110000050a,0x481),
(409,0x8010059000000106,0x49),
(96,0x1002000000002004000030060000,0x30),
(177,0x8401450104000000000,0x0),
(63,0x2408300097080000,0x123),
(79,0x14109004010c,0xc0),
(132,0x4108100090061104,0x100),
(233,0x2000000000000000032561210,0x7),
(65,0xc0088e06030d,0x2201),
(200,0x3009120902040204,0xa60),
(240,0x3430f80094060000,0x5e30),
(250,0x2408104102040204,0x380),
(264,0x5420000010060000,0x58),
(325,0x100000000000000000060000002020141,0x21),
(390,0x1c00000a100,0x6),
(355,0x80000000000000008611400182040000,0x500),
(395,0x80000000000000000731400102060000,0xd80),
(188,0x200000000005c0000165e0000,0xf00),
(391,0x1000000280000448b14a2040000,0x6ff4),
(382,0x90044404,0x6),
(184,0x84000088100054890401c00000,0x23f8),
(172,0x80000000000044000010461082,0x387),
(258,0x522a000000006300,0x174),
(272,0x40006010601000002010,0x3),
(192,0x91c052101040634c,0x12430),
(103,0x6200000002044214,0x80),
(50,0x1140322070000328,0x148),
(152,0x2800821400000000a200,0x107),
(155,0x2010110404a000000000,0xc0),
(226,0x6200000002041604,0x8c),
(212,0x28000050000000002050,0x47),
(197,0x808010801000908080,0x10f),
(136,0x187240a0409208601,0x103ff),
(158,0x20010000702100000000,0x0),
(202,0x2010821000000000a200,0x87),
(41,0x540978011e020000,0x2848),
(94,0x9051720010000408,0xa),
(209,0xa60000002f000000,0x99),
(29,0x401000000000108,0xc),
(13,0x3a011e060109,0xc81),
(55,0x2100000280800000b0800000000,0x14f),
(44,0x2100000c210000000000000c000,0x3),
(54,0x2100000081800000a0800000000,0x87),
(26,0x90008020802090000000,0x41),
(66,0x8010000024a8042c,0x1),
(93,0x13000307120601010,0x1f),
(104,0x13000307120601010,0x1f),
(113,0x4c28440,0x4),
(114,0x280000202c00002004,0x3),
(100,0xa0100000800f700bf07f956820d,0x4003c1f1b),
(105,0x10003100310021000000,0x3),
(115,0xa000000182000364616401e0000,0x67f80),
(117,0xa0000001820b0b6f6277176902d,0x183e983e33),
(120,0x90000010c01000005,0x47),
(127,0x1a210000182001fe6f3679760005,0x91feec7e3),
(128,0x821000018200088811f11120005,0x26033),
(137,0x10009100910081000000,0x3),
(139,0x40a1000010810000000000000000,0x4),
(154,0x2100800061006000e1000000000,0x20f),
(166,0x80000000000c8040804c00000,0x1f8),
(170,0x30000000000094000000a40000,0x78),
(169,0x100000000000b4000000a40000,0xf8),
(181,0x100000081800004e8846800000,0x3f0),
(182,0x200000011400000034000001200,0x11f),
(4,0x6008c0400000,0x5),
(19,0x1000000000000000002429320104800168,0x8082),
(21,0xe40084020000,0x64),
(134,0x80000000000000008251e40106020000,0x20c0),
(1,0x3a015e86014d,0xcc03),
(2,0x20c0000012c,0x40),
(8,0xa08000008003100322031280000,0x407f),
(9,0xa08000018000030202111280000,0x158f),
(57,0x35923a055fc6679c,0xe632820),
(141,0x10000000b60f9004a10f,0x8c163),
(86,0xa08000018003130320131280000,0x2865f),
(174,0xa08000018003136764771369012,0xa1f3078f),
(178,0xb596fe4f5fc6a492,0xf4e86523),
(187,0xa08000018200030220111280000,0x29af),
(189,0xc28000010000000000018200000,0xf),
(180,0x3502720844002608,0x882),
(194,0x10007100710021004100,0x100e),
(196,0x10000000000094030047840000,0xfc0),
(185,0x2000000090800000b0800000000,0x8f),
(162,0x80008000200e410c,0x88),
(45,0x8000924480a40306,0x409),
(72,0x5740000002040504,0x420),
(20,0x7100710041004100,0x6),
(23,0x1008000006800000,0x18),
(10,0x8001920106820149,0x201),
(60,0x8413e005c4020548,0x5280),
(116,0x111300104800400,0x180),
(83,0x80000000000000008251e00106020000,0x1060),
(14,0x3a015e86054d,0x19801),
(16,0x2000000180000002b2931280000,0x675f),
(28,0xa0800000000b130b30139280000,0x8313f),
(25,0x10008420000018208400,0x11f),
(64,0x920000018200048b22f9506a10f,0x4c40a63),
(36,0xb596fa075f86c52e,0x3d30c8a1),
(69,0x9000900000004400,0x3),
(70,0x20000903100008003,0x107),
(71,0x10020000201e10060000,0x204),
(40,0x920000008280048202c21000000,0xc3),
(37,0x10003000304320400003,0xf),
(38,0x1008240024c020400000,0x303),
(6,0x1800a492ae44f6c6012e,0x21ea1881),
(61,0x1100510800000508,0x4),
(11,0x950000028400000000000000000,0x4),
(3,0xa10000028080088034001c00000,0x14f8),
(51,0x8000000000000820a0402860000,0x3f0),
(101,0xa10000028400000034000000000,0xa7),
(107,0x8d00000a8000082842034c20000,0x11730),
(15,0x8010114400940306,0x29),
(5,0x4100020441240106,0x101),
(7,0x97da7a015e86050d,0xdccc11),
(18,0x975073005a04050c,0x84c8),
(0,0x90093a015e86054d,0x199821),
(22,0x3001d80100040004,0x268),
(24,0x9004000000004404,0x6),
(17,0x8010e3008486410c,0x2700),
(27,0xb048f2005e86050c,0x171608)
]
private def exports2 : List (Nat × (Nat × Nat)) :=
  exportData2.map fun (i, bits, signs) => (i, decodeClause 133 bits signs)

private def stream3_0 : List Nat := [
0x4d24c059672c1baf00e752493cac50ddb23ce3975a0520771f577e0442bff2ba0fb9b3644993b055dd89a89d9a4d1e772ceb4274ec3646b6475df827421ab0a658d91a0f8d5eeae53769d6c2cec3643bc0f80ee3bb2743ba65f4e4ab646a58493256796119eea602603787440a199a49de7342de736573b07308ebd309bc3a33b9348c196e0398292485c4a244294eae96c815e79dede1d16989d288378167ba9dcde1d19a44ac9cc9cd958375e01cea4924ee43072bd39489ce9d0b9795de1d173c5f685830dd8da73806df9d0e3ee56dcee6b6b0693b5bc3a33453953489593993a49510c07a1a385cb2b05d7b959d4e9ca44e74e85cb395afb9caf5df82580cb19e079c41c266f95de107f454e94572cde4e68395e6e75a0a8c52761f72b4d910a8f60f80ae2b129172bcae83fa3fb9250e71242b42910f84ec69962094355ee75b41f44049c7607629d4,
0x2e25f69b22e2de1d17f8744e7dbf15879555e4ee6881577b034cf7ba032801e2ab368866ee3f27bc3a2cb4d0cf99c9ba64cb47d2cc72e9c5c533c505859be70674063432c8578e43ccd4b33fd3e71331852e5727a050c96e5c4b39885f6734650e4fde881c9eba71bd61506e805c5af98ca185f7ba74d03fd23e672dae4e2a7c1319325c9ecd75eb2dcfb1321c9ef0e880c3d66957446f9e5456555d319400a192dd329ee34d7396044034cab8d36b31343444617de884e9cff53397111b11f4b726f0d37265b434db2d9153e02e2d1a63f226a98e9709723e01a6d2e23d87ca7d8302e39a41354ca2e617b0a92403ea0d30e42e30d36c2aef5cc98e15c97c5ca3d8d07d4e70807c1e1ec17123e5b8d221526a98a97497830a9765a649215e1b2e4d7617387e393de1d19869ace56111b22769f71bf4ac4a29a29249dc01b07caef0e89de1e87a5b2378746728ef276a61395,
0x9da9623bc25bd721222c70c69b932e2b9a407edbe6b90550e066521ccfcd10079829d01a6de1d1480aae57f959c3845624920dceaaf3612649bc3f0e0c079829d0480d4f24fb9dcd18d256137b537a71a72124b78745101ec2ae9006494108cda10e654cfc07ebb3fe71587c8901ae98ca8050cf3ebecbf515938883480d2e2fdb7cd719521c0ccaaa924cf344abc0a2253a020da880ed10900e08e0c5045c5ad0ce9403480c29a23823a055ca0906d44e0c07492d27a2f6480d4fb823830b91ec6e89030f72b417b6f0e897b1711ec2201f03d85042243b4333cb8b5941953dfcfb311f069ec5042339ccfcd0c837e0eb81f9f7cc82a65632ebfe16608f9266a3c1b63e85046e937d380f9d1e53845a87b1ae98050c96e095f6656608f91f326e26e8f6366d1941950b8b9f440662f79716f0e8d572bfcb393a545620d379d03ab854362f6d65065474ce7c0a1974a734,
0x10c0bedab4dc5926fcace2b0e218b92a218bcf19881d7f5f6de1d121f2b75e94a5a6d593e40187c563151c825420e3330b304c449bdbc3a2dffd9ae41523c87480a556673250a10920378744ef3934de4ac9dc92662b06050cc281e006f29bf359eafef5fa5fe41f27adffd9e01ae33cf037841fd18467dc9dc4a27ba6ffed8377241e8cd720ab4ecf47a2533526f0e7cee8881cb37f3324ded07f5f74ec29a031113d01432bfc9bc504a1c9ec38c9bdaa391b1c84ded07ff727c8193e6e893d42aab0aac2b84f5ad1cd19d5492de107f46736560dd7b934800de52a537e602865a31d81ceec535493dc9efedbeff35c65482a67b17a68f6884363b43e45998262a90cbfbafce81c901a392de430f937ae073e42e2de1d17dc0dff6df7f9ae41552acf47acb2b31b39f939aa62e9d0960622e4f4e0129127833a3cbb173545ff93de1d1,
0x1b104333d52bb93de1d13bc9cabdd09aeba6df8461a6de1d1589e859672c157b5d74dae2b59345901debcaeb9d62af58ef0e89de59672c1abdaebabd36b8ad64d164077aba77841fd1e2a865907f63e54699df393844d1b7e1dba4ef113a129df9e0347bc20fe8ebf1152c8958f5c77908d3b8257a27dc6ffed8327c4a282a35c75e3c067a0f468fdca4d2103b15fddf9d80cc9e09071661489e9a109207232eaacab0a3471e8f7939a24ac4ae5f64de6ffee0a8d711e9014fb9a1921844136c1321928172e15f8393de1d148021e2099edb049c4240683e9bd398cdccc54fb9bd91da21931a31d4416cf0adb8ac4047e0b95a308307ea1552252424a1f453c4ded07edefb24a68cde2bbff2b38ac38862e4a8862f3c662075fd9bb7874487cadd799422b12a220b433a8cc5bcfb3ccb994378746cb394804de9cc5f67dccacf2bf2b39d2388,
0xff26af7423386ff1e9549978e4ae78cebbc43c31be66602671bc3a3d3424aa9e5656b3417ac7532632431483a3f3337883ce3f5200ce139207a7c7a1219c683e9978e4ae78c329eaf1095bc32406f0e8f56ab959ed35c1e856b415901bd6304c5d5151cf17e0c98c52229d65fa3c0b0ed99f1fbc3a2c04e90b2934cd6a955d5338de107f46111e88ef1b23d20b77c4aa4a63bbc02103bf0d36f0e8f2a34dc7f26d74afeaf4cf42b57dc5944a6020880deb1d4c98ce20fcaef083fa2838778210ddee920112b4eee4948fc07af1f23497626e3f78745a6c1bfdd218098ab376e986ae6d20378745ae95ee85d5e9c2356b02b2c04839bc3a37a8d3726d74af742e9f3e84955cad6739bd63a8d36f0e88d306e778211a6d6ffed89af5d6ba57ba174dbf08c34dbc3a3ca8d3726d74af742e9b7f9f424aae56b39cdeb1d795,
0xb549da211dfd700706202b3ee6695b5a45c1eb2f4418404a2d1da0fca6a48f0d0bcaf3daeb9ea397886b4b95e31469e41e523593d1f515320c7e246c45e174b7bf517c1821302d2331683e4943912e9ffa8d0a928d6b5e4974425aae00e0c404a49aef9bc1be50ddfd77c22cb55ba6235a1bb0e58124ba5ea210831dfdebd0cde93135eb1a01df757e0a198a1bd23ddfde1d13cacad6422f58d00eb433143784799c6f083fa234dca99c1de2622922553c73c63c43c331d42306ef4cd310baf4a572badffd9cd31d6a9126f37dd0980272b30f65a524de107f454912a9e39e31e21e19311a6c1a4e4d52bcccdf0fe22e166ee1ca07336989afb908cf74988bed029739a4c4de1d1602748598eaad6edcecb4bedbc3a2a449bcfb8f74989d5ad56580180a0549341f57b9a34d4e56512996b4f76ee51d4988989bd362b4d2916f0e886f08de59444ded,
0x211229555ffa0f7387a65e93e3022242d02ce9301a492a2a69fdaa4ed108f51a0fe8c6dc8bf79fe9534fca9b7841fd168e77678678878c78e4aa4a678077e422aae57f94798c347683e653d5299dd9e39e19e31e21de341f57ba173edfe3d391e39e31e21e19dda873537849c59d5d3d96b8fd37cccc05ddb78744ef10a1dd15e656a268e8467a60dda6ebd294851bc3a2d78eae6cd96b869b07178ebd294ee9a0f994f54ade19e21e31e392a929baad45bc20fe8ce4421bbdd331194f568e4ade19e21e31e392812992a9dcbaba742e42875428d6ffed802e5596cb12347683e7f4948eaee4875a7662d329ea95f2bbc3a3caced4b11de12d5ee84848d70f73385f64e46ba4cba440bbea49d7b39fd5aa4ed108efeb40009be1bb2920e549378747abc79e837d7db416774e4338de1d17a8e3cf41ae9391ce995f633877d65969989a3baf673fa,
0xbf0b2cb576c0c70507c420ed5376aa8c50c73182bff4ea260272d5123ec26ca6f49789d94993a87320fde107f44ca7af2b729bb3a03c32cbc432d3c65dd6ef214db3040e5707bca09e4ba0aa09e6c4241e3b44e0a30a98e641fba23f8f284e43f52e83a0278e44e3c58c279a590594e483a1a62c206390744a83c9d87429bd8841da518ffc7329b54df520f7d68222f446883f41f1d01fc79427224a97492c1522c82ca2aa59c1d0d07c6990a38f9a9ebcab513c32bde2366f1894cf1c6f9bc3a27f4ea6f9439aa5224f09cf40d31b0e84f984ed6ac424d77841fd17a8d99e8454085a6948cbad5dcb4eb2f746f862995a3cdf355ee84f50f98d744ed6ac423d46b8046c731f336f2619c73d86f0e8f57a6d715ab6564dd9ea341fe3ddf067b37783fa7568ea1cd529127842f50f0cf10f18f1c95528955848e3f60618e8de1661e0271c6986a9cd4e70c4d7382,
0xdfced2122582566e4668409bd3b8c1a4d3fde00cc1df965df2b551ed2723eab1d5f8f9a261069025c312572023f03a05cacfcd184184c90aa8f71fbc3a2d74d215534c96244644ab9a6a3f00e6e59bc67e3ca4bb486f0e8c312573f05cb378cfc9734ccacd22b734cde1d19da8623ea4ac4ae3deb2ce5f81271a42e5aaa892142ce2cd072b9d69d87db631323086f0e8cd356b17cb39bd3428436f9a146f0e8acef5cad44b78744fb0875a67fe6ced0c71650a365aa827d9bc3a27785953b4f75c7ce44289524dc7e83fa2d20d75299be79df80f7ae5cde4eebcec0ecced0f384efdc9215615587738fd4ae49e4a462d96058df378746118377f02cade107f45e89b22110ef1df212817e978044e77e272d19c7e7d4279bc3a2493dc5950e7b433bbe6f93b52c47784b74257a1235c3dcce1b261afb26927235d53d324e465b94dd804f404f1dfd3fa75,
0x44cf684f0f9b2e7c5c7fbd558df2c6c20778e813440764e4344ae6c29622598a2c26a3a12295cecfd5b54a09c22c7bc3a33b4b39e703dcac14c409708cd424e26f4d12563494e6533cacad0a166c21a93c95d659a29dc59cd6109da64859c62f9668a119b19ee9160df23abce07b973607ddb3ccb0df378746733b8c1a4f79d9aaed9e658d8da960d7539648d69b152718d3787461892b92b00f39b2dcac14d749755551242859c599d6a0e56b39bc3a2778e81344074ae96225a1222c35d35e26a3a1556ff73634e7d449840d610d20b984378745923aac68b32d4794d1102c69bc3a37af3e79595b432cd9d8d20c3aac21bc20fe8c2228f58eaeaac778d900b84af4bbe2273c03bf2ab6f083fa33b4fb8df895019cc89f111a0512b23aabf05baf06eec19b7668c279c271242ac2ab0ee2ab6f083fa2a3c778d900b84af4bbe2273c03bf28f6f083fa225,
0x4701a8d2422f846e242d2d22d05d85a2d1cc1ec20452470831230e2705a246225e462d5aa5a8242524d7d445c30830a5ac462d45c462dad173787478f3ea5f6524aab08265b01d22e7029a87943903cde1f56f0e8b083490e40e5ab3e5cbcfd6e7a195f552f9b436d4cc58435af1f6d243994f6c6811ec62c8e0204b553e9a4b5c5c009d9f7bc3a279595c3f2cb636f0e8a253a533f73f959e51e856eb341928692d07deeb4eee519c4d83d9108e004eccfdbc3a26a864d02b2794c41bc3a29a8390396acf8cfadc87610d4d24e44cdcdb017db5ae901101aaa394d46bc52483ebf884711cc5f683a2553d8407b238923204524d8e056626d8435d02308c9a86b31cd100bedabecaf556de1d167d2b9b01d209773a7c0a2c6567950fcb2a49bc3a3978aabd7d9391ae932cfcd80a48b13d0e3f78746111e88698ef0966708486f9bc3a37b,
0x2363186a8c41cc91821a49f591706b8bd11b17c34f22734f15d09f118198eb457727d298760a31aa2e10408589ba228c4d8ba13f1a743abe090673e114e45186bc1cc71f1181a5308a2ecb48b40c0a4a8dd9759c78ac0bd0b58b10b197c0ac34c91822ec7686c1818b30b48b411d9758c18c10b58bd16b97387309794614635f891711b0c206c17086c35491449f98418c0c91001a49f891711791b06c36b470524d2cc5a2692d6bc1df1181968a4f98c3746f6cc0ad941f1adc57ca98e18a31835d0006a0b90c011c11836b610d1cc2044fa4ec27e61066015a9218b16617212123f2386d6a49a273c90173ec77366c86104386bc1e5321e96898436010c936b24045e47c2d2610de1d1cacf2a828c5b028c4d7862b59a9b8066c7307b2e54eea18f6693b5ab108b59a07b973662da9ddb5cc581912900198237a481189449f87c06a08d0b30b911791c36b462d5a22425d84762fa1a8,
0x1c3a3cf9e8326396bc7cc5ac64f787459f3e66b88da49c602d63e675dd728c95e56cf94421d3912c2e6c9ef0e892eb6d70e848487d461b65010f78b5e7cf40519329c955eaa1b36318c0ea79b912382928678a36f0e88a3557aa86c623607948c4b270476003146d81802d4e44b36361a9c89a5731ec2c427e64ed51461746bc7b64388dc7aceba311083301061581361923045d8d80ed3031660a36e8b26d78e00624083989d4a484d8ad89dd4374083be23033e42d42d512002a380fd434925454ce44c9e9923043182cddc8950cbf0c08c71819d008a09824aa4b14937aed00c148c4c9bdb21c2920b40b70a11361923045d8ed30316622e1842e117a0d7236327a5985a45a08edb59821832482e716b13012f7fe599a0ff055fe298b1d7c1df16e26c40032459bb63031c6062cc2d22d07aa30222892a92c73024a2602a65b45d42f464d24193de107dd71661efac8b86ac35c5e8a7,
0x1590580668b20a296015f886866b7467ee2c9790f0cd2cd0cd68fc10545244313f4de761b29c11748bc96f0c416f6f0e8e568f15bd96671a1d7e3f41fd162e74a5124069ce94e08d3dd22f23105bd5541e77e780782852886fdc7387d89a15905994a858059b4b31cf2ded27627816617426e2915c862062354c93d22187385994a059b41f8dc431257ee3ed258590514b00afc544e7b8d39fbd77595811e6f1f62ccd07e2189287d94a561bc3a2e84448c99f335c35d24fa7288871958f631718c0ad93d2a6ade3412907b2877367c1ecdebbaf9fadd2b2a6de7d28a49af343406ccd2b75c1ef991084203d9ac9ba518c246d71ec64f5b239862e3d351ff4243ea224de107f44f99ae18a926b264d079325ac7ccebbac7010892999e12a2e6f1cef8934f18d1cf10f0d99ace73b2be982b270fd85bc3d9a4486005a05a52600aef0e8b9e73b3368047e872b1c0d,
0x66b2baaa5524e2585cd2fdfdb1d33ce0866b7841fd119a1663e664c67b33d06fb1d5eb054c48f0c8f5978833278c3178e4224aa4a6aabad2823412baf2719c767c2b0b36f0e8b5c3a124dbf030c87a0e91180c9f4e0f63862a5964f5ae92c19373acb1c327bc20fe8f4e51200966ed938e41ec8390e4ade68707bac5378678878c78e792900794d8c1fb07be644213c1374b530b99020e640e0fd5ac3161a7cc75b27b0c43322474219ade1d164c67b38623d03e677c166e7e1ff9624324326cae0e3349549617321d2719e5bc7342cdbc20fe8d56512121088876bbbf00d019e01e09d2214af3fb8e74434ab1342950cd683fa2e94c5463091acf1e64d071666ba115552a9e3ae6f18938f105bcf0cd0073543eb8cd2573a70c446c73092bf71ce53092c56415e2c828a5807182a2166d07f44ec293afa9e4457eb7cc88a3be8d8cc73092bf71ce1c64ae530,
0x43a7bad38b36f0e8ba518c59672e842ccc1ba46b9d798a9ae1ceb20394881a62c73c77475ba75b2391886bc7cc74ad63a755ec64310b2c5435da2cce758a0c0c44a6c547ccd70b293e3d8e20459b4739749e188de1d160baf0c40b335c4a40b36f0e8b661898b127020395c3caf28c46b1535c2c80d26c70c95d3316ba166de1d13bc1461662d4f79010b78e32433f3cf98a1933a11993126cc6662844310f759b19ab9687d78004a4146de1d190a600324cae0f554aa4b0b990e9380367ba41da1cd5e4621cf0564e1fb1fa86b86237841fd13d0d9b5c3a124e300c56b1f33aee817291210f657288954960e7b9a0c41f10eec4ebd76ec0628648fd00a9c66f0e8a5ee85cf9e813c7574286c62b58f99d7b9489087b2b2ded4aa4b058dcf2e9a44f1a97cdea6449b411598e10f6c6621c25875486b7874766333d090cfcf3e664bf06397422,
0xdf051a769d25ab9b1ef2020b30d73a173e4ece7b5c49a5ca8c5024499b6b9898b2252cc5f56ae9de1d14993b75ee52de318c094860baf13b690f1122d316f6ca6fb929503083197baf39de91cfd07da627b2a5122550ddcb4f72bdd2310d76f0e888766339ca5125850ddcae516659fef2b166de1d1166e9b4d0e182637643c44875c2cda0fb2d18b4ef742cdae9166055d09bfcfb9e91ba518c32ad70c556549acf1e64cfcd0774ef0e88b33a137de983784675e13ca50b36f0e8ba46b81574273d956b869a4c9d9d7d72a64ac8767ba75f31af23416b1fc09db4730c4f98d789927671d88e639fa2185c9cecc669590c5796be69c5e24d3ac15d07c5986b9d09b2398626bc7cc5ac2ca64841c7baf28c4252595dc90eb4e35dbc3a2d707cc828e84d360dd7aed9f295290c646281bf4f36d7599ad675df306bb7841fd110c2e4e437772,
0x82403ca05cadf5999523135d08113aab26c961731b0d59326c2c124a701ee51aede1d137c1ae3bc9a273cb53de27625d6dd09ab90939f3d063e31a0f9351348c7afd5b946c11898fdb996f360554b10c609f98f22435432432626c83b034053e233cd4082253a73ad594c5183022d07005d61cc2042d65a847824063f58c166ecc00c08d4181923839aa3a021a4104161aa6a4623a16b247af59729c45ab43ebb802000e610213627618c6b5cc5129001eb1af18f32459348add982478c08c00b492311d8b598fdbcb1ed92d8f8408cd3300e6420c20c7ee8a2535d8820ec0d76cf35001b1c754b109f89b15b15a09b2dede1d14bdd0b9f3d027821aeae84c46c32b3ec96a38291201b1c13b6bfb0e4bf8626c025d6d3520a2e6e7ef0e8ced0a316ae6c7bc2cc35ce849a5269cfdcae793b2314091266cc4c5a322ed8235dbd32de43631276d1cb6567051b7874467,
0x64cb23607793b428c5bd9a28627486c225cb13fc40a6a22c59e202e65056ab840d868d739b4d116eb63610e9abc2a1c16f52724d3a6c14871851b0de1d11b04244587422d98a5cd2c2aa794dfad486aff856202dec9a34f3057bcc5360c8822e65bbfe15d010d1148c999380ef7eac8648940618e4a841671e09981a078b7945c20730a089993a8b7b6a9063800e62752d913316f6e8bd621b35e01d82bdec0c7b84ec5b46281fd9e93307560485f08407c15b0b7b5581217c2de2d96f78744f406ca5a8d419838e5bdad727097c48cc48c01ee06e06e9180b58b617817717385886cb787447daaa5b3e477a6face539380ca8cd1962029ae4d84190f52dc5bc560ae84dad12d53e518a0d916f51a12608d8c5346d9f10b40b496889b5d62d62f447e2ded7ca30846446846a1b61b6d30a3027ca276d5152b840be0be6a6a34f01fdee80411bc3a24bd9d6b21864c62985,
0x599bc20fe8a4e301d2870954961ab78e49c78c788786314654aea73290d78ebcfc0c121f335995d6f0e89e831d1df7eee9c32cb3fcb1715d6f5da01d00b33f7d07f45d392b967f97b0bcb401cd30b35d148ec236495fb8e74430e62b22980af0b02950b40cf14415d2bd2bc2be0cb0cb6e8b8b38d38c0cf0cf6f0e89c648610ecc066403e7d8a8efb567f938838cde1d18ae5cc37763d060c573af18a6f0e89de4ed1aa18a3ee42331ef74d70594c7ef0e8ba5a6960c1ce5d7a520d5378746119f71ee8b29d09eb205bf9b2243166baca2556b17c629a0fc2e4e5dc912b4e595a0f9655eac90f74e963df7072d789493977244ad3b1fac5e9a1c3a7787458f7dcad7ab19919486cc7eacca73135cb020793433087663f7841fd174a0b50e8299763cb7088360e6c35c0bf4b5756a89c4b77c4a677e7802debfb0e547a0906c378744b6fec39824,
0x2b8c51d82c41250c5683e52c52845b8c1254030d0546be845e83f0f92f1240f32823903920a10a41644112e339616c0f36ad076e4a850869068976068b745c99c88b20efb41f5a22d02d24762d43042d65d449038c900ec1228a20a59791798af0a23745c59c60b20ec356603fbe7cca9d2a0f2646aea64d54e4f295d6f0e895d0cb3ee1aa77c4347615aacd05eb2172720abe336000ef270432dbc3a395b303dd409653a11df6acce31eb0153b0de1d14c8cd3910d9eb3aa8c59b4bfecc5ab55935778744b3065932334aa4367acf2f55188f43f632dbc3a24347a032d2690c4e8071972c861997ee538ddb9f32a3572f0793640641e6b8cb683e77ce88b329c628e9c95c93d1a1f9bcb1712b000d77ba422aa8cb2553c33c73c43c60cb683efc0ebccd369e19e39e21e30c5378744b308690e0f429ee95cfc3ff2664599bc3a299199e5eb13910d918babfb3d0,
0x1b024607317c30c9f93499f46244a2246bb3fa314cc102111e620c30230067cca8dd89b20e7c45a45a0b444daeb17a16b23f33fa3b576cf8ba1380b418e2d17067c47b54783ae36d65ac920cfe92b12f28151f59fc9cf68f888a20f25547476dacb592419fd07c680be3cfa3a480de0fcbe9781239771cb35f24a17e1628904e63be2bca3e83ebbcb5c4943fd07cb48b419f476dacc19240bd0b596b89225d19fd07f478261f1626af8fc5e4d8d7d7d4e33cee0f030b44e70634c244d8ba11433eae8bacad12546f85e87985a72a47e43829c3063b05ae24a67f5f8a4791b1178dd8bd36b4701e6d07f448408785728c4e0d718abbc9c688ef9c885b8610a28b206a0c00c489097a8be8bd178062b4af0b18231a21a816e1425961e62c82d22d047672c3061a2d7282424763061e6d3003125ee2422f447047edac68b41f37631620c91e3be3003022c62bc220288c9cf89d79d81d99da87988b1a25a0,
0x1aa25f37fb1a07dc3166baca174d456a999d5208de1d16c2e0cd11de7077874451865a440ef1b0926c7ef0e8988cf6ab1e32c28c779344e9095c4b742b38cfa3903dca32db3b4b3828c07b9451b468079a689d202241845b8301dad30ad182fcc7eb1e3403cd344e901122c674ae862038cb0cfbc3a24b9627f817e6584243ca19c8230b55458740b981dc22ce50433ef0e8ced2ce4d42563f94914e4b759ad3656fb845ef0e89de06e9bd3b42749c1e6d224fd8d06b344d135a3a44de6152e2fcd80315b373afb35720d556e6698d3d07196de1d14223d059e57552b09bc62b78744972c4794bec8495517ed63c7207b958fde1d1e09de31f345048fdc95ce90e792e448e093538ef64c7eced2ce70778744ef26890d114b66e7eaba134516231fbc3a2ea339be31e32c4b9628346bc7424364242ba6b87ac7e07b61cba01aa7a1075d574a,
0x9c08407c15b25f0662ee51b271a2f7c040d82d117c5462b96c2e72eb0b21df15e163046bdc2be83fa2344350e446004685145904848d8bd45e8345ae9407fbe021231b05a223c2f84aea315cb61739758590ef8af0b18235ee198d4602fa5ce5d61641623be3b02bc19815d7b857d5d84762d81b0de1d19da1b03120821a17e4bfed982b5a08bf6b4dd2938411bc3a23402fcd349c944cacfb166361afb88c42fdbc3a27793b5c1f98d03d342306eebcd310ca570778744d52119f712f9bfd8d018b35d650bab573f552c383bc20fe88ce4e5088360a3d04832dc19a205c257a5d21139e0022efd5abbe0cfbc3a277908d3b4df8952f9b9dc66a3163a0bbe0e8cec7f040e392089a274843808a5c5fa76a6a08b49c6bf4d911f7067d6b417e68c73c8688338e314690d717ed17e25cb14b02122314b75566605fb787452b086a9e7a043acdcfde1d13bc1e69da,
0xcac0ed78ba42218aaa8fb10615829f7bf787465725a2c35e3a121201deee802c43408c5554d2a78be13f0c81e81f6330044c70d42540653df0765a48e478c03dfaf89ab34a468b07c44d8328330329a3308cc8c847c60c8c0331a5a45a0b449144d91f2eb23f16b0cc69f21abcfacce10cabdecc04d87c50f4320328321a6090947823e46047e2d2194d15da48b40b489b48a5d623e2d647e190d46646423615f78745ae2ba3155534ae72f82f84e04fc2c4418113481903d001599950b168c86aee6600309ef91e65a190d07d2330a302955180c18b616b97089205097306434c49ee06e06e87e309bc3a355e291627279de33020b2580ad6643d412102598b1e81a435e56ee94079c27bc6106c8c28c09f688f06c11d85b8508c18b58b60553be5c05bc2c622208c5897b97706406507097c858b4c00c49ee0b906e11807e5ac5b0308bc0309bc3a39b4bfecc59980f41cfd58c617c27e,
0x11e1260b586c341f1a216e16826c1423be48ca88c0a12760fac494718df2732de2ea546285a600624fac8d05e8351a344fac5f45e8bb08dc8d0378345ab446047c491c1c68b4d24b422aaa5824e2555cc6634589d09ab862a0fb437317c162de1d13d0422e7eaae949a57318ad25ecc62858b40f3b16225ece4d108aaa960955739deb573a126a4425cc58a512aa8482c5a7d8b3190d517081cc17a1604ea162de1d1b549f858a76e009a8e84d5c1120cb98e63e61df27556c650f29148660d38c7064277a031f8659059041c7190c9c6634a88ec0e32604ee83c194d8fc82c8209507b9f141340f16f2d93a51020c86f0e8ecd148f405887d858b7841fd164e8249d8c81e86a67d9b3e0da09c01351ab8732e69d4e944090b9df1511d81c64c09dd699dec2e0ba7728250e17d1f6162014d4742856e7c643497b38dc430b16f0e8a1c7bc868f416603fb66074e32a,
0xb1ef0e89fe32e23eb737037203d678fe760d05268a0e2731dfd32c61e5919f7454ed396244485cf9a202073141295ca7de1d19db2032c22200d67e66c0bf881c8f049c029f44f654d89dee65bf12a606bfbc20fe8fbfafa9e22a24242a06347168efd8e2c8b6cfa0b20a50f9719db33b844c28a118b5ce305fa49694c88cf002177e3d077c67f78744ef211a769bf85c12a5833525b6e466a875adcab329c71ef0e8f04ef2769bf12a582106e450b417e944ee0ea1222c70f0bbc20fe8cec658e0a448e22e575e650679cd19639f7bcef0f4133b34d46bc7b2f99a800d8e3aa4f05896ab800e610227543eed4eccec10789d83b84d86513bd9da93469c3b7bf78747833442fdeff98c80d06573b1987407426aec28c50b16860fad527e278b9a133a50d40a13800e61022750d81c62dc76077c5453bd1b07d62f446e46c2401b0d2fc3025a8240,
0x220a7296c335ac5e9a590b16f083eef9fc7ceee833521626df9c5ba58a1d148a1716712b9101169d8a3a9d81d79dfde1d16a86585973473a6026c4a62dda2c52c50e8a450b82fc6582dc2c5b0f013846546f8bf69af3014870b76f0e8ced96164cb1808d7a43858b78745970ff013e71425974496287477d110d68e3a49ac008acda9dfde107f44d2913206537489a24b460dd89d79d80e3d32c35e478a16f0e89fa20cfc292a703e8f32256fd96130966688cb2130de8e01ff1d4c1a2c4ee6dd4fbc3a25b44ede58916196165cd0cb347573303fce3fce3a9151309cfa3dd1b1fcd151cfd54c2440aff47b268948272dee8ba722256e8f13d952919991363de1d119f5f53d5ec73b6586b05960273490ee39af47510edbadd03be6efa259992f9cea7de107f4658a1d1489df64c3f891c414f9ddd0681d0b80945a59c4ae7628ea76075e,
0xefaff30019639a37f9fe9d8fea9a8210dd91b675743e77f4de97e8e42828fabb211b971ec7bc3a2b2030f6586243583706fa3e438d29a232babb15f744077f542ef53bbe5b8b758da72c43712687f0a7de1d1658597345fe32c4196ec7b7f9ddcd4915347d55fa6ffed952c7b1247e563abd8f7874732256fd96130966688cb2130e038f1d4c1a2c4ee6dc5bb7475f77c6e1d1165cd17f9063842dd3b73a2a7cd110fcaaeefea6026c4a6385bc3a209f38b70a17cd9705bb745a72c43708883755704f9d1304329a1b0df4d145125639c6e37841fd160d2d1d79d89d806fb7f2df03cd691e379bc20fe8a4f2573b14d13b0306ebc375bc20fe8fceee6a4370b3895cec5344c560dd79d81101f79c86e780371a0f827cfe78d939a2ff4c41af74d06dfcdc2e32a0dc6f083eb2030f03dd49d51d61d68588669101952aedf34a1b2d,
0x4ba440fad5cfe08bde107f451119718906e0da8568f358a49a422640ca6b1108b10ee3af25d4663b033d3b13b24d13cc7da1f53853486c17422f41f1c62482f8fb6a5b2614d10ee6f0e8b06f49344b14c258ef0fe56637869407d251e6b0371bc3a267cd70cb0215960014265ccafe6df352b1ef0e89fd5dfe66a4efd8d9611516562e68bfdd5f1c55673b289dba6122d57eefea6a24f6dfb3ad36d6c6bfd269e3b1eac80c3cd63b3394d47428946fd8ec7ba36867f490e03fb3ac549c2868f78745960d2aaec81c737247b44656c57dd102c7bc3a2efb2c22a35c2c88766c001bb7ddfde1d169cb13bf633f8590187b121b81ac37d1f21c720d1195fd5f74d477f7841fd1f7ccb0cf98098038f21df381e7de98873709a2d1d8f67d96aab1efe5a6a1e2ce4a8414a14a18398404504a7ce94e7d1e88672ce563de1d1,
0xcc1cd007b5eadb552244460e3e936c020a9cc8cc9cbbd2f9832a929fe61611314289409489194c14ebce3a807ed7a41439c40ca80415bc20fe891432047dafa33272978c17ac94d13f977a0dd6a731d623a9d51359d4bce07ed7b3bb2a6035f20d12d70c0102f4db319b541111030e71052a01146b793811371116f0e89fc27e2cb0079b80e6249a7037ab4443fef0e8a9cf7eb5594b2c1ad116440ffead329cd0b7049b81b543d4fbc3a36337277f8f5b60c8835b569bbf6373f787473391c5c5b90c115b574960cd2b248bde18767449858b8ea16ed509ee873def0e8e2fc487b1ef0e8bc21b933e079b871cbf1cb200dd3bfbc3a2c9867ca7a1cf6efebe256fcb71dc16e2fd4fbc3a2ef96e09f3d8da6da916bfcc00284cb9f33526fe566e929887eb06cefef0e8acb1211777f99a90dc43dbf959c21a54a621162
]

private def stream3_1 : List Nat := [
0x2dd427b3586d110fe9ffd5b4c0e990ffde1d104ae437154c7866c93c5c3101e5be9ad11039effead3213280e09d3f8874039fe1acf66b444019de1d18ba9d8f0d6b93fc3f803a9f4f645a9f78744db9426e1e38b7fe648b8ba1e306b98747fef0e8b2e58eefab734879ab1b54bf36dffbc219029154e6b3fa84fe8b7329fc2e4cf8a7d6ab36e3fef0e89fdfe52ab6588be650f1727f90e85bb066e18b3fef0e88648a67cc98b9d7cff0fe00effde1d165c3f99f3262e4ff0fe0b704ed6cb0a450e8daa2247d8abf35b9b50a7e77fddb06c149c1d3601ff78745cd18085549b6039e73398c185bfd890dd0523ea468404a14dcc3a83c8a80ffd20420250c5401d4202d1cc1c650a234d49c5214e14d89b148d1641485405001d4148d1cc49c7193f927de1d160dfe6e81bd0feb29a5a0abbc20fe8f9eb341,
0x10c4374c544485bff78745626a5f365cadccb2ed8360ecd2719886d24c985d577ca6d748994938f787461eca1f921d63bc233b6ab15fef9ddcd498880467de1d144465c0c8ac65963b269e36d778745d572888cb87f07f91f03b150cff9adcda9d66bd76c1e4ec149bda41d3ae83e33ba93aa0cfaa13dbaae4fe8fe0ca5bef0e88ce6b5cb2e2221fc2910ae3ee994944c2544329fd60d867de1d119cb762435a77a3dd624988765c75a9cbaf5dc58a75067de1d12dfe7773526f9a555d0f88b958ad1e6b05be9a74288045de1d165c44415a3c335761e32c44c348f3ca6df3881dcbb8cc7a42df46e8fe9de19de1d152253c2d97067479ad0cfbc3f3bb9a93a600c2f78745d41961d19931970ff21d0fe0f62b47f5d4e888e9833d27ce71a260dc1c442e5358dd8cfa66065921ca7dd129f5bfd4e19,
0xc486d402df74c34aa4c2f4f5328e465a31004d993313492bbb49ce78ecbd0bde1d1039958abf26d4eb35ebbc9d83798cc25473a4baee88ad1e32ce9999d24ca8984a88653836fa8af7841fd17fabf7b7567547527584496264c33e6996f24d39859ad727f07f9d77fe9fa75e8637495c7e0c5a4a2042f7d6eb0b69eadff4c84caebbaef0e8d8e17154c78934aeeb9fc1fa06cd68890bd2de16719ad727f07f9d785ef083fdf9fa50e83ebc9a1f84af4969c7344caf9b14d59d3004e3de1d1f5b123150ce7e883eb9c864b06c80ff03750bdd135c7d11067de1d1ccc5f2363c752dd83c9c59a5525ad9d33af433908aa4e3504af577343fc01f99ab3aef0e8c3a6acc81d190ab97342dc0b4343035a3f00ef8749abc281d14260e66accfbf9a33aef0e8bfccf9932112588b769ba9c63381eef9b81960e4bf,
0x7cd97075aaeb932c3da3eb73887f61da3fa4198d3612922bb761445801d7ed0c63deb81dd66c0450031dadd113a26198524063adc5899fd50e32c656be9dc7fea80c3ada7f85b8cb75e76451f5759c10eb6f0e8d05189973f7f33521d4de1d195f57d3ccbfdb544465ca0ba6525130423a8660b932c3da3eb73887e43720cf5c33a034cd9b207eabf43a9bc3a377f9ba61a9507f643e56ebc219d46ba77bff78745961ffc589d0e6b3fa1594fad801890720730cfba16b98747565c44474a663fc24e2be6d1926954962638cf525e28fff15ea9c29b1081c7a3b43aca6c7ae83e394390490a210bdc8e2e998ebbc20fe8cb142232619f32e34d7288833ba456eaaff5c8212a9d89e39d81e31d79e223a9e190e1dd9a89824342bd755fe859ea398c403f27bb75de1d162afcca35dbaf2760de6330951ce927aef0c2cf5,
0x1fd141f146ae94d0c95dc77f884c66a50b6d2eb37de0dce40d5aaa698ac7d1ec1b313742b7b84055e1ca142dd168aaaa26526ae688a1d03f5cdc0cbbc3a2c4915408ab9a5226649c525da18eb1fdaaacd49615b0cef0e88ad56b264cbfce68c981931a84cb77f99a922a755cee98ffa08ea7ed131b03b48337a15ef0e8a2232e504ca7f483e29f91fe55ccbbc3a207eb9945091123e1b6be3309cc5f00dae18283fc92ac5d4932ef0e89960a16befc8f088ff3bad9f3606b041474601c7520dde38517c95097889142de1d112b7e3b451b021fd20d43c53f23fcabae5900cb006cf84c6869a250ef0e89aeeff332c1d6352454e0e863618384c419e01bd147ba227b2a24524c63ac251da3fa60441a878aefa09fe2512e76e6b08b10980b31e81fae654c01dade1d135fcf826a48a81bfef72e983adbc3a23a8e99d5454,
0x1553a6adef0e8ba345531e6cc8d8e31008e200fa4decce91312e74d554aa4b0b9cabb0c50c0c4846dbc3a26bbba182090aad6d73bdc932613fc45555437f99140f5649ab7ecd108da558791f1da0f72a62ac2ad0a70a76b825bc8008fb59a9d28dc3ce46d974ea706264236d85496adf1c03d43d5adc0dc4400479ba3535777a38cf167c6f3724ac448f3ba54ae46d1c09f03dd2ae92d1412ad47111b6f0e8864d77735a430156e724cff1154451b5fcfc4d59141d28cacd451b6d0645b9f150cec4f8a82c2aef0e8fcd140d58508a341f152b9a21fe38e4506995a6744b9a255da90a093b93e07bb6bd07f447289215395704f228d91695a28273f4dc103af645e9a7427650a069d8d862651228f40e6562487a0cec8d3b34ce6df9d03850b787459710dbc4ca28515495dc562430db28105ac7d0c033730ceae4d690c2e619142142de1,
0x3af4afbc3a35bb3c870cef0e8faca5561995e2a98f22e93add8cd7ab4440dfaf787478717c8f32c1e2f243734aa4b5b076656a049cabcae450868fbba1456715072b522d2282e57b4e64f23721e495f62bf53900ef4d6915855e3876d0cffef0e8d8f86c1baf6486e695497fd8afbba64ea4aec6c86c03f3356e1ee8bff5744422fcd0f9ffdd58aa6b4e91c77ff4d633ba50e18aa578c449cd5ebfc24eb66b5c8cee962a49c8c4e1ef0e8d6cd692ba498883af7b412a4ddcd2a331973248d8e31835bde1d1e28aafed63742a4ddce2366694cb8b360e4d6f5ff69eae1d03317c8d0a88a17286173e1a681d11ce3fb285309c113ea56af6501434120ce9000ec2a72a942aa1de1d10c8a721b32e78caab935a430b9d6ce899a9fd9a1b8ea14b86e69555a4b5b06778746b7b365c9264b0236154e20e329269489897,
0x37517d39f3bae5212992a1d7a3ab87bc20fe89ac675c8d6539d1856e946a9180410c5c7113949e5e930c04ab5e5e5d69515bde107f47875bd59ad22232e23ddf75e94876010bb122610455ddfde1d18bb06899345498d0154caefa095eddfd94c4274917de1d1f9ddcd48559269ceae751d31d796643eaf7a6c57426364ae90c3e46df9d03b57a6b5ceacd5127c3d07f46b7c375e8ba221043b03b156f786eff3154d4a49a733a8c5748e39961ac00c5f787458321d90268b86e921a60b7d66694e9949e1ef0ddfe62a9a94930dd1c637d9bbce82dc3de1d1adbaf32055cd29be6a4c1f9c66226258686b7ba35b444948ab885132b7bc3a377f98aa6ad24cdf9c9a54ea55d8a87c95da1cad9b8e3105bcf5bde1d195c32658b1bb35260b207ce3323012c2afa144c95f7841fd135ae5111970822303f2ec4c1760,
0x18500ba6654174c622626dc8ed20f8a9b094515db98d72660033826146dc7dd29b03f35bd7eced7b3669b6616de1728de1f1520738c7a8b065c0b84c31ef0e88ac751d31889df626e2a0d36128b2e07dba258dbaa8a9f365c31ae5b08cc2bf019c130a36e3ee95f9add9daf66cd36cc2dbc2e44d0ddcefef083fa265cc6d0e0e850994abc256e8ff3fdf41bd704ceb1998d01d1a76d85c70298f2f5761431e83eef9960ababe9bdd40e9da19dcabf4a2458dbbbface437bd725650d12985d3de1d1e7eb735265cf9eaf5a199ca06b7bc3a26b5c99832e00e05e99df4a241fd5019eb0e0a3e0abbfa0fe8c1912d12f59e7a1b0ed71507d56c24d8672454afe3139fadce099c1b77b6649b6616de1722686ee77f78747d667cc990892c4d395ddf59adeafd7bc3f9dddfe2af4d8b39c95c71039f3bad03b57bc3a2888cb9413887f6926,
0xd90b74706efef0e889eca8914977c7584a63639960aa0583b1124eb7346ab99a40bd302deb91612b36ec7de1e9c0b431983d755e130d1927acfe3b4357ef5c8b13b9b702ef08468329d5734667b434d11d10df9b83ee8ae6538cc1d3188a0407b91da7a602a2a02f5fb719a512567d686704980d963ef0b4d2668d1f6becb9c13675e83a1e64813a52502525662064f817226e234f24e814a62b891472c110e1092c56bf7841fd19bc1dafaf08f3ec787c95a3d034017a1722041aa9e2bb22c41a2262326c8193a13c85289718ae2451cb04438424b15afd2ae29a2b459e62e83e39839c48ca90d3d07eb749b4fea83a1b0a6656b204526e949789709195993e059127a0fb6f12312827b2b510366756b204715261607df41f67073a4d8bdc55a64a048c9d922cb5b4f5b788116b5489161ce69ec4f8ace09c5f56c9c124f5d299ca3ff5,
0x18f7841fd17cb1b3a139d153e7264cb94131baf00ccc036658cf479c41b924ef639c48c490a8ca9028027c2884e02e8e98824ac9e5eb9323833e7744512aef5de554214a1de52ea1a0515c38638f1550a26e8b883873850c70a56e89d30fc2b20ef13229738375c5137841fd160c5d3338c752f2b6dd512f9d58c7bc3a2d331b15eb22fa4c9971153bf75e019982e4cb19e933887cef083fa2b2cfb058333e6ffe7bf1afce2b3237c8a24753d779436cd92789b89797beff52faf6288a9a7e4e85d851349c07e07c93e93d15885805137458898b9d3107e595a4be26e266bdab02a22a628991ee8fceee8a8e99a162ef083fa2f58885074cb8db76045447bb11b95ec0b0802d04e02e8c45d7a1a7724f53a13d07780bbc20fe8d042243b2e1983af1afe77732c35245467b7e361ce45d0c564e73b03d73b11ce3a93aa3ab3be4c89e49edda8b946eaa863,
0x19fbc3a22194d9fc56b830db2d3d07d5ba2a50423f365c3346ff3757cde9c41c177f5bef0e8d6edfbe59ee98c509e87bf60f3ff933267ef083fa2113305ca2c19602d8375e679d13a53433a9795d51101d59d81d89df2641e226654a4f61c667ef0e8dde939b09f7ec1fa583f9e7ccc9f3a03679981962e7bfde1d168a74af2b4300d901838f82d16027b29d415c99522c19666c16744740cfcdef083fa2f931ddd972835bbd6797429848a8eacea8ea413fcbd21d300eb7de107f45ae63e7fbe133ac44c44464c01c5da7df84f78745111971a2ab732c0d8ce660d7c0393c66cadf7841fd1318e712334d5215298da37182546ea91595073a093332e2b214118f7841fd131d0422cb8439981afe6ebc6588a819d0915a19d29d81eb9d88e89d49d51d59df2642664f631ee8b15eb1d3188876910bcba17fc4540c9c4646db,
0x2721359d07f4607f2710e9433f4cd61eeb4eee49b0945971ca251e03330aba217cdcf45469f558d91fbc3a2c190f3448fad9d223f78747bf0c90e659f935b050dbabf9de1d1a09c43170ce8b0658f901b2010f1d557818cc6c27ac75f5e5792f91303bc3a341cdfcc750cb1121150d49d31f3d5636815ca260ed341cad1411332b22b10c140ea0b35c5ef2e97507d4ae86266e6b85cef0e8d94cc1162afcb7bc44244041fcd0f8d4baac6cdf3840dceb9328f37239eeba26199f3bc3a3df8648732cfc9ad8319941de1d1dc9ddbf1d609d07bf60f3ff9332e7f41f74a3880880ccc1a1973579a27bc3a26da0dd49361d522aeac97141de1d164060e3e0b45808ef083fa3b74a24ac77219e9c377ba09ef0e8f145574c62635ae4cc20406f4cc811f62ee7d83d5d9ee50dab7d088ea1980eb37e255c8aa65907,
0xee51fa9d3a26494554ac3f819a0dd099fbc3a27f81678cf664b854ad52ba431d6cfdd13a8742e7d9ec1c0345067ef0e880d6bcfc1d21b32e3a5342755ad92c0cb153fca93363fec97d0462fc9e4c108c1a191f11ca3e9f78911a52fe4962745b05e21cae7f5229220913f3bc20fe89afdf63ce7f66d6c8b46541dcebf74a6844ca6868ac7747d25dcf2823842461c87067d051415c7d205cc096fb9fdeae87728c486097b9d7ed0dcfe90e280fe0cb03bc20fe8f9f39d2aca97faaa1b1e553e299a10ff07203d15dddd3343d557a14ca834c667ec1d21b34575457bc3a313e2b003a150fb335d6a7f52186575c4b26d1ff7841fd105fa6b577c0190c87e6fd68a0efcf008f89b653711fb1047507774c21c501fc1951faaf97e6e19bd12b7e755ebde1d13f8ae4f24fad961655664cc98c7cda245259f5bb113a673e8f,
0x515d19d091e4b19d8d2b8cb45d41be4ea20f635cc0994d74594d1294945de1d1f4fceb58187c1f746c688865a93fc5cef0e89dfd2e995a80fcf787449633d9c3056b218f9d3a8efec665a2d174ee0b45aeff7468b39ba65ffcf450a2ef083fa31901ad7cfa2a2b54a650d1d21cf1f4971cc998a083b6eaa2ef574298de7ef0e899b1168b9279545d67a3d9faafbbcdbbc65f9f731f787459f770ff1336ad5972a76725359d43a10aa7f08301f3fd5a7ba622b0e71dd5fdfdd212f1f46743b05044ccc7f3d47145094017f7e672ec49448430867eadf3e91817bfbd7ade83e7be91852422392430d579fa0f9131782d22e912309d27e79fb45cce5d892941d6dbe856efa4a28a386044a00badf31f7ae0736aadf50c1a6abfe7f6ca2744a5100f7841fd167d944ee94754798897bac94a2336,
0x24223916c18eb7437510872f78437f3c9a499d35f7841fd167c4f8ae844bd9d6aef803131160c4cd99cdde924345088c33a77e49a4a6c9782bc82e148871ca24c6f02701e81f852e52a17816056467ef083fa2cf258cf671049595abc04e5df1141df99fbc3a2e84750cfbbd2486675921b44c94eaad6899a652e9c06e57b67ef0e8fa4ef5aa66021bde1d187d8eb5f4d177e6805636db3d0d910aa50428a89188370684bdc6626e4302659fbc20fe8b5a35b79533d53ca44c3d64daad5eebf77bd3ce66e46e0ee597559331373725177841fd1559e54ad1231262870f70fd2b32af7841f35c6504af66e06e4310896b6aac7f64a5ccda73a9bfa0833f787451ec767d8e8a7dd57258cdf3b3862ad5a1006731847f813fef0e89f71d43a1414fe08752c7c88193553caabea3e8b63e29fccae8515145de1d1,
0x33a628c938afae5e170dba23114af69b8efc0b78285224c6f21f81e852852a17816056467e9d43a135f8a83f1baea4c368437024decd6ef8be6bef0e8e5db575c74644986e9cd8499db9eb56aef8b389888c65494fca72a2612e3772b30ff187adc8dd43f129ec5f365d2867dbef0e89ac735aa2800dfe7330f5b299748828e751690cbaad9d43473f55d29a2a3e8a08999baa0bbc3a2c8088193553ca75ef09b83421c85ef24cdaa5dee74324ca1a25722493bc3a35a80c864e6db89e4dc4cbbf7841fd1a490e4a674cac89888886cd859317aaa653359a5d826e4c58e78d2bde5e3a39649848c3943904cce103e062c384e1e357d5d8578bf4844722d8f1e89d0a02904471551592c615c2cd61ca7bc7adb52013a57cc55d89c0548bf4844722d831d30888aef17fab88b705ac63db0cb38bb17115fd31a0d8659cb8863b0d111,
0x6f083fa2eb8cb0898353c99f36121c14f169e7f4d787552792eaa96053a619d448fce4778745f3b38c2ad404c3de107f45d08ea38a8301c89afead924a66e71568674a73efe49848c390618e521a2a95499b1ff64f1c791b67951ed558fa01282618554bdc6ea0d23bd568a8ee8fa4b9c23e83e918118518c4e96d96ea420998c3de1d1ad514006ff39fd77859590da9ee94d091591ea8ae6e960d84d0d52fbd1f466c7fdc77d03d6fc9821184774251f11c89d0910bf96c178872a4778744f35fb64f2a3f9266d37de107f45f35aa28009c634536eaa7948999314c66d13cdf8fa6493091a3d1af22ddc4b84d0a0d23b2b520cdfd07f46f7378cc890566df8a624c2461ca1c86bb771342b72ba0bb0a078d5f48488a3d2ef11548e9684ce5b0b71e3d1fe1f85706bef083fa34567995ae4b19be7675abbe48600c5b5248725,
0x35cd3d3ef7e77726843726c2cbd7edf559231371332835977874406b5bb9ad049b37bf3d7e6d895c9744a3135b557afb17c86dd54b06b644ddf78745d0b663330eb5a490c061e67592715188d0939a7a1a48ef083fa3230fad6efc767e933665c3a8742a935ddf8a836c80d33734347486c0eadfdd3126fa51f4978ee30230a26628233aeb9237bf77b65eb81e3e2b7dce84e3bca3f84a09e8b782d1d7d86eb8c89921373b1a871de5da8cb516911c889b43afa49dc9f06044a00badf5976672ec49448430849ebe97be604614274b75efef083fa26591a490e4a67453920bf4faccdab545077cfdc4c4460d4ea1d08f58efc541bc334553d0c90d1e223e7978a62c4dccbc8a1261230e40e544d5405005d85e157e357e225b85b4b90454bbc4e1020540548520b34e5cb0c33923ba2ad0ae83d113d57fc6909e3d1992d2a129a2635,
0x19292e83e51850c524bd043de1d1a490e4a64866593e266d0327ecc664bad6180e3293a7510f93e549a2a4fde107f452eb33a837262c748ad6f71f4cfa62fa3492a913225112796ac32d0f971d0729331230e53840f818b0e1380089d0a02904474ce4895515916133d2112088ca4fd2d02d85ec67e98416e2e02f016848eabeaec2bc5fa4223916c00ee89deaa8990fde107f45801d0a4fd98cc975abbe5dd24872533a332c9fdf89c61c54623421b74e6f68a0869118efd4f4dc4a878205de6148931bc87e07a14a94a05805e1592ef7841fd1bd5898f29662133245035bbf0aaf0110577bc20fe89fe4f67ddc8f15f2751d7a490e4a2744c05fa44a773d6ad5381e18061ef14d14f114f42c3fe89cf2d6827de1d1f9a0136faeca9553ca7bac98a6336410b2ddfaa6bbfa1957f736c0ebef083fa35ac3d8baff1f44c436412,
0x3325c4156b0c1159131fba1e83ee68bf0db8823a8c5d0cd7df99775ea4fe18090665e3de5cfd56cba53423a62584755fe2b1f49744a4dcf8ec26628237a829232cdf7b8a6cd2d02742811bc8ae52dd16862f4c12128f1c5de1d1f3d6b4f3c659a6739d56fe9488a089bcee8ba53425fd141125bf3ef0e8baccda9fc7c96863ca3cf5f78744cca875aacd952aa79514c7f07f865a1ef083fe98beeab455dd72d08e948332c566e7e47f8d0d531f497336e3f89bc1235ee4fed45c94014509aa87aa0ca103c927ec824070b90f227978ef083fe38b33233635d4f7e65c7f0c0478c8301d3e33d56cba657e978fa37a1fc03d6fe71f452c54c93317bc20fe8b6e3219450ad6fed80993c9e535226c44a01e3b22727c8144e4677463b13c5007295d87f07e9bb14714009709a05524a518524554b0927ec95c731253125d2b62be58e714,
0x37841fd18fa0ccbc76549ccef553ca4a48a6c944c4f19b5e514132e9cd4c7adfbcbb7c918728931af136ee13c5009709a15d95894185dbc6af96d4451e9778c108e174b274dc1372f7fbde1d159fecf28ccaaa6b45a32eefd32d1179e3f1f583900bf6833848fe83fe9eab9da112c1d3073cba25ad906078fb6d2e6bbfb9e8b465c932461ca24c4cf5da1aa4731f5c526628270620cdbc6f155064beae92e82df0d26df44e850223a44aa8b08ac97299f15d74e4ba666fb74bef083fa2d0cd851f497a93ca33a336442ebf89eb1971231260e513a457b517226e706499357e4c10c3a12b8c97d93e2aaf894c20c2976a2ba90890c8e435425d2be2a82c059825e89d0a044748cce1551611597e59e46090915d03cff8e12f71f4bb593432663fbc3a3b3
]

private def stream3 : List Nat :=
  (List.flatten [stream3_0, stream3_1]).map (decodeChunk 11 256)

private def exportData3 : List (Nat × Nat × Nat) := [
(1257,0x80000000000000004211400142000000,0x100),
(1260,0x101000006020000,0x18),
(1261,0x2119300104800008,0x300),
(1217,0x81097a011686054d,0x126821),
(867,0x8100000000000148,0x10),
(495,0x6300000042104140,0x9),
(378,0x18000420000000001420,0x47),
(491,0x1000b040b04000000000,0x0),
(368,0x814004420000,0x30),
(497,0xa4000000004c,0x2d),
(584,0x4002004600460000,0x80),
(316,0x10000038000018080000,0x47),
(317,0x8002001200128000000,0x43),
(479,0x6008000042800078,0xe),
(722,0x8711400102068021,0x1401),
(807,0x2842054,0xe),
(837,0x10001101110101000000,0x1),
(367,0x8209300100000000,0x34),
(446,0x420042000060,0x3),
(210,0x8001408124020109,0x401),
(575,0x8089308100800141,0x689),
(656,0x4400100410040000,0x30),
(796,0x4280000000e0,0x3),
(609,0x10600008024,0x28),
(652,0x10000118c01000005,0x107),
(841,0x80009200920000001200,0x3),
(411,0x820a428000000000,0x58),
(191,0xa080000001c0,0x30),
(816,0x100000000000000000a029820522840000,0x2002),
(848,0x5e08100800141,0x549),
(954,0x4184000001c0,0x1),
(955,0x41e08500800141,0x28b),
(983,0x1090000004a0,0x28),
(997,0x80008201820100000201,0x3),
(92,0x8009f28726860149,0x118841),
(231,0x80030003000380000000000,0x87),
(180,0x4084000000ac400c0000,0x204),
(157,0x300208820000,0x6),
(312,0x8000100126820109,0x401),
(501,0x4c2c040,0x6),
(648,0x8020420042004040,0x3),
(531,0xd7114001068e4041,0x2a025),
(839,0x9300561366a20108,0x2000),
(793,0x1501401100000000,0x70),
(803,0x4101620142000000,0x80),
(445,0x8000428126020109,0x801),
(682,0xc300428406860309,0x8049),
(762,0x4208729030000000,0x100),
(830,0x82a0c281c0a00221,0x7f),
(866,0x86a4000002860029,0x21),
(557,0xa0000000000000000200e2004,0x3),
(725,0x800000004281c0800201,0x21f),
(560,0x8420000000004020,0x2),
(353,0x40006200620000002200,0x3),
(651,0x8820007a981a365e2008,0x3fc802),
(223,0xb140418000000526,0x911),
(338,0x808a0000a300,0xbe),
(245,0x9721628bc280a301,0x100d3d),
(343,0x14140410009004040,0x20f),
(458,0xb021408300000126,0x821),
(167,0xd701768bb78e2369,0xa08d0c65),
(217,0x8309668b368e0129,0x206085),
(265,0x83096689520e2108,0xa2104),
(268,0x9041600192040000,0x100),
(270,0x442c040,0x6),
(273,0x10424060,0x5),
(195,0x8011040d00000000,0xe),
(225,0x8309200924000000,0x1c8),
(178,0x8309600b74062108,0x38504),
(395,0x40008600620b66084309,0x80a09),
(413,0xa0000000000000040404a40000,0x30),
(214,0x4618320c0509,0x1109),
(189,0x40006300630000000000,0x0),
(314,0x8000000000009e0000001e0000,0x3f0),
(218,0x200000000005c0000145e0000,0x780),
(145,0xc400000090040000,0x18),
(356,0x1000000000000000000721200124000000,0x2c0),
(453,0x600800008048,0x6),
(206,0x10059005100000000000000,0x0),
(294,0x4141c00b08000140,0xb5),
(357,0x85196281b6040108,0xc000),
(393,0x141c08924824101,0x911),
(471,0x10019001100180000000000,0x3),
(478,0x800098009000180000000000,0x3),
(61,0x1141000010400000000001000000,0x1),
(40,0x820000001a00980000,0x87),
(207,0x10424020,0x3),
(242,0x8401116060128,0x0),
(162,0x8100741106824108,0x2200),
(202,0xc40000004108,0x28),
(97,0x8000741196824108,0x800),
(259,0x8501401190040000,0x180),
(193,0x21000010400072000003120000,0x8f4),
(197,0x12000000000000000002520240,0x3),
(170,0xb2030000a10900000000,0x184),
(201,0x800098111100990183020000,0x110ea),
(199,0x4c2c000,0x3),
(196,0x13e0621030420300,0x1402),
(203,0x1228609110420000,0x700),
(208,0x200000882000829e1437c60000,0x3f210),
(211,0x20000000000062140034460000,0xfc0),
(215,0x20000020210083140436c62200,0xfc03),
(54,0x8100850107020000,0x162),
(64,0x8600000006820000,0x40),
(106,0x8408000004c00000,0x28),
(2,0x8000009,0x5),
(37,0x8100240200000000,0x18),
(41,0x510242000000000,0x18),
(77,0x8101852100000000,0x4c),
(190,0x420020284200004c,0x5),
(176,0x4402100600000000,0x30),
(204,0x302304b00000000,0x180),
(216,0x511304f5e02004d,0x18011b),
(220,0x8011900106900009,0x5),
(221,0x200a06808468,0x16),
(222,0x1a000b00100009,0x5),
(224,0x2500242200000000,0x10),
(94,0x340000000000004c,0x1d),
(95,0x8110821100000000,0x20),
(219,0x200a0f828548,0x32),
(237,0x2002300a06800000,0x0),
(250,0x1000a000a00080003,0x87),
(67,0x8010000000002100,0x3),
(101,0x280402840000,0x30),
(182,0x808830020000010a,0x184),
(272,0x4002440244020400000,0x3),
(260,0x4009001000000009401,0x8f),
(154,0x4010000020600000203,0xc7),
(163,0x400d011120600008203,0x200f),
(281,0x4010000060200000203,0x47),
(256,0x601900124020000b202,0x101f),
(99,0x840034060680070a,0x2404),
(42,0x8010000011840106,0x1),
(108,0x70000042100000,0x30),
(107,0x3804030c0000,0xa2),
(114,0x8011050000000000,0x3),
(144,0x8010000002842040,0x3),
(62,0x8010000028820000,0xb),
(49,0x8410401800000000,0x30),
(72,0x10000010c00080105,0x8f),
(98,0x54011000000004014,0x87),
(172,0x11c01100000000c000,0x3),
(15,0xc11148008b0a0501,0x231d),
(233,0x8420000009084500,0xe),
(234,0x84204000cd0a0108,0x110c),
(236,0x2402810000000000,0x3),
(103,0xa10000002402,0x28),
(160,0xa044a10006c08642,0x2a02),
(239,0x8040420042000240,0x41),
(139,0xa06c000000008248,0xc2),
(266,0x2c4004c02402,0x100),
(267,0x10000f031a0000000,0x3),
(275,0x1010c000000080101,0x47),
(277,0xb1046901df88878b,0xd4119),
(278,0x580042800000,0x18),
(285,0x82108210800002100,0x3),
(244,0x99124710190080120,0x1001f),
(286,0x10003100310000002100,0x3),
(282,0x9041000806000600,0x10),
(105,0x2000110c000010082104,0x21f),
(138,0xd100680047802610,0x8201),
(147,0x211000002420,0x18),
(82,0x8010000000002080,0x3),
(110,0x851160010b0e2101,0xc02d),
(131,0x130000000000212,0x30),
(117,0x851160018e842409,0x18005),
(112,0x3020302000002200,0x1),
(120,0x8000000009082380,0x1d),
(124,0x2520310106802028,0x880),
(142,0x2000028082900000a200,0x207),
(149,0x20002422300300221400,0xf),
(136,0x10602000000020601,0x8f),
(13,0x26e2e905cce27639,0x1c1ef1),
(63,0x104012401200004002,0x3),
(79,0x40010000409100000090,0x3),
(151,0x42040008c0a4000,0xa6),
(30,0x2320300100200008,0xc2),
(32,0x861000002e000018,0x220),
(1,0x8000f060009,0x105),
(3,0x8500000000002402,0x28),
(5,0x280900002402,0x38),
(6,0x840868040d04060f,0x14905),
(8,0x8240600082046000,0x80),
(23,0x300445042402,0x60),
(26,0x2100000000000000000c210c000,0x3),
(20,0x112202100000000,0x38),
(25,0x114100411840000,0x80),
(28,0x814000000442,0x30),
(33,0x2000000000000000b4009400000,0xf8),
(29,0x805010c0602,0x140),
(34,0xc040802400000000,0x18),
(38,0x820a000042800000,0x58),
(46,0x60862000000040c,0xc9),
(47,0x840a400040000404,0xb1),
(48,0x801031048c040502,0x112),
(50,0x840a700405040406,0x2c22),
(51,0x6100104070c0702,0x102),
(4,0x200004a0702304021181,0x3f),
(18,0x418000000002504,0x1b),
(52,0x861a000000000614,0x231),
(58,0x10c010c0100000c000,0x3),
(68,0x100000006020000070200000000,0x8f),
(70,0x202000006060000040400000000,0x3),
(71,0x108000011401048000000000000,0x47),
(60,0x652316c82f66590c0000,0x831bee0),
(74,0x8448f6805008240c,0x4101),
(81,0x860afe214f8c250e,0x185080a),
(84,0x61200004a100500,0x41),
(86,0x9150f01091143000,0x2049),
(87,0x2c0000042840000,0x10),
(115,0x108050805000008040,0x3),
(57,0x840004c00000000080c0,0x87),
(21,0x10000707120500000,0x7),
(56,0x165000006a0c0508,0x2682),
(89,0x5400000c908240c,0x101),
(93,0x60860004308040d,0xc03),
(0,0x8418e8009b24240c,0x18801),
(39,0x2c8084100000000,0x4c),
(73,0x80000060600000f0609080000,0x1f8),
(100,0xc000460000000000060,0x3),
(35,0x21000000013008a000042844004,0x3c3),
(130,0x2000000000000480b0009480000,0x3f0),
(143,0x21000024a100002420,0x4),
(45,0x82426101c3040000,0x600),
(132,0x30110011000000,0x30),
(7,0x40868000f0e070f,0x25095),
(9,0x4086a000f0e070f,0x49091),
(10,0x4002000088200000,0x18),
(11,0x75216c80f06090c0000,0x28ff0),
(12,0x800000c4200480c0a00000000,0x43f),
(17,0xa00020600000000080600000000,0x87),
(43,0x4087a014f0e070f,0x235091),
(65,0x8021000200000000000080220000,0xf),
(66,0x2275a0740030804100000,0x1f),
(36,0xa7483b2d9d123581,0x4e92f7),
(31,0x20010000d0510000d010,0x80f),
(69,0x420000105200001010,0x3),
(78,0x60630004a182588,0x3006),
(85,0xa442a12189002400,0x490),
(90,0x8646a121c9082618,0x19200),
(104,0x210000000000094000002840000,0x78),
(19,0x4087a054f0e070f,0x461091),
(75,0x6081a05060c2608,0x6e80),
(111,0x10006020000070200000000,0x8f),
(118,0x1080000000000000000490c0000,0x0),
(113,0x2100000c2120000000000000000,0x0),
(24,0x64e7a054f0e270f,0x78e2111),
(53,0x620841082048,0x82),
(22,0x4c02c4000002402,0x20),
(14,0x64e7b454f0e274f,0x1c744231)
]
private def exports3 : List (Nat × (Nat × Nat)) :=
  exportData3.map fun (i, bits, signs) => (i, decodeClause 133 bits signs)

private def stream4_0 : List Nat := [
0x1da94f0af080a3394f36372a855c76ada551207b0a795934aa0aba338f68b00aa36967b91bf071154a8f614f46822425e7b9b4b2c24bc870f41de7ad2a3d91a0900df9ee6a3224917e7a1a57889919c3d853c404890a7855c585a56857ca70579a0b90f46814f6a7dc4dd236414af4facdf609b702e1a082b53ee25b73c34e59e89083ae1c664d621983cb600604ea8ccdb90c8fa97b1dedb7a68a819e76a7ae20ada5e67234bc6aa0fefc4b27d4531047685d8a78a70ad0b08f413a9528ae8af08c2553dc56419e20a55c8ba83e2f067b53f4b713a23a08b02ff965f36e600e97ab12ce74a163c4504549f9369d5199a3bdc1b1e31e6b1f327707141b4b4bc8722a3234fa1da17646c896d4fb8c661a72cf4691ba46a16e360901be6dc4badafb1206a7e96e2eb4f00b545bd29d6cdb9c11dcb24e80b63961b3be2d43a26c02ff2ed850930e60277f562822592f238240460240,
0x15814e1eb56a40c539b10857440c41058d1907a519c5ac424568a8448848cca0411a350354aa0a9c4885adb104a7179696a7dc4dd090067882098096b1206a7dc49000644c08c38b66573c34e5aaadca66dd92ee5729c54d631906090353f37ab617f33d16dcf0d38902765a9121c72d88fdcb352d2866886e1c5f1206c254631696a7e96e2352d6fc84d6a8c3ab66576436e772240d4fb8ab833f4469fb32dcca6e87e8710f30158c511056a7e9716516927c4e2e232890027452d62d89dc7cb5082a9f13ce734e59e36a7a43b895a11811a20fe205eb396ff85a43b5fb91c4584564d63232b3dc2c24bc870693838de22a342951ec1a4d3d01a46d8f652a349a584ac9c1c451616d2d4f12f76a1a41eca54aa32b55ccaf5bfc8c688b032b7c4caf5519550ad8688f8068b6341bfc8d558b00af8f832b5581a41a4d5545565461a2556d8dddaa342951ec76ad5642a8,
0x6ccb77883883f08a404bb45ea415a9f1a4f1f16f71184144814f739691a73167713dd536a84987181194b68447712ad534340f2cb50b6a2522726b0c9158f4d95b874895b1601824671031551e91583d832822311202ea94349a9f3d68f96c46114e16a4641ec38715916056a5a9aecd0f8741358accae321c3a44ad8b00c12338f48aa9ee3f722424a65044654a05cf5b69697c550d40e122d1e9696a18918c71cb7f9304caf53f04813a2c5cb60fd23ea1600888b95a1396779ac562d54644096d1b517d18c16cf588acb9d64571181613283270f614f1251b56fee584585b4b4bc8711911ab833acd017aa7662b4308d19b56bd516b69091583283272230f61250b214f15a6fee470ac8561b4b4bc8722a99388e084b53ee597b3ac5ac17b431dcc0a12bb8b54658138a7fc8fc1b0ccb62308fd1c40a70dda210ae8818b1a320f4a338918848ad15a95995098ac5d246244650246d,
0xcb89e2e8759bd4fb89c875dd1b2eb2c7457f35c1e2d81d009e2e7b0518d525716a4887b9ac80c884887b1a65d19c478cc2026026b07ada9f711fc302bc41204c4f555b060a9df5bc77b2fa41e4220188ad1d6ba9f71e2c4fb6cfc19a78fd2b5785384d6c32bd7135d2582764271fea7e96e30f9dfb942d016e7aca4da8828691debd2991596a1fa50f0947103f79253cece40e8b2e2bd32f8cc38e234871186d5a9f3f0a1faf094654721471f96d342408ff53f049457542d88f96a6f678b1367ea78ad4f3b85a15ea7dc56c0262b88c38884abd7aeed11482bd4f90c570b4f19f92d27548f8a65b1e7fae49990af53ee30786cc1bb4364d5d62ef85a5a9fa5b8d1c7e2b2da3be802754c98683e436660f9feb1b8062fbbb74ae7443835448038c9e49e89242ec2bd7148e48c17a17815e4e4240da19ee09a2319fa774f,
0xd1f04ae1ec16e34ccbeb6ae1b4b73c6a88b4844ca1ec1f016e34c4c6adab56d2dc4f9aab173f255473c8b1aa4ca4c815c1764801ec16e1f034c4ecadaac6b8f16a464aa9a9f7109c122d85544ef960ccf4f01358550d3e0a1f0b1006047c1b0947c14f67e93cfd04b9b550746cbf5d658e88d7f33a03e0d4fd2dc4c08ca8bf48c3a29dfcd6c17d1a104ea9ce79163549083d83e099caa1ae2c1c3d88a889c2f02f42b89c8a9db4b73c8b1aa470546d4fd1eef51ccedf48cd1fc30343181195614bf3e087ee3782a3b3f1d12c7e6be87c1a9f7181c96fb421b37ce2e795f03e0df1deeb530230e746ad753ee304813aa89d6c1089f27acc1a7d6ba9f715a02dcf491532abf594e575ad3d9fa4fa1cfd04a7ad9b3e084a3dccaf53f45098bcb60d627749014afaf9788a3a23e0d4fb8d1d4f775ae3bea8d6c26769e4b7f361380636884a,
0x38733d1c419746d1cb2cd203f35d260f2670dce794f973b48368228163704280ececfd27aa86a7cf8108a8753be75727ccecfc03a8d9e99eb5634f6861fb8769da2175260f0c8b2c740e251532667ad710dcf8292b1686640d4fd2dc6199541561a396c037690e7eee9361ddcbd3e6d08c00c04b132e8ccdb2ec58cfcb5527c0b59d0aaa1a9fa5b8b16467f7ab129b92051b31f812e1f27ad218918a4172c43ae0c98d91a08c1934a662cd3fe42d9e4f59e5882267ce4a064d1b11791a85518b358b18a878967b60b20c162353ef99dcce5ec97558d4fb8aa817d17f3a32ac68f2e610b11cfae56c154353ee2e91dbfda5ea3b0df21bb0141d56353ee30f01b0cd99f34f3e0d1994c215436875fc93cf837d652aa07c1c5ad6b5d4fb89f076626cfddba7867ea3f32a30268648cc2ac45385a5cad87e556216bedab56a57045444e44015e3e0,
0x1209de9d21e312812b88988c85b9319112b7e7406482d1ee13c1881f046a80a78cda5916e7b4a97a6622f0f73bd6a7e9643efdcf2829799cff2ee4b8b67761ee77887bbd4052c71923c43ad23920a17482d21e46a45e85de2348988c1891df36ec7c0c0121bebe77f6dae172401ca49a77ad2fa31477257dde352812988c1ddb59346a45e85ddcb48a0899271dab5d1bae66ced1b4bc2b4942dfe9a40ce8cd356d1dd76a467e6a67485701f0d14a04a64ae38dd9b5d711505e1f21d2369645b9ed2a660f80f72433536a7e96e2e854fb2f9cd99aa9ab9ad1ae9cd88b73da89211201218589a9347c13193385b9a8b53f4b71f7c22628b5cd390ff4b4f1b335153f45a919f9cf1a998a87911507c12bb2f16e62ada5916d2b1539e6a7dc5de17f08785b2ac69e77c6cd0f31c67a710230055291cb35271282551724a4710da591697b4a8b0cf5a9fa5b8f17c77b550,
0x330822d1f01ec4ce7fcd60e7f62fe16744a9d5758c7f6d717f63be7761f01ee4547f6d4fb892d6f87b1849151a63dc6cc9400abfb6a7dc44bab3667e26aa7c8d6a69cdf1353f4b7170e68659683874632848c7ae5b0bb302c297e7455759854e8173c8b3267b21ec1f04ced5895fea1fbcbd76a422430be72a2c49c4f65a9f7ccece8ac32fdeb1ec9be4b314326a8ddf074063a0bcbd76a7dc4377ca9e7676533d3e0d9eb17a0bd24f866a1c5ebd1a9f716ffe4dc1eb36028cabaf9739e17ec273f63fc25d7a163a1917a353ee313ecb8824106eb60e1d4967e5fc5960cfd602a0e20190b2ed230e8b56604ecd8560622623275c5706a2d1482da5916d2a6631b0f811924d3b36c4fb2a79d9d33886a7e96e30ccab01bad873f61dddcb2169da1d9920a9f65589b31df3553573c938d3881c60aa522416d2c8b73d2f45e456054868b8d60f25abf4cfdab,
0x4f21e49419a1f250ab54a214b94c06620bacb0cac4c0335a3e83f83f5ff8c76c15dd88104f21e25c27626052c65850818e19a53682eb2b32f0fa1026d2c4245f4c175fefd1a9d18a61178a90b30a815a1588810b22df05d3de54a55a2b82a4d2a4298298d2cc2a03de55a5482b82ccd20453a5382c83ded3de5622042c85422ccd2cc29853a298d2ca2cc5662cad49649a13c5491b20c369645b9e97b3d22b76dc49b6ff5acb7faa1d62f9104ccfcef576d4cfecef5a9fa5b8ebf4955858e2f46825a85ae85d5e0b9de9a1183bf63c551c163ad8d8c90709deb697279fa50eb17c84c682668858e80a9ac2ce6a0b08b8224bdcf45e82ed09be60f72503bb02ad352c166e5dda209b5c47b82699899d9182e9c89d80ab4d4b045b4bbb7f673c8b8224bcbfcbbbd22b22f3500f734f26626734e02f39a6312d31b53f4b718ccceed0f96a60dcbdaaed0902ff8f6507135,
0x5b8e1c654cfce8cd29d224c2e60f03759c232a3a5d1df12ca2362743c2cca1638b77739c3a0f9daba3311393e873f458daa65d1a351f82320945ca374cc198d1fc08c052355aa654e885b12a320b946e9996aea7f9fb0eeed10f910456aea7dc4db16c3170846b5ab1fcd711fc198e2dee1999e91611691599f8c732305dd1acb974ec46a3201ee198d4fb88cc0fe1b62d862e108d6b563f9a9fe7c2361ddf12b1cd2c1c2340fe6b886ea79dc2117a6adf807eb53f4b7170e68267e6959e98691a086ffc85b39813483470cc6a7dc6b55a813aa82412f4525eba1995616c39f99eef05cef58521bfd4146387b8662098f8180acb073be82ebbc0cc6a7dc52812b88d8e36844a61c2d136618ed4fb8c3cd9b469e77c7c0bf4cfd07776826d5c0b3003420f73c62432cf11541f0b91341563a028c91d6f1091d05dbb30082c1c3ade2123a0bb0610515218e46c,
0x1c5c38ca89a8949b7d717c2fe6b983c58e3a0a39df1cd79cf89d8094b53f1393e8780a274e7d67618fd1aeeed10b1d3582c39a280d26a32a1796fe7078740b3935a39cd13a69aeeeb384d5ae231ce1c6544a5d7746cb9d27cd73078b3977a39df1cd12d01bceeb3a018ed5fc710842a1f5643420252d4ff3eb3b0c7e8d7777c97a34462563be7ab83818e46846a1e418ed22018eecb9624c0f215015210c8012812b8e34a624025d95d6e5431db4b13c4f193b1ddf5f7786265b6eb92e2d924887bb56244a425275c5d9605326027c2804fe65a200274182518522524192200da59351361292911296bae308476f18b1cbd11896eb72a2a4d2282264924a0eb89e3268a85f4432a0d18e6026006841ee78c58a3522a326432fa59ecbf5c8a124863b47a92b9280590a2353f4b22dcf4bc6b8663c65fe147f0236a94443373e6756198e16f97425fc198d4fd2dc52f,
0x2e44508d48ec2795c6a7dc4de99f8948a90ae32e749f3684c59b30956788a124919088094b53f4b71838d7fbf7cc64de8be97e17f1a09a31a38fe096902f4f9b427ef16c5864c6cceb12acf113114250230326571a9f71338314c5e5cd98c68e904ae9cb3c3b8450924549a9f712800192909502896b48eec3ac8c8c9a4e60492597252d314d4f2e634748e98e9c501a9fa5d863f5279fa30750fa332c3e255c83fe25a16ced20d1c6059739ef99d04d58217107307eb59f8063f5a3328fe1404ece90bd32e7f3021fad710dca0292d0c253fe252259d01df41ca035c50297b897073be280da5d27df5965c83fec5acf12c899711281d63ac8c0c9a4e60092597252d71a3a9cef8968147fc820251fcd4fd2dc632eacb50844c81ab53ceced0bd2927f68630284895d19fc12a88907891a07eb53e3f85101128018e2ff0a4a5cfacec31fa33a7cc2dcb28718ed,
0x6050938857db233031c6b7cb43084dea6a5b7b8ad45c87e914111ae31cc18ed44c43e38c5711193b858ab5da5b898361f8f6aa6ae6b46b86bc44228cb213d13b93c85d8deb48a85d1368b236551724461fad4fb8ccec110b9c01e5f903f99a98c0cc6d2dc5ad8fd1ad042c17447c98371ed54d5c31da9f714c917d30555acad409c66063b8be3bd8fd4331643ee50e59927d87cfa5cc820bb777c97a3017ccb3353ee265d19290fe044a239f2f4b0fe70793b6006840df166cc253fe259df3bb0f723532643c5f460891d977595c1646a7dc4db16c316f953cecbfac32f439e4bbd623f2f657d867e252d4fb8b870fd1b62d862df2a768435a5e05deb0f5625d19da2051f841c9727ad233f00c7eb696e2112881fa35dddf2d0c1b9f0197464a527b071f8095b79720ffba5c592d0a5f3beb3c6ddd9a41a38c08c132e570eb6085c41cc1fad3341dc492,
0x1c7a3f6a5eccfcb9f9dcdffc3bbf2fa364638a32c83deb1ea7e96e3dfb5471fd6f04b5c5eddafcced20d9ff3b21fa1c3004d6193caeb15a8fd76bb4b716aea4b43358084638909822e9da9642690df76bac68898384485af6031db4b7122c6a9cf4bd3613691686288ba9fafeaa83d0ac31c13a2914cba388a8880d8e6a5fc5f5974165c61c807f831c6166168450a8c7608fa554fc4cee763d44a44c1d81c8d4fb8916676080884bf0bf8beac7352d98c0e42242290e611746611307311185eb954f84c826c4f0501191c207237b51721744dc198d7c9aeef8721ec735f9b42300084660b6454487584526c8e618418c0091753ee2904135ae3f040a172174242ed47e88a88c5d916c9b439045dad4f79b22fc27a32241698017d364e6866112114887a553de1de45e46a154198d1fa1983de788e546635c53d13b93c85d8f7b5f5111a0f1de4ee198d30e,
0x1be6c34dcd4facb41c195251f2a79dd8703527c959f8c500702951c560e7409b9a9f710ddf2a79dd8676476906cb13607e84dad4fd2dc521a19a1e5fc5f58b7faac1b02d806f65e7dab9250cba3cb99b2436afe49ed607cc929a9fa5b8981425ff8ba8cd82200e228f653e63b46b06ae486d4fb8eac3b81613e568455b32e8cd807f1feb90d08b30ff9acb2ef0fcd7a139e99f2f0300393d9f87f353ee2ab29f5a4124311525027048b615fd55f2a79da0f2114cec121e1322e905a9fa5b89c41811874262020d173f35b0602afcd703783c6aac96aeb8cd81ac28eff8c72fe2d5146f05f999cb211310f870925353ee3ab0efc683c84465d19c444504c056c0be9f33bcb9cf2436a7e96e22795e090d70e20c08c3a201aab25d18f9aa33600edff6b0a39da3572416a7dc5d2e653922faca5570516335c6aaa2e4981187426200e22a3360,
0xc0877d47252d5fa42ca3fd7ce7344a5a9fa5b8b581f235a6adae9cd92f73c8b4b2ada611b00dd2682316463f9a9fa5b8def8be3b1a413e864e2735c6aa1fc4864da68e6aea4b4826e33e1e4a4ab0b6177cfa7c5869297732e8d6a8cdb2ef249f84b81c4006b26ba6bc4a07ce778b1eb8a7f1df27e6a7e96e2b1b2d04ef8d820f0f4ff58c93d5fedac43923bb24f3263dc3108d49f1a9fa5b8e2f538382523579fffec37ca4a2c6ca77d0f4eed27a5e45a3e22d6460ba761296a7dc7464a577cffff61dddf2a44b549f86c04b5244f86bc054701ae91a9a695f6793dac901894b69697b9e35c8d496c0aa926b8ac6ca77c9fd0f4eed9793cc719e948b5931ee1ea46afff5e49dd87b9dc93fb696b549f835c97a353e702a9f9a9f03740a8e02472353ad9372a4a625a7e6be72500f53268d49f1a9f7168658a6e2ce2f53598838839cd3ae6ae54cfc4b3603be,
0x716b02003e66b485b5d39b25e45b9e9655b3604c27047f8dd268318646e8dd725233858c6ffced53a4252da5b8c4dc418d8ef9d09b01b0894b6964009b4d5c3f9a9f71759296ac3b1fc0ddf2a79dd86764d33607ac7ec58e2f493e0e219b849d1d7a9fa5b8b575247f108a05ab66c0ff5c85987acb4260291e3f9a9fa5b890da81ac08007f1a79ad1a71ae9cd92f73c8b4b2ada15308d82ce374ff69063035a68e2dc24c2b9f1fcda5b8a6d3575248024f219292c6cac0947539df1296a7dc59f90b17e99e9ac94f776ba5b0494b0daf210201927928202bae4443102e88c84a5a7c8d60401a9fa5b8c4fb2e201bad83575247f094887ab0edd64bb29fe3af53ee26c077cffa3c1dfb0bc1d6b3811bb88030275ed2d670f70431a5c231c6c083867a7761ee758f542f04c83092839ac48e9adb175ea3524e43c93091c948eb58a171501003af5c49496365,
0x6b46b149d0b0042c42e42f0e626a26126b0a45aba9f2a07ca9e677ac2e259ca4f27a9fa5b89df51db01b08a80b89bf03c99ad659a1a2e615f5898a6541b095987cc2ffe6f44be02f42bd094d944230ad83d2565967205a13ea1985aecbd11196d6880c6439c541a9fa5b8d6da6680c11fb4e3e5a796c1a80264d4b2d236a9a640daba9fa5b8e4d14d81a75b1f9a02cb34e5aad3c436a01fcd4fd2dc4d71aab268a6c151d1c7f3830adda8773969d6c7e680b2cd396ab4f10da83b5d2520ca0a18119318ed5d41e42284a252d5f668886484a4245ea88083d2581165832b31c718e2f65cf6ac04d14ff8f821622a3c146076bae3da887cb8742c60946ff9641ef76ba3f8bed0c88487c91003f9b4bd58773969d6e180d00c08c99a730a6369e4146a01fcd4fd2dc56a1cc9f404e6b8d54eb2ff0a3f81deac949ab83753cedc40e8a8785baf53f4b,
0x43e533821cc2be65a064c197cc758e54b4366a63306338d3de22822a4c430ad815982d0710ecc4f0eaf860ce3c464637a22d0d4fb8b066710fe5a1a8ba4f27ae29197703d8221b5753ee26159b360704e4c26b60f953cced10f599bd4fb8dab9b5b009e6f53ee2f953ccec1688b9fe644d62d5d4fb8daab606709197703d72a6760c5f439b5d68996c949809093e7358527cc779ad0b10a00af26466f4e810e894be797852400779261ad22a3230b12126d2ac8851a006a1f2210eb1ad6a7d7d9a22129bf03339ada1965a2ed921dc7be6b31d9898a660c464637a2338d4fd47475f668884ab56d5d4fb8e4d14d82a3a3afb3444255aaf99dccec121ff30a11730ad4fb8ad87e66735b432cb45c87f9b01064c98c08c76aece47f2d5c2c9e4388abf254141fcd4fb8daa6c0e09c984d6c1f2a79db882ac4cec17ac012e2,
0x9fa5b8ddd4f473c61bec312dcc1737a151a41ae25f9fc5b3d9f8bb0b7136fbac6b92f73d3012d81582ebae120c9966b83055130930554d275ea7e96e2a7f3f9f67c33a5b02fe039d49f188898618801575eb8b6a4b8441bda228f63d4fb8e5705b1bad5653ebcdcae27749ae412355649b054765a3b3f44e4f7827e20eda67e19bded6ab5fc2b0fe66f0b2790e22afc9505337a9fcd9683e676a799c8768891db9a066f5c4b428a132e4a4f26c08bec21f2b04c28778c9b0fdb3d4b43627357cc326d4fb8ddd4e9194760cceb94217383f8340dbf2664cf29db3d793d89cd4b6f98c00735c1b651310f88d8c9b50ebb30bcc00498ca8c8c3bdc9ea7dc6d56885f684a2d0c9360864e4cd6d0c21f29850df38f22161f9589cd511a7e5a1a9f715ae5a060ccf3910dcf4646188d2227f3dbb421ab71f93de4cd6b2cd0cd9,
0x1b0227356c682a8513399ac34773e7f69059c3562f469283c3ca4d04055d23b046c60ba9fa5b8d8e0bc9d86d1c78cd20d245a02540e42a15432a7a3bad0406f4bdcf19b1025b1ae02abc5768f2ec75ea7dc5a218111f4936005c1b0aba2af3e9775baf4888b40b4353ee37735be5a2181023b95b0e4f53ee3619e316873e9775b4423d44d819f6505c1b1ab1ac527cac085a1a9fa5b8a9e8fafad80de5d9b980eb282dbe8541967e35c2de2dd6cf75ea7e96e22ab4423fc422a26c0d556505e8c1b3c144daba92d60c08b310edb923622635844c4501d01724cc2d0d4fb8a9e8e78c37dcc166b8d558b1551e112ec15753f4b7132a5e2dcb802d83065b89b57525ac16607f2ae2f15769697916e7a5911169ad11b2262290eb0fe6a7dc4d020ad1011ed4fe1811126ba4d86768df059b041753ee225dc9e32d83e7b5d,
0x4e615753f4b71bb58e3468485fe4026c865040d2379b03823603613e63dc0f71a36a7dc56279dc9ae2151a36a7dc6eed0cb39b908ad819d6a7e96e2680772ec1bcd81c11b01b09b1a0a8933a08b7fc7b55fe4267520cb6df31ee32b17a2dbd12dc17e5d9a4d4b1c67484868ccf7fa1617a76bf35fe4268480cacd19d6a7dc50a9aa21f018b5db9c5aff2134243a9065c29f310b35c5c00c987b8154e24e418442ad3cc0821342436432f70f983dc2e59596dcc16e0bf424de3d9fa0ffb59acaf6971be7dbefd8d105fed62664c7790aff424706d97587b643e44c17a2fc1516438d029399e90ceb69765059a4d1b166991b2ec2f84643da9a92ff25dd499f9012265fb980ea7068a85d9a9fa5b89353e4d7195a8e7d2ecf5b067e2f4dcc4fe6c005d9a9fa5b8c5b56d426c0e08d80d84d8d052d0d4fd2dc6c33c67dda6778441bcd828ee08037ec58e,
0x44e6a5b3263cc084432e81ead97b675857e35a2fc5e87a86e9041399265d9b4b718cb442f158d4f473c89583700a4c4cb62a80d6026a7404e9572ec17bed1ce2260fe21117e49846cef4e01e21825be4e417a1ea64cf4055d1d61d01424cc2ecd45045424c274d368740c5b582cc7cc7f05e2aea7e96e2eb1546b89d12f73eeef93599d1762d86e6537dd2e12f2374beb2a24d82011c11d7a9fa5b8b9e4584567cfac717a1767cd2c8ee97868c379b04aae089d0d8191b6125f3a1224bb36caa534c3962d9f9a122668da9fa5b8b6b16d5b509b03823604023614431f61ae3076985b5535731d3583c91184aa8c1d72ecd4fb89e3586fbb4ceef58379b011151dfb006a158e9ac4dd0a218fb0d62d3cf93a13a6a7e96e22a9aeeef92d033a2ec68e6906923465b0dcc073ee804196da081a46f36087a70447b602c7361365f31ee32b17a1722da2621f2020b21c693,
0x13a109b66a64cf703dc849a9f717003269a8f71a32151b31ad6c081ead97b8346d4fb8b003421e7166cc689ae2e7a79dda6e0064c37c4e6a3dc2ae5e43d39f54d587913312f84f8519389102041b22aeb4230140542d87187879a73d50c434163062aea7e96e3619e339e9e6882aa5e45d8da6771bdeb28eb1cb39493469db883ed17a0be8750c394e66b07fb1ea7dc5c016c18389cd4f302110cd987257e9cf167f5de356ea9a36d8e1c99fa2668cb54112ec5ac7029dd8f53f4b7153d1eef4155ad60df61fe416e80bc46d01bb5809717499cd661a3aaed20fb4d24968c3046c68da9f719bf9f4bad833f0f86b0a7129dd811a22930887680b344d4fb88aab613b71053bed17634443c0bcee6e0bc06b1fb1575f83c44abbc5d9a9f71fcc030aad33b8df4758e59ca49764edc405e5e8fb5439fd4268939f1c06b450d8791575c0183,
0x2730bc09f6a7e96e352b61d373ee5b55fe8486c89f42d7662619c38a6648976aac5b570c835a16ed6ce6cd7553ae23206b48a8378ff2211191180e02730c86a150ff682a3c8c849142f4321a2a99f2166247904facae0d0f427da795f334459a34e2ff67790e8fdc630c3443c4404a09ccc843cc8a5ca8b921542e89891027c3204f44f8a08a683fc27dae2cc04bc50ca40a20320514a4c321b4b8549409694509435841f3109912e540b42cd9a9933ac0bd0b92a63108802c80aa2619216ccfb6971b4b97f13219a9933dc7062f489887ca98b20abab3e7cbd3e62ad4f662667c858b12dd7f9840327ab65c28c92a75c5c017e253e99ead90cc3771e6488a98b42a35a4421bc8c88c07013990b345d04f06212f10ab69669059a62033473493481ad6a7dc5698d13aae05b3349ad2130dfb994c7baa57fa121149b2e14884afc464718b227354eb8a284fd1506289b,
0x44c54c632b2dd8c8c0879171d75c51b9110522c64c8ccccc850d63d71662660286b1ea7e96e2ebb1be6ee6be4cceaa423e2b6129befd3dcaff3a916e35c9789f54eb896e8a83d09802751d8d927b2740ea1a4d30b7d5fe27a6d9ea67c5beccfd3b30b45a8af1106d690027c3d05be9e57cd633b31367e1e464215e22048813e1e833ed19027a2df667e85af649eb4f2be6b35d989b2161c7909eb45785e910864353f4b7158ea91ae4bdcf13e5b059f3e5e9f319027a25a84a28c73545e700800a9d8863ecb4c2d1a8a2b5c530162e010e497d13c8e73ea9a4d593a0ee2cc9784f5a3dc32116d5b5093d2c61e9d0a0017fbea6332445c0546435c5c026b10cc1da58e88c13893932327ad19058d969e5bb8343d4242ff25e40044feb1b99224502a321ae30e497ce0191c6f134f69ccefd5356190d716d773d373a5e2607071ba5f595c1a554e8,
0x24de9316ea45fc6aea6e14c40c20fbc8972a13ad4fb89431aa4f58b9d9ae1e53f22249eb5c40f6867dcd678d45ea7e96e341286e7d663a8d04b4161ba917f6a7aff270f8c40c208a17764df79125e8884e544402c87182d398a1b53ee2e143dc8843206b88a4718b202d39b93d4fd2dc6838be7cb71a0944d72c3d7c56e080b359de3604383610f72242290e61436a7dc4d5574c5bad468b35ca482cef21c0b71cc1e67e64e617827ad71702d9f4dcee7c78c6b68613a13ad08f89aa3a9a274c408a03a8ea45fc6aea6c9bef2213951c62c80b4ea13ad13a1ee4521d475244270a19016438ec69cc275a3cdb9c589f58c880ef139887875353fb93571763a2cef1d5b2628eb2dc7984f88808793984eb51311485c8b7d8a96cc630ffb75eba8c83ae8ccd2a53684bd8f5c46f7554d39a5575d4fd2dc5d7cfc58f317c2292ae171725a84a844c,
0xb3135ffd149d79121390e3286d4fd2e838b33e2dc344286d7cd26d03c5fba2d140b7782286d2f8589e4f2a0f277f35fc68a60259acc62ccf8d10a18d26d03c5fb4502dde08be353e92f8880d135c4a19142731762204e84be05ca1b53993e8179cf67328617a4e64fa05ca1b5148b717217a8aaa6830259cf47a8799148cfb53eb3e7ec333ebb9a56aa8b7522fe7bc7b87de1ee1ea4be45044605d67b45a280f30f125f27d110517ae267437ba917f3de20c3dc3ef0947e87a92f0cfb53ee38b366129aa1ab7ecceb53ee2821b37da9dfcdc016c0be1701a18fe6b83c3c6b0c166743780e8eb546ac772f8d5d07823a09a99d6a7f9fb0eee5f0ea45fcf78f70fbc3d43dc9805f1b45b102281100f327d02e3c49ccb54692f8d711eec59e52294ec798a1866690dcda0789f393e88ca8bd711bca181721e4be286d714ec4e6178286ddcc072081947504ea8b40227a,
0x3165b6ae2fed4d661a11ac0ff3540412ae365dee167ffacf696e24f4e791635c97a2d22b1ab044de1b525a85c006f9ccfa8b62ec2b8d85354e86c0d4ce82557041d84f646035431a25a3be564fc504a244b5a4bc4b44eca344b5a4bc7292d28d1cbaa00a1c3ed95eb8c391a22086460ba740ccd26d06f18b3f97f1bc6a7e96e3412dc5b0f9b6b01c68882065c8c1759a1d44e8c58f10ccd26d06ada9f7113a5b008b8013d12d427d4c21159a9d018a1ad7f9a19b63dcc284f5ae250c81c8046527a2d81ed0c6b3a03c69ac4713d6b6a274275ae2b1b2c3d0df45ea7dc4a18cba340e40875a3c8957e0ff96d9f6bab3bf9c1e2d81fcd5971b2e628fb135fdacc7fe5f145a231c60ba7114368f23e72660a017c6a282260f20a1266517ae23a850dd5422a1d043b5e18951278c814598f98663fafe18116ca1b5c4be1038f2b13ca5f89dfce0f1a29808a18bfb53,
0x3853ef22330c1c64e5a9f713556c3b5d1995f33b3fa39ecbf6bb09081c8206a8ea3a91a5ca80f7de70a62039753f4b711bcd821128ee08d80d844b45e8729e4d73165fc7f3556c3b5d1995f27f473d9725ad40273440e4106dbd21ab8b39753f4b719db802d812d1e58335c81c6aa2db57358202095df10618632e44043c8884b5a9f71c9e079041009b6937a483cc5b4317f3a93853ef31012d6a7e96e2b408a1afc2a7960e0f0d72073165b59827644c05538a378575009038b6db2de15d4fd2dc4f2a77f325adc9e5835b083c08b802cc8b1ae4bdcf45a4562db3e4b508df398bb0ae2741ca0be564c10ab2f28d1392cf53f4b71872a0b3eab6824be61667e5a82dcc8c17e18964fdca741e32052021a5f2d60e80cfed2dc5664b50a146fb3bbb3480f534717f17d16c9da731761d87e633a3541d612a7b2cf51411305c89db53f4b7128635c81c6aa,
0x12790d6701cbf0b144d957fa07a1106f35d268e78d61d3cd81c11fb006d81c58a9710e78b23d48d725ec9c8d08c91bb3fa9f71d8a532520bd7ee944b601b8f724d77aa764aaf98a2cf697537be2f8e8b5989d39e35c979168b48addaee59f50a16ced20d1c5fd8b7a4a1dd1b468d48c87e11b8b90953319fd8725961c67e6d96c7519f67f53f4b71ed496a11bcfa8fd1b0baad806c0e09daeb8a0820731025f755e912665c8c174b61d44d4054d207f6ba9fa5b889d76a4b50a146fb3b4834717f17d62de92873f460e746cbe8cf23ccbf07e0b446d82583bbb42b353a031a2b874c13ad6085c41cc8575e907f353f4b7128625a059ae35562cbfb53397b5bb3fc2a5e8a7a3ddc37700b0daba072925b9af3ed60734b30db1fced7696e33bf9c1e06ee00d08b31038d5c5b9ac2a69e7dac10109c8bc04a65cbddce6bff7305aa954be111a15d,
0x29639efe32c7e3c97a2ae60ba52a9ff5eea8a48849d42c8c7d172174d7a756bf4c60c58fe4bda9fa5b88f50f30bf42ec7fbdf3dfc675e6e0631c79b039e2aea8984512aa2d11076a4bc729481491412886bf54a1498a30e5d66027c282536ed7716b705f5157598b3dc31ccf87714a9cca9caac7d4fd2dc6a6029a4bb56903c6b0da392e4b4840e007753afd54e885ceda9a412d6be6eee0074cbf4dabef0e5daf6bbe23a9a982615d70058e80a6d4c639e3dee336855daeb3d54f6a74d3b13a6d496e0108953ae2a7a3dde4a379e33a902dcbbb5df9cee4aea4d0880c9313adc5f8fedc0147a725d7141c5f243c3bcefe678d77a96d496e0108953b52ea5a9b420a67a9a7363fc8a48844dce62b953a9ff180c2dc80a58e5c8e78f406cd82c7f914910879a7315ca9d75c440232cdea7e96e39b5ae55ac96e2d433f85
]

private def stream4_1 : List Nat := [
0x3665a06c0854e08eb0d80d8519d7163ecd8385b86289b4e88cea7d9f97e167afe2b88067ea62809e3d7f293b96d61ca326331201feec3bbc2d2fd66df735a1fe3bc442448230d7ea7e96e34155acb4120312a5b90f8cf82f5e37d1e1697eb36fb8ff2211181192243613603821b074d3987a0700c9233b0ad4f8ccacf5af53cecbd0f2a326a97f1ff5fb8b63bd274e877f05091230f30d0f14675c5c01b5dcebcf2a4bd3355d49cd1018bd017471bf5fa9fa5b889d6bdf77381ec7355d48bfb93406058de6c0e08d80d84fbcf709803d5afdc5fed458fae278c6bbbebcd57522fe63a0322922102c590570e34e6d7e8f53266889809791bb1f6978bfdebd4b1b4b97d6d2426940ad7ed2dc46f8c8e58f1b2fc85cc08a07425547cd7ebf4c68c52328a43b1398f3467632eb1c82281729553a87985f91ea33a3d43b8a9a734ab19d,
0x12d1d9b704690360b3d3d0aaf42a69a614808e996aa1d4fd2dc6158cf8f0ad2474cb1cd21f38598da38fb1956d7a66906c0c77046846c01fc49bab9e35c97a6025b02b19d4fd2dc59ea32748b9f9d4a869e6c0c77042fe58c6846c01c8244eb8f59a498bc3bb0b236afb9133a830c0a50a34769d119d7164c7a91a07292913a06105e353f4b713c65097f6a6d083904ecf8f59a3607046c013a49bb50b23268b08b43042a40ba6a28753ee3fb50b1cc3d9a1b74cdc20a98fa554a44a617250eb8a3e23f0c10a902e9a82c9ae28603991f629489442f1b5a6a09d6b1f66c04daa852aa4a4508fca1d1e61e261c49822050ea552560b949753f4b71756c0704360d9bf574d839a11b52d4799870882a753f4b7159bab603821b06cdfaba6e7efd83a118b53a62448cc675b09b1a0aebafd5d375a8ab2bdfea7e96e3014b1cd1039e3f3719684,
0x9fa5b8a84910d818ee08fd8d8161ba89d1ac502175b2678e50f225233f59fe71cac718d4223ef1b8e70f431d33f52692c076a37d14c9e84f08981261a442312c733c6c8c119fae2f489367ae47209e3c4f07292907906113a1350702177767ddb525a68887685f49e84f09c84f35638c691f088cf25a67e8a644c8c4910278279a280b6437439048a502b1b93d1390a06ac718d23e1a8d31b51bad4fb88bc24d41e4402f48d09703d4daad846fae2931fc14027a1ca4a48dc6112713d870050353f4b71228f7dfb3257e1270dc85006e962948281a8f08b04404f5ae3b3a79e31ac9101261ac721b42274c913452a3b5b20549111f09cbce3943058ee9c221226a450a644c4e5a9f7117849a49c5711a11887abceb60861d3244d05c79129015d7117418818a4f6178d4aa4ac9291446e8f8295a3cc3c49308d04411dea7e96e219faacdd4c50be8536c0,
0x37d1d9e638dcc8f73c6b92f22f17e3c29d3625ba276118446ecc3b771867e47dcfba3f5c4bf1159160ff9199027436fae2cc8c98bd4fd2dc51fc5f1c2a5f87f3200498665d4ce9317f3a95c9721d02d836a8114f7dc0f5135e8cb8236009d24fc44f92411d88a11fa2f94da5209f693d11311478f8eed63b444097119d49049817e1461e64b061e14821e250f165c65a658196f1d712701f651050626029452af1da5e24e98230ac2237419036a0930cc50328fc2b7637737816ade48fd4fb897e20423e9e6c08fda5b8c678b0b4e21f367b9e35c97916cf4d2e151e05029fb33c635f8ac742cc6ca9f674d9fb089e2b6427de3a9fa5b89b038200db01b09956ee6ec6e86e67f23ec47cdb8bd25c0a06a7e96e2cfc2b493ab483603473821b06ce9e78c6b14058ef18445b26d52e698cfd1cc2cc6c10294298b766c5034c48c50c6a1d,
0x77d6525b3f2fe34adb4784ba3a4232d7e8e4127cd8bd67ad7ebf53ee38b8cb3f2d806ebf811a4824c36798a18d3dcef9b67f259d21a47cfd2b64510e9dc71dc74c49234a17417269a5833f59f4758ef1b3f676a78cc6753ee3478ccee0f19eb60bf84b08824c33fc7bead6d19fa9f7180c3a43a659c1c714cb035a998d2d171e33a9f719dc1e306b60bf8eec111ea67b3f53ee365c5f8f0be2b6077c11a3ac70e6170418bd9da9ce9bc753ee3afc59df2d23e40761e2f68f8b3a63a4e2ace0e1fab5363e2f53ee33bf9ad841e06e117761ea67e2f8af14b1cd10b31c877e2278b640ab8d62f58f1dd3e4be3a9f711ea602f48766c0c703cbfb531ee64e0e12911a072b17afa00930deeb1cb68635c532876dc83b9a9a4933d4762e4958cfd4fb898e17e3da1fcc816c0133bd4cc51c5b5fb4b71d7ac51365,
0x33d73e5108e55f609bd18518ca344844288d9faa7b55e52a74873a6dbf17c67fc11d4fb8fce7787794b540f3485cfe76e3957e67e3cd6b6503519b05ccde8c2bc66328dc791208c19fa9f7147f9442c1bbbe487c3b3fe66b9926c0ffae55f089f9717c64547eafb2fa71573a3957d81b8f2d48c823b5fd56159068c2872af947c796a884464cfd4fd2dc51ee71339aeeef9c384c0f348db90ff3679ae649b03ff735b2088d439e3547bc9b033191a3e23f45287087b127823b4baab5b42b20d0e55fe3dad1551abbc6d5460ccfd04995b6851afd4fb897e78f0a7e5b7348340a2d54d711fa9f71595596e2d423e577489e33af5b00dd9e1158b3f2fe024c331431a6d9d27cd73c558ebbd86e9894044c4648ec8f02c03a0924abd3a0d4d8fe92882802a45cea7e96e245a5f19d7ad806fe3c284716628b1d47,
0x3adf910ada6d64404642f5ab816460466464ad8f11364084b84c04f0a10a0452c4a8a50fbea492480bf0874cd8c20fe7fd4fd2dc4d71aaaa5abaa753f47bbd476180f6fb4bdbd4ac72fd7e6ef56fe4610838dcd856ee6e86eca9d4fb8f17c6b18f75c736033425a031fe358095acaa5ae8741af1272a776eb1cbf5f90edfc96cb8fb7d4fb8f17c6b18f75c736031a33425b9c40b6df53ee365589df51e82eec6c1e9a7ad949478aa5639eb19efe541de2f8ce809e9daaa7406f74fe5c567ac750753f4b71a0b3f76ecab132b6e02bc4c51eb12316c0373be7f23a267b733740d425ee7a2b615bb1fd1bb9888fba9e11d7761f01dc49a49613e67ea7dc5cc932e99c94fad6819fbb7af47d4f061599e43847cbb77a434034887a3f53ee3f39de1de519e6b9926c0ffdcd72c11cabe8930af2edcd219fa518df2212275c6bf,
0x58ec28f85043bd5a0c79c4f04f92585e92b12901708ea4f2581190b124b50753ee2c04b19e9fd9b004753ee2618259feb67eedd95b665f10dd6c0efa8e74d893905467761f028d2592136b67ea7e96e25b811dbd05b665328314f13a6910dd6c2673346e66e867916e7b3d615fd1bb1889cf1bba9e7dccfd67afd6ad071bb9bb30a7f84b8b67761f01dc49649a17e13e9be54941f719a65822626426045674a22a67e8f91370fa28f28514a3efb03658a9d71b2ac59e77ccfd4fd2dc4e920f277f35b00ddef4122d2f73d9e9a5f1e151e16388cbf266de57f41dcb2ac5390ef85d850133bd341d4fd2e8353e5f480ff2fbd46b1dc5f1ac63a70eb0876b22023217a46046446649c1881e212a4f10234c9709809e1420a594614a095283b4b3363fb7378f0add0dd8fe8ddc839e5d4fb8ad97edd3aa37dd63bf266dc7679b368befb4b74f17c67f,
0xfe3ab3f82551120f130d5dea7dc5fecfc841ebd596e2c21da3e619a9333bd600d6d0dc0d82e312bab3ed41ddd92712a9630890898789161ffa9f7158acbfdf26b5a02dca7ecfd6530488445ec5f85bdabfcc201b30de0df0db23b3ff53f339ce3d673f15418d5ada01e3fa7bff53ee26d86e0d50ffc95e0354b73d21dacb9c3e66759d4fb8ad806ebf965589df41e8eeed0fe2bc506616beb8539013c13efd8f862563bd611d484496daff7a9f71602f49b01ae64bfd6321fa9fa5b89d276e0f277ebdbb4506ebf85b957b2ac4ef9dd8238b77c73762790f13ef48763306b86c0d10ff704018e544c3601782521191130c22390e6477dd493813612a2862991325dea7dc61e6c14f928f102ab650fd1cafdad92520f743f53ee3c5602f48766b86c003fd9fe1f155b4bb8402fe232726bbd1ee87a5225817f0e50d80c423443f423c578a,
0x5df9f422e2c2d7d71229d048b1aa62e6284ca1f008c6453854926807a8dc90071c67682afb8f30a1190f82275074d75739041a8bad90a50f67eca362e226272480152a0e98609329ad0d10e0e897d8e431317fad6fe6a8df95b214d6e30ac14450454ff889c900465cfea7dc4efa8e03418422f3f178fc4845fe0e4267546e7c07b4b33857daa9ad1ab823a83482917a7b3c5288c05b817488e7f4c304994e88e4105106907b13f3546a7c5fea99b3c53955fec158501ea5225372a2f43e092ccfd9548c0879181ffb4b7195c4ecfbb22d2f7fc1c00fc67607f1b3d22c22d33f37f9182f654564d47127dabbda5b886ebf9653be83d1e1fc578a0ce14e41159cf01ea7fb6749eb67a9d96e6157f3e78b774b2c3dffa9f71bb83808f8a9e7607f1bfeca4b67e4205f2816f59da464b7161292f9866b0c072371ada41c4ab19c736c,
0x82819a0ea7dc79f838824a0f8ad806ff383bff7371260ddd7d8e4356a8ced4c5cc5051f3fb0f7c8660fae261b6fe6f9fadccf898385bba022fb56fe7a9f716823bea3be4e4313d985a5467761f028ff6f9d717c9df3ff73438f9ec1e8ebecbe81dbe753ee265e2f8cbf282a79dac32f87cdffb9a0f3892fa0fd82871ab77df3152de91366c9e3c1f546bc080108047c3788e541d4fb8d5dd19df35a0f2002fa7cf56b4593519b011f53d2987ec11dc28df28ec5bd07df3da4fcfe7b4b1aa22d2f4584706fddfd4fb8bd27a724d82afae283c800be9ab23684049e4a05b418a174d0a6f7cf53ee26d86e1926bd4fd2dc5c89a096c03767e1f493dbff73edba320030150ec14388391b5dea3c93668dc897cb7985519b81271b8a83ae30f3be83c3f6bfaab5b3a300fc4ca07422e7f53f4b715b00980ee6c1,
0x3e7a9fa5b8b3e27f4a660939f30ef1e14bfbb8686aac93322da31cde8e2b3a20dc36d5cb2c401efc0173fae261dc30b1586e77d77ef9bd1db98e41c53ae74177b4b713da0d2388b7378f0b8b1586f764b8686aae3b571a91003583c334cf88c3e7f53f4b715b03bef7cde8e7441b6e82de6ecfcb774ce7e5efc015dea9e767442bd9bfbce811fa9fa5b8ad77be6d4cfaae268fb292cd399fd4fb89b76496c47ee59ac082196e6090fb21291fa9f7188aea78ecab1d9d3dd08db8fd0dd327cedf32c55ea7e96e27b41a47115d46e6f1d969e6dc6e992df2d832c8f8e4e12e56e8f3b7621837733fa9fa5b88afdf67e86833daad6b91f76b51eb2967eedf3ee31c13b0856f9d7eff9ae1b06494ea7dc6827aabe394220c81dc43e6b61c7dcd8377c49d338f1191132273170f87cf53ee26c082592671f3d41e,
0x389ed071148fc7856e615c1d3277d475f63a2d5b7420d37637701f53f4b7148d751a01b929fef9ba304e12365f6e890b7621a37741f79f8381db27aabfc105d949707069ce9e7f53ee3c13199c35551724c08b68db8334713a65e1383b0247d5b9e0ea7c0e0bb292e1a0d3a8b93e94c96d3a351cc08e43c607d30c4fe94cc123a318178cbf0d81f53f4b7136e5aec9f7cb63e71f30f53e7b41c1c176525c342dd1a764f8f0be94c96d5a5d1a8e72107d4fd2dc60e27f4a660e2091d18d77a86fdf32f17c75742277c375a2d5a9f26a3f79d94cf4f12bd67d56d0923f764c83ea522582560b77d76af49abeb89c80ae8e77c1bd4fb89978be34228797e3bfab53cecb7bf3081339137bdf4b2604d99a104a46c95895c8f5cad5f53f4b7136e5ae6bec9f7cb622323ff378e3383d6049e421fa0fb72dea19,
0xa5fbf73f9817697074cfa40b118bcd7aeaf420bdb9fc17e7e4253846ee7446ec48dba1b9a0fb4b3da0ce122291f8db98fc9ba1bb9bb343a9fa5b8fbe0505edcbf15ad804d65a923f0ddffaac4d0780ba9f713da0e23e315bfeb603f098140bad3a7afb2eb2463ffa9f7160ddfde5bcbed51fe606b669805da5b407bf7388cbd6e524b8a0160edcd07d4fc7e6e5b05b59373d4fd2dc5cfd337460c6cbfef9096d21a64f64b62e58fd7fa7b41a47076e603ed2dc40e61a67d2e8d7afbf5795ce414f473beabef8f8a60483d0495595f53ee27b4186f8a83cbe9559b9ae090b6aaf92b4557da5b881e574cfa417b7c297e1b159df4de8ebe8bec744e29ab6e641a6e86ee6ec03ec44c3a2704883d5505ef17c683c61d55824dbea7e96e2d006ddefe4c465ea5b11fb9492e280583b734afb4b,
0x66d69439d53a371787e556c32479032e91350374add3d62434c94c983e123ac28c243e0b1d4fd2daab25ab8b68e328fe5d4fd2dc5cfd33ee609ba486365f7df53f4b71d7cdbb24ce0fb1cfd360b2ad7f7a0cbf5e438e5ec3062df0cf8b6fb4b71dbc1ccad900bf197f0b31bfed8def6c060b8234ccc0cc8fe0fca19a2f07d3803829dbffa61d11824898ccfd0eab860bd7163d060988aea18e9ec1f79c11c04ef6fa9fa5b8b9da01826e9efc1dae59cf00032bea7dc60e6dd935777e16633ec32ea7dc62261d3509c121f52d845f873b3a877f412393ec338abea7e96e2e7e99ba306365f90f4a86ce74832fceb235a0fa9f71abc1c0ab5c99f4ba35eaef9ee2727cae83ccb39012ddd8377d7177dff39060ddddfd4fb8f8f8a6577d0797d357559bc1216d6496c1b65250008da101278b78931dfd,
0x123b4bdbbbed90096c6a1fb2ffcddb01d51c120931666527e9f661616efbbfa9fa5b8fbf27b64f557e0e1d1a876b6aac4f8bd96b4420f2d3ccb0cb8b61e40ce1823ffca0c7bd5da04d32b6b13f21aa22c86a2e8f0994c5cb650791b0f82402bfbb783c9e09a1e27c5eca46dcc3974b4e9e7f08402593f5c47e734c1f7ba753f4b711ce2eaa8414f60b5fdf9996d37435f64b763c819637716737e04fca7669916c39d4fb8c2c1261d1109c1244d6c2aa7e8a79d9ff45c87ad82770a7d927c9fb3531c476fa9f7185c252d74468b0495589cd4b60fd2931739a416f7e5e672fa0193f58f049f6444c785d93f0b1183ea7e96e2b5defdce2320ef1c7aeddd323070d6c336b4a1cea9d1a27c5e1f94fe1e42b66a123a9fa5b8b9fa6fbb04dd3b31b38a7997e772121cfc0d2e9d4fd2dc58f41d0df73e66b6,
0x9fa5b8c9e1b3be5b0ebfbe8e8f39e60afb125c529e776e66e86ec6ee6f095c8688b6424cc1dc24eb7916b2bea7e96e2b5defdce570597e2b349d72d82fa04e26bb9c312a666e9ef8dfe4b68bf9321e94cb1cebce438480c7c38de7dea9a4fc8d3a9fa5b89b7382024fb1b09b00efa762b53f64bf5f6a1cc3a22b79b3eac125e4ea0dd8c20efc38cc8dcafa9fa5b8c9eb40d0477cd81efa3bab04e417d887086a9edbebc013241d044c13a2b53e5ce424fd4ccaeafea7e96e3cfabfe913c1218717f762b8680ddaab25ab8b68801ac28ed33e63e2390ebddea7dc556b5d13b9ddef25b74239034e53d1c9677cafea7e96e3afa3dd68d3896b4877ca715cece40bfcb98718450e138248db7c0526796883583763bc665df532ab6d7731334e3f4d9f3fbcfdde47d29957e2324f6c9eb070e8d43b5b3aa715ad26fe537c338,
0x71d7e87ecc4e72bb0d154f9db0733f7ebfa139cce753f4b7185c256be7611109c127a626b61553f49da9e2e75043ba5a7afed2ddf3ec3eaf7da7a129d2d3813a7894d60cba9fa5b8b407bf733282e165f9a68789a46ba94f4ccdd1afef8d96d17e4286dd2b9d10e10d24c31f0e312024745c769a1bcfae853713c124251991f664c342bfb02069d0484b84a3ec9bef3eaff3fa9fa5b8ddabfe7f4cdc3b5b00998717f39f7ee7004ea8754b93f80dc8004ad5c99b551b346ff25f90e9dceba5bbd4fb8acb35d8333b4e9f00df93f83f25d68b96e0f214a73a2b93fb343877a9f1fd25a65b0bed93472da24ed2dc7722b3be9bd1d73005ef9266fae3d95f4a1e6f279df6e753f4b7124d0fd9898ad235b03be6e6f7d1d827454f6e86ec6ee6f095c86990993077093a9f7193c9277cb61d9a384cf719649d,
0xfe1e42b66a1ebd4fb8b6fd67ccd6d160336b489864eabca65dc38063f83743bfaf53ee327b6d6c02700c6046e85fb4cd27f07c8755c36dea7dc4db9c1324127a99c1f602753f4b712dc04ebe7d87cc5ff6772d8493306d9b605e4b58dd8d38ef8e8236df9da9f96750b38d1077e1c6602753ee3e7f489dd18f9a0e0e424fa396d1df64c3479f53ee2b5d73f392eca69de7d4fb89b738264f9cf5e0f9f696e3af97fd93063002d62dbff3a346ce811eeb4794997dae77c6ec69dd2b434ed4f198dbde7da5b88ac3677cdb6c03ec6c2d7f53f4b7173f4d32b5c6e9efc6f9f60bee5f6ea909f14521bb1a73734a6dd07f0751c3e7f53ee30fcdad14d3acb148e846dd796f99673fa9fa5b8f3f77b757fce65f4ebfefdccb5016754ea90946645feae87c93f889895826cd1b2fc87a573a21c21a1aa4982401c64f24f4176bbd,
0x43f2c6ac18ac91f7d2f4ad24c20b66f85f51f4484741a891d16e23029e8fe8098c2b679e5b3aca4efee494c9c35da55120733cfd4fd2dc74711435f3d2e02b405b8bb4759378d22b665d5b8e001f1c823021e23c168e0e3419389292fa57458c544799efebd50098016ceb245e99d6193bf791d49d572eadce607000f8b47062cc46043cca0c9c3b04942a91a057458858c798404b595748c5d0fc28e33a0ae328cd923b4b67867225691d4fd2dc5cfd394ebf37637460b7346cbfef90dd96d3c71eb926707053b5390f77b4b436dbf65ba8df1ba32e43bceef53f234321b505eeeddfcff9fd7e9746f7c93693d5ada876b489f94cb9e40b620195e292d775499e3febd4fb8876b601380657824b5d8333b4ee67c8ea849df7ed27ab5b1f635a19c797dfddc86fdfd4fd2dc56bbdfb9827d7693d5ad866d68e8c75543f978713,
0xe385214966e26621ea2319302e2dd4926666e6702908feb3533414852753f450996c3d30080e8cd26830439dcf01afef5ecadf696c00d09cb4ce2388701f1c2a10d25e418ce2c02be3da01d712d6608098c25ff76501ccade338b00af8f68074830aa96b560adf696f714a8d510d0e623a665d88a399a19b09a12faba87b89dcbb791572684ea9bb37325e09224a12a20a7714443c4748ed2c66864861c36ea8886e84beb8c8a5e09224a12a208cca05a2167223b96c191d4fb8a5de67153b888e1a192ee0ceb74509b0010ef50d105b1cb1a92411c40b06952da3188ac1ec1b847429e21e2ba2c65445523cc1a04bea7e96e30b84aadc26b614553cecb62223868643305d6da11800877a8688e58d49208e12f02c16b0f7cb6a2b1ab9571ab0aa0b08c20eb12fa5ac601c196d0f8eb12fa9f71f198704e8b048b605b0a79dc4470d0c8675b600,
0x2ffae3cbfdd8288c8a111c0b9c62dc9c1a3d8c468688efdd1411181738c5b9382ffb4b71014205d8e184da19aec13bdfdd90e2975833d930231bff4738c19c8699319287c0075c788c08e111867dbf8ce43f9faaefd195510119c18ca98818c08330918efdc890929941c3070a2a8c48c00b8c10ba2af29d1595ff5b619e29be2eb1c638f11c11822368f5779b6dbda590d25ec99fbb8678cbf11606a3cfb0a8f71e3fdc890c19141118708174626ded2c87092a86c98891d923c38024ecd626f338aa1cee223875b80b4230046235e2b0ee43dedde5546203b4b4bc6a88695288256c604ad05b3124fee4346c17415c46031d474a545711805105088649d31fdc868d82dc63a9f716b98ad02113052f4ac5616d1c62dc2ec53cc708c0e40437622ba19214228e67631d854758f1fee4488d91fbded2c870929ee287b19c58057c7b4efd720,
0x2ee440ad93d4058f41a102172ec70c27c776438a0cdfd5b0ce0c793e52da6b4a3b5c2bd1248692f1a8458bbd6bc71e24ed2dc4e0bdf4760abd1c644721e5fc8699319287c2ffa62e3c3e0d7846889cd70938bd11935a3bfca554119802a614d5ff53f4b7153cec9267063c92fc2da36e8a2f7d6c6643bbc808aa8840232a6e390d25e3508b1c7dd19121255fcb796c87c3f3c7f1ac111e45558113910057b8fac98a80479a3da5b8925ff420f7b04ee43bbc808aa823d190d25ec99e3bf8f816f1274c4892fe5bc3e1e323c44417a54c53e19cd1eb2578d160c18bf11886dbc7ac9889047863a449fbaa60ce14d2b018317e11e22c2310db5ff53ee20285d0493589c411c54ee877f315982de6868158036ef7d6d8243897aa84403ae3cb72860c4745610eefea955129342094c4c753ee2eb1a3bfacc16f40ac01b77beb6c121c4bd5422,
0x74cdd1831b2fc850da358bf3ac6fea7dc5ae61c664bb85fe4dfcb61809a2baa6ec8609f55b19be52e61d47e44a6e8d7d53ceefe750755d5bfe89631affa9f7109d156c1738b614f3bf7b272195feb63360468821da1397fb91c3069577c560f614d4682a50d335f787173a8f7ebe63dc0c80b972bef6fb9fa69dcdfd30e3322fde89128ca8b7efd4fb88f72d829ff722424a4acf40b6dfd4fd2dc405cfd394d826e8d7f7c6cb68bf92df909b421b46b17f973ac38e9ab1e45821300ea7dc4064f5f45b0ea84cc38bf43aadc5b21823ef203a9fa5b8c2e6a61c13a2c122d816c29e76029790e2355fe8efac5b88a3ac01d7aa300e0cb68c97fd4fbe600d1fdefac5b5d7cbc45706df44a58a1da01d7160f1e2b3ab1791600248a3e90e75077e3ef562eef6002a22aefdc8e1572474b58c0383ebe5dcc00753f4b,
0x1a9fa5b8cd5bf92e7e99ba304dda365f90a1b46b17e75864c3bdc18ed27764ea7dc68abb861c6645fe4dfd809a2baa8615b199b47e604dd16604b07875193a9fa5b884e8b048d145b0a79dfbd0cab63368821d810ea9a11ea3dfe5fee49102470c1a54b6a2b07b15923412fa2ea7e96e2df21a4bc871aee7
]

private def stream4 : List Nat :=
  (List.flatten [stream4_0, stream4_1]).map (decodeChunk 11 256)

private def exportData4 : List (Nat × Nat × Nat) := [
(1098,0x106e03002040220e0,0x403f),
(1103,0x4002440244000002040,0x3),
(797,0x20000140014000002140,0x87),
(1125,0x2000000000000000000265a7941d58225c0,0x4388937),
(206,0xc0177fd3f0ccdfa21e1,0x1681e7f277f),
(349,0x18000000510049000000000000,0x47),
(487,0x4c200000c4000000000,0x4),
(339,0x8000000000000088814049cc0000,0x1f80),
(689,0x210000080119000902100225000,0xf),
(669,0x2100000a01190c9116149ee5101,0x43d809f),
(682,0x180000481a0000000000000000,0x0),
(208,0x2180000081a0082000042800000,0x18),
(259,0x20000004000309d3000fb1cd115,0xf8607f),
(333,0x2000000000000000a0809180110,0x3c3),
(290,0x803000300030800000,0x87),
(151,0x864a7a03cf0c070b,0xf30409),
(264,0x21000000001248a240066964004,0x27197),
(343,0x2100000200190009021a0325000,0x407f),
(345,0x21000000000b48ab421e6b65004,0x38166f),
(362,0x2120000005a,0x40),
(469,0x10000244204022040,0x10f),
(488,0x21000000001008a100642865015,0x1e03f),
(260,0x82800030e0603,0xe11),
(287,0x420801024a000000000,0x0),
(360,0x9651700189862540,0x60852),
(361,0x840000000d0c2108,0x146),
(436,0x801010c0602,0xc0),
(451,0xe80000002402,0x68),
(61,0x440000029040000,0x29),
(490,0x8204e80000000702,0xd2),
(491,0x1001180118010800000,0x3),
(493,0xb401f1014d0e2501,0x150033),
(581,0x4c064400,0x4e),
(674,0x10000010c000c0101,0x8f),
(678,0x19011708100005000,0x3),
(692,0x1d1444108000cc143,0x280f9),
(695,0x4001d04560010000c042,0x480c),
(495,0x9201980082000000,0x4),
(683,0x8e0a2480,0x11c),
(902,0x708200009042000,0x1e2),
(925,0x10204020400040201,0x87),
(788,0x801d630d4a04e149,0x1000f1),
(848,0x4004902400000000c000,0x83),
(849,0x931d7109001cc041,0x6847d),
(850,0x182046008000ce201,0x207f),
(931,0x4001821462810000a201,0xf),
(947,0x90018088000004c0,0x28),
(948,0x50051000000540000,0x87),
(952,0xa0000000240a00008002,0x83),
(954,0x80018031000000300000,0x3),
(903,0x580082020000,0x1d),
(946,0x1821442900094c201,0x807f),
(973,0xe00004c06108,0x200),
(981,0x8020000000004040,0x3),
(984,0x40088210610800000000,0x0),
(993,0x182066008000ce007,0x80f9),
(995,0x2615400142000041,0xc81),
(1018,0x19111f801c910e142,0x91078),
(1021,0x4004900400000000d000,0x87),
(610,0x9315fa01cf1ee5c1,0x11180fe1),
(1040,0x2005d21400000000a040,0xa86),
(1042,0x90018008000004c0,0x18),
(1045,0x1c01170210030a040,0x101e),
(1020,0x190010206060e0401,0x201d),
(1047,0xe0880000738200000000,0x880),
(356,0x480000041804500000000000000,0x87),
(331,0x400000040114400041100000000,0x11f),
(204,0x100310031000000300000,0x3),
(308,0x600000446000,0xc),
(357,0x90009000014c4180,0x38),
(252,0x80410000202100600000,0xc3),
(355,0x81404108000000480000,0xa3),
(489,0x4101c0307100000000,0x0),
(494,0x14011c0000000000000,0x0),
(203,0x80406008000000000000,0x18),
(227,0x41000010c100001080,0x3),
(108,0x141081006000e0101,0x81f),
(198,0x80010000901100001010,0x3),
(288,0x410050105100001010,0x3),
(585,0x100000000000000008211880082000000,0x104),
(650,0x8000000024020000a402,0x8f),
(255,0x100000000000000004011400100000000,0x20),
(296,0x9104300400002402,0x0),
(335,0x100000000000000001913868018f0e2632,0x20881c4),
(511,0x10009100910000008100,0x3),
(388,0x10011cc0000004c0000,0x7),
(411,0x13000000212,0x30),
(402,0x200100006b0100000000,0xe),
(272,0x1000e0000000e0000,0x47),
(86,0x4000000000000000010021002100000000,0x20),
(313,0x20010000700150000000,0x3),
(373,0x9040300000006404,0x4a),
(418,0x80010510312100000000,0x64),
(529,0x10000fb110000a000,0x73),
(530,0x20010420700100000000,0x0),
(532,0xc0000442000000000000,0x18),
(278,0x104c0f91142406041,0x617),
(533,0x20012502711100000000,0x84),
(254,0xc0000442000000000000,0x18),
(324,0x24028123212100000000,0xa4),
(199,0x20810000801100000000,0x30),
(67,0x1260000000006110,0x94),
(84,0xc04c82009004,0x1c2),
(107,0x30010000904100000000,0x40),
(233,0x900400004404,0x6),
(416,0x148006a0000000000000,0x40),
(370,0x70030010c000008,0xc0),
(314,0x90010000304100000000,0x40),
(27,0x4050000010c,0x28),
(5,0x40010000429100900201,0xf),
(299,0x300400004504,0x4c),
(165,0x8041a000a0412000000000,0x7),
(304,0x400861080000210000000000,0x3),
(302,0x80a400000026,0x1),
(29,0x8000000001708,0x1c),
(38,0x229708100000000,0x158),
(49,0x2000000000000000010021000100000000,0x10),
(66,0x90013041000000000000,0x40),
(177,0x80040028920400000000,0x0),
(187,0xd0000440000000000000,0x1c),
(157,0x2000000c29642860000,0x7),
(105,0xe0000012c,0x10),
(158,0x3012021000000000000,0x30),
(31,0x428082020000,0x5),
(19,0x8011210100000000,0x6),
(13,0x4108a40000000000,0x7),
(48,0x5100090051000000,0x10),
(109,0x1010000801100008110,0x87),
(7,0x4c200008440,0x4),
(141,0x80c0000005c000000000,0x40),
(55,0x10000000000000100210021000000000000,0x20),
(22,0x41000000418800880000,0x3),
(1,0xa43090048d008008,0x820),
(15,0x200000005200720000,0x8f),
(17,0x21a02141800000c000,0x3),
(32,0x200000000000000000000053000100203,0xe9),
(36,0x500c0000403c00000000,0x80),
(20,0x2000000000000000093152e8c8f060703,0xa70065),
(10,0x8430910089100008,0x402),
(44,0x8030000000008100,0x1),
(46,0x8531430c8b168301,0x10007b),
(33,0x110c050400000000,0x4),
(0,0x8000b020009,0x45),
(4,0x5092e0100000702,0xc82),
(2,0x5090c040908070b,0x6809),
(6,0x114003200000,0x5),
(8,0x418081020000,0x5),
(47,0x504110c0000,0x40),
(52,0x80204188090a0000,0x1),
(89,0x20017021000000000000,0x0),
(93,0x420050409080508,0x102),
(102,0x5092d0509000601,0x1601),
(135,0x1e080108,0x5a),
(140,0x40012d0501040603,0xc01),
(79,0x5040f080108,0x232),
(51,0x8021210100000212,0x30),
(138,0x80a400260000,0x1),
(142,0x8509008109000401,0x481),
(143,0x1000000000000000000004018080a0119,0x1d),
(144,0x1c001c0010000c000,0x3),
(50,0xc0100000602,0x28),
(64,0x8021250100000602,0x50),
(113,0x52000000602,0x18),
(88,0x400000000000000000009509e7a50f08030a,0x2512044),
(145,0x54024200f040000,0x405),
(63,0x8121052109060702,0x412),
(45,0x85097d411f020703,0x3081a5),
(69,0xc100810a0000,0x49),
(139,0x1029408100000000,0x70),
(110,0x2000000000000000000010081008100000000,0x20),
(147,0x90014901810a0000,0x49),
(56,0x8701252100000702,0x442),
(68,0x8101252100000702,0x442),
(25,0x8009681109000703,0x6205),
(37,0x10000000000000000080214581090a0000,0x1081),
(3,0x908000b0a070b,0x2a49),
(35,0x10000000000094011001840000,0x1f8),
(34,0x80019000902100001020,0x3),
(39,0x800024002400a4000000,0x87),
(24,0x840097009f3586001121,0x787f),
(28,0xb110a02443800000,0x504),
(43,0x20046004600440000000000,0x3),
(53,0x340166002f2122000000,0x80f3),
(65,0x67006700070022000000,0x1f),
(74,0x1000000000000c8000049cc0000,0x380),
(75,0x4000000903184000000,0x83),
(76,0x4016600bf31a2020000,0x78f),
(85,0x1e200aa04e2028203,0x40979),
(83,0x13000ba31a0022202,0x438),
(62,0x10000e0312030c000,0x1f),
(60,0x80018200822102200000,0x3),
(73,0x420242000a1400000202,0x20),
(94,0x8021000080018200820002200000,0x3),
(81,0x400000000000000010000c0110000c000,0x83),
(9,0x70b08051f0e070b,0xf0c49),
(12,0x2000000220000d8b110d9dc0000,0x17ce04),
(16,0x1c0000041840000,0x10),
(40,0x20000118bb10dbdc0000,0x2e7c44),
(11,0x70afe011f0e070b,0xe28c49),
(54,0x2110000001840000,0x28),
(14,0x70aff011f0e070b,0x1858c49)
]
private def exports4 : List (Nat × (Nat × Nat)) :=
  exportData4.map fun (i, bits, signs) => (i, decodeClause 146 bits signs)

private def stream5_0 : List Nat := [
0x5fd7b29618e1879272d9a5f90b0aee20131d04d2772a4273f5bcb3246b75c79221205fcef0f8cccb544503503912d92d9a5f61a5440ae3d012abb7bfd4ae74e73fcc5a79a4a187a96296b4bfb3e9b1d3163481f829e7746c13a56bfd4adf4279fa36d61404d59deced250504bc4c8cbda353ea48a56d2fb0368e9214faff52c7109a587f9c451b6c858501262b5677a46b3b1e16041449f12f1321140d433229f0ef16d3ac2bb0ae32ca519c99c05d14fb4bec3e703d1b1e551e13320ff34e8899640bbf8f490eaf4d0097718b026b481bbf9eb4d022325f71bd122516725faeb488c55088da9795b3d14d8695d1103d12251674d06a9d2b015029d697e42c2c05c5a56a5a62ce99cd50d78cce826039a2ead578f40462e6be91a953b6018136140cd84d05cb3d493302d90c6524285aabb7990a1aa14cbd0d697d8427250bb8a79d9e552c52a65f8f6be9a29a2,
0x1b4a0859eb03f36088ceb444055089547d62e3cc35465e8592f1a824f2550e42556b2f32e0f13426c854f42c6590b65e35025e1552a927872102b4991c50cb34bf2161a3639a239143161966c676fb490a1aaaede64181a4d0e328e135be5bae7c8a34bf21616263eef1a0571e808d7d7fa96c084b613fe04cc8cb222a1ca79907d65ec8247cc98e7c41ca9ea32cd5beb3cd155543b4bfab3bf550294f4742c2426ff60e332ade09902b4bf216196cd8cedf6d91321094947fe8e221b82421fab97e3e10a04552282301a85ec50887a49cc430f6e45785704a97d33530d2d0cd05c851050cd08a1cce02dc451a7e0c702587ad2fb0a012ee31d24c2772add73f049a5f90b0d4d1fcf6c868e404302eaaee31d04e4d0c596e99fcfc44e336e9349496687a824240508155b234bec32681b49c44e31ff269a5f61a5a3ee53d1e64212ff88cf34b67578f40481,
0x26797019d2ab4bec3232c9c7c8f4ac59d2a98f21e8ee2749a3a2556988cf1ec5f12a86b5054ec0955b4408145bf15808164b9b47ae47e45899e9ed9bfb021ae4882056b4d1e03e926709c7410bf1a0502e53902b5029324b46840ad60240a96e99cd72560c6cf220815a5f619196401e3e47a232b16740a63c87a3b89d268e8815a1b318f68e035a954a5898a2f849bb052141433211210e12f7063bcaf0815a97a0579c0ec1a5fa5f302f7d1061622b84d18ff01bf0715f924e8ce8cbbc677833bfc42e3ea4b02056c1b3041976b09140278ac046700b9b47aea1cce7783386cff0c0b4f00e8286451b7be0c003dd2fd2fc85868341d195c83142955e6e90257259b62ed117cfa209b6a52eb814c09fc92f228e2825d7188908c0d21813e3d690d50cbaff47494d59f71f849a51f4bf2113f4cfc356814d084bc2ab335280f135725535551e8a213111c8,
0x4684aad4aa97e99c675d44aad92022b0b698cbb4274ac74eced20c2d221af82e7e45d4d2fb080e464a0bd38f958952b3a5531e43d0944e934744aad3119e5da5f2960be262a55291a0a1c59d826607f0910990b88891991cf07792ab6881a6a891fc9028b7e2bad63210216769532206a0037f640ad69a84e3a04cdf4bc70ba4840a05ca72056a05264968d0815b2136c40a48447e6069521284e5f9a4a5624f8cb05565e40ad40a99cc4674aa958dbcbf22f11502b4bec2d352b4628c556755f4e4435e6d8d208d0fc9c79156a19f111749744aad2fb080e4659223c7ca94ac59c5d18f21e8ee2749a3a2056c843662d3527cc554b05f02a8d474e91a0a25a0991d2cc8cb1de294758672670174174d2fa05346714f01f4bdf117f80df81f90ce8cb8d73c77bd19ee0ceff10b8fa929c781ad3509c740fa4999e078e169540b94e3c0d4aa4c92d1a12ab4bf4aa36c5d4,
0x4ce0b9b4434d2fb0a022e83ca086842468c0f2d247794386cf034bec37fa999e1322f21c7981697d852f50b465101811e05123f921a75416f09c7a0248dfe674bf642c29088fcc0c257ae099b74cf7f40a2ddd6b190b6163b44049587606042ced7b4217c12f0aa4494983c4954868895c9a1a69610fe2992556c8586138e81f4933858cec2c8094a92b0ec1d3a466046901fc2c268422471e25e1554c902b580816fbcf5c8fd4114fa223c0d32981512181697d852f3c040a5c268ce2be92557be22ff01bf03f22ea7541755e3d75b5e97eb642ea4b950f30693db8ce6a12018ba65af6c54ba9a997de4686c8d96239aa1e49b8d6dc66bac91ce2d35833b156fd7466a0c2cba9351061b73f85d649cf223409786c1532c734e7433aec38f4d32ea697d86f7a33a63195e3f285ce1af94d66df8f5d6d7aea6d0c3e94271d0267a3f1a5502e5392ab58592a9324b,
0x3e3bdc45d6135aa3e6a07bea709debf13a3c2996c312cc1e06c7ddf85c3bcd2fc8584a73761bb42ed6be4b4c82e55a4aa658973f8ef6781c536623aea1de307b181cdf1b464984a38a79246999199218621560f586174345e7fe8c9012a6ff5aaea68bce798392c2e178ed1eb9af25d90e27c77b3c0e2a1a1b34de4781ec4ef2870b60647e0de9f52c09228a65a8f49294f434d2fa65f7ac346869a59228a1d1035cef0c6aaeff889e0697e42c3e7f7e628fc50f94cdb25fe973cae780b18c1dee870b532e3d0d35ff57c834e3027fa021c63fe97eb082e6d1568bcd91339e03ffc53b4404a93160a99697d878fa12d7a023e418121a697e42c3a2781e775b9f23102db0b8f7846be4046c03c0d2fb099c78cd988e868808ba0780ffd094882cf333d1750e7781b3c0d2fc8584c095677db181cde8c0497ca60ebcc78f,
0xaf8a50a48a296114cb4b28b491391086506535c012792a35a51d84a89f83c0d3b452ee9defc6780918769a5f3b03bc8fbbf113fa6fa4cd21221dd14bb4bec27697b3c048e6224af474352e9f23bcad5d66f113166faccd30ed35af1658da2c24b1df358ec1853052cd4bb4be77d5acf31b47ddf8898537c22690b4167d1d0f96379e0697cea8e80ec0ef23eefc50444fe8c2a021be117aa3f9a430512a68e781221d2b6f20cbad373946f0cbdc7eeccccc0378d2a9716a2933aa516769a5f617485da77c4c9e039e509660e7bc77b53262a3be5b48ab171da1a95debd1e959c73fe73da5f32d0442e471d91178ed2331d75f2311cacda19fcb5de86813a321da697d861020eaed1e959c73fec5da5f618ba85483a10a56c55a5f6150f160e92b85410a99697d85a338aa14664683c03bc726532e08be2d2448f30d5bb1faee1e0697d84bf5c85b83b0,
0x7ac34834cd1c4f2ccfee28e9537316313bce15f25a0f1be334bb5cc46e732995334a1039c2bc284cd83d43e04e4a20a24518500a343d5a97897dfbad0697d85335a077c7edf31688cf83a9ff267a4a91093e83b9c3a5f90b0f7f0ac7f34c83c6fa4e227fceae75a5f6173ad59dd759ccb96e007fc5fcc1cc01a3fab8a0dee90eff8c37abc45be698e0872c3a3832223ad2182102190bf3806f2682887053ceb5a418420888889a74cc8d57242395ea9999260b51a41c64b613e234c4748d700bdb80697d852392b408d1b8a3acde22df34c5998b3051de39d6b09ff0dfb71faeb38a697d84efab6465d639797093fe7003483c0e3dcb11ab92112af55118851fb154452a90a22af52216314a1452182c00cb1362c23806e8feb9b9f26546f77c7ed2474cc550e557254c19eaa22a510b588c3c0532700d66466288e7e12f069191b46518ab4908e555214455ea442c6,
0x4df03d89ec5dea4f70f4a16c1ea3021a39ce7b4bec28d073cc1ac65eddf433cabb9aa99b1f0a9074994e710a023bf5798d184a779449b899d32b4be7ac7b54295784c45fe99ec8493e70c99c1b33db50ef6474349be07b13d63dcbbb07a5f6150a331cf2c650ef6795772f690c83a3b49a99f3fce2b875fa3e1cf6bdb2311bd1dced34bfe724e27468677a1447c31aafdff2505e133d24e7b4bf2160cc535f768b49cf2cacc2cf34436d43977b61ea8824cc3369c7ab5951ea4cfabb3780aaca68c07683d5a5f90b0a6579c5f3e5d35108964084604cdf757d8c448edf74a34845ed1a67ac277d5aeb32ae748d55b84e3fee5a886a6523174d4b9233c6995a77d5e9d1a94baf6995ac2451eaeaecde02aa810768918915e7d1cf938a2eb4dc7ab642fb0ccf9667b1239da697e42c2769e79f2700896e9b9d25681099d5e22df,
0x2fc8587cff7e83afb5e2cebcbe8da0fec7cbb834db5b242771335060a00a226f31f6ca531f3221c6c7da5f90bab53425a911e69ce01a07912340d7af3697d851a14418f3d492ba86b77cd55dc90c510d2fb931e62d21a05de44d55d4d57bea3db3462854b9198eea20ba943f19a923e1a057faf8c09bac9d4434e918377e449762ed7536f7c160d4bb7ce1960d6d2877bd3a3e57e9953ad18ca21a7f5d894477d6e132b4ec0ea8d6c1e97e42c25f5af98a3bcb7e28258358c52e3ca59ebb9aa994c7a8839d011f68f2efd2fb0c8641d26539e6e1011f80f2714995a994bcc8d54f4cad51a39e81cdeb3db2161a1c2fcfcda8822f39dff9b84047e02fcbbbfb1e65e54bb4bf213cabb9aa7adb1239a31b46bd46b642c2e80ebc491d8324a8839d7526e0bf25138679404478bbcde7b903d8b07b2147e606a7b023425150aaa21b2139e338,
0x26616074b2ca50a40a72911a083b2da2bc556850556d1c6532a2ea32dc54054414068ad8469f81c62424a863ed2b2fac431211caaa4289488abc52851458cb008604d832cb088e5b45d46564880565b21c8cd12218740908e547222adad31b23d77a49a13e1ca25c55255855a18e472d90897475753e47afa6f2393456d6454c7ca209604cce96594a522076ab11285810a08a05b591e8e329979d3093128b2dc14254063ed77a1c01ca49e4ded90a9f5f4de3b26576b22aabb1f25828812ae9c8d965294881daac44a16042822816d647a38c3a0984c7dacc898838ca21b3bd0043809bda5f90b0aed12d320b779498a6bea205bf1412b68d191575b9d8fb85161c51ab0f3c36aa4adc035f113c63d03a236835207e1634db5b242771335060a00a226f3bf65299109981fd63c0ec5c681c3a5f61454e19e5ab12b6aa5e6700714889e31d16bd8f8d4a16c7da68c6947f714d,
0x6b6ded12a07722313e14e55a552a4418e17a28a29267c57e26a17ad2fc84760719bf72c463e4855725622867b59150ae1d8a05220b914514a2af1632182c00cb1362c20cf46404e33bdf167cbd67d45643d591aa92920a20ff0fc2af20c3860cd0cf4bf216113def8b419f2f5ae432a93492c3d5b713e88d75954956927aef45d4631da33a64304405583488f9630c80ff12e3492942ee1130ae43614714833a0fa0f20fb2bd0c8694e1482c5148694514a147290147697dd520222df7ac2d5a40e9b966b5d6316d5acd7e017d2fc8584ca9be78111758f9ff424ec965b6f57b961c975895480bb89c65163902167114bb88e591aab4431210e31cad05b59150ae1d8a05220b914a14502eabce92c64b643013e2b44c4c8f68ba8cb715105cb5859d19b81729817281e58258657418e05f5561549d8857a8d12057d49a49625c13e1ca55255855a18e682d90e8d8fb6b22a68a5106624b0,
0x3a479350c10c86788691015a8b007636a3a2cb710c95206385234eb9439760e73b7b2dc66b186813968c3aef4cae0746819e97d8543a33a433e35bbf4947aee1fe444e88feddcdffab067ace532934889ceba73093993052342444f03824aef49b77b274a5d63979629041856151a2122016316912a2bc4442ba4e673b2119a22a1a44c414815299c2c62b8438148d4a01ae14815299c5245262c61a244219ad20c2ae440190d198c83461d77a45e33d2fe5d42c18bded94bba6998969f26572388b7cd20cab46c2c2b8c86c7eae76591ecae4b8aa68c6572ea160d4ba7cb2319f4e258570dd5cec867a5f88b7deb0d30e98fe6bbbc2b18b1c82cc57d2fc858417849ff2406dd75aee8103287587764639466f586905ab051d368d8f13d1f242abc2b25b4450bd6d6d2936a641dd2227a3ac1451491350ae33d2dca2d5f90c863857d55855226c6390c89b,
0x3fc99ddf8df585d69b3fed1b8e6dd24057d2fb08b42e450e173e48d09014d92e2aa22cab7da40d3237ad58db96775be4ad671be97d86726b77e1f92b906907b0c447f8f607795860a9aa488b3c11515c11ee1c1b96468518df66672c2e0bcce3ad16321646fb5196e1062a522116302faeb1fad69bd2f9a41a237fc6231f1683d8abb1231c1dcde8fec799c5a36762ef288c7b39bd53c4ac6c2d1b3975f9e7c8599a33d32bb9f0b3697d43977b6166e9c4b647116f9a419548c0ae2cda5f90b0b9f02e9004b8aa84b2a7fdb7b3b005df47f54083a63ac3bc7eaec1cecd1143c8c8c7292132533324c1156d634831c96d11c2ea21338eb069858c57c4d44f486032433089c3fc445d2c6eaf4a3d4d8b30b42c20b36d165b829086428031ca8431da5f90b0b597acca8ca1639bec7cb35ec22adad771440999998580728520760848b61cf70c85057056a24219e53855c,
0x10d74d324d933cec39d2040fc6b1d670ac7204d9ac2900e7cd204b65486a761a49020ee435b219e859b7c8a853d59decee09771f4e59ca518df30f3252623d90a92223ad4ce21616310d6b09addf61c212e9a65268108edab3bc2b30751484b642c2e9cbd137c811084d20ca8962ab56454c156759b1dc107d396b51999ca4a8518df2012613d90a902eeb533885858c425a5f61758fc247e3a699896654ffaafb787249ba52dd4cf0783f1ac2d6490197bbc97154b2ca9ff6decec017785fd5020eec703e8c1d5776688a1e434c63acd6a07e3642c7c455b5a880f20f26b333311ca3e9b118b02610e30f20bf0ec2d40f26b9e5b171a9e0f26a1921810f0bf14f2a44280bf697e42c31bb461a31ef39fd32b91f63039be61092694e28c799cd6efc7d020ff222e9cdf8df4bec2a1cbb6deda37e9a659548c15e22df348a1c2e7c8d325612197f1270e47f,
0xbec311753fedba4ee51e4d2fb0b9f44124045532a2bc45bebfc5ab4842d62c153b07712d0e2be97e42c33d0b3589153a5a54ad972b077294b3b820fa1469882a4ce0ce43ecb1d2fb0bac7e127fdb7b3b005df468107763860e1f4ab92b1142b96ac759ad40afb2163e1e458915288446dfa610e30b40bf0ec2d40afae796c5c6ae10a02d1a5f90b0b6da30d18f79cfe995c8fb181cdf1b984a38248d21a531e6735bbf1f4083fc88ba737db7b976da85ed85a27cbc686690dbd2f8b474d32918ca8af116f9a450e1690d2b093adc391fd39d3bf338b4697d845a2870b468480a6c9715511655be698d203f0c153b077408168d2fb0acc9b12bd59dece3e8e08c6c91177e594646872bbeea0f647b09884ac2a40b8fc21620814f0fc69711552bc3740fc6c6fe775cf90fc3467a65773e8df4bec2a1cbbdb0fc445be690698f590b918212,
0x30a342404ae898aa4086558c3567750c1130724439931b536469cb77e227a47f8bb84acf64e084d89842a40b8aeeb453c820425a870859c98afa5f617283ae3aa58c89250f17466a87614dbbf113fc5dc6fd16782432e6ddcba0f608e09112b04d8e0c938226905e82341bee5c6e98835d1be97d84cb437268b277cd51630eba3f353fc5dc9e0892e2c44e898f219c76ee5d0b9c9c0b34922446dc9b1c19270448d4d20bd046837cf49cb8dc6906b9e994a14b095888910059b52b12c0500510e505e670b18ae10e237db9ba75cf647b2e4d88e0911d3dbbd93481bc41172c8d06f8f489593086b92b12c0510e505e670b18ae10e059b4be2cde38ddb7e71f675cf90aff57ac6fc45d4793d32ba3436f5324b31bad1a07db584ff995adedd80079345734676471434a63cce2beb0e5d42f6c2bf4d32ca8f237cd20d3216c2d13c4d933cec3bf1f4083fc95849b0723b1dc57d,
0xc759790c8b673f0d5ac75ee670669976de97e42978f53bcbfb1b6f36b26293f5af9d73bf4bf21616daed14c4102d32629afba61d734618e7e9ceb1d7a3eed2b38e7fdb7a5f613522df82901c3589aeee62c0322708b1d2fb09ab43c8bac7d690c7227180335896ad207fab9922c760f0c92ae758c7461a8812e42a98cb1d23264d38067b458b18636de97e42c2ef59cd98a6bedb77ceaecd020d7776e46be6c06c298468c6578b555d6f19f234872677eb08cdb66804351bad34897d6462ee69cdf44b4639fd32ba041bc22c70db7a5f90b0a878ba335434c9e8599361152e874dcf2b0bd08d0d207744f2c7d1c1195589ff10e37c519cb4191f64c1400edec81799c15cb1913a5f6108aee3bee4d3e4695c521ad5a6bb8b346fe38590d109714d18d29c518e6a933de5d9237df4f4d32d1890ccaa84d30e46a8435a5f,
0x2167b8433f490a3ba3534f4bec2435c7f1656baa6d8c991225e794435dc09ccefc97f9104bf6870b224bfd490e449a4492206b4449a5f613545a60990d77193d90b0b6fc6c990d3d712c16999b499cabafe51cd33d63dc2490dfb1160ff2428fd1aa11a9a98eed4880d28cd3d61a1c2e8f1179011a6530d3d610d8ce7f855db43859ae22f488595810a6351a093433da28ed6160273fa657302a1040421ad2fb0f172ef6c3d44354385b26d91af36c360e3c892ff5333c265118fcf96bd349a43327a5f6198a8f62f838c35cb2d6e5118e935dc82c87a12bb052141410e11233212f7063bcaf0449a5f614ceff33c8cda71e9790d6d0e16c9b27a5f90b0a674297f84ccf232c81336098e5dc21c081ee57e7713c097070acf50aa34ca9a5fa0bd9f552307ab5b20db23748ce9b12181327ab1e99cd2431a52772ca23fcd7237d,
0x19c867b91be97d85b6b19075e3e3dcfd521a68c36c64c8711dc53cc3ca19e17439709768dfa6dbd2f80c266305afbf9f4bcd6a37d6df8e37d98f53c251365e574926de97e42c31b91271ed7d23af99d820a61b00c5b087399ee989cff0abbde7b93784a013fde498b38a6acc04d995de208c26c995070237d6140410d7ed1855d973d6298d2fb0b9c869a308797e29ee0cefc133c464a247df31c6c07190202712d7f025c1c2b3d435034c9d0a98a70a926c112697e17438dfdf117f80cd7237d2fc858637e3dafa466760835c2247fa02444c5b0036f7839d2c4cf74df438ac052bbc411832a4d90e046fa21a3a36c229126b9c86970980b2fc58df5e6c09798ccf25123d0f5d349a4346fafdd014c10435a5f8f62f85f035c67bc9494405445264382c87a7600dc1525fa5f61a2069c1d2c678d2f7ae2582d33368c9cce55d7f5d091035c,
0x35d2fc85846a908c747e0ba42593ed584d838556841ae97e42c24499798a842d7c881180aa35034c5f11c109b28e874d26979571fe2ee1f74b33b04aa5c85d930ce96594a14014433c4ca1532b30e86c861098e8fc08c05519c86979ddd816a291a0a0870b009915d99907407434bec2b1e9a5e734448718ff8886cfbb5677818224d34a4e060ab8ee7dc449a3390e9512fd2fb0ac679dd7873b2bf9d665d818cc9211fecf38c39a49d944ec09050d084bcd3d2fb0b4db6fbc9905cda4ce675e38dd2f22483a3ca7905d09bc25b7a5fd122468c3129879035c84cdcf803795b651a1ed892449b21616bed7b603f83616166e39c852013c43c93eb14c697d85f7965720c51a39740a613253299af46a7f0a790f0a7e8449a5f90b0d1851e2e41ae2023fde40c622d7d075ef6c07bc7ae1cde208c06a26c87014094113585712fd73a65a338a8d08cd437ee,
0x97a9394a8880671131128b3857b211586cf5a6807f15189f8552a42a82a65666294d0b71435aab102bd164518ffca585b99f85bb4565e0408540e24eb5c9ad68342bd5462042a843e204d2b6b8cb61068a0b4a089f9a009fb4a68a20a01b80a6b50a9e88a90a98659069590b6865b54c14b0ad87f347e8b587f10887eb4bec30b03f8ca635ec2c0309c943fb4457738b0384388e3cc9101748e0b28ba6cce6a17f910298d2fc8587ceeb1adfea60f9f826784f4e22139287f639a5dc49e5c8e4381c2983dc2b4d8916071b464a38d58d30aa9d8a9c2a35d90a486ae06995a1523c49a1a6155532b4d90c2c7f0b4c2c2ac3d74d274a8c3c3a077298d2fb08d4f6b2e90931c718ff9103561ae97e42c30b6161ac1f4cefc1d309c9448c45fd9771265f103997219c673f0854a9671547435635d508855ed1531a61d0d2fb08e82423030d526718ff910356,
0x6568548f1268699534e814e1524d862ee8e16874069b329d4cb854a20a519a94289d9a7a5f611ab9fd32bf1e2f83a1aeb0ae13460d5011a635d2fb0d6ce31ff22069de71a8d74bec2d3d7c8817c1c64276e2e9a303cc53160f9f8267499c404da7a5f61188e7fa69339a4be4a0ab99ebb8c387e4ff0fc86612cd494ec04884812a8d317610e1723332141541532b33173330cc5d8383f046863a8281fa218ce9793238b33217116d0ef20716f10420d0c421739e1220c46cc71ed4943f20ba6c2079f2e448b13ac3da7e099fa7e38597a40542140e10c6986a175a5db563a09d59985596510528cd4a144ecd3d2fb0d100af8f91d7c1d45a4ceebbfa020d4db8db0422bd2fb0d6c8a7188bcff9e63563dacb8d74bf2161739b634fc63564e0e85d0f2886bb81329899efe5f12211c109b2d6d243a7058c5877e29412352414820fd1300ef0db1260f10ad97855,
0x707b217e8b3ccb4184c84bd1180d30d44bc4c43283a7332a8e025b4b42844c30ae1722a62b81030e1697e42c2c5ad914620e305d1ff02d31879463e7cbf2f1f0765039d3affc67352ecc7847d5ec606a071ba381a664f329f429c2a49b0c5d50854e1564f6b645d181d1786235848737402174d628ba6bc623a6c99cd0e1248313597571b87e43f81488ecbc0d32b42bc1cf50d32a69d02a429c9b0c5df1bfd4d733c70b4bec3a364ce339f7fa1b680a62099e6f2f855d4a8c9ec85f2623fa48efcf329532eff8384d3d59de0306db4bf6549f155725133989572ec30e3fc1f94bb4b34dc910902130f8cccff1c81a61a82509ae64c3bccbb126732e250a20a50a026515b95c8b0193d99274b2ca519c09e09b943193d63a83e31188d03f9d8b0f29633a6439bf8e6412405d34bec2c9f9f2e448b13b299df83a7e392880a2f449c0e0fce3175a95357034d3,
0xd1f2e41ba691104535437c4b4518d72e74543f1c4f4f438234a72a680a910f0a57057dfbab536f66715d883087bef70620c5764422c6c2ecce0ae58defdf3ff77b8496f18d225b0d75c1a2c8e99ed3c6d2bdc26809e29c0bbad0ae82053de7e97e42c3e7f7f0fbf118a14b6cb62b7de05cda2666717c2041d2c60d7c71bbc82e8424d426f0b3ca15ed1014c3d742d158f2a4288635d2fb08afaaf0947dc7a024af23af36c99eab2b97f60e9bc25fe5e97286e96057a5f6115b146befc2c472b9803c6017fbf04d42e179ce325c9e3927b773eb3ebf8f1c23f25dc7ee99660a39a71e9a615ea5e33b8b38d0e1697d878aeb68c83a73f1ec5d2fb08d58ae7f4cafc78be0e86ba5f90b09b63463178f91d7c1d45a4cf97317d0e0cfc9773a73739a9967e80d9c627dad1ada5e87088c0f725e2623c6ff4ca0e95a01c662e97e13305320ff5ec,
0xe4dd68b908308410695a0b6067d72e2d829e42c20c210568204d2fbac7e12eb8d24c708f8721c6d63cb3bbe1130a62e97e42c2db408204628fe6e614804f547fbb71caba567f8d7cb36ee6c0e0d8d9b087395e4b1e21a56deb1637e2ca06575762e97c71971995630e2b151f77098e030a83edcc58698d84ac5d2fb0acd9d6998bb7cb9ff41cc39be40c62cc6c761456eef1a2a24601eed5d3a1a565aacd8ba779258d28de24b4f57ee40da5f611c61fcdcc2a1c2128047f71c4ad67c1c6fc504c5f1026b08f220132ac61a3dbd6ac1c779c1eb1637e2e56b6cea8f2fe1c6d2fc8585eda7d9b092b6c06be8df571995630e2b14f30ec98db2fe312a4622a74dda9a41239bfa35caa6d8ba5f313bc8f9e34384472ebad259b76946f125a7abf762e97d85ceb8ccab186acefc546a63676a8fbbf115dc3fa6fbd55d9fe18180175a54333,
0xfde7b93f88934bf216195277c8722792b5f2620988220cced6a102b84acb409f9e31b824648a99a66c2722701f06765121e829428051c1f0d90be735e35f4ee3603611106b4a3b908c439ab326c8529525af4bec2ead1d09d093fe47d6f6f671c61fc3c430104697e42c2e7655a3171b8bab3bb151a87f3776a5dc40284bd51feece7244980183ba6c75a39e8704598fa55e279a5dac950e575028e2320c37c32427fef0b90e432aa2c642c148200d2003a24cc0ec872d058cad5c98c92180c9690465dc492d8a788010c080379308d5b08234bec2810e768c5c66578bab3bb151a9da867e5c24ff91ec1d2243c90e5a31f420888b7c6fa8a5a9831ce14713d3d0e08c98d292a1cb20d857b20ef322a4998ac8a211cd20cfae7abc7c872562922290c2e32d844e40e2a6208d2fb08e3445bed210c1d389619d6e8eca8be35fc5fa08a3dc98e3a12938588741bc1be24c204,
0xcae5e55e9c4b55c70222113fb7dd28ffb9644862cb593647c11467d2fc8584910c2b2e3f250db9ff1c727dad1ad9179e6959300d234bb5cc46654205721515e6504be1c04d899a66c2742705126722941c0d1fd4bae5706511d979dc260d629fc0949434900f18f323e489a5f619b8fcff9771c724312b240d2fb08bfcef389c4ae55db9ff72dd4c39be5aacd828c58ef255d2fb0aeb0fd771ea9675760e85c95748c23795f8a0975c812d21d21e647e479118697d85a3195e2904445bed21d38962309b8fcff8ff126461a78de7cb91823e3836e933f8230d90b0d9f6e7fc448b7c76545f1afb23001eb379e8e7b0c297d0691a5dadff262070332a013350ab3613a13828933914a118697e42c2efc7cab8ef17716b3f8f84293ba35f01ed81e31cc8908af10348d2ad04fa0a50ae25b27d1231126c8584890691a5dad682959f424615c4fa224d9ea25a,
0xe54700a303e5e119990e88e54cc1400ec1775a15d040a7b95d5a83a6f18e069e978e72b19cae97d84de9770b53bbbee4c8d4bfcf3176d2fb0bac7e67849ff56eca2d01159b1c7921cb4643e5d63bc6b51576386906eee3af60b469bd1dd8f18d85a095abc8831c4390b46f4d8e2ae3e82d114443e8c5a3643115e7cbc4e16a3ec3c9c7d1b1f2f66d6455da8bb0a41efc6b502fd7196c42838620c10f1532a40b46e8cf6394438ec5c65b02d10a0e18484ad4a7033ce956e3deac70e50e00bb68b076a2bccc831c28072aa92a80bb72b0a0a85dae8a41ece90762e32d816885070c24256a53819e74ab70e06b0d8633ecfaa810381c504b4646a4c23beec91f30a249d4044d4a8633e97d8637255719951c0aa9284dc7f093fe30a479fdd287036ae410381b2105f55d7923195f1bee533b0d8bbe4730accc22dbd2fb0b6c6720024423075f9e3768c5c6,
0x6ec47d8c0e37470454d2ed629c9f09d03a84dda4c83a8a98a90a726c0a76a6d26a41e4c9acb0cc04ad2aec84761bf65d59ba1bd5148016e88c27a88ab6b6561d454d3a053854936076349589688d13a88c359827a9a5208dd1d0df188707c92188034bec23b1091164401a34869ce84239c6968b33b073be775dc1f21d8d909156d69d43a8a9e6596528510cd4a143e43e5ac2933fc2ae85899c6f06fa8a6e87766663624c204e4c232e441a44e29e200d3f85d649c704e747b0ec6c8587a6d21cad97567fd1506f1cb229e365e2f9bf2e193d881c596c40f23f2bb216117608d9f967fc3c95bd19bc1dd8287d28ab31be28f9521dc9b2ee093d0c98381b591538379e4a9caeb9ddf23425a3fa706e566abcf3a21caa1b821ca288999cae947c3ade5e2cb27cf8466643a621c1ca0ef323542a4ec5128cb77a8a1c14a1441404ca79fa0bbad0ae82053c395bab1f4,
0x22257c67a1e63de97d87466f4bb843f6a291119efc6b502fd7196c42838620c10f1532a41ef692a76463a43949092da1788dd626709f0af8b199c8a28a50a4961223d611682f46ff2a4a8ec1e32c678ed53fee597c4864e71bd1aa6ae8abf82d1a5f61792b293b12a9206f4bb82eda3a19dddf4993910f0b10e9cb1bc1be24c204e4dd68b91068830a7913ad5d089aa13613b6c85872e74de31d82762803fee593c6acde8dd822c75be2309ea6976b22a4ea1d44e814ed18f92430ec6937140697d85758226f4bb87777d8f09e364365ade5ec3848d1d0e10882b6b22a3b9bd1bb2751bc0ea0dd24d9309db4bec25fe5fc64e4d4509145d1afe421046271a55dc4990530d0df42c1056b4930515724c9cb4bec3e3a2afe04627177126efb0d42c72e12370408eb4414888415a5f6126e5aa6901d8849ff488595270e455d338ec6c8585e6e387fc8c88b4ebab77437a,
0x1ff3ac45be1df4e23089fcdd8e73567bd2fb09bd2ee1c71df56efa3da48e728b11eb4872c9e0f1b579737a3788a83a63fc5578d1a00fa1877a5fadedc9e0f64a877116fc46113fe667bd2fb0d6cde97705d8953bbbe932728749448721da47c2796498765e35fa7268581be204e4dd68b91068830a7913a23d2fb0bae475768e84defc638c8f3bafe1bd1fc3bd2ff4cf7116faff0bb3481bc68c227fe59dc7d1838a31be59f9e74443d0c8d2279c21c11930e57064cc0ec50017f79ef643978b27049e81c064cdac8a8951c1bcff3f4bf2175a4c251e3c9a372621eb5cb9ecb569037889e3fd5cef114c1c3e8e08b39e828ce52425a8dac8a9933c631c96d0bbac4ce13d1351632185c65b033089c54c444af8cf43cc7bd90f1d7b04e38cc1c3e8c7d57dac8a8692228f6b370463946729212d478d2da1775854c9e89abb514899c2c6430b8cb61cf44e2a6
]

private def stream5_1 : List Nat := [
0x71412d18e795d022ee6b3cccad6da2f23e9d52b84c0cef4bf21613da0446e6bbbb2ad18799979db6af00dbd55b7ba58f2cf03e7f184bac4586a236ee37823d1527b199d6e9f6915a38426948ab6b1a40ec5f940b33334cd8cd04d13bd612461cc4faccbac4cd0f733428a1440bf6bbd3da4ed0bb6c8585a5dac8a86913a86e89512d92f89185793e83bd2fb08767fceb116fcec2262cb34ae14a2aa54915277a5f90b08b42ee1c774e2593ee96b4f3b5b22f455257033b9dea464e7c6e9d2fc8585f33ba9efff6b3225238b904c0efdada519e6208a9d39950815c8545799412f891a9599a66c27427026851e5122949deafc16a8c4d78e4d154ebcbfc2d1a7f0c782588f4bec35bdba56c78bac118137a84895d58683bd61eab9da31953d9aeee4f079965d5e5cff8de9d422e313b0dfa2accddb27e9b931bc2344551ef4bec22d07b,
0x3b1972561521e658c15cb190590f080879b4a88ac2a35481e6df1d0c729c10549341271a5152d3d219015cb18af11410f08887634673aa9aaf19ec0e36d371f82b1b3001dc226f4335a5f90bac45bec5198e54deb9611690e9c4b1bb1fe8b3397c3fd1aa24365e0a4dd3f2309eadac8a85393a395d3bead2211aa0b0a5154c0139c331b21278d59bd04569a7397f19ec42e50090c6ec4d90b8523169f9184f56d645429c9d1caec87a66f11548d137d0e0607ec48f0bed949e396d21d349c4b1572dd31b514ee6ecc5d2fb0bb42e31df56c6c8d4c58fbbf011155115dc3fc6f844fef550c0c0199ca872f47179062fe3fe9aa8227b228c6f86725a749edc10e50ed5a8ac0af90510f080b33b0b89e0b8cd7bc6903bd3dab515815f16221e1ef7932a442074ec861713e0821f8bc930005f5f4384142c620243c3de9d578dee04f85c72867d2fb08cf3b,
0x18da77a5f6168c6578adb9bddc7e7fd09b0cc2a1aa04feb374ae0db56dec87951686d646aab6f6be6c06c26d8f5307e36de8b41ae0b618b469e61d865fc6919d35f81689ce5998b0b4697d85df3bc2084885dc25afde0b0a535089fe4319529503c32d28ee4553224175e3b6e7f09337825088cd7cae97d85d69b3fe84b660b0d51b8f240b174bec3d573f2ad19116578adfccb14ffa13b7ad93c5dc7f0c10b87e5619851fe23531b23cfef54938089aa60095039c1f490625a1befdc60866393b8cb7908333a54456145a102132b50c10c16c2e33171ba617d52256a694af95b10f06806634ac28b74ab542fb37628cc1bd2e3046760d7453b0326376f1c2ec5d61753fe71cb28cd72ba5f61ccf2a7fce396519a88b7c798de8de023d389649c3966655d339ff33a5f6171c3bb1b3bebb87f8117b249b003073484114156b2341c625a,
0x13919285dc355eb87f53573dc3d2a30a9d2fc86fe1b354f635f075226ac496c9e922f1ae35d27dae1ad333a5f6c8854a1b6e22fc17f3553383a24b6f5b65f92515fbd752c55db7a5fbf86cd53d683a24b6f4bf61b6df81fe03bfcdc424bd9ced78c96cce8d7332d98ce97e42c22c51917ac6486664e3b8ac58ce97e42c26746b9e3ccc2f8a6ccc5239c74e74863026ac5a0f60928b079626138b10ea32232f0aa2c5b21e546a0554da65e4dc162162d4a464064416225e4dce57643b181cdf1ba381548a93b1531d4168db2b023bc56fc337a62e94742a4861dcdeb33a5f612f0a497e04e4a1770f3c337a37c73a020fea6238c685fa3cfd1a5161ab365f511a092dbd2fc85857696736629afcecb7996a840862c45bedbf4caf1bf1412d93de79414daf9b01b08739841ea7889bda581b2a6c48f17c6d109089232ee4d93be27,
0xbeaa5a71a79fed7e2ada34616dd6e762e29d2fc2a23439335e0e8f30d48d59ba3e12d7d2fca10bc324973bb92dc2da4364880c261ab113881fd5c4f2ecd7d2fb5efedbe28256d1a30b6eba93cc5a4a2ddcda0d547ce742645b9753a5f90b0ebed1d0a88d0e4cdb47ddc24e38ed1d5e3893118b85fe3cc3a45a4a28ef5dfc6ddd37543ed76565a6de9a912432768079fdb7a5f618fbbe6b5dc3fc354feddd2190a8e817fd2fb0bfe33c504ada34616dd752798b494536847ddc24e3a6fcb9166be97e226acea8f84d4e97e42c30a88d10cce4c493cc3a4352f1dda3d770e3a12ebcb78e8648686908b89ba1dedad96a33a5f6177e3ebb87f8dd5218f19284ffd2fc8584c50a5d7a32d38d3cff17c1d1ab7f2fc3cc098fd770a74bf89f1b6f8b52fc0ff01dfe126b86ab5db3074f5c55c8b1278497fe97d8623992fc,
0x4eee807a1a36624ff76ddce94028e86a8198ceb0decb7cd97e75c63e09d224047ddfe19fe0af51a1198f552ee0bdb1de1d866f4bf216177817af27b500ae764b05a64a56736629afbfe33c504b4639ea6fe798748b48d708f8a3d771d3a123f75a1ca74bf216174475c7d5fd2bf18a847b5f3a753e128acead9a1db01b08737886976b9b22467d87b850415cbfe97e426d0473fec60737a3253cdf1bf11356a6db37fd2fc8586c3edccf52d73cc08f8c545ddd3a9f439c54f135335254e97cda0d4a8b0b8890eead7d2fc85863e9d6e5495b5f2cea6062a213c3a7baa2b50ed96c06c21cde21a5dae6c8919f61ee1410572a74bf21c6d145889ac536d9a9d2fb0b4742a23439354b6e3319d2fb0d8733d49e61a94515de2a1e48ef39cba153a490cc361da54e97d863eefc44ff1bf737fec84a75f75e,
0xe0fd5c10e98870d6b3520c37cd51250bb2616d6355b965a7d14a14e3ab33828ab21460f4165046b04cfe97d852ecfaee44672754910c153c0b3520ce05140ead354f71fbb3034a37906911037baa16a33fa5f615da88277c4c8ae325fd8ed275c639fa3a483a359ab19d2fb0c6677c504b5d690f33f26adde6e3f59821dba900805b2dc4ef119d2fbadd10eb96e3f2d788d1406758d80d11d1a169f9cdafb4dc2db2d74589449d66be97e42c279e1a568f0e79bd1fa073adb123b5f4d12e728953a5f618544687269d9a01e641d2ea2d2009aa3f6ea7f83849de97d8493e70cadc425231436424ee71cea8f8f1d3bd2fb0c7ddf88aee1fe1e78719e2826772186ab751ae33a5f90badd10ebaa6766b013575ffb35c8581e8f0479bf63039dec85ba9861a235e49a19cf01f3791e07b1a9d3785e4e3b3e166b53bd46646847c,
0x354dbd90b6a1188af7b6ececcd3d0518eb09fb5cce76a291efd909de2eda96e328e64b36390e0e03bd1485e94c88ab6b18e6ded465b4e788383fcefd70288c73c19466628c75a673dfa7189d41e98813d2fb0c7ddf889fd2ee37c226f0dcc25e2b482ff30568d674526c4af56cfacc4491ac27e3bdd0ece425f544b3fa690650745f54883aa9e07b209dfdc106e06b81515424af78ec5473540be148d05192d027b214a04c422abfe97faa7a84c05be628690b4c2cc13d61952cbb3f671f4e594637c8057ff1c740de6b1f8f3feacfeb5ccd99906fc935fd7cfbfe867ce7a47544adfbbdc35f6f6b333667c32c8d93f53a621c35c830de495cb9db5dc41cc1bca6a8809450f19fd2c62aa42ca2c83316d7d64e65028e77b51ab32b20ae62f6782723792525026234a3489a497427e4e97e42c32a52be2f2422df5d29cdb998299f,
0x4adb6ef48089cf1decefabb3b0031b39972e163e9093fe1d64bba11a613631dc10a339597b2f17ab92a4446f9c39c28b60b68a79cd9111108689581dfa1bad45de2fbe77266365e43bb6f4be760765e748089c3beadb6dccdac1eaeeb9092552ee84f58698908e08484efccc5ddfa3f804710a8cb68b89071048b28888679de8602c971ab12ae2a809f3bf622a2e72c713153bc9b1401445788bec876b25c49accec020ca21b3881130cf0c53bd0c0592e356255c55013e8be97e22750df7ac6d74bec3976dc45bee1d457ac85232a34c8563a620264621c2da449fe1fc0fdb7a5f44f0d002125b0e848888783f88d0e8b28b4910913a495cb9dc465b08944ea25c4095159144b290e913a58c5548598b20c44e97eaf0775c84ba142512a97fae8cca8b564689e2424b609b6d3d0151aa4a86defbdb77763c7102da2e277a0e16536f46f88c25299c7b4,
0x48a21a02cc1d21e65034985dff67bcba027ccfec85d11d627c7602891f46f029d3ff68ac8c8d99be738191f62289b214349be07b1239a239342d8d11fa32a9ba7c6f446289b2173a1a4df03d891cd11c998d2329ffa37a0104fb51a0d21c99b7ac2cfb6dce8111bf14125b89f2cc1201acf319fd90badca8eb84f8fa63637814c4ad7dfb6c06c248c4549bdb3039cf624713ed2fb0bbe6b5dc60d867fa19a209fac2db34059813f8a5bb184540f260ec8c688fc253cc3a41fa3542d022561b7ac28d08ccbd0e4c7735a0409fa2f630e2e8e9d7a0eedbd2fa5dbf0988babbf5e72bb2acf97f3f4c60cfe97d859f77f14b76308abace90d02819661690f321743fdddc8747e4844af96259588f68e28fe67f5de74868140d7b85a5cf3087690e5bbf4bec2ef6db4924044e1dcc592b4089bfecc49dfae4c496da4736f4bec3f9,
0x20fed4151aa49c1424b27421541fb885465b45c4a6c2a9b1143284d9332295465b4a6c2a9a48446496107ea5725c11976baf68cbc354291b212582d3373a0834434034823ba216fb12ae818a34de6f88c94f144d2fc8587bf77a5da39720c69d622d44cf8c9a24e6a152c674bf21618cbbd6456cffa7a699896654513ab6f94eaa810d7df9fdb60425b09d66e7f09314877448a34804b3fabe4bc425148d61144e2824b749247a4948abaf56488810289a6902890bd1a9723144d611447269f234c14674a3fe45e7993642b18b2044dc51358e7f99c51b4bec2ef9572ee4a924c224d828895a047ecd6be4778289b21856239ff6291beef7434749583bb070a2697f3f5633ae15eb0b3e0beaecd02057c50496f1a8ef9ad82b31e7248f533fa5f5e88dda4195256af55b7fe7f6c150912cdcfe057a5f6167c977315bfdb7c5,
0x359786a9ac12685534be67dfb16426665c7ba1aa0567b85099092613008ca3b889d427e4a53ab0b30e02ef72dc805510c10c8b423bd20470a75a52a210166dbfb2f02a2c9b2132b1e68868047f3b956c58c206e795e6126f162d9fe5e8348690bc9951a1d90d325776a1466558c1b99210589bf6286ff6ae750a5bd8a46571bc2c5a5f13c9537f0b77432a839c6eb836109dbc1fdafec6a8588c34b65a82526ff6ce9304cc2c5acc8cbc48435493471e97d845227325cfda572b0dfc44ea2f795f2c7f172663fe65c7ba7560546aa7b8509c805515510c0b41bfd2e22d652a4402d020c438154d13c1dd71bf5e099c7e4cd13c2a8f74cb82840a8d524c11941eec49811147196c14f21837fa830824a685842f8ab071eb155efb583c151aa49c14226d2ca22855345520107e4cccb8f740a8d537e28493046507a603a14451c65b053c860dfea9a20920e0be1612ac1c7b7b32a89e,
0x1bf6ff4be9767c2622ea289a6bd18c27edef8275d1deb0e4ed20bfdafe59e4c58ff1df6ff4bf216115c645117685a1bf2de3b34434023badcab62c610373fa6579bd0204f4608bc77cd6fd519d2fb0de5d923523bf4f4e2598c11f9211252461d693d5c6b25739c811775a68ef642c26993e46917976414605dcfe978a4086fdb09b91b01af9bfd63065417d9ca755ccc17d619186fcd31213a69326c6ee8564003164089b82fa2c465348168d2fc8585bf2dc58a3b34434023badcab6275cc610373caf37c6d0211828e04f6c21aa694519b01371771afa158cc4c822a13f6f2ec91db9e574587b014ff3fb99cc4a801d5dd23bd63447e4846306544aeb5981688ee3798cb2bdbbabae477aab8ca1546ae6aa1683a8774a06164168d2fc85d682e010958c164858b46b0b141f00fd023571dc2ddd0ca1c01aa9ab1ab85509999706a9ac12623b,
0x744d882f036c29bdb010d1191cf4fa1d1e0f24de97cc6bf62c02846a8feeec1e574bec279e1a568fce7160d7ec4586a880486a142d2fb0b4816abfc9008d079a7d8ed275c6358c8c0bb49e227f802ef98b72eef09357f693e97d863eeb5714684fef53bb98b009c239ceec20ea55b242a1c87e49f4bec22889784ba8a14452011a007874fb19fe1d73be632fc8c05398b1fc6beedce71c95bc70e74bf21611fa9f97afbbed1c8d090143d8dce773a83b28c21c92e1332722710b024e98ca7d2f96f19063595c634dcd5142d2fc8586f2e98ec88d08b05bf0cf28fc2f8e74af5f23fb31631275e5cdddd0f40f991d899897237b6ef74e8877cc842844549dd41979d6486441a617cd2fc858f32c762791c511bf168d882f633ae31c56449630e891eeb096ff60673d3782fa5f7449403be3debbaf31aa2d1a5f84ac9da42132307,
0x8824c9fe3bf7917ad21e67e47e6ade74d696e26bf935ebce97d840ee4d43c4c7ddf3fc5dc6ee3f8e74bec2bb4b2ef6b8e7abb34088488deaacab5f4bec363f4f4d95848db8e4ffa14b277548645a24c46449eb22a89da380f197e977397458141ce97e42c3dfce77eff32387fc07c891c73f21fd23051a7f61eacc701d3d449046829c39d909150d52a663d615fe6908aa71c4684663feafdd7967f8ef9e679f2e76193c254767e667b1e97f4607726a1b09536efc45ae3d56f24fe7f66a0d7d2fb09fe2ee48f045ae93e9a4335f4de1a404a8cc910c15b7fcad76782214f9637c5192d35d688f49630e89d5895867bbfeee0520cf710bb5f4671e6749ee41867d6b925afa5f6167e26a18cacaed12c16996fef23949cb718ab19d718e2ab186a47448f7531a8ce97f957526c580508d59b8c56c8585afa31b5e47352,
0xfa995b640fa5f1444bc25d6220701d7bbeb48b71e7d7eb756be2d00f3aea1ebf4bedfba724ee4c7b17c8916cf3169115bf34f354df2ef77619ef4be7b5b83565100f9c6bc9e618d5dd1f619ef5863eef9fe24fa5f611444bc25d40eddc8cd191959d44de866a81ff9adda49771df6ff584ff1dfbcfe4f6b482f03e97cd59d69b9e65e778ad78824cbbe23350565deffb9b483932ff5e6448b71508ad4fa0e9d80e614b27ad493cb3ccbce97ff3fb99e131d8eaf1c39d908e5a71a7a83fb4bc295e5a405e075fe109de1e610fcba0e97d869b8880adc3bedd47f979d2fc858682d35095da75e758824cc4405f91ed8ef16e16905f41d1cde5d39bf17c8916d15a9e6f9775b97b58777359e60e74bec27bc9e148d524d367f83f88e6ff4bec3f9fdc256e1d5df3fc3de97d845112f095da5c86ee75,
0x2438de287a7b600e6f11b5d2acb439839d2fb09edc980fe9e9b1824a79e448d2798113fe38e9cee5cde3d8f7a5f6103c893d679c23150798b48748bb9f91fae83920a21df56e746a8e24828aa2665fe6fd00087848e447b23ce5b0c8d8629518a80b310610786700fa56c4596c2a720e1660c5697c93396eb1ed118e0a2b831af37e27846ca8cdfe95315416f2270a2695016615d20c09e6c8447215014f09e0aea8c5b8dfe97e42c2c6cc602173cae6f095aff204095afbf6d81096c21cd151e21b3b5b4b4acd912301f4bec2efaee045b9a449ce75c811433581f619fcf7a5f90b0aed02e209327b69c69e03ebdbf3545105e5b3cc5a49b8fc04c69ba9fd0e135fa5f615b45b83b07380188bad5cc68510e28e123a23d0f307e289a796ea14c7ee788e8f0144dfcc5a2dc37fa5f618fbbe93b475a622bb8dd5c30190cfdc5a1f91fa124c68d71cfcb,
0x8106f0d7c256c06c21ce4b1e21a5f3f4bec3c51ca56e7657cfe9a4c9da1121596b402486cbcec3d64212d510e0f972f5767f3f4bec746f1413bead6b704a2d9ce51f4e59464b43ac37d09620756f3cd7fbc83586d77ac90089e84621c9aa192f3f4f4a6a9291ee0691a57490d5a8af9afb216bbd60a242310e6148abcf4cc3a21401caf3f70b20c84935585d9094b5c719c10f4b2e4a8948d2e148a8798548e89afb20d61e146930bb1f77ff3fba0bf27a7a6935f25ee48685c129fdeb0801231ceb051bc09683ac341d7bbd64720beaece3510223f0f8aeb7b8e45532a7fc8b51bcddb395ebf4bf21616befdaacc5222d8109efdb0a6ebb491995bbe1ef590fd2fb09edfe9988274e7266fe9e0746a4562d9d81ef0e57405338410c693525dc7f0dc39d37c8a814603dbfda79dd1a80fa5f90b0b5f7e7f6b48d2533c2492398e675,
0xc5b9639d71c74adba4a300516ceb48b7597e5d6bf58588421ba7221ceb0bad5cff96e9d2a510bfd2fc8587567746a84863c6926368aa944fac2b045770e2a1607f0e837c3782890f8355b5b9111e0a517e7fc4321e97cbf8490f1ec8fcb90519b17fa4985ff2da89298ec8be06908125a0b925a95304e8bfd2fb0a4e549218ff92b7ac758890cdd28a28cb75339b972d1e62d63dd59de236929bf2e8b0ed220bdc43d2fc4e23434816b15428c299bc42b1df56c6cc14c783e8f58e08518eb72ce54008490f97742c2af643a6174bf856f288b870df2222af2b00bc617490aaeb517788cb0e67227b0ba5ffcfed6e9f9213cb7b6753169ce89c34a4cfe1afa5f618fbbf1149d0a11f3cd480f3fd866b40873b1a7172f63c9fa693848d5fbe39c3a8944e45e7ec8587df77cc680501d3d449046829defe97e42c2f60ee9e7bb231a16dcfe995d2b,
0x537fe71cf5eb1824216c07a5f61c2b4931b3d658cf4222751958fd021cfebd5b7e6f0f61ebd2fa3547113332f0d50eb24d1ec6f3d7094001b8706166f5e97e43d524ce5b5100d2819113f0a0bd62cc629affaf47d18e0f7a5f61755da75c7184edeb6c68c648d51c46f0298fc998512c62a8cbceb6ae1aa1d6054873a46aa49a8fe70023e8f61dab0eae4844647b54634a212b42200cf58f4680b21530d3a56c4596c2a62a720e0d01ef551950151061073a71c6c58f4bec2d7df9fdb492d24cf097521fa696ddc933f9c710f642c385a5b9e57a1d1a23e1161b01b2d8439bc434b364ca848c43d12d7e6f185d2fb0f15af0a4e4985896f4f4ec74521a56e391548b545d2f9ec7211889a51697d22a91e6e933d168ba5f71c349ba1fc5156ea67e5a3e1269d6175ab9ff2dd38e4a21ba1ef4bec25fc44ff0727fc8b51546e9455ba,
0x2433c1367d7a5f90b0f163791a656ab6f94e123f3fbd1bf2425231d66ff561ab38bb50422355b5b9134a935f212bfd6ea672541a4912464fadc8af0bf25f48ea5e48ccd48eb0bbe6bb0d6f069095168266a445f891b729f4ffd6150666cdc8f633433814348e97e42c3eb8824ca34715ff23e7b9d2b6befdfe4c496928ad24ea3ecef59c2d0e8b0d80d96c21cde206a9a5dae6c9370919409410573d7afb479f3f4bf218ca63421f9e7969c5969ea2c8809ab111fc473a9f03190fb426ae7611dd23b73f3ddfe7ebf62423662b4d9ef1f246f6dcfe087a5f614cd17f26a8fe238f805087db867974e3b04ad2f0086e51d5e7ead22dc0fb5174bec2efa4eec8c68792db65ce95feff26b8b2ff7fe97d85769deb3e7d1486e49eb896f4f4d8c18d0069285b499ff3ae571bd378da8ca40838e22eac518dd3d7beb01b9e57,
0x2268ba4855788c99c7fe97d85ae74ceb91c24ff89589689847edc4e6f1412d6cec8ce8513c48472a5b7bf5fa5f618fbbf115dc08ebe14a5492b912d9d165ce98cd8d67f89e3bc3f2950856d5f4e182ce3e9fb8df25b48e97dfe6b3bc3f2b0e54122356b5cf024e1818011aacf04520ccc9cb6f0fdc6f896a12ead224a945182198e4cb79082474e886b97a2e97ceab2eb184ecb4c7446a46a9d313cf03823481bc2332441cbcbd5bd20f33833334247624189686f895a170edffa5f61fcfed237e4849fdbb983982b6f12dd3370d5a041af5e5b224d7e9034175fa5f610cac61d247ddf49ce8a22bb85b089fe431848d49698d51bba14a54a7816b4884afa7b7690378466822e592d0df425d5a1ffbdde419bc244958608663932de42087ea2322011148e8e30cf352561d887e97d875feb05f5766bb4810ef59918d48f9add921ed505b86a1ea,
0x44b7ce138ec8d655c7592a461faf51a1198f58a652e67f4bf21615c8295598a6bfdfc67ae0593da83d609f1bed9f0592d330a88d01958c3a48fa4eefc45770ff76ddc6a80253a5f90b0aed2cbbd9feaecd0223791a65723d8dbeab2991dafbf3fb374ccdb0212d85373f888c4b4149af93ba43e7a999b6b1cca559fd25afde9587e97d859f3ae2db6b91bac7dbb0ffa12764748e39fbf3a566f0e25ac4e596010ee71b070fa146cfec3d9f95fd28d0cfe97e42c2cac8a4e760748d73b22de5e3e0cd88a95b3e7f874c3f3f8d59bc44b74f626e84767f4bec35783abda38ec0e9121176a258ff99f57f2e6f1139653baf659d83991a1d0e567f4bf2161913b03a46b9d916f2f0a59399b4a9257afa2c4b74d27b123c2b23e382474bec397378c2d04b589cd5b2331e2d73d113c438728fa4deee354519ff425d09ff11906730202,
0x6a4759a72af6426516291234477e73823a7f62d69036b69bd21b5fd2fc85b998c1f3224eb8a9903f622f1a71a935e356352295aa9a9a33a5f90b0d16331747009f6b46b645e45a32c894de07b9c40c8fb1a2e97d85b99a318c172f9912628408320468e9b5e7ee01a33a5f90b0c768d08bcd6cd689f380a048966e65cd1764f1580e97e42c2abe296e02f28d6cd96b44f9c039d0226eb6528195c2c3675d1f526069cd58d48d54d4cabd2fb733183463e5d66406a9f901d2fc85867d995013804fb5a35b4a922e22f5ead49c7d7aadc996c96c396abd2ae55be4d6f506110755edef82418903d5837f8d7efac0625ba6b9f9b7348ca922d22f15778e448ec007747353da5b29bc8ea3423348957ec6002760e4cb646a537e594700eb09572adf26b3fc7ee83c4000e97d57398641f955e97d84c82731021667737a55eded9f,
0x658524893235d2fb0c67bf9bbe5772eeb76865c29d2a1ae01b52d8525325f93751d13a119d2fb0c8819056f16c714bb9495cb932d62d833fbfd90c8c8935c35a27cd70d6a51233a5f6102ded9f4cdead48ab380e39a44981d768de5117117b5eabd2fc8586b6ffb9648e30849135365daa11b9161b1833e789052e7763b05dc84e6be2aea0a8ac55e97d85769c7164ff80556fbca6dbccad1627d750c64b7efdd46af935b05674bec2628bb4ba4e3881064126dd58177e75d328b1149a02ce3bf3a21ae07e71ec35dd7c6af935b07bfd9fe92e8c9afbf1ac674bec2810641d5d0bbf1c17ed6669435d32b1eb65cb9b9ed77fa5f61bdbf3477408ba46b77e94cc81a1bf6e2919d6145c9f641f65b28d5a14089bca06561ba2e97e42c326cab89f5d43452df5f8cbf622f35635b365aa9ad13e700e74089bad96570b6a63ae,
0x8d0a79f1454524c68bf11e8fd2fb0ad825cc6a809bfe29938a9125b23523de24c741472e5f52ef2a0dfd2fb0c1d6c233dfbe66ebb91a47c0e690095bf969f0d5374d51395efd5b23529b924f6a33a5f90b0c67df576bc098d044e29a91a9a78bcb4f8a881d2fa3e079f686320852f1d0cf48f70d20b7774568d08ce81d2f94c8972cf4a6ba33d65ac3dc7cca25de520c69aed7df1864ec0d5293288609cbd3d25ae9ae8e512128f627616e0c5ea8c29afa5f611afbfbf7caee5d845a18c6a87cfad87bf4bec26b9128547c885773ded7ad5c9a6a07ad82d943633eef2a17abea7bf6921b9483049446be97cc6bdeb70e4d28807fbf6921b7aa3084bfbf633078ce97e42c28d08b0996a8bd5a99a923fa5f61751ac67bf08be577233a6b9bd9d6cbcb4361475d2f9901adc98f68d4b2e6bda486e7324c8d7be3,
0xe4d2893ac977949c06b63806b44fc0ece14e44e20f125f4bec3224e7075cb90dd0d770d496c80f24cdd8e640d24b713f10ce434634a3549b89ec47903a5f61adbfef1d0768e61068ce3d0d1ecfadeecc826f3a5280e68c65009e586a6a89ca9fc9bcfde97e42c2714bb8d48b96a65ac9e267d3fca6f8cfd46af2c341f65278fb2191235203cf789247d8c0e6f464460b2a3f4bec2ab85410a3e0500973972f93206be9cefdb4625d1a11623e8bde54cae650eee9355eae3b631eb3d678ddd957ac2d79cca1e151667737a4be97e42c3028d08bc996b63806b44fc0e97d85be7f4b97cd0e640779ce9cc59fe4dea0760f03225196fd0ceb9bfa5f619ce3207ccdd77274823767e45f5497263b22fc5b0f1c744e125e750e013303a6b8cbe66ee4d67a4c8537f4bf5b6ba72c8fc0b4630878e87ef6fd5dce16b244bcf2886805b456,
0x34bec205bd9feed1a23fe54c9fe2e61c03e687355e1842773f817c2382664f21b81b24e63feb0f04f552e89002dece81008ff20f77a5f6178e7feb6d0d1fe09eaa5d1207607e4bb855c7f5ae0cc934911ddf50ffa5f61558278a5ba5ff776804f95c9901ef4e74892af4beffd6dcb184286cf47dd846b731a2f6e7df3f9f9ae2184796eec6577b2807bd778a9f922b53ff3a8b0fb9155c9ef25f4bec3fb813fc5cbe4f78c8244a73bf7a5f90b0c0c1da3a738c81f3375dc9408d2bb0886e42a9fe52fa2fc
]

private def stream5 : List Nat :=
  (List.flatten [stream5_0, stream5_1]).map (decodeChunk 11 256)

private def exportData5 : List (Nat × Nat × Nat) := [
(668,0x210000082120000800200000000,0x3),
(546,0x8020000000000088080488ac0000,0x3c0),
(670,0x400978eff31cbce1101,0xf0f120f),
(1322,0x978efd11cfce3101,0xf0e4c17),
(1084,0x1110300031040000,0x40),
(646,0x78a7b017d0e4581,0x630227),
(405,0x800060006000e0008000,0x10b),
(833,0x200c200c2000000c000,0x3),
(40,0x80008020009,0x15),
(275,0x900411060000,0x40),
(406,0x20003401411c2400,0x0),
(778,0x8102852100000000,0x6c),
(867,0x84089001010c0000,0xc0),
(516,0x820ebf053f4e8301,0x3ad260b),
(596,0x4100000060010000210000000101,0x8f),
(537,0x680428400000000,0x40),
(66,0x94010404030e0000,0x150),
(477,0xa200000023040000,0x2a),
(479,0x4000000b04100001401,0x107),
(595,0x310000256100000000,0x18),
(201,0x40000000000000004c000c600000,0xf0),
(664,0x40180000140046004f0850100000,0x21ff),
(788,0x40000000000000004c000c600000,0xf0),
(802,0x1000b000b04300000003,0x3),
(931,0xf000f07752460227,0x60b),
(545,0x30000000000000000024202410,0x47),
(940,0x18000000000048080208520000,0x1f0),
(719,0x10020000304220400000,0x3),
(473,0xb009104100008204,0x280),
(652,0x80000000000000000000000043cc0d0c0601,0x9),
(718,0x40943cd0d0c0601,0x60009),
(474,0x244204060000,0x2),
(612,0x8210240007000682,0x13),
(662,0xe84004060000,0xd2),
(754,0xc40c00000148,0xa2),
(905,0x828400000206,0x1),
(971,0x18001c091c0000090,0xf),
(647,0x80049000902400001020,0x3),
(622,0x1000030f100002060,0x7),
(344,0x100000000000b0041004a00000,0x1f8),
(798,0x10000b57110101020,0x30f),
(184,0x10000000a400b4000000000000,0x8f),
(327,0x42800a0000000000488000000000,0x17),
(188,0x4008000040514600e77940048400,0x102e2f),
(152,0x300201920000,0xe),
(199,0x30000000000000009004a00410,0xe3),
(148,0xc0a06060000,0xa2),
(180,0x242005100000,0x3),
(249,0x20007000700050000000,0x3),
(309,0x18000000000e104,0x14),
(241,0x60041000e224100,0x0),
(250,0x8408840800000000,0x1b),
(135,0x410000000001104,0x18),
(197,0x810000000000048000008580000,0x30),
(129,0x50051000000140044,0x10f),
(144,0x9042d20815044000,0xc68),
(244,0x800804c000000000,0x18),
(342,0x8010000028800000,0x5),
(268,0x8640240082040501,0x103),
(265,0x1c00000a5040000,0x3c),
(231,0x6008684903180800005,0xf),
(252,0x10000000000090000010c0105,0x1c7),
(253,0x8001000090210000102000000000,0x3),
(202,0x9200000004a00082044491460000,0x47c0),
(332,0x80048000000180600000000,0x7f),
(318,0x8020000280200000802200000000,0x27),
(320,0x20000000000062102010420000,0x1f8),
(182,0x42000064e260000140000000000,0x183),
(136,0x50087849fd580c00005,0x3c5f),
(218,0x87e0ffb594460165,0x20f1597),
(185,0x802000004c400000,0xb),
(195,0x8102070100000000,0x3e),
(217,0x6048684000080800000,0x3),
(224,0x2000000000001520000e7164004,0x3d83),
(183,0x64830010c400109,0xa09),
(269,0x4000000903100008401,0x107),
(271,0x101c0303120400060,0xf),
(247,0xa6f2be7121c0a513,0x6387d7),
(273,0x86e2fe512be65517,0x8713c2b),
(223,0x85000d200c0,0x100),
(248,0x40187840f0401048080,0x81ff),
(259,0x20002420740100000401,0x3),
(279,0x20000184000021840000,0x8f),
(284,0x4002480248020800000,0x3),
(305,0x1a0000041c000000000,0x10),
(166,0x124820451c000008080,0x803),
(314,0x18060080000850c,0x18),
(171,0x4204600062100000,0x40),
(186,0x10000b0f100600000,0x3),
(151,0x8660421000000244,0x2c2),
(5,0x9009780307020000,0xa42),
(55,0x8400018400003104,0x88),
(14,0x10000000ac6f9602a403,0x12211f),
(19,0xc30000014200090000000000000,0x33),
(41,0x20a020a0200000a000,0x3),
(59,0x80200000802500040000,0x1),
(30,0x40400000802400000000,0x18),
(149,0x1100000801181000000,0x43),
(131,0xe440a000c0,0x10),
(83,0x9001100524021104,0x0),
(158,0x9459428526820305,0x68029),
(8,0x8050602010c,0x140),
(163,0x80008200923100000201,0x3),
(165,0x2020000021600140000,0x3),
(167,0x120000100610140000,0x87),
(172,0x80009200921110100201,0xf),
(176,0x408ba850600010d,0x7c01),
(177,0x80008200822500040220,0x7),
(169,0x400000000000080008200821100000201,0x203),
(153,0xca0006020000,0x70),
(155,0x41c400000180,0x0),
(179,0xda840e800508,0x2c00),
(181,0x80000000000000000000040942c500000000,0x380),
(189,0x80008005800500000005,0x3),
(42,0x1d0199304c9301200,0x40db),
(175,0x8418820400000140,0xe0),
(191,0x8409d2050e220701,0x31005),
(194,0x40953850e10014d,0x6400b),
(70,0x80018204000000040201,0x47),
(90,0x9001e0002c2804c0,0x410),
(154,0x8010000029000000,0x5),
(157,0x8000000000000000844204420000,0xf8),
(161,0x40000000000440c040c400000,0x1f8),
(102,0x445600100000000,0x70),
(33,0x1110300000003104,0x40),
(35,0x8000862471c121048281,0x7f),
(71,0x849230002d905100,0x838),
(64,0x3010000000001104,0x28),
(88,0x24000080ac0000000000000000,0x0),
(139,0x8404000011040000140000000000,0xc3),
(101,0x20007000700060000000,0x2),
(20,0x8610820406000000,0x4),
(34,0x8700900100000000,0x3a),
(15,0x2000000d20200b4000010340000,0x4fa),
(10,0x20000140014021400000,0x87),
(0,0x800080a0009,0x21),
(2,0x9001780104020004,0x90),
(3,0x810b78010e0a0004,0x7484),
(12,0x522011204100,0x64),
(13,0x8000000000000000a211e80106020000,0x28d0),
(11,0x8010602010c,0xc0),
(37,0x421fa850622410d,0x2e041),
(18,0xa72128012e200008,0x98a2),
(1,0x50108000f0a0109,0xa11),
(38,0x8711d0811f5a4101,0x290035),
(39,0x412988110120009,0x12c9),
(49,0x8412f2001f324108,0x48830),
(53,0x8411900100100009,0x105),
(54,0x8731f3810f3a0309,0x2c800e9),
(21,0xa731f8010f3a0109,0xd11071),
(6,0x21c38106004109,0x2801),
(16,0x2423600110120000,0x302),
(17,0x8411418109188105,0x4031),
(23,0x8531f2810f3a0109,0x624071),
(24,0x8111928106080000,0x441),
(26,0x86115a8186c00000,0x4301),
(4,0x851128010f0a010d,0x18821),
(9,0x8030f8000c020000,0xc8),
(7,0x851178010e0a040d,0x32423)
]
private def exports5 : List (Nat × (Nat × Nat)) :=
  exportData5.map fun (i, bits, signs) => (i, decodeClause 144 bits signs)

private def stream6_0 : List Nat := [
0x2f9fb1c44619c2e60ecaa1c21f7bd8e367f698c7107438a48638d17cfccea1ef50868c853ade5638638d17e5f3f3dead5289c686bab3ba5cf910d9c89909872f360da31fa0732168bfe6e44caf97dee34664977a8db2d6d9a1e3345f3fb4a593a03d40ea1b46b5062643878cb4443e3a0d17d96b6cd05bb3e099fcce2d22af37b40318bb7a881c87e7578cd17cfed3a29bca74107090c8fd670e94cc0f21c30d21b307070d99d21a3c100a5e231e32c31959b681543820946afa24827254c1cc1be5383a0d9fda821f21c59e41c68be7f06d5bb38b506263a0abcdecd1957e083e608099fecc96707063066527d776757f3b29f04cc524f94ef1d06cb13080a707d07db6a566c133fcb838850cb6820eb17d0f8eb4740741a2f9fcb119438f3f65a559b1997e52f14480c811e7f99bc43e5d9df59b6c1c2468fb52df7d9b59b68be0e1b33888c91475f9c95b50,
0x638d17cfd88242acc20984e74049049958e2b8a4f8667f65978c3e42fd90943353763de9ecf999c41d898fe69c63176741a2f9fb211bb57932221c30d41c3776f50674868c01a39b601a4d3041de8f8ef11ee73164364b8fccc990b45ff3a488386dea0ce9803473546308fa3e644f2a5dc6991345f3f9ec71e338329260e8714915e5038c85b3fa34638b4650a0d9090e20e1b40a638d17cfd075e8f21354c84b35ec1b9bb1318c23d90b45f97cfed097cb2747fcdfc2aef246355f0033b2642d17e5f3f6426389987365973a81c73e486b387404384a283f94ce26318e345f3f41bd438f57a4d541e6618990e3e68f31881cd40e40aabbd46cffaf5e4f188fd671a34388386d02990b45f3f36c5f2c9cda006c34765671f39184cbaebc9b2e350d88255c0c71a2f9f9d018fc75c527c333fb2cbc61f217ec70a19ac461bb1ef19c7ce0ec4c7f31834ebb3a0d,
0x4d87062c907d5e2b03ff1685365d83f62821e62e97817622f23710e1766a343fe1165e1a5a05fcb745a1a8922a2920e15b17822f2cd10f10f69725c6b8c8dc5a14dee5e47d176388fc031a43ae3ad1b966fdf360a6cb320e20820718a17f0940a34de14664262ad41092cd2ce2cb0cf317451b234e6146d1ba2725a872821259a59c59619e83ed15ca144de838d1f0add7f20720834b31910b3360709c86e93985105216a0bc166967165867a0735cecd10c5078dc2730a21242d41782cd2ce2cb0cf40e69725c68ccc89ac8917a6d8a29bd4d64d42722fec6cbe4e51bd1b21f064414883d3993806e99134ef03d25cc89fb8dd431646c58ac644da6c9c892218943b2323e4e6a6f4be3649ac47c4a0c854db220dd31618a9bd4e614464481c5a8b8cb9119991356a1680bf16a34bc0be1ff1190b78b40b9256a0734b30bd8c196a191365ba56190b5df45d5dc4e44911b50e1da23e4fe,
0x1eebdb27376912ecd17cfd0f9899bf85d067b2fe8bc3fc64c6217d17e5f3f68a3f8b1e7fee6379e55803c125c26b30bab00aaa185d90be8bf2f9fb0e3500f21762148f9e21489e1aab38702c65153724d47f0244abb9220d6dd58354207a32303e4a93a1de5d9b3f28c6c94b07b85a2ab1591563f785f45f97cfdc6acaffdccf28265fd99b0723d7a2059d5bf560155bfd6fd4314207a1bfdcbe7eac0464dfab242e3c85d8dfeb500f40f22702961371c68349b1b777d2aac1a7bb3e2fed5046acfaf0e9e8ec5d9a2f9fa1d3123ed2c8df5d94dc1c3688934ce769c6dc6a4b06c89c9a7a9bd17e5f3f6263f868a8cb2ee6f04888eaf0cc1ce48f10f15b748082e41e1546ca2ea10a194683d06d14de8be7f19521437b1211565071a19c6abb20b3581468a4a24b8c9e0e1b12a223d94d34c92246ae363645f76a766762629ef5a68bbf35dc971da24827232a4d8,
0x41f0a231745f3f24b7f04d270c48d792acb15067baecaf4c9e0a06f7f084890a7daab97f21d1ab658b9e7e511bfd17e5f3f71e3f840450ae66b15444412368eabeef2037c4c3c948503fc2c5d17cfd8b0ba8641c37257f09a64122ec9aa3c1ef53627e1d7e37a5157f39dbf49a9ec779bb37fadfab031a0fd669bfd17ac80d7d1995811ef1b912413948f3bd43873a02966b72f6fcfd10698d36e035f50f4823722722682488bb4f2873140aa3a8a88ac1adfa5e8babe87909c89a092159a18943a0f6ff45f97cfd8929b59a2ec9def1dfa747e776778a6f45f97cfd8990e1431a290126b15fabaf20923f55dffb2dce2e9e08272554abc86dde4906b85e181f78848050cd17e5f3f2fe419ef8627af41bd8c9e42be165e4abd943345f3f6248cac97f59621d17f68bf2f9fb5e3f4dc2e1b7f04122ec9aa3c70dd904eec437bae57f3ad1b90084d8d217d,
0x37c85597cb65c874599a2f9fb1342e5994dd5cbb254070a6b2c5133fca1467272fe1bcf2933280eb0fc80487d1f1c2d17cfe5984e8eceab9a798c5dced1d917f68be7e7c85bc9cdd966508b52fe13d7fc31bcf29271099cf175ccec39134e0e10f83550e168be7f60c870c211faa2bb43efa9df41117f68bf2f9fc15d67c85baf48bc790792e1af807c6fa6c13f96c19c88bb36699048fd1d658a5c0b3345f97cfd89232b32c4f587c8fd85b368b3e37679043e75bc97083e9008f4e7772828d3bde537a2f9fc654853120df1922bd642fb070dc94fd1051fc104a4e26ac589cb157b64f22c5d17cfd8a8f10b89f8637d7f4464a831a31745f3f44462459c9e1506f73a516ac4a9110be8be7f1952147aa223120deb245c9dc699f92892e22fab7228dc9e0f80d91391225783b33b1316078d82bb98bb97c7dd718e1d68d20dc8ff9b1ba36696c4e62cc,
0x2b845044a45619c480dcbd6716d2724652b12ac51cb39afa52f05f1290e4daac07bcac1a2dc719374bb4bc3226dc65c8c888dc60cb35b97b9ea18b38b693923295895628e560da8cb511b1140be143357997f06e9cf14213c95854ca3bf795673f56816d1cf2f6a8d191cfd17cfc9687f1f61e9783de97632a1426fad71c55842406cfe4e90ea5707e599a2f9fc1349c2c64286f22a0e4930e168bf2f9fca637c8775766f04888900f0cf10b1d9fac5f6a5343a41cb2e94f67ec51c23f82cc8269385cc0a2224d7ea216864c0b9b1745f3f72668a85cb31892326abed41e21f7d63e808599a2f9f8dee73ca44463cfc1abb0a968c5fda2f9fd8f0dee3c99739e54a831c26fe105aa09f8aba0d1663913082c9763bea891f90e36f174822ccda558ca9e5d9b02960df547edba4424145cb3345f3f1c28269382cc62459c9e265b3e41c2d17cfe0aeb686ab0,
0x13f82cd6540dda589010bfa0523e37b2c64345f3f90a1bc8ad0ce34839059a82f2562685c17d9f82f638d15070da224d33d922445dc8ab719043a2cc8f9bb1b91ef3be04eb3571b93c1f025a1cc17d69c9e46c9c86c87c0be338374b34320488284278e4c4dcc854ac843ddff16716586786437832122f05b41a61a219e5b2464ed46408b5aa95a144190d38dcf212d3067c62f6452fdd140942c616d383d2ba2bc46646e3061bad178fc96a3e9b90b06547bd03d2f5c1c0d2a488628758375614338339a2f9fb9e8975871a5ae624adc67204c51680878848679f5867360f148b1673f6e32e45c646e19e19cd17cfdf8258a32c4d070da224d33d933f1664846de0884b615294e444e55ba4012202f1f25a85832a3de5ae6fd841c502fa2f59a05d6d2a350c5fc6f99539e5708a08a88ac3380be9370b702e71a292d75468c88d0b883400be97b1832292296b223dd201669581672a3,
0x36ff5662482aa28ba1c10968bf2f9fa1f47d0e08784f03df51bcdd85340473bc83ade4a6eb841f25ad47c47a8b90f68bf2f9ff07afbff652123ca6384e7e22e109a95e1bbd0e2a8884b45f3f71a68a2d8ce464263207fe0c848f2a2e84efc8ebd60d41126d2cc6314f9e89d49e073f61e21f9d484b67e87d7f8fa0121c7d51e91f22fc1ee5f3fb3e14d0f9e423ef24871c3c3afc4e0fe8a135301195826c47a0673650826321a2f9fb122c82e321070dc95111fc104a6986700acfc33c8745991f9623763de47e7782fb044d38ba440cf68be7ee7b9b0637bde4a70ce68bf2f9fb13465eb064067104beb57aa283c4381bcd573fa509a550f291104af04f0cf10f1532905cc98c86e5f3f19c43a8fa015fd111cfa182847c7bc772d38ce68bf2f9fd96e6c414d4379e522229ec92ad1e09e1a0e7aa840ef10f143848e937505cc4d1764d8f328e44339a2f,
0x2108668fc874ee5a77bc7aaf4bd934506f83d17cfea723e874fb437bd931521a58b83d17cfe42a3286f62422acb3438d02e05bcc273197bf4abd66ae0e8880becfcf7aa71af1f4488f06550ea4d18bb79627ac4b68dc5dc8aa907c017df7e3e194226c5d17cfcf55081dbf628e102f1944240582972707070dc96699cfa8e7b1878ceac3242165bfdcbe588dd8dc91f91e1d6a079d91d71d8aa3d17cfe4d932379726b9e5c8d319eb9a6839fa2f9fb0f73e024b437a64ae8cc87f2e8cfce352e45c9b211c3a7a3b15d68be4d84efc88ed1fa799948412d6cb11bb1b94481bc23c4be37dd938799bb11d556f17433ce7e8be7ec4d2a1c195c12d4a139e7956190fc848ebc1e89df91e32d22a5cf73f45f3fb9d94f28ae345f3f96237668a97cb99e512d6cfd0fb838f8c82024b1707a2f9fa091f255c36c4ce79090c812d3ff65b98de7948352e8c7,
0x2648b43f74a223e3aa8fbbd8e2b923589c892138323b8c76a049140ad8ad0bd91996b16f85762eacf2280ae5b8b7c8a1a3646a8f74922751396469c0755acc0e406995d15d43786ae8bdf1ad23647bd5c84e44909c02c9718ed25cca87397f0b40bf8870c111b0b435131178ad8bfb64800f1e8b8f6c69c887c0b9345f3fe0d0ea42a3e804cf43fbf9662224b13d606d1223c22ee41169f99242490e4e49490c5ab1e8a540f81e2ccd17cff837da1be9798a90d2c5c1e8bf2f9fa1d47d00afe5992c48088fc90c1b7728f0d3b06f79c1e8be7e09a19f202fc1c535c67bc5c95391f84248689cb117809de32a34769ec61c83d3e4c966674760b20be8be409940cc9665e1b3f02de48484fe578ca8e0e1bb8e58a6212890d0ef71e8be7b0ce967df84eb8f67e87c8711fa8f45f3f8a61bd3294108490c77a8a3ca212d17e5f3f624e0d64f7a13af20581f7f2761a962,
0x1d918c56dd6aedd70e6a8229ee7e8be9b4cc212434b144cada0e1b92a0a39e674b3ef95d427537b3d95144902b9ee7e8be7ec4d191903f84cad06f2f03ca73dfe3ed108054f02a5015b68be7e27316a8d0e2c18ae2b71f3183329aafcc941d158643f20c3a95a68bf2f9f8de27b063b28b075a85e9b626a8d0e2b765b388fbae38d4b11993af7e4fe139368223a2a6f45f0bc1ccea9b9ece7df90cca3f4decfe58853b384869aa4347498c4281de23d2fa1658a6f6045709c8f126d2c45750be8bf2f9fb122cb15a1904836c4d0bf0705037bde50f3ed1250ea9bd3a3f3b931767ee7918444ab4e0f45f3f62816f309d93fbf02d9e0cec86fa2405d4621d4263ec5d9ff07070da223d939d291f73574af07a2f9fc15b25fb133d642fe9486e0f45f3fe0e0686f22a0e38d1666dd2d9a21340671762cb13d652b0291bc286c6c8b91110be49,
0xa70c23e80d46cfc12fd0e455b8d45e52e0f7abaa3e4d04908754ec338cc1f981366d19a953e1280f702f5cc5e860035591a4eb300bebe20fc12815a46b0ce536365118b026926d68c67353b8d206f0ad345f97cfe34b276502461ee8d6fcc924093419512847d8729d8171f819c6ba55a16049c9b85b8e34e81a8154c18bd9369690b086a356e16e86806a1f286a372fa6d2726e16e38d3c93a2a48559c05a24bc898bdb12339a2fcbe7e999b3537a326e38c5b92716054d3a2a48559c05a24bc899f40bdb122c80beadf2db0c90ca182232537a2f9f82ec58caa6d048f9037576262b48c8ce0de992b648671a2dc2e1bb3ad8bb3f13d4687165b3871a19c2d8ce68be7e5a95a15b0dee789d1e87029d9c16cad353290c5b37619c75c2e15b68be7e7f09ca139e997204865995a16ccc8f2a45aff1f738fb34420121c4314a60f32e5929eda2e569a2fcbe7e3789ec1aa3438,
0x1ec9120efab05c6a0670f7af309c6d193c6949240f88f440846b0f90f713412430d19531528442b1390aa9bd4cda31a020c20220a4d85be58214e57e5b61721941963045d45ce4bc17db0e8b2d246e1a0d9fc7d0ea9e8671c822d0f8bf3249a303c9a0920d83c47a20423598a91489c96f86823494187b88f956a9b19cd2dc2de4681a0d2b6bca5c5751341240fa0ce15d0ed0d016e7e40ff17222de4684562f619cd354d329b1bc3007d44ec1dad16049c9caba2b995362a4ec1f0d1f88ce01e3b5f934c2062b086414216e4ea19cd5294d2c72c310310369b432864f1a5e32491ac48c4a03dcc544d04dcab54d95b68be7e6e1f99248121cd989a092133d19f10d47be9d8adaf23405742c093aa75d0351ab7c600fa8b9828d9191f27615d696416e2322332340d00d06dce490da26fc9c79894235946a9b1602b6d17e5f739243deb49951344df939b456e3dd1ac3ccc54a104dc3f1569daa4a9b5be96a,
0x1bb52aca1550db818f8fd3297db56054a01a0d17cfd8a2e504cc48b2fbb431f250faf270384d705c93444299b64244147560c11121d172339a5b8ac0a02fa2fcbe7e0b8d055c670330e55e5434fbbd332a37c87027abb3782444786757888304c466871a49ebcd552f5b9ef1e831547c4a66c3508f1b228cc6a7f9f7d7db5d1260d468be7ff35c9f140a2225e613baa217df27813bca1632a63befa2f9fc9835cf780b09d5afbf02b932a32e44498063885f73bc1a0d17cfc671ae7bd16d09cb9f7e05110ca8cbbaa217dd8e778339acac9c02467364a1b930172d9fd0faf270385256b92688a588fe2051737984e44414e07ab090f540beb14330e5d7af23e405d2185cbd31e0d141b62e8bf2f9f8df2f8f188fcc1bb968def083a771a5e843af2e6dd35f9da1de4c762eee1385cb45f97cfe32a0698906f59a1a22bd625138d33441c3725444,
0xdcbc8ca25a9d288223a662025aca68adb47ba0423f99c28e28fa6d9032a75b54cc404530b595314d38611016e1586e5e46512c2cca558408ca6b5c30b6a2791c0be08834af8c00b011c081b45f97cfcf29e098ef0cbdce44f111f42584aae89b828f45f3f9621a81be42a879f69219122a3498d468be7ef6490d030451a041c448ecde46a1110f298f3f0c2d0997f4bafd0d46e5f3f1a88fa1f4de39210340b1f1b945db6e45634c7f17c4a101f835224626e2502321aa54c5704ea011518769d4a02358a3a6cbf05718e46e1a8dcbceb0eee45634c7f17c4a101f824626e2502326c050e6d9ac0d52a62b82743b5008ea5011ac51d365f82b8c72371036b832d614c16d384147b6404a11b06407e063844057cb452905f03b5a2f9fa1c42539131fc5f106a0918eb3575984dd6343f43c1c27532aabc1d66da870d46c2618e1f83ff4822352331150e168be04ca97dafeea640639f91a8d,
0x18223251645d3646512cb303f02c49b511d3314c1553875bc232c0d3c055a1ee2b6d2c42c6a923c04704642262f64562b0d2b06228da1ee16ea665b62aa298b0e8b5d84662862f65dc454198286d7526ea765b62b0d17cfdc897b91ef6876551c783ed2522651dca3d17cffb379ab697c1be3c2b412908a83889056051a224db1ddc8bc5f118e48c325578654db3482cc8fa1d64ee192dcbe3e4a14ec580598c44db8d626e5e6a788fa54ea688ca9b5be3c0192a80192d3f05e28f8fe3ea2b99f1c89fd1f10b88b68b42158fcdb9034760b70b453315315514c2ee1586946eb36c7762262a7c4639681231604cb16415b15816642a698db206ad88fa54c7e0901f31679688be8a3d9fd6b21f42a5a1a9d86911f4599b97c1e29d5ad5b03f05689b4f982abe754b113227164692815847e018d30ada3e93b1b6574a9aad56d16068d94474e8575a5606991f49d8db20654eb68ada9bb0e8b4662f63025a22b6,
0x2d28f92811656c718b71372ae16046d0b024e584a9ad7b97cfcb909f8a00b129985a16e2c32d62e2a6d192a608c88bb7902046e0445e9671812db14068ee4474cc63853c53055450c5f4604608bacbb44fd619712c623914013f69c62dc4dd1b45806045c9a2f9f99530d16f14d7e47b8b20c70b49d45b8e32c02d2d2d2a662c42d2d84c622752ded1dc88cc72999d4a78a60aa976ac32d62e24722d2d1fc2ac445805883dc2dd4cc591a53c530e14589ab716196b1712391606bdd16514d6cfd0fa1555e16e168a662aa29e57a578210210d1796816079e654ff044ceac443dc5905891111f4a9d6d53314c2d64045a45350ad3761d168cc5ec604b44b5ed6c0fc2c32c776e372d2d84c7b9f80f70fdfd0898b888923985ba9988316b2025d4226d756221ee2c4856b607e1f31f38899f29f60b134ac23685b96da999eb88316b2022262244bd750b1372f9f92847cfc0a18ac22223e953ada2b6302,
0x8d45c43c9b0a8feb60790ad8b005ba9988288308092f7d87ca1e4d2244bc8897492fdb0cb88b591c8b0b72f03c79a7f94688c8adb67e87d35c3f32c29edecde6ad97923e89f9b640c7b94f8b984c3f01ee9ae1feddfd0b88b6a3d05ba998a98a60aa9770a034d83f309844c48c3b89fc9dc4844fda9d49f848444da2f9fbe278b1cf2891b56459b664e6d1023e440c4fc6545a0b922622f4840b489fb7b379ab62d022db640c7b8b91c21fbfa17116d47a0b70b453315314c1552ee117a6905991d11f429d5b09dc3f045e8640b2c52c090c4544841c84a1a01a8ecb6cf717284909851b314d76dd6bd17cffc58e794f89ab2d07241c21f947a2f9fca81bc1b91e53e2409231d66adc92a909b87594386a345f3f656ae35019e28c91b664f02db28e9cbc58f1791e4b5c853191e51dc64b45f3f8f241ee0ad637c782d7a2f9fbe24792521237053286faa673eac8196b210,
0x4fc6988288091f86f37822bd936d070f887927e29c079367e198685ca221f145436d1e690415b54c405a6f0db3e29f8bfc5b4da2fb55c40c4479378b2c451ec851e4168f834da2f9fd5c6886f90a3cc860d16c782d63452c494890c2522c852492240d0766f2350db3dc5c947098cc535db71a2de2d932521164284a89083845b2f4094046764e3e448cdb2064cad58d110814d0d3196424b787e8f3dc2b6a923682e22d646046422a1a2d178d32e4f70ca8791f611c0b188a918069b4b888891b9178b18793767a36cc9578a1319411e7f8ee3682c81a6d1794f0f21f842642a3f8001ee7f42242e28ea16216ea6629820220c20a2aa32a1a25da28a1785dc5d21a48125ba1401a2d17cfcc08c1817414625d262028c2885d458e1a61a226625c5c81a2d20a4bc82b45eb93dc32a8581e432c848fd1e56d5246d05c45ac8c08c84543c9a8cc8d445456da3ddf91e4a9296a2f846422a460,
0x5836f309c6d1938f9409031581e01437e5f212fd724a56f2c7d155024a0758cc0777227c4210d17cfe0a06f3b2c5c8542723c2d7a2f9fc6559c45823c24347930d0163c18e37af741b23d83c5a5cdb1235920cd17cfc688791111891219664286f22a2445dc89f13c58e48c4146550314509c7b8db1a80c9a410647d0eb27710569287be019a641419a765af2720cec9056b6c8197f0b929b5b6adca925af7272ccbc9066cfc689af30483c889550e4979a1026eb1a50eadc1f86dc6b2f30d52a62b9008520e253054ce184405b8415a2f9fbd924d1206fa1e1e4dafe32921868b45f3f6261928ca1a28b0b06a8d0e195a98fd9c714a38c9fccc9cf71059c7856d94064b6bf13f0d21210921a2651a501fc0a6a069de376f68345a2fcbe7ec49195919228ec19ae344d209319a1f0f2186ee47c5a7bfae5ef22722da5797d9c92592172061690717b357574325a2f,
0x9045bc196dcbe9f3a56de5e6a1816687d6eb586142a9086e5e49046112c419b9790531a1b37e6a508c88c0659b7a9f09c85797896f93d855dcad62de0c70cb6c4f16e16d17c2381056e5e4dc4a18b1dca6c659788d4ab60551e2164812502a9654f72b845ac314b9113c32da3554fca9d6c0af0cb68be7ed989f14a31961de4ce3298a424378163c19424587d891875143a17d17c2f648c533a32c8a54573f3d80525a62e8be7ec4cc4907f7d65110759ec9942422428ee9083bda2fcbe7ee3c37c141d04853ed3de73e875145a7a262322306b05121de1d6d17cfc65879189240a428f290832db5f89e32884a4599400a3ec48ca1ca24a282a832da2f9fcb8146414418c48888b2b5b9dec907112121a42858186a04eb2139940ee7b903ce44db7c41a82460c9661a60eb47d2770b06cffde874d32100cd3b2521ddc8bc58ef8848c4a097d6e3600fc15a36c8197986f1531605b65c05be196,
0x11e490c868058f0748df06cc1cf662e139660b21f69c77616afa2482728461be1cc53883f45f3f1a21e466044448662481f7c84242966e6d31bd1210722ee4432c194a4adef2415d936620cfcb116647f4f5078ee74adbc2cc2c8b7cb986015be8ba2df18046b2e62881a750a0a90d527641fa4e44dcdbd99d17cff278d26d9031230f95367b86550b15b9964249b87f4f5524425078a7664a60b10aa9c29c385d85d23717817a08c6a96f9621bc1c106107885a0be1e89740692b7d4da13e0496a9132677d0176dcbc8c89a13705d362e195b6a661685b82e27d844e26df4332b7c4143102e9530564a0cbbcde4278bb38066767ede16fe545d17805d34943df4f44255b94d9371724882fe0f328328d09e537b3f980a925b616e26e8cc9c062249c7ba352dea2538f48425a2f9f90e875f98f8fccb084372f1a0bc905764dc8831b640c7b9ef80669b9258d0cb0dd10813712826a56e2d60ab39,
0xfe2488c96fa174a41ba5ac9c8aab79209c1dcbe173ee1556b0bf06385746e85f72fb0a5ac9c8aab792090be97e17d17f0a96f056b8f87b2e0e8be7f19e08f22434850dee74488bc5a3910d078b1ef2bf8350db83f56b73bd920e2437060f02de529295d5f0760f817203acd59ddc91c8b3318507ecfd8f9c51a71f43a83f45f3f8ca1a298883d8698ba2f9fb662651b1436c4c138c8c81fd890c5a32a299cf4cd6ef61173cae5928c63c6b7d17cfc54a0e3210b8ef4ae3148762e8be7f19514c2d11e0331bcec98ac5d17b907be6646751fa8a028b045d209a7b741a168d9fa1a23b34c58345f3f62697009c64fec4862d19514ce7a66b78bbd838b2e7c4c6054b45f3fa8d0e2c18ae23e6306645e1178b3ad9867447769c3e4ef4644424cf0a956fa2f9f8c941e4aca86c58217add3383d8920456cc0b5c780af45f3f8cab38478,
0x1231681371193a8feb7b6edc03846408492083f04a05743b4b79b915ed8733139140eddae53d07ecfea35ad0e2c19f69eca3f310d20451a041cbcf666f18f9c918b02758771787c48c226e62e8be7e8887945bcc74bafd31767f5769034a4c6707b150f9110de05d85e1b7e942417a14e37479a76152f3d98a8892ab6498abe17ad3bead9885e345f97cfc6f8281a67bc772d38bb6b9e262253562d14254314dc2718d50a41c1212a146fa3e43cd4394dee5e2a91956429f29e0f40b46e5f5854242a9196c6b207a14fa17d17cfd892a35ad0e2ac8d2fff4e261072f3624c7d0269d17cfd2633b24628c921d4fc1bc47eff16cdb6165f68188a3c537b497c778df1508f845aba41c83f7c6a985397c62ecfe32868ace10e333a2fcbe7e1b83c9456c56244445983f823c8cc11f090d0321437b9d1210722efd0340420414efbcedc830dc9a49b71ad99,
0x3824c90c013dab8fd01a0fd25cbfaca0355c991c80f5b82614c52b63023067ba2f646219a19890622a5ca16e1f24e05a61aae0e97115e3dd22c22510d31747c1ee382c9a8c314538e383cb89f99f6174062b83a56c60460c5ecb84b49b983f63725a1f61738ad88a08a8af11718ba9b09c071c6e4b43ec15b61caf0b5116b83b54c6f1540db4c685c9b409e8be7f19514c138b894f35f8dfc1adcd2905d92da3d2f56dd1ecd8e2d57adf72f91665064a1e657ec48c8d3b19597b4b14aca20279075c2056f0b90ec43dd9168916578f356fa2ff3dee540f99ec172674b3595c1d9fd835467cc870fc17baa230f8317813adc5379009ec6426c20719e213d17e5f3f86c4743b275e75a75ce0ee5f0f8d39f84829ea07de4b86b7d17e5f3f15d0faf5bf0589b32c48b31934b14791a4121a4286f22a2420e0d010545ef3d91a883db640cc7f17c4a105fc606,
0x12c852f84800dfe724622c7164e891f94bf64f31301ffb82fe85845b456d0ac7f27f2880a004f45f3fadd89232b213438b06a8e3efc0fb555037f0645adf45f3f09defce7cccd52a06f06ecd7f1ecbda0d32605651e50ccae36ee4910c4cc93757c632a81720ab8fcad8b88b591c08708a918027a2f424e093255cf59c8204ca8972fe932e22d62bc62bf33dd22c4246289b22ae4dfa87c17396c04f927a56c60460cf748c43305b0b9093da1990705c807f1b0638ffc56c5c52088c0fcc698435c1d17c0fe4c70caaffc1d098a66ec8ff175b3e2e253cc4c34026255f42d387685c5a0c6a84a7f84e857057951827acc4e44cf6ba4d97921212007215051094ca8ce228bc34c799092b02182c405799fb3f92b3d319a02b126085e1a6c98fa44121f56012a13256333f45f3f7e02df66a899a86986f09f4e2e908981b772488666283c9998ee40795026544b97f75406,
0x4bc1e84e2ec8b45ef45f3f0cf5cf999aac19ae131bef633dba52348593096ae45448e0af142623d26be03843f2c27f4dcb6cafa9f0f823aa15ad465ea72908a012e28227a0de04f4f48d83277fefca5cb6ac38f32819f12152468f6504510140dce8be7fb729a30fb3258cc772f853e1f052aca193b270fe152461f21ee2c27f49095f47212e1620b727a52d3fb91bc2a218220458049e8bea817364950d1c46910b061f05018ad8b88b591c08a9180870be8650ca98ecbc9327e9e41b6ad8e0e9211332d85480b224f47ec45f9b0ea067c4ad885783b3fbda1d1eb3382f155c7e2584c8f04c0b2630fb245a7c3e04ca650c9d12215246d5d390f73fa2af484af8b285885b8970b126fa969fdc8de1510c11022c05ef67eb9a8644430d269300ef7bd9fc8502eca10f85d827b5b867aec7d4444e1f31f055daf60c138caafc4f0bd5a15be8be7ec483c8cd4b2bc4e2564d0988f,
0xd9f350fae4ab6cc3aa2ade44b7e2131bd86a3c1980078b8138215ec8541b23f78e8d134634045c27a6ec3bd2319427afd210d31791d17cfd33434916106046fc8efbf223bc138cab0c4c9d848e8be7ec4c3ac3786e32ac31f920f1018ec0e91d32b886c3f09e8be7ee3d6492e12a06f06ec7402b32a33af1ec96e05c5981a0f8f272090ae98df5be8be7ec4d5be65c71663213bdb5ec199efb4331bda4121aae4544841c84adbb3152ae48c7f1ec8fcf2870a0f75a1be319555015b0d417116b54f23823011533f67ed743a176e0d0d9f1712bda1e6b29a012f1b7d985c85e2b99fa98061f662f05347b3d9fbc16bc5cf3594dbaa085c8aee0ea60560187d985c3e0a8625cbfa123926adb22c899390a42f0745f3f3e668ca1ded0e2a38fd513ed187d91be172aa2f7b1712bda1e5a02b28808e9aaedb6126904c685ca7219cda40e9b,
0x1de2390d1238fa5ccc2076bfe189d2819fa2fcbe7edf8ce194562e504cc48b322cf794a19f34c23350dedad558fd5abbc92223c82e4f423024745f97cfd9e1390e1bde0aac3aaf10888f0ccfd17e5f3f7a668c90e1bc42f05560888f10f0ccfd91a1f5d9f136ccb140fbef4d2383ac45d9a0e2675564745f3f09ac46f22ecd07133aab03a2fcbe7f02fb84c6fd9f558e889575cd5a46044e20e4b148d55e50f41e49e4247642a5309eecfaa890881568c7d930656af03a2f9fd0faf22f4d26123837c8755c8bd5add07111207dfaab9252aeb7fecde50e99e3368e12c623fd46333f58498518f5bec0fbec7ccfd17e5f3f58b5e4286f90e22ecfaaf048392fc88955abae5e1a2622da3020c9e23b2e48c994e5031257f9b25f823243a479010ce12cc53f8fbc3642525e1e65449cc324a915515427e4745f3f15b3e4b07,
0x345e6f42bda2f37415cd1799d42fa2f33813ed1799b31745e66599d179976e745e654b1d179943efa2f32610e8bcc90d3b9793e1e772f27a49ee5e4f1b3dcbc9dba7b9793a75772f238aaee5e46d29ee5e468daee5e465c1dcbc8c0cbb978ab7bdcbf6bf1e8bf2f9fc073a44c138f53559251e770107412263f1d7149efecb27c8c485fb5e09a32826cfb068178ca8e0e1b33a9ec87946631f94ca5253d2ec79de8bd43353763de8fb5cccb3669c63176d7dcbe3408c027b3f66072047a46973308f8fd0d10d9ce97d17cfcec983c5a5d2371a47f95982633f3a2f9f8de996504a081a78264898e8711f33259fe4a35e869088eaba4703b3f8386e2821e0263051c47246973308fd7e21a21b39d8fa2f9fb9a38f32b2357f1c0c1d0e2a36268f9997e6629c68ae20767f1410f722318,
0x27ecb8451a2f9fb2d11268be7ec9c445a2f9fb2411068be7ec80439a2f9fb1e10d68be7ec4ce7e8be7ec4845e8be7ec4097e8be7ec3c425a2f9fb0e10868be7ec34b5e8be7ec30415b3f57c206d9fabc1026cfd5d880b67eae83e9b3f5721f2d9fab40f86cfd5907a367eac43cdb3f55e1e4d9faae0f16cfd56077b67eaa43b9b3f54e1dad9faa50eb6cfd33383d9fa640e16cfd3086eb67e97cc9ecfd2e86cb67e968351b3f4ae1a4d9fa550d16cfd29868367e888339b3f44219ad9fa1f0cc6cfd0e865b67e870329b3f434192d9fa170c76cfd0a857d9fa140c568be7f958c468be7e7944de8be7e438c268be7e78c305a2f9fa67cae8be7e77c2f5a2f9f8de2eda2f9fb062e5a2f9f9d946fa2f4ac5bb45e71d4de8bce205a345e7082c9a2f380162
]

private def stream6_1 : List Nat := [
0x74d3cec0e5d9f949dcc63cffdcc839fc313d7e85c89394eb8ec1ceff19ae3f0a51877dcbdcda1e625cbc294671f4b4f20ff2907e04103fe79275f0d7c03fa2e794c0e74d28d82112a02a21ca72ec3d32c7d5ce8108fc74515dbb421486cd60b7a9ff44ca33467312c973c86518033d9cf9dc9627add966418b0e719624f2dd3d1d902a6bf541dca77d9fa210c75cda759c893ae6589a9de96895488419df45f3f28c44218e73a25959961a643d25514df26bf5a5a25487906519a2f9f89dcf4ce92a6428b5bb298c665959df3174b4d068a3345f648fbbc73c03cdd61cd1ca0c98d2611cb31f998918a1877be11ccca2b72f792288dcbde18a1b72fd39406e5eeb84fdb97b9d13e6e5ee584f5b3f51278d9fdbc9db67ede04e9b3f6e8266d9fb7312f6cfd8497367e4725ad9fb6111c6cfdaf08db67ed68455a2f,
0x3525426cf5c8bcaa8d3dc4e4291b97c154d83b41393b12983ae1c62c0a54289a2f9f98e4f2983d23d83dab55325354f29e29c4a221d0654cd55b31b61b852a5068ef67a9cc29028838ca60a9a8d4050a50e60aa6cdb89b90a8367a3fc3f9b329258a58856e17cd9e8df0e02932a791c76a3454da290288a58545ae7f2d5731454a0520dab28a09c89a8943ff29edadd95228a7352d9cfe5628a940a41c5512851429814d68be7ecc87b09515ba78ae43a4a3de1403ba3bd3be3bf51d0ff10014a2b52b95ab6ae8d50d734a9cc531a2f9f9484166b3347fc530eb855f262643831f1e59b53a9290d17cfcceb25332983952d92a11dbd2e7f298e4f19236ead23da41b142055494c68bf2f9fd1d4eeb003c5beee3c6746d03099967cc765add6718c9b20d14c6f1ef21355c77f98c30839e72924db9f8106521cbc299a30566ca4372f40a3e079293f852081f290d,
0xf2d94877bc1fe4cba47c90b10a2799d709c9d81491da1dab67b4560a6281f8aee7192a94063f2fad570ff0ff68be7e7b8ab2c796ca43bde66c7c98a0c457738fa09f0ff1490fa69306169ec543e9b3f4cba50a90a1c90a022a873892a029dd1de9dfa8e8800a507d07c88207cb58a0c457738ff0c953dc922a87309414aa8a07fb46f8701489ce85862c50e97248aa292dcbc8d1a51aa4e826ad1fe1be522526260260dc8dab09aa8a07fb5ab14213a323c8f45f468290e6c6706503f8024fcc14ebd41037126d31c2894f6cbada56d4956aaa9f2b140dc6e5f3f43418a73d3632c03e83e140a7921fcdcbe7e7d84f8e7ce802f8ebceb8868850e7a844a2418dc6cc749b20c512a106b9a56a417cde5e1732c159b148d17cfe6b0599a3fed9bae14fb18990e0c7c7966600a9d9e8bf2f3388780e498c0a66f8e780dd6b668ec8f126d4f1441ae6948d05209283a6e,
0x3b9aa7f9543ad962a33cb650118466274d3d26bea55437c39991a941366af54989c14b94a2231b64f22aad3d2f9ce30c51ec39feb35080d9b656178699ca53c37c484a4c54038c294a3ca304ac551aa209dc36c541ad4cd544ac53db9791a0761deeac6e357b27d2d0d527c2740761dee5e49318dc6ad041029801d7354ff2602341ae290294f2d960f1223eae93969ed2aa429f1c629dff930693913828a14a692813728714969004f700b4a4e4caca8d4f290d208f2c1e2447d5d22884c1b97cfc80005959d2288ebdf59abae2035ca868f78d3d3d131046e5e729d75045863ae0c91006e5f3f89c8916d811d66b5354ff1fe75e9a81cbae3de66d01a0f10d0a0195b56d3396899a52341aa1ae5464ee270d5ee5e7b0eb8ec4ed105446835435c9e49dc4a43fdb63ccb0371a2fcbe7e521b3e3de426ab8eff61031873d3324bad0dc49e4d43e829027c7c0028360a658,
0x6247eee3e66a6ac014a94a47fd65438754b6a994c208d9ff2b93c717ae3e6b044c74854e705e8be7e67592c4d77a5231e57f6c404b99ae3c959aa01b08125074686dd278774b43e9b3d17cfdd628bfb2921f5704488565ada5c31616ff7b798a8e6e5d5ecfc4fc34bd0b9108a5ce75ccb10f3dcd018e8be7faf3bbc73cdd61d19cd21f3267dcc90c7966b2800899d1095053373c610677705b4d11981a2fefb147cd7c092639cddcb5facfd351df5e035f4d5afd17cfca29d199ff5916776201392f675643399d64a66e7bad1306ac820f7469334afc55960db83ba5a604f2d9404611ef07c8aa87386f87314214a09b15fd3f240a9c6f9a0c629961ce411b97ead041029800fca6a807f39c618a73b2c3ac9588208d0a406bb57b279ec7d66b72a030774b59b656178699ca53c37c488484a4ca2838c294a40a304ac4adbab99a6042555fa5a,
0x39f724395d34f3dd96b6d36584342d93f14e2483af18ff7a7b8a8e495901a680b6eb28072a14a27a234f2c1e25618dce1d8c94f31ef72f26035a730a267322341aa6954d08d34c653c1d8df2931306a4d23f18c95b4f7e514e26047893cc74b44d44ac5544e0398a507bd75cd016c528fe89586b86a93b93b09489834aa94a873095b49209a34e3e4f0ee968aa87386f87314214a09b053b59512e0b6c79ee681d629492096ce54e64e927a73031876a60a54a4c29c7bd23c2704fa4ee14a14ad17cff5643d96b69709205b208d17cff67cb33220813f0ebf4bd0b8a68a89256626bbd29614a3101a97397bc7c97bcf3f337eee3d673535493c95a992948ff9d59b892e45174829bc699d112b6c4e830ff0927d46d4eb5f47f43943d83f4a1c47d488a884ada2f9f82e8b8b620259043135de94a66b8f4069aa77d2e3081268d0f75181d8fa10468be7f93c7338,
0x14f9a4a4e24b910aa686752d5d2296f34884495046892c4931b9e0aa13e0fd13639b4ee4fa1cf6dc9b345088f87889b368f13513905505536270b80224c23e4e09dc9f4dbdcce888d379fe5facb522e6b053d98b40425e27f2d96668980ff88d38e7fcccf7a2f9ff2ae790eeb58bc2bde66cceb339aa23440a21b140fea4576787391a6a65d29504c1b11c9e638663d8f99ed20ea30a607cad57394d55753dab323272146a3051c234d93698e476144419cb4f1ae695c88a514f9520730e388fff88f45f3fa32626c9e38cf99b0109dd93875f9fd2f57cfea6f528010a449a463de89f875fce71ad08b3353455f457f45f3f33a99a3fea54bfdccae33277d4519f67e4595d0bb97b4d5649cfe8bf2fa3a9d5fd7fede39e6e8ce690f9931b569cc6680ee5fbd9fd357ac8be58cf0be4b9e437cd2918f2aeb5fb4bc97335c792b354032087bc,
0x348b37f3e6929a2009d9893290a211360cd092a23d9fb42446459a44962498dcf1c885509f22fa11fa73664626cdb9d10fb4fa09e11f0a129b26b4ac4aa548dd4ddcdd82fc2a9a750f7945a0a26cd76488dc8a2fa149c9d231cea0aa447a49a4688f69a8e8202323d17cffbfe55cfa4a21dd6a0f4641b60013ec598b2052084d54472798e198f7be6e448336e29826ca7e4755c47ce75266ae248eff5ab323146a30506c8f4a692a09b345f3fc9e399d666c05073fd5eac90e10f8c5affdfcc8391124daa67279a9007287e892943bbfdcbe76e95dfd351c51363a85aa8ed2ccea435c2ad3dab94e092bbfdb3d201255abb2798cda0d52edc8a1d24a27da8b279a8c07ea8f09b37d6aba6a3a01d0d17cfd2f8089905594d3551916a45b9e871358293071f273360233a9bd5c9b266ad593cc66a86954599c33435d1b4a653e9336f739e26a26a88ec74149a3bd750476752,
0x37c0639d010c6cca092ccf81cc6e784971a9b027c722272230d08df09e0a12ac00f5fda27334452dd2a0ec1cd873a6c0be4e437cd58460e784f92aecff875f9d639b43c04df1d68f6891ce17ea4ea54c6e784693604f84e4460284a252c55cae07bd28e28220256c296234d54838c9b94fa2e08c35fda262fc2fdb97f048c1a553a1ced9b02f9393b50e70df2a43b31c6ec49b04fd6917ed3dd2a2fcea0ea43ed49d360e784e44f8a607193729545c1ef72fe09183590fb6c9e6386609a4b24e1ef39e2ec502fcd504d0a6052448c2fda38037c488a1ca5848c2fdb1d934137298477ad50d8c3802a9b461fbfff1dee5f1385d473a834a6523275253a3def1cff99abfbdfb3f91f3fdfe8bf2f9fcedc68f6e95918e816ac49059aabe4b13f96cb3344c1dff7fa2f8ed2faff8701053464e7e4f1fcf33a602cceaeafa132012e4552270b75088dd4a6908d29615f,
0x2bb1439e3bb1d5711f1221cad7cd7dcbf822ad8e93a2fcbdae8ecdfa7d25cf0928018533a32bfc510e56946b88c9cd94489f09c88c1bfb99c8f4f66645823e65d17cfe4ac648f092d76e73ca47478292a0178841b0b1430a20d746852745f97cffcb65a4fad1d8611893378bccd838e56fe14511c89a523224d8dbfb97914b725b3925824b47dcf3322be2f6e72a0b39b39d35f72f9db5dd299f01b8d00f5bf93eca9fd8f9164bf6bb5f45f3ff598b1165aabf3582b1341e4a1b33a4146027f80c9627f2d96668981339aa72262875a24cc9194e5098a249e7bd1dd8c6f891149943892007b3f67dc691d92a24f73d1cf7a95a3bb18a009e274ab065d5065001c6b1edec6a8ca9cd47d17cfcf64c099cd54aa03a7d2a9519b7399a0c947c07a760e6c034a80dce4575219275093cc70cc53155cd504d1fba9300f72f9fd8e8f25,
0x35d2f86599a2296f4932ee5f5ff0c4f497f276476275c81e402c2b5c92c695f4d29395222a219754e7f83f6becfd4e954a7349d7f297421e53e8be7edfe1d7e27a4a9c6bb82a24d64e73ca6bb1946837f72f73c24e4a006149c8caff3b073601695cea952306be8bf2f9fa9cc59ce4557cf29aee7849400c2995fe760e6c02e746f94acd81392981371c7171104a7dcce47a7b3332e83f32ec9524e3193fe2f0f0162837c60e9b027226e5306bee5e97a5824b29dcf092e3462c800ce8afe162fa185d929fe760e6c024f86f882d361b727223013c4208829fc25453ec9e6386663249c4963da3de2988bb9c8b1f26f330f91a0192a75a4d2aff6a86282688edab36e83666a4e92211f7fea1c54549d17cfd3326075a6fc9e638663de8fe67378bccd83a933558533a6b914b725d2737f5ae5d94ad3d259cf55cd504d1fba9335f7cb65,
0x2be87e0729ad823acad49ef0ca5e59ffbd17e5f3f9d81cf550fec06f1cf00f375874673472887de11ce3dfd7e8c989a332798cd20d280f2fdf8bea6a4eb3f840468af9d4b5c23414bdea9f795dd29d49d3807a2f9f99d116ea27aff87458c40c603d4118bb140f72a21202b35cdce1b84745f3f3be3b273b5f5e01e10d10d19e223250d0bc6745f97cffbf346344340788fabb914314019d0c82c442c39eff2a67cc50d8ccec04a8375be430120939d7ce26e78e4593847dfd93cc66907c85ff7fa2fcbe7fdfebf01003b2467fd6e345a91662d358289e2bec4d25c2b7dfda277abad195afc32de66807a370274493da6bbbe668ff08b1f18a6bed7ed76be89d1b709d6b7e7b4d777b5f583900b371fcc89e68bf0a5f33a1be016acccc9ca6c04eb4f690019d1df858be84ff2179c8ba12a37fb3f80a8ee29d0a009e2724e772f232,
0xc916f55d4544d0490d6435d17e5f3b1cba7df4cbfe091ad467d5cd9d2a0ee74e98ea0674e7d473d5d01d51d09d59d11a93dfd17cfc965be4a4d24b10fa38ac120ec02a380a707aea5f2ba3f45868dea26bb3f42a18af7c7d0bb97e547e4788b0432d1c352073afd75219290b71cee5f255cce30d7e697b9cf7bc462873a37a81ae8be7fefb2aebfab101ed5550c554e7bd2315dfe8f7fd983dfdcbe76eb74a8386ca52374c4be6a9fe8fa3b9133072ba14cba5d68649d71d791e20a5b9341240ee29d2aa0a17d753893589420bb3f86e95fca45b912424d526523a9aba143af72f9fcee4bf39c64bdcfa195d0a1d29d328ed40d384e1efef0ebf4a4a0e8bf2f9fced0e2a5a4132e97fc23e5d0b102181df14f9f400e94eb46bce98eb8ebc8f14714045bcfd24a50268c23b97ced0c9c89d2bcf74c4bd23a5773273072c72a34a73627c73e740,
0x23c2485505324e61cc1421d650e8bd0c98aa0e0267407d17e5f3f9db8f43823f3a541f46e993504cc31af39939539813d4d745f3fad6020c5bdf2fe1607048b028462be6337fdd28542751ff790e99b0462fdfd4a42de9e27471dcc6633d17e489d19d6870a864275afe4e7f4a5253c6671a3c4e980aac858345f3f66021d33c59c7a2f479ff245e8ce8e289bc2c06796ed8a84eb45f3f2b8b2a6564b1032868f9536e8d29221d4522524ada19e8be8e1b8399d546247930f017fb3072a997fdd23518450c958a84a4b2dd25943a45268272b1a920df09768a94986f88ba97bd44afa3509240e329340528767ed6039836ca94a989cc284a1d9f81cf6be6b91924287381f45f470dc1cce923c99aa7f9b7330265ff1aa560c239168ec192f60895cf56b6242270a2a03e92412302aa549ec36c7aeb5b3521217d77cba1718496,
0x4dc046be7fcd057fa9ccafa5172fb97fbe42433593afc96020c58f69bf436fee1637bdfd67d062611d17e5f3f9de5f8bd7a0fbec4c8707f1c7c9f9a470bd4bab48265ff748cc54693fec50822e940974c36a73673a73e8acaf334e80e848fca1d18e51c53524e83a27ef45f3f16071e6202dc4ea9a8a68012522b93419a3a3835882488a9fa8aeba04cd24b0b06cfd0b90cbca285b3f2fe16274a11ca19f944f49d3985088f952927d55654c16613d4004fd2596e92c275a39433f2b914d66ba2f9fb593100f60cf72f9e6a2a15543a3943f0d6d35d9fc0418b7ed2f3f82657f2b155464cd45e68d1f8bf2989e61f81bc1ca5565284e614224a54afde8bf2f9ffbfafbe6ee91cd53ff8e6e099b303ad265ff7490f494c412bf966b334072fc660935e29850a141f67cfdfd17e5f3f75871e3f4a50f9a142846b855dad39867a45270,
0x13f85d0d110b275f8fa6701199650c5e8f72f9fbc4504125e1bdf78243817a75c75a8ae8be7f0ba1a13f64bad26649d74fa52c00bb97cfe76632481567454787f28abfe4c0e98e9485085c2bc7e8ba2f9fe5e2ac4cd20809c7a948e2bb97cfe577f2c2c1d0bb5f13c3168ae8be7f0be4a66cc071e2ee7994344428fe5f5b345260a2e92fcb14cb3d17cff875f89c2263248168a90c896fb1334820271ea5236fee5f3f9db7dd31d290bb5f92c0418b09e61617c9660bd5ff8bccc7c7e7bcd1d437b4ccc05bfadff7e17c9660bd5feeb491ddc861b313da6fe86656fe8be7f136ce5dbe960c4d930bc573287d379732b829a29d11be2ce8bb7f402f7c7da0a2ba2f9ffbedf33ab9e4cd110f3d8f937c808c5b2837f72f6f8cd06f5f48e021feca0dfd17e5f3f9dbf939dd49d41d29bec4dc7c948e17,
0x3292fcb6595d1e83f7e17c94cc61292b166d8cbd768fd17cfd8990e10fb8fef48da3a6e83d17cfc12836fe8ca020c5abd11eff4cc610e41c80db1d6a4687ee6d8573a1506dea0267e84f91df164f3d4f71134f6a41be24452651226847ef15cf9a6a9ee8448cd48e89c5d27e49e4f3d44f0a48a9a3b50a8ef5d8112ed14f76a6a452624426851213cd14475e49f6171cf0cd278c914c55754d8d0289a3f752673e8be7ec4c87033151f1d5f48ebd0dab33316a5499c9e61fa1eca3c6ff45f3f74fa49812c8128344b1321c54687dc757ebd0dab33316a5499c99ea4024a95f45f3fa323168088b257ebd1cd93321dfeeb59b390724c2f1619a4f2983e21fa151ead704e4488a4ca5563ed513b97cfe774104fc850e941b7a809ba84c934f3aa13e1223ab39f3523a071745f97cfc0acfa5053d2c1cfa34ca41fbec4c871c7c948cf2aa6021a0b5f32e8bf2f,
0x1fa0cb07e8fd6507f9c50a73d8abdf5aae9ab9f3a091f5e8be7ecff3f4d591c044898eb8a4f7f6593e46242fd9f19413b068178ca8e0e1b85e7b21e5198c7e5329494f63a5d6745f97cfd9ff5b1238d16bfb6fd151eea33de72e831ca52617df93e174f60e68404ebf578085e82b8a8c0167f45f3f626438690e3d4a4683d74fa40a95179bcee5f3f9dd5517ee983974a7fd0a10b8578f8cfa2f9f92ecbe599a7541826aee9f49300cec4c87087c7f1c750e663943f427bae8be7f46462d011164afa663098bcdb0766633b4a35d454d704e433ecfc4a456082721fb5c2151240cfa2fcbe7ee8ce3cc48e345a9c745e3e4abe9489198b16fafddc67690abd5f45f97cfe775545fca33a64214cd23c3af3a53a50a05775c8ffbdd6a874cfe7928650bbabaeaccbf6ca0ce3f7f261741eba7d2964d9d17cfe26d9,
0x62f45f3f92b136495c42e848b94bee5e53011af8c73f924245e06866b9e7b9ef9bba23247b77fb1740e8be7f8b63d209a6885efb1371fcf48e681841a08ffa7286c28395e4c903a2fcbe7f3b6dba63a523fcf8b81620d7ff671992e7c96381f81568fdcbe7e5301045ebf5f8c742e4363f94e424210f76695298a0d10fa200d739903a2fcbe7f8b620d7ff671992e7c95841f821e99475d73c5ebff8eca0e7bf0497f7b97c0414ebe31d0b90d8fe5390d34824848be2f45f97cfe830880291865fc863b5f808316c5a1547d1f25626690c938c5fe3caa1ae61da9f2156f8e50d744123f47694e1540501bfac207cd4347aae0791fb45c973c86c207cd0f7b43ae7e8b9d4a6548bbf17a71857143aa03e642492d1745f3fc948d89998086c207cc8110fa1bda1c13f466f163f32c91d7ff1d980074e30e0b261f3d8cc0f698b,
0x9ff9fafa3c3af13f3ad26793c748eef3735c1d1fe6b11f8c335638ca1f9fb6514215cd66bdf3db7e77cf1e6a9cf610bbbbe4af9fa919c65df25cf7ceb1fcfebce231f3546ac91e4dddcff3f59da820d64fc2bbad4d679fae544f4e5ce60e6491891cebde527e75a609e01fd8fa2fcbe7ee3c31d60dafc7ea89840f98c5a02333d99aaa1f5f3629fe75d31d4317b97cec4f5ff0d1eea0e945341014860cb9e3f90c76be62d01122976106747b473687b9d1370bc3e7bf0fd15e063f439130fb2ab91d22e452b3864dc2fa17b4f7d091cd89f24745f97cff1652c41affecc5a0687d72daac5330f3670453a2f9f9f3495898663249b85d72f610f884c95861c5148042a390df81dcbca60235f7fd0fae5ba5429d35cf3dcfbba46ff3b087c2e6adefb1effd17e5f3f81620d7ff6973163e67e0a1f5f16299879b382,
0x353b13b894aef45f3f620b063e6610a1f5e6ab37f94283febf91f338e45324316c53cd9fce0b9530eeea0b37b3f74a650a3f24bf3cc5b5fc9ebb6cf98f82ac9df48dcfe3e4eace8209f9d68f01827fd7f67fafa157bf27af1387cdf3c9d17cfe8219d89fafeeb50ba679393a2f9fd96b6cc9d7a0827e75a4ccf00ffafe8bf2f
]

private def stream6 : List Nat :=
  (List.flatten [stream6_0, stream6_1]).map (decodeChunk 11 256)

private def exportData6 : List (Nat × Nat × Nat) := [
(1448,0x120000006828600,0x184),
(965,0x120020202020000,0x30),
(979,0x11c001480000,0x1),
(723,0x1002000010460044000000000000,0x3),
(874,0x110000c011c0000000,0x3),
(162,0x80840000000e00000000,0x30),
(206,0xe1621100000000,0x1c0),
(270,0x3120a100000000,0x20),
(347,0x220000000000140,0xc),
(371,0x8030000089000000,0x1),
(181,0x230223000000,0x5d),
(274,0x10020000300620040000,0x3),
(352,0x8000000000000004a8042800000,0xf8),
(210,0x110202106020000,0xc0),
(261,0x80000903180080000,0x83),
(185,0x1200000802181000000,0x43),
(168,0x4000000000054080208520000,0x3f0),
(187,0x44600000006000,0x30),
(167,0x4a054080000,0xd),
(31,0x8100802106120000,0x80),
(8,0x80003a010f0a0109,0xc31),
(28,0xb000b0001040,0x1),
(17,0x410110400000000,0x18),
(30,0x10000010c01080005,0x8f),
(41,0x4000000000000000000000000000000,0x0),
(73,0x30000000000020000,0x7),
(76,0x50000000000040000,0x7),
(106,0x1010000000001000000,0x7),
(114,0x2010000000002000000,0x7),
(115,0x4010000000004000000,0x7),
(116,0x8010000000008000000,0x7),
(123,0x300000000000000020000,0x7),
(124,0x900000000000000080000,0x7),
(130,0x40100000000000004000000,0x7),
(133,0x80100000000000008000000,0x7),
(139,0x8180018,0x0),
(141,0x8280028,0x0),
(142,0x9080108,0x0),
(144,0x8500050,0x0),
(146,0x88108010,0x0),
(149,0xc200420,0x0),
(151,0x88208020,0x0),
(158,0x9400140,0x0),
(170,0xc400440,0x0),
(173,0x90800000108,0x0),
(174,0x85000000050,0x0),
(176,0x881000008010,0x0),
(177,0xc2000000420,0x0),
(179,0x882000008020,0x0),
(180,0x94000000140,0x0),
(182,0xc4000000440,0x0),
(183,0x18000000000018,0x0),
(184,0x28000000000028,0x0),
(186,0x108000000000108,0x0),
(188,0x50000000000050,0x0),
(191,0x8010000000008010,0x0),
(192,0x420000000000420,0x0),
(193,0x8020000000008020,0x0),
(194,0x140000000000140,0x0),
(195,0x440000000000440,0x0),
(196,0x18000008180000,0x0),
(197,0x28000008280000,0x0),
(198,0x108000009080000,0x0),
(200,0x50000008500000,0x0),
(201,0x8010000088100000,0x0),
(202,0x42000000c200000,0x0),
(203,0x8020000088200000,0x0),
(204,0x140000009400000,0x0),
(205,0x44000000c400000,0x0),
(207,0x18081800000000,0x0),
(208,0x28082800000000,0x0),
(209,0x108090800000000,0x0),
(211,0x50085000000000,0x0),
(216,0x8010881000000000,0x0),
(217,0x4200c2000000000,0x0),
(220,0x8020882000000000,0x0),
(224,0x140094000000000,0x0),
(232,0x4400c4000000000,0x0),
(234,0x8180018000000000000,0x0),
(236,0x8280028000000000000,0x0),
(237,0x9080108000000000000,0x0),
(238,0x8500050000000000000,0x0),
(240,0x88108010000000000000,0x0),
(241,0xc200420000000000000,0x0),
(242,0x88208020000000000000,0x0),
(243,0x9400140000000000000,0x0),
(247,0xc400440000000000000,0x0),
(256,0x90800000108000000000000,0x0),
(257,0xc2000000420000000000000,0x0),
(258,0xc4000000440000000000000,0x0),
(260,0x8000008080008,0x0),
(262,0x10000008100010,0x0),
(263,0x20000008200020,0x0),
(264,0x40000008400040,0x0),
(265,0x100000009000100,0x0),
(266,0x40000000c000400,0x0),
(267,0x8000000088008000,0x0),
(268,0x10081000000010,0x0),
(269,0x20082000000020,0x0),
(271,0x40084000000040,0x0),
(272,0x100090000000100,0x0),
(273,0x4000c0000000400,0x0),
(275,0x8000880000008000,0x0),
(276,0x8080008080800000000,0x0),
(282,0x8100010081000000000,0x0),
(283,0x8200020082000000000,0x0),
(300,0x8400040084000000000,0x0),
(301,0x88008000880000000000,0x0),
(302,0x80808080008000000000000,0x0),
(306,0x81008100010000000000000,0x0),
(313,0x90009000100000000000000,0x0),
(314,0xc000c000400000000000000,0x0),
(315,0x880088008000000000000000,0x0),
(316,0x30000000000000000000000020000,0x3),
(317,0x600000000000000000000000040000,0x3),
(318,0x180000000000000000000000000100000,0x3),
(319,0x3000000000000000000000000000200000,0x3),
(322,0x60000000000000000000000000000400000,0x3),
(323,0xc00000000000000000000000000000800000,0x3),
(324,0x4a800f0a0008,0x210),
(304,0xc400000000009004,0x18),
(331,0x10000000e0000000f,0x8f),
(333,0x124020600000000,0x30),
(336,0x2091041000000000000,0x30),
(161,0x800000000000000190114091c8400090,0x8033),
(163,0x41008f400502,0x129),
(189,0x80000000000000008515639dcd4c069d,0x5840609f),
(253,0x400000000000000000008411638509588200,0x51000),
(308,0x10000020602000007,0x8f),
(248,0x1000000000000000019431c895880840bd,0x130463f),
(249,0x185116b87ab08b39f,0x31a3203f),
(254,0x80000000000000000011221b220a000b,0x8067),
(255,0x80000000000000008611600108409204,0x5000),
(329,0x800800006008e0000000,0x87),
(147,0x100000e0502000601,0x319),
(335,0x20080000202a00000022,0x3),
(119,0x80008020201,0x17),
(13,0x800048800f0a0200,0x113),
(60,0x8410030009488641,0x1a03),
(120,0x11000002420,0x18),
(125,0x84004a802f4a0609,0x14113),
(128,0x8010528008280618,0x201),
(259,0x811003000000a420,0x90),
(164,0x80000000240aa0020000,0x87),
(166,0xb0312f10a2000635,0x65cf),
(298,0x8025882000000000,0x2),
(25,0x80008080009,0x11),
(58,0x201000009080000,0x18),
(303,0x1410401800000000,0x30),
(231,0x8000f080401,0x87),
(152,0x8000f080009,0x85),
(171,0x315c5910498c703,0x54c3e5),
(68,0x42800000820a,0xb),
(169,0x1000144014400000044,0x3),
(250,0x10108010801080000,0x43),
(190,0x800000000000000190154790c6020094,0x1154c7),
(279,0xc004d404000040060000,0x254),
(281,0x80000000010c080481080000,0x11f),
(101,0x80000000000000087105e98e70a13c1,0xb5c3187),
(40,0x10000000e000c0003,0x8f),
(67,0x1040000018c00000088,0x3),
(42,0x121860b116420600,0xe000),
(43,0x109010c000000000000,0x8),
(148,0x10111cc600100000048,0x3),
(38,0xa010602000e,0x140),
(36,0x40810c008081,0x4),
(57,0x210000000000058,0x10),
(20,0x800018000c000000,0xc),
(33,0x8410900400000000,0x18),
(84,0x8310a0013e000600,0x1820),
(86,0x80010000901110100000,0x3),
(88,0x9400900500000000,0x10),
(39,0x12638930c884c0144,0xe009b),
(89,0x8200c200c20040000,0x3),
(98,0x9802110429008006a,0x407f),
(108,0x80018039920400000014,0x3),
(172,0x9030900000008000,0x0),
(102,0x60080000ec002404,0x81),
(129,0x80080108010809008000,0x101),
(92,0x80000208210829008008,0x603),
(156,0x409010c00000000,0x28),
(155,0xc0086018010c00000000,0x200),
(160,0x4208000069080000,0x40),
(32,0x8410140400000000,0x1a),
(35,0x600880400000,0x3),
(27,0x700700100000000,0x70),
(80,0x931090000c400408,0x201),
(79,0x1700410800000000,0x70),
(81,0x10000000000000000805000000c400409,0x3),
(91,0xc05160490c000409,0x83),
(94,0x915011000e400409,0x3),
(87,0x3600600800000000,0x38),
(62,0x8710940c08000000,0x30c),
(90,0x1710440800000000,0xe2),
(2,0x80001a000e000009,0x43),
(1,0x80001a000e000001,0x21),
(3,0x8010e000401,0x43),
(4,0x912051c000000108,0x1),
(11,0x9000900000000088,0x3),
(18,0x80242c48070205c0,0x4920),
(21,0x28202c000000000000,0x0),
(22,0x910090000d020188,0x113),
(6,0x95143e090e000609,0x28b03),
(24,0x802400002f000508,0x289),
(15,0x9004a40a0e02070a,0x2026),
(23,0x9534360b0f02050b,0x242047),
(0,0x9514be090e080609,0xa9403),
(12,0x40000000000000953cfe090f0a078b,0x9028207),
(10,0x100000000000000084103e010e000609,0x6503),
(19,0x18000000000000000000000100000000,0x2),
(29,0xc119200900120203,0x81b),
(44,0x43080000290a0000,0xc1),
(34,0xc1192e010e1a0609,0x42853),
(37,0xc511700100100203,0xc0b),
(14,0x94103e010e080609,0x18a03),
(5,0x9018768126022782,0x21021),
(7,0x91103e010e0a0703,0x2803),
(9,0xa0000201a20100000,0x3)
]
private def exports6 : List (Nat × (Nat × Nat)) :=
  exportData6.map fun (i, bits, signs) => (i, decodeClause 144 bits signs)

private def stream7_0 : List Nat := [
0x29d36ceaf54e9782982c9bcb514d0fe3ae5b83a8d408d5780647b55edd44f94e9d5a1cfe1c7b32998a74dd1791e3f258cbb53d3e7eac210f08cc024221e9af0c2133d89b669ea40ba6b15963742d8d4d700f9dbe4df247b7aefac5bc7c1f93c338f6d9d5ee3cd8074ca8923d505174cdb3f5a7c9bc841b4267b675794d1a4ae5dc3d424d547a9a48448b0474fd13a8652c72085c4ccf8872133da8418a15e7a12d12d92c05a2a1b5f3971888869124aa136ceaf7b23a46b9d11540ceee126a9ff5ea68c212115014fc3142bb667a12d92c12d05a2a0b5741730882a034da123a1d3f6b8f45c674dc7e45bb8f6b8f417af23c7fdd371ed71ea7ae99ba0d4cda9f286e3dad9fac2453e0d572e3c6d13771ed53484ca72a7cd57d3c5daae57023a349083ae914a7adb3a155f359a9c24d5a3464e47ebe955346106545cbe5961979c5862057a76a1e4e6d113a78,
0x2ceafa6ea367264245443a497c64e539ae5e8aa29f82319ddc4e1f0993cd2dca690c15090c1a3142bcf42f325a0d224f3210c1b6757aa748b4e6a6943ebc262932111ac0f2f92049edb6757a65f7d0aa752c1f175e97a73a5a3e2dcae981062940fe18ca6fa62a5a5a853435e6a63fb164ae4954e235ce40f8b499294023a49ad70b2bdb3abe95823a49ad2b55ebbcdcae51cd11af2866104c9a8557ca053253331f538266b391eea9fc50f99a7491461a8869c283a62062208d8921e03098c213592d5dfc6a4dd939f880f3cd5050445f8c5874429b194324193904e21f15424300e41320ec4a10ae3149ed959241246ce33e727654fab2c32f38b4a10af4ed505b6757a9a426047afcbe2af7ce9baee04257221a766bd10db6757d3e047afc844be2af7ceed842450a7a5fb5f0a1229a030993590811a94f9a6b46bd19a7ad42c17ae5b9f90ccff9891889879868b38b52ecff09,
0x4a031f3204153143252ea2ea694c1629a16a41d75e861180d284d616e31873d42ca037f73a7063e6403e2eaa4fd71cd86a9a18793d988b32c488047c5b6742abcb521321da5f157aedada265bb9644b1f752b0a0c9c39ed9d0aaf7b2cca7b44c53452ac9d0a0635a9c3d00cb415435b0ce8d22675c72039ca20ae958bd83e836d32098c93a4fb078b8c3e839eb554e44590aebd8bcc35c35da59c601436b6d3a43a6efd3db6ceaf54e296ea82c5342d483aeb846838844030952d5227c5b6742abe501ba89f0f8a1913363e6406b654e9169cd4d287d784ca72cad3da2e99ed9d5fd53f8a1d91b32e3d0c1176b69cd4d1af287098119841af36abcd6db22d21011c3043c061327426b25a98b26ec9d4fd2b523d1315b9317e2055433192964e242e35b0e6390d6db4f0357c491ed42ca037f73a7063e6404f6eac3075e7390808c066b25aa6efacc9d4fccac4d9524da95864d,
0x107468839b831f13133e73d50bc25f2570a3267b20d89cda8a29d23e0eb55e860b04fa4b11a0ccd8988026492b3951464481cf585337896287d21a064d8993010d11205818a34f880ec4cf9ce9d1502f0c9a603146ca350831368ae3411391507c5b6757acaaf2e15de6e5c13362658e67ef3e2298edc851e99ebc33534e23163136c771000d052a1f16cb830a4efde720711e54cf4cd8cd1d49236ce8557924266b349d32fbe8553a960a4f8a6f9785d4a5cebd0cb6b7118d4955e08c0527da5008e926b5c25d4d57d321fc50ec8c7394b869a196d6d96e2927c5b6742abe500f88739a8ea9fc50ec8d99648a745d491463e64049e2ec4d432dc634be1c82af0d406ed4d0c2220a1c927db3a155e5a909d0990ec11cbe2af4845db5b44c0f88815e508a3450884626d42b0d30f3103113123132ea4434ba41d5360d4238bc3c04e418425aa3519380f504ba9a85,
0x59d337b23f88780c2652b4883084d66668d0aa056a75ef35a93e5cc1f022087c49ad08d6b97c9ac900cdd0cc2133db3d1a1accd8aa287000b5ed9d0aafd0a65f7a3275b1965d3327c59aa71031fc2ea4df2f040db35adadc10304602965359438c6206db3abe93afcd51ae2d32af4666fbb7b22a834cede190c2266b4b58c70af1248e840c40db13cb590224d2d7b67878096b1894d61fe8d0aa12cb6ce855794aa72cc734ce8795d2b56e6ab04610af403cd9a4d57b2a5a9bd6a133d42acf2ba503f89be0e98a226d97aa7ce174178438442a6d2c85205026506898587f2486bd95ed9e139e998a00e55176f6cc51a8606102b87a84f95edb5aef6cc5007430a4e58b146d9d0aaf63c5908d539859709e996777f37062fe84ed62615e0eb4732484ce6b20899ed9d5ec784f8c1cab5490ba995c2d27e18e7aaf2486ccd6940239003384cdae3f628,
0x24594ebde5410c83142bc3e11211025b43b6c4f64c8ae650e2e4b044419944287ca18f819b43268b90ba0ae4cc0b96d9ce9a6b0e42ec04aa0239dfcd291842180731cf50ab39006eaa197f2526d9e1722693494874d358721760255011cee183e639b0824d6c4729641643068e6b98340c9c3e0e7b2882bc4043e0e7b6757d1a2d65510f01312d4d8b056c9c948949a855993e37524d24d6846b5ebedd4b5ec3d841293bf8c652ca194a592526d9d0b2804f8dd4a59ef29e8601ccd698fa999919029b03a74dd4ac1132a50e760628571884a44a4da867c46c01ac306a172ec647ccc6039b143e25420e7b1719d1f42e6847afc844272d717cb9f32d7a8559c8b24d31965cf9a2e3984709d2f93592019ba198424d6d1a1ae570cdaee870930815c276a161e03098b2624ab12d4c59468c9cc612b8f88fd82b53a6285c45c61a41cf46285787ca06224628d,
0x3539ac8c23575ee8ca548fa1e2d69d25d25ce2224cf6ce8557ca03659018fa5d29564ed4eec04aa25a0239084a4f99a21a96bf4d53b72a3a0cd8ce14133cce0f17487d07a06892b07d34579449424ac44c88e9b4ba4cf6ce8557c0351b44c65d2696b59c8b13e375266f494dce8cab7263a69a414ce90d593e5d02244984921a45af6ceaf1cdecb539ac64ea345ae719f8a5728f21e29a7b0ce798d6dd44f8e4c814a546ac4cd9a873a5448ba113cbb4448280924b5ea155f7602f6411ad674ce554dd4afcc9f1938d4a1ca1421f8eb97897421e06d873d428ae51aed2f16d9d0aaf9409ab203d931f4ba53752a4f8c9cb385031ad4f3387a8cc7cc661f85776628d2b17887d06d92e926b6ceaf7343f8a1f879949a3f2198e7468b5cae42600c3f5384b083270ae1dbdfdfa963f14612c7dfadd4a59ef88095889e5cca808645891124c249447efd18a15e1f08908812da20350ab3,
0x45d272556bcbb7513e0fa304656ba922d433361f4d42acd6e18225e0a6921180a594d650e3196bd27c6ea58260887c8b0fa13204746909cb51481391f4d92c9ac58ddcb80fa6a165026ad964090463e97897459c8b5dc9f1baa5625dbd651c1b0db1dc5762628f5611bf58a18147a0763e271e99ea8178a8a1a190fc1a20db6a155fd57b8f7b7f735ae0bc3ebb2aca83e899a5224d1d34d639552b76039b64e08c9f21425a3e675c6a43bd0f107836c3443d145cbb433f7ea14778a315d12877b6ce949760255011cdd4faf99b2526d9d0aaf940d4d93a718e913d8536b93e37536031f51e1ab4cdaf6487469d264a5d2224a2e740198cb2ed2526d9d0aaf94059c8b13e3751a219b31f5269982364884c55c3d84b539ac74664e53c9f4e351e3252e91d20cc891769d0065926b50b9974a66b3916344a1e4cf5330108e4228aa879748d10d485794494244a4cf6ceaf,
0x156a931c53f4dd52713fd49db3a155eb2939037bca382f0faf444dfdcc7d20d80ec79dd0416bdcace45a0ea0f34433674ea484603a9cd64247c976979065a93b6742abe50156a5e26a183a9292763e5d482c296ea84428d900b59d3a0b0f40a08f73afa7b4d62d00d12ed2f20f42d7a8557ca03659018f853978bbace45a0ea5609f2400d13d611d102ab00c564d61100fc25e98098907c1fa851f4a2c255956545ad8216722c93466db9a0292c5d21f24bd7a07d36ceaf82c296ea2d687847afc844be4d63094e35d8cd938c616bd42abe501b2c81488c7c29cbc5dd6722d2b0dd44f9200689eb08cc68061ec9d3586085c538cca8ca9de0ea8822b12f1f85dc4321981f4d28c7d20d80f5b63e6f9fca505d408e5d25e2422ee6b451ea165007d26f646b99fc53331f2d6dd4c10b0522d4acfe066c3414330864e1d11d07887d350ab38d65b897c9acf980846b5ed2521142dbf,
0x28f6ce8594095628e9ca63e53b3f5334d67e605a71d41919a7a9ff9db3a155f280dac1e5190332a52b2ac51d3941163e53b3f3204d615c0fa7e60686d14c64d4cd385e1399389050d400728085a42a0d9922c58520fdb3a149916b2b067e67c2962bc2c62b2ebd0d8ca858ada7126b19a1ac19996bdb3a165026ac80568c7d025212a9772bcd2c6ebd0e2e0acb93e7ff657c565b6742ca032a31f97a56558a398f94ec813585b5024c9b6742ca010332a65e951f428e64063e5af61a8ac287132b6206d2c02d8a1c4cae07d36ce8594082f5c5e580ca8c814ab1f147147b6742abf539a4fcd2aca90d4565d783f6ce8557aad4ae33e33f35b15832a65e71a8ca69127db3a17ce8994cb7393f790e850b00b1167279b76bf35893f3f0315c5252b4ff5069120b7d5ffbf6ceaf55a300e0adf50e50c24fa856682b8666e09ee560af22abdfb6757d254a70ba4c,
0xb3a155fef61a2954ed0f565aa6933776032b92d0615535744d0c0f49ccda0a7b61e62262482482231af7eabe9ba8d16275c93ed9d5e5a5d7a198543c07539acd0a65f739c312a50a7b1616e358d71051afe763295ca1e710ff1bc4fc63efdb3a155ed08ceccc4c98c78c30cf4ca1f995029095449e3f4ac0b2a6a65686a95843316c7258d19db3a155f4968467666264c63c62a68861866461c67a62e650f7fe4870bb196216016150a49eb383f9f5aca42550a38cc0fecb2b533566b0a5073659ba0c16f4d349a1eff3b6742abe5018f983990886b59a040ea66acd66bea736e9a6faf968716e96bdb3abd539a71919cf4f5ba5af6ce8557ca84aa4d152b02cada9b2d6ae9eb7451ed9d0aaf940856fdaad4aa34e53d8f991990a0fd42a4eb5c1ff9a55950ac19f8a367c2c6ebd0d882e336e9c2e7fe64f5f9db3a1650072c80568c7d025212a977,
0x78cd7a8d27675d358691a701cbbd94440651c630e2493e9a5f76e857c3f413c34187147696665d8f34828e767b35e28f6ceaf2954ed0f565aa692ee5725a2a6ae93c1787d7a22336b9b7f4d093ed9d5f2993214aa7687ab2d5349772b92d1535749e0bc3ebd1119b5cdbfa68264db3abe0f95ca9abcac1ad44c0e51f5e866b94693b3ae348d3e5dec96b3183e65893269a4fc0fd162b5e96516865c074646913b860e1d115cdbfa3031a28f6ce8557ddea7359a14cbef46473905632a7bd951a1fc1da56e731a90962c3fb1813f46f18c1fb6757fbe5383ca3bbd4e6b342997dce729f439fc2d669ebd0cb7468b6c7686339534849ffdfa695082d4d7cfe715098f29cc4e3496bd95ca9ab81f132ce6b6eb80d1a4d6147b6742abfc5868a7dea9da1eacb54d266eee5725a2a6ae07a4f1382f5ccd9879889892092088c6a0fd,
0x4b74e22e66bd8d18418e08b63a5de296d42a0231231130f19b4f21596b2a1872b8f654783384cea1fe7825b94d2a10a5b65d271995196226197a2ee2cb38bc4529b6742abea6af4160e03d4d0a791eff67ebf9354e2e2a1c68186d78c35384c44c48800a5b9e65020a3b55e8994fcf07b2714751941b1481a470f831e91ed188d1873999b473a63a20fd429fc32b73654974a54a436ce855798534364bfc066b0a367828eabb3e14f33f48b402a73416861f3e414d9529528ed28e9f093c28edb3a155f17869051dd72d22954e52a2e28fb164e931831a31b31c4ea31d4bb5ce2c17817788b28edb3a155f3bc3560ea1aa4cfa1ae52a4fcca9130533a11754e9dc28edb3abcaa2aed729e9154ed0bbb45e704c10a3db3a17df4652d534906d7602690551c9cec6ac586b8c61c3634a22636b9b7e82d46107eabe9fd539ceaed9d5e93c1e551535735a95828faf43,
0xb3a17ae69118853d23af2e262c47b1816a29a31a30d0d58d987a5d188ae6c487fc51db67579471484158c8a51eca572ee6b0a5ae65685a4c3452a9d992b61e48f284c2e0f26a14ac91e2b65430d4d212961a8f22eb12bc15c6287927b12d08887936a10af350ac346b91ac5649199b32a42e51e4258b056c60b0cc50b15cc96ed7b0844f11644496898c32c56db6757d0cb66146b91ad92ff6105348f9894f53f48c2e2a718951b4402e644f1100b922115a6a14a41eca5d25e33338cca9130cb11765e84b8b23c5718a1e45345e44b41fa9e847635c13e2dd3b14b6d9ea6af4686bca6853d2f93b82c47c266bca22d5f994a6d9d0aaf29028e95cbb9ac294ebbeb16e5a4c3452c3ca9cc44c490488087f8ca94ad1e4ba0cee681051da528f6573296a196cc28d20d7325ff1ecc20a690b90d8624278805cc89e220172442294db3abcb49ec9868a553b32564ca852d478690335669d462c9d2,
0x59e8d3bf2a828ebb29684b1616923c574373e2022797305c8881109cfd61036ac9d7c4cc225b8a72f27e9c463263463873c6285718e46273f58e9f39cf2224b473f4cd8b496618416e3a7af96e2d2dc2c400cf3767e27a571cf222bb4b44c696a1962d2d57dcdbf14e262718b334b3a122b586296a1c47258422022797305c8881108a5b4a50cdb5ec2110113c444e7a4925a0cb14b6cac4b747f66b30529aafa362d239c28ed7df427f13505322cf8409585b88fb3f4a40790a39ec8a52572ee6b0a58b4ae659d0947a9a1896a01cb65983c9b1ac6b94fd132fcd7d4330844044f5401112c524a5e87e8b5368d84f3005a5b2310b87e459db094796a29a17e16344e11139e92496832c599a3152902ba5a4f6111163694815f6948417ae5b94747c1971476abca380e56456d7339c2b428eda1e9d0adb55e29ce332a1f220074d02908066569aaf75072c39c2b2d,
0xae6a464194d507ed9d9d9988aa2562af19db3abe333f4b2cfcd57559f078c7146b59fc1485cdbf64e97896abb2a8318abcac4bb796140c6bd6cfdb3abfea3920c1e453455e82c84c526300d7df59af2310c2256316b5ec84549b41066dd809800f26d9d5ee6935b9b7e5212f0c9d2d57655063157958976f2c2818d7aca3d57e8532fbd0e7393507f0e686929fa8e5d421b96b9288d05b85b687018e5cc5ca20c18edb3abfce8994fde93c5e32715f4d782615188d0d92032b0abd2251aa729533c0f24e554b5da01a08fca1f6fe0fa3083f4d9b5ff9a473bdd71e4d579665cfae29cbb4e374d9510120fdb3abf53bb012a831830aabb9a14f5cdbfccce73cb0a0635eb49f68724f36fefd83d9fef49c9919fb6757b3d938790a43875b7b22cc35c2ce73e6b25f2ec06718aa2261952a6af3b81086835a29e3aef9c8ebe4a9ec148901286cfd,
0x533a83ddcf5f6f24189e0cdc5d5906644034832cde08c924d47d48e492208220d57ac4625d35fe66e7ed9d5f578f9545dac41061ab185af52a20cd74ee68e08336ceaf8ce9ea30a297a455c264d42af4b541ec9dc1db9064620ae18217115039ed7c59105cc990a589692492408205f84f915a0fdb3abd2793e33a7a9938c28a5e9156ff9a855e83c73b720c8c415c3042e22a073daf8b220b993214b12d2492481040bf09f22b24fa34c34893117c41052db1772025a2964921c61da1d62084fa8be19225ad428cb0d30d255fdf97e4b08be208296d3da3dc25a25ad1c61da1d64fa290d9d4e9a0345c66ac84c9b2e92ed38dd39d482240456465619b2f3302492471041106ba7332ec271fe4964981722088be73f4691a548e1fed36648f5f15cda508fc588b9b7f9974d134bb4b71471fab8ae25129541e7b2229e283f48905f84f8e811688887f9258a3d4a249015c6f0,
0x622999a09ee707cd410662f5eb0cc205c5178fc4023c8b2d61961ec1ea1c649287c14e15488a1d688c27026626e45c3d213c2505049de9ed1ec1280eb68eb0e30ed1e00e36aef2f011645ecac4b747fa6b30419a53225845282b58683f6ce4192b03d123afbb2e22a847d4a9a16b49f9b35a34888e3da4fb6744a4f0797e691478c429ef9f0c7a2ec04bf8a644b425a0880062731a4168bd1f55e7392ed0a0441b2d5af9173e6a07a36ceaf35c9d9541b51b35dbfb62fe7210abd2d5930987452e93e9224fc27b99714f02c30f42c528124926223f9e90811224524609e1168b08983303d1b6757f068ea89a98d6ec04aa0c62af3b95835c3dc2f12d11018d20b00fd6338503a0b9b087cd48a0b09f877a0f23287e07a058119a8fa27a3025ad5a69a813dcca60b0c6882b704fc3f03bd078441b675790614f6be466a14a8b89cf47dd809542914ee8ff335c,
0x9ee6978ce9cca7d7af95525f6ce8557b9a5db3ec14939a47bf57e1b1d838a7906276931998d30900d2e60897db3abe77a9dd98c15455ea4a787aa5fb3383c4e5fab601e61cef7cab131a01e6cb5a1412f3503d5b0790e4f49cd68f707e81f19c7b299da83f6ceaf9dc1b4f546714aa741f2b1578f9545daaf1ab3ece9e9cea1fd620b71ca4f2110603586c14c67734089ded9d5faff5c1e55157a903c768c33ae74f4d4b07ed9d5f76abc3b507dcdbf28cb71cac32126660fd58873e5d1d39987828c889288a3d5349cdffaff7e5543b5aaf954610c4ad71f2dd27a3490883caa98521322f3a1045b3ede679972022c65924a7e0cb86a66838c618eb64f07eabfbf32e1ac360a666838c2730d61b278bce80eb1164e04cc32c3d83d47a49248ec4a048829c9e907e9af19b77e93ed9d5e9396e3935c3489d9545daaf77e66d0d835,
0x27eb8f02d08ceccc4c54c312dcabd2d52a4580584588d3b2d5e3ffbe7d835b81ad1ccf8b2b5f30d470b7bebc7d1cab416f49a1ee8fa893d4b70b28f739d3dc35d63c67e33b199aa9faeaaca5f4346535119c5297db3abe8f3b4bddaaf6a75318853c3d1afc5c8c1ea545c4a9c8f2d69e01a8ed246b58f525f55f35e1c89a424ea591a9f386c1ac840e349a0a66683ad7313ac311632c3d911835d9bb5d4b076b8707ed9d5e5fcf546714aa741faff58ed48454d3f77e3d4554b5d285cdbf28ea767e1249980691979262753a6e940463b2b0ce8f07ab6ceaf9583567daaf3a9d3749fe1322e808b11c9fd58e33a3c65665e66049249048e16e83f5009022e6c7db3abe572af5253c979ac3ae63ebe4553a4a8c13a65fa0201e61a5f6ceaf1ea31863eb5d2e5fc6729a4e653eb84cd7caa92fa97d7c898225f6ceaf318d4c7a80733,
0x57b5eb709b2638b087af9655c52c924be09790410d24354e92419b0fdd6fe74cd8011e661e030985352ddebabc7f4713edd7edff1ea33703389109082a82bd33157df98ff4c209e3fb6757b577cd600c090826c342dbb989f0e631178101a43882004928b4abeabd7d1258873e7a4243f8bed3bd428f10f30ae8e547d57bf23052973a7332593d440cbbf3a196c67fac6a85936c6a8ef1fd002ae20d1e5e9f9db3f06f66046a07fbfaae0d76ceaf679814b909d079670f69342467efe6aa0998298813dee61a8038297fced9d0aaffcebeb1da99ab7b02f051ed55af3507f8778610bfd7eab883c734dfb3333533933a24c24b44a0b90bc2417e76ceafbb302e0a1421620cf7401afea5c0423e5dfd6a1702bffced9d5eb1da9ded1e6a0c257f4bedd9fe6d984af77f35067ed9d0aaf60ea1afcf8d059e4385d8d2f19292,
0xed6abd0690984e3ada8326f5d6fe8321213c4961a46947f0a41bb0720750760efa0fdb3abe456295726ca4aeb7f419090bb09e24b2550d20ff34a3f9e9290139d51c44c141e4944850aa7610e4c1e9d6e23d82561c826d8307e9eb41833c8e88e429083d7e4554558d08fcc71939072591284c21cb742d2f3d68306791d11c852087a8324cc34fe41fd3219ba1fdfb867cb38041ecb76be16979ea4206d0d7a970432ddf2783f52092285b8f5d91284c21cb742ec6979b41082412450b720f526124869217a52c92441097a4245f5060cf0a423a58f50bd36c02fb0c14cb01ba52b778b95062d55b0ad343398665665e66049249022421ed9d5efc865d2558ad0d5d424996248e60a6ba622618cd2eee62795eeeeaab0d7218cd26aac2b87ac5f4ca80e01fbb9757d37453ee9a3ca835f5265c9c86320348d2a2910f66e92608288222f887a85,
0xcaa685f4ffc59842d7ae9cc8eb5214b743d6bcc2184213346ac11f242d5ac9095607e979af1ea44829c8e8b5ed9d5ee9cccb743d18443c908a28fec24eb7f29a244d08f62c549490b6ceafc5c7c75b47dba426a458a92ace1372684243fc92c489a978fcf561235e1b219e224476242db3abd6b74e665ba1e9260c21a5879210fdd4a6a17a11ec58a92ad7b6757cd9309426685628eb24a3f83d4485aab0aa83fd09af18e2496159399819796b96e85ad7a8557f4db00dd1a6a9519b2b2132d7afc8419b6757bf2284c0aee6da570290dd39996e87a308878f468562a4a3d8758ab9773fbfca28b88a60cb30827afdcb8878831261a51fc1ea1e8d4be2d11d122bb520cd1fdfc7b12612589b2121ecd6947a88487f0ea8d28e21ff32b084653aa24c7b368312092106785211d07ab475a1325a8930b418f425e3d1be941c1e3b43d1a2f092c3fc3f82739a,
0x996178164476250d250bb256d0c0f494d20cb8d1af66105250f2701ffcd589a520049c250d35e6122703f9451386a4b24f0fe5368e8915da94968d80d924e13724c5363f89144e1a44897a451376cb547c7f98497d86c1bb923895b6ceaf328d0cb442f5f168485f335e5b06ac250da6e2348e14a05d1d890b6ce8557cb05dcdb2d63cc2bd1d7a91c8d223b9296a911a1b9ea6484ab04a0fad7ba3448d6bd7d6676244a3481c31e59ad64d794d0da94b86c0ca8ec07a381011286a931b44264dd4d09135d39913cb73976bccac21dbe5bf723c90b6ce8557ad77b336ab9975fe4a1196a91c3f4337d4e0e1561939d3991d696e85f67b6a54dfdcf0b129c7d2acaccbccc09202fc27c8acb5ed9d5eb581786fad3996a514ab17fd09fdd3991d608f5396e85c3e3fa3edb7f738948be13a14e1744505af6ceaf5acd20d724b852d5d3353242558a3436636a31,
0x153a4335cc2b5cd98daafe6595ef5ebcc221315806797c2c840f58be1766951f087a65c6903d1471e8db3abf860558a32ed09247596bd57ad713250554d093812b0e755c901c99508e9a6c10b2163fbd9af11213743e0a70e76dddd4d689034d20d724b8595ef594914a4c25cc5995661011deefe66c39db6757fadc93536bebe1654c5104488f87c53415414e14abf9110468909003203483fc8b89212697b37448a1661c21d81ce3cc240fdd3c859b4a789787093b870b53f13ebf729ed42f4db00dd22e634c9dafa54a211ea692697f9205586b9be4fe32b32f3302482492470b714a6abd0b26226dba6e50ab3743088bf64c694ab5e525aaf6d96e68c690859776c0270db3a155e3cc2bd1c6211b91c8d23238ee1792b6d299318bea1f0d73a62f1eb22442c45c558bdaacc2095b6ce8557ba73283cae885827affd65b9280f30af4746e47234885e4b369a1998,
0x12bf055e0125e8a60610e5d29443d0a897d72c66867badde660cfdb3a155ff9679fd2e765d2e640d55eb6668122f4530bfebf0a119d52aea660a175f9112b133f5ff96e5622224a0498168a6c6911e2a76ce8557ca037ee9d093e2b72142e24c10b90d53233095335fc7e98f82333436055def0a6ab9222142c8912fae73305103fa67b7fa14bbc55005ed9fa85578f30af4735c472348c2c779746a16085d1d932933a060893f3b675797d601f9316a5df992c9e6918bdb3a155eaf8e72847a25824a49bb2d563b432bcc10eb2134d75cd563163cc2bd1c6211c97c23b85d2211b8cb5735c704028ae10426774d6617607e317b856b9b555f48605334ab8ae35e6f8b32caf7ad559630b2088be13a210452522296c5ed4f4d62b30aadcb7ce2e0e0a8317a856bcdeb764c27c52e8c296e9cfd70bd7ca6410c20b055317dcb70e2aa72213a14e1a644e,
0x70a9cd561a0b32e97507187ea96e15e6f12f1a54bed1b3f62ac7ac910c22ffcb7b40cea155ee7ccba5fca1ea5b84e9aab5e0530868615c6680ca5e720e2092ca873517748a578f7023689ca6806827189bc15da54bc4bea971f53473464e61b464f3941b6806146826fdcc857350ae14680e1cd0449654732332a55bfc2f1e275a8555873815c292370e6826bb2a39943f4ab7fc7b9f6ceaf7c47d9ab0f5af3080cb431f53473464e61b435e729851a01bf6823f273ea5c92e906d0e88d76fd85033ae2100dcb7444bed9d0aaf52e60accba59f357348aa164db57ecd176ab30208cf77f39a6666aa320d0bd96becfd57b3d2fc375a161983bd9fa9766873865dfb8269136cead9b1a24bd4c11d08912fb6757a5cc0aee1e8d558e5306aa95f0b390fed0f218eb68f2ef746606a03574873ee84eb2fe754ffab10fdae6cc43db3abd0795d10b04efe5eb,
0x5098133c5dac74afc5554558d0bf64b53557ad93b5e610f88d0d63738a751e16979367a924699712c7b5735c14ed42824cae187d4d00d1ccf8d193986cd475c65c41a473ea15ce65b1925c32019a018419f3966d163d748348368a3d8ec7a7d4d1cd19399939b406e720db22ca8ee7d42ba7330f52dc610d542750fe2b34194b56667f2739cd1c15fcea9ff3f261049e156ab8baaf41e13b974a52e42e334a275b099c796a1d655c24824d21fca8eb390b418bb10926634a3fc88087c93a6c5397b1cfb6757e8475b53249a451e16834bc76a0fe2e8178ae755489e849c00bb6757cb05dac72ac3eb70dcfb6757a85659f20ce39817159e2ed5516380bc332e48c93394e18d0005db3e678aa13025aeee6db8baaf72ce29edab9deea0cf065c66ceb7ea48d7aa72857680718682e2eabdb379960678bb9b6facd4b5d0cb532725c32057d6,
0x1fad52578514ed6cde6c6052dfd5f99af2b70085ae4e7775283a7ce9f90910e21f2204ca76bc5d98c9b692abb02ecde418c7852aa8777523723901fb5e4c64db6ceed579b32a5566e67fcd3855c0b1ed9d0aaf52e60a63eb685136d76abcdc950473197fe5b3438378ccc1d65e8c9d4ab2c32d1066ae5c272735391776aa74c3204bed9e6c88319e9702d8e0f302bb9b6e2ba5a6d74638f88c9ccfd57cb743d35539c5da1ff9e2c5939666457204a720cafd47f4ea1370704338935f8e2eaaa2ac6878b0986514e1f9af29b6178ba5ae845721315614d28d2fe919225ec5db5cb28d8ca2b9b6789b964982aa714bebd707f4df10dd193a2e63507ea155e83c7dd7373c2600c7d29a4b52ac1ae614598798575f44729e81a4c8d31a0fd30808ef77f33673ed9d5fc56c07c424064e34856ecbf1750b361f96aa5c68b2666346cbae24d70d27176ceaf,
0xcd3b2c2143e158522f3a1b337237614e8de1f8c26bac1f1bcfd543f645e97387e90d11a867127054a9b47e184d18815e9d85eb50b2d4c9d4ab2a32c32f38b0ae3114ed07efd6f6530e0865c38cdc03a048c7803907c03084cc7a029db6757c9519220f09f8ba8598c9b666ebb01cdb364b8046b1bff2cca8d69999aaa579ee0d2ffae01fd555b7ad96dd8df6d78fcd7737558b1ecc64db39e5dd95b99b7b67428166a5b7d97d33c38534142438c6e4799cbac7b6757cdfc5b1a0f37c0bb9f2c9570cb6d785b96afac5f491dfceeea495847074490ed4ea9379d921c43e9ec19e6fed9d551828eeea44b39059c1fbadb6d78a6860d36cdf6feb66f36302f0cb6d79f57e62d6013273bba90470753f43e44019e8de6f2653cb399dd8f55fc541e14e5543bba941d1b91c86cc7eb54d78d7136cbd8890344bf82f428c969c5ddc816b65b6bc2d5658eeea5b3,
0x3877b350a007789b09842d9afd75fab118443dbfac80afc9ea5d8bd67baf31530c13933f55ec78b2cfb8b7562d9e970392dbe418e59261635547b895e6aaf5b6e631d090a3a564e6fcc699fb6757b5e16efe11aad5635383df58cd1c987a05794a9ec46e2221a44c86dea155edfb1b6daf0b75bbfcda4af046d55eb55c3c9b5589bbeb0fc9192366efdd9b19e199b27184b2b7efb13f8aac7084a1d971a9185d07ce5ea22419c4c84d01606fe8af2953704a1ae6c3098558aa90c26d9d5e64854cb1c2aab7efb6742abfdf67ca6612628fb1f61ce237b0ba9c1e6b03d03102bca52282371110d24cc1236a14af22cbb2ccd938f46a178acf04d9f64c24e5f6076a37933250692481fa5772f65999ad22ca6e9d69a526f6ceafd4c73a5297187f876b55f374348d2a610e76a159bb73e5299b266c666c9c611f98fc99f3b2d00668e302f44dea14b767e18467c,
0x45f72bb12917c49434c3251ba4822c10f3bd85064b44f5f8ff30824b3aa02e48daa69dbafdbfa4225077c2e250928918873954a2e5755e910bd42a8495b1e090c27848db6742abeffcb358459f58e28c56281047d7ea684a0a195e1712917ceb02e42fc9442cdb67578d657bd64b539ac2355c3e130c716389b1842de3e94b30a49448ca5530993bec764599b7897a528a68e7c4a17f7d824ad67aac4c21adf605985794a87c9ba202246d36848ef64dea8657368184d3905583a68bdd8098d2ab4b0047afc2a86ff204a685108f25ed9d5f136aebb55858e539ad23368bd8d754b982a4ae9cca8819837dde979b6354bb0135a9ca91bfb67bd9a83bc5004b75fcd7eb53088c3d58abf4b9283bf0d4c0b430213f92d50b8944189e0bc25124b0d210114858db64392e42a7b897d1d00553b1b7a4944987b963da426123ac7f97a14d3c25dd2fa05
]

private def stream7_1 : List Nat := [
0x42d077b3327e819249645e19041e82e2f090c325a8334e1784961fe1fc499c420f459aee5719234ea3c2d062782f117492c3483fc3f8d29483760e40ec27e27d13609e6d9d5f7fe59acd48cc8a2a8f7b3fc892ae30943f43020ac5a98eb30a5ce168389413c1784a24961a4202290b1b6c8725c854f72c7b6742abd55156342a735ea707011b27649710ac61064a489b03a747a54dd22eaad85610b9cfe32b32f3303a02491120cc6f2b2dc325b2bdeccfb0aa74a583f184d4284cd3a8f0b4bd07caee1fb6df8b36cda68496e9cc8b35d80e6e581ab82350816fe5bce66117b25ed9d5fa9ac74b76bfd62cc11bff95538c2136facc25131fcc229609f0a54d1f1ce94a166de566104f5fab161464a581cba52886a17169caef04b752c534a3c2fe7168484325a8532c4dec3c5574526ca2875b9595c9269d47859230c937efe9177e85e049e198174,
0xa74a1960198168d6de858f90b425e8e48e88c4290291aa5869c4492ba3623a23b0b00b46e8442aa827afe5c90611c3ccae5d294378434ac4c20091c23ac55c7f9fd43aeed84530e942d065df98fc641a588cd3914af6385a941168379aa132f6cb88fe65d04994feff28a50ef4d1ceb1b0aee530e942d116894065d1c22021fc98c190168474ed45492293a08d86f08e13536b1553985a352626e92588907c851a30070b55730e65562538fdc70de8d38a22f73a5f319069527223168a6c7089a89a0f28f78740cbb8552ca3fa7e6348d2a4e0f85368d865dbf9ad570a28fe83db3abdab8cb13bb9b6e18cc3a7326ac3d35558c238789e17149f1fd07a155c2461ecedcaf63d1f021a9b824ad57d7eff9d54e433533939833a2f524a0cf1236a952966144f347eea535e9db3abf5313c41a9f9518441ea0e5734ea3fa61683d42f88470fdb6a4250,
0x194d50a51a478b46f0eaa6ad55d168308bdc022cd025e18651b7a7f1529281248e388c5886e27b1180500e3d9d61ee1c21b81576b4ea4d62281b8d1a21945d645044a140194d6006022341c2d34c292bb8b46d9d5eb1da9aac70d938d6a79c608e1f09827ccace8c0965e168f58ac662580d39437b9d263b300cd2412492385b84fb50b5bb0a09e616ee6646957b168d9fc168f58cc2871a70ae57bd9534e94293e47e0a812808887c91411d84f84fb6eeea540331aaad8537c73e19cae70069c3f168db3abe6115d2633d7c332dd80cb00a4046610a1d0f2cd77b81080404ab836f42c650689141129138500cbb67579942aa09c5236ceaf32ea7af16814874604a3c4f28f0b1aa55416650cb00cc19744f5ff6d8422d1424352c0e5c355adbd0b1aa558358a40a468eb57e278b4509217cd259848171aa48e1aadccaaa2ac5ccd6290118261304f18407f85,
0x5c928046ca833c030fd4d93a95ec9bc1d34263e84fd9a9df587c8caaa5fbb8d0ce4cc0d20cb21d23f0b00b14e03021150df0e026e26f2710c176748f08ca554e013f55e37529929c9b09b446465d42ca049579772c7d364cf03394cc65eca87665b9dd8530a959c70ffb3a8509cc713687cb907753f652b754ecea14dd99f19f90f901bb265db3abec6d795b2dedd437f95e58a9bc23f5a65f75c9284c200c3cca33c4b56292af2e147c06713484fd9aa930a1097a4b743a44443e1a4eca1958f50092a23784f21243a13f66e172b9d7d61fc6f2122016cc97ac8c4a0c90c95370b950eabf42fb9c61ba1c81a47e71d85556d99f620f4de65d9b60280aaa04699359c858f6b65bdbb5e4af10e4f62e76ceaf2fac03f237c9725b1995c99a6e9e9b5d1ba45c4faef36ab92030255631ae5ae4d6a1aa8ca0b46bce36feddc36a1cf088f9fc73e,
0x35d6b02824beabd8f1659f27c6eac5b7e99ac6fc8c8c4a0c90c95371d941a65432a5e611b01d2d75d39c637464e8b98e18d66dbfb67d198635ccba52e11c2600ebf2d52dd2bf06166042105da54964bea2021f46e21d7ea612d7f50b281cbbf9ac8298f98f043364c8176356ae96052ed7cf7978045104ba5f65aa5b8a29c92168f55c6126fe57e0c4a21f08758295506b136aee1e5eedfb0c71563d6c9c6b53be2047071ca8c20d76ceaf58ebb01cd8466b32cc2016d2b172a32eb571aa29765ccbb6742abf42d31096a641164d54ccc7597f21c7ea08cea925805ff58e49ee1caf4dc6e885d9db3a155eb0163f1986e0c0752e60a330adbae6d90a2ef372e0a605e82764e250a559619699719810d90d068887a6e2c7aafb1f650b26d90a00b76039b65497008d626b72ab1ed9d0aaf50d6cb7b752e6bc95e58aa79deffeb982984,
0x2c275deb273c2baf1eefdb3abdf9343a98675fd782beb3d63a41824e669cab18583875ccba871fdb6fe4fdb3abcd51abf234dd2195587d657f58206aaf97f047cbbfc023d629a1fe4f4305c07b6198d750adfee6b7f3d9d94f9ba8ef23102927ec7d43f72b04afec9e265f782ac143e949ed86bb6742abe5019ec7cdf75e68467666264c62a6186642741ab202bf27b5f3213bff77b6c87d8e4d702af12d52dca81e54cadd37f50a139b68127e6f29b4bfadf40e86342997dec695def66c9a71f91919dfb6757ab55465d9a330ec3fdc95de3527e6f2bf94e3ec126f6a4ca19971aeb0b2e140d8df2d44e4da196c24e91c8243563db3a155f026aa5d63a5a999af76566866a66ea7eaef5d98d56e9dd263ac7cb35c333e45dd8509d83635d36850c0d9254a2282c7a5905804992ef0e4aa0d7b50ce59acd49f22eec284ec1b,
0x1f9c219f19c3e70ad6873c938b876760a90a8d0c4ff9958b1da5f1975d3888a2b10e87e1a55ee32ebf24107675de82358833a2f687bff732ddeb530c2a9b4d7eb04cfc8fb535d9241a41fa79a241124d750aaf15c7986212f92f3231a4454faec211276ec073611f2efeef7ac88ca6d9038e652857bdbf24105ef50b2e17b6566f24cca2aa0f13a95ef5e9873aaf92a9cb094514a50af32497097d0b92750aafbd8a43d32aa4a50af394be5c01e27fce10ca9277bd74c4cc823d341d5ef6868980477e8e7eb3552e2d4791b594c6a077e66bc7089bdfd5632708dd421eef7e472c1aeabdf99df374cbeedd0ac5074d693f44043e200ed50e92f8849dfb6742abdf9bdfbfc266a793c9f376fe0422fdb6b438470083a9fa1f4cb0d33bf78f39e7593f65b8bf24a8feafeabfeb93d8206aef93c7de0b49c35db3abf53d7ac137f73,
0xe566421effabf24e5c218a3bd2882a63fc3149a72baba989a5038408f9662b811c03396a9907bc5b41a82085fe8df53277ad97ec7b2a5fec820a52aa1c7aef4b105ecef029511cd7c7d913e23df3bbc41719917218f8d1fd988f732554a02b88c47a820aec7dc77f5aae4454c067dacb80af2953290c51dc47b0a8f54449daecdf5f9fc0a56a155e27ee7cb255893f8a50524889889f0ad7005794a6a69944b81e28ec6a1837525fe2089a013f5ea9f38840171784424d264c4fb55eaedebd7c454c1fea6d0842bca54ca25e6470ba3d23c11209fb00811d283ec4d66bb4344bbc23a507d89ab640fd9329a2616577aa8ac21a13f721dd94e90e7955a130663d665d13cfb9bf7dceeea5c79c15dc4fd42abeb6c59aa20088c26b6070486486c0b14a4b813f666a3b05898bb6742abc5794a67e65078a3b39e38449c5c3b97032086295f55f37,
0x3fe3551976ceaf7f4a22dc9aad55eb5847e4ccbfe5e7406800237786754b8b594ef2d9bdb0b0668739a4737bde995f9342192447ace586758207ea6939f5dd74a0e78600777b632ea16502e6dfbef5b84fdff3e1326c9088c20bfa5999021e856ceccfb1f6e49d14f86a779188085d05d25c816e75e8f200bbc23bdeded4b8b594ef2d903bacc479005de1198ef65858caca91bd2851139e04705d39dcc5dfcb6c683a5343003fc76d4c63b6742abdbf7dfdf59d4dc593a71b8f6be169f9479eb0c5def68a685f07f8ef5e2bca51444ca0f146fb1383602e487d1de994fe1957dccbba73b8fe0ea73ebd0c7265db3abe4d9f9343a9b2ac9cca938dd9d9bee67f0ebd8a9c6c7ded858cb11ca6d903f663bebbadeb20130a119a55283e65733890ebdea155e3915e52a65078a3b3842fe3755495f72d7c2abb25e7ae17,
0x59d5efbb7fa9f1ec9cf97763823b8c268a53f23ed40541c1711990af0a278a743f14ad6081f9a26166b650ef73070c28749eb19814ad60887a61453a6fe131feff94c1d55de6bb76025fc11bbef3ac14ef42941961601d0d1335330cb80f6ceaf778bc8c13040fe3719419af59abb901e5cbd861007a85f3d8f19f88a9830516a2950fa50536dcbfe290bd06c9d1b2e4dc33516c335b67578ca7acd5dc80f2e5ec308329b11584a506fc6536ceaff59abb95827d21a864d0d06135f91d346dc796e6aaf5c091840fe1e278305be782e8c82e4bf99637bc80f732ddeb530308584a08c13feb341255c499fe5c2f3b6757b424262ad6a7451038ab95fce65c218860869867a64060b49b91091185f060b487882910a83a6905a092cf6ce8557b1e2cb3ec10b054a0b3a0f9e6110004f99b01c951aa03d42abc571e294a4be8df5f91d39996e,
0x43eabe89e6f3f068e1aea1650316c7c3531bdc54e301ca6d9bcb0b0a555dd7b916296e182f5b042c21840fe376fe1f148608308a6c7f1b074671401ec093f20d06e17970390f4a753567e131f91f68613773d77ac82cb7402615aa82334e184878fcc128b3f8b13f24090b16a16b7d8d281060468617fe5ce5701d7aaa8344fbb7f2d4c9d57ebbd64160130a119a70ca1d24267ac662afaeb7e48067ececbf13dd6bdec30b573fa9b0feafa859404226085846401fc6eebf5b1f0be0cc71f855361a01a864d2e9d7bb1a50a223b90617f415ed868b6ce8557d0dde11d2843cc10529eb20b852e23f8ac653722c52dc308fc8fb59972c6aa65753d7d5719a19386687eccc2b8ce39d1c12e424c52b55e971324348335b2bb040be0fc86858984858b5551559bf194db3abf73393546121885885492e12f1ff2003aa162d4468ac17cd14417e17c468144d,
0x32cde99e19f1b3b6742abf32e97e472c4245a896e668bfbf53557ad999490d40bd0e0a1ec9c938bab119451a5ee188668548571bc75eb2d32c4e30e34060e40ea3595ef6ceaf31dccb73557acbd14c0c235f7b5a6a3a75c6eb510a93921e32842e862348bf4cc4ce0d218ea16feeab44ffa171d54e59990819a1d7a85ccbf21fd1f63343331c110d267c97bd42dedbf9974bf22102d42124b750ecd17f316aa666846879c110d267c863ab4c8451b98c3d58a8d07e6bcb513937c42ed99a65ba5aa150878892672660692f7ae708cbfaff0f42b35ed9ac596514d737a31df3f04d21440d4244afed0d0f9cc68c1aace18ab15ef32fc8ac0ffc7f1aed9d0aaff3d9f8dd08a2e9332842e802159fda40bd14c1571a4a15282d73493721f2d64cc0a10ce0fb2315ef50bb909a884b77acbd14c11f57ccbf22ae40318ed9d5f1bd1d211505571260b32819a19e19c,
0x73ed9d0aafccba5f91cb2b6cfb7cd56486686aaf5b65998bd222a61af7febec243353257fd090df68640690ea91391b1ffa6c5915888920588988d08c26f93908f887a2bb253676ceaf1a98d7e279bdb2648c10294e715c3d14540d51a0d755f0f562a341fc0d1af0a143d17a42a10f112267250536295aaf15e52a519d691d05b859133850b50aafccba5cb25b99a1aabd6ccc5e8e753064ed7bfd58b5f6126bdfc7ea946a0eb6c8af3d099d330348d9d85c2a1123675d30ea996996271871b86031d7a853167e75ee65b9aabd65e8e75307fb658228ea3785421e8aad42105fdd59a1689999ff3aa31d57ce65c21885f9338590808690e0a6581715d42e65f91cb16a29090935f668bfb331d51c13fe9319a97215e18a162a8d9d57bad69908a376cc3d58a8d07e6bcb513937c326d9cb743d17a42a10f1122670b21010d21c126102dd7a8573fae5bb66b192a,
0x17788a9835ddf25b9d6bc92482b90f4699bc1d7ab4d1ba1145d26ab92e4b380015ad142a2980cc10f35e2a6f5b321ed9d0aaf940afc4f37b2332b4cccb4c7ccb138c6686b0d737ceffc71cd41c7dc648c1c9779f66a207e87f159a622ac10feff50bdfc0d5074b73343557af5eccd1154a8fe7f90d58332c10285dfedfe966a0eb21ef9e0b9dfefdc4d22800b92aeba44204dddfe8aefa157d42ca056c6ac7d4cc29443f3c17706fe6b91287ab16e65bbd65e8a60ffabe65f920195706bac104ad5eafb37b230a56a155e4367d822809089cf2dcd55eb2f4530308d7c2a3fc87852a8e85490815719a2fe3f6663aa3887fd263352e03390c49a09842bc43d57ce65c21885fa670590808691308d20b71c388152db3abd93245588c587e4486b5956099c35060a9c8b20d253698502c0ba0814ad42ecfcb2541d8458f19f52e37c53ab129914543eb62b308,
0xaa5d91aeaaa0ca3eedf8ace91ec1f2695dfe9144adad002973bc3050246a5eca64c9ddf90e8d1cf92e9f2ee5088df36793a8557cb76bfd71153038c620548798579921a446c22420216447ac8d2fb33a13acbfd2cd40a98a420307207607513e1cfb9211c46fe6bf5ad419b4b766673e392adc9ad0ad83bbb532d164ea16501ff92284c7c6b84616274f964ab72e760d0910707e69a0a71cc9d42cb71c63102a43cc2bcc90d222723678c8090816b8d22c5b2490a834843c44933871ec6e2a51bc2a9a6514274f97726f8c1ece3742441c8fe91a05d020a16a165b8508550798571889921a446c44e202f1ad20a16abdc6a4921506908913385535848cdb33e35a43ee142792752058a942a10f45450b50a3cc2b8cd0a96dde375a2706924348d20d32f90a16915b537035ebf9976ceaff3c1713e19847e5fcd68f32ace10cbff1aae1a30cc16648b442b,
0xb048441d8d750aab0095828dd08b734752d8d55eb53aefe729342038866866612ef7f2e1dfebf23a68db32fb4c912d8c24fd4334d904e9af3a8fcd61560a2b2f571ad7fdb582cc8d75d56716aa2e93972efdf91c99cb332fb4b9d2d913212172859ea35d57ac16e62908708492fa678673bfdb3a155f281d77ac82c021976142363e55c3d91052bbf2df86fac4dce65a9452ac4e97647c3c4a6b537cc9e1a501fc750bcbf1478d5f91f69d2fd1e3a851af2c27e5dc9f921876ceeeb80759e43e57cd22e53d835d7e81abee35d440444204ecef6d60a72073f240a3b8d76ceaf5d4a2d85bbf9d253ee4d5f58d4128fecb1e69c3f612ccacdfa11192f1f25e8eff7b243eced9d5e531a9be68c9ff3aa04ea3fb2fd088c2f88882e83e5136f05e4eced193fea73b28dc9c8fd84bb3afc8fb4ca90f6ceaf58e2d673a7e6fc7f13,
0x6859b372cdcab11d477670288c8df399d05c90e343a2b8c54f425725a64791eb6a2a8e34f9c284e012e071e877978508d570f1a96b3564e7fa9a685f928d85d84af77e28fa89be23f64e845dbf36cc9caf0b63102b8c522839c8886bba1164a6d560a2a4ab73e515b3c2c176d850b6078becf273724067cc1533f3e74e51bb46f1a484a84b43a3f9b9b444cbf327f5be459985237963b3376a6f6ceaf357d62ccc282a8dfc5d6098422700ed68284f0d2e071c6f1a484a84859346686786710e2658690e3d579110fe67237869132050b50aaf9bee6d68b05db2d81f272fc6aaf5b3330a3364e845d9ba2ca4a06205718a45073be502e444984f0da1d4b04b620073ecb5095f75822db5e01fd31bc81143d3d0910836735db3abeb66d835d4fd225582b2beefb0ffcb64d4eabd6648f5d775141aebed3f209750b280ff1ab1f3220a50947ea75eb96e198726,
0x2cb0982fdb6757dfc230187d285cdf62ca1dee75384c42441c55463f43a1db3abc6a7adfdaf3237e416e17630801879aaf68c20d54fb8d02aa1ebad36ba726e9ba69b8dd22e2ddac11918bb1842c200c3ded1841f7554afe3716ec8f6ceafcdfacd5176db3abdbf3208a4f598400c3ded14d9ff7f8d92fd0bc0b71aca68a32ee7f388324498b76abcd796a2820b4ce3821fc16ed42dcd70160a1e610af59b34e4684537c3a3f80ae3c4c9a3a647acb58ece5c8de85746851591e877b9422554b9dcf6ceaf08c061ec20fb191d6d4aa9b7e412cb53da3a8fdb01560d5152ccb9642d73a262e82f07a9ebb6742abeb78ddc50883b6fcd55548a46aa1645367b41b27fd7e8ea87f1999e319a29bd428ffbf49ce4e210819999a05934b57de6b3f8dfbda42632732a2124e3685f928d85d9c99fb1562262a4d543d191ea15b542284a03b557af27614666,
0xaa8f68fbde750aafe39ad21652830851456e11ddbbe5c27233384bbaa12d16bd8f2f8bbed9d5e340344aa8641af9ccb54b85d8d06cfe0d031ea68341aa6c3405aaaa31f399703fc9d1441ad68890068b6ceaf9fc3bb7e815976142f81a096a31abb9c98c0d06a3c5494fa27283397cc9701a0d42fbe030fa505927c5387b435bfefb82cd68d79e20b538420263e0e910912229867b6ce8557f1c23adc061f4a04f86aa9c3ec3da35551a3fefbaaa1d91d54e67210819a06236ce8557dfeb708c9f0061f4a02ec6aa9c3ec0fc4f00e8411bd2d42a9138284438309ba117e08f23038c21fc2ea2e02e14de6bcd71888e03482e3759c37289c8dfacbe32f14ce9c884449a1d18835a2d55518ff2ad130777188d42e9cefefac8466bc95b2e3741ca0be731ef942e5330884448311a85dc877655549fc63d4d0be00f6aaf5b3318d33623d9b94f8ee309b0fa50536,
0x22c80f137b09c813c33e6781fce51c434049a38c5df5cb2a11562e7b7717618496e6aa3d5f77fcb51beb6278b091b8b25df6ceafd4c549ae278b083f6fc591560f5d6d40e840f9c438334284f0d2e033932d33c2c0d7db3a155fb90eecb73bcc266a6ab0838076bcf93270fd953c4a98a22957ce71a1c62221724c81a419643c7944fe54c15bbeabc5794a9ec4be4b8160f1df13d6ef85e5846aba506167d8a34d0bf20b71f70bb01c65060957b6742abef26a8bb35530a0ca37e5ae85ff3b23aa9cb3321033468761321f2d4a742a43f8a413c22203b1ee9da1ddc87765b9c260ca20e4257aef3b79d08c20bb0c41a2647e33ee9bd08067aee6905b532b92bf0d037ee99020ba8c21074f106b46bd1391b44042e888577d57b752aa4e65c2ecfec2ca74f106b694d69e49d687f2829a0341a341775d4bbee8743afc87f02dc2ec7dc07899845e61ea702783043f,
0x5c5e0f63e533cbcc28c3208943fd21c19a64a64831b045160fcb5616e18ff6ce855798c0ec992262c814841c741e3b8aa0a102fdf6b96ac2dc331e9eaa7579d42ca05e6cab054a007adb5e16a999061acdec8d43b375331a63799b18f8e307eeaea0afc9533f3557ad9e27219f05386ba356b425c14b75589d232e3fe26d5f92af2ecfb2ed5eb5521f099e9ec2121aec8533356fb08388d56091f43adf6c96698de55870083a92a7cea122121aed9d5f099a9b275e66f7d8a1cfe1609af2b60783cb571e2fc832f5c3f2e0c28cfccf1b39ca376bcede7434a1db5826bcad81dad24f2d4bf3c7d6aacc293992a8296ee3c4d9dfb2ed43e132cbb53d828179d42ac7672e080080ccf0ca8cfd4ab3e1bb68750bb90eef2328748aa8ab105f5be69532e1982a06546087e083c0e77518adc992ed2f20cb5e75840d11eb1f62eefc8fb42dd2d50992dc2ec2a4d5573,
0x7e2ec6ab55488a53ec53352850ec7d9933655891c6b48ea13c03d420af3d8444991338348abd428a942e2c999a44cd9849fa332b9832923ad6833507c8aab2ac2aa45c7c8e0a47732e58d68c98335af915ce7b089c0e0ce1114562e41c40f824f8f91d6bae9b603a5f118f38d238ca8ca8ff6ceaf1a8bb1aad543fbccdefb1439fc2c11a4171bd234076bcb97d2639c88b21aede66a7ba505826bcbcebeeff9d51ef5f3390530cd0ff42053a05c1502a6bb7958203a1002cd31bc8147191bc167313864c42542579d428ca3fefb9d516acccf96682984201549c82e5c8ec902a4332f79db3a155f281099a98fc52a6f7d8a66a1cfe16098f9af00f06d0796ae3ce08c29179d0318f44591c43330ff45794a18a9ec142388786738bc02f33c63d1521fac152876c0ed795b6b96b0571e3ba050ff50b281791948299731f3f45332220fd4d184b87394468a8616,
0x2ba2b8e7e86ef99d818a03f61b9c88ae970614668646a7b806cd0a957a8563c5967c9f1ba80792ab60a52e77a0c8d65b85d9aa94c0d78568687acd841f93335fddddf3997f68c68e3ea3f46686fd998eb16750b280e9bb8462ec6a197f390cbd2b6ff0498d3331f5df686893307da344cbc1e67577d08e22ef35ec3d842bf35bbeff7775f3fbdff33251259aae1d63fcfe1b9c82f497052066863f82b090bcb3d05acd03bc6b3d96a84ca4615255ca0ce466a5c867218a67a658579d750b5ba9b646ff63cbd2efa6bf3c171af4d6ffbee7b0dce41d93344e5080d7b48deb7b496a15271a8a435d0cd432f77a6ede6bdad8b130b5df4cc32e6743f4eb330c104455b53235eee64a9d322c78e211dfddfcb888af9328af3e5cd66899196e231aec3d60a942b723b6742abe5025355d0dde11c3c06ef851a895f921335364e,
0x5886d1e8486b468c634796e47d47824fd6e0f81f7907de2042607dc5002522541fa3d61aed9d0aaf55aa730b2ac6beb7adee64ab53cbcfee980b58cd7e80c3d5613debc14cb967baff5a9d1ac31f1c91bcdffdd1416f9f8128a558700d59932cd7187f9bfa637628bacf5b59ec7ce15f9fd21c14281d3cd7eab1215373b0fdeb5c549bfaf58aa06bd7fe39e6bf8dc3b05589b80f4f54208dee3ea1556aa5b30ed62c214a064dcb8396d9e10190219fa3799f0ddb2746777d56154372abdb3a155f281c7adc27efb7dd9166071a119d99899318a98619e99409d09c98f990299956fc8c8d2c8628d359d42aaddeb27f60367e67c278276819c64bb2a3e6e327ae7d57a56057125a180f6ceaf3166a897064613d3ce416f96e9a79275b5bc2dac2e5df20ac09e19fa72b2750b280daca6cc83e840c4e505cbb2a31f52b4cc4ed394a767e6b6,
0xdf57c2c14532e1a2a791b011260394f18f30948a759d85652ee4a791b011e0c770f40a74f00f7872894ab508ea16d52ae59cd8ac225452546bd37558cde80c3de09543f61dc9e35d19ddf09a3efe35dbf9e5335447ed9d0aaf35e33659a196fcf61654ebba00cdc9519236af00f509f5a83c8d76d554c47f9e0b91fb67578d6ef372546485450b0c14720f00f1cb10da3c0edaa121ad1a318d7fe796e47d4a1ae120456df79841f204358fd2802811ca4c03987788fd80e3347c63ca7dc26035ea15859562b65bdcc957955f33667860dc18c367c17a67e680760718d38d77d635e5dfcd66bca6129faf6ce8557bbe139a853d6f76b392a32460a70058ca6da9962122e01e4d7ac2c515b7d7a9f46aa60c1433bbe1392a28688dda275e35d94c0eda8d4aa8061f9235db3abc6777c26a9850dafbb92a3242a239070085878e,
0xd67cfe95b9226416b18cfed7effd159fb55858e125aab68f1526b9851159fd60a55839003dd9514b806de3866b648555bbbdb3abc061eab0510c2cac55bafce10566488f3f915fe9905ac643f50b5bfbeb32d5e78a92d338d0cd1c6339a37069fc7687fea4e728482bd479fd320b58c47ed9d5f7f83887ad4c54a4d1c6866867265a6791f0b8af1869953f88fd57a103e73804cb2680b023f5b503f1fd7beb4794dfcd7b6fe794d12a60c151f92542b29d84629f3c1714ee6cd78061e35c96b4839ac42531eff84c29a8deb2cde877a2c4c1f6cc1f424
]

private def stream7 : List Nat :=
  (List.flatten [stream7_0, stream7_1]).map (decodeChunk 11 256)

private def exportData7 : List (Nat × Nat × Nat) := [
(1342,0xc4004c20000,0x40),
(1345,0x180317021a0000030,0xf),
(1340,0x6028200a0000,0x1),
(1341,0x8010e000090a048a,0x416),
(634,0xc210000002120000,0x1),
(858,0xc40000004c2,0x40),
(214,0x4029402900204029,0x1f),
(291,0x201a010a0000,0x4),
(496,0x80000fb4100001009,0x10e7),
(1052,0x1010c000001000009,0x47),
(184,0x20808010000000000000,0xc),
(752,0x1000c000c00040009,0x87),
(238,0x10000000e00060009,0x8f),
(218,0x10000ff4120120000,0x1e2),
(43,0x800018000e000001,0x11),
(249,0xa0d000000ef,0xc00),
(258,0xa11000000fb,0x600),
(123,0x401000009080000,0x18),
(349,0x180317021a0000030,0xf),
(344,0x201306109080000,0x200),
(345,0x80000000000000000119206f08080000,0x3000),
(346,0x9201fc0100020609,0xc93),
(350,0x80000000000000008411900108080000,0x280),
(354,0x18204202aa200002f,0x80ff),
(326,0x600700109480000,0x300),
(357,0x80000000000000001411400108080000,0x1c0),
(54,0x8410300400000000,0x1c),
(198,0x8411380909080601,0x3181),
(241,0x4c000008408,0x5),
(254,0x210051000000000070,0x87),
(305,0x1520124660006000,0xe00),
(327,0x20000000520000000000000072,0x8f),
(267,0x8100920008289200,0x200),
(300,0x4240000069080000,0x60),
(271,0x18000009280212,0x0),
(266,0x41204120412000000,0x3),
(226,0x20000000000000000000520072,0x8f),
(154,0x600aa0080000,0x4),
(239,0x1c1199602aa089200,0x100d0),
(29,0x2402300a00000000,0x20),
(36,0x408,0x3),
(40,0x10000090809000009,0x8f),
(41,0x1002020202021200000,0x87),
(47,0x212021082028000000,0x3),
(53,0x12231082828000070,0x81f),
(72,0x80018031000000000030,0x3),
(234,0x210085800000000,0x20),
(244,0x140000049cc00000088,0x3),
(261,0x101000006020000,0x18),
(298,0x1831029690a0c070b,0x242607),
(328,0x8710c92013064320,0x28001),
(334,0x12000002520000024000000000,0x3),
(287,0x202801180000,0x6),
(262,0x300e848000e0400,0xf80),
(26,0x181216d09080c0009,0x14113),
(55,0x200180b1421030009010,0x4a11),
(156,0x221086908000060,0x407),
(173,0x701620100000000,0xe2),
(79,0x8200882000000108,0x21),
(104,0x300082800000140,0x40),
(167,0x8011200b2010800b,0x37),
(188,0x10000201a2010000b,0x21f),
(230,0x8000070082000000070,0x7),
(236,0x8071082108008060,0xb),
(294,0x32000000b405340,0x300),
(295,0x10008080808000009,0x47),
(17,0x800008000e0e0000,0x20),
(19,0x8000000000000000000000806000600,0x30),
(83,0x14000000510000000000000045,0x47),
(194,0x844004c20000,0x40),
(178,0x2400700000007000,0x40),
(200,0xb0000000114000000000,0x30),
(126,0x23008210,0x28),
(157,0x510009005100,0x10),
(290,0x100000000000000001363108292c800088,0x4a973),
(292,0x10000008080818080000,0x47),
(96,0x240000000e8c8640,0x261),
(221,0x1001b041000000000000,0x0),
(212,0x800122291b2008003120,0x12891),
(163,0x408000006000640,0x20),
(203,0x5102420,0x18),
(116,0x440490040000,0x30),
(179,0x202420240030,0x1),
(105,0x1000000000000000000189280c02040b,0x2a47),
(48,0x8000889280c020402,0x291),
(37,0x8002001200108002000,0x42),
(141,0x841000010c100000000,0x40),
(24,0x2480ac,0x0),
(67,0x9100990018008100,0xf),
(68,0x8200242000008524,0x101),
(69,0x4118000060080000,0x2),
(74,0x188008820000,0x1e),
(88,0x10000f0f100000000,0x0),
(81,0x10000f031a0000000,0x3),
(89,0x1012802120800003b,0x103f),
(110,0x111080000480c0109,0x623),
(151,0x18210420256100000000,0x818),
(158,0x11140f0b180805000,0xf),
(155,0x8308f2b19a0c831b,0x100140f),
(165,0x10000d0b1c0000090,0xf),
(71,0x8404050000000000,0xf),
(191,0xc000424600011445120,0x401),
(153,0x180106bc100002040,0xe3),
(82,0x5a000e02860a,0x513),
(183,0x10108000009000009,0x4f),
(33,0x8010000408148800000,0x87),
(161,0x44000000900400000000,0x18),
(189,0x10010000b04100000000,0x0),
(201,0x1200000046004600,0x80),
(204,0x8080038000000000030,0x3),
(76,0x80000000000000000015041504ee00fa,0x1d403f),
(91,0x4800a7280000400c0130,0x4a23),
(87,0x20000000000000080000000000000009,0xf),
(164,0x10000000000000000008000006000600,0x30),
(51,0x10000010c0100000d,0x8f),
(84,0x10000000a4000000b4,0x8f),
(103,0x78084a080000,0x64),
(168,0x10038000008000039,0x11f),
(169,0x12128000008840039,0xc4f),
(95,0x10010000304120400000,0x3),
(38,0x10748710129001108,0x4039),
(118,0x110300106820400,0x300),
(160,0x2800a1200000a0840030,0x933),
(172,0x801007800a1000000f8,0x1f),
(186,0x8020000000004002,0x3),
(190,0x8020b00030000088,0x83),
(31,0x10118202a0800002b,0x101f),
(135,0x18131702122008230,0x4023),
(70,0x1b124202a3a84003f,0x500e3f),
(101,0x1030000004a00000,0x28),
(12,0x9100140000000188,0xb),
(1,0x8000000004000000,0x0),
(4,0x8120000047009300,0x1c0),
(14,0x812031010f06d389,0x4b007),
(20,0x10000000000000000081203a295b0ed329,0x4182007),
(22,0x9108000027848200,0x5c0),
(23,0x2000a1200000a8840030,0xa73),
(25,0x200000006a2b0000002b,0x30f),
(21,0xc1207b295f9ca73b,0x8387001f),
(27,0x4808000e0000,0x30),
(30,0x8120000047000388,0x1c3),
(13,0x81202100d7048724,0xaa03),
(42,0x81200100d7048720,0x3501),
(39,0x81200000778c0388,0x2a03),
(5,0x8020600843840382,0x1001),
(32,0xd0000000000000030043d24002,0x603),
(0,0x812049090f0e070b,0x59807),
(3,0x10000000000000000091286b092b84d329,0x5073007),
(8,0x24c600800000000,0x68),
(10,0x81206909fb0c07a9,0xc680f),
(9,0x83206101d38c0388,0x2401),
(2,0x83a06d09fb8c85ed,0x28a3401f)
]
private def exports7 : List (Nat × (Nat × Nat)) :=
  exportData7.map fun (i, bits, signs) => (i, decodeClause 133 bits signs)

private def stream8_0 : List Nat := [
0xb40dbf98da653d4de830dd9f99fca865faf633833a2141dd66cd46d95b3cb9e2cf6cbb33b149bda07be9ea832781f99631d0fe878cb40b0cb3d5a9e6d19d52ba2d077732965dab345ac1645f46d4c90f312a4ab770e5458ab45d040a68a7453568db66d93afb40b2c75014ae8ba0c9e041d1563329021681a6146080366db6757f31a7aa0c9e07de58bf93352d01e31b62c322e56cf2e78c152bc5f46d4c94ddc9a08aee1c8c1079a55a2eae2ad1743229a29d14d5976c3e462f99d29eb6071bb46b1e65ae033958a2bf6667b9bc47275e07b705973a98059b5157036fe63698b81375c0d25b6f6ecb65ec0e366ed432ffc6ce8851234f592f994195b3607de73c6e05ec8063cae02e06da636e2bad336071bb4eb4c360a0a7cc7e091366b4cd376a197ece829c8e4d5cc12d3b6d32d3ac3c3da948b3a5a84af699b039be366086cd651578bda546437b52,
0x6be23138a6141007be67084e2d25a8ce14c354c03b589f229869f32f71e4f91338bbfa02d618f6861058f984a90ada347162e0828b154a81908720791299ee0cd2a7a07a1c14c13e590a61b3252bc6d43919a29d14d15015320d1506c6345f423321256c98f20aa94d68db0f91018be88b392bf5451eecc03b45695a986b40dbf98d3d2e03f93ef58c50437040321a22e1dd9a8f1a6b1fe8f73cd2bafc44e55ecbb563e57fa9ac8be5d466a67041d6e6ee4d04d631b038dd0744b3e670a104a81ab4563fe319703514962fbc8b88a5b039be3765141d1972e8963568ac4527fd362296c0e36b30cd0b81c9acc96dbdbb2cdb99a8e3804bf31a0c8bc6f2f72cf6cb96799d8a4dec629ea831d2260ad01d5d592b83a46a41acf6071b7f23606e08065ee59c3cc0acd5a06c0e37efb36c9d781edc1680de0eaeac95d1683bb8be994a8ab1ab3085eb18b18d59a7e83a489cb30b48,
0x22f0b5b50d8967ccb2e434ade659aacbb6071bb48d0c4b3e63f91ab49d22e34766614297ad336839d211716300d410dc1691ba18967cca92a863dcb2ed87c880b3a2d032e57ccd3d0d173225ac536071b5994f26540dbdb9c133531ecb25809c718a292575f9de2eea99ca81b47a4a836b51bd2633a0e452d530452a14872ccd4ebe6eb1856805410e14845a84e2f8a837df43d51cd745f5f2f07966a586888fd1512667b814f8cc165785908690587d95550ada30aa4091c4580e103c8c8454054c304a70541b7f31a42870a7a09ae045f45cb566aadc396c0e36bd5c7dfcc61c14c1812b6cd5173b9b4709ab3fdf414c36e75f9e5680db3261c364405682bf6045a6e0d6f5e690a61b65ca7599d8a7cdd6d014c1701f99fca60914a821b820191719ca2e79817fa5d0452df2bfd22945f1e4b5452df7a982986bab25745a0f16ff33853ad81c6ea3,
0x13a35124b6db2ff265402655b038dc33666d78c2b588760187b394455fb5e7b66e0ec0f87ab5a19d3f867510f5b038dbbd2132144742d00868717c7935cadaa963cab16b5ad9bf974187aa7f0cd3ad6a28a577e28c097a1b08ec4dc13a87ad81cdf1b35c3b068e692b38a250e04a3023b06c04e9372d6b6376695b82ac2ac348f89f4288289bc997814ebe67b58d81c6c061f11672d7b3707685084d415438be10d6d1ae1ec5913d943d6c0e37a17cc35ca8668e87a876e3b159ba1db6fe63628704dbb54b56b4c7488708bc463352d070eb792b0c888522bf19a25aa6c0e3741da18967cc35693a43468eccc2852f5ab6c0e36d5d236285e8b40b48030fccd3dd35e0ba941512cdc0b9900cfc51d8f59fba4823e0b26d62c49786e9e3b54db52b5091b142f4b14d4492db671d6a5b6990e16a1a18967cc7f2a0493a43468eccc2852f5a86d073a445e2319ab875b,
0x722372d072250e1ee1f273c81196996062062953173b3f095e2dfe833381aedb402f058ad7d450cc16cdcba14395ca9aa699c9d69c3d31f882934d04442435c32c3403b43bc8045385910f4fe0a30a202bc341ac9cf74f525829028e0af43d6d9c1505aa71f6c10f5628eaeac95bba5af20d9aa1411aab7074541b4f77ab5ed87ab5e87ad4492db6cd46e14f7497e8516c1b039be370cd99b5e30a011d5d592b77441dae4515072351b066416764b18b15c3aac7fdda141103273f517d43630a6a6f01cc8553ead7b5f334350c959ed2c621433524e86b157664118c53669c7aacb36857253a2d736071b804b5ad7c44c12238a4d81dda0134c22a329b5ad7ccd0d4343b429335414649ee22671009009b039be366552399c3d35dd6309d592b7744181f258ce511300d7d1665332213b2e1d91214110327438bea6a8553a18c07313e93e04ea1eb69998a931b24e04e84e616e,
0xa5492892c29092db1ac830550831b1fc3e45444596020212ba3110403dc3e459097e98cec620628a3998a0e8bc743351a71e4f634089c70111058f715e16447f15125e640ce054883f7cbd18a16868c2a44c904c80a442dc341b031f22fe5acc5347b92f8ac09ae91660f93ab0548b3f115216840948a42329211325fac9cf554a1686a042051580f96a7ca890710008107bb5431b451eebea28c7142341b0f0135623af18ad2f0314d78c46c0e36b95a487091c9098c471ea617f2f0604adb351de2f41d241c2b9d8be188bf96ab815b8bb350c468c41de2e864b81c1adba9cd1a320c6235fe9822b65abaa570a132883188d81cdf1b319dc9554266743dc7cd745e5e0f2cd45443f47b1a01ae7566e4cf5e3305c44bc10d2060b13f5546c02ac2b68c59069c518e04561662e6577e2afe8ee21c5cec892e5a18ce0cd28f94423f9fea078a9a4592119089516e,
0x61c524d10c544ae838c04aeb7148b76e5bb6e538e0ad49063525b8fccc7e2b7184cd5f3b5e39a9a8fc6c0e6f8da910fc2f720c3a6a1ad78d82849aa1b81a987e347e19a8f683197a4d8ba158a3c64329aaf7d4d59b20c69a746c20c4d520c6c0e36a1c340e9a86b5e93e3607fa916b351ed2f50ed81c6efe63475a43e09174f56d58d39fc925b78fccc7e2d799a92f496d0c6c1a70fc6b4345c20c3e64cc42645f54d45b1824987bcf1925b60737c6d9b1688d399aa33d59c6e1cfb23521434315045f54d54c45b1821b47bdd21063443a169a3512ba97be66865ca1492fd34e9c6e1cb925fb2d47b9acaf154cd421afcef0fc8603f1a839acb95af55570cd386836071b3d25982991c5cd56f6eb3821a08e08705a491c9099471a864127872133086471c834cbad0753b1ed9c095199b65ca3f059058c414b3c97a0c48816020247815124b41928a2e75939ea1b6,
0x20e5e936042d3b1e88ebccb29a25021522661e418d8e81f83ca220fc6f2e85a878b42d7b461522648c4824dc16e4d8da7025510a819061a390635a0b8686da3f0a4942c87d4bca1b3c2320c6c7402cf286c3f1b038da0c0fc33c14d2e33f34037f8fbf98d1ecba908f82472457d5368b48344748870e0a2237f5bf7f31b50a42916fe95c666cd4dfadb7f5d36bd63c7b57e2b8d66a3db7df33430a509917057165d0a0eadfd81cdf1bf7b3eb30cd918565060d1991e3eb6ad7285aa7162571b378a27bd489bf3f5421235b540dc368e438692b3b7f6071b68667e908f1a44566d0b3c33144d81a917bdae60d2316d40cd1c288df41a575fc5a0dfda70338cdf1dbeb3cba41d9e58c90a23a06e0730753869b0dfd95e9c1730ce0ae12b144adae18a26cdf67cdacf52134950b2c4171d12f054c52c57152cd04a48571a571c35248005101cc2b8d9ee1b0,
0x9d0625b45149968592541b038dae7abc38d89c6b1e5b246859e88a4f275e78c6b56453dc3609d12890aae7576172ea6e876483d0c512e76071b6625de2b83cdcd9a9955ca3d8772bd142e766f8d95004572dfbdbaeaa704870624cf0830cf863476803e038043674b4e6ae84dfdaa843aeaf0d3635331295d0716932c71cf88631a189cec62a820c738e625b38c7b254c810a0a3918b6a429da6c6a1d5af45344d0eb6ce25716a0d38f6f99a138034a852a3b473ea559286e7560875b37b3c14b3e20c34034170d06362bad4a76871a8316bd14d13418d66a3da0c3e668629214aa72a3a662e7564831a870288830831a8313b418d9bd9f5e243a05e653341d420871236735a69268e438d1f8a0e6b0914184d810b4e2f19c2c7a1f1132cd7a0c6c0e6f8dc5b1ae26c20d0f1ad1aca859d62c213acd936366f33843ee3b5a2c13593ad0b26c6fbd06257,
0x11a433bb3581f4d81c6cdbac787d0cfb334f8784348963605ca6e0ad2ebc0330b1ba5070ab1d88f9fb8fa6b352d03714899f6c0e366dd6bc8d88a8b64b4078d0e123936ac67c608b2d1191a4fe4fbc33e1ddc543931ac75e940dd06e2b72a51878728559547d0b00b38b310007d36420a687d87d0fa87d35431440a68a6b6071b2a0e4ddda9e8ae2d59561989fca719728a834a80bfa195c5af52634e4456e596acd1cb13582a0d81c6cdda6f6b05407b9ab7233556e6669eec913cc2cb942acae9488fd498394541b038ddaf2d01e3488aed59fc8671a4b95772b9ac51434ca8378f5cbbb15c2ac227332a09bae76365fd0d1b0ae360737c6dcf956198a327be1c6c4e3666ef497a132e519045b4644981821e37bca834a5728925abf5260ad73b038de665713766a3d95050e575c92b3fcb959b7cc59e88a4f275e78c7506b55b5d5374312d1c2a4a123d288370b9dac8,
0x1c11243339d2548f0ad05033a6d7a82a568cbc75781f4d5cdfcc47d0a818f25a26931d98e728999aa469f3f8d34d1cafa5e5cec0ce0b2e054182a029776a086e07fd1748865c2191fdd262d01981169f5a8076a887e3a0a60ae43d083475c4c41d42a0d7cc89e418d686f5d004897a5262d000915d34faca344a0ad7b7056a2d33543ff0e14c085c8541b8cca836071b2a01f4e4ddd8e090610ea1f2203498b41414efccd3db82bc1751f9225a3b1729ecbf7ebb0b24523e0b10fa6da65ab20c45dfcb8669c831acc4ab06dc6edc341887c89902d050575eb4b336bd5acdc0ec80704bf247641c1d021d6da65ab44643820c6c0e36523e8704830e969ad048e48aed58d11fc9deb948c9d71f4d81c6ce0ac79060cfb334f4348963605ca6e0ad2ebc0350748b3a17a3be1e6895e1af8ec578fdc0f19c660831b6bd450b40efc9344418d3769bdac0fa3a5a6b4078d222bb56,
0xad55717cd9bd3606a86a9051282f82cc8f85343840fc0e28920d1162f9a6e835462caac3a08f895c4783d9a9b09042f82cc8f8534385fbc0e3fb0d52882891650d5690d1051163d87f483502c3544c0a9c355a3d83d4aa03d9a4795729a86429ad15c47c23605e190a693636071b5b2a501d643ad81c6d7287549929a84b6540b946dcd60f99a1a0668e4d89501f43769bc5b19056d2343a93ba3ab1d91ee1ed3b42135705107be1fe3d614741893ce152509445401b81f4d9bd3600a6e8eb0eb4bcd70afa6269e3a076032cf71114ff2595270e626c6c0e374986ec3e9378b6320ada4687527743dc3da03fdfc739e312d1c2a4a06f8938de02849749580aa6c6e66d7a650ca8d1b228747041924d0121d6dfcc47d10e8bd2931682532d95053ed7a928dda9e9d5b86b687d363722540660eece969f5456e588c8750d1c83358a4a49a1d6c6cae11b0dba2619a02330d94d43404541b03,
0x183ab9303fc39c1204f812b1550476148f8c8853c30521ffd520b01876b17cd8db9331f0e50f32542523220af0ae0c23d713532a32813f10d6ac37262f8ff1774590d5a71bb0a7572607382409f025620847c888228a58be6c6d8f87287992a19108d8983636e4cc7c3943cc9509482b82bdb5bd713532a32813f10d6c6d9c2349c9a6ec7c6083943d1574a84a464486415c148162174154dd22505f1508a8ad53f417cd099fcd419c26e354355b17b4a1bc7b366f8dd7348b434d62cb4693041e377f278ced21c998f87287887a12919105205885d055894a2c5f1508a896b22d0586ab4b08b19499008a885f36071ba22668382e3dd28267fbf98f270e043b026acef17a0e896e174e356d5eb352c301c5f3afab728a267644cb386af6071b5ca9fe7cc7e0e17f9ab0be6eae23283bd293420d5ec6f5736541cfbc6d91a43367074c7269b8f121d0be52227d0e86af45f07b27f1deff56e,
0xebc317f28de5706c033558e3bfec79668da9ff152d81c6f257a8e0b8f668870cb8147ee947fa469fc21d813938bbfc66cd4b0ce98071e21d09525b247a47c2282e4ac478900950add51aab0aa0a94dd3385f26c8ae8a2144854b5c4820840aa8fc14e0ac85f36071bd58be22966737889780ac7086a972a5a9f32e73fcdc04c13a843499fbdd6cd94eb57b038d9b31ab3fc9835d210d201886b6071b986260f7d9b41429d45f3af0c475071a85361b04d774ecb05cfe843531c7b1ee9f025448447eafe2bc97c64415e56a1c205c4f0a7a76870b498387a57553a260d81c6e8397287b23a1072bb351e31a72567b1ee1996415e10d1f54f812a1021613903222412086d60b89e15228f1306c6d9c98f87a0729bb92985521ad81c6efe622f8354b94f98fc1418b802f9a8395e8986ab6071be1b48a0e5ca8708bc463ef4aefc44396acd46d83543303acd5140be0ae79886ad38dd853,
0x1c908007f9068fc8a89050658670a927b95194f87506736ba89315194f8750a9347b1c716284c69b32b2431249014618449c29edb580167249b153329ad9bd680bd07b0069e99c95fa225312c933dd7b3a9e00dedc06045115c1d33b0a626b46b87629ee22264d2ea9aa55288d9bdff8189868a0bb744af04266ac6aaa602886b26b4a5295415a6a288dac27242001fe41a3f22a2194416288d1f98dac70c4b3f953d21014bb44d6cf2b805f36071b15431866452b3017c3663e41c275154d818f64d74ea3352c52667b753361c217cd793f66cc0167ab89098d364966462492028c3089382f9b4395e8b320a293f694a9d0e16b5159b29d148be6c0e36b403d86cc52b80eb7f53a154d81c6d1638f66c1f98ad043845ceec087c88e4d694c4d6141dc24c140cfa02a5b038dc8e4eac548c514b8f4492d8f39a66aa26758bf09b46af6071b1524492d8f7dc66a39c46432e5b8,
0x2362a45114985b509504a66ecd60b95377cc29e31f79523abab19b7ecc0223c77f93f2ce53324d8a55478084d5a869b24b323126102501b849c288de9ac5770aab4df2d6384ca030fa06338889903fdf216718a549b37c6e325e8b406ec034f45253ceb7f75659caf6ad458f4d772989ae1d8888993636a6a954a7b625b86b29671da26b6795a853db2392540660338196d46aaa08db9f12cb41d0b45244e4328b8cce00db19a967856b0dc98e116b318cddef9bdbdce2082cd87b8821cf9b28944102a27082281552a920993288da9751ee8941c2d81c6e80972a26497cc3363806ac6e0a606aa19cdaec0c8aa6c0d9a0e08a43249e4e7387c899052616c54b637aba4c152e292d1638f472318bad06af454a57a1d251bb3e64dc551ac05f0a68a21d61992b1c27567686e0880fdace444c0126c5d793f5612c41e00de53c3395c0761d3152d818986bb426af06ac6aaa60,
0xe913ccce0ea08754a09583b0c98e52602670af14d6c0e37c51f45ce911f4d38236e19ca2360737c6c7d02233abeab0cd4523d86cc3e9acd1c7d110fcc6e7c2c0912d44ce99a31f41f4d8d94412c8bc5e3e88aaf11c8c56822fc5d81c6ca2286af9bb2ac3354dca47b0d99ac244ae8c6200a68cd9d5d58a236071ba3e2f40157e1ff09591ae4d5d5a9e2b2ab71698f92989ad9af9b013292fb832bad8dcff59f3b922a5ccacb60737c6c22bd5c7b343a55cc7e625299f0c4b727158e98640ef1f4910135c9e61d03e44c04be23c288d81c6c7d0d71699ffaf3367161f4d9bc7886d9d38239252e64e2c985458b30ae6d69683e9b8593ce0a4fd81cdf1b6fb360447d35651053cb9d22564196d4e09f106a9126608a56566a4323beaf467280a8a226565b038d914b6a12a094c975786dcb948b0cd08e405b994c5cdd3935a07501314cd6792653db03,
0x941dfaef2f40159c89662a4dd4f006f7563008bd7b14d0fa1a6c91df2af89489512a93281577e8fa0fa68fa3be1294f812a26614d695571694894a7c13287d34151d49552ab8bb7fe12b2aca9abbf6071b5cb364b43da18ca59aa8f9d363cafc6347a1c5cec0e6f089443da5253e62e72e059ce4693097c5e3f4263594b40b9d81c6c7d342efe3d72637fa265ce91a0229a336a2874bbb14e6eb3973a61824b5608a88cc94d6abe33aac3354ec1bb14d8f6666eafd510637f7728968b0912ba5d4a04bb77ef1e637f8965cad03a732ee5510b9dc99129a5cbbdc595c8cd0d126f13829d5d73b035cdfe808dda6eae45e0575409766402b5d4cc9ee19f56619b71d5e3466044ac4a8981b58e625a2e7693b6b1cc4b2302d74872645c8b9ee19f15d0acd61752ecaeb5dd8c81c78551e6a2e2bad8d8fca426eec640ef7169fe4547fdce81087,
0x13b8b83de5ec75b9b0568f60737c6fc5a119b290353a0e5ccb1ea749c4298bddaf61807bfe6b4861593e3b038dd9c1445253e633612680a46930b6efd09ae68c0b5a04b229ba2282d03adccc454bf6ffe3acf2bc42b194c48500940919e912c0751dfa73d65047c4a12a8930280281b3fd41465eaaef0a96cdfde73c07d3769bc5b19014e8d5fa6e66a9d8ccd6502b35d1ec0e362a463ef39e03e65d359407e8f8e740ba0eb5fb14f3347b038d8fa33501ce81d5dd0f680f92c62a4f8f584614c15d03122508552706e86e0508518a68b60b724d10408180faa78a805a8535b3fdc7cdacf15518912842a9689383703e9b038dad0565665d207f1c1515230c7eeaba15fb14f3054b66fac6a202228bd6f02bab4caf15f99515854b4a78dd854a6eafaac33514bbcc7de548ea6f0eaced19b889802ce6bd8a93a662aa3c01be2e53469b24b32abeac84b4,
0x2d70c5672a62bf9d00b36b353eb797865688bb038db8a2e764b8c2e5f308a2a539f9d9a8599cb914a899cf26bb946c5cec0e373311719cd99560a459b5f326922d1cb854b66f1ad2468dc19d2ae6c57dd14a898c4959d39d31f113028105980ae90c8845d81cdf1ba0e5cab1ae4c514a2ecd46d879d18d520d127b34a362c583abfa6388898f973b4915e8c09a3d7de5c9146a913a366aa99bc5fca7a08a45715775e5ceb343833a53874382290df7f2567c419bf165dd311f27f07408bab91aad1c425495c16b655cec6de49df17f2a2915c23639e1edff558c394e8f565a8399a8f19ff19b9e16ab3ceade50411acefda4809b833a533812a248246136b9d81cdf1bd5c9eb9778459b2f72444331d54a5588e099aa8fa9a10e332e9a7d8f78c8c3e8296917319c29c34359140de3b038d9836a7e3389a1d198523e3216919c3dfe3b1b,
0xacb59a9f5a2fe54521be568c466b4c8ecff9556e484c599c60a91f32661cb914908afef88057b8a9e320f3f8cd18a9363741c2f84dd4f14f2290de637f7c4058cdee0e81b73ccce0e4d372a4f2d0440bf43d532636ca99526acb3353ff04cbe51c9411b58ab460c883b0549b173c9b614f6b9e3023033aac68ba087f937be766a5588bf9673e3452c9d5d0d21c69f4a6f02b042f9b058ad4f0b36c0e36cd8b96b0915ce8ac1473494f982cc4b05686524dc420be6bca79cb86f8c8a0649d6b65407d8f58b4f356422f55f4d69424789585f8e34f25cec0e6fb9c662816685f07eeafaceace88afbc119b4c30bdae9dabf719140cd70b094c43e853da68c5e0af808be2bb0be6caf43320e4e1e0aec0e37f571857c66a7d6d4f5fc25333c645032cd00dcd8bb96725d403e7362d59157c8bd3591efdc5f8e34f226f66f08bd352451535d2e4a48bc9c97eba7,
0xf737915e1f61fa0ff1556f9d9a9563cb17f197f4108a4fac69111c63575f817cd3f84c5f2a7b934195945caa8a7bc65bd7d2ae2ab7bdde5a9ee3a9ff51486f31bf82ed4a79ac62821ff13927d575f82b2d9be2e6d853c69ccd4e78893d95257e3ad491132636d45c461a1ff114e09164555a9996a0b60af7cdd5b8a93473058ad5e137acd0525484dbe61159d0c514981a662e6938c24cea48ba39166829556bc8af8cb748a4e5c632b4b41b922e9176f3a909837ba45ccc5810e8aa48bb038dd6c8afadc26ac4c083cf9c555b038dd0715533a18a2930345c66b15c85e603e56b6ff5f3bfc9ba2ca79ff75d79e04061d03f415975e04a0398e890091a95a5826826f473058a8b36bcaabebb72b28bf951486f95a31bf8cd6991d9ff2aad81cdf1b8c845b0a6b0a4c40ec0c7443358d4af30de9981f719e603200890077891a959422689eea58,
0x59ad033518fd4f71093047966e7557d630d4b6163c8d460176b08de16352853dc360938b3d8108bc57db0a651838f6967208a2828bef6f081882467d59962a5d2d10b09009000a895fd81c6f249b7183fbe64cc3974a82290de3f319d43665c03fed071fdde2b17c65a290de3f73c31058ce798da9ff2b2f39ec57f1d7d1be58757bb5f8358dc9ff64523418ae2beb3a3351a44f057d41458757bb5f85ac9a9596c5ca79cf167a2233a94cc5f366f17ca9ee4d06565e32debe9989561558c70c5b0e7bbbe3aae5047bd63e57de8d2779e31ee15d4752291114133bf4a79cf0b5751c23da2bad2aa4521bc7ee78f88620b19b6c5766a558348f297f115138bf1572b2d9be367b6748449122264e7b9fd95313c57f2d042fc27655c57223a8b0da9ff15f49d8db1421419ff15d41057d27627864a276d8b94f342246b0ccd46d8e791408344eaca90aa9d6a4c2a8b,
0x90c2a4d57e3c981ba633a087fd16eac0874053c79f7ebd82fd171915f8a00877891a5086d86c93993829b16e4b815f60398e877891a5086c93993829b16e4b822edfcc58121c15fd8a936399ac8da166316063a2d7ac466d795aa0a7fd16eb319719e600877891a5086d86c93993829b16e4b859e914feb37cc57d9d0c514a662e6e31185afa99bf0acd46414dc67fd81c6e0b15a1c6d12c729194ebcd9a7506f8bbb55cd9a8c533fa9edd12a6042619631906b941563c624b090a92855624e0d82bfb038d9b42cd9d0c514a2ecd5f544f9cf6afd456bcf2e3930535d6b55f5640ef44646658aebcbd4e057e4d809eb3d058cd839dfa2f8af94f14d8f2c5dfe3afa304f7b075eb020afe952247020eb528360e9ccf7bbf793a9e2aa41f8d558c5bdf76ab8afec162b438da258e4a523d7acd1486f1f9882e6759a7ee77e8147fe7fd67b178a0,
0x5a9beb0187ac22bf7bdaf6607bb36d7d455935963372e850cce1d5bc0c02c6a1786c27b9270acb415e4d9d0061eb08d7b3088d451556b3414f26030f57ef3edd611ae0718af181f56819d05f0557f6b7c171866a7d6d7d7eb4cb346252afdc980acf6367fa3e3d229e4d67737cc78457e5a8aa90ca0b1b47fdadf05c62f2cd5a98e7afc98bd0cd316010a0c7a718485d4c9b1239556abec0c935e64cdb6eb45ddbfcce0a92662aea0a4dcad23a2c55fdad986734549b038dad21ef64d5d38c0afb038d98abeb48e3192afec0e6f8d9b445d6199abcff5dbacc573dc3915215514f1e473d7cc14d73633bdb20ac9d68b8e67fd94d8167b51d9023322450420e708acb4c6d0c8a55142b95554f1b63aa0e8b8e6bb34b387bdaf398555a99bbfded737c56ef19556c0e36cd90e0b48fbcff478d24c5ad454693382e83a9b63795bcf728b,
0x2fd4ad3fe07d1f98ad033a17a4c9414731587b6d5f668a1dea6f9109c13daba6bc0eafef8c3c06bd99d06f1cd9f1de799199731eb0d3284f7aa4486e0e94d3d3026e55f95ad7beeffadf2bfb5be0de5c619a9f5b5e0757e01e4e6729bcec0e3662b4c5edb98781eafda953d1dc0e5207d81c6dfcb85f32258d71082c5a6b57cc2077dfd8deb993cc997aca060392b2452480bc01f6c4ac412287180facd0532b571bff3760057f566af9881cca8aa8a4ac9620b52660ef5f9e4db35f33bad49f359807763cb086014559ecdf1b686e4d0c974aa28a4ef61b3535ea6bebce7b77cc61f21ad71ccd1070884450a847c9f4c85c19df60a398ad0c5e5b9108cd45e16b07bd7ba96a1e66091c0b535f19f32750b734b60b522f8ce1613365a9b438c84ca2123574e0887687792192da7b8b636071b99e759740ec8ce1bc0d70f6817d3b1a7b2942,
0x8bc4bebab0e35ac446fd510067111eb382c24c34961d674c71b6071bf3fbe6788dbc00f8ec7b224c2504885001d488f43be9ceb1d8447b039be3719f580c3d67658afcb0807f9cf737f7bd942f12a42b1d8a003a94689102c849911d163dd79fa772f0884e4daf535f5432fe67f3d2e38c68c83b043324bec0e37e73dd5125c3bb0003e682c2106ffa3825f60737c6cd73b1ab5725e1f6507c9318e79c99ae58454056b3dc360445d3a364d423ee0d9092fb038d988decd46d8eff38e301ef65610ffcc60e36c0e37d30ecc73398c35cb083ace3bd819a3ed0e36c0e6f8dcefcf1ab3fc9ac233859449640b6f077d38c635c3e4b0297a1b064c88a8d93508fb83642f3f4061f115849b9df6071b6ae6742f495e0a39a1c3c051c17310fa2115f8c29610d3d33d9ae01f62d2856384a9c1d29e4e1e02afde7dbac24de22315e33a2a1d3d5457bc3b,
0xa305b5c1d81c6faee7905177573560dcf41c998f879872a4d99113b861051a374d649c7367802820381f5e40808b10a287d95194786580f4ac4e43d44e8a9407d9f226c2f81f66f26a25c646bce9411692902bface0ba8e4d3715d2a1822ac0f40e549b55d9113a83717a155cd0eb1e41e008107d8b13ff5449ee5ce94c562ea726ab0ce0e4d37a541e81ca1e29366444ea17a155cd28b3ac7907801fe5422be2d63f4f3f606b3718cb814cba899062caff9af37071dfee54af0b3d81c6d9d2d59fc9729f89192caff9af3a037010d2cf63697b9be6686691cf1e1a899459a8d195f9e53b28d917cc8ae6b408ab176ba0ce10337712304710f7b8125f683a2e53ccd4e78f0dc334e3a8158cd6792fab97b43fc8a5e90a8fa850c4a7930187abf79febb72aa584f7b5ce7862bc67fd598df7957eb51981d26cd0655c14bebfcf99dd6a6238b687c4c980496077d35d2,
0xb89e0ec34776cd595f7362c228279057f55f7904f90216b20e2bfb37d3f42dfbf1455c32ca07eeb348c58c9e60ff60737c6e839728d82c6dc0d50f44d4c3d03941b9e80cd3d10d2157dc03ef9e4adc540452b968e7fd043e6685f530bb03a2ccb9d5f8973b0369ba5dd28999a9d5f8bcf39f9fb038d8fcc5cf1f116725c2b041a32e54e6e9a7e6625b4397a26f3d725e1378846703ae3d0780abf040e3cc394c889dc46cb3d8db1f3c51204f812b49426126839a0ae0af41e304a28a840719052c03ec6e4d98f9e289027c095a9b9284c04d073415c15e83c0ea58a545adc1d28a2803f2ffd84660b694600fab903cde210eb8f41e02ae28dc11e61ca6444ee2365ce816281e2a2b2b629508da173e0480c89250985078c139a0ae0af28a2a17046414b383b26c058a078a8acad8a54236a6e173e0480c8925098507b9a0ae0af7054b14a8b5851b47d8a28fcbff19861,
0x1852ef188776acb3748cbe936395a048f5f190ae0b05ef57f62afc4844f9941c0b19acddece5f315ad733a41b7be0107fa62e78764b410e02b3ae3585d4f9dddac2cf6071b66c4bb5848ae74147315a4a7ccd0d033472cdf58d199ab5f1919974c9601eafc62b4d12d5faea58b12eb224da5521717a4f4b102564bec0e37f592ace4b00f95ae3d7412c153d95c56b57044242c35d45b18b5c2c25310fa2cf5d30b4b3d8db8a52679f928d8e309759e155f99aac7b334f558e4cae15fa02a005cb8658dff41110c3f4bec6c0ee5c8c83f716ecabec549bc606e74c89c3d0394f015199767060a6e623457f66ee0197752347346404f92a72a2e85ace6197d89666ef7c2b43b2010439e2bc7d4a6451597d3cc60e759b9c62be3d0394ddc9d42aabfb039be37e789e5c22f4c02b365149944cf1cf18f44c7cf14cfa5c0ed3d3e04a8858ba92864469215edac37,
0x21d9a4acf0b82fc1812bd6c81dec69e317a14623e0ed8b967bf6023b86691607b15c22a1b04bc4dc13c7fabfc7401d9ed678cd3f62f5b378e623a0c65d52f577b3feba1d122e21d12bd1d03d80af1100d831a26e11f09d52d52c13402faeb83b89148f84542bdaeb83b8c589144542b9bef37c3a0a1c47b1b8ac09705df7ad9078dec0db1bf1460ed9c80667038d826d26e11f09d52ac9c4d10beae965c51b636740bfd54c791b064d3704e99219389e1bfd6bfbed6006cd99caa283be0ec183ae11f01f72e47cc70c55c1e5f58b990b83cbe8fe7eb2e075a031f7c3b3be8387faee82babcf1deabbdf3f78776b16ace90fdc6b17607d8abf12113e650702c66b35a031f7bbf2fb37f7e2bc96865ac5d4672bb599897816b0e135475cb3d81c6c7eafe5cd71681a38c697a1dacf41c0b19bbd731109679ff20da323c65f99a0ff45793578535f5e3,
0x57a3dc6c45e2e93fe6d9456706bfbdea017d672434b1ee1ac3537b038dc89b40cd9c90d057c358613f4f196824683866434ce5c315ac3707782b33113cea162b874dc3b64c8936864845330c57e23cca9ea9259ec0e37410dc10b9ae4ad71eed5e1608f711d14539537bf5c926cdb10c90a0f2d501bd3042fa27be643b42648c9809fb039be3741027c8c961ae4ad34771d5ea673dddac17be2337c428f1f0d618ec9a4acf2f508960c3602749b827ec0e36279b402c4fd3c65a09126ed59f7866869c358615acdde2ceb3d9be3621d0f06820c61758a3a88088d8e1bfe7b609b635c73d7dead8caf1e323bee5c08806d86ca7204e93f05ba9b4b8e0e89ffb85d678662b8c14ce0ffc3cdb267d7c2fbef6bbdd0ae694a877267410ff7b3842fb41cff83313f5683249b36c2d5ffe0ecded374bbb297aaea527503f915a0a063168e
]

private def stream8_1 : List Nat := [
0x14decde637f38e26e2b41468cdc0398fdb1a2588e85db11fecddae71d4844df0760737c6cc6fe71ccd44dc55690d1a6e39ebe9916988f5fec4f41199a99aa07fa8689319d0450748c4018ac017a4561eb99dfec0e6f8df9febb71facf334fad6b5e17a1a50435437035350906e333687b29426121741d44c659eacdd6ffc13da3b23dc58ce1b47536b15760bbea1371595aa0ae398977e4a1fb58457a855d5a860aa4e42f0d82cf60737c6cd838effefff6b08af4d7f7c5a3ab59b21454b13f50c7244036123c9303a80becdf1ba0c67bf84a3404288b48daa1e6d610bf2a5bdfe24403613f43991e49c9f01cc8553ebbfd81cdf1b498cfeb4168c36041e42c3687ffedd515e9067b4281ca331e6842c59842afa9bd81cdf1b10e84d829b6e0e082e750b151b1c36a87567446a67fcef0db1afaf670a2c3e8b34029e0ec0e363313cda24b0c01ffc7,
0xb442c24004022a29bec0e369766c598fdf326e78c37dce661e21337847141c9365b449eea4cdbf60acef1ae2cf446108c489424786e075126167b038dae54a6b9d45123927ba0e452d194f0ff606b37cc9b8de75173998e9bc43c238a2cf1eccdbf6b3d49f9eb5b9be33c402d1286137d81c6d72a530cae748e4d072291b62c4f22f9a344e158d52241669dc98e115d3054ddc2bde608b3d8198dfc55168273914bec0e367f4bbda2cd9a9d34fccf7e3f57e92cb1e558e4fc67482f4dbe0f2ba1182a0a35c81bbb8dd5f58e68f2a1f9ef0c34243fee4936e30fd9330c53d6182d9be82017a0e6e06a88bc412120b36c47323b6372ba84cd500be86a19c60a92323e6ce02f5b37d0750445db80376a605f4c6fe77d4d96edb8ae1f8ff50990d1aa225a982821b829bd81c6fbf2ddb715c3fe0d36afd2586d09342e3d687e7bceff62e333d6,
0x1790731544646a449a45eaa9188120247a3b8ef48d06e12492685285eb66f4492611024622758c12706e113a40c4183f87dda3dcdfee04c707fbc159e3daad6cb377ccaba7c683a8109bec0e37373a858a44e44a016f228cda0a68fa211c71c126fa99744d1b5848cdc7f37d58f4c3b440e0e80fecc9b933d94ab00ff473159bacf2c43be9a204df7f603c994ab051f1ee210c90e10ce23213365444e99f344a4de40a7b893190122076a6fb37a621fb5c4f712635e2443604df6071b45236819c5902d67b4765444a8a36c89444c421787047b8c699a0a747b47c53c998e5177721cab9394b416f90c44efa7a7257442f0596b28ad5c107b8aa0a499a20f1bb26c8a5000649558c728b5ada53f8bb90e40a55c2ae73dbaa0f9bc210383a398aae6246635af2934084aa3e88471c3848189b8fe7b8931fc12208c347ac783bc96096c4603fd378974,
0x83a77a8503da31225091e1b81d44984beb16e6798c7ed2f3a9be59e989d61ae30bb49923e7e168a3cfd81cdf1b31bfa5e333774d3c5eb9539b9748cad1ae50552671d5e0967b77a4be8aa4df636b3178de7a537848bdeddd77f75a9452ad46693e0d044963d61804478effa29aacd07b63ec3093094a3b167a398aa1f22519b66c7ec0e3737452ad64527498b95159bec0cc6ff371542dce74992337d81cdf1b37c1549cc6f5ca6b091f4be635917a1ae35c5db5d22f3c13b123931f18db9b169bec0e36b375c245ef6f7f759b8be3e672b0745363d0a0cd0b38b306007b49b162110a1991791e122330c3926eecce35edc06254c04a129523c364360468924b3da2f9368ebb320924a827d4e5760737c6cd807e600b3cffe3b342cc1ec2310911a29ab1dd073d6226c3093094a3b05f34731538446646a449a45eaa9120113a338de,
0x477b37c6db1a21073cacdb0f2385a354615a31aad2509ee24c48e69766f8ec1aa109d970da5a16a126b23cb5c3b10d90d809d2492810bb0d56bd61294a430c34ba93fac243adab9657319c397ef6f0378ac2a16419fe1c41001604f12090d568cc3729e3c8e67794c832db379b91c454b5e8499c0f22136c3b21cf86d8c8544719bee74a5c09186c988864363b448428e19d92ee267debc11dec255075af46f2cf0be6cde398a9378517c5a044acf12611012879e9189102943a83b49c098cb9899e19d92276d791a0f7766502f9ab40b3de78a1225aa0f74c06507110fa95cca121089f1d90cf868e08587944e8ea0dc24c0a16c6d3f3674f1be3ca7026f12309f6a4c25b09f6cf46f98913809085d128927050a9fa4ac76c6923c3a889d320e4eef0bb094634b6d1df9fb038da5fcf66c1cb8a454b64db582e53e6684d71a3b0ac7bba3c401e4b054f7c7,
0x2f84b02ae11bd66742eb40c8bd5906051717e38c6106436b4ea32e8a16cd3105d05fb5122f8ef9cad3324d8a32049899c9955d42fc37d994e417cd896e1250a06ac8190de55f2ab62feeace4b3860129e6495a2d5f56233872bbc333d0343eb206105f8940e34c0772daee6c7a79665d199c395d81c6e2f3972e8c835c670ac8ac418425038c7313aa25ac418a4984a89982f9be5dcba6cea8a9669670974cc93449262652670df0bf272477a2849649689602f089d9bc8888805092c967b25faf9d6697bdede121d77f7577444be66879583a63ca6c7b32fd8f08f046007b8b3c3926e1d017415c73122508ee128f628428048d4f9544bec8f2f20dc0bd24e477b039be366c0dc03f300e3bfd122f8d6122658ce8ba50f694d58eed7b322f6a83db383537bdaf95d6159b1cf37868e7893f0ff07507308007f94d113b37acf476d507b6a61906c81c21961aa0dd8279,
0xb3c533c097d9be580f63381682a8f87f6bc4aabb3391ad54d4646be16cf0b08cf8d0086c497cc31222625085527093a63258a4887cce528433856a9200121875093b2b4524acc34b62353e60174c68a68fa7e895f7c642c242f66f8dc6782ce43f4b99a19c00ebe32095b29e91aa16e16c0cfa6349194e6ec7a8f8ce1a719097d81c6cfe9766a7d866c3281573a44679cd6e033e5370a28859ff49313686ad8a28370dccffca33d0753e0cfb038dca65b509500e49b5cad4cd18dc1f30a75e056d6213f71d8be6674340d16cba0ce0c5b9d8b56449b12ce3184b104f425402eecd2e897a05259bd2bc3a8176071b5c2258be3ab4d5d7859baf5a0645e62dcebe2c5a72e8d59149d26db5a5d0be6acc5f05f35d3674b39c18ef6071ba0a33674ee5709668f6dc8eadaec0e36dab65c60cbaf5ca9fec97cc5ce7148296ff66e1a994ace3b,
0xb302f9988703da0cf1a838db0b5afc31605bbdd48723e9912555f290e14a17256e8d62442cc2c052c94f60737c6fc6c308808712792685285c85d124990bae4b9dcb036a7b15263250d040ea2cc3fca4c5897b1b0ee0ac047a4796d760737c6e1c19b19d2ca0f49bf2357993053f96d434387b6a833a6a6296e0316a0868e72e73bea12f6d790a386e74dc50ed943bdcf55371081cf05d81c6cc6ff475a47b82d687247261c2cbb9e09e91e35ab24b02ca4566753f53ccb587bbb85c86e99c8f23e8b7a398a93705a42319dabfe7ca71c53afcfdad98f6fe7f9fa5ba1cb72bfb37925d67107b50d050147f47c6156bc4aebd678d6a323cf355a399e19f1a010da2910f9490663f06a54214bd6775c1d41be620f3f66f31a6782967ca3e680b5e2550d95f59ef3e293cfd81c6f829766c38a3298ca68fad789559e8b61f99c2874628620cba9731a,
0x29339de2390ae93d51dd27636f6ceaf88bd0ce94312350541c3317ca083e06e01fd302cf35453b5570be6d864f524d24924f0a50bf6bdb3aaf43e233a50c64c8d41266cad3a0e25d1f794930a4db16785ba532c02cc2ca3164194c1c412129e11a1ff1fc1050be68f946b1490b76c8746b1602d68091fc41529ed863213204f50ba24d12f6071b2d92e5373cee580f68315284497a4283609eaa761fc475f51471a844e85ba8c0b7b42947c792998231c356400e3d81c6d9f66c5a4b289117c38dcfa115e241d4e41cfb038d9b01b43700fdf7a0199c85f368528f85f330ff478d41d4113cc3f38f66fe0b394a73b9606023da0c54a1119321c8edd2d3eaaf830d1a73a948ae2c16b806ef83308582f7ca7b038d8a956ab30791794d451a71780f70096415e18e18b47f706b5a8e477ad0cce923922b31c94dd2d3eac651a734739df5253d81cdf1b1e4452606,
0x3cd0a0a26c0e6f8db3a48e48be12dd62a82fcbd0ea4987bd50499368198a253b796aba820f81aa1b81a9897b038d8a21b61a72cf3fe3f16e430a082cc2c02cae1acc4a662c530e724253c2343fe3f820a144d8fc8622a82349d073eb9f82ce42b31c25d3b6e50c897a78c4b7cc9a472e93084c25ec0e37af34e36836c8f2ea82d0742947c62c792596bc1bac724a64bd81c6eff477b89b96b4390e1c1b29e924b5ab148add20c197516b2ee1726723c2248fa17cd2d865f105f85f2767107b41f2b2cd2f497a76aae4bea5e926588acf14d4570637a8fa82271a3b10f05d9ff9464bec0e366d11d11bcb3c971fd0425f454b95d9101fd9935276071ba4a5c7e7147106d064dcace334cd3aa70d68a5d6ecc1a73a55bdf3d4364940b051f447c97da14a3e3c94a275450c418b02d5baefdece1caecdfc1538472456d0c634710cccadd48063869d32d07,
0x29a3e57a3dcbd4604764f509d2845bb636ff9e62da568f48f2b2b355d6981ee22c16095e1aa27190f0671bcebafe9ea64c6c934a3bd81cdf1bb0e36831c8c8ce3a0a51e6a4ff9e4c19df8f2bdeeab048fd81c6f82b3cca8a20b90b71b43adcf164eaf712c51dab22b818e7bc56b04b5d76e7d1e41c8d79780f714847f476522ba3e5aeeaf063f09d51de9a718b75783a3e4525ac5d23bd34bfed3e0faea2911113a8f914a3b2f0299e231c1c817c7e27524c73a0414814927dcfa594530e773e98b70776ce1ef9785ae6985d1d4e805f35bc87ba468af0a424e14708985d3404bc35f515658c8a9c355d4a62c05cb636f993482a4e5d1207952c4ea2a5b031448ec5bbaad3a0634ea9c29753067b88b0f7c665dac17062ddb47cc0c528331c3161c81e4e0e3b47c9ea8ef45663869c3903c9d560641c7662d3d5c1a3e0b76cdf6193d444093493c2e42e89b8c85d5,
0x3ea219347314d7167a44566348fd81cdf1b3606e01fc4567b275f5148f32b3c14d2e51f34021b22121f0863a0d68f2d1c79595b4953059daa20498c05091fb038df9fcfa8a34e354628ca6c12311910f8b14eb7fd326003394213a46a751de1da9acce991209c332ecdfc159e17231a2915d1f4fd755a7ef35aa9c68e756928b0b3ddc092112c155530e2921134180b46d2148e498d33c148ae9728fa22e768025d3b0bf3286c884e5c3053551dec0e36b3c78c33499b439f782e959e25ec6eff4753be233a50e16aeb9187031a3d2b2eb56eaba422151f52e2a44b53cedcf4ec2faae4326a8dcd0450937053025f5cf410dc03f59e88e4ebea291f1dc740b73ac5f85d27b8941a51687b847e73eca34760bb0ba689d20faeaf4652916ed174a3e16e57a75694f6ad11d945584afe9ea13a5089d68b74ce2ddaff29300356402d32843b42e9b0f18a582,
0x3ac868650e1b93d2428ccd4335477e0bf7fb5571892ac9a424bef9feb25dba3d9faf7e3a5c6784b96e772c07b94ccb4ed55c8fd8dbe655d4cc21455a1e93474654a7b1b34e73994f4a8faaf23b02ca7d359e32ed072471d1514798ef7abc342873ec0e368399659897a8443d264e7a8cb29c8c4567b5f515d33cd982da2fa2124ad4743057e96123b1fe998798019648319764b007a65e0cad451e653d31b7e8f41d1d147c79a8a57656e2f04ffbc6c8b20af1dea34999023aa0a4731661976071ba42abcc9911523687e62dd3b794868d81b80b7b37c6cfe69ce736c3c62dc790cdde5fd1d0732d08947c7a53d4440ff4795d02d60b1d686235a532c02cc56690a024ab1ec45c7f16f4a88a4a3fa8fb1bbfa9d258b53d28704bec0e3697a3c773b47d3b0beab9e18f48f6d51b9cce574c0dc06c1099074eb7538c47ec0e362d08f7cc99872e,
0x797fe579b817a812d4dc394a64d8a24b88d98fa43b020cc17c343408ec0e6f8d9bb1b747d55a0a01317c641c7f5efe6e95b9f01b03704473534f331dff29e80a94a64d8998a08a18fb3cc43b1f563d545a60429eadf60737c6fd68f66c2faa746c26ae6a268c6846766a467a6909f42f82dea60692bbb3e0458e6b8b4807ceda7659862f0add2e4331bbeabc71515cd91cad51c619343674e6aba862d13f5e9feb74b90cc6abc2cd1a071d15d3b08eb54424c38b74bec9133f59e0a8c60ffb37846281a119d8b791fb039be36d0ccffafc4fe1166c4bf9e8f66aa76efd4f3b2dd8ddf9222194c572b151f3a73363d1157ec9d7d4536ebfd0b1681aa43eb4fd298365ebd854940899273eba8d4b9913bb879991a04d5b7b37c6da190cbbfdcd7e851959e9354665a99b8282282b42c78c10a964a113afbcd1bb33538cab67596f63748471d22db,
0x14b4d329c1470a42973bfb038dcc00aad35385981a42cc1a22c01fa90a973bea248f91b8a755d9399289f2afb038dc6d50718346e4560d746c4c33a9e94c10f64bb2352ad1e65e242a0bba63f5044ce44953082aa9c0d21664320d11604854b9df51247c8dc53aaec9cc944f843d9ee64d2512987904f2aecbcc9472bbfb1b26825ea5542995863aafb038dad248e4b1e9daeea7ad663ec0e3741de7f9672fc86c0dc177defd8f554a7d0cd550c1bb3af8e27a259f8acf53d4bc0968e33414cd620f138c7d81c6cf49662e6138bee3d812fea7d81cdf1ba0e34ef3f87d53e03600dc1e9b6e03061082da982643b544a545f14f327c7b1449711b77fb038d9e92cc14f04e2fb8f604bff9fac77cc08c263ad0c6866198fb1be1896a1843493a420a5e7e268ea9e34a358a040482c87b99e95602f7756af54105067011d81cdf1ba0e34e36c63d0f8fbfd6e113e0360,
0x16eaaa6610c97b98ac7db1d0f51f50a0f64c14781e4d3a5e0b751435c95c8a0ca59749b61b9acc310cd68ce1fe5bd46a99458c3d9c8bb3f735d81cdf1b3d8d5aba69972933a741982d9ca0897325da92495158c8451d1283c8db16214881a6dea9c29b0ca10939f43b6f66ff9cd73afbe998f63370cc16ce50582a92542ac849f03903c894d2e8a6ca70e78cc0d450e5bd8dd2148e4d6f5553308650987a4e5d5714f1993ca68e7534a7b873d4f026b7d81c6cda1dfb19ec13c7caf5fe872b7749a756fb6bc69ce7b1ed1f50a14f16b7f75ccf8f8f9ec6b9dfd8db1ea10c733e3daf17d4395cf6cc46dcefe4ebe8b190ab51b01b759863d23e27529f883a9ae87a354bc3fe6a8dd052d1287f934c51cc7d77eaaaada1308697d8766cefecc351f45610f636439187d871591b07a47c53043d930c799788f035297646a2a619b394117ec928cd0bb036fd157752,
0x237485224de4864a45747d3f5078fd0e755a73c07bceb7ac2478cd11233da0c54aa9a1b887888137033b038dd4f0a91b4064f72bd439e5589a7754f4a8f8a78265adfd81af6ab8aad1f0cec6ec67a547c2f29e099b61a716b7f0dbac7a5ca7bc19eb9a57518398197420b23f4724a5565669cc04c7c1221662d73dca911fc52819d99c9a63ee28604ecdf1bb2864264c220e0c9f2182952cc17690aa40cd16f6ce18e5347c092dd2154218cfd71f999edaee7b5eecd45196aa9f763d8b524c7d8dc4d0767256322819730ce1a3bf74bcce47b14201d82cf28cde3b3424aaa48553893e0520cbb2f51813d83609b913d81e4c898341e3e6ec29f8cbf0499d0276365ba4231a84e3f339fa3dcaf436bf66d78958c8338b34fd92542ace49f02902aa731ec0ccb7b6198500f67607932260d078f9bb0a743f1824ce8b7ac7adcc6a138fcccf6d7,
0x147c7a54e935c2f3cd454bc16e6410f5543522ec758cff6ce45bef5d55113a1e023305aea4e68196b9a6f294e16fb1b94ec67c547c7a535c2f3ccbc1a72e9545664a8a3b13a29641825b66401b8796eaa8dbd98621d0319c3fc4f36121b6dbd378bdf8ed5576fd80c962b51a92c436e70be0410dd8275aeb0906f899cd45aa3305b9c41610439e4942ac2a7d4c849f05803c8a6d1de9cf1d04af78f72ead29bc664c821e435549abaf33bd744a8de05b034e68e16b9a6f294e6676253ca3450c539d9a61f22a82b02942c63f2194192724f28cf79766f24821eb0cdceaa43ef0ab202a00b046ea6de5d6425381607df4731588dab8e7a5a836eb4e917d43384abc87b311bc3aeaa3396e43426aaaaae92a34119161d57636433e246a3d2a3e9ae8ac9786e82967249a628e2df6071b31c4cfd14aab5efc6744adc7ba1d454a7633d29ae3c99766f,
0x2aa1a93afaeefa169024cb6f6367c547c52ab8aad0fe7d550d49d6efe5efbdae65916d94d1f764b7a8ad798cf76bce7e59d379436ead9f7ecdfef5d284899e1e02ce53ccc515c3b089d0359da39a4bcbb33079e5b4bb95024dc1bae5ecdfcbf7c6a534e90906f96bce79faecc4fc7514fc4c048cc1df2f4e7a578e83c6ead2ee5b333063179e5d6a04af437563c9b9d531ec6e8432b69b676071bafcf2a043749b9d503cef0c62e91d96189249398f6071b1982faad91cd564b2a297229099b2ca0af99cae7b731f8fcb09140d548d28e724f27f27b46e63d2ce6ec3f22c6f2ec7f14816320d557636398ad211cf189ee864adaf1be50346406dd7466713287086f07b15840b3fc35220028a28e4122df637556d9ece7a578e83c7b975694de1988b7eaf0f2b43217ccc1e4db140b5e6a8ef43e32155043d763c6dec6cc7e76ae5fc,
0x11dec0e6f8dcf4345667cad1142cf8cd334e03f871b0dc0f04d50796a642af1b640e13176f6eb55c55487e675de6a50f01584f2e92b1586b4670ff8bed1e4fd14aab5efc6632fd2f31ec0e6f3a095e752fe7fd1d7556269d5553317342e932d88e6476c631ec0e36b307c54285317e5dedde63a197f331e5913528780ac272f607e50dba97f3ff16ad9e5d5704cf5e53de5d3a095e6067558d1d3fcb9247f66a4b090f31ec6e327a45b98cf76bcdbecebe721b756cc674e82579d5b25bec0cc18a555bc673c7bb5e6d98f45e638c9edb73f5d991f2ebcb79cb9e66174b72d2a6e1e46e940a33ab0533c3e73a65b1ccc7976578be256320cba5297b6f66f8d9f172eca260af7e32fe8719f59e5df51499ab72bb06ff6ad519d39e3a01cf8dd5a5998e59bc36ca67ebb32263a8a31eaae2ab43f9f,
0x173d34bfeba4ba01322e91660af6eb3c98e33118d2ae2aa2253c2454548871c58b9b2dcb4b18912862db32c08624001a221e8f916310414914a6cd5219805809e997367b3793213312d2a66cf4e89debccc0de35898e18d51d40f5dfead045d81c6ef5848604606f1bbee67929e589d16bcd80b8ae331916009f88b7d9bc91877a5086c8879398c7bcb8c98cb73ddaf36e7ea463bd9ba86db319d37c9cc2478e87af739d7084eb0d69a3b8f4bc6696715297ab19b63d837fb3d1798e47667b8edb6f8c27cea1ba16698857d8c7b395fed79e4db04fb7cb7b75c243a86cde18a8305c5441d477abc8badd562e9d04af3ab14a69f42cd310c963382bd43dd6ac1b3d7cf96f6eb56087b3808417470badc3ead1d09d4773317399a1c8a153d2db6648d4654fd8ee749131e1b7248c795028ef473158ee3bd9ee250ac813ad13e142,
0x59d60e67201fd9a92b62662b1f3ac0c8e9d33cd1d4961b62372c26bdfa3c63990469650a3b05d32349ea0eaad64f71b529d05d5f3cbc5d1d2fb3fc166944875dccc6919bc6b3ab1b2d4d4530733854f5ef1683316c5ec0e36b1d158ff56ce5e9a6ca6d951553b304f93cac6a2aa79066bbdaae18b62df3b038dd1d2fb3fe619639f3a7ccbe0c1c6935edeb091e377a667929eb20d7e4d1d2332f2171795f8a70a83b038d9b43e32af4b77521acdedd6638cc4634ab8aa8bcdaf8ae2e2b017e936c29edcb4af0c62d189129365b32422c02985482923ea8fe3f819259d77b032f32c68e9ff470b3555574b3b7331aa9ef1e49a92cc011231212ad2e08e139bb514a1b249059d1b61d680055ecde7934cecd6f9a9d7e82632c8b2aba4a994e598e3109309218f12d87008f93996762bd7dcb4aad1024536c9c8502c9242352b0c1b2,
0x755f067e90c06cfe5b374f712631c2460ee55224533f7af155d2cb90f66f21e238854af201e80d9fc743ee599a4f712817e9f02c9c1a5c2460ee55224533f58d13707708f86c13e122924058b97a87c879d77ce9a06bccebc639bd783b9695d4eb26613706f06c13dac3383a0ed068ea84a055eaf79931c66231a55ebf87157849a429e81dfdc09a040ebfca5ffa2f74d096bfb41a3aa127febf7bcc98e33118d2af5fc38abc24d214f3ff66fd7d56f8cd6069cd65c36b87827623c90f1102154762810ba78c5e32349ed7f5dfafebfb37be7dfd7db80d2a81b864dc2f331afecde21d0fbe35a1a67034e3109f0d838d49d10f253c32c778d90636141b221e2209c87cecded3eaf9e328d39989a3aaaaf7e3ab87d43a278478226d63e542ea9ed88e6476c6a0ec0e36b31428522f5991ccf95f18d3a827b7cf4e56a4b17d932b086a50f,
0x17818aea0b6caed3e320d0f99fd7fb64e99d5df7ad0fc7640cf67eaa927524cfec0e6f8dfbe3567cda053a3e9cc8f6681a77c78cab601e6695dd610fc44321e2201b082b3fa69d29b3f6071b01d7be31b448d033fd9c96103be0d1687e35d2146e3a0ccd1ffacffdd773ff562ef67215ebf5988d3a8733003a2bcd9a95032b65d8af60737c6dff020347563d424af57b75c242b03aebdf18da1ac21f22d64ce0d7021a0601f0d0f91022a79697726d8a049b83750fd13a76242c1b21b03ca490ba00f75e68003e3e868e35fb0f91670a782fb2710779af1c9e574b5fb25340d7f1ca78cea8e07221432444e180f5a7d501bdbae121781759d416758880f8c7943e36c8aee5a54dc5021ba01d81cdf1b57a159ae34750407caac0cf6cbab495eb16167f18af20f10f1100d83e626e00ebe33e7c6cf3c8766d88e109dd7,
0x3744f21ff43f66295aa6f21fb1bbb83dad1f102c66eb53b8ce1125c2cffee3d03c846c69cffcdc3e790125c880c4219bd9be6408792126d1ffb0f9b49bc1b664e7b26e8066e32349dce94a0a30a3a6f89b89c154a1fb0f1b664e7b0052aa0fc8c5e0559a29889b620808c6994714f0af21fb130411f001d4825124801622ca51087ecde6306e8d1d9b69269c57e6f48288b3fa40e28ebbdbbcdb2752991c4c1047c337ad40a24a2059577a3a036ca24a205959bd1fa2b42b63fa67f76f5b63f9c3263ef8cc1d675f879edb6cfd1d2fb509085fe039bbb584bdbae1218aea0b5da7c641a1f2cec645daadf1b9f36c3cd4022050eef4177715947d43f1ccc22414f5401d555e34bb9eba861baef62b2f5a3e5d675a385dabbeb9a9137b969666142c6037177bc3738e49ba1a125030fcf333cf05760b5845e475bff5a7d567ef6eb848,
0x34ed0eaa75337b039be36b31428539ba76afc7b287aa123f076b214f333e06b030eff05c6d112de942029d81c6f372392b48b9062ffe3f37b1b3483465bc3d4f30f3e0a3a3186689c4add64743707a1489c4ce8784f1155553a90fd8de6dff22b9192133483465bc3d4f28c4696708f9f12c61f9bd95e87a9bff66ffce484cd1a2f8f59904629dc21e34cbf33834e47e1eeb7f4ae1fb13899c3cc5ae95ab54ac43f61f729b717f0fd9be361b839f12c51e1718f29982d0d04ab88fc52ba302e44c804c8c88799c25f8929a71208bf95837491d81c6f8f382bf98d2148e484cd20d196f1f88f299e6e1eeb48c06d112d9bde14cdd9a750733847e23a1ff3374
]

private def stream8 : List Nat :=
  (List.flatten [stream8_0, stream8_1]).map (decodeChunk 11 256)

private def exportData8 : List (Nat × Nat × Nat) := [
(1434,0x41c00184,0x1),
(735,0x80404101910c0540,0x202),
(552,0x1080000410c0440,0x0),
(1448,0x290082040000,0x38),
(1451,0x1386020d,0x5),
(404,0x290006060240,0x1e1),
(627,0x8001c620000000009001,0x161),
(1452,0x11421041,0x1),
(1454,0x300202100000000,0x18),
(214,0x612848580540,0x402),
(196,0x30024280024e,0xe),
(239,0xc10000000442,0x38),
(248,0x18000000000000480048180000,0x30),
(359,0x10000201a20120009,0x21f),
(393,0x108000000000000480048580140,0x582),
(207,0x8100211109080702,0xb02),
(265,0x83002321010c0702,0x1602),
(517,0x110242000000000,0x18),
(657,0x10402040204000003,0x87),
(538,0x40000000000000102000000000000,0x7),
(539,0x290402060000,0x71),
(21,0x80000809070c0609,0x903),
(392,0x8000c631000000009031,0x607),
(523,0x85004011910c0000,0x300),
(335,0xc80000000440,0x18),
(245,0x3406008010c0000,0x140),
(303,0x150000000000060,0x1),
(169,0x440090040000,0x18),
(205,0x204c09010c0440,0x600),
(120,0x80000009070c0609,0x103),
(69,0x409010c0000,0x28),
(323,0xd010e0000,0x10),
(104,0x400000202820400068,0x11f),
(332,0x420000024a02080000000000000,0x3),
(159,0x8000800005c281800000,0x204),
(31,0x80000008070c0609,0x103),
(225,0xa10002060642,0x282),
(178,0x8808000004c2,0x70),
(334,0x1448000000000680,0x58),
(194,0x800800008408,0x1d),
(314,0x806000600060800000000,0x87),
(74,0x44600060000000,0x30),
(337,0x582042100000,0x38),
(119,0x60004a0002c4,0x23),
(90,0x80020012001000028000000,0x43),
(48,0xc4007060252,0x500),
(80,0x9050905080401010,0xf),
(102,0x1000090d180401010,0xf),
(155,0x2704600142028608,0xc09),
(180,0xa021600190240400,0x4),
(181,0x20000000000000000006240000000c0440,0x40),
(106,0x4020104200000000,0x18),
(61,0x104200004020,0x3),
(94,0x800000000000000000001a009a,0x8f),
(188,0x20200000104610200022,0x30f),
(56,0x440090040000,0x18),
(97,0x1410000040180000,0x30),
(64,0x240202060612,0x2),
(160,0x4200000044200000062,0x47),
(202,0x8000000000000000000054600000002c0601,0x681),
(213,0x4000000900194000000,0x47),
(27,0x100000c620c000062,0x41f),
(109,0x40000002ce200000062,0x7),
(62,0x8020f5e34d048409,0x184043),
(72,0x80006462c90044c1,0x105),
(79,0x80202521098e8701,0x2023),
(81,0x8000f6c3cd8e8609,0x842423),
(68,0x8002810a0000,0x39),
(114,0x6021020409149880000,0x600),
(172,0x1172030424d8e10a1,0x300217),
(190,0x10000000b04700020000,0x1),
(43,0x802400004048,0x7),
(161,0x100086a0b0430d0a0000,0x1809),
(168,0x840084090d0c0000,0x2c8),
(185,0x140006e0000000000060,0x103),
(111,0x120104242004200,0x180),
(40,0x2000000000000000308490c0000,0x1e0),
(122,0x8102802100000000,0x18),
(115,0x8400b829090c0603,0x8a01),
(89,0x800000002402a4020000,0x8f),
(6,0x80c0008,0x8),
(7,0x1000200000000000000000800010c065a,0xe00),
(24,0x20000000000000000000000801000020a1,0x60),
(3,0x80000000070c0000,0x10),
(32,0x86016a09998c86cb,0x860085),
(34,0x540f0080d088682,0x6090),
(38,0x8600f0098f0c86cb,0x101885),
(42,0x500f0080d088402,0x2824),
(45,0x8600f0098d0c86c2,0x60220),
(51,0x83000000a20096fcfb0bfffc5009,0x283f8e298cf),
(63,0x8540f2088f0806c0,0x108c0),
(67,0x8500a02100000602,0x80),
(28,0x8000fa098f0c060b,0xc305),
(92,0x2440742141bc04c0,0x10001),
(95,0x418401c0,0x1),
(100,0x602f031a6000003,0x3f),
(77,0x2008000e20192909a000000d010,0xa33f),
(99,0x100000000000480802085a0000,0x1e0),
(142,0x8210000082809000900000000000,0x10),
(146,0x2000000b04112000000,0x83),
(157,0xa100242009848500,0x801),
(116,0x100000000000048008849cc0000,0x780),
(87,0x108000008380000,0x20),
(83,0x83002321010c0701,0x1603),
(103,0x8100a12000000482,0xd2),
(148,0x300031041140,0x1),
(131,0x8300242000008700,0x81),
(143,0x8240600060008240,0x81),
(149,0x680020060042,0xa2),
(156,0x4008031000084000030,0x10f),
(151,0x104002600260000,0x80),
(125,0x910000160000484e185a581008,0x9feb3),
(108,0x8090b00000001100,0x61),
(4,0x48104100000440,0x20),
(44,0x4100601061900000,0x0),
(55,0xa630900000000608,0x261),
(19,0x8670b9406000074a,0x1c60a),
(37,0x300104108280000,0xc0),
(46,0x452004600000000,0x2),
(8,0x8214202020204202,0x5),
(13,0x8270602060200202,0x601),
(17,0x8202b829090c0603,0xa01),
(1,0x80000a010f0e0609,0x3303),
(2,0x100000000000d0000010c0101,0x1e3),
(9,0x80000000000000000804090c8108,0x387),
(11,0x99009100180000008100,0xf),
(15,0x830000000602,0x28),
(10,0x112060010b2e4000,0x51),
(12,0x832872890f0e0680,0x24180),
(0,0x400000000000000000081007ac90f0e0609,0x32303),
(5,0x1403600110460000,0x200)
]
private def exports8 : List (Nat × (Nat × Nat)) :=
  exportData8.map fun (i, bits, signs) => (i, decodeClause 144 bits signs)

private def stream9_0 : List Nat := [
0xde8f3b3adaa5ed1b3cd62b6b5a199f91e9628d97b51f5219945b9411a10b15c55343faee3d83d6a44e5e2d5063fe97ae71c6563ab775a3859ab1e939355b59e3983996506c3f888c95dfd6ef6c8d610e9b3ca5a3b2c78bd230c9ca561531b6958d79c3e21ccf4ca6e9243a969bb992823efebf5ace4ddfedeb6651cfb233245845886514e5d687a0cd79d0665419464e3954d756ee87fa33d63d2c9a9ac990858732858dd3c1ebb90a32a3592aa6b2687e7ad8e5af3d3f4f322191037c726b08b10a0c75314223d6aeec9a32864ac9a0cd87c43221145d98cafe42e62cdba8334a72928331ca34228a99af820f1a1bd3109be2580a04514516e66eeb477c14191f3d8a0cd8d0c72be0a0c8f9ec4686c2e68f1c8dbb8f8e5af387f4ee2d7c194c739dfe67c7bd4b08749b70fe400f5af8363899e6ad94dbd3109be4881a62899ebf8960ff8d08d0d75313d23d6bc6ca4,
0x12b15bc274ff0e81a385d5c1e91ab20a3ad9f59e57ed2525d669101af3d3910455e52c59d81fec443f85873d6f50e3fc667269d02978f99df2af2ae1d99051da24babf220d87d92991b26a118f9aaf1d99da1da91d91ea6d27376c46546c4bca310b1af387f4ee76f2a984187feb7abfa7092e8fbb43b33b11f34d664d63323956d52da1b66eac6f4fc52246557d288e7dfdb3cd81ae361fd3f7ec9539b2354c20c5edce7cccfd578ecced0ed49713693964eed9ae0979cfa4411a10b0441b4d1531100ffd6f57e8ed4e1078fd7765456a7b1535a3c9e3b1c88088371cb278ec7b1663ac9e04b4c880f48f623ff35d8880d311fc4011047e96b18ba355315841106bcf4f4d05a9843e92ec2df45e97f3a2ac6030443e446220220d22621a43e43ed754ca06cc55e51ffc7a9a64a1fd0e56f54c56d14e506d0e5dd09d32768c066b1439af387f4ede48315315fbff4e11f752750a62ca2,
0x2f1b29329a3da060434b9145b6691c8ef36e8a2ade13acce025374516ce6dc47690b9d33bc7e39123308a5ca2c726ba86e9b29b843669b0b91459514897c1145b0fe9e562a61063278ec78d077ae11d64e71f02d381d92477b0eae4d56ce614543fa083d669d6c954b247e13d1639a4f64ed1184686c133994b623746f6255156bcf4ec458e43f8aebd8a70958dc9e39b71b844065454b5ec31d34f272a519f1c4608eb1a1b1007ac7b0c7d6e3e7a53e94e0ebf3bf2bd89cbe921927e7b162f184c839c406988fe09a6c91f99f326a2036b7ac20ea3129a6d0904daf3d39144b9404415c452c44c283f8808abca3fe09ab784e9fe332e81a3a5eb9c77c356ab801a0a32757ee946a220d1cb253234233a643a96a09a97ae731e1c57917caf4af64e4a9f6a35d07a6b4136c1368cd80febc8be54191f826d82646a826d79e9efb1bcabb8f58f63282913978b5418ff960a5e7177c,
0x43aa021942d844019c5b4b3e9bc9e0a99dc8a9b4e5264a36edd9f6c3e51050c4ecb68b69af3d3c6859f3110fe162b7abc04e9fe3328f8e814b8ffbbe53355c4686f1efd326392b7abc04e9fe3334c4900e8027c06b3ed9ea6ee77ce6c5186477e99d43ff47234c374cd1c9a6dcc74ddd8646f877e9bff47234c374cd3d5b1c8ef9ce0eb0ca3d8ea3cb1c9ac746dd0b9e58f68e4d79e9ea610623418887f0b15bcffd7efd48fcd98d0d64afacd5b26dcec0ff858858d79e9efd3278ec79f43a4afefc8df0ea191a3407ed78e34586e13949c77d2e0152367c686b5e47209e729391a805fca5963f35e6c3fa7f3fbfa9841867e9ecba463b4d8f395d59c1b09633d54b8e4d4f92af1827bf88bb5e0e64c8d79b0fc65a11d436636694d926d530b1c7e6566869ec87e2648d0d79e9eea234228988b1c87f5bcff07ad0b30e6b0eca282641cca28b7278f1443f8ae3d6a44c9a,
0x1106bce1fd3ae114dd231132515b7d66ad964636e846b1488ec10844760e3e2e22f5889358f563ced037cecca3cd10ec57d46195b6f1f26fd12727d298afca2e8fc928775c2d79c3fa72b6adeaf013a7f8cca3e3a0666ffbbe53339f2da6bcf4e56cb68c44c943ffacd5b26dcc8cff84620d8a71f21ce4cb856208f09fc748bbac7f97729f16beb5af7418c918f0c1de960a1864e4a2056daf33283688fd6b2f91fd70b6fd38f930fae2a4477c1e3e77cea638d4bc93e94c4750c8d7e4c7a3f47b1dd62cc0b69af3d395b3113250febb8f60f58ca3975bbde2d3233fe832b4211a580e7053b3c717ce3cd5f18761d61456daf3c9ae232877c7ced0adb628a340b7e78949cdb8836ea63c3c322a664aade47e7fdbfa662a6d79e9f8f9392474854d8711c98d47b81e2a6d87f4f92539d4c20c31efcabf96e5c234647e3a8c948f9822df33cf678d831cb5d09cabc421eb8dcf2b6,
0x10b9721f01be4d64e2ed565b610926b5e7a79f0bf431622858452d799d6306167aedcf012c927192a1083707b12e3e4d713231b81945dc54b1be09def30e1069cf2289f693c4522ce44ed79e9c4a56d5bc89d157947607ff1d8887e6f59913a39c77c49a3e63d66aa62b6e6b13fce64e947472673074085d5b55c56263548a216bf7fe622618adb61f76276676876a4709b4740232a36ab8518a6625eafe4bb829fc698360935ba7a984182949aafdff9ce6aa174e1074ceaf1d99da11d91e9d53675746f4ea06f5b33ccfccc87949ad3ac60ede168e8781990ee0f4e089daf3d395b14d713113250ff83b73d6a1621e2aec1578c8cecd08d3f4ed056da89c56c56daf3d3bca71d8887f0b089db8e4c13ace3e4e4d42cdc0db9270f02df03707a6230813bde4f639e5a849946c89d3ac99859c55c398309daacb15b6bcf4e44054c52c28b685bf3c4a5d406dd4c71a8adab784e9ff47c,
0xb7896434d1b8df6fec3e3604609c09fc9f5da9156c3ee48454df559edee9339cc892f7f964bc780c4d051f09cd638b48b60b196b21545446221e6fe9a02df60011569e31ed833408fb133c60d351b0d84ec35f27d76a34db2d4fa88bc4a5dacec0d36c3e43cb81331ca4b8d7c9f43608bdcb6261f09c42862761a08dc558a921be1a0d58e9091516916c5aab60b6c34c340898341af3d3b792111e346e1ed3496f85fa3eb1cc4c5b05844548bc8bdbb7e1ce643b231b714c235183b02e360855e5623b33483b412e3472296e9eb7a311063328281b3cc3b09f085a3a2276bcf4e89ce794d7130a3113250fe7c26bb75e40dbab231f32e36bf1aa11a7ea321cfd87f4e8a4934938c95c7c963a37034a36e8e4c32a98418a626989d9fa7b0f52307a673d6d165a1699c4912f0f826b39fa919d80df1ca9c4a01dac1e9acb69a1b83ddc3d31d83c63de26b39e4502d12793f0e7e9e806ce53c64da,
0x14794b8740998e5518222d79e9c4a457947fd7154d0fdcf222ccd6f09d5ce1ce2f23be6dcf59fe3580125226ab55d358d5915b0e7ee9ed54ee28615c6394894b0931ff414b5774eac04991ba0a2b557e50dba71b81b651856056218eb5774ea4836c39c9d44982ec828a5cff9296bcf4ec8cc94e9846dbf1e7ccb8cbc9739d3ac248a3ce8e41088874097947888b53e13d13e85d088b5e7a773eb7b322754bd738440be4c9ce9e3f1e2cb09c9535221b673f643806e98f0356d19106bcf4ec8cc94e99fa8466cc8771e34d57c79ac2b9c39c5e45f2c78bd28f9391942a7829daa882917fe618e30e0306a84eafe57d0580444410878e7eb242581ff466c034daf3c9222075a24ad9139cf2dc4a5d406cc5d51499292738f926946dcc744558654c4278bb7ca61f5306506596698d51fc18bf28c86261a03b8f70de2a037f5b09af8e51a0dd3cf531453154c20c5f931de42828680f5,
0x279a78a3f03b0041b3175c649eeace8167b8d8433f4a933854a3d33c66423274690fcf512703fc2f98bd03bcba9a1fd911e91eb5e156c0f211cbdc9e3b1cd1b978993e9cbd79e9ce92fcabfc4837c3a8c52aee1fd1cf58f4a791d495e5ebcf4edf2fe4b8595abe42957ea62b29cf3b00d98bad9a6350de224db856ff1eeb1c90e606dbb64ad8875c636884634f2f5e4456304d44bc73850ca318282f90a8e01caa454d4d45176febcf4ec8d99ade13a39cc78b54adb5e7a774ee442c8c7395bcffd7f6adac1330f7695b7d46f0d3192b32274ffd753a4b1993a446f35e7a70de499416347dd308c6960649e1bc1a0ccd4a5960de693542a3789dca99ca3dca514b8b8de6d3132357e58daf3d39b70adfe56d99ade13a7febf39ca56d62438999d36a95b6bcf4e1b64a646c6a6cba6118d2c0d21d4a91113514342a6514d517b96c78700adb7ff4ec1b8286d,
0x3a843c9dd1ccb10f374f668850d093910e1834d2bb94c597b8050f374e3a8394a94a9832172e9be62a64401e65088b5e7a72b6a9ab34c9e3dea39e748526519511f9c88528afc9a0903a2ee7eb9e445488e7eceec88f48f5af080f5b9082b6d73ea6a776447ac7a407adde148439fb9515dd99b3437cbd4222d79e9d8ede5948c59b913a37cbd4ae08468a09b673f5e7a7a9841829e5c166b03d8646f8e10e15036f9dd1c6f1ff5e468068cd390e01cee3ee7392c1284b9970d0e1868379af387f4f3dc750d36541bc230a38a341ee0dba8ff5164e33384e040d833838b3f64164243f01e3e2f93c4a90379ab98675cfebe123fdacf84a81e78a3f15d7f13cd05634bfe1eed70e1bcb860dba8f719d2e67e75f091bcd1d48824e84c817e1eed67c2540f6e57f13cccecc697fc379af3d3e4f1cce8d00e90ea2fc99f4b98118603a9034084ab4233e4940fe8f0dc07,
0x138777e561b1eedf11250ea2fdaf02974a99d38515d15c17647c7287509d96c36b25c4e8288bbde4ec343e442b0f62b272a808898b616996905f8a2361f70e7108824c617c17e9c427628871257a276d79b058f03d6d138f0206926837073d0a3ce64aa8a88bd79d1e57758d9610650a7d8b42b8ff4d8c702724e4dd38e620c2174ee34c956548b8e534126c13922f6a6f2732720aa22a6c3e365b5a6f2732720aa2276f9c0a37979ce7c166b864444528795353ba3a0856f3fc64401e65104374ee2c89889d8b4ffaf2454c8a410c7475c5c5e203a086befe5454454d79e9e910e920f1fc6a4148709c885149c723a96a44ae1a26075113b5132bc9fed344e45462885c59c35eeb1fc899ae9d2c14bcbc807c5c9ccc74452c34b86454d87f6ba3653e452d79e9e910e922620f1fbf840610e472276e2d1961d45315ce34e7221c30654a5a9121d444cdc9e3c3e91298a0f1fc88,
0x15d1762d81446c3fb5b8713b6bce1fd396e5371661e4ca55adac661a6fb9d452e3ff0a86636bc9278ea09da4f0ae0bb0ae91991116716c066393c62198d1a2bc02b85985a6196276de4c688bc110068b4f330d80f3984ec2c82cc5112a96e51b0af6f099db326c5f09c90caa31a64ab4145c9bd79e9d5b9a69f1d4e3e79a3f081394598b38b605b85b9b0fa7b2680d81181a71a42b74e034ca2349da554e88545f28529c2772489a64ac5da08a2273a8d89db5e70fe9eaa0793fbf9c86f264d362718a2361f296ac4ca37c9de9c291c23064e8d1a093f5e49d1080751428271ee9c493e9c82a4e4cbc20b9dd09db5e7a7e3e4b1cd00ce8ea29887528ad386ecce5bb0222f4b8fce511310f13b1e63ae324a95012d316c4aab492702fc44daf387f4e07c362766f21e827295673a4e08c05fa7209db61f8825a6230276d79c3fa7b7b331e871f2436eb8c84cd6694c575d4dc844378c2917,
0x4170c926b0b2ee1718f0dbae321330de51d3d207b221062ef53d2f3888b1a94f9209a6750adc3709e9a91c90492917482d79b3237653414a261be34dc212fb2504f1767e29c2f0c9639a052c7523fa9a7a6a225fb47d2ac54952b4b1909521ca8fce510f4552be55914e14e6e3f5fb16e0e515c17614422272b394345154af9564538889b0fe3e467931a2444444d9dc3a8c807f9a319c48a266bcf4f776fb34666422428e3e4b0a5346045865303ccfd7806807517ec5703945102cdcac552be55914e0de6ddd1c6f2f38888a50f13d036eb8c84cd9118d4a7c8a48985e12aa655dec3fe7b8b33feb513ccab403b824e65dd21e2294494aaa7c2b8bb5bc2674fe0845f09c98d24e07597b93d35e7a71bc614a682981e22637c70826dc2836eb8c84cc4ec5e03309d02fd0ad384ee34e7292784eab05b8344571404b485b0379af3d38b32b734d9512787538f2dc2b82882f0d93cbc01a22dcd,
0xae0b616909bd8163d9f92f84f03a821028bd5e4ca8079cc1ee9e20dbac7c7f99f6c503a05f3a0822f01e731391a63dd5e4ca81b75c641fefdb3db99752138118611fb721b0716709e41ec9de5481cc9c90435e7a76144329dc3a8408c0842ae3cc947e0e936744e4d698f727c7bb59fb0229719f814b98ea7c8cf91f69cf41d422f6bcf4ec45c7c963a081d41d21a048d3331e861634e2e270dbae3213340152d0a0f1a9b32523e07b0f5367ebc0a029521d421a2d82885a65a425ced45f91113a11137ce0581410d87dcf2dbbf15a65abba774763e167b13996e4461b5c9515b62a47942339fba742ea689ca9dc2b6d73d26982c781d138f0206837073d09568e8a88bd8a91e508ce7ef9c0b8ac56ce7ebcf4fc39ad6e6c0f5982c44623502f1f250a396ef1bce9dea664df397acd4cf904d364379bcbe9b9fcbda98a68e5f2f74ee08e0c8209c935,
0xa709ca9322062d08182fd707a0761f813d2bbc2bc9128d69a808e105505a1688678ad0b89128bb16286cb6b4de81d248755a64f92b1598a103b0fddb8128f2dcf82e194096dde4d91174e838ef4b9370ef977af387f4ec294d103c6f84dccb4ee8ec781f0da732dc08c36b92a93c2b62ba83ace0cc1d4436579614137b0f97634fcf4662b6af22de8fc1d74178320bf2ea9f198d79c3fa771662229e3e49d41d234da103662eb8c94dd26ccfd4d8c781f0db21b2122423f471b5aec4954aa49e144137b02445d3a0e3bd2e4ca23f60553353764434e77473a84067f9a31a048700e45d4126671e702ae62f238ba89e522075e7a7614a6881e37c4449dd1d0430b1131a700493d929024dc2e31e1b75c642664be21c4f1719829c8f97852d8f03b8d03305385e0331a539922cd788510570331ba722626c36eb8c84cc5e03312aa7442a2fc85c56c275581a22dca02,
0x188a8f8b4ff90e316c7036034651ac0ab42227061eebce8f4b26226dacc4d84ce15ec14222d3cc60d9a7d68e438ff68cc42359c3a4823fd3ba3cd801dcfc6c1eeafc82fd6fd309066361f6d40f14d471b5aa6e7ebcf4ec45668845c7c9bf48deaf8afec4689fcebf07fb61f19803c7a5e55dd6360ff5e774dc19c0944d131b9cf82fd6fc255ae006635e75f995140c65062522e7eb6ac5579914d6043dd5f905faa6b2662690b90ff6bcf4e4c91f328c962227255a15424854841e8b8f76bcf4f360c45669c7c9bf43a43d61ad374e443d30ed088df1248ea21f174ad039c99a756c944e58331af3d3a0c30a149a247d31d88a77479de81f396e67d03d2ad232bc670337fa262e234feac1039e072c370728e7999da7293509c89924c8b407289b4c65a62bc81d1641544f226f53393608d872939b97b3613590308c4181d906c22d9bef0ec900e2d0c8644e44c95bd1f,
0x9547c2b6a7090c63cdd1992d32d249f0d50cb1146d729cb050985c7d88496e9b7a8f0a896ca17d19882cca0de6441134ee8e510538570bc90fb9c14fa7810e4c5bc924919799172d0384368d78cc6d8642316f6dc30f60ea26e2ac0bd0af50d2a93527616869a219f48762d15c694c7d1a214e6ee442e999664ea5ca66492764c0a3bb8af223f60b14e404a24d760c1446bcf4f668de4c454ddc7c9934c08afe4222943c846af8226d79e9d851060a67d2078d10cf98f232acc447093b67e13e044a34bc0de6bcf4e7ad3b311ab1162b34221471f24a61ec57ddbf614a445e23aa4ad08a3ed3afcaf6b962708d860331af387f4f02e085b77e135edc09889478f937e962c7ad3351331934afc1bca068fc8819335c40ebcf4f02331e72dc7f80f7957758d844df5bf462214e77474cc3707328c5a7fc8718b6381b061e5c82ae2ad51b0ae31c9b103af3d39e00d43707328c9,
0x373b461cae446e67c9b01248ee8fde53a856e1e2dcebcf4ecc8c294d093299f26c033e63947232ad288c449d867147955ff3b8858496e64a0ee25e5d8b142cdcaac154545672baf3d38cc39e0785e0a354538c298717759203783fa38f662d64bfe43853360726c0a86a5f21ee85f5e63d86507f87c1cd805390e01848f66e101960f66bcf4ec456688448791bd5f108c379af3d3de537930a53414c0f4fa1a219f64831e46559888e12e1a774749a7261b6117971fb675e4d0ce31f264272908fc8f615b26815e4248d85924f86ab6bf23e4c90bddd5e563661c0f759324942faf3d3d3830a53449957e525393e86886f98acc71e6a08c3c9dd1f19b08bcb3958fdb3af26c2206711cafc8f61ae3d40d50fe3ac2e4904ad7f2824dd48cab42653217d87cf4aef0af31630ba8086a8b20ad36b93e1661545a01aad4d094c1641aad79c3fa72489de50c7dd677e7f7e13504614418,
0x1a785fcf085b903a9ca718506ab0e2eea8e4dc172430b120866065a969c98b79232f324893385d85e05915614fb6687a0355b60432c78d47198a5a7262de48c4928bc910f724c6461965cf3ae0c6322092b734c65b78f0f32c198d7986e0e7a065147c5ac97fc8752d6383930f74350cb6bccf0037073d0328a3e2d64bfe43a96b1c0c58d18d830f2b0134209073aa189bd79e9eb9af2ab398529a0a4d118a98ec4547c66c229c2d9a3f57932a21956f29e0b8615fd2ad226913783b92a9352672760be29f5e70fe9cf012d98506603707854fdcf315b4991324df3610e5136a7e56908d20a39bcdad13a558af2cc96986594fbcb6c0a38198d79c3fa7248264f9a9d73caf9fdfbfd9ff5b285d223f57424f1a41895dd6f4de14e1d46d689d374b30b4c32ca7d1c28a84de236e575e70fe9cf31821b7582e326161336e4a7299108985207a7d28e570a2e04e0d79c904918d38d3bf21b856e,
0x1ba7311add621457f397d29ec4c47dc4346d448b125676b2529761b9a47c991cc1372ad88e07c280939a398b50e3ede256306a367bb353a9f4f5a6698262358110c7b40ed6e669833607ad5346235e3d71649b824703d3bd4cc9be42faf3d3b3530a31f2599f03b97d23a4ae084684881d7dc424aa4ec3a5a9fe7b9dc96d9ea2d16a15a22329f5e7a75d084b7534c95817d23a484684881d79e9e77a062c3c96a5dea7493c11fd9dec17a16d16046d23222311c13402a348564569258b348b471d7d40ebce1fd3b6a5fca77702a77042dbbdc0947723fa3ccb42e1782e1d58b62a30a53435c61140f52d1be3efb3af26547135cfcddec5742e2ed7958a94b45bce4d0bebcf4ee2cc44ca07b07acc294d14e17497a0dfa08c2269ce6bc9951c4d73f22edaf3d3f1f25781ba8d70ca3f3778ea9f69a0c5e45dd42faf3d3b1162b58b41773af3,
0x1af387f4e8515a8fa4e4c748e551bd08d2d9b3d85d4e7ac7b07a50b8fbafcea5a061bab153cb7b04a89e7b28d899133a7513707797414faf3d3988d60610a0e9042fb87739614a682567b18e8df18f17b0e8da892979291f2644dc1f0268238539e34cc42d4fb92ca7dcaec4f017a16d6cc89212ba058088d891762b22b41906e0e94a494fb0f93c13f14543a0bb6bcf4f5b3d699a60988d442fbc0c30a53412a748c7c964989ef62977aee530920236a3ebb13c19283e04d04705e85b5b32241a484ae802a58125888d46c5645698985c641b83a529285f61f2782a86185f6019181189a5d9ec3f0bc08fec88f4af0b666b0c94e4d5bce548dce60e6503b0ff1eb88dc1237a69da72624872a4dc7301f042b9a56f2596cf5e70fe9d88b8f935c46e091b9340ececd2f523db15042e814b8850ef8e7d03af3d3a46c294d1fbd99e91ec55b3ade13985d64ed57e964e68e65b3,
0xbf29f61fdae0f58485f5e70fe9d44a5c09850ca1c1acd20f79d0b885144c2148adceece34367b0fece9b1d61712372672a730dcdea47b6276256cf69a28aa099ff90067cdcee9f67b93d63d84187ae63e3e2148e9129719fb3dd99eb1ec56d8f8fcfa1e954b3adf93426e774e6235818428a627dc43890d09b3d79e9d4e5bf3f0f03a1086a9998d2836eac294d04553494dd4d8c79f43da4df7b0e974c58c903d8588f97811fa026be63ac94b8cbb1760b609716296385f94fb5c46e11a0a753ee9d4e7ac7b15b63cf49d7e6d08dd4d3f2a0c47b29f74e623542885c53dea66443894964a7d880a6853ebce1fd39144a098ac0b8238128a9d88a5631ca65aeea1703bc7c9370538fe8f32d84d15c7b07a4dd50ba9675d9c7b2595ec29f6063ca6dd0b87a58a84adec09e7b28d899133a75137077974367aa7a6c75d98d4f5a282b75bc964a7,
0xd9ef1f254e3fa3c2fb32df9f8666d1b8bb47b41d31e1b7560e3561947253157ea7d79e9d8529a18f3e868d4c57e55fcb723f25945c4f074c7d2dd46818243cb87be74181b1a0e521e1d4bc455894a17e176d87ebb298a3710e2a52e1edd01df3028d01cf8cb28b91091c725e330637d79e9e7727798529a31fbcac7afd1f127a9741427f7ce84e546f074c786dd46825c0688b7280a908752528b605f961237d87fc5239d272421e96a3dcf74c11351394aa3a83949cd2709d42fd1b8af2a0b085745b0584b551beee7662edb3d8d03d690063eb792c85db4a466217dd9c683a4438a95dc7ad4b861d2233e5cb67b5b9b0dcebcf4e54d478d0614a68aee3d663d4b56d8f9dcbd89f43d2f2b5e3a92b459b3d79e9d4eefdcecfcfc3c0e3366661aa8420dbab0a5342141e353631e7d0f693b0df73463a481ec2cc64a5de00d047c812e3a02d4cb60752174e01b0584582,
0x2119d2a714e43ab2869ab58f27fac25f2b2cc3cdcebcf8f930f32836e83915ce3fa399639f69bacd0f4043d3cc9e65fa2451e0186e7d79c3fa753b110fdce5b12ce7b351292ddc0aa61c1af3b7399bbac8839c74077c73e53e96fe749048274e080a6914e4ce5956db9d87dcea252e05530e08e0d79d1becf733602755e120ce7d79e9d88a73d9dd20fe8e53361b7dc8bb6e77168db8c9beb15c2edaf3d39168e6dc7cdb913aadeccddd2493861ce5ce68dd24ec4406acd40be58f16044c8a311bea484233a5c305348a90e27672630e431a6ac40ff46cbe44c98789b899ca5c2f1b9d9cddf84c6ddb364a7607fd6f50e39eb69d51cfaf387f4fc7c936e77ce6a2530f70261432870683de729c7f4732c53ed3759a087334d89209151bce5895d5b39329f606f895f81d79e9e054ec45b3e1ee6075e7a764aade47e6fdff39c47441477c740ab8,
0x39829cf4a641ca8910f19c988fa0f3ac91a660c276a48056c59c55c598b3ca7d1acd25374b94c842ec398e1be73a9c5985713593788e14fa3e14449ace7d53e4c10d21f0c722416a0ce76d4fa8b5892d453ebcf4f02a792d656166a0a5851cf5343fdcd1cf3d313aadeccdce52f1963be3fe37e3e43acb29787903ba7bca749ee3764e176414afcb1a51237d0dc1cc5a912445db61fd39352923a63a53a139f20a3fea5c9f2668df59299187f8b7846748a71bf4e97b1e2cb2554ee54d3b05eba7af387f4fd31fb9239333febe3b791e52294e5ba416083ab9544e39761e39b28f39c74f4c48cb004ff5ad1be9e44eb33738bc86591bbfe43993ad28f3b794e930d938d58071bec3f889e2c94c8c3fc2ed08ce990ea5aad63faf932461e1e6cb2b08f3af3d38948b4736e3e6dc89d56f664e72e708817c993b0f1d36594b5b9d79c3fa7c44f1296466f2a40,
0x651394e287ba0a2ce2cc81a4cc18459e5881949ce9b84f63d34ed39a3986e67299c2e5c86fa374f8d01cb2aa716e747525a938a558df5e61b83a7f539ca78c8821d41be2ce2cc4d626a954611389678aba73aeb0e09fab699078c72681a9a44d648e5518483ce51671571662cf6e75e7a712c55780f49d61c095b7c3a413d7e9613d946d34cf4d3b4e68e6132156c99b9311f41e759234cc9ca184954b38ab8b3167ba7af387f4ea7739e436ea850845625d33a4dac8c06c2bf9ca7016cdc19fa7b36ea7d3cc3d0db9e75e7a7b12739d257f7e4c75d33d7268f412711f836ea34027c949a4a6e3cd867bbc07d421a17e17c45a2d82d6c3f4f4dc1e9a7b1658f3bc7c9f594b3e305990870dbadf83ff09e6929b86825c32519fac31e825c3dde028a17610d0bf22d2c716c74f4c4f3210b6ee7d79c3fa7128262a6e0c1adb335be1d257e27bf24b29eca367a69da9a6734c94,
0x2321167d6c1b743157971c36c298512d644675c136f5888dc85749355ab1fd75c904d506f5e7a744ca7b7adc36e6144187607ff1ca5ff654a9a92012cecdea77af3d3a9d8523e1b57ef894faf3716c9e39944671a541e3fd39a49dd1cef0bc7f7a6e292413ba3d6e10edd4a73d65c8cb23d80563e57488582af5fc9dd891e411f9d44a7a477da6eb34cc8861712cba7af3d394c9006d8ea7e3f4e8e43b756dcf58f658ba4437ae667767cd129f6cd266303a1736f7a8ccd1ec9310dea7347767cd174f74ea741853ed4d4ee8e43edcf535864ad9b9356f0962b2007a4e6556ce601bd79c3fa7c9e39a529e77476ea21da7b73d7a693d5d08fc7495bc274b20ded64603604553b09fc5b1f037053eee4b691ce53e6801b3da661bd8de20a8a7b9549a9742729d49c037d39dc005d88df5e6d3b2d55b70724c5c447e5d8,
0x2f603b82b1b5fe33e8fb774fb2a3d0d76ed7e0ea3d319dbb6fb764d62b057c8a7a7d4b9a4f1dcb420d26526d188b31f226b12b37f5e7a7bb66a6f23d6d0d96e6339d425c1d03feea8ea0861574dfd79c3fa7ba408fbfafe2277ede5775215b9480ebce9ce74e48e28a573c7007289a0a3e31a2fe7021ac1dcf9ca8b581afcbfc2c95be668dc866d5babf17a9ae3e97a8efbae211513f56548cc682c3cbbdc4272c70459d8324703af3d3e203022cf108bfc2c94cd1b915fbf091813c5ccf9126b8b887ba3fcd311c6a68f2d39ecd1b1251b0f20f512625840c46a0859f9bf198158818e8e028e29e2fb7f4232aa93c8ce96716216b23140e96015f17a23237f5e7a771667fd6dfbb8144bad4e6dcffe3d4d0fe8e43edcf564a34c358ade9d80c4eb327381b513fd5a47f0b5944a44d56aba632c4ce35b02534d925debce1fd38a0225d75b9b7,
0x7ff1e8f09d1f5ea3581f809f518735f0baf3d3ddd6e6b0766a91b99d247f6ee8e1b53afc12c0f5b9dd2400dea27c774c0ea1af5f26bcef21553c55d3aa51f6ee498168341bdd3dd9eb33f415274bc53e8fcc54f472581eb6be13bbcb0b37effd3a51f5e7076ecfdc8d241aa51f8347dbb30e6bb3c7a44fbd60faf3d3d1ce90cb7b0be135a3eddafc7a4169844b03d6e9317c2922f202cf30e53b5f5e810fc0cad458ea93bd4f0a7d79e9eede01327449591da9f5e7a78cb7e139778dc1afafa62aff230ed05aebb33abc6b37f5be4b03d6d4f7f54c575d5fb7f47e62a753edde86119eb85091b3e7af3d3c6676a7c935ac9e8abe0c2cf28dfbfe948a7d79c3fa71ffbf87ce2944d4c0dd90b96757b8c6d5f92e4fadc560b1206a972945016165ee5f0f2b5f8ec1ca7d79d1f24d6b2767cef5e7a7a62,
0x1ad2f445c9747d79e9f0a63b31f9ad2f545c9607c9e77456165f07fdbf1ca524ef5e7a7aa267e4f4b9130ed2f22faf3d3dd8ff2698a17abf0ed27ccf6717308aba0b35c4e02cfbd583bd3b3d87f4f417bd4e4b91835fe0fe9d1fb22b057aa4f9ab358794779838731da24856c50e18413ed17f34c52e57f86ad5f8774e9058bec3fafb763e53e40f40ed2655360bab16cf5e7a7bbadcd6872bb355ec1da3715969e8e91ae0b754917e0a3edde164adfd08a17cd06b87558426febceedbeffe3d1f8755a482fd2680677750d7f4e6eeafa193b3d8601693dea27cef21553c55d3aa37f5e7777b861c760d7f7f8f2767b0c02d27bd50a84fe9ebce8f09c7951f6b9ad18700e8faf36ff0eab0845f9df275f226b4660d79b9871d85161793b7f6eeeba98ae677d21cf326e5feb1e0983a21e6f25d6d817e6df,
0xf3a3f0eaadb49a539ddd4326475f3b63e9212f93f8c0e75c97d87f4f77dfb925159f4c5d36184bcdc16f7bd5d677a874ae7527544bedda4f7341a53ebcf4f77331545377530667e4e7bf1a5e3714ee7a677af387f4f77479db1f5b53ba864ebe44d6b0abd01b7125dea93af909ed79de42a4ae752754a3ebcf4f084623fcaef265259e064f17abd150c0c39ae2742a4a0f2e175e7a73b9d24210ff2bbc92e2ea7d998313ba9f5ebd13bd87f4f7605a3bb071dfeec53ba4801ecf0a770dba85ea27c773bc85495cea4ea947d79e9cc47ebe1855eabce4e4b8bb3ce91859d435e274a44a085ac2ec3fa7bb7fecabf08540b7526567549de4ae13edda4f738ed2b22faf3aa267e4f853ba9f5ebd1b3d311faf53f41970baf3d3ddd6e6acd565b9a1553d1d23aa3a855d4ef5e719a3cecef7f593af,
0xeb9bbb2b3caf1ce635e6f499454fb15ff93082c3f425a13d3315987612fb0fdd92c0f498ef945e9ecd337573e74413c1657e8554389fe5a544fb575424ea95feba3316959de3f83f2a789f6edb76c18e0c2d399ef62a1549809e4dcac4a8036db3d6bcdd7bba7af387f4e97539dc3723afc9715e8a482581d7cafeb276be2f0b068469470364c5a8e1d850682c552ba959de4bec8a4bd2682650e76175e70fe9eecc47e9764c91c95eaa482581e931df28ac2cbe1158be15f762b7f4f09408d8ea9657e03a86bd6ae7ce88e91d32341b2aa85061ce4bee9dd32e11aa1330743a7ba7bb4a482cb2bfe7512284e04d126185dbb65613ce99d82af2779f829e1d5277af3d3ddb8b149d224f1da5cd697a80496efccad4987f4bedddceb8a1e4b6564ac0182d2325f4c01beec8976febcf4f77a18467ae1426f241a19c7f0b97b88d947d
]

private def stream9_1 : List Nat := [
0x361fbb91a2d0f6414e085565f29fa52ab12591a0d90d80d754129c0a30c527f2c75ce8fe530346384e4a81da8db2c32d41020c91692282c75ff62ac4fd09b95895006dabfd79dd92c0f93d17a7b3afc4f9de42aa78aba754d9ed2b4b62ac5e1abfd79d7faf91750c935a9daf52f40fe77b760725b4e774980ba29a44fdcba58598affa0253a24e0b4f13bd87cea0fb9d8126ec54f0854ea9575b9d9b8ceeb3bc7a54f10574e9a696c56bc162c49b9ac937073a5e9328d3b0fda03fd795d510a9d4963af3d3b0a52ac2d7919dd4f48d3b771da4ecacd3dd3ddd311dd27b9c7627311fb771ee2f5077c787d2e1ab1d351407d3770c2ccac7e9e57ecb944a088669bca0db0e757eaf85d7faaa0ac42c0488994d3d8b481a5381ccaff5e777732581d2b20a6a802cad0f3fe4e27dbb4bd55b7084a73bba86be47258629201627,
0x1701cdb069f7a77af3bb36a4bcee8e7a986fe17b51dd0c239066f7b2b82d1f5e70fe9fc6a8a9d9f21ed20befd1d7a9bbb2b8564bf1c32f2967a187ca67c270bda390e0dbf35ea848141727b6a3edeb705b317a76bda7f09dee9fe65ba500660b95a5f5e777476f94b7631f5b4bcedd4324c60d687ee4ca7afc17b93fd14d262c079bc616cc4f58b7f57a1721b669d25e1f1a726abb3d9ebce1fc9e970c600f0b78262b7750f3aa1830b32f3a97bdff15754402b2e77adcebcd861068ff9381de09bb8d32ada9edb73096c732aff5e7a7bb3a23bc7693dccc47e62d764630ff6bc3cfd0e9bd33bd79dda5dd9276dbaac2129ceeea123afc9618a4805ecdbb97a8ebbc793ce6516bf13d633761662c9812d2af2b30ec25f61f9de42aa7875275458eba6bf6bcdcfd1859ffaff6bfc5a4fbae062c6bfd87dd4bdeea87e903ce9,
0x5152b6fdfea8e9a31a28761bfb684d1838c3b0a109a02f8275b0fe9c33053c64a473e746744c8f74f771ddb423907695b9333e8b56cbe07e5d9bcfa745a92d08721a3a73b0fe9d2a2f3053e4a7a752758756dcec3f76697f0039eb43090027a3d7657c1fe755b94786fdfe89c08d2ce69d75482d5d53a21837fb9dd3a545e60b08497997a1834eddcecb7eb9a7675a47a9877dd834fc4ead57437b2e767d28ed3bd87eee3b75808bab55d0de69d1f66b48f5472bee0ef06b071bb9a489a2f2a3890c2d1e968e34ee9d2a2a8af252b8069d87eec673bd98cfdfb3f7bad23d4c3bee4802913ce991e9fff5ece3874ee81f91f810a9d520faab277ba74a8a7a6cecf61fbb8eee7dfd0c6de57cbd5110e8f4f68d7f4fbe7e93bd79dd8a154e23653925dc991aa76eb0bd4ead79aba5f03e4a281cd792fbd72dd1a9d61d5aae9831beadb8b79730a4a,
0x34f705bba6ee140d714803ff557e273bb934d55b6798934c17582ae53fa06e8247b8ddcb914b9ef0167deb755819019c997121d23015817c22b1a75e748c6cdfb29bd773b3b24a86660c5d4f68d3a95890105eab774ef74f35e1d6cf5982338fc0a97750c9318d7c8dea533b3f4b42a726586b88686bb94b8948ffb50329ab48a1381343524980e40e345d34b8297d87f4f7765b9ced2b8434b9068696eea7bfefc47f8eacea53bd34cae6d8ffb5032bfd5c21f133955cd3b0fe9fc683dfba752d2f13023b1f91af0b9eb7fa930a7832dcd1f24461a761fbbb2f05d51b211d7dd38d4a96cad7aba935ca4ff1ff62b772051d452e44dff068fc96fd5544d099048839c6acef6ee98927b9c5d28b8221a46a4ea5c67a5f5e7a7bb6fb26686118509069011eb8c47f47750c94b98c3966be4676bd469dc81cf57f077c9ce46275797fc5f0,
0x13526013687015886213f09bd74e59a5c930aac2661c04da4fc188184deabf523c34679471876148148aa0060860b61fbb49d873ab018eb0420b5bab3a923021d3065f05608ac2edb0fbaa415d49bb8eba0308416b43a4602b02f8468ed76260585c04c213abfa52e73ebc8640cf89ebcf4e6b513ed6374ae10d2e73ecf5e489ebcf4f7693dcd071c5afafe7eecb33757f48df74f76338fcc617aa475f7a94f6b45b508a9945a2cb734ae10bfd41a1382640e7268345754ea074157862058142bb5dd3a5053a0845a35e70fe9eedc98a727a5c32c9a3fa2f11f253c55b3a924f7396c7563f475aed48d06c86b95294e0923b5d75c4d44c61d4ed761f754752899eb415bba31b334b913d79e9c671f98c4cc2f548ebc9313a5b4d95b273fc62c1a3f24983581340e726444f5e7a7bb3a449ee67e87d8d7348161724ac1317541bfa52e4e4500d999e5260c69,
0x1b897e0c0245a160377548c6b4a185687cf78c96bfb664fec391beb8b0c252e42efec69d13e4ba85240c21a79f8c68ddc4960718ea7810c1a3fd13639c99c3ac4dcbe427d75482d5d1ec1e93a9fe3160d09b1ce2486b218ed4ca4c897e26f5e70fe9f27a5c6f28581fc7bfa1e184d87cc47e630bd5af912581da6cad4ba4c348858b4f1008ea8ea469d82c7e4aaa9301ce2684c834ebcf4f774c493dccfd1ae308e2cdc69354139805d91fdd7337f413ebcf4e037a9fc4f99c3209f4d33b82c327bc927b4b914b8ebaf8d634ebccc47f7646935472601bd44eddc7b9d5ab646c730732184d7ec9d9a76ecd392ea1136dd56662109825fbacddfd29739f3303207f80cd3a45b033b526d074b78615e0d061227b0fdda4ef0cc39d580c7582105add59d49182c80be0be915916067866b0616b96a876057d17682c18426c9b07613509bd18426c,
0xb882441c628613ebce1fd3dd98fbfafbf81af06f1dcc60940808f257e9f56c98c1b753c00ebe3ba2ca5f15f306f6a81d024424851828638c95955b8baf387f4ede4951545e3dffd6c652984b81d789eabf7c497dbb6f89e09f266a912f1363c4edbaac210cd1a70b9d4326920611c9a8acf77c8dcd3806f519482c89219c19e19626ea781826ee25bd126c3c37970d30389a9bfb4b3f425b77755ff6904f9360cf6c3e4dc33c32d308e7c32db0fdda67aa11f7f5ff1c3e74eaa481a6ee37c1392e0adb4d86b21683c0fdc7606dacafcca744d433daff555526039c2c04d4a04bd50519cd03c2ceb866b4f1a24aca89a89c86d950065b6ed27b9b0e1fa755ae3258b4e6156cfa18194e82edda8ca6b995ca3ef39b0c96bfa46eeac54fc6fb774c493dccfd0fb1ae32469293fc2f1b99630e5243ffaa69cf5875cbd5ef32a75c0c80c5acb890e9180ab8d3af3bb,
0x1a7bb66a640b1be414b772f565739b1f8f92f294a0cf81924b7ef9597a0d4f2cfa44f3f43f27c6e282e2c4a44b3ba789a8e40b3db1345582bb0b913f14a2bf7174a40a695c9b187d227b76e757b43b51d91ddcda6a454b05c9baca9ed87e0a687e95e1b187d283af3d3ddd4f2cc76721029c1a8e28d1380b93db2cec3f7741300372a5acc763e335e9718234313306e0d470941ed8a00a695d15c07d16762647c0ba9144f61fd3a8e1283db4b113e13d40e27af3d3b18706d555504e197dbb89fa44f3f23f46bbe65d92ae4f77f6f934ddc90c53c5792fab65779fec2cdf89cc3c1ac1c26824451c55ebcf4f774ecd75b3640792fad8e3b49d5653af913ca5c0ebb2b65ea71aa38355ec4e4f77f6f934ddc53c53f9d33fd859bf139874e8f25f56ce0e60d13429528e0e4536aa913d79e9eefd6521bd5131825056c06f25f56cc0053c4774b7cc6a8,
0x514068f3f9951c72b12ab18b0e30db0d92a07a50a9ef0bf2d30f043968c8fdba29def2b3d9ff598b1852ab55eae07210aaee1d015b071a9d22b0342c0abc2c499098c19829d73de17e4cf0f168d27ee9e4f77dae65d41e3bfc6ca92185ae2154aa02e8858894143955862a83af3d3ddc7693a626306a8b881c6930a8ca6e4fdbb400620f49d371c07490efebcf4e65d765c77f9ad30b00d0473aaa953aa21d0066858057aae1b69b574494515a0ec3fa77b44ca6a8a56ba29def2b3f5773e9683a67ba155dc3a028653a4162b038f785f933c3c5a35076eecaff9d330b3fdbfa1db7f44cc2c86192ffabd498c52419748d15ae648abd79e9eedbe9764c84613c142d0a0d3d70ce3f55acc9eefb772f565739f1f24a61e6dd4a144d4c074c1924c777b0d3f4b300e4fc9aef549297650f80357a9c7f030dac27e36c4a8490a6c364a384d02f0f70410400418885010b3af3,
0x1f8acb684dfd87eedf311b1201cc892e6149d66ce806573e356ba24247263f0b2b955c55a155332c548e40e31ee26950dbfaf387f4f76dd8c7d6d1ea73bba8649ad39337cff45618059fd3a93aa2575064f40049e5d0126efb48fd87dafefcbaf512c0eff44684dd07cd6498c39d27ec3efbba942d3ddd526edf9de7d8620f7af512c0f4ac56aa7a57cce55558e60469180e684db9c5075e70fddd2e64ec34fa007858cd39536dcc17a20a35f4fafc167f4cb0ea515754c086febce1fbb19d574b8ef87f4782d273faa62abd4ba864dee2f555d1ad12c0eea9457fa5f02347e48ad6a8fd87eedbe8094123427047bbe27a4e3b3a6a72a62a787607fc55d431c32e4925aabc19a56c76481a4cc1881d856647ebcc9b9ae65dc77f9ad30b49f4e5c2be152654ea1975561c6478e72b10b00af26d23f5aa931932833051603ae47a3f6ec4f8ed6397dbb8b0724,
0x855af2dda75febcf4f76c7d6d1b18c2aadbbdc19aa96f89f2e74de913cfd32faf3879ff2713ebcf8f8b01e4ebdc4b6ee55dca3443450e765f74ed77b432ee3e2e930ca9d432ef98d5039ca244e44e8aaca60364dfd79e9eedbc18692e8f13e4ce662e9ddb336bbbe1fccbb8bc77f9f637d8fad9ad3930c939855b3e860623940612d7abde7f5692e22f846047ec3f77658eab9dae2123a839f55d4c23a03aa51d3fd7176edbf0b90240521d07d960fd5fe1e1a2cad42040f7e33f21cd06e19a49278be24651a2546fe8d70d80d927129b5400b20e774f70cd24490a94a382bc2f0ac141d79c3f76df5e4e1b6eaa6b4b8cc1726810a08c93a83983951f960676a2ec3048f0469744ff5570e80dfd87eeecb1d5737d675275493f5e70fddd560406499e6cd4c4e610572acaf033def105ec5f08c141dbb19d78a6622b556fa4f4c47f4ea157557754756424,
0xedbf430a3eddb353764566a5260147f7b1c1693b715313be459e2f513d8faf3d3a0d0cf084cf997bdc83a75c65bfccd9f79fcc302f841d8ec7d632356f2cef415309959df2267579de3bfd7c32fb77472dd06aeb817237ad1f6108c40adb67c3e482b7765337f4b947d79e9eeecb73a6242a750c9f7d5d18c3aa48c9737743d36b29bfd1e07adb1ebe062eb2487f13bd4abef99c1a50837f52e1bb1de5268c8fdd3ddacbda3dd1f08c278285a141a4046ec7ae19f2fcbaf301c97494ef87f6f9f055eae1d11d192911ca5da0b1dd1d2ed3fd2cee9daf76465dc77fb0b51dbfefabaf81ef5e7b2940dfd87dbf7705bb9623937ee8c95ba239355c39560659022022e17237f6ec4f8ed0a8b7d79e9dae65cc614e4dfe17e86fee9eee002f6f1d6cc949684cb0390dffa52b52a01afc95bdea4d4769bac3a816f574ead47dbb8b48,
0x1838c45284f8385f0a29abdab150c197aae9deea96e147035ca80a744a9daec1a13714c491daebcf4f99aeb316ae860295b7683493433b6eecb2ec1de913dea92b0528ffaf3499355cd3b0fe9c7e11f7f5feffd6cac7e99701916bc1d8c8d58a7cb053264fb2f5803bea0a0a851052051a4ea1995e0a63631b29214adafdbb98400ebacba10f77b2b24a00f958c8d3b7660107f7dd85e4d20b49db88de1df237a89f3bcdd47e5977583ea0d0cf57838cbac6335f9a7279f915f0656a2cef3191a761fbb08fbf4c51d8777b0f546934eae02ef3bd63b0fe9eec0f0534b077a5b89df6e0364464a9caa50cc2942e9274af0531b18d9491a759e674efb7064c6caa08d3b4b81dd3164af52eb01ebfd6d48abd4bbdc7bcedd96f0705a4f7ad3148c1f5e7a7a6841a19c7f07176095915cbc668f99c7132b00c89ab414ce9761df07d,
0x1b2b977c7cd43eff74f76631293e0ebefdbb19f022cd4d9fa9f133c7a44ff2dea6f9fb916fe961277aa838d9326aa5fbd978b961e68b6a8283ebcf4f7dd23c748d98bf7fb7765d0bfee2deb6788cc303fc23af3d3dd9144bdab6b79316ee5de3cabb27fbad8f9357b296166fdffcccfe1130d2d92d04f63ec3e11f7f5ff1efdaeb21b9ab20237c076e8c9d459228fc85bcef41e12b04761fd3dd845659e1bb1b5b2fa44f295de66a64e5fc6cc880dbff29f11bc2fb25b24fa37aa638d9326aa4c7d8866c04dc26863ee9eedbec763eb70729348ffdea7ed506aeb8b742a05dda62d1c6ff75786c18a1df415abca38c9294aaa916ca3b725401446febcf4e7f9765128c5d7e67058bd16e40738f5b522894fabb5d79e9eeeec2f26905a4e748ea192bd46300791d7f6affcb98ba9f94ef52b6ecc5f2e6742085469dbb330,
0x10e1142a36fec073c45465948cc289af3d3dd8cfeb7b432e61a894cbdd927dbfa9cccb732ae7e45959a60b3fa58eddb7d62330a73bba80a246e2796e8655740b75448c4ba77b7f61fd3b5fdff1c3e74e64e91bb2318786c1856a6c028e37dbbbd8a27beae8c61d535e918c300b144dbb2dd0aa41bd2289af3d3dd988feeca251639760ef489ec9c92522ef3a436e03e2f0558edddecd3af7509169b2709f3bc5bb0755d55dfeea89f48c4ba05fd562ddcffb7e944cd061ac740e6c17cd74cd684dd5095194dac75e7a7bb3a48ee2ec9c924d9fafa40f86887234edd9144adab1ff6ddccaf0d7156ef617abde8587f5e963eb7d8ec7dbb30030a6fb1ff6a73bba848b2709e5bca055d3aa7ef5e70fe9cc47ffb894cbac6326975482dec1d23a848ba932716ffbdbbafe91d7b2734c4f94034ef6ac71fb1f63f1d707,
0x6f086826863ec3f7707fd8458e8111f9dc4323ba1502dd40c4d392ea4ea8b130a6f040063e779221de5b3ea3d814420a22de110e28bfdebce1fd3baba82c4d22e8fa0600631094ff9de29c1874d2d981852511df02513c46835d51ca7ca802f4b1dbb3f23f8b9bf50ba6c1b48d2e778fe0fc9fa963a628661af34ec4a5d96be457c8c74673be77b753ff2eb11fc7f6eecbe913cfd3bfd6ec297b463980189df5f238ecbe4c7dbb08deeb6f1c77c76862d9faa9d2312ebd211d6ec297b430063989dfbf9108eddb3e1df045decf1e913cfd18fa4512f6adac272ef5d93fff6f68de1c2dd8c2d5b778bcb365496ffbdbb1fb775e7f652dd8c2d5bbdbfe693b4404d7c8b668b29697427fef6ee3e61d93522cf058de913cfd3f7b76d783feca5bb18edf6f032eadbff8eb13ba9dd424f40441a059fd7bd7a85108288b896,
0x92814e9216ea145d92d95ea31840491d7d2d8f9260b14a3f2e0ba955dd52b5830b0023458d3f2a91200a40a32b30a212b1411462c070774f1baae298144dd394b1523ed63b473fa82cb8426e4c091383affbf53aa21855d3676ee3b49ee61da0b31f52e55e38af7b76984cf893b7effd3125c52e3354654164bac347503fcb98eddded3099f1bb0508169394e6d2e0df1b2ffb3566f44ada915bb98eeb08e56b911f3baf46bd8fb523fa3bda37818552e376496b8a388668d60dc12591c0077214f620a2049dca47f6ef83b74b84c249c23af387f4e118fb1d7aa988c5d42e4a31a2b99a5d51dd51d498fb77523f7b46f06ec63e2b174303fa7fc16808cd89449331d63844c47f724d98aa5d0475e39ed1bb0c75e7a7e3e4bca1d245e3fac7a62c931891d79b83fcc38a5bb2f75b3b44ba6c8476ee3b49e2f1536e64e888686,
0x65e1bcec00be582a65a88453ec3fa7bb6d5bb9778f2bab775996fc603a068e9712777ca6273e75091d7c8b3271ab455c98649cc2ad8fcb033ca7f9574ea8eacfc436505835cd4ca9d1b04a839d634c7dbbcdc230a1685eb90110686763f7e1144ca68f50a19bd6fc4a1df23d3bc23af3d3ddb5d06a0f764df894f99068620e84f2dd1eaa5dec7cbb0714e091a21c848b1f5e7a7fab35187fbbeec1239063ebce1fd3b1e52744ea122ea46c0ea8ead740fc5fbdbb228952011e84f6feb7fbffdcdd8f6dd1299b75846533cb772e447ceebd1afcdec3f7677d9bbd9ec1dd4eea193c17f9d431e496fe9b30750b30031840441a059fa24cfc8519d49d522786c88d06baa08520510a4b6247298cded1cfea9720b231ac120a28db8e0bdc5322605c1dbb31e08fea5ed0c2a8eb1a5c7f9fef6c7c7f40bbdee381952c75e70fe9eef2e7a0c797b,
0x3137c906295e253eddb6b214ddd99bbaead2e3a068dbf180ef893d5c5312126be4c20d0d589a245277b7765fcbbc8acb0928760dc492535f2814a4fc98e93d312443a86bf260aa75e8fceced2006f8baeac4244326e4be3502f141e3752d495b1f6ed8ff93ec3e63ea90603ddd1be1ff60114c7ef693d3162d46f9785cf79c7f9d79e9e72e2cdd3bccf5efe821832bd9ae3ff2f771efbdec2e4484295ef5250ec124921bca05829f944844247f61fbbfca4f4c4ea1932322cc9c53075f390653c2eee8ff9bb87f1f92af81f94485800d711a53f29c1247e760aea894d574c53fc92ec7808529a6b4b90589082c8fea4a1d8243797229d520b574bd47f43f53ec3f3b4804ac7aa8baeafbe3f37c6ee2953fe7e67e520d065978fc8ebd95bf3a64c07c2941d41547f5789771fff3df28853f4b8fffcaee32b48301e4526af280b115f9d492,
0x19eeeddf9fa5ce98bf233cddd4d3077f4a5d2e00f9f32059d4027fcdf1bb8ea0a5b594dff8e1f9dbb6bc1ff233f6af0ccf9de66eebab4b88f8ff9f93abda3781851971fc661fff32ddd479c5038669c39b86a0b4912324f17c4a8a34cfd5e85e403fcf4ff8fe1d677b20c7cc7adf5c5ebcf4f7342175a5c6796eea2143ce280dc4924929815352985fca6406618198b34e9d9d244c0beee99faf0cea02bc164985c31334ef6ede1a7293d313a84981a79f8c682c2667f99033c076a13e520cfa0c7dc30c733f6ecbf312825fceddfe676ef22b711d824932f14817e6a749d8b4c54b993cfbbe47ccb17932fef3fa38ff3b0f98ddd755d02302ae24c10909a08c87e990be0489455ce8fec837d5219789ff7f9d47cf5203aa86c75062ff9065e253ec3f77e2dd5c79dbfd4e93d3148c8b32714c2e7ce4197c3de7f43f38e77a8f4cf5d5,
0x2ec17ab261e7491da4eefaaf61fd3c1ccba9c9ff0b4c2d4b8949744ef8e80e7cabd79e9eed5628503052cffdd0423174a2d59d142e3002f64894e89625283b77e913d9812b0b7fbd87f4f4e4fe10b861bbe1fcf817b1291862aee7d477444add180756c04cfdbb6b9975d93fd8599e53e913d2192b0b653a52c1c810ffd5b0b37e251202862b811e8b730ddffb29d87f4f76b3684941efbf83961eac7986ef87f4a46186fc674aeec9c9805ca97b0fe3d2815abb64746720744b8cab86a43de7c6ec96f97f7b3f61fbb61a6f063eb6cf6b9aef722f4c4ea192bd46316ac07d7c889f415f205aacfe9b5752b6e5ee754b70b001ae2341b0532a8249a9b0b102ea10abdd3aad29157ba73a64a27fe5e169b54a4a0edd9973fd859bfa5c77ccd89f1dcef3f75395e72ecfdbb4a674085d5c2432127a737b7787ce2ccffad660db3627827c99,
0x87eec4f066cffae980fb8fb03bf7f9f3d76f0725da154f1ad2f33c10cd39339536c92e60e64e68e7098c9909942fde7ea5624325378f9fd87eed869bc19ec7d6dd439f61849cfea92ea4bd4630ea84b03c8f9e9114e4ef2dde57ca241e1855a7ea8216205d4219fb0fddcef79feb6208e84a66fe956d6ab6854996a84dc1f2b40b102e99de7ebcf4fafe7cc6333a48767f5cfeddfa4168651fdbba62a2649e971860fecfd79e9eeca5d79d39ce9c91c59c514acf8bc30230059aac275bc7eda8d6d7bdd2a1c43ee4aa4cdd8e381653b7765b99cf3da52c38b0fdf69260ba5b1355dba215a132f7a7004abee3fd79e9eedd4e22778dd8e38171fdbbb2dccdd10d29eebaab88b5d57af3d3dde86060e219fb76bf4c25e955eddc763da33feb6ec7bda265f5e971c524bdb9eaab818902a7212c4a14ebce1fd3ddf8aacc29ae6b,
0x24687074a4b42a72eba4e7f55357ababa24f9957aa15a41a5721c86eacfc4f9dbb7ccaa67221c872080aaf4f2e5e434fcce10e65aacae75c6ad95d249c94385507389213f9edac80570a40a81ec9b208008088107c87d16e3afb0fd195d8cee31cfa4325352d2785f8cfe978abbaaf574655eaa190e4371c7548c072046a756930b8cba27e2148a801ae50a17817253ca1ebcf4f7674977093d4f3f074a477e8565eadcc833e76eecb73778b8e8ea07ed723a1091fbabd2ae63197c1b10e44875e4c0ee1d55f395d2a640a141a4741078c928701e92d693dbcfd7145298033f6eca66e33c7d9eebce9ce74e48e2ce28a584c5e18a2fa3e566bec93199bb3a94eddc763da37633febcbdef68865ce382b7fdc733c5090c98604f3fdefcf3d60fafa72a0067ea4325675fc65ba4cbdee9fcfbdd1373e7ac1d283cfd4206ee7c92c0eba495890cc796e9caf7af3,
0xb6c7139aba26dbbe10dcf95f82ba017f2992ea89675e1aca2e1aa0bf715ea882ff590a9525c9fa759751e3aa2a7425bef4a90f786cad318f9d79e9cffafcce89bdfd79e9eeee71d5160748ea1c78a826abe7b104898c54d7748533d3ec4afe7edfd7263123af59f3f64f642cbf8fa09aaf09d932b32251412d675e70fe9e8caed67df7182913c13e4cd983bb3c51ff35f8ecfbaf3a739d38b3a9c514eb3f1d8cfebcf4f76cf7bbda4767af336f0b4432e77c3fbff8fe7be46721a4e7487f4ea15745fb1e055e421d0690c94de3e3ee9cbfcbe0d97912829d2d0aab6a47bf1a4717faea8eac8d4fc568507ed5299ec0bfd67fd6e3cfbde972aadbe1c1ed529d2d08668f7e32fd0690843b5299c69e26eb4c1b650050ea8815221ec3f308d20e7d74443d85c31621be7e6bd094c2d129be7682dbaa8b40cd1e610f74f76f9750,
0x1af3d3ddfa416b31da161d13a855d79f70443f7f8dc5b7c37798d8f19a754892a192d7aa152604c64d4564166f3f659a159643c6a1ee9d90aa89bf850a0ca706c848ea970dfb9362a72b00af3bf6ae33a1227dbff1ec56aa954cdc63add5ea5d517aaf35f81c975abf25f355610f5e7a7bb8ecffef90d0b3333188126ffdf4348256bc03a9c83c1b76aea8c855b34e3586dd827bf61fa3207ee3a2c38f1504d57cf71644abd4e5f5bafd7aabd1d51d58ca4b7187e2ad608af9bcfd79e9eee3b3ffbe433a2a1a43290a6306708c2b5ef3f61ff3ee0965071883c63390c0684d4b94377c73e77c1e632922a898f59d66c3be9aabee80efa0d2455131eefd79c5332231f1246b46b02f8ef82bea3bf62a09aa9ab32225612e87b44c1dc8a1618c54f8f5e7a73ffbf9998c0775285843d87efeb9a56354c6007df597caf565e4f19dbf,
0xc880b49cfeae63c6640be40302ebce1fd3c56ab278272f2dd6ce890b1d41d49d517307bcd772e76cb9f6292086b925af532e92c41e7a4cfb173b775dcbd463065f7e9d172dfa4fae321118a713829a3882d73b5c89b89900bf5f74ed6cd4838c43dbb6206565c82c86b9d8b8764b83a1253a5dde08b7af3d3dda5425541b1141693a5c1d11fd3aa3a855d49fb0fd195dfa44f400b4ebfae406432d98eb6fa0bd44b93fcadf9f925338c38d5ff5e70fe9e8caed90190a0da0fe56fcfc9c62d139f8f849cb77305bd79c5413552180dee63063adbe87bebd579c9c97674d37503fa26eaeaf98739d5133aab09b887af3d3ddb2025541b76a4583a4efc92287447f44acea151951d5754dbaa26310f5e70fe9eeecb737fe9e744858ea1575c7f7c54135564031d6e0a1d50d69cc1d59c99ca9f89f406c88d208a9314187638fb06d25cea9ef,
0x1b0fddd517bc8aea49847f40b91d87eef36f1c639122fbc6aea40b3facdebce1fa32bb71e71c35a82871872673072a7d03d2139d302cfe9f6aa6af65cfd95ac8ebce1fbb35a828726a2b985263953e80af58e2a888b9bd79c3fa732e15bff8f7057f5c8ce63adb1fe36d9a70cd2cc0d1d12163a848ba93aa50c97075ea65d3c525883cf3ec49acebce1fd3d195dc76938765face66db71877cb44a74cdc7e2cebce1fd397e744858ea1e375275477c1ee18b749f3cfb09b748b30b724d5992221585c0d78f61f74e7505ea7526d65d00eea90352cc2f85bd7d8a78a487792cf6a31ad79dfb0fd195c33bdc69c63cf3ec26d263a02dc2c94aaaf37eefd21d771363f43bf61fa32bb8ed272dacb8d38c17faf387f4f76c85544dfc1b41d09333bbbbe1feae00ae81c3850a0bbc673200197f1d9d12163a83a90cfac4094c5fc14bfdbb,
0x5641c6856851550fe81603dbbaa2b6e8368944c205a4e7f54c4970ea0ea9575c7d79dd826ab1593cc75b91a62c901f9e6b5c7a72a292d02d0009b49bbd1f80df37ea8ca882c523af3d3b0f31771ce9a8a4b4272707d04c856c242a2ebcf4f76456d5878dc17a9afaf358addd8d286a704eb05b3625124fcfdbb760abc764f3db55ea3583580e4506ac400ba2a5113a24d989d76450bad534094007acb07f50ba9aee5e875e170d75e7a7bb35ae3a5000e4522314e27025a620a2a4c167d8a8c7f44da9911e536a75e7eb3738d313f76bcc628bba76a41c6a8ea8c160a6d43b8faf3d3ddc7693c5c3b62025e667f3a635601c8eddfa44f40015ebce1fd3ddd96e6ffd3ce91d4327369f7fc8bc731e637ea7547523fa059d30ae252db91eb37a27159ec57ac715456dd23b0fdd826ab15cdc8bb018dd89d911d91e9d5016ea47f59b,
0x2aeb7b6a73ebbc8e6cc120da9357d7dcdd6a80dd1af3784ca7c5242b3402f95ee2af5e70fe9eefc4e28e229d9f757ec6d001dd3e6ce15b2ba48a4c0ce8f5e935f45fe05cddc62935fb774a9bb04c1671dafd79e213a038d1a848ebcf2fc427d071a350cdedd89fe9b29bb7af5e7a7bb67deef691d9eb61a6f0596bcdc579bb8291e398d8f78ed7c769387684d99ddcfefa0ef9d34495b75072e4bcd5ce29ac4a0b3af387f4f46576744ea19203d782d000fe89b7527387547567fbf11ad25739339a24dcc0fc0fb1ca9bf7187d0b444a4d7edb779f6e113d760ffd87e8c86aff6bebe74d45d789dc68c60e0a160719a7188d27dc24d4d3c20e24f5faec0ffabc7647febcf4f6dde7bfd8f8ffafc2ecccc61d6dfdbd27c6bb0b19a8d275f9faf3d3e4bfd7c13edfe667f71a20b8493016ea6d369548581ffb76dbbdc19a81a26025e,
0x6bcf4f776610b7d003ba737955b5af2f52cb9846351054b9c3ee39a456409676ef43eb3a632e879fdaefe0f1c27a4885be801c669c9aadad78ef005b670433d5cb61ff5e7a7cbe0d990337af387f4f46576ebce9ce74e48e2ce28a573c679c652961f2cc66e31eb5fe6e46bcdcd7118a4adce3adaa3b73ebbc8e6cc120da9eaae1924af97af61fa32bb5967baf3a739d39238b38a295cf22f30f966e31eb
]

private def stream9 : List Nat :=
  (List.flatten [stream9_0, stream9_1]).map (decodeChunk 11 256)

private def exportData9 : List (Nat × Nat × Nat) := [
(859,0x242000000510,0x3),
(588,0x900444040000,0x6),
(276,0x10000828602000005,0x107),
(321,0x401262106820a0800a2,0x1017),
(450,0x10004018000000001018,0x47),
(552,0x4010602000002020000,0x23),
(550,0x10000201e00020009,0x107),
(553,0xa0000201e00000000,0x0),
(314,0x80000000000020000000000020000,0x7),
(58,0x20010000302b00221008,0xf),
(272,0x20010000346b00000062,0x7),
(191,0x20080000202e00222004,0x40f),
(203,0x4180810a,0xb),
(122,0x300445040000,0x4c),
(133,0x300491040000,0x40),
(23,0x21000200000000000000000801000001fb,0x1e80),
(9,0x8000000000000000,0x0),
(36,0x600000002020682,0x0),
(52,0x502400041080404,0x41),
(131,0x40600800000000,0x8),
(64,0x10442c0b1000000b0,0x7),
(124,0x300008803000,0xc),
(136,0x40600000006000,0x10),
(152,0x1000000000000000000009ca6180040000,0x8b0),
(156,0x49a86908000069,0x1f),
(159,0x100604902000200,0xd8),
(194,0x110442c01100000000,0x0),
(204,0x12402060000,0x30),
(24,0x401010c0000,0x18),
(100,0x200011001b003200000009,0x81f),
(104,0x100000000000000000042908010e800621,0x4883),
(132,0x882000004002,0x3),
(107,0x2100000001c00000,0x10),
(6,0x1c0394001003001,0x41),
(80,0x900090000088,0x3),
(40,0x320000011400000,0x28),
(90,0x980082800208,0x61),
(165,0x180042800000,0x18),
(50,0x280002840000,0x18),
(38,0x800000200a0000,0x8),
(139,0x428402c0,0x1),
(185,0x121041021a0000,0x0),
(60,0x680900052000608,0x21),
(161,0x8000c080408040800000000,0x3),
(144,0x300031441100,0x0),
(106,0x300031061041,0x3),
(21,0x4001380100000000,0x6),
(32,0x4081280130060000,0x20),
(66,0x2000000000000000000604a226110020000,0x1830),
(29,0x651af01333120303,0x100223),
(42,0x6582700113800708,0x4001),
(19,0x2402c00041880000,0x20),
(41,0x612000012020000,0x4),
(47,0x402043004300,0x40),
(26,0x248a080033060649,0x2807),
(22,0x4088280820020000,0x48),
(33,0x480010060000,0x18),
(49,0x4080000068000c1,0x40),
(61,0x1940000110400a4,0x80),
(53,0x102000041800000,0x8),
(25,0x602a200800000000,0x0),
(76,0x600a200800008020,0x0),
(17,0x2060201,0x0),
(2,0x8000201,0x7),
(0,0xb060000,0x10),
(35,0x600000000004506,0x33),
(46,0x6108840000006000,0xc),
(54,0x400000000000000000002c8080002060000,0x198),
(65,0x8000048084800000048,0x3),
(78,0x400111cc601100000048,0x3),
(8,0x480000024020000,0x8),
(12,0x20080000000000000000000001000020a9,0xc0),
(4,0x50000000f060000,0x24),
(3,0x450800000f060001,0x248),
(5,0x100000106060100,0x20),
(7,0x458009010f060782,0x11481),
(1,0x80000000000000010001cd313706a640,0x51c081)
]
private def exports9 : List (Nat × (Nat × Nat)) :=
  exportData9.map fun (i, bits, signs) => (i, decodeClause 139 bits signs)

private def stream10_0 : List Nat := [
0x5a247adba852022e1c1b164d4b45bdbc390626548a998b3cc50c8b851c49812b6442c0151feeb45aba0a18b08046c9fd1f14337138772aa7a65768ec1569509551501540d40f337f738005c8107b0c632bdbfefa6dce20ef089028432485c701a8a08803246ddb0934650c20434b560c80c52177efa2f1f8ceb14b58491fba3d6dd42900e0c6511718b62026a1ec1f2440450192248dede1c4b0bd136cac17fea305491611f18b6008a4200dba7328953cd2759fbe904e329e49021fdd1eb6ea14804de32862e6201f2248dedc4ca931692ca34d3dbbd523f2e9767e66886acb98185a2fdf70eeb84911363cf6bcc651170900a38c4103c33c3d8898491ae94a998b68624848047adb9246f6e44a2e02351c81e2488185e0248dc39044bd96763b44f4708afc640649258cc9ab0f3333da8f60ae3f01e538902e47dfb9241b73fd1246add1c011f11f6907f724c2483747fa24c,
0x438cf02ba6dc97bc60c911c1a5219595fd86291208f369e994e6798248e37b7875de67fd68f49e837c500c9546320898834bcc4054f1c2774cacf70d298989305708e08f117815d055fe870b7b789c3905b589ae345c3a76dcf32c6bb0bbcbc114c975d9a8d9d8ed1e315da40816d319057c34a6ac33257a5e62025fe3cacaff7c8c7b2236661c21ca7f088f7b7873cc51c3686c89423632a8ff73ccdc4b9510442fbd95834b851a54269c082a0047bdb5ac5a240ab1c4dd2953316b7517011aec11f38d0cc3911e81b710d11f6f6f0e418fac947e5e48bedbf6546a2999d8ed01751b4cd2a411ee0cc92f5e64063fc05f23162192cadf809310687b05708f88fb466054b2b5e6d85e12b0010210d1b72ec6f6f0e412dae82862c1663ffe147e6cc7d4852aa18b8d2ec2ae7659d95615596eb51eb6ea1480328706c59362dd1b70f925e434814815ae443d8b75aad52156ad368,
0x158b16ff0ad04d51e4ad563a7ce666069238dede25ca9b5899522a662c158b8238336498540b1bfc24b3cda60aee2482b119c37855c6f1d7cb717436f218b84cffae0712e89f21304affb1ba724912611c6ae828606ec6b740aee25ca87e33acb4e6a80d37f879c4d8f3db8343e6706988f7b7220b0992ff24823e7fc0de1553316ba072c465508f47fdb824920aad740543e3244706956571c348c83561012f3656385991ec7e03265bc04e82a6dc798478a380ae91e2f925ef1914ceb8ef0320799a4792bc1818011e690131e6570912b8f64471931860ae82a6d0a38498b5d0fbfb1a6cb0536e6ac19e1623d004eaf310165633c3d909326828248782ebfc2348475c24c5a6202cac6787b1e3a130524cdede270eb4de341efe3e9609fecfba73bc3b93fe71c642a324cd15c8dc5d10208f36c792ff67d1e9213460ac3e478bcc405958f6424c9a0a09752,
0x134404f243e49d6d85d05090ba9e99b97ea193e01e2dc4b954644742a02a111e6f0e0eab6398c6616512614f9c641c653d308eb3b2694c8238d5c60d8cf858576f5527c632c915c5f1ca4d96387c466d011bae48a8e7d7f7a7a65380669069079c4015d20f97a6490478c1a5c1a623d2dae82862c073f50d82623056c66104becbd845017d15123f3ae43fe6cb009d51c4debb2a254c87e2f85670b49aca9e0ae90543201146ac67f1098446c586eb9d9a78acec91f9a6e34f703c911e907cbd34c004e90413e5e9c464f9922b0551eb6ea170674c23c59e3f91c615ff0e5c5a5d4149399af912441770e47d6324824c3b47f6829a6ca5494f32e80043644e18a82ec554541526e25cab46a84970a80d3810248d20ee63e99ff5c0e64bfd211c197216b8ff1e4fec47069b29992474f84e8a84e423ed3383304c91e6e25ca883b9336328480540,
0xf68045707b0b48db87fb8972abcaa12a00fea51d069004f48b486a07fa9a86a0a383f699fd460a9b247fa41f291e0cf8527cc9159ca4d90f88caaac67f8ea4ba88f712e54dac4c120a91c11e11f30b28916e5c6b963281a63c24c47e6c816005d50914112150086acb0a068809dc492e35bb21b7f209ebe52f60c991d0379d945023f02d788aa0a91c4ae3d3242fe3540ae347185494f2a8ecb1931e10d3641eb16e6f6f0e765140d3a8dee0aa37b57222a4dc4b95106aac6447c548a85795402a881463c028b018435558c426ac47da41fac7558c7e6d06a06ac4f80b6988727f7b8caa37b789c3b9529f42a499f58360cb1a2a00f133258df289f0da324568d88e10f08ea3fde9e995484e082619a88841e49ca9362818f01716816044824cd5c91f5e5f6a08bea196341e884b32295c489f0570db88fb5fc878a12d963c8a016816005d1208fb713871e2204,
0xc2cc10dd2ba6a0541dd9fe048bd89f1d65fc5450098b88f6ab11b04374ae81202de6ecfe4f99256495922d35f8396e5c2d3cc20d2ac6694cc4865cc47b8720fd4331d477664728b193e1b46494d2561a41311f158da08a4404840154981e810a1c3ba0c8447aca86a00aef6f13872084e233065ca872681a31fc434f4aea8d388ee33d0941241a4e42a4192bca79447bdbc4e1dca882a5c6a0a80ff0f94750c1be329c0855213894daa3826794914f226a1ec7de80888f712e55020a80ca8ff0f947b0f8c404a909e504c09dc4b9570eb718cc2c33b04378c87f854082ef6f1387828251e94355e1b834463f19f0a4f9922b7fcc59552cf1fc15fa8663aac66d011d464710956256856aa79c07ee3d87a03fdc3caeb4c600c208989c84054f88e4c430c8e37b7878a66b8a8c8088490f9de064015dede1cc196b0ca12000a196b838ca78fe280932a33d0,
0x51c4bec6f1860517c324321973d2b1eaee19d2bf68cabad9eb9081086e270e7a96fc1f12fe3243572ed0c97a7a0c90c81e911a6e25ca883d941aa123f45f2a058ccba16a3316a20c88d17c1691f71c051c644bd4de2551c0dc3b973990bf12a87833c471b872098fc70550f826232107dfaea39635cc8be5184f4cbbff0c83f61d810142a20c76b168a0cef8440441a5e85f10003d883040442481c7fc320421a30433c7d43d9a8922a3f02bb8920f8d07bf8fa574fdc814852e41096cd060609f790b1091ff852108223d3d7823397b18a2e365c13acdcb04ae8abd1d8ead05d20c856e44f218b84cdd0391f121deb5c81fbc54141588d1eaaa3d9f50cb1a39433218358c124f86d192694ac1fe86e95cc1bcddc090149f1f38c1b26fe56472c88f66e25ca883e5e991e614370a8ce4f9922b26cc582a1b9c83fc53d500cb815d0cb0b47566763248057623,
0x7fbdbc4e1c83e2f0d93ffe52af44a520122a245e0595c3aae4fa635124887dfef6f0e41f17fcf2e9d9fff1c51cd41dede270e41f1a0f7f1f5af8fd62e9d9ad53f72cc19f6143633c154f99ff5ae42e113e28a1721fc5792b3c4d872e5ec70f498cd9b200a2e6b8aec0fd4abd48045b78cc6fcdc105412bdcfd442433c8408342c9e3aacc0956e5185706024181f604ee24374119f5ffdba44651b025c01c4a6af06139fa1069070648590ffb83ab6ccf4ba08fd081b7cbee270e41b1e5f165ac061c52b22b11ae4471e599befd775e33a576b3e8abe4aae5c2fd05c2f4800879738dc6790a2c7a38083bca3f447b8720e5f1672f8cc70551e4c1825f74b875e7fe88df78ec10617e88497132fb8972a840656cbf65509701500cd32fa418f27ddd78ce95da40b455f32fb8920c6302aea0aec47044121955589f758035c57e1c057a7f42342104ea,
0x6f6f1387f1330512ffeaaa182e5fae90957588219352c54510e70bd59d0aa73d7dede1c83e2e95901512ffd2d833f58ea8363bd8ef30444150c905dcbc5f25d10fafd7d8164f8bd59d0aa7397d20f8ee5f758267fd672c5f3af48c7d1b8c7216a1a0e0989890bafbd731a33130364868f063dede270fe203ff96618e4022eaf497091c6210cc7bdbc4e1fc6aeefffe4dc72c3cb30c7200d24f51175ec57a4b8e2a470a443ebef6f0e41f15901490512ffdd3554b647621a4923c3660da2b0334ad8e0c082a190c7b891ce17c17a8643e0b1e907c5e18ef99c12dbae5b01478260218cfbdbc3907c57ab66bd0ffffe53578fa8917816b1d555c98de518d08ff7b787f1ffc73c367283e77e228fcc0883eff7b78720f8f7fffba767418e675a8f90e049a87fc74c051a0ce2e390bc210283bdbc3f8fffc347c616,
0xa54440c11f727e0c42c50e12c41ba3901b90bb1251bd58f713871ec8225001ce4444421661c0d20a864164dede1fc53f97ffe193eb633da3d873e23d21c6770751d8868f0776cd8e237982220a864ebef6f0fe2ff9e544bffaa9d36847e4c08ed22cf492519c63d8f90cd687fbdbc4e1c83e24d1ffbd32c12ba2af2a529628f2b02912a715e24713339c16f29270b9c1fa98988b293cbfbddaa98c74499fe417b38f0ada8d55fbfdede1fc7ff2d682e28a58a3c4a141dede270e41f153e67fd7ffbaf2bb6be83df8fde1b272957a25257c90091015122ca89caafa725248a522f086498cea0ef6f0e4174ecc7fd72e4293fc1561324c63fdede1fc4bc3ff8bf55a4a100e3b8a652595c4174948b3007afbdbc3f88cfff98e0acf5135122caaaa841203d731e94f1cad9cb8277b789c3f8c5e103ff5d09008fabd24705,
0x39b10f3be0db0dd024fd0fc9b78c7a2742782808b009d20c161f80c50e12fb1b50df0e30e422d18f7b789c3907c52633a0fffdfa9f33feb75e576d798da695e09c9d5e95f1a49448b28bc2abe9176c9294013964b47368a0ef6f0e41f1ffc32056092782d1c6d072d1c5db7b78720f8ba766d10595081ff80c5faad25c5394e39a8813bdbc3907c5480a7ff79278674eccc71652797e73c7480ab3951cc7bdbc3f8a937fea50631cf0d9c944a8ed240a98f4528e9324126351a75a01c59fc9823e4326a31ec14bc205ff2e214adede1fc727ff31bad1fec717eab494201d32951978b1c87a92e228a83ae85884d6719e16644204ee24830739a1bafbdbc3f8a897ff55b1afc13010faecf4a104d8f4a691e1b3d7dede270e41f1eb9787fecf51350ac2706238be8f8b239f0e02be5e55e8c71a28d63eb636c03d816016844a,
0x5122caaaa9014ba20bb3c929366674c7497941937733cf04b9124a16013b87f11f9a730e1366aca350f8359db646d92918ea1e3a03f04c08526f7b7e3767f2721b6df1e5dfd9f78662a84c62c3dc4ec6c21d026e1989bdede270fe266dffdfc5d8ff765c91e84e4795e8bcd4c7155d8d23822f86d92100ac1455c560fa51350b860e70bd4682154e45db54f1b8748c3836dbdbc3f8a497fe43a98ea8727628a6ab9e60f393878bb6f6f0fe3d57fd7b0d48b915916781f140dede270e41f1fff875b1cc632893d43fe6a45c8b3cac4ac8710b1cb18b10b080929e3b440a056ef994773eab8274cd895aae281a41f1108cd981d10c50c62a5df35604ef6f0e41f18b2ffdbc8bfbdc9e5a94c222341d11d247e3d43ff5b67284675a7622b6a3acf03e35c97fb0c23c1cf6adf77e28962b2ab93618d0890605707b0c7bdbc3f8c2e0ff7fe6356656e5726e8,
0x3b789c3907c544bffe1d572ea48a4cce1999d35e507637de735f8fc5da44e526092d1f263287fbe3c9a490d676e84908cf176dede1fc4d48b906b0292539dede1f824dc115ccf25e05c9927f164b1c3a58f7c5d80e6a3ec39c1d2099b0bb705249f726f2e795e8d0c7155d4609fb272fbdbc3f8bb11727feb3c0fab21df3077941e5e721902a3c31844f2fb891ce17a42642c42a15e26f672741738768e231a9ce8e01780b245f4e77b787f1bfa5e7fe19478cbc4f2fbdbc4e1fc48725e0fff1d47280a5d25b30e1366a45c952e2c91b071b48330232a4848ce7d202b3ee70284dc39c2f4c151a085539e0ef6f1387f1d0af4047d697091baf7fe97d57c957a02c362be3030e70bd2132162150af137bdbc390767227f394b91df7fcf30791c42edbdbc3f890e4a72fff22031d514dc1dede1c83e25d9ffbee09140,
0x78ffe5fdee4fb54c7a7292f47b51c7fbdbc3f8e6fff73c7aceff56095d14b16194795e2c6c7dede270ee5441f1e9fa767ffa4800d679b58257455e52c58651e560578530efec6a64ec85b45b0a815fb1d4d1508a0997032056080f7b787f11ffff6593ef65fbb52f11415aa6ba4b9f7e40f83b1db90169453530ca59f6c7a8e1447158fa93092cc763ee2483e2338ec76a2bc588d1738fd6295f0a02c7bdbc3f8fff2797f7b2824d8f18ff7b789c3b9578c077ffdfab13b216c2a00fc6a5a9294847e7bfd8f01f8ff7b78720f88ce3b1d6123aa47e4a1dff7fbdbc4e1fc7df7cfcd8e23b9cf9473ff5fc85e05d5f57f56744da1fef6f138720f8847dfa0a443b229f33feb74eccc609576d7d8cb29480a47f41dede270fe3d57fc501223ff3522e4e1d6e31b5eb3c0fab21c42c72c62c42c215b32d30b1de8e8fd63d,
0x31387f16a4532ffda7033f547e4aef74f53653804ef6f0fe293c975ff8672fbdbc3907c5e23ff58ee44fc347a47e6e2eff7b78720f8ac264ffe8f6386ea38359dba041d71d9f12e89b11faaaa129448484815c9a0eeb7167647ef6f0fe3ff867ebab67429463ef6f1387f153263ffea69dfa9b16734d1ea38194ae9ea708fdede1fc46b3bffdd011fc72c634c7970d1e91fa3f91fbdbc4e1c83e3e510ffeed1a26bbbd255f00f51c5887cead62920a2f8f0253eff7b787f1ffcbfbdc9ede4a2495bec50d334f0df8f3bead1f8a51272eff39d9a62e9eea763a4521120c504571bf3e01881427901b822245450473463ef6f0fe3ff90f6d6a0941d1d873fa563e907c682f10fc9df80d6095d15795294b14794c07e936380f7b789c3b957895f1602cd3c07fe0b59aa01617e4c63f54279449a53402bee14c0ff7b787,
0x41f1effff93c32050de2806f1b82d925a7bca8fc9007195589d3dae98c89307037b789c3907c67237dff86757f5cba567760e4cd3cd6a64d5d49e3d4e124926226a6c216e404decb78d3d28eb0c42094e7547037358dc0df6f6f1387f19cffe050cc9e1bbe5124b6370a65495341be536db9ed1e9448c90ec932f5cfaca74a90a7904c9dd39d20a400df14113f29d934d32d68d74d29e82df76a37dbdbc3f8afe7fe765074f49141094371b979cafe30e71f39dede270e41f1532a49ae73ff8bb24f34e6afea216ae4824ad334fe3cb7a26cf1104093fa9ce86f4389a9a1d925699176dede1fc5b88d53ffe18e5449f612b4cd3f8f8981db901269e946399e17d122875273be2f8832c09dede1fc51e8a4bffe1e5f70e41f1576d7c880a3c9f1f3f3eff2fe510b9f2729204b0e2fe71e8fdede1fc7ff028652a9cfbdb,
0x3b789c3f8a99524d7df81fffbe672518520de465aaa9a29b1943570e002b118c7875490908539d1aa89015d0c877815d4f63d81941c2d8a063c7581aa69b5a0d16ce7bf9cef6f0fe339ffcefabfaa3f2423575ed4d8700eaa26a16321c215f2b88c3d87401a29cea770ca0a31ec2190d50e16a9c53c7037b787f10dfff89b5b50db528a534aac431263194e77b78720f8a3dd1bffbbce6b787f7e3841993c371be28093e51c02de47e69a65ad1ae86a9ae11fbdbc3907c415effff794ccc70842de45bca68994ac70b7b78720f8ee4701d1bffcceefc31ca3d18c37102bb8720f88844e5886a8e2bf8f91c0dede1c83e339ffc9f325fe0af7e380190286e37c5016fca5909a8d37267aa89ce77b787f1efca53ffd5c6106ecf80aebe672381df9490e13ca4260dc06f39dede1fc45dbff3bfd51f92bbdd3d4d94e070b7b787,
0x50edfb5ed768f3b8f005758e3701b9d944d8fac712b67249f1f34731a63eafe264d21f2371a776d4371a2dede1fc7ff02c9e1938c60d3cb64967e9c9a43e68e371af9147e73d562fa73bdbc4e1fc54cbff534ed4ea0f7c33b26e047a5121c869d95ff93a5535a4e673bdbc3907c773141ffe4ed3d776a4480899d934dad2723915524c600ed75a55be70eed673bdbc3f8c3eb701ffdd1aefdf9373a8664f0286f1407185b24bac53d1f9a6cfd556b81a268234c75dede1fc6720a8e37fe39155756d4ee1bbaef6f0e41f1dc89dd7ff5fc61c60e3b275dede270ee5441f113c1dd5d93ff27c348740540c94cc253fc147450197eb0975d47e6d4ee1b8e46f6f0fe2518521ffd54ca38d07753487404cc254507d657848e36f6f0fe2bf9ff96f4507d65731a1c6dede1fc7ffe1c6323d1453e587015d,
0xf6a731047a0eb1c55765dc57a57e75d15c14e4149cea8627110c64938cb2200274ea8b5143133a8632348cb35a3aef6f0e41f1f2f4dd7ff638640aff0dc6fdb8e4a618fbdbc3f8e67ff8e7876abaef6f0fe3ff864371bc93c31c94e31f7b789c3907c54bbff47f4c15759ce5c6898ea65da895b2fb009efc720a52f792a6c4f8380f93aa89a84ea18c863865a92d50a3421448628a30b41f223f417c8cf60f9065065b7b7e31804f133c88c76f6f0fe2ffd793e7fee8cf935d24137be1a9b0e01d544d42c6432cd2c4422024e09d51204d0e26a6c514380dcc31cd3349d4714a39ac2209aa2b504e905ad146042d6093036432c88031dbdbc3907c412f8ce509ac69e947586f9d61228423a893082831c09d20b3c0c424c2090846fb713e21bd0e26a68764fb099ed4c90720a29ffaf54c27c7465507c8df2aa52d559563b5d,
0x4e457c6fe96835a16a1a72fbdbc3f8dabfff0eaa50d924f8f9f9ba86f140a1c9f2e344cf90f55b9ca4d8d5cc78354094cd3dd61521a813a8692098f7a3b77875d6b43a82d4348277c5d4c69a78377d80492630056f13cbe5f712eb5bb7ce526c7d8abf6a7795ca315d851942f8c65431caf4afcebb89146f3fdfd7faca6d5a4abd13e42a0957e1a218e328a7c4616a1d40d51a6cad6828dabb8b0031da41f17681461096a4ce3854f1aa1a4548ad60986b910051b7b789c390412a132be33944311950ca340085770b795f95d95ebb5d29659e4bcce28c097c64d654834c132712790d0027483e3180ed0c188451b71228ca7cac465009898ef4130ee3192a40cb53d120ea2ca09d56856aa79d41a55b2cad68ae032c7a028dbdbc3907c72f0bc344d5ceb9393c0875ea34a726ce394b284ca654ebb8920d2546842ea99a7aa4413024374f2196,
0x41f1dcaa17fe638597f27f8deebf29440a98735ad9433941493ed6652c4e4c78d4a214708edfdede1fc5708a736abffdba9fe11ec731aa225c3205609c616c934f7567e8a0c9eeedf04a3f482a248f48fd137f99233b39c9f1eb813bdbc4e1dcabc5501708a7ff7caaab5c25c930f698c80a7a11338c15c6fd3cf593e0d20779bfbe2d3c6b48051c03dbedfdede1fc7ffe18e4a60a71feebbdbc3f8baffe39fac5006f93ddd2e370729d96beb77a484a4be904d6a3807be52f0f08f48fd1367628a4cb4d9f9ad1b992fbdbc3f8a87ff1466b8aab7c12cf897d7c8d576adf4bc0a8c42534dbfb895841a858844858a628ed77b78717e72ce559f90f8f91322cc764890eb29287a1a42de146dede270e41f1dcf9fefae165c930f40f6bff09b753ac570a493e2b719448404e92631965f7b7871aacbb7d334f2de5761a4d1,
0x76f0e41f1fff561963431667a31a87ca3cd5f72ec91d7809661493d64a8c685d88b91679de0f98d5912095a36e7b9fb1927daf383b3bd42152160b73bf7b787f18b2779aa1cf7ff088748745c53dd6fab100778544b5dce0b3a541218a77ef6f0fe26adfff2cc77ba1bd13461d21d1149eeb6fff560e1d6a2020816b422e948204f4049aee24833508a5c5019c1870b28c6a14fc4230039fc1a1618f483b73d98da20a2a1f35dc4e1fc79697298928389f95151716c761aa2cd496795895918c93ee7f0685863dede270fe20335448839c53ef5bffd575a35290acf2b131f7c63f378724bef6f138720f8ba4b71987ffe192b84b24ba51c7ffaf129459a97660b13f87c87b9009bfa41f15889dd9007bdbc4e1dca883e203ffd63b9139aa2487bea808f58257455e54a53e52c51e5307544c95f74dbe370940a645fa9a23f7b787,
0x1589cfa41f12da9337dbc1e4bdea40d10030f74461e6fef6c83e266dcb73a58165764a5ec0c698489d0a89df83891a2b7d461f7d0936eb5144dfdc4907c5ffeaa963b13ad2cf3352b115c1504860b1be2f8e60fba011fc0e6e7dede270fe2280595ffca6a4052cf4e750d54c69848c6a4ca4866dcb86e7448980a5b18f7b7872097c51e6a637dd468bb004c7b894b089f65848c69ce5b52686e52433673ef89ce1d317c1e6e7477622f031fbf26349cfbdbc3f8b7718b7fe9615594f7b789c3907c617e34b0ffdffeac9ede4f44ec4eb4ce0527ff7acf56dd10ae158807262036e8f06244183533694d0606087b909104064a17a4103fc82129e906533d9506ddf751c20c1aa1119b10420120841fb7dede270fef8cedf8eb24ec968accadcae0ae4dd0e6c43cefc8ac375b7d82c3bc048f720c1040af24b2095cf6facaa0120224e09d,
0x28e524a8c7dede270fe2dfffc725ffd4500b29480a58e960ebeca0dcea4c059aa9223b19b64f2cae1d1245bfb89f13a639c3cdcdd89d68bc3deb3d9317ce88ac50e8ac90dce7dede270fe25b526ffd4900a66dcb86e7448be912b89aee1fc747796399537672cd49469370cdb427987a6f7273b1b663e907c542cf4c731c2e088e98e918f226d90c002c043cd4551d89d6a0635858b9a8e43b3eec7dc3f8e84f269c3d4a346ac3393b1af2636d35dc48e744242f4cd8c0b9663dede270fe2a4c11ffd4900a65c66dcb74491017244b626e27028c7dede270fe2efffe1663e1d6dbeddc6252995b3ffd558476275a17acf2c62b12c72b21de37f71241f167a3db7e1f9ce27b1d2c0b28f3d97b076275a31a6122a259e3fd1e6aac4570fbab245137f713e2fff55d89d6a42b3cac427ee27c4be142bb33f4b07ffaaec4eb52159e,
0x189c3907c5d91223ff74ecd4f99ff5a4a0452edf31b1c735be1bbe22cf47b9ac592bef44d3456c96052f611f992f50ff9513b13ad43d67a20158b6edfd20f8cd5a20b2a1e02ffb0f3a23b17be6bb0b7b05202a213e6a795d25ca3b2e3cc2b42a4def48de4a6bb8920f8bb13ad2cf1fd5892c8ae1591f78a29aee247387305f05e8fe0fd10b05a217bdbc4e1fc7334ca146ffd49833cb1401be280b29481e4923d0bb13ad306b3cac8ac463dc4b7d8e28d351402caeaa90149306492e2d817842ccd9491498e90c6836fef8f2ddfabba23b06bcf2e7ceb4cf85ee1c83e274874cebb9b9cd3af35731f0617477de08937a2086bc98db18f7b787f18b2ffce924f146d2ca94ca59e8983249716c0c69dfa399b7577b78720f8fff1d5ab0cfd51a8c599c3259e983a2ca8e2804b85945335dede1fc7ffe1d6c72ea530cf4ffc9312466264,
0x1b08096c71dc503f64c71d77b787f1f391565d6bff2ecad9c442f8a9cccb48f07b2a08ae19ae7f7b787f1490c9fdfcb55bf266dce957957bdbc4e1c83e29285d9ff8455d15d9e995653a3af69a57c6922f02ca584c9f4abfcf80c8ba90cc5d0b8ed20e22f58a70a3c085e61c6d4a81212aaabdede1c83e2ae91e113dff8bf5619faac514a3851e070cf67728a87ee3aea3a13abae8fa0fd0c51fc3aef6f138720f8f9e63ffde9a3e438f017ac53851e036b1375e7ca70a7aabcfef6f0fe2d97ce6cc73ff51c4cc3c6ecf3f020b50c3817223940a57f0c1caa293560fe0d321b076c10cd045044ca11cfe93212a02a63dede1c83e22757d5d124327ffc86639b2642ca0151ae1d6c72cbc96100cafef6f138720f8aba25d1e07fffe7ac43d32c53851e036aea9bdabfa94f2bfbdbc3f8ffe39e194e31f644052612fbdb,
0x2b6ebbdbc3f8ac27feeaf50ffc5f9fa2e2c8518bfbdbd149f5b88020a4206141c13c15e3f875dede1fc49bffdd62caf6960ebacf48f0db3bcae73dc1dede1fc5d7ff51a4b6e59ac1e68b1649aeafea7b50447b0e7f1612eba8f0a391346e8ae31c19a188198eca182212bed847b54d8b942d6288205ed91bc24245c9aea301b62310bc3674900918dc3cfa41f137637c24477ef6f0fe2394465ff9bb11b42f71239c3982f485463d6863da6c657f7b787f126c07ffadf0c72960afbaeac3263a2c5907b3627b55aa230e62883154dc301f050f0962c6d932f9121150aaef8ebb87f13cc2b1ac25f9663d47889a3745718e3430c4764733f83fa20657f7b78720f8ba55f0a73ffd1017663cd16ea2c9abe29ed1874256b20045244a44285dd751e2268dd15c638d0c334331d982044275dede1fc5ea1ff8bffed24ebcfa279f,
0x2ae19d5c754031ce3121e68b8643dae0d0b10a909857aafad0d15c3ccab83349cc894ab0e20b9557dede1fc457ff92eb68ec908a3496d13624738c222522942e2bc885959e572857bdbc3f8c97ff22bd43ff17a2d46125aabab25d5f9691bc90d5338f52a054ce1dbc5917f27bd14400f310620110420c2101c635d55452655662a55a5dadbef6f0fe26382ffe4551a4b6e5b0e42f6dd2e99e91daaa4b2a0ebb4339e3b1d06fd11123d091750b10a8821cfb8785e4ba8ae1e61ea3dc42c8edbf1d044448f43b7dede1fc7ff1cf0eb712d29a67abecb6b138ae2a055c19a18854c6864e6e16625545ca55822ef6f0fe3164961ffdee0ba5e0ffc5e8ba3c948a28d05a3ef6f0fe3ff8e7875b89665ad59177b789c3f8fef829284f5fffbeb9d57d7ce6a3492d471cf0eb6cf8962b62a203d1f7b787f18f90e6fc1ffdd4bc39f8b21464a8,
0xa894e1963439c3cd17575ad888550f6a8fb0c87b5c1a162152130af55f55f68651c8dc5705d342eeca7dc4e1fc7cfb7a8d30e3bf7f3584d23cd174746e1ad1f7b787f1e2fff118668faafb4346f0c835dede1fc64ae7dff8aeb64b4b64764846d457bdbc3f88acbb3ff67a94c73f551a4b6e5b0e1ac75da18f2e7a2e3bb38af7b787f18beffeabab4b061cebb434570cd22522942e3f08846b07915ef6f0fe347c91afffc1f5bd43ff17a2d46125aabab25f2d1e12379215c5917f27bd10a34401ec7981241084083071faf4e20f5db95170aa60af7b787f126e0bff8afd699a5b70fd7ac3957c951af5a3b24231239c61112914a1715e442cacf2b95ebdede270fe3cb53c7fcf268490ffdd13d7abaac5723c1512663ccab83343d4a98d0d5773a732a837eaa995aac2e57af7b789c3f8b1c07ffe18e4a8a5354c550554,
0x330334a3453c356c23da44258a8590409d0a92d62f4346cf9c8c1de35dede1fc5d9922b978b51aa3ef6f0e41f167ae7d19bfffa99020cc370ae7f7b787f17a87fe2fffbad34940f3ec738a38e14a2dcca7ae495062f8e96c4c1d98f90cc738fb2bc559e9126402944392e493273fbdbc3907c62c85191fffb1eb6df44b850af7b787f10191ffcb31480a5d7d62b7a87fe2eeb5cfc5917f7b93de88518e79135b3bc4a8e2e4a4b28c1ea54147208048cc0cd20b7af5081060570538e3402a3ef6f0fe3cffff2569273e57c67e8a8c247ab25d55e48ae0e21498f5528eba9559e2290b109859867910b9fdede1c83e263829787feb09922b53f068f17c05adb3828d30e72cd60f345acf446ac80fdff8ac690455762215415ef6f0eb3358ae2ec154864bfef6f0fe3ffd5756960c39d931c53ef6f0fe317c8eca31ffd1cf7c3,
0x24f02f1cb64965c2a647e75de60538fbdbc4e1c83e3eb55ac95a3216bec90929b9e3ef6f0fe3ffd6f863929815ef6f138720f8fad670aae9220319d7d25372bac974cfebfbf47ef6f0fe3fffd7561914f37bdbc4e1c83e3eb55bf22c84e33afac12ba2af2a52962c328f2bc2983272cf368fc2c8358d220b6978be76536659dede270e41f1f589f0bff84e329105b45b03ff9ddd33d351048e02d6eca8c85a9f947ef8fadd09cf9739bdede270e41f1f5ac42719d7d2519316a9f9165609578ae9d5926abdede270fe3ebcdacffe138cebee30f90b3bdbc4e1c83e28ffffcf01b7d263355ba767eb7e47a657455e784266f7faf7b789c3f8bc41767fe115745767a667f5feb15f1cb28bc0a49b584c92608f90e6fcfb1e8e7975a8116419d7e06babfa94f7af7b787f146e31c8ae35efff17d9,
0x1a7265a665d9ba4ba323d6e0b4b2737bdbc4e1dca883e3eb55acf97a693e3ffe138cebea80928ff1b9678e7875b47a5121a215a9700dff93dfe17e7773147465324bb7c33ab7b44ae9ea70995365b64ac34c08ed2fa21109d0af7b789c3907c7d6b2f6daf90224a74a2781dc4907c7d6ab59bbc9677e7ae11a03a32892eb6e44f2203921b8bb16e26b6c5407649969bea1d424b38d3435948b2a471044e6fef6f138720f8fad56b3e7fbe4f9ffa4a7cf7227efcc635ef6176f28e8ce3819d5d24d6f6895a4c53d4e1330f01a9b71e915395ca460c11f00ea0ae8294114250621c22277a50473401e90557afadd061d706c05719f4a03d15b1dfe2bdede270e41f1f5acfffafa4a6e44e37e661967ef6f138720f8fad56b293ffc2719d7ccd92530a1bdc9a75cd3265d9b7d4a4ba323f5ee10ff9dfe4b3c6f5b03a6
]

private def stream10_1 : List Nat := [
0x43c07b8920f8fad56b211a4a9f33f9b8cba37a75e0322ff897161d168bb89c3907c7d6b2a359b09c675f01f498317d2d03a320cd58d663526306a5091b65b4636c967ef6f138772a20f8fad56b3e7fbea819bffc26928ff1e9138de19d5f1feb97e4bfd9f0f017fc746308306bbbe46887209b18d972c1c25c70d66d1c7dede270e41f1f5acf9fefa8d25c7fe929856789de51be8fd7b01a9b5a47019fb89f5b6e573b84426a2dfdede270e41f1f5aad6464bdf8be49428f727b0e3c7b440493a2800f7b789c3907c7d6b3e7fbfff84d251858b58ea13be53e59f4f7c634a509a4ea19fbdbc3907c7d6ab5464e8ccfff548202f4c6b4132203b94762e82847c0cfdede270e41f1f5aad67cff7c9f3ff09a4a3e58d37261149b0dd1a478fbdbc4e1dca883e3eb55acb3c2719d7dfe12515004e66c1b,
0xb0cc218d2ecff496f94b1817178fbdbc4e1dca883e3eb59cdc675ff4a4a09c6f7f854087e4b843b006d72a35c7c5e6f713e3eb59708d7de219fbdbc4e1c83e3eb55acebe9284e1b913b841fdd812b929036bf0c799471f7b789c3907c7d6ab592d2d7d25372274cd86ec07f5cba043f7b789c3907c7d6ab59cda977fe138cebfe9e3a4a33c4e37d170a1b47bb03a3265a7497d490e8780eabd947a47ee2483eb55acf2d6c11e1375c7dec3bb3f8db13654c3d9292e1a11740d5640bcc3f7b789c3907c7d6ab59cda8d04e33affa61e029289bcb40e8c626ba990e3521b639071c4aeb0e9e694964b58ffd1c5f13641e8bbdbc4e1c83e3eb55ace6fff09c675ff4fd433ab4946789f0a1b7604cb4dca1f528a035b65d08362f6b0ef3767f1b69126c74687a5c34231f33f713eb582c97fb3f194b826c,
0x1ca8924a23d6e44edc4e04a5c8fc97ff7f85bb356a286756c2c035323dadb29b17f0e02e5f51d88d2a30f784084346dc8fdede270fe3eb55aca566be698ba4a1a934d72ec003dede270e41f1f5aad64c64b3b8cba324a2e148ee44e95c7b5b62a238ca7bea38d0c40cd2a745dede270ee5441f155acf9fefaa05dfe6629ffa4a3fc3a36e44e97bb0ceaded28af8ce5095869811da5f442213abbdede270e41f1f5aad64f7e7fbfff84d2516d8bfb72271e26007bce29815177b789c3907c7d6ab593192cefcff9ba324a1962e118a48ee44ebac95c7ba19511d9265f51a19c6876866953bbdede270e41f1f5aad64ad944129a33afc4d25171b7227b0eecff23dfba03a37cea4d591fbdbc4e1fc7d68fcdffe138cebff50ceaf8f92ff29e3bb7d918e5cdef6f138720f8fad56b30fffc2719d7d2509f372f9,
0xaacab0ab8794e24d586dc2c50fdede270e41f1f5aad642719d7cbf9741252f3b91397e3b0265f50e018c9aa8176a6cac9c067aef7b789c3b95107c7d6ab593fddc3fff09c675f2d259c54049427c7f8dc89d9da9ff30dd8f899cab6ce0c7186b005a49831ff7b787f1fff57f50cf1eef7b789c3b9578fad67259fff84e33af9fd501fe1ff77abfae14a78e595dc00ffbdbc4e1c83e3eb55acf9fefa4a6e44ecec1bafc31ee0cf046b18bbba401cb497fef6f138720f8fad56b2138cebe929b913bb02e4366a44e1767f4ae5ac7fadb1ff7b787f181ffeaaff7fef6f138720f8fad56b319d7d4492511e8d3b95f82d6b969f03bdbc4e1c83e3eb55aca87ff09ebfa999424a5e626277da3847d4a7bff7b789c3f8fafff09ebfabfa94f14d2d65def6f138720f8fad56b39bffc2719d7eb7c3,
0x156b2ff09c675fc286d25372277604cb4dca1f514616d97438e700405959ec0f8666138b89ddbe85def6f1387f1f5844fb3ff09c64521c10f9317bdbc4e1fc7d6b32b9ddbfff84f5f2aa30083661083030d4093107f38fbdbc4e1c83e3eb55aca4104e33af98317d24a1dfc777b913a5639400cd3a0939351254cbcaa82a91c253df51ec9ef208b231e422cf990e8511ffbdbc4e1c83e3eb55acc4eec2719d7e011ffc74942f647edc89de514d8701f519ef79c5204380bbdede270e41f1f5aad663eb04cf9c24113de4652516c87a0813729f46dc2c4cfdede270e41f1f5aad66f2a1d186f5f93fb29e3848cebe02b64928905b9a7bea1c03de3550f20b10a221d71f7b789c3907c7d6ab590de494f6be02928904274cb4df521ef797950cded543d033ca57fef6f138720f8fad56b254519d7d5311f92515437227554,
0x1fe32f7ff1d511becf05d3c70316a6da2a646b05f1160b970684c4c789ef2ef7b789c3f8fad659fe7fbe1349469a8c7ed8f50ae843d9fbdbc4e1c83e3eb55acfbe929b9139c07ec808171524803ca89fef72b3d8cc9467c9fbdede270e41f15967fbe9146b09297757adc89d2115f2088a34ee18a18877443a14267ef6f138720f8fad56b21bf7d20920125227b913bde33ce03231e405cf88f60a367ee27d7c550b3e328fccfdede270e41f1f5aad659f52e91ffc2719d7e0a1709250eab72e50f8c38095ca918b536826d15324f23588361e4d3a092fa4763147bcdfd57c18e57ec5ef6f138720f8fad56b3e7fbfff84d250b5bdadb09d1f94492b1ca2ee6965f1f71241f5aad66573bb7fcff7d5d0a426a2860121c5f09002783057a7c86ca357e18ea7be32771a52e80c51d41551a6239ab0809ffbdbc4e1c83e3eb,
0x3b789c3907c7d6b3afa4a6e5334fb95bfbdbc4e1c83e3eb55acbfca75f0da4a2402416e44eeb3b24cbea15435f3de02ecfdede270e41f1f5aad642719d7d741251fe2776069a65461f51aed7cf71a99013ff7b789c3907c7d6ab5967fbf9749417e72edc89d9d93e1feffdede270fe3eb5968489f9fefffe8f49018567c5f015c999fbdbc4e1dca883e3eb55acb6a49ffc2719d7d450c1120372275086caa99e61c55509c10e319415029f52688ec0fa95fb5c3dc10162f7b789c3907c7d6ab59fff5f834494202dc89cdb9fe6b109c890ef02cccfdede270fe3eb55acebe9289969b5628c09f11686cffdede270e41f1f5aad67ff09c675faa92e1549447acdee44eeb6d7b2213f9c623f33b3ae53da722fa961bdc38d43ca9174337bdbc4e1dca883e3eb55acffe138cebfab0cfd5252ef7227540,
0x928271c07d43ae3d97f15140266f8aba832031485c3c8e259bdede270e41f1f5aad660b35f712494dc89ce0337bdbc4e1c83e3eb55ac9ffff09c675f52e0191494dc89ec3c9bb51c4ae5b6cd94d563591ea9edaf640efa88fc764550e34d3879522e814ef6f138720f8fad56b38b29fff5f17a17e17c72e494dc89df50db9dca9e2e87187c00529dede270ee5441f1f5aad65fe52138cebeba0a84928c78a802776069a65ee0172026004808994ee27d6ab590debe900905136be7bc6c816005d121ffbdbc4e1c83e3eb55ac94bff5f0da4a2402416e44f136be7bc6f95402e53bdbc4e1dca883e3eb55aca9a66f16cf09c675f79454249454013fecd39741a6995187d47b86be20281480cdeaadd6c64d902c00ba2440ef6f138720f8fad56b2b90dc675f48048249475c1c4edf3527d434a34bdc3de35f02ffbd,
0xdede270e41f1f5ac94ffe138cebeb04ae8abca7ca3cac0928e8ce80bad0a83ff925a86aa496a53bdbc4e1c83e3eb55acffe138cebeb84928badb913b3f0a8ad1e2175c576d794d6f8639efd4491e9b898ea5c032361e4e6d4728a53bdbc4e1fc7d625ffc2719d7d85832f299bf1adb65e03e3e6f7b789c3907c7d6ab5953609c675f
]

private def stream10 : List Nat :=
  (List.flatten [stream10_0, stream10_1]).map (decodeChunk 11 256)

private def exportData10 : List (Nat × Nat × Nat) := [
(0,0x0,0x0)
]
private def exports10 : List (Nat × (Nat × Nat)) :=
  exportData10.map fun (i, bits, signs) => (i, decodeClause 1 bits signs)

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 65) (baseMask := 0x3531b57dfd31fd3000500000001ff860079508060080779df0410101008d6ff70c30000000f4eba08004030b000fc3041084200000e9e78a81a3ff300a9e78a15a3ffb0029946402420fffeff3fe735fbbff0d002802294202106805880202fbf0ef3e21220fffa0a9be24418fff54aa0180c00f76eb56d57ffff000e85655fbff7000ca56d5efff70007ffbaa54f04000ffebfe54f00000eb52d57ffff00001afcb0867ceb8781bfeb0a7feeb83018f42086584b869c0c9adc180004cdd0c9adf390006c62e0216700610b3e2e001852040031e3e888b770030b3f975391afdc00478e272200c0800ffdbf7ff66f4f5671fefff9f36f5679bffff9fbeffe47b58c70011bb679fb9e90bb4f5) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 77) (baseMask := 0x353dbd3bfd11fd3000000000000ff8e888440000102040b5d043044180065fbd8f11800080e56ba7bc260507800bcd8c118c000000efe70205e5a7200ebe70655a3b7200000040004008100e50c400400f4fc000e084480940808f040824063477ef7e806d0ffff6782050610dffffef03809e0ff7eb1040fe3a70006b5645fffdf000eb56c5fffdf000fcebba54751000fffbff54dd9000e956f5fbfff000010fc20065ce380004bc328678eb8641120008e512797db8000851000060df0816cd708006c22a021a00041030822889004041012c3a8c9dbe0010bb2120a80899e2140102000000000098ff7fffa030f3679fffff9fb6f5ff7fffffffffffe4f85ac70001be669ffbe50fb4f5) (importMask := 0x7ffffffe5feef70efffdfbfdf757a55c5ffed7bbffddfdcfefe7fd77f76190a3a772eae812)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 56) (baseMask := 0x1753005203510052000000010001f7bc1000010c00000131ff000080000000ebed8ef200084b8eb63a6720305000f8ed0671c000400ffe30005a5b3200ea6dbef3be7cb00040040000009933dbf2eb60581df00800060000800f0aac0e0400020f5bf20f86000002b52941bdbdfffeb5e914de20fffab54d5f6fff000ea56d5fbb9f000aa52d5ffdbf000f4efab594400006b56d55bdf90105b70f5ffdff0000000a00861a7987111b9921871f600101b1121a4184009f8c90190000068df8c9edf680006ce0e0e063c061911236084000000010e3e4e7be60259bb0305872d95b40042001424010000659ffbdb6690f6259f7fff9fb6f15e7cf4f5f1eb48e4fd5ac50481bf679ff3cc1e9475) (importMask := 0x3fc8b3d202422c548d3916e41cd380484b177199258eac382b4304280ba0a20000800900110f91509045534812820213881a0c6cb91ee457e501a3f7ee06)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 68) (baseMask := 0x1f53015319501fd2000000010353fffe1080410000008007cf018014002200eb63b636a009effebefa694078d900ea619e70a008800fff0919c4794000abe4aa17bff0100010081000824253daf0a443eb7fd00010001ff1081108000000804875bfd7ad36a84e7e254d57ef3fff7eb56954cdfcfff66766deeff7000feff31ffbae000ea56d5ffefb0005ceffbc8f5d000ab56d55fffd000ff7affff7b5000000000086986185079b19610e1d6800e930800869d60081080619c0019c9fc08d6cff9011edc060a9308064809c2800c020001020e3e4efffe06393b05a9983c61e000961c0001006002f7fff7eea78d7e679fffff9fb6f5fe79fcfde17bfae4fa7bc70895ff679f7fd10eb4d5) (importMask := 0x3fbcd3b7e7f75fc87fa0fed88af4eb73dabbb74823d69700c02a30bb697ae307d0273598a44241906fc108802c0471460050c4ebc102c01056c0d009200108001001103910a1801125010020034a9180460381e4048a2516b8ae838)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 54) (baseMask := 0x1b531bd3dbd11fd7000019521b53ff040002000001000288b8049440000053ebe330a61fff5ffebe3821400a0000ef800a31027f900b71041084100000ebef0a15975000000000000000000ea6706d064a1372f18e003418a088030088848001cffffffdb6ddeffeb56d5ffffffffab56d5ffffffffe10222f00000007def21d0000000eb56d5df200000d4afafa4f3f000eb56d5fffff0047cefaaa18100000102040069c2904101e0811c600220d11698fc520006c02400008610219762406a6f69879b7800c001a800001840e040000000032e3ecefffe0238ba0000040040720042020004500090ffffffff7ff558679fffff9fb6f5ff78feffe16beb648d73c70e94bf679f7bd00eb6e5) (importMask := 0xfdfbe3df94a0cd3be76fe5ddfffcebf736df8000880e03000404404aa188114800030020000840004411a2241000200a02a30003060200c0083209238a21203abe7108a04006104540800021c430600090c482c002500000000000000a08000000003080000800054100000000000040000110020104100886100)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 62) (baseMask := 0xb53035303511753000000530001fa860028048105000000e9010000480000eb45363004400e4ebeba6300607000ebe98ed103a0000b790410c4105100e9e5880193dfa009000a602004400ff7ff77f369d3f0000088005600004e200200000005f7604f9000803eb50159d9fff7feb5601fcc24fffdeffbf2f7f90007cef01d0f42000eb56d5ffffd000fdaf8bfc601000eb56d5f7ffd000d661befb7d90000000004869861849f9f1961c61f40015911020061d480a1008a098044000e14ceedff06203b6208627f20470ab02808d090001020e3c0eefd60470bb424dff4572c00041110400000150c0ff639f4fd15b2512ffff9fb635df7bfefde17b2f649f7bc70e95dd649f7fe00fb4f5) (importMask := 0x1d76324ba9fe77fc101120e7f316047095023ba78341698f40c4a48166bfefed7d99c100d1131a0f00b4606b140908bffbefefe81d1d2d0e68c0493026100094ac00215a8723f90383a4ffb84097e42449043d699adaa6112193577605c42001146c08cc00484355c0410d14ac502901040c05008000008000001006010800f1007c12822030998e1460201146e0fb5162b8b801)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 68) (baseMask := 0xb5303575bd51fd31bd31b570353ff960000000131102409fd0c8084000012fb27733dfdb01fdebe600278c87a00f7f94f1ca4c5000b51041084000000e9ef2a3400cfd0000062a01000280e961fd5b1ad7d00000940049086110a02b830000001cebffff102eb7e112d4fffffd7fbfffffff85af7fd2fd01887e200076ebfbc1703000eb56d4fffff0003cafbfd7127000ffffe5fffff15c54fb2b34fd70000000000861861871f9f9ef166196001d1308e1061006080080218b042075e06c6ef6f86717f02e0012500011310260010020000b7e2e9abeff9a79bf15cd8c605060034228ae00000400bcbf2becfeb94e251fffdf9fb6f5de78fcf5f17bab449f6bc70e94f7679f7be79f94b5) (importMask := 0xffffe7fffeffffefbdffd80006bfff7da7ff0200020020470580347fdcdf744fd0644b7a90877bb79bf8080840000002008100001010901581450a380b19a1fffff75e51e04c0b3293f3c0cd880c9f486409b97b49011081a23c0cb0becbf30002020200000812080180c10220042000a4400011cbc18e00200431740510c40ac50200104080500210880800000100311021050025400022010890a00e298001d00e2416ab86c80)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 60) (baseMask := 0x174703571fd51fd71bd11b571b57ff020000000000000000000000000800845001434b7f946ff63a18643bc5c200ff7b455c4500000fff1a08c0580000ebefaad003e2100000000000000002009000406914b60000000300080000606020404000cef6fcb541effbd76ff4bffdfff09c9dfdf95efff43760e3a2690006fdfffffbe3000eb52d5fffff000bcaf2980100000ff76efeffff3cffb77abfc7a300001020100c5848004a49110500120700409a8008001030100000005000000fc6cfef6b8e205b000004086187983000000000006103a000428e79a718f0000020010000000000008000000f6fbdfff7ab3e02107ffda9f26f4fffffffdfffffee4ff7bc70e95ff670a6fc70e9431) (importMask := 0x3fffffffff9cfff7d54defdfffe56f7ec7fef6dffee8d7d5ffa67b540001001130080100200200014312033f1151a209000030495802e0902167c09906c9286357d620045700800000000024a00800014941807916188fc03d0368102022691010002083e58f640c04500012000010848000094036c02ac0b08e20408120a1202000105290c414338202a04862048ea44629000602772f5c4818400ff63480000806000200a8800084010020410931005111020010c888005000064100002906e84010)
    (exports := exports7) (chunks := stream7) hF hU h7 (by decide +kernel)
  have h8 := append_valid h7 hb7
  have hb8 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 53) (baseMask := 0xb531fd303551fd7005100010357fb860080008401100007e8000004000020f801e4b21a6a4aee2699e71a4bcf00ff9ee5b000090005773404c0181000a3eb8a52039d900100040000008c0537f06ba789567000400000000000000c40000000040eefdec2b9ef73a713e18d9cfffafffffccdbcfff210f6fbf17b000ac8fffff97f000a906d5ff97f00074ff0180740000ff7701ccfe6018ad0763f496700001236008e18e38e51bbb801871b70200900001078c0001a20012500000505fe0ffed6001871a00c0402d96610f20080000004000ce00c469af9e498f8191044071e24008000800800010d7ef7ff6befd4e2307ffdb9f16f5fffbffffffffffe4ed7b850095ff079e7bc70eb475) (importMask := 0x3fffff6f1c2e99afd98881fdd99e050edf995fa2c014083818800011ec880037b9f7bf87c5bcfffc6a474730311ca0000000030040000420107fffd50048028023da6ba230512a5110e48a298500a0850462402216600200df770b704460a2e04a05116f41805892188ec03143280021302c1a00502080401b400440603000900004c00008080206402340a08a23e6a172bf9b7119ecd7548c10b24e2b349a75c406646500804121c39f5e6218600c9ffc40000803008000448020902307000002044007f780046008000400181b6000c22102300044)
    (exports := exports8) (chunks := stream8) hF hU h8 (by decide +kernel)
  have h9 := append_valid h8 hb8
  have hb9 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 66) (baseMask := 0xb5317531fd51fd71b510001df57ffe604000000010208a048000084002211cb116378c20f4ffe0e98251b49ce00ffff0138400b000bdf7424841c7500ebeb2ef401c9c0000000000005680523600a06d0fdb9000020001000000004c000080027b7efe9579dfff43c95ffd6fffffbf57ffacffcfffad9fef1e121000efdbff76fff000e956d5ffb7f000f7efab94790050feff89a8fe7020ed4742f4f670000029010a61ee9801d0f16d08718a0c031001512680488116090812000070dfe8bfefe0818f5a008001ad9c718fa00000900040006e02d42def9e798f0039804870a280000000000000009ffffff8c7d2c1679fefff9fb675ffffffffffffffe4fd7ac50295fe27027fc70eb6f5) (importMask := 0x1fffffffffffffdffffeffafffffbfdffc002829ceedadcff2ffffe9ee25b3e77b1c949226004003810908011f6dc7077ab7bf7c7ff1edffffe470f3630572000000211000800202002180556000100011effc92ffff47c799be0880b0b00886c2d62548002000002c90672f4e04024a8001c0bb26180581208524035407e0121102d0800400084295a5048400220120000049004000800204002c0a48a007b215160988840848250c218b18a03604a7d82688544ca0268424b0d442bda634c16d80000080c008200418003808103000122150055100000000008044000060080032102800844)
    (exports := exports9) (chunks := stream9) hF hU h9 (by decide +kernel)
  have h10 := append_valid h9 hb9
  have hb10 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 533) (fuel := 63) (baseMask := 0x35703575fd51f570b511b5709577ea600000000000000000800008000002000000ac3e05806fa8a80a50835c800aded0010005c200a510410840200006be024300788000000000000000000000003000034000010000000000002020000000006f706e76790bdb8cae63f557dffde150de17ffdb1b805826be000000e633ae75fdf000485655ffff7000fc738a74f79048ebfe01e8fe7040fcae29f0647000404800049042030012010000310000191200850000040000000008000000ffeceff799e783000000000418218600000008a100000e00c465c79e698f0000800400000000000000000000f6ffbaf56ff708469bb1ed03b054ff7ffdfffdffffe4ff7bc70e95ff27126fc70e96f5) (importMask := 0x3ffffffffffffffffffe1010009230010710043e05804345024e400280802bc7e20f2de346024663c0a8002ee040a00100016341983bc0841027e2490efab4078fd5fdfbb5b46991000002900000000070200000002218015001008008202000001100a4004ec718bd4d7e233d0000480001c400000000400028000208c021000a2418510020001c0001010100000000c03302744800000001040010401180080220000000208a000b400040088000001008c0103000012002549000806448001200090d403898602c1a0400000804000000018001000001004200310044000000000108004000064000030102004810)
    (exports := exports10) (chunks := stream10) hF hU h10 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb10 (0, 0) (by decide +kernel)
  simpa using hv
