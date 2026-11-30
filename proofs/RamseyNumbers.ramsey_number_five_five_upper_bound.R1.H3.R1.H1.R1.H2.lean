import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1

/-! Sort the six neighbours of vertex zero by their adjacency to three fixed
vertices, and refute the resulting Boolean constraints by checked resolution. -/

-- Resolution verifier adapted from the accepted proof of
-- RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.
namespace OMA.R55Replay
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

end OMA.R55Replay

namespace R55Graph

open Finset SimpleGraph

private abbrev V := Fin 17
private def outer : Fin 1 ⊕ Fin 16 ≃ V := finSumFinEquiv
private def inner : Fin 6 ⊕ Fin 10 ≃ Fin 16 := finSumFinEquiv
private def near (i : Fin 6) : V := outer (.inr (inner (.inl i)))
private def far (j : Fin 10) : V := outer (.inr (inner (.inr j)))

private def reorder (p : Equiv.Perm (Fin 6)) : Equiv.Perm V :=
  outer.symm.trans <|
    (Equiv.sumCongr (Equiv.refl (Fin 1))
      (inner.symm.trans <| (Equiv.sumCongr p (Equiv.refl (Fin 10))).trans inner)).trans outer

@[simp] private lemma reorder_zero (p : Equiv.Perm (Fin 6)) : reorder p 0 = 0 := by
  change reorder p (outer (.inl 0)) = outer (.inl 0)
  simp [reorder]

@[simp] private lemma reorder_near (p : Equiv.Perm (Fin 6)) (i : Fin 6) :
    reorder p (near i) = near (p i) := by simp [reorder, near]

@[simp] private lemma reorder_far (p : Equiv.Perm (Fin 6)) (i : Fin 10) :
    reorder p (far i) = far i := by simp [reorder, far]

private def anchor (j : Fin 3) : V := ![far 1, far 4, far 0] j

private def score (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin 6) : Nat :=
  (decide (G.Adj (near i) (anchor 0))).toNat +
  2 * (decide (G.Adj (near i) (anchor 1))).toNat +
  4 * (decide (G.Adj (near i) (anchor 2))).toNat

private lemma reorder_score (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : Equiv.Perm (Fin 6)) (i : Fin 6) :
    score (G.comap (reorder p)) i = score G (p i) := by
  simp [score, anchor, SimpleGraph.comap_adj]
  by_cases h₀ : G.Adj (near (p i)) (far 1) <;>
    by_cases h₁ : G.Adj (near (p i)) (far 4) <;>
      by_cases h₂ : G.Adj (near (p i)) (far 0) <;> simp [h₀,h₁,h₂]

private def fixedMask : Nat := 4139306683456

private def fixed (u v : V) : Option Bool :=
  if min u.val v.val = 0 then some (decide (max u.val v.val ≤ 6))
  else if 7 ≤ min u.val v.val then
    let j := max u.val v.val - 7
    some (!fixedMask.testBit (j * (j - 1) / 2 + (min u.val v.val - 7)))
  else none

private lemma fixed_comm (u v : V) : fixed u v = fixed v u := by
  simp only [fixed,min_comm,max_comm]

private lemma fixed_ordered_sound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hNear : ∀ i : Fin 6, G.Adj 0 (near i))
    (hFar : ∀ i : Fin 10, ¬ G.Adj 0 (far i))
    (hMask : ∀ i j : Fin 10, i.val < j.val →
      (G.Adj (far i) (far j) ↔ fixedMask.testBit (j.val * (j.val - 1) / 2 + i.val) = false))
    (u v : V) (hlt : u < v) (b : Bool) (hf : fixed u v = some b) :
    decide (G.Adj u v) = b := by
  have hv : u.val < v.val := hlt
  rw [fixed,min_eq_left hv.le,max_eq_right hv.le] at hf
  by_cases hu : u.val = 0
  · have hu' : u = 0 := Fin.ext hu
    subst u
    by_cases hsmall : v.val ≤ 6
    · let i : Fin 6 := ⟨v.val - 1, by omega⟩
      have hi : near i = v := Fin.ext (by change 1 + (v.val - 1) = v.val; omega)
      have ha := hNear i
      rw [hi] at ha
      simp [hsmall] at hf
      simp [ha, ← hf]
    · let i : Fin 10 := ⟨v.val - 7, by omega⟩
      have hi : far i = v := Fin.ext (by change 1 + (6 + (v.val - 7)) = v.val; omega)
      have ha := hFar i
      rw [hi] at ha
      simp only [if_pos hu, Option.some.injEq, decide_eq_false hsmall] at hf
      simp [ha, ← hf]
  · by_cases hlarge : 7 ≤ u.val
    · let i : Fin 10 := ⟨u.val - 7, by omega⟩
      let j : Fin 10 := ⟨v.val - 7, by omega⟩
      have hi : far i = u := Fin.ext (by change 1 + (6 + (u.val - 7)) = u.val; omega)
      have hj : far j = v := Fin.ext (by change 1 + (6 + (v.val - 7)) = v.val; omega)
      have hij : i.val < j.val := by dsimp [i,j]; omega
      have hh := hMask i j hij
      rw [hi,hj] at hh
      simp only [if_neg hu, if_pos hlarge, Option.some.injEq] at hf
      rw [← hf]
      change decide (G.Adj u v) = !fixedMask.testBit (j.val * (j.val - 1) / 2 + i.val)
      cases ht : fixedMask.testBit (j.val * (j.val - 1) / 2 + i.val) with
      | false => simp [hh.mpr ht]
      | true =>
        have hn : ¬ G.Adj u v := fun h => Bool.noConfusion (ht.symm.trans (hh.mp h))
        simp [hn]
    · simp [hu,hlarge] at hf
private abbrev Lit := V × V × Bool

private inductive Row where
  | clique (vertices : List V)
  | indep (vertices : List V)
  | maxDeg (center : V) (vertices : List V)
  | minDeg (center : V) (vertices : List V)
  | order (left right : Fin 6) (badLeft badRight : Fin 8)

private def pairs (color : Bool) (vertices : List V) : List Lit :=
  vertices.flatMap fun u => (vertices.filter fun v => decide (u < v)).map fun v => (u,v,color)

private lemma mem_pairs {color : Bool} {vs : List V} {u v : V}
    (hu : u ∈ vs) (hv : v ∈ vs) (hlt : u < v) : (u,v,color) ∈ pairs color vs :=
  List.mem_flatMap.mpr ⟨u, hu,
    List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true hlt⟩, rfl⟩⟩

private def scoreLits (i : Fin 6) (code : Fin 8) : List Lit :=
  (List.finRange 3).map fun j => (near i, anchor j, !code.val.testBit j.val)

private def Row.lits : Row → List Lit
  | .clique s => pairs false s
  | .indep s => pairs true s
  | .maxDeg v s => s.map fun w => (v,w,false)
  | .minDeg v s => s.map fun w => (v,w,true)
  | .order a b l r => scoreLits a l ++ scoreLits b r

private def Row.shape : Row → Bool
  | .clique s => decide (s.toFinset.card = 5)
  | .indep s => decide (s.toFinset.card = 4)
  | .maxDeg v s => decide (s.toFinset.card = 8 ∧ v ∉ s.toFinset)
  | .minDeg v s => decide (s.toFinset.card = 11 ∧ v ∉ s.toFinset)
  | .order a b l r => decide (a ≤ b ∧ r < l)

private def SatLit (G : SimpleGraph V) [DecidableRel G.Adj] (l : Lit) : Prop :=
  decide (G.Adj l.1 l.2.1) = l.2.2

private theorem codeBits : ∀ code : Fin 8,
    (code.val.testBit 0).toNat + 2 * (code.val.testBit 1).toNat +
      4 * (code.val.testBit 2).toNat = code.val := by decide +kernel

private lemma score_of_no_lit (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin 6) (c : Fin 8) (none : ∀ l ∈ scoreLits i c, ¬ SatLit G l) : score G i = c.val := by
  have bit_eq (j : Fin 3) : decide (G.Adj (near i) (anchor j)) = c.val.testBit j.val := by
    have h := none (near i, anchor j, !c.val.testBit j.val) (by
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    unfold SatLit at h
    cases h₁ : decide (G.Adj (near i) (anchor j)) <;>
      cases h₂ : c.val.testBit j.val <;> simp_all
  unfold score
  rw [bit_eq 0, bit_eq 1, bit_eq 2]
  exact codeBits c

private theorem Row.witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.CliqueFree 5) (h4 : Gᶜ.CliqueFree 4)
    (degrees : ∀ v, 6 ≤ G.degree v ∧ G.degree v ≤ 7)
    (sorted : Monotone (score G)) (row : Row) (hshape : row.shape = true) :
    ∃ l ∈ row.lits, SatLit G l := by
  by_contra h
  have bad (l : Lit) (hl : l ∈ row.lits) : ¬ SatLit G l := fun hs => h ⟨l, hl, hs⟩
  cases row with
  | clique s =>
    have hs : s.toFinset.card = 5 := of_decide_eq_true hshape
    apply h5 s.toFinset
    refine ⟨?_, hs⟩
    intro u hu v hv hne
    have hu' : u ∈ s := List.mem_toFinset.mp hu
    have hv' : v ∈ s := List.mem_toFinset.mp hv
    rcases lt_or_gt_of_ne hne with huv | hvu
    · simpa [SatLit] using bad (u,v,false) (mem_pairs hu' hv' huv)
    · have hadj : G.Adj v u := by simpa [SatLit] using bad (v,u,false) (mem_pairs hv' hu' hvu)
      exact hadj.symm
  | indep s =>
    have hs : s.toFinset.card = 4 := of_decide_eq_true hshape
    apply h4 s.toFinset
    refine ⟨?_, hs⟩
    intro u hu v hv hne
    have hu' : u ∈ s := List.mem_toFinset.mp hu
    have hv' : v ∈ s := List.mem_toFinset.mp hv
    rw [compl_adj]
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with huv | hvu
    · simpa [SatLit] using bad (u,v,true) (mem_pairs hu' hv' huv)
    · intro hadj
      have hno : ¬ G.Adj v u := by simpa [SatLit] using bad (v,u,true) (mem_pairs hv' hu' hvu)
      exact hno hadj.symm
  | maxDeg v s =>
    have hs : s.toFinset.card = 8 ∧ v ∉ s.toFinset := of_decide_eq_true hshape
    have sub : s.toFinset ⊆ G.neighborFinset v := by
      intro w hw
      rw [mem_neighborFinset]
      simpa [SatLit] using bad (v,w,false) (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩)
    have bound := Finset.card_le_card sub
    rw [hs.1, card_neighborFinset_eq_degree] at bound
    have upper := (degrees v).2
    omega
  | minDeg v s =>
    have hs : s.toFinset.card = 11 ∧ v ∉ s.toFinset := of_decide_eq_true hshape
    have sub : s.toFinset ⊆ Gᶜ.neighborFinset v := by
      intro w hw
      rw [mem_neighborFinset, compl_adj]
      refine ⟨fun h => hs.2 (h ▸ hw), ?_⟩
      simpa [SatLit] using bad (v,w,true) (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩)
    have bound := Finset.card_le_card sub
    rw [hs.1, card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin] at bound
    have lower := (degrees v).1
    omega
  | order a b l r =>
    have hlt : a ≤ b ∧ r < l := of_decide_eq_true hshape
    have ha := score_of_no_lit G a l (fun x hx => bad x (List.mem_append_left _ hx))
    have hb := score_of_no_lit G b r (fun x hx => bad x (List.mem_append_right _ hx))
    have hs := sorted hlt.1
    rw [ha,hb] at hs
    exact (not_lt_of_ge hs) hlt.2
private def edgeIndex (u v : V) : Nat :=
  let j := max u.val v.val
  j * (j - 1) / 2 + min u.val v.val

private def endpoints : List (V × V) :=
  (List.finRange 17).flatMap fun v =>
    ((List.finRange 17).filter fun u => decide (u < v)).map fun u => (u,v)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem endpoints_ok : ∀ u v : V, u ≠ v →
    endpoints[edgeIndex u v]? = some (min u v,max u v) := by decide +kernel

private def assign (G : SimpleGraph V) [DecidableRel G.Adj] (i : Nat) : Bool :=
  match endpoints[i]? with
  | none => false
  | some (u,v) => decide (G.Adj u v)

private lemma adj_bool_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    decide (G.Adj u v) = decide (G.Adj v u) := by
  by_cases h : G.Adj u v
  · simp [h,h.symm]
  · have hn : ¬ G.Adj v u := fun t => h t.symm
    simp [h,hn]

private lemma assign_edge (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) :
    assign G (edgeIndex u v) = decide (G.Adj u v) := by
  unfold assign
  rw [endpoints_ok u v hne]
  rcases le_total u v with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    exact adj_bool_symm G v u

private def litBit (l : Lit) : Nat := 2 ^ edgeIndex l.1 l.2.1

private def masks : List Lit → Nat × Nat
  | [] => (0,0)
  | l :: ls =>
    let (pos,neg) := masks ls
    if l.2.2 then (litBit l ||| pos,neg) else (pos,litBit l ||| neg)

private lemma bit_of_mem {l : Lit} {ls : List Lit} (hm : l ∈ ls) :
    (if l.2.2 then (masks ls).1 else (masks ls).2).testBit (edgeIndex l.1 l.2.1) = true := by
  induction ls with
  | nil => simp at hm
  | cons y ys ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst y
      cases e : l.2.2 <;> simp [masks,e,litBit,Nat.testBit_two_pow_self]
    · have hb := ih h
      cases e : l.2.2 <;> cases f : y.2.2 <;>
        simp_all only [masks,Bool.false_eq_true,reduceIte,Nat.testBit_or,Bool.or_true]

private def Row.clause (r : Row) : Nat × Nat :=
  masks (r.lits.filter fun l => decide (fixed l.1 l.2.1 = none))

private def Row.checked (r : Row) : Bool :=
  r.shape &&
    r.lits.all (fun l => decide (l.1 ≠ l.2.1 ∧ fixed l.1 l.2.1 ≠ some l.2.2)) &&
    decide (r.clause.1 &&& r.clause.2 = 0)

private theorem Row.sound (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.CliqueFree 5) (h4 : Gᶜ.CliqueFree 4)
    (degrees : ∀ v, 6 ≤ G.degree v ∧ G.degree v ≤ 7) (ordered : Monotone (score G))
    (hfix : ∀ u v : V, u ≠ v → ∀ b : Bool, fixed u v = some b → decide (G.Adj u v) = b)
    (r : Row) (hc : r.checked = true) :
    r.clause.1 &&& r.clause.2 = 0 ∧ ∃ i,
      (r.clause.1.testBit i = true ∧ assign G i = true) ∨
      (r.clause.2.testBit i = true ∧ assign G i = false) := by
  simp only [Row.checked,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hshape,hstruct⟩,hdis⟩ := hc
  obtain ⟨l,hl,hSat⟩ := Row.witness G h5 h4 degrees ordered r hshape
  have good : l.1 ≠ l.2.1 ∧ fixed l.1 l.2.1 ≠ some l.2.2 :=
    of_decide_eq_true (List.all_eq_true.mp hstruct l hl)
  have free : fixed l.1 l.2.1 = none := by
    cases e : fixed l.1 l.2.1 with
    | none => rfl
    | some b =>
      have h := hfix l.1 l.2.1 good.1 b e
      change decide (G.Adj l.1 l.2.1) = l.2.2 at hSat
      have hb : b = l.2.2 := h.symm.trans hSat
      exact (good.2 (e.trans (congrArg some hb))).elim
  have hmem : l ∈ r.lits.filter (fun x => decide (fixed x.1 x.2.1 = none)) :=
    List.mem_filter.mpr ⟨hl,decide_eq_true free⟩
  have hb := bit_of_mem hmem
  have ha : assign G (edgeIndex l.1 l.2.1) = l.2.2 := (assign_edge G good.1).trans hSat
  refine ⟨hdis,edgeIndex l.1 l.2.1,?_⟩
  cases e : l.2.2
  · exact Or.inr ⟨by simpa [Row.clause,e] using hb, ha.trans e⟩
  · exact Or.inl ⟨by simpa [Row.clause,e] using hb, ha.trans e⟩

private def rows0 : List Row := [
  .maxDeg 8 [1, 2, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 3, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 3, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [4, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [4, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [5, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 11 [1, 2, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 3, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 3, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [4, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [4, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [5, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 7 [1, 2, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 2, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 3, 4, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 3, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 3, 4, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 3, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 4, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [4, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 9 [1, 3, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 3, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [4, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 10 [1, 3, 5, 7, 8, 9, 11, 12],
  .maxDeg 10 [1, 5, 6, 7, 8, 9, 11, 12],
  .maxDeg 10 [2, 3, 5, 7, 8, 9, 11, 12],
  .maxDeg 10 [2, 5, 6, 7, 8, 9, 11, 12],
  .maxDeg 10 [3, 4, 6, 7, 8, 9, 11, 12],
  .maxDeg 10 [4, 5, 6, 7, 8, 9, 11, 12],
  .maxDeg 12 [1, 2, 3, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 2, 4, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 2, 5, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 2, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 3, 4, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 3, 5, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 3, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 4, 5, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 4, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [1, 5, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [2, 3, 4, 9, 10, 11, 13, 14],
  .maxDeg 12 [2, 3, 5, 9, 10, 11, 13, 14],
  .maxDeg 12 [2, 3, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [2, 4, 5, 9, 10, 11, 13, 14],
  .maxDeg 12 [2, 4, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [2, 5, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [3, 4, 5, 9, 10, 11, 13, 14],
  .maxDeg 12 [3, 4, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [3, 5, 6, 9, 10, 11, 13, 14],
  .maxDeg 12 [4, 5, 6, 9, 10, 11, 13, 14],
  .maxDeg 13 [1, 2, 3, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 2, 4, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 2, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 2, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 3, 4, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 3, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 3, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 4, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 4, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 5, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 4, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 4, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 4, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 5, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 4, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 4, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 5, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [4, 5, 6, 11, 12, 14, 15, 16],
  .maxDeg 14 [1, 2, 3, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 2, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 2, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 2, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 3, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 3, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 3, 6, 11, 12, 13, 15, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked0 : rows0.all Row.checked = true := by decide +kernel

private def rows1 : List Row := [
  .maxDeg 14 [1, 4, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 4, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 4, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 4, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 4, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 4, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [4, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 15 [1, 2, 3, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 2, 4, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 2, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 2, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 3, 4, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 3, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 3, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 4, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 4, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 5, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 3, 4, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 3, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 3, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 4, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 4, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 5, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [3, 4, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [3, 4, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [3, 5, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [4, 5, 6, 7, 8, 13, 14, 16],
  .maxDeg 16 [1, 2, 3, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 2, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 2, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 2, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 3, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 3, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 5, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 5, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [3, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [3, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [3, 5, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [4, 5, 6, 7, 8, 13, 14, 15],
  .clique [1, 13, 14, 15, 16],
  .clique [2, 13, 14, 15, 16],
  .clique [3, 13, 14, 15, 16],
  .clique [4, 8, 9, 10, 11],
  .clique [4, 9, 10, 11, 12],
  .clique [4, 11, 12, 13, 14],
  .clique [5, 13, 14, 15, 16],
  .clique [6, 7, 8, 9, 10],
  .clique [6, 7, 8, 15, 16],
  .clique [6, 13, 14, 15, 16],
  .indep [1, 2, 7, 11],
  .indep [1, 2, 8, 12],
  .indep [1, 3, 7, 11],
  .indep [1, 3, 8, 12],
  .indep [1, 4, 7, 11],
  .indep [1, 4, 7, 12],
  .indep [1, 4, 7, 13],
  .indep [1, 4, 7, 14],
  .indep [1, 4, 8, 12],
  .indep [1, 4, 8, 13],
  .indep [1, 4, 8, 14],
  .indep [1, 4, 9, 15],
  .indep [1, 4, 9, 16],
  .indep [1, 4, 10, 15],
  .indep [1, 4, 10, 16],
  .indep [1, 4, 12, 15],
  .indep [1, 4, 12, 16],
  .indep [1, 5, 7, 11],
  .indep [1, 5, 8, 12],
  .indep [1, 5, 8, 13],
  .indep [1, 5, 8, 14],
  .indep [1, 5, 11, 15],
  .indep [1, 5, 11, 16],
  .indep [1, 6, 7, 11],
  .indep [1, 6, 8, 12],
  .indep [1, 6, 8, 13],
  .indep [1, 6, 8, 14],
  .indep [1, 6, 9, 13],
  .indep [1, 6, 9, 14],
  .indep [1, 6, 10, 13],
  .indep [1, 6, 10, 14],
  .indep [1, 6, 11, 15],
  .indep [1, 6, 11, 16],
  .indep [2, 3, 7, 11],
  .indep [2, 3, 8, 12],
  .indep [2, 4, 7, 11],
  .indep [2, 4, 7, 12],
  .indep [2, 4, 7, 13]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked1 : rows1.all Row.checked = true := by decide +kernel

private def rows2 : List Row := [
  .indep [2, 4, 7, 14],
  .indep [2, 4, 8, 12],
  .indep [2, 4, 8, 13],
  .indep [2, 4, 8, 14],
  .indep [2, 4, 9, 15],
  .indep [2, 4, 9, 16],
  .indep [2, 4, 10, 15],
  .indep [2, 4, 10, 16],
  .indep [2, 4, 12, 15],
  .indep [2, 4, 12, 16],
  .indep [2, 5, 7, 11],
  .indep [2, 5, 8, 12],
  .indep [2, 5, 8, 13],
  .indep [2, 5, 8, 14],
  .indep [2, 5, 11, 15],
  .indep [2, 5, 11, 16],
  .indep [2, 6, 7, 11],
  .indep [2, 6, 8, 12],
  .indep [2, 6, 8, 13],
  .indep [2, 6, 8, 14],
  .indep [2, 6, 9, 13],
  .indep [2, 6, 9, 14],
  .indep [2, 6, 10, 13],
  .indep [2, 6, 10, 14],
  .indep [2, 6, 11, 15],
  .indep [2, 6, 11, 16],
  .indep [2, 6, 12, 15],
  .indep [2, 6, 12, 16],
  .indep [3, 4, 7, 11],
  .indep [3, 4, 7, 12],
  .indep [3, 4, 7, 13],
  .indep [3, 4, 7, 14],
  .indep [3, 4, 8, 12],
  .indep [3, 4, 8, 13],
  .indep [3, 4, 8, 14],
  .indep [3, 4, 9, 15],
  .indep [3, 4, 9, 16],
  .indep [3, 4, 10, 15],
  .indep [3, 4, 10, 16],
  .indep [3, 4, 12, 16],
  .indep [3, 5, 7, 11],
  .indep [3, 5, 7, 13],
  .indep [3, 5, 8, 12],
  .indep [3, 5, 8, 13],
  .indep [3, 5, 8, 14],
  .indep [3, 5, 9, 13],
  .indep [3, 5, 9, 14],
  .indep [3, 5, 9, 16],
  .indep [3, 5, 10, 13],
  .indep [3, 5, 10, 14],
  .indep [3, 5, 11, 15],
  .indep [3, 5, 11, 16],
  .indep [3, 6, 7, 11],
  .indep [3, 6, 8, 12],
  .indep [3, 6, 8, 13],
  .indep [3, 6, 8, 14],
  .indep [3, 6, 9, 13],
  .indep [3, 6, 9, 14],
  .indep [3, 6, 10, 13],
  .indep [3, 6, 10, 14],
  .indep [3, 6, 11, 15],
  .indep [3, 6, 11, 16],
  .indep [3, 6, 12, 15],
  .indep [3, 6, 12, 16],
  .indep [4, 5, 7, 11],
  .indep [4, 5, 8, 12],
  .indep [4, 5, 8, 13],
  .indep [4, 5, 8, 14],
  .indep [4, 5, 9, 13],
  .indep [4, 5, 9, 14],
  .indep [4, 5, 9, 15],
  .indep [4, 5, 9, 16],
  .indep [4, 5, 10, 13],
  .indep [4, 5, 10, 14],
  .indep [4, 5, 10, 15],
  .indep [4, 5, 10, 16],
  .indep [4, 5, 12, 15],
  .indep [4, 5, 12, 16],
  .indep [4, 6, 7, 11],
  .indep [4, 6, 8, 12],
  .indep [4, 6, 8, 13],
  .indep [4, 6, 8, 14],
  .indep [4, 6, 9, 14],
  .indep [4, 6, 9, 15],
  .indep [4, 6, 9, 16],
  .indep [4, 6, 10, 14],
  .indep [4, 6, 10, 15],
  .indep [4, 6, 10, 16],
  .indep [4, 6, 12, 15],
  .indep [4, 6, 12, 16],
  .indep [5, 6, 7, 11],
  .indep [5, 6, 8, 12],
  .indep [5, 6, 8, 13],
  .indep [5, 6, 8, 14],
  .indep [5, 6, 9, 13],
  .indep [5, 6, 9, 14],
  .indep [5, 6, 10, 13],
  .indep [5, 6, 10, 14],
  .indep [5, 6, 11, 15],
  .indep [5, 6, 11, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked2 : rows2.all Row.checked = true := by decide +kernel

private def rows3 : List Row := [
  .indep [5, 6, 12, 16],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [1, 4, 5, 8],
  .indep [1, 4, 6, 8],
  .indep [1, 5, 6, 8],
  .indep [1, 5, 6, 11],
  .indep [2, 4, 5, 8],
  .indep [2, 4, 5, 9],
  .indep [2, 4, 5, 10],
  .indep [2, 4, 5, 16],
  .indep [2, 4, 6, 8],
  .indep [2, 5, 6, 8],
  .indep [2, 5, 6, 11],
  .indep [3, 4, 5, 6],
  .indep [3, 4, 5, 8],
  .indep [3, 4, 5, 11],
  .indep [3, 4, 6, 8],
  .indep [3, 5, 6, 8],
  .indep [3, 5, 6, 11],
  .indep [4, 5, 6, 7],
  .indep [4, 5, 6, 8],
  .indep [4, 5, 6, 11],
  .order 0 1 1 0,
  .order 0 1 2 0,
  .order 0 1 3 0,
  .order 0 1 4 0,
  .order 0 1 4 1,
  .order 0 1 4 2,
  .order 0 1 4 3,
  .order 0 1 5 0,
  .order 0 1 5 2,
  .order 0 1 6 0,
  .order 0 1 6 1,
  .order 0 1 7 0,
  .order 1 2 1 0,
  .order 1 2 2 0,
  .order 1 2 2 1,
  .order 1 2 3 0,
  .order 1 2 4 0,
  .order 1 2 4 1,
  .order 1 2 4 3,
  .order 1 2 5 0,
  .order 1 2 6 0,
  .order 1 2 7 0,
  .order 2 3 1 0,
  .order 2 3 2 0,
  .order 2 3 2 1,
  .order 2 3 3 0,
  .order 2 3 4 0,
  .order 2 3 4 1,
  .order 2 3 4 2,
  .order 2 3 4 3,
  .order 2 3 5 0,
  .order 2 3 5 2,
  .order 2 3 6 0,
  .order 2 3 6 1,
  .order 2 3 7 0,
  .order 3 4 2 0,
  .order 3 4 2 1,
  .order 3 4 3 0,
  .order 3 4 4 0,
  .order 3 4 4 1,
  .order 3 4 4 2,
  .order 3 4 4 3,
  .order 3 4 5 0,
  .order 3 4 5 2,
  .order 3 4 6 0,
  .order 3 4 6 1,
  .order 3 4 7 0,
  .order 4 5 4 0,
  .order 4 5 4 1,
  .order 4 5 4 2,
  .order 4 5 4 3,
  .order 4 5 5 0,
  .order 4 5 5 2,
  .order 4 5 5 4,
  .order 4 5 6 0,
  .order 4 5 6 1,
  .order 4 5 6 4,
  .order 4 5 7 0,
  .clique [1, 2, 12, 13, 14],
  .clique [1, 2, 13, 14, 15],
  .clique [1, 2, 13, 14, 16],
  .clique [1, 2, 13, 15, 16],
  .clique [1, 2, 14, 15, 16],
  .clique [1, 3, 12, 13, 14]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked3 : rows3.all Row.checked = true := by decide +kernel

private def rows4 : List Row := [
  .clique [1, 3, 13, 14, 15],
  .clique [1, 3, 13, 14, 16],
  .clique [1, 3, 13, 15, 16],
  .clique [1, 3, 14, 15, 16],
  .clique [1, 4, 13, 14, 15],
  .clique [1, 4, 13, 14, 16],
  .clique [1, 5, 12, 13, 14],
  .clique [1, 6, 12, 13, 14],
  .clique [1, 6, 13, 14, 15],
  .clique [1, 6, 13, 14, 16],
  .clique [1, 6, 13, 15, 16],
  .clique [2, 3, 12, 13, 14],
  .clique [2, 3, 13, 14, 15],
  .clique [2, 3, 13, 14, 16],
  .clique [2, 3, 13, 15, 16],
  .clique [2, 3, 14, 15, 16],
  .clique [2, 4, 13, 14, 15],
  .clique [2, 4, 13, 14, 16],
  .clique [2, 5, 12, 13, 14],
  .clique [2, 6, 12, 13, 14],
  .clique [2, 6, 13, 14, 15],
  .clique [2, 6, 13, 14, 16],
  .clique [2, 6, 13, 15, 16],
  .clique [3, 4, 13, 14, 15],
  .clique [3, 4, 13, 14, 16],
  .clique [3, 5, 12, 13, 14],
  .clique [3, 6, 12, 13, 14],
  .clique [3, 6, 14, 15, 16],
  .clique [4, 5, 12, 13, 14],
  .clique [5, 6, 7, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 5, 12, 14, 16],
  .maxDeg 1 [0, 2, 3, 4, 5, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 4, 6, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 4, 6, 12, 13, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 4, 6, 12, 14, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 12, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 4, 6, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 9, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 4, 9, 12, 13, 16],
  .maxDeg 1 [0, 2, 3, 4, 9, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 4, 9, 12, 14, 16],
  .maxDeg 1 [0, 2, 3, 4, 9, 12, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 9, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 9, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 10, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 4, 10, 12, 13, 16],
  .maxDeg 1 [0, 2, 3, 4, 10, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 4, 10, 12, 14, 16],
  .maxDeg 1 [0, 2, 3, 4, 10, 12, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 10, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 10, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 12, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 4, 12, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 4, 12, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 12, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 13, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 5, 6, 7, 12, 14],
  .maxDeg 1 [0, 2, 3, 5, 6, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 6, 9, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 9, 12, 14, 16],
  .maxDeg 1 [0, 2, 3, 6, 10, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 10, 12, 14, 16],
  .maxDeg 1 [0, 2, 3, 6, 12, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 12, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 6, 12, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 12, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 9, 12, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 9, 12, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 9, 12, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 9, 12, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 10, 12, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 10, 12, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 10, 12, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 10, 12, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 12, 13, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 5, 12, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 5, 12, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 6, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 4, 6, 12, 13, 16],
  .maxDeg 2 [0, 1, 3, 4, 6, 12, 14, 15],
  .maxDeg 2 [0, 1, 3, 4, 6, 12, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 6, 12, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 6, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 4, 6, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 6, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 6, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 9, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 4, 9, 12, 13, 16],
  .maxDeg 2 [0, 1, 3, 4, 9, 12, 14, 15],
  .maxDeg 2 [0, 1, 3, 4, 9, 12, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 9, 12, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 9, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 9, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 10, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 4, 10, 12, 13, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked4 : rows4.all Row.checked = true := by decide +kernel

private def rows5 : List Row := [
  .maxDeg 2 [0, 1, 3, 4, 10, 12, 14, 15],
  .maxDeg 2 [0, 1, 3, 4, 10, 12, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 10, 12, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 10, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 10, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 12, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 4, 12, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 12, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 12, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 13, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 5, 6, 12, 13, 14],
  .maxDeg 2 [0, 1, 3, 5, 12, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 6, 9, 10, 12, 13],
  .maxDeg 2 [0, 1, 3, 6, 9, 12, 13, 16],
  .maxDeg 2 [0, 1, 3, 6, 9, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 6, 9, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 6, 10, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 6, 12, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 6, 12, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 6, 12, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 6, 12, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 6, 13, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 9, 10, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 9, 12, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 9, 12, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 9, 12, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 9, 12, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 10, 12, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 10, 12, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 10, 12, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 10, 12, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 12, 13, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 5, 8, 9, 10],
  .maxDeg 3 [0, 1, 2, 4, 5, 9, 10, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 9, 10],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 9, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 9, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 10, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 10, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 4, 6, 12, 13, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 12, 13, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 12, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 12, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 10, 14],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 10, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 10, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 10, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 10, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 12, 13, 15],
  .maxDeg 3 [0, 1, 2, 4, 9, 12, 13, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 12, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 9, 12, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 10, 12, 13, 15],
  .maxDeg 3 [0, 1, 2, 4, 10, 12, 13, 16],
  .maxDeg 3 [0, 1, 2, 4, 10, 12, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 10, 12, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 10, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 10, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 10, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 12, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 12, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 12, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 12, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 13, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 6, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 12],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 13],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 14],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 15],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 10, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 8, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 9, 12, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 9, 12, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 10, 12, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 10, 12, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 12, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 12, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 12, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 12, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 12, 15],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 12, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 14, 15],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 14, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 12, 15, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked5 : rows5.all Row.checked = true := by decide +kernel

private def rows6 : List Row := [
  .maxDeg 3 [0, 1, 2, 8, 9, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 10, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 10, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 9, 10, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 9, 10, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 9, 10, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 9, 12, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 9, 12, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 9, 12, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 9, 12, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 10, 12, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 10, 12, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 10, 12, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 10, 12, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 12, 13, 14, 15, 16],
  .maxDeg 4 [0, 1, 2, 3, 5, 9, 10, 11],
  .maxDeg 4 [0, 1, 2, 3, 6, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 3, 6, 11, 13, 14],
  .maxDeg 4 [0, 1, 2, 5, 9, 10, 11, 12],
  .maxDeg 4 [0, 1, 2, 5, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 2, 5, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 2, 6, 8, 9, 11, 12],
  .maxDeg 4 [0, 1, 2, 6, 8, 9, 11, 16],
  .maxDeg 4 [0, 1, 2, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 2, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 5, 6, 9, 10, 11],
  .maxDeg 4 [0, 1, 3, 5, 6, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 5, 8, 9, 11, 12],
  .maxDeg 4 [0, 1, 3, 5, 8, 10, 11, 12],
  .maxDeg 4 [0, 1, 3, 5, 8, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 5, 8, 11, 12, 15],
  .maxDeg 4 [0, 1, 3, 5, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 3, 5, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 5, 11, 12, 13, 15],
  .maxDeg 4 [0, 1, 3, 5, 11, 13, 14, 15],
  .maxDeg 4 [0, 1, 3, 5, 11, 13, 14, 16],
  .maxDeg 4 [0, 1, 3, 6, 9, 10, 11, 12],
  .maxDeg 4 [0, 1, 3, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 3, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 13, 15],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 14, 15],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 3, 6, 11, 13, 14, 15],
  .maxDeg 4 [0, 1, 3, 6, 11, 13, 14, 16],
  .maxDeg 4 [0, 1, 3, 8, 9, 10, 11, 12],
  .maxDeg 4 [0, 1, 5, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 5, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 5, 9, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 6, 9, 10, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 5, 6, 9, 10, 11],
  .maxDeg 4 [0, 2, 3, 5, 9, 10, 11, 13],
  .maxDeg 4 [0, 2, 3, 5, 9, 10, 11, 14],
  .maxDeg 4 [0, 2, 3, 6, 9, 10, 11, 12],
  .maxDeg 4 [0, 2, 3, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 2, 3, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 6, 11, 12, 13, 15],
  .maxDeg 4 [0, 2, 3, 6, 11, 12, 13, 16],
  .maxDeg 4 [0, 2, 3, 6, 11, 12, 14, 15],
  .maxDeg 4 [0, 2, 3, 6, 11, 12, 14, 16],
  .maxDeg 4 [0, 2, 3, 6, 11, 13, 14, 15],
  .maxDeg 4 [0, 2, 3, 6, 11, 13, 14, 16],
  .maxDeg 4 [0, 2, 3, 10, 11, 12, 13, 14],
  .maxDeg 4 [0, 2, 5, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 2, 5, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 2, 5, 9, 10, 11, 13, 15],
  .maxDeg 4 [0, 2, 5, 9, 10, 11, 13, 16],
  .maxDeg 4 [0, 2, 5, 9, 10, 11, 14, 15],
  .maxDeg 4 [0, 2, 5, 9, 10, 11, 14, 16],
  .maxDeg 4 [0, 2, 6, 9, 10, 11, 13, 14],
  .maxDeg 4 [0, 3, 5, 6, 7, 9, 10, 11],
  .maxDeg 4 [0, 3, 5, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 3, 5, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 3, 5, 9, 10, 11, 13, 16],
  .maxDeg 4 [0, 3, 5, 9, 10, 11, 14, 16],
  .maxDeg 4 [0, 3, 6, 9, 10, 11, 13, 14],
  .maxDeg 5 [0, 1, 2, 3, 4, 7, 13, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 10],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 10, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 10, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 12, 13],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 12, 14]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked6 : rows6.all Row.checked = true := by decide +kernel

private def rows7 : List Row := [
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 12, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 12, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 13, 14],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 13, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 13, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 14, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 12, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 12, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 13, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 13, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 14, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 12, 13],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 12, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 12, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 13, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 14, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 12, 13, 14],
  .maxDeg 5 [0, 1, 2, 4, 7, 12, 13, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 12, 13, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 12, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 12, 14, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 12, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 13, 14, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 10, 12],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 10, 13],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 10, 14],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 10, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 12, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 12, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 13, 14],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 13, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 12, 13],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 12, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 12, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 12, 13, 14],
  .maxDeg 5 [0, 1, 2, 6, 7, 12, 13, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 12, 13, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 12, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 12, 14, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 12, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 13, 14, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 12, 13, 14],
  .maxDeg 5 [0, 1, 2, 7, 9, 12, 13, 15],
  .maxDeg 5 [0, 1, 2, 7, 9, 12, 13, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 12, 14, 15],
  .maxDeg 5 [0, 1, 2, 7, 9, 12, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 7, 9, 13, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 10, 12, 13, 14],
  .maxDeg 5 [0, 1, 2, 7, 10, 12, 13, 15],
  .maxDeg 5 [0, 1, 2, 7, 10, 12, 13, 16],
  .maxDeg 5 [0, 1, 2, 7, 10, 12, 14, 15],
  .maxDeg 5 [0, 1, 2, 7, 10, 12, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 10, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 7, 10, 13, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 12, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 7, 12, 13, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 12, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 12, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 12, 13],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 12, 14],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 12, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 12, 16],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 13, 14],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 13, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 13, 16],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 14, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 14, 16],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 15, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 9, 12, 13],
  .maxDeg 5 [0, 1, 3, 4, 7, 9, 12, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 9, 12, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 9, 13, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 9, 13, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked7 : rows7.all Row.checked = true := by decide +kernel

private def rows8 : List Row := [
  .maxDeg 5 [0, 1, 3, 4, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 9, 14, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 10, 12, 13],
  .maxDeg 5 [0, 1, 3, 4, 7, 10, 12, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 10, 12, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 10, 13, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 10, 13, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 10, 14, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 10, 14, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 12, 13, 14],
  .maxDeg 5 [0, 1, 3, 4, 7, 13, 14, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 13, 14, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 12, 13],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 12, 14],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 12, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 12, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 13, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 12, 13],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 12, 14],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 12, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 12, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 13, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 12, 13, 14],
  .maxDeg 5 [0, 1, 3, 6, 7, 12, 13, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 12, 13, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 12, 14, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 12, 14, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 12, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 13, 14, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 13, 14, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 9, 12, 13, 14],
  .maxDeg 5 [0, 1, 3, 7, 9, 12, 13, 15],
  .maxDeg 5 [0, 1, 3, 7, 9, 12, 13, 16],
  .maxDeg 5 [0, 1, 3, 7, 9, 12, 14, 15],
  .maxDeg 5 [0, 1, 3, 7, 9, 12, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 9, 13, 14, 15],
  .maxDeg 5 [0, 1, 3, 7, 9, 13, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 10, 12, 13, 14],
  .maxDeg 5 [0, 1, 3, 7, 10, 12, 13, 15],
  .maxDeg 5 [0, 1, 3, 7, 10, 12, 13, 16],
  .maxDeg 5 [0, 1, 3, 7, 10, 12, 14, 15],
  .maxDeg 5 [0, 1, 3, 7, 10, 12, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 10, 13, 14, 15],
  .maxDeg 5 [0, 1, 3, 7, 10, 13, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 12, 13, 14, 15],
  .maxDeg 5 [0, 1, 3, 7, 12, 13, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 10, 13],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 10, 14],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 10, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 10, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 12, 14],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 12, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 12, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 13, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 12, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 12, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 13, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 14, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 12, 13, 14],
  .maxDeg 5 [0, 1, 4, 6, 7, 12, 13, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 12, 13, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 12, 14, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 12, 14, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 12, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 13, 14, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 13, 14, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 12, 13, 14, 15],
  .maxDeg 5 [0, 1, 4, 7, 12, 13, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 10, 12, 14],
  .maxDeg 5 [0, 1, 6, 7, 9, 12, 13, 14]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked8 : rows8.all Row.checked = true := by decide +kernel

private def rows9 : List Row := [
  .maxDeg 5 [0, 1, 6, 7, 9, 12, 13, 15],
  .maxDeg 5 [0, 1, 6, 7, 9, 12, 13, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 12, 14, 15],
  .maxDeg 5 [0, 1, 6, 7, 9, 12, 14, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 13, 14, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 10, 12, 13, 14],
  .maxDeg 5 [0, 1, 6, 7, 10, 12, 13, 15],
  .maxDeg 5 [0, 1, 6, 7, 10, 12, 13, 16],
  .maxDeg 5 [0, 1, 6, 7, 10, 12, 14, 15],
  .maxDeg 5 [0, 1, 6, 7, 10, 12, 14, 16],
  .maxDeg 5 [0, 1, 6, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 10, 13, 14, 16],
  .maxDeg 5 [0, 1, 6, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 12, 13, 14, 15],
  .maxDeg 5 [0, 1, 6, 7, 12, 13, 14, 16],
  .maxDeg 5 [0, 1, 6, 7, 12, 14, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 12, 13],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 12, 14],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 12, 15],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 12, 16],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 13, 14],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 13, 15],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 13, 16],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 14, 15],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 14, 16],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 15, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 9, 12, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 9, 12, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 9, 13, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 9, 13, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 9, 14, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 9, 14, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 9, 15, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 10, 12, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 10, 12, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 10, 14, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 10, 14, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 10, 15, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 12, 13, 14],
  .maxDeg 5 [0, 2, 3, 4, 7, 12, 13, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 12, 13, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 13, 14, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 13, 14, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 13, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 12, 13],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 12, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 12, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 13, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 12, 13],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 12, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 12, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 13, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 12, 13, 14],
  .maxDeg 5 [0, 2, 3, 6, 7, 12, 13, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 12, 13, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 12, 14, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 12, 14, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 12, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 13, 14, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 13, 14, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 9, 12, 13, 14],
  .maxDeg 5 [0, 2, 3, 7, 9, 12, 13, 15],
  .maxDeg 5 [0, 2, 3, 7, 9, 12, 13, 16],
  .maxDeg 5 [0, 2, 3, 7, 9, 12, 14, 15],
  .maxDeg 5 [0, 2, 3, 7, 9, 12, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 9, 13, 14, 15],
  .maxDeg 5 [0, 2, 3, 7, 9, 13, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 10, 12, 13, 14],
  .maxDeg 5 [0, 2, 3, 7, 10, 12, 13, 15],
  .maxDeg 5 [0, 2, 3, 7, 10, 12, 13, 16],
  .maxDeg 5 [0, 2, 3, 7, 10, 12, 14, 15],
  .maxDeg 5 [0, 2, 3, 7, 10, 12, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 10, 13, 14, 15],
  .maxDeg 5 [0, 2, 3, 7, 10, 13, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 12, 13, 14, 15],
  .maxDeg 5 [0, 2, 3, 7, 12, 13, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 10, 13],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 10, 14],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 12, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 12, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 13, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 13, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked9 : rows9.all Row.checked = true := by decide +kernel

private def rows10 : List Row := [
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 14, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 12, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 12, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 13, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 14, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 12, 13, 14],
  .maxDeg 5 [0, 2, 4, 6, 7, 12, 13, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 12, 13, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 12, 14, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 12, 14, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 12, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 13, 14, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 13, 14, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 10, 12, 14],
  .maxDeg 5 [0, 2, 6, 7, 9, 10, 13, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 10, 14, 15],
  .maxDeg 5 [0, 2, 6, 7, 9, 12, 13, 14],
  .maxDeg 5 [0, 2, 6, 7, 9, 12, 13, 15],
  .maxDeg 5 [0, 2, 6, 7, 9, 12, 13, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 12, 14, 15],
  .maxDeg 5 [0, 2, 6, 7, 9, 12, 14, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 13, 14, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 10, 12, 13, 14],
  .maxDeg 5 [0, 2, 6, 7, 10, 12, 13, 15],
  .maxDeg 5 [0, 2, 6, 7, 10, 12, 13, 16],
  .maxDeg 5 [0, 2, 6, 7, 10, 12, 14, 15],
  .maxDeg 5 [0, 2, 6, 7, 10, 12, 14, 16],
  .maxDeg 5 [0, 2, 6, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 10, 13, 14, 16],
  .maxDeg 5 [0, 2, 6, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 12, 13, 14, 15],
  .maxDeg 5 [0, 2, 6, 7, 12, 13, 14, 16],
  .maxDeg 5 [0, 2, 6, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 2, 7, 12, 13, 14, 15, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 12, 13, 14],
  .maxDeg 5 [0, 3, 4, 6, 7, 12, 13, 15],
  .maxDeg 5 [0, 3, 4, 6, 7, 12, 13, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 12, 14, 15],
  .maxDeg 5 [0, 3, 4, 6, 7, 12, 14, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 12, 15, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 9, 12, 13, 14],
  .maxDeg 5 [0, 3, 6, 7, 9, 12, 13, 15],
  .maxDeg 5 [0, 3, 6, 7, 9, 12, 14, 15],
  .maxDeg 5 [0, 3, 6, 7, 9, 12, 14, 16],
  .maxDeg 5 [0, 3, 6, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 10, 12, 13, 14],
  .maxDeg 5 [0, 3, 6, 7, 10, 12, 13, 15],
  .maxDeg 5 [0, 3, 6, 7, 10, 12, 14, 15],
  .maxDeg 5 [0, 3, 6, 7, 10, 12, 14, 16],
  .maxDeg 5 [0, 3, 6, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 12, 13, 14, 15],
  .maxDeg 5 [0, 3, 6, 7, 12, 13, 14, 16],
  .maxDeg 5 [0, 3, 6, 7, 12, 14, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 9, 12, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 10, 12, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 12, 13, 14, 15],
  .maxDeg 5 [0, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 5 [0, 4, 6, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 6, 7, 9, 10, 12, 13, 15],
  .maxDeg 6 [0, 1, 2, 3, 4, 5, 7, 8],
  .maxDeg 6 [0, 1, 2, 3, 4, 7, 15, 16],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 9],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 10],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 15]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked10 : rows10.all Row.checked = true := by decide +kernel

private def rows11 : List Row := [
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 16],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 9, 10],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 9, 15],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 9, 16],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 10, 15],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 15, 16],
  .maxDeg 6 [0, 1, 2, 4, 7, 9, 15, 16],
  .maxDeg 6 [0, 1, 2, 4, 7, 10, 15, 16],
  .maxDeg 6 [0, 1, 2, 5, 7, 9, 10, 12],
  .maxDeg 6 [0, 1, 2, 7, 8, 9, 12, 15],
  .maxDeg 6 [0, 1, 2, 7, 8, 9, 12, 16],
  .maxDeg 6 [0, 1, 2, 7, 8, 12, 14, 15],
  .maxDeg 6 [0, 1, 2, 7, 8, 12, 14, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 9, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 10, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 14, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 14, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 12, 13, 14],
  .maxDeg 6 [0, 1, 3, 4, 7, 12, 13, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 12, 13, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 12, 14, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 12, 14, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 12, 15, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 13, 14, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 13, 14, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 13, 15, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 14, 15, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 12, 15],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 12, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 12, 14, 15],
  .maxDeg 6 [0, 1, 3, 7, 8, 12, 14, 16],
  .maxDeg 6 [0, 1, 3, 7, 9, 12, 13, 14],
  .maxDeg 6 [0, 1, 3, 7, 10, 12, 13, 14],
  .maxDeg 6 [0, 1, 3, 7, 12, 13, 14, 15],
  .maxDeg 6 [0, 1, 3, 7, 12, 13, 14, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 9, 10, 12],
  .maxDeg 6 [0, 1, 4, 5, 7, 9, 10, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 9, 10, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 12, 13, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 13, 14, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 13, 15, 16],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 9, 15],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 9, 16],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 14, 15],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 14, 16],
  .maxDeg 6 [0, 2, 3, 4, 7, 12, 13, 14],
  .maxDeg 6 [0, 2, 3, 4, 7, 12, 13, 15],
  .maxDeg 6 [0, 2, 3, 4, 7, 12, 13, 16],
  .maxDeg 6 [0, 2, 3, 4, 7, 12, 14, 15],
  .maxDeg 6 [0, 2, 3, 4, 7, 12, 14, 16],
  .maxDeg 6 [0, 2, 3, 4, 7, 12, 15, 16],
  .maxDeg 6 [0, 2, 3, 4, 7, 13, 14, 15],
  .maxDeg 6 [0, 2, 3, 4, 7, 13, 14, 16],
  .maxDeg 6 [0, 2, 3, 4, 7, 13, 15, 16],
  .maxDeg 6 [0, 2, 3, 7, 9, 12, 13, 14],
  .maxDeg 6 [0, 2, 3, 7, 10, 12, 13, 14],
  .maxDeg 6 [0, 2, 3, 7, 12, 13, 14, 15],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 9, 15],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 10, 15],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 13, 15],
  .maxDeg 6 [0, 2, 4, 5, 7, 9, 10, 12],
  .maxDeg 6 [0, 2, 4, 5, 7, 9, 10, 14],
  .maxDeg 6 [0, 2, 4, 5, 7, 9, 10, 15],
  .maxDeg 6 [0, 2, 4, 5, 7, 9, 10, 16],
  .maxDeg 6 [0, 2, 4, 5, 7, 12, 13, 15],
  .maxDeg 6 [0, 2, 4, 5, 7, 13, 14, 15],
  .maxDeg 6 [0, 2, 4, 5, 7, 13, 15, 16],
  .maxDeg 6 [0, 3, 4, 7, 12, 13, 14, 15],
  .maxDeg 6 [0, 3, 4, 7, 12, 13, 14, 16],
  .maxDeg 6 [0, 3, 4, 7, 12, 14, 15, 16],
  .maxDeg 6 [0, 3, 4, 7, 13, 14, 15, 16],
  .clique [1, 2, 5, 13, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked11 : rows11.all Row.checked = true := by decide +kernel

private def rows : List Row := List.flatten [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, rows10, rows11]
private theorem rows_checked : rows.all Row.checked = true := by
  simp only [rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,rows_checked0,rows_checked1,rows_checked2,rows_checked3,rows_checked4,rows_checked5,rows_checked6,rows_checked7,rows_checked8,rows_checked9,rows_checked10,rows_checked11,Bool.and_self]

private def stream0 : List Nat := [
  0x538002b4c71bd4d000f5424dd1e54c000f6428de2194b000d532c45528004c44f5204d14cab3150d52000260cc12d480005913c9813c0035903130572613100154039210011e53d4e4780003952478000851e4853104c1a070e94a81e0982a0a4962c0932bc9543021000e94b80c524e90014c5212e000120641b0754a4bcf7484012552e258b024caf431210001e37c290982a2bc952c0932590c5280037cf709cdf00125488184c4004c12102c0d4f9210000a0313e4c0004bd4a5352f0014b0312f0012e4840802d364b800491210252100007029364b80030cf70952c0012a039534a800545504a8000501605d22084000541b0711d07c0003c2107c220052a4c52d004000541c3212b00014058d34a80007c3403d304bc0f0001e0d0014b92d078000d12a4a4340012b4b034000330d0dc0cc0015049148d40a822260d4,
  0xce8009866b419082433b000dd425a2244de400c82133a00055164b2154003acd615da067cde376659bd0541c90530004900301809530d50f160435172a8360ecb143131ce44f2ad5c264ac1b403000d74106b18099ce40007cc40d84025d0cce041115602ccc61b560000d7410661acb3ce0002c8c516445000d640c5215cb2104000f041114972c50c0f0005310dcdc3f10c3a2c4974314c00154cd83f10d312c50c530004700b0351f47000490030180954d64cd90d473375484410c3a53d4c52ca41b06b9ca683b8f22311c001023103ecdc00551181103f10cbe5314b23e729a10435c6b3b8f223336001515410d590003590354d0d54154591042b05f184cd54c0053d64590002a9020e554001515494f591023103e54c003190419c65335520014a354cb3104054400528d532caa0ed50000d73346d53c002b1043185c,
  0xa0135154700c000314604c0000d2504c170692a079200a8260a49624cb02bc954300300011054180701e4782a099210a4932bc95470030100802c0dceb40cfb3f23cd73b0c019003000d62fceb143400010a378c220f3f000c1424dd1db3e000ea354be0f73d00278ce83c43518bb0d73b14c1af3b375091e5a2244de2ba629b0803bcf34008dce800bb0d63ac57cf50a245099b66341d05242ec000d53a8382933e9e0d63ad9b66857378dd9a67341507242780033f99e719e0dd424793bcf3236780010a3799e218dd99a703c0f42373f000d73b19c675991acdd378d69ca68421062433e0003cceaec358eb128572973d42891426639b50541c90ce8009ba64415072433d002ec9d67442909246ec0033cbb0dd424a71caec0010a378a81ff3c0006d1a4b31a40035cec1786b2994ccecdd4273a6887937a6c988f33bc8d,
  0x574a100103314f914d240003c3e0c410123000a44095d48000b4ed2b3ca540c4c360db64d1c00109374a71c9010002a404d30a01a0000c0401a084243dd2a4781000001098b04c81749d283dc004d5332c0000253a090000691e0a4140253d068004ed3c0500037c100501a4040128c962c0243dd3b4f010000054e0f7000bd24cb0438b0000d3084df0002a4b80c5240c0002a4a91e0a800048160641b074074bcf70840132895258060953a09c06001394d827000b02bc9343025000210253f084005013e08400078173dcdf4b0a909c252bc9524d0d01c0008403048160641b07407078173dd2c2a427094af2549343403000260a42a258932c0ca254af430170012f48c012580605c07029304d8ca254af24cb043007000060253f4d8ca254af24cb043006001240200b47d3e4d8952bc932c10c05c0000ce90601c34d01,
  0x3599a66cdd37924490004a0de6799d374d79012800241908d73759c4a000cfb3f4908fa5698300d71990841890494003599935e99a590741490490000fd4a3543c45c0010c440fcb42f90e0fc003ed48ce5313f8fd13d023150d45e9a8eb3e3ec000f0d50e84325cfe0004814c983f4003ed0d45cfc4310e541541103f2f8fb00041154ab134482c8fc000fb07d5253c601ac661b0b32990e3ec00430a1581023ec000f0d50fc432c4a1000020140902ca11bd1b4b1244a12545f3cc4f10c452b210fc3f92e7806f0010d3ecfd1bd033e4ab1346f000f82a9020ecfd000fa410ac184fb00328c9f292b5091cc6f3ecfd2352e2ec3f32dea7acb22cd611bc00789e1778cb330cd6f92e0011b07d0e4b0004590d46d254a124284a1000f83110210128000fa410c619d2500312c471031d091dc6f3ecfd234a10e8cb8160626099,
  0x349003408d4fc004073c4fad3b3ad135ca618106420904f800358a51313c2916a29ad2b3d07414904f800b42cd41d052413c001184913545cd51c4d64e73ecfcbf2f8524ecd73015e1c400a5a99415072413b0010e0a4f74941c3390a3789171d0935e308dd0541c904e400338d7718dd8e63241d05240ce002388c5074149033800035381c64290509374d7245c2719c4724ae33880400d034a041c4000350a37891424ad900731c4d73fdc770dc5338cf346041c400cfb3f23e98a54d7300664210624138001304cf3ecfe9b4d4008ee3c4250a24533000d64b10e4952e42891426348b107414904c0008b635415072412e0012e2fc524b00043125490d54b0d64b930379a0684d73763d490008fa3f35cdd67d300033ecfe97a5107414904b8004b33ecfe9b4b0008ee3a8f0dd35cde6892c0005535857148b24940049528,
  0x3015e1bc004e01a428914262e9006f53702c150606800c6f1d4186f002418be3690a1c424102441a4ac7d2bb04c0d0806800c6b1c4181a0000c0601c068060000301810044150601c069221bc1351d4500c004781e0a426484af254931bd32498fb1d40d1c473358801dcbf210d54b90a245098d22c41d052406f000ce428de245c7424d78c23741507240840005713098200001404626077001384ccd54a07390a41424dd35c91709c472477200842b92b43473000d03488d400970e8770010a378914264035dc9715c3490771ccc72b50d1cc0033cd1234ff25c3a4900046101cf10d07c75358a51313c290d542ed2b3d07414901d40035ca65690b0008fb46ce298d718106420901d4001c50d07d3e491174d4d51d4d64e4710013f42cde2450931e401dc7535cff715c3344cf2347500241908d737509725c2710914ac84,
  0x180ec4100d06800068020140b1c73c405184341f0408fb46ce2990418062370d9335930400055c0940ca5040491384c2d4cc47104c370cc192b31cc45ec10000732109290a3c1c6414250241075c87092b8c8314abcd471000260a417cf81a23e98a54c0410661a0dc364cd64c92000de42b3f1d5028ea338ed04424dd595bd370840007500909c2f23ccd4e1d40090104ccf0ac894d1d400091031c73ecfc1f2fd0d15052350cc1cd021bf1ec7cae2b0ad5a47300297a50db361931cc001c4734087542731c1f1f538710024341331c7b06534750023e8fd044270c24b242b8c81f4730010a1bd021c509c3892c994e1c4008f50424b0dc954d1c400ccb08c814e1bc004c9263ec75068d61bc711ccd54c12e2001a000ce4e4801cc004289142471354844e4801c4004c22c8d08041507240710012ccfb3f2fcbe354524ecd7,
  0x410ec1a06b188c02984110e689ca76364dc3a9936e48e33041000dd4244340a6c988dc365bb10c00c8731c24ab3144810c003790a1044340a619acd9371bc10400c2b33c894d10c0037509661bfc3f3332caa4083b104004c926068413580d47cebd004a9e0a5bb14c35c1a001534c441430410001a1c4de42b3f218430349147d099e073cecd73b06b0680010c7335d04ce7381ad0c3b164cd90fc2b3710c009c2669d0f43c14b2347300087375091e4732494b408d510c430026a980f33bc8c47c3c5810d44cfc248001b4631b069264cd43084000d7411651cc001c473cf909374791d4d741339ce06b430ec5933643f09cdc71002679d6713ccef3d48d1d40023d0435c661acc03b2689c8ee3c88c1cc000351f1c73e424dd9e2ec1e66c988ec3ccef825f486cb23f4710008f3b0d7190c09da781c4004073c23ca635c5e,
  0x24800218870000e478860000e0a82a0000e0a87d0000e030790000e51c750000e514730000e474710000e4606f0000e4286b0000e424620000e378430000e374410000e34c340000e308250000e3041d0000e2f41b0000e2a0190000e29c160000e28c12000120581906c1d0392f08424328274c81a0d12d03800254960941a0001e05c1a0395803800559550680004415071220401351d45040000791e48429098952bc930401a008050240b104eb40c571504e2fca5188431ae739a67736cd83a9ba64c8e33410000de4286f40a639b4d836dbc1ac00424dd10c6b4287140b07c7d4e10c009ba6436cd86ec710030ec994e1ac00410ec10c6b239093a86242a659bcd9371936e0cb18800c970d534620030ccd324428ae3207d10c001044337509cf9011e475379c16fdc0660cb330cd238410008f3790acf33f2187310c00,
  0x955da3787a0000e030ed33e4f758de30c00936533b4f1230bd0002812c5115858260ab314b243c28000a9060233150d2ac4d330b244c28000483f4532accc4442300023080d60a01b0d0c54510d2c8ab1281b000804950e0d0000d0202a4ab1204d314cc2c913080001645513ccc430a9001124344f3f4c50d000358bf06c280000c0602006cbf04814104230005812c562ac984482000046148772ad1206c00358e11645513ccc430180000e0301335c8b378e889488355d9755b4348d0230140000e0322a88cd5379dd6d8e253c130000e0322989e248acd5358d7379d6769dd6d4e71ecd133c8c048000380c0d00604c751cc0600023080280181b30c93048a9440060000e0600c2f41450d4203000025444f4bd000100400003810040000380601800038132bc0000c030000e484a30008625800038e9254001e47900086,
  0x3f000031023f0ce328e71047b1e01b06c001184a2c8320001b410500c88c3b4cf2dc2d06c002e4f1344320c800314bf441040010d314fc14046404a53a41b3f0005914a381020000e0310c34d0f544c53f046141012950e3ecca39cdd1ecc3231e478cf1956513d8fb000da578c03186c4040035ccd53c67318fc000e93695e300c61b0fb000c42f844368000380c044154d92934cab54093128463ecbf06ce9328e73747b30c8c3c4d195647769d2368d3000f55690b2b06c3ec002a8a4110f5000804944c14857294bf4310e1e9643a4d73354f34c6743cc61e8000380c71dc6378dd9564f3c4ed230e9000d73354f2b06134c00030ce1e90f544ca39f19c5f184acc43197a1e8000380c540ca374e71eb2fcbb302b0aa2b9681e80053ce2338000380c755d9774de3a088340d2230ca0000e030bd534d71ec7a30c8c3c4d1,
  0xb241910c251f108000a6470c0b2ec4064a45b1180000c2c90841918449e51c8b6472f5b241910c251f108000d72985a470004650a460ea7f1fb7d4ec9724a3bd1800257942563b1fa800f34600042472ba4d53a8a40e10a000a635cec179090000e030a73746e1c8c71c80047d1241c8e32cb10f83529108000cd2d865168a641c00032f8be6fbbeaf7358e3394e839dd474da935ccd32cd547d66418000a0d61e8804944c14857294bf3ad0e0a0001e8ab1184a0c8c52fceb4507a000d33ac7a1dcc52fcb54507a0004a140a5410d300112294460c8c52fd141e800034283587a06c7731506408d341c1b0000c434ce3284139c7bc00e8759da33cd123107000fe4150d44cab0c9060000e030fb381b56d0de3a04139d674140035ce21b463264fb0000e030fb0c8a52ac1b444a13f0e06d5b4378e8104e759c1b000d738869,
  0x4740d4650abeafbbe6f839ce8394e36a40d001124652e35cec4a0ea7e5f67fdfe4b0f33be4542000031080e9064951f4b52ecf6b0a9a9d10c25208f43c20881e09260972655c0e8000380c9765697043354dd6c5ac678e538c904b80035cc93b0c04a0ea84a1382e0e4b0ef3ce454b40097a4b3c12c0000e0325895c43375a26b9b338ce5241280000c4942909a26a32912c0252f8d510c7c2083d0d4a2494000380c35cc93022289e28354dd10dd8771c938ce524125000b541924238992ccec17106000b125cea0d92400106a3226354be0f43525d06000d7324c02ce22238d525cb10d5060006416899324000380c4540d4711d301141cac4b2cd5290432a03a0d47c1fcc90e8000380c488290a80d37472beef9bdef8418e8394e3331a903400bcec9354a42f8354880035ca64705e2cd1d0000c4210c43d1f44872462f5,
  0x685b26b4e639090460009665f94cea8460d3d10a0008e490ea8520f83215244f33be44418009225b3c0910005612c5126cb24311f0e90642911246f4354a42f8350e80043c72461224280045072b251824506001124392d0e8000380c358a90343a4190a245221047229c6e07514b0cd5290380d4b1034000380c0541c4bd1f4250c466e0b5eea428de2a07e3d0f0235f37d0b12c8b36190a000d5290ea0e12f001064b626420d7418000380c44692104c11b8762b52d0000e030de3087c20cae444000322889e2210c41355c9771d8394e3241080011f431194b8d73b1283a9f97d9ff7f92c3bcf3915060000e030fd0e915245221c8dd0586e07514b2ac310ca8354a41f07e0e0352f03a0000e030293dd1c474c045072536cb244432a12b1f0910000c4950647d2d4bb3dac043094831f0ae0e8000303a3f4533310c44508,
  0xe80429446128322fceb450721e2cc378191f07f32004000a635c78b20d52910b1e0000380c3781956c780000e030041e0dd2148b2fcc11dc6e1d9122b4040000e0322a88c013dc26378d50441524c8b721db75c84398e42408b0000e030d722cde214c02fcc157c850000c894d56d1c6765d53a085220d03488d4290e80a032d8bc2d55e214001e2938a4bf44477448780000e030d7244088ae24378d522dc7759da39c7b1e0d133c8d4290e80a032d8bb2d55e1e000268352c617860982655a42800300bf325124468f354be578910000e0322b890de355b5020000380c0a7403ad1f01008374912110637a4e968ea7f1f53bc040008b461060000e030ec35d627edfa6dcea3ccde94891000083b24d97e593a9fd7d4f002000805fb7dcea244080000e0300402106270ec17c5c18cb6428dd460de93a5a3aa10828ef01000,
  0x378821f08a4481d350c9214cd3308e288cb0e4352f8850000169595394dc0c433280850000c2142a0140902892360bf0042909a7ba0a7ea113a4d0db300be0442565da724d85648e339d910bc7b2dc010000e0309137a2187e2b36cd8375ca691cc32ccc3348e244000380c214cc244dd250d8874db741d132ccd23891001cf738cd32c8e250008821e36cd872dcd32ccd238910000e03085375a669cd836e1d214008821e36cd869485000eb3b08e3a81b300bf4646816c282b025110cb77c3c2683631180076a2aacd836c3a0a0000e43e25cda43c440000c64da4694e839d670e80060585310da0f0cb0a0000380c06cdd0a0de94a4936cd8691ca32c1b000280080502ccb1103e0e4c4250aa44028001a669cd836e440a0000380c9465b920db360de695cb32c1b0007a2005215cb52fceb4380d0000e031324981b0a00d,
  0x2915927c00bb6f0360db0e8880000e030de064c21f07b000361ec8833047138c545107238b132c350f8a40d8000380c21472058dd45089274a45cd775c1752b888278a02361a864b12ccb256488002bdad8db361a427400aeec2360db0e8850000e030a83787c1fc89320a74507b33107238b132c350f8a41ec00204a45d1785d9712b47b2749f2361a864b12ccb25647b002bcad4db361a520400454eb3b0471388e314ea1e8190d8cb0e43e3d4b143c360000e0f10c2c4362a96d29ee5b70db3603a0d8005b9713d4aa32c3c1e8001307a0cc0003428244c02fc850cccc11c542ad12324cd238cb25c390d4be0a0000380c250dd0748a1b8762b512350c90bc33698330000c0bd94690e8394dc220810c433280330000c0a809248d80a67f9f13a2f8db6119062d964ace32202f2e02f0028ba10db3603a250000380c09511,
  0xb84f03d1f4220007ddfa7ecf03d0eabd8880000e03088288c01a12da4912a2281374c9370d9729a432ccc3348e1a000464ec1906816cbb2b0cc238ea32c441a0000380c2ed0c304dd3f4c55f8beaa29f370d9690bb002a4ab4d93703a2ec009325e96228070ea3b092238263309f3f4b284a0b3bca2001fe7d8ef27c000380c3788830111308821f09f448c92d8cc3348e288cb0d4392f8880000e030b6375a7698dc366792d800a1e80370d9694b6001193b06427ccc238ea32c4427c00430fd3157f60cbe0769ea9cd9371a527c000380c220154dcab1204d314b2331143b09f375a869da6370d991488002573aa0b84d2c27c000380c440c514cfd331123b088375a869da6370d991488002573a9ff7d92c220001604b158512ac98314b243c360000e03028294a60cc36300bf1ec5b1689f3b0cd220dd058c11b828000be,
  0x3190d220b436c3a392fdbf8e73a1a716c0003aaaab8be3057c2d000031a40e8410e8000380c308de6097d074beaa6a036cd8694880021483c8e8560c3a868a86b13bc68000f43c29c1a0000301b2385b93a5f950d8104db6905b0005b2645c2ce1182a0d3c0f49185b001fd7d5f83c0f49185b0001b3a81b000280d8a91a0a6220cc27c4d14cab3150f455143005b168cd0a00041c8e2d0cb0d43e2909f0000c2209f2f0c0168cf104160746e22000bbaf1370d90e8cf0000cb2eb8afc2a248411c8262ed141785a2ccbc000d9371a42ec00031153b10c179192ec410589f1c2d5b64f33a9f927c0027cd93a9a4b88dc27c00b9ede370d90e8bb0000e0302a505370647b3787c1f87f220c8289141785a2cc880000c2884169da6370d9acca2002b7af8d9371a528800039153b10c220a72256f2ac88000882d4482ad6c292d8,
  0x3c29d2f0000046c1b467184c62b0bc294333309f11d0f2fd15450010000d440cc238cb11112268390d4be2f0003a91911044000cd1945f1b0b3318992b10f1b00003011055374a40a212a92f97d614c6028000380c008244dcc10448a609293188402800028012943316cbc172c1ae8db3603a00400bcaef36cd80e8bc0000c104160746e17000030431ec5b362b4ae4db105a716c00031a5698db106c016c00034912fc01a0e8a360db0e8010000c444434484e35001360419e9a736c010000c699a5104dba244e000eb2105b295150cc471390c2fc0a170d80e8dbb92e83a9fc7d4ef0280003adbb7ca429d705acac170000380c10ca81f87c1700ab5ad429ca45c80a0000c04415070090280b3c0d840d1a019f57dda63d8ec106e302800030db3d1a7695f8104d83dada170000300d16c84464bf4306811c54270ab1705f,
  0x1101128c448be25c35080000802b072cabd45c070000380c0a422070931eca810c84b244129c72661a7698e538efc2acac2241c0000e03115431190aeebb76eab984129cea1c0ef3cdf20ac000301910c7e1fc7c4ac2b2d423120ab0b0e3699a539ce5bfc2b0000cbf2fd394e769c2c0002b134ab2e0f04342d0b8e30ac007d5f33a8f4b802b0000e0302ba429108226104de4b5a769912394e33f6fc314200000e0302b9765c0a42637841211a769998394e30b0c5318482af16c5714320c7311870ac004432dcab2bcb0ab2b4aa2b0ae5e42c0000e03119430fd3151317c9b0aeaca8c8f104c11d0ef3cc680ac000380c094de1f0820ac683d0a00c4303942b0009e3c02c0ace30ac008248d2689c3a95c1a00017eb0a8c8f3aa10828ef17c000380c1a02a044c210c1e1f082264bc18c5f3d0a00c4303985f00208834f6,
  0x46d23430be1dd846141d30894008000380c028023e40b14811250413058b2fa7fa18d82ecdb68c020000e030c23798c638be0767ea14d836da5044000380c02850150023e85d2710c044c2250413042f62c3a2f8dba180a0018a2298c2c5ec7bcb7044000380c0146119c6d2b0c6440bf028f91481102cde2f84e9f4d802c00a2a8336cd80e8110000e030c23798d1381d3628202c0023811055263e03c2f8372690c7c5ee7b5f0028b82e988028006258d2dc0a000eb004ec238ea3e03c00400014010a48e1b46106cac15cd3004003e86918d0c26405000292fd1921050014013e8c619c010000c430b40a4260a8220080902d2706801350db210f90e8fa3608ea0ea13a8010000e03088504c2379232100a208f63e8f48580500004008050240b0a084004362a41c1b0cc19c61238c62b0cb0809f43c97454390d5142f804,
  0x4c00030bf14846140772aca5430a1068220ac282c42c0f8d73819f106a2aaced3c48c06800a86aa3b4f12302c0000e030253788220d000ac00354260a0d73001c0a000030690a0653899a106aea94f13b48c0a000318b34346a388280000e030f6094de208260002010840380c443422000d52f83d080000301a06cd73001ca3c410755f06800354be5781c0000ca4e8e1041d2f8d51d8740f4ff06c000380c3782520883401e87a5e7798b3228b72e58f0680002c11294bf028eb15cab34c0a0000a0d10402800148503e40b00009004a5008112fc0b3ac15238ec01401000f83a83c054000380c02ca605485104a7274a45cd704580b0000e030a83788929c81291715d116054001284c3e4110005bb06ba36cd80e80b00047124f9008000040b008910291046d0c1dc804100100116438322ac5215cb202800038c02fc02,
  0x240002408158583e408000a93e453134c52ac08435100a0a60b42e054ec238080000e030a237acbae2bf104bb0b8001805e3e82d0000e030052386a1b4f8056cab24de105a669ce339b010a000020c006828054ec23808000281707b33c280000e030b6378cfa0688104bb0a000190663e81a0000e0310d164560a405384842386a3e0150f0be0dca4a469037841699a738ce6c04080000e030013580a0680835c133543c3819f6804137a5bb22e5b70a5128f13b48c004000380c020283542d0f041381a137adbb925a2944a3c4ed2300800259b6ae32944a3c4ed2302d0000e030130519a66c4137ae8b7e5f2944a3c4ed23028000fb3f10c050000380c020a50c90c3f905050d5b1ac7104de684080000e0319b668de106cc050000380c6d1b566441378e73a16704c000301335c081041467c080000c8a623104d504d9a,
  0xad0608041a34070000e0300105008024180c0e101cd7088281059c688d537ae2962d9b14a6178f23b88c004000a02f470a6474601790c318fe434aa0d6deb9cee3c88c0a0000301910c7e1fd9d400d50ec350000e03257978d53799d0bc000380cb12cb354de67428000c00bc661911c3245a430ac284220aeada4aa43c8ee230220000e030090a09201c310a434210410d47229d0d1c0ac2ac892a2ddb98ef3cc8c01c000380c95a5d354de678350000e032ebba65c290a8378d50e07e3d8340000e032c3b26ca354413799e0c4001444b2c898430300002f0a02e23c7b0a0000380c104c11b8761d0ad434c53f50c284223fc2f002b2abc200982e0000e030283787ba329035441678280008fa445c0a00014c4d15818314ab43418000093e4d714c4d0b41a314ab298c044009000582a414000051a86119c6d050ac3190d,
  0xec3ad6323900024000380c08807024410a106354de96ac7294eb128070019a6a9af6d0080a00018c6d1a499430220000c024a50c84a430eb3faccb1843064d52907e1fc38400090000c97e590a443354846d5ab6c19b02009000e63909002000030842ff40118772951706c43
]

private def exports0 : List (Nat × (Nat × Nat)) := [
  (29, 0x100000000000000, 0x4400000),
  (14, 0x20000000, 0x8400000),
  (298, 0x44000000000000000000000000020000, 0x800000000000000),
  (30, 0x121000, 0x800000000000000),
  (297, 0x1000000008000000, 0x2000000004000000),
  (285, 0x3000000008000000, 0x4000000),
  (288, 0x3000000000000000, 0x20c000000),
  (78, 0x2400080, 0x1800000000000000000000),
  (337, 0x2000000000000000643120200, 0x0),
  (59, 0x2c00000, 0x1800000000000000234),
  (68, 0x100000000000442820100, 0x800000000000000000000),
  (84, 0x2800100, 0x1800000000000000000000),
  (828, 0x8000000003c0007000, 0x0),
  (831, 0x8000000000003c0007000, 0x0),
  (22, 0xf00000000400000, 0xc000000),
  (32, 0xc00000002000000, 0x1000000),
  (38, 0x600000081000000, 0x800000),
  (222, 0x1c00000006002000, 0x0),
  (35, 0xc00000003000000, 0x80000000),
  (175, 0x400000081800000, 0x200000000000000),
  (287, 0x800000000620100800, 0x2101080000000000000010000),
  (252, 0x2400080, 0x900000000000000000000),
  (253, 0x282c02080, 0x1000000000000000234),
  (62, 0x340000000, 0x1200000000000004884),
  (278, 0x3c3c02000, 0x10000000000000048b4),
  (266, 0x10000000000000002a0002800, 0x280280000000000000010),
  (118, 0x2400080, 0x300000000000000000000),
  (131, 0x3c00000, 0x3000000000000000000000034),
  (13, 0x0, 0x1000000000000000),
  (21, 0x4400000000000100000000000800, 0x0),
  (24, 0x22000000000000000100000000000800, 0x0),
  (28, 0x4800000000000200000000001000, 0x0),
  (36, 0x24000000000000000200000000001000, 0x0),
  (64, 0x5000000000000400000000002000, 0x0),
  (66, 0x28000000000000000400000000002000, 0x0),
  (97, 0xc000000000002000000000100000, 0x0),
  (106, 0x60000000000000002000000000100000, 0x0),
  (110, 0x2100000000110800, 0x0),
  (112, 0x2200000000121000, 0x0),
  (114, 0x306000000, 0x800000000000000),
  (116, 0x206000000, 0x800000100000000),
  (124, 0x0, 0x6000000),
  (41, 0x0, 0x6000000),
  (133, 0x2000000008000000, 0x4000000),
  (134, 0x2000000008000000, 0x4000000),
  (145, 0x2000000008000000, 0x4000000),
  (120, 0x800000000000000, 0x2000000),
  (148, 0x800000004004000, 0x0),
  (149, 0x2000000008000000, 0x4000000),
  (162, 0x2000000000000000, 0x20c000000),
  (2, 0x182000, 0x0),
  (174, 0x6000000, 0x800000200000000),
  (15, 0x400000002102000, 0x800000000080000),
  (11, 0x0, 0x400000000000000),
  (5, 0x2300000004002000, 0x800000000000000),
  (17, 0x2000000280042000, 0x4000000000000800000104105830),
  (168, 0x200000000000003c00000, 0x1800000000000000000034),
  (34, 0x1200000000000423400000, 0x9000000000000000c0010),
  (188, 0xc00000000000000004000, 0x4001000000000800000104101800),
  (194, 0x3000000c00000000010000006200, 0x4000400200200000000004101830),
  (201, 0x2000000000042200, 0x1000400200200800000100000030),
  (205, 0x400000000000000683042200, 0x0),
  (232, 0xc00000000000000006000, 0x400200200800000104141830),
  (256, 0x640021000, 0x400300200000000000000020),
  (257, 0x2000000006e3002200, 0x34),
  (49, 0x2800100, 0x280000000000000000000),
  (210, 0x1800000000000660000000, 0x600000000000000110004),
  (264, 0x10000000000000003a0006800, 0x0),
  (283, 0x10000000000000002a0002800, 0x200000000000000000000000),
  (284, 0x10000000000000002a2802900, 0x0),
  (289, 0x2e0002800, 0x4001000800000000000004104000),
  (200, 0x2400080, 0x600000000000000000000000),
  (292, 0x12000000000002c2402080, 0x80000000000040c104830),
  (295, 0x1200000000000000002000, 0x40080080000000040c101a30),
  (301, 0x1200000000000280002000, 0x100080000000000040c101a30),
  (263, 0x1200000000000280002000, 0x40080000000000040c105830),
  (302, 0x8000000003a0006800, 0x0),
  (265, 0x400000000122c00080, 0x400200200802010000084010),
  (138, 0x283002000, 0x100100020000000000040c105830),
  (119, 0x10000000001000002a0002800, 0x4000000280000000000004105010),
  (12, 0x800000000000762c00000, 0x200000000000000180804),
  (144, 0xa00000000000003002000, 0x800000084105830),
  (50, 0x800000000000762c00000, 0x280000000000000180004),
  (121, 0x400000000623c00800, 0x20000001000808000000000000000b4),
  (122, 0x20000000000000000300000000003800, 0x0),
  (53, 0x462c00000, 0xa00000000000000080004),
  (158, 0x363000b00, 0x400000800000000000000),
  (91, 0x4000000000000300000000003800, 0x0),
  (107, 0x800000000000000463c00200, 0x1000000000000000000080004),
  (67, 0x400000000742405000, 0x200000000000090004),
  (3, 0x2300000203c02000, 0x80000000c180034),
  (4, 0x800000000000000502c80000, 0x1000000000000000000000234),
  (1, 0x500080000, 0x180000000000000000000),
  (16, 0x500080000, 0x280000000000000000000),
  (20, 0x400000000702c84000, 0x234),
  (10, 0x500080000, 0x300000000000000000000),
  (9, 0x8000000000007e2c82000, 0x200000000000000100004),
  (26, 0x10002000002c0083000, 0x20000001000000000000000004104800),
  (27, 0x8000000002c0003000, 0x600300000000000000000020),
  (31, 0x8000000002c0003000, 0x400000000000000000),
  (37, 0x20000000000000c00200000000007000, 0x0),
  (42, 0x20000000000001400200000000083000, 0x0),
  (43, 0xc00000000000000004000, 0x20000001000000800800000104100800),
  (18, 0x2000000000002000, 0x40020020000000000c100230),
  (25, 0x500080000, 0x600000000000000000000000),
  (44, 0x500080000, 0x500000000000000000000000),
  (19, 0x3c00000, 0x1800000000000000000034),
  (23, 0x10000000000006e3c02000, 0xc00000000000000000034),
  (45, 0x2000002c0007000, 0x4001000800000000000004100800),
  (47, 0x400000000000002c00000, 0xa00000000000000000234),
  (48, 0x280002000, 0x1000800000000000004145230),
  (51, 0x1000002a0006000, 0x4001000800000000000004101000),
  (46, 0x280002000, 0x4000400800000000000004141a30),
  (0, 0x2300000663c82000, 0x80000000c100234),
  (7, 0x2400000000001008000040000, 0x408000000),
  (33, 0x2c00000, 0x3000000000000000000000234),
  (6, 0x8000003000003e3c82000, 0x100020000000000040c100234),
  (8, 0x40000001000801000000000300084000, 0x8000000400200000800000000000200)
]

private def stream1 : List Nat := [
  0x84f0dc2d87002dd6da6b9c2c62cc79b28551581504cd761400b12ddc640501d260b71261cb5624b9614b362099bfec70e8c683acab211e49800b12ddbc6c5bac7b9aaca1f513620006218b614be2fc68614006240d2643abb2ef31a12b020dc370b62400b12dd626edbace19a66faf8b31e6ca1f4131545635d89002ddc61bf6f6ca2cd8c624bf2f86862400b12dd61b1b2e587b1eff1304a62a0cbc30bb00d661c00b12dd2e6b426ab185217130d6324cd1958a002c4b76f21f04611d879ba68c5aca2cd8a6358ec6987002f4ac6719d4d6324cd195870018619efcc521161800c5e6d61800c542d0b400b12dd2d31c2d70f2ceb161cb918d1161aca30469499b226099b1d1b49800b107b1f07a44511000c531866498d649800b12dd61eb526099bb210b289b47187002dd6c70fbadbeb2b1d18d871a4c261c006c6f71e9b1,
  0x6e4b70b8000902eba88009000014073e049c4858132ffbb899bb049002c4b745b2e6c71304a1de0c838b5266ca26d1e130002cf0b25cd606877002c4b760d8489b25f0b2ceca16c59068d716c00b12dd160ae1dcb91f0b51ec4611d889aacab191316000b766f9a6c61e6ca2cc5515813054d72b800b12dd9b6681f0792e4b31184704c1535877002c4b75b56d1b3b28b92d463bcc58002c4b74b4448b512499262ec1630a840b92691b12400b76cab211c16000b12dd124b918d11b29b22cd9a6619030469180581dcaf2c46535abf05478124001284628c8639877001b12cc491eaf712400b75b8b28636459b664c0144491a4ae2c11d194d7afc151dc4900059154a421ce647400b12dd61cb944ac7bfc98b0ac0c26cab211d44800b12ddbd87a1f04611d889b2cab1912448001e4b304c15359880018526020b087ab020f,
  0x198a8310d107847000561607ac14a916ca8198aa34f111047b1600016c7bc44aa198d1078151e45b002c4b745b2e4632ea6599cb62e19316c00655962d8b898c63002dd99270998b82daca6505b002dd0200940af93f824c17071b88f3905800047314662a0c43441e158002a8c634c4111c00b76e80242ec4b13348a90a42527480398e3b96e4b24ae618561ee739dc35330c81902e002c4b74b4c202e16c7a18cb9b1458118472e9889b0b54442e00185bdc63002c4b745b2e9b76e0b52e590b905b002dd162c9616df2d59116c00b12dd0b8241587a16cb9b144611d880741e3582e0005bb04799da7232cc71905b002789d0cb31c6416c00b12dd1f6ca1545616c1d078d7158003407904c5b002c4b74240b8b9160ba16cb5642e40b8006e9bb31ccb1905b0019218ee516000b76e22d6e6b90c0146e3190b032d9b65dbc,
  0x5454d55c8520c680bc00b10ef314e11988d3183f0cc241f64b1f1394c929214831a02b0013a4cd2a214831a02400013090140646d22ce105000310793a81022c240001d04c7904c00b12ddb7aa8b52d20340cab8021ac881a820b72da080000830208000b74023fc02000fb498490ac200102e090a8198a934b070bc98080002a8d3c40412642e000583441d0609709000b76e80b85816f0d08312c4ca9094292009d38ee5b92c930128304d717820002ddb4906ae0b4260240807a13309264b546b0ab9c8b8415db1c200030b0745b0001a0789716000b76d241ab81604c264b50e91ac2ae722d5db1e15860c73306413000c370c07858002c4b744cc38b9b1ccf1284c00219858c732c641300016cf8130b4c202e0002e01058c48d209c2b2009d3985b2a0662a8d3c44411ec2b0005b1e41d078d116c0004c153445b00047,
  0x908efb1ac51ed3f185384c48420868050001e8631ec498761cb1ac518463002c4318ef314491f647b152e4508735869124004bd444548635c69124001e4c43a88b0482f1e849c4a2087c7bb1ac55395255882210680bc00b102f1ecae1f623b154b21c6935846110c228cec0bc00b106153010080f22186935c5514cc3290ec2b8000ac792ba1ac4a4490e423bec6b147b4c5384fd44210821a02b0007a18c7b1de1d872c6b14612b800314c6198770031b86e46914efb1ac54f93751130214831a063002c40af121247b16c7d92a20b14ef5013b4ad34210821a02b0003f130ef87ec554956538822106816c004d53c4b082210681300087a490b648034efb1ac5b81364f52d508822106812400b107a0ac2f1ec3f1f623b154052d5353c87180741d8650ac00b115454061531411f086144751cc650fc0088a21c6ec6b1555,
  0x1e412044c42ccb49fe802607a2647b430b1002c41f2c711045358b4002c4b207d14c5435cb3002c418cc439c6d048b126312719c57109b268996057d5e4a127c682c400b12dd2c4992cc9b7249a5d8a41a4d61104a218c03a0b1002c45c1825fd775ec9a28c511a49124cd76bdb014c711c887518b3002c471dc8c6c9a26d805e0625f0a2280682c400b10630b6e02bc992c09b7cdc6268f35a95a58d6f2849f1a063002c42b8b03cdc5269815f5792849f1a0b00016b56d6427ca11a0b0002c4711f17c8f32689b5956c5717127ca11a0af002c4260631dc992b89b726c75f9765bd7aaa8602489419463002c45dd7f5c1825ec9a28c5124493194ae002c4c6c6371dc8b1c9b1897c5e180280a21a063002c4314f3198e11c8330bc9b7d2c75a158584a22806818c0056569588a2280680bc00388140ac2fac46386b1291243,
  0x2086809400b104c1547ac4a1f1f14e54956208841a055002dd504610fd4c54154b14862a04f1446904015254751ccd76a1aa154a92b4c163c5500008028c43bc770ff121304c002c4092c31f64b88a491f0ef1e9394a5325008520c6809000b1024b0e218787c1e95153555184832146809000b0cc43bc1392312b145b4f5364b48520c6809000b7413046a902403015011e889506c309013000142c6b12dcba264b81ecb69ee7e2607ab1ec543414001ed7c1c32e077b1cc6260f33156f5751f298d61a4b80027d7bcb62e800b12c82dc992e07bb18b62e67a1f2c7440b7000981e90e2e4002e1c070898b1c622e000318f3294e1c49ecaf6c75b967580a127c682e00026077315701895e480a535c6929400b131b2d6c62da7c9e6c71f0981e90f2dc003bcf3384b6001eb705ee260f3b1d5f5996d188a2280682d40025cb1,
  0x1a049002d2034771e8a81241e12400b761b90a4591ad20300b0347a3bec6b16bb4f9444c13722046b0c46000832146811800b104625c551e4182644ac4858715c6b1c9b005815e57d2849f1a001002c4014c4318f32c06626cac7cc29b1d5a58d6a27ca11a058002c4b74080bc980049b726c75d97a5f96f2906918092250652a0583584a110c0218e812800b74625dcae0200128eab2a0691601935c7916453304873a001000c41dc2f002c40602fb0c9826df4722c73cd685bd61560a22806806000040112ac550002fb0c98061c7b1c625e17c600a028868060003ccc406018000afc482f002dd060110200900405ae2cf2606caa170b0c2f06000b12dd388031e4241ec551f425882231e87c53d5352d4021c69180741d8652a0100548e359a969c462b4ac3018f11800b1005310ef3187719b12928ac1f0254ad3b4d084,
  0x100812f4e8100000cc3b204bd3a03b0009e2345b261f27c6c8b1d5c1b000b11595609bb1df416c00b10410b8e21e4332046f1247a926481f6c54b42e002c44a52ab147d92c490003d1009e2f4ec104002788d3b0e12f46f0d82e00014124410b8f90e03d2049e38c140031bc0c381003d204bd278e3124000504134cf90f4ec278140031bc0c400f4bd278ec0500001c140044916c991b07b0c4322b401002c41b1c2701c3b1c9826c621b000b10c63cc6c7b5ecc489b2696e59d605cc9f284681b000b100db48981dcc52a01e064a526df02691f574d6298691b0001044216e979f44a16c00b12c81f45316e799f07a262c52690f16c00b76d212905a228f328ce194a82cc1e16c001e89831421128007bcb5b204200041108ad10400b10e21187b1261d86a1c1f47ab146112400b10493bf12912431f6c54fd314e06120884,
  0x190a2000a2b181e1ea398fcc833064288008ee41320cc190a2002c40d4d307c79224a0b147a1847d8fa38874cc3206407c008f236868cc32064280008f637870cc3206422400b101fb14301f4851ea208ea40320cc1901f0015353d4052c87180761d064214005386150c801e86e0c030002c407c7d88e418eccc3206407c000d4322f49e3b035000d30787a87e3f8e4cc3206407c00505545415753086144751cc64078000506c1043b2141e07eb12a014000850741b058bb2707f38c85000b42ce9821400b103b7b9ef705de795eb26c9a2609e5d17557cf43d48a3cc640ec0038a4591a42b16c61e86110441002c31b000104811bd3010400b0c141b08325c401e411040a8050003887920c83002c4104aa0d8811bc491ea489247c1f52d20c00c6c2e25c401e412044b32d295a3a8019c981e82132cc71906c0003b1b038,
  0xa34cc320642bc00b100e0d03e0f06f2a8e7384ab318af1b6c71889b07de079c8b320cc6800e002c425ca6b1c6207c9b2bc002608c0b6b2acc272f08038cab000a6190cc7a1ea262c8609775fca324c5129800321e3786c8261825dd7b28c91144a6000a63a0810c83134caa038972946dac498b1c9c1fd5d0588b03800b10bdc403a038972946d262c71889b781e770cc83306429800701e4774c83306429400709df798c8330641b400b100eb1c0f26c1f261c67a5e2330c81900e0017e5e9765beaa180922506407c00189795c898ac80f002c40389b725e37a8cc3206403800039c5261775c1825ed7f28c5124c911900e0000e190cc355e803c985dd70608a324c5103800350c8039e1261775c18228c911440e000e21ec1f0e4370d0aa234ea384ef288791b6b10741b2ec9c3b01d002c428ac50c07d2147a9023a330c8,
  0x1dc00b10e21ec4916ec51de1a8747a1f46112400b10563be44c487d4c544200770007715b0615800b124790e1c1f47a1dcefbec5b002c407479126c50c07d8807a5014b3c0490001d3181d002c488e1f1f47a5054c3c049000c40bc66c48d207400b12dd1b0d30e03d2049e038e30501606ec71f04510cc006c009f2961281b0007925c11048d105800b1014b1c1625def7adc126c983cd5f05000b101626dc87c8f32605b05800571783cc9871016001c77b9f1260973cc5b05000b10e20387c0507991a4286c7d1e8ef4c00e002c40507d88a493bc7a124140012d534ef1ea1e0500091621920ef1e47a1240e000010501d2640e1ec310d0322f4aa34caf2c6b12d01b0589c1fce3004002c68ca4e7e320cc190b1002c40c8331f6c82e689a427a320cc190b1000b025c79048112ccb49fcaf2bc0025c981e47a430b000294,
  0x381406e7c9f679b1ec5b22c62607a43c0e000971e412040112a0ee09280b1ec5114433081b002c4705c77201425ec82689e03c14002c486e2188a1e3880e1e47c1f47a2055703800060f306c9e050ef2d8e5c00810e018000330f46fc00e106c003880e3bc810cc380d88d2a8e106000b100501c1b0581d10a7c9f67926ac526c7d2607a43c16002c4b741625c181e4553b824a009ab144510cc005800b12dd26c7d148543042400016058000901b07442a5e88a3cf33bcb6b1ac814c52328ce1959d678b22a4ad49c1b0001631097060111e4240001b074421281b000e21181d0001625c4a0601b000e20907905800b10010100506c1d12499058477027a9ec7c1ec9a26c7d44001002c4263041e9c270c9a26c6211c00158c6c48d219847c181d002c40749705877b1c0f26dc6261765bcf605800b11c57249b261705dcf6,
  0xaa47d882231e87c52d4053d5321c6017c761d016194182a4b2bd6e92a9a605000691ae23c8e2410c060006b5a5bf816002c40500b1f14e18543549561eaaf210821a014002dd87c7a0fc6155150531412185113c691d473050a414c52304ee2c855255a6694ad2b18f05000b74ec3b6a6a9ea53048eba4bf2f85561014002c43bc1131814912388fa471e8c51f114334c968c11002c4b18141f1314fc614e07ac488221068050008de3d90c7a31515328ce68c14002c4310790ac4c0947d04400b106c0580e010140601106e799f27d1e8981f09ab207d43c0e002c40441d0868ba487c26844324cd19011002c4b207d14c1d1f09a0ba8fa20ce32864074001e89843c2e0028aa44ca338640740025c790441d086c7b14cf110110028ea56992607a084c732c6408400b10d0b207d14c1d000400ec9706000104830b81400018,
  0x5000185311e880c4821002c41e42f312fdc48662a59c23c222012c4ac7db164a0500001407044990507b0c432318aa3b8240767e9fcb004400b12dd26ac5114433001d002c40501d25dc3709c026c9a2606205000b101d26312715c62689b6057d5e4a127c6807400b102126dc9269765bd7a5faaa1a460250921941d6b9a21547007400b12dd38809ae01d218963fc7e10eae03899300ee2a8a8bbd8f684a907400b117f5ed775c1822b89a28c511a493244216b9a21547008400b12dd074e2026b81f88725802b640e14c52264c13b8b22aaef63da12a421000e91c07215545519ac6b46e07400b10143ccc606f127b1ed2689b5b86259d602849f1a014002c43149806df079de02691f334c96ac1b002c426d201889a77de6328ce6ac1b000973102f18c58c4814002c43887b044141e61c8761a1f2c61e86104400b1014,
  0x320f83a204bd3a01e000c83306406c00b76c82b8d01745316487304e80600006c1025dc3709c0b22c72606204000b102126dc971ac7be0985e97e5bd76aa86025092078651c0102a1ae6b4721b81804000b100f269c5be0985fd7b5dcae5c0a31449124c1e1c0102a1ae6b4721b8180840067da12a41e002c43ccc60781bc49ed7b09bb1d601889d06c00b10c40bc9719afdc48a9672bd2755a56c9a26df307800b10e21ec14010210941e1e4a02261d1e87c1f46105000b101e1f62088c7a1f085078000c2c587c1e1e81e002c428879280891e87c1847d8e23e320cc19025000390d421002c4050211e45b8761a1f07d1e86105000b10211f62088c7a1f2fa5015353d4b21c601d07619416060a9084000c2c587c7a532fa505505503f218511d473058182a421002c43bcc60505b1f0211f6388fa443147a450cd325a3,
  0x22d8a01004c0008c280988c2a4ea0440036cdd1a0100000e038003bc0e040c498660b32cb1a40e002c403ecb1f069122cc94e5d324cd194100025c94a62b1acc15cce3286503c003147a0a00e03ecb1a6cc96a50374db1a00e0025993cdd36c6803c00b10c41e4134a47db165f954dd36c6803800b10060390ab6c06002c4b62ae03800b1001422cf00400b76d5034880086b3ec01038110509903c181ec320d0312a81e2d804040bd004003b81d0927e9fcb007800c48981e82306000040181e8b02c6c7b150d040000a6e1060002ac9d3ac10002c4040040781803c9b725c670ec72609707c0f0000f25dc2702c72606203c00b100f269c52617b5fd705dca31449124c6403c0006021096c725c0f07c987a5e206c18001e77801b094007a9e306c21002c4b2018263122949d25d7956c9a29818002c41889a1b49706018,
  0x2fcbe2a18307800260d90a8230b06e314a939c19000e23c40ec48198c07936017054122a08e3a80e0001e3bcfab2ec5bf4480666194e5d310c93346506400b100b0307d380574b47993256328cd19419ac09e276b14849c06400a68e5a729b2f08e2fcbe065832a0190026003cc4078003647a044283140e002c400c05b380e078183c8e307424a1a87a0c1000c00b101e771db382cb1a41e000980501eb2c69b31d0760100780075dcf0401e0002a08c2c1c4ac39c14000f30384ab34e30742419c0e002c403813b2c9a1a44eb31fc81a0a324cd3106503800b120982dfb814c4b20e0174ce3286504c00b10983142c03acb26869562cc25e037e41003800b100e25d5926e087f81003800809f80400e000e2b341300c03002ddb480d02c0c00c0503900ad803002c404e338d2cb3806904c001e81104ecb1a6cc8a62e04013,
  0x538695214a1c41328c4b134c01cc751941635aa4a88dc04c00b74e3300501cc751941635a9ea80dc04c003bcc60e410b2ec51a52bb30799624e378dc1a010002c40407d4b07995e4d378dc1a01000254978dc378680400003899aac9804ecd1ec4a060e32c01d09281a10100380004c14066cbb1c695dacc25dd47301004c00b101926d7725dcb74c1006400745d904019002c43cc2f3155e5742c26c9a811fa04013000e21e87bb340e04413b2ec51a54bb30798962c0400e002c404c795307d8be2a04013002248ac1004c00b10c50bcef0a12e4bec51f65b9441003800b0c03038f704ecd060e33641d0906700c00b1019c4813771da382c825cd8174540481c068782a0e704c00b1013268f33eacb13afd07a0a7f206310c93346504c00b100cb20e0570977fdf5334c91941e2008109d162a47fac41e0029aa729bc04bc,
  0x7010002c482e0926ecc25cd81741c3400e002c4364980a8230b0a91b8e7014cb190c7042cb2684e039f925cd833c1c01400b11fe7e09bb30973605d070d004000b1005b2c9a1380e80c97360cf07005002c426ecc4940e002c480a0825cd8382c80705d3400500003014da0387b0d0390dc99234aa318ea00c00388990d03e0f06f2a8c639c0e0000503810266ce04c7bb34340c8e33182407682a14140140004c1905814729ce73497b22c75e413001d2755d625ec7b2179064000f03e0d0722b4e705800370de1a014000f33183e04ecbb1c6956acc25e017dcde3706804c0004c9756ec881dfd378dc1a013001f6800de3706804c00b74e2b347b04013b2ec51a6cc89e321e54b5392b525471c414aa85c168761d0c10586535ea3a84dc04000b74e33045e1d8740586535e9fa74dc05000b12dd89a358c47d380794b14c,
  0x42d0900400b1001b410700400b76a8b4c0d030021ac881a8fb0040301007014da038f11ec370e4342a88d264e13a80f0b712af4bc274e300400b107a366bc03c1037ec545c0f0025b9441b04000b107d3811803c00388993dc340f83c1bcaa39ce12ac0e3642d088bc200e303800b100f0381037c9a48c0e002047e81b04000b12c83812403c0025cd84880e002c4014f2038f7060e3364240746701400b1010038dfb144803e301e4d805417048a822cea0380004e4c958c93346403c008cc0f19e600380e002c41e8d90a011040dfb1448050139425a324cb19010002c41f6cc4641400079360cf05c13002c40407d3805704e5993cce32864040001e4d83401704c009565f31ccb19010002ccb18d015c0e002c4388f70140e771da76c9b36097b1c1c0695c5e0a82ac050000eb1ecb138107fdf5334c91900e000d825ccf,
  0x2dd00402b5ab7aeabb40d0400400b12dd00402b5ab729ebab5eb9ae0882588a3a8020000200c02002dd0040d0300bb4abaaecffad8fc3f403002c4ab2ad00800b10080240a08006006d1
]

private def exports1 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]
private lemma near_eq (i : Fin 6) : near i = ⟨1+i.val, by omega⟩ := rfl
private lemma far_eq (i : Fin 10) : far i = ⟨7+i.val, by omega⟩ :=
  Fin.ext (by change 1+(6+i.val) = 7+i.val; omega)

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem mainProof : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1.H2 := by
  intro G _ h5 h4 degrees hNear hFar hMask
  let p := Tuple.sort (score G)
  let e := reorder p
  let H := G.comap e
  letI : DecidableRel H.Adj := inferInstanceAs (DecidableRel (G.comap e).Adj)
  let f : H ≃g G := SimpleGraph.Iso.comap e G
  have h5' : H.CliqueFree 5 := SimpleGraph.CliqueFree.comap f.isContained h5
  have h4' : Hᶜ.CliqueFree 4 :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.complEquiv f.toEmbedding).isContained h4
  have degrees' (v : V) : 6 ≤ H.degree v ∧ H.degree v ≤ 7 := by
    rw [← f.degree_eq v]
    exact degrees (e v)
  have hNear' (i : Fin 6) : H.Adj 0 (near i) := by
    change G.Adj (reorder p 0) (reorder p (near i))
    rw [reorder_zero,reorder_near,near_eq]
    exact hNear (p i)
  have hFar' (i : Fin 10) : ¬ H.Adj 0 (far i) := by
    change ¬G.Adj (reorder p 0) (reorder p (far i))
    rw [reorder_zero,reorder_far,far_eq]
    exact hFar i
  have hMask' (i j : Fin 10) (hij : i.val < j.val) :
      H.Adj (far i) (far j) ↔ fixedMask.testBit (j.val * (j.val - 1) / 2 + i.val) = false := by
    change G.Adj (reorder p (far i)) (reorder p (far j)) ↔ _
    rw [reorder_far,reorder_far,far_eq,far_eq]
    exact hMask i j hij
  have ordered : Monotone (score H) := by
    intro i j hij
    change score (G.comap (reorder p)) i ≤ score (G.comap (reorder p)) j
    rw [reorder_score,reorder_score]
    exact Tuple.monotone_sort (score G) hij
  have hfix (u v : V) (hne : u ≠ v) (b : Bool) (hb : fixed u v = some b) :
      decide (H.Adj u v) = b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact fixed_ordered_sound H hNear' hFar' hMask' u v hlt b hb
    · rw [adj_bool_symm H u v]
      exact fixed_ordered_sound H hNear' hFar' hMask' v u hgt b ((fixed_comm v u).trans hb)
  have hF : ∀ cl ∈ rows.map Row.clause, validCl (assign H) cl := by
    intro cl hcl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hcl
    exact Row.sound H h5' h4' degrees' ordered hfix r (List.all_eq_true.mp rows_checked r hr)
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl (assign H) cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 600) (fuel := 35) (baseMask := 0xfff1ffffff87ffe13feffe00000000ffffffffffffffc000000000000000001fffffffff9ffffe0000000000000000001fffffffffffffffffffffff981ffffe77ffffffc7efffffffffebf3e7fffffc81ee7c60007bf9998070002d3fd8c18c287ff8fffcfcffffffbf9f557bfffdbffff3fffff7afb0fffffee1fffffdfffeb6ebd79ebfffffffffff7dfbbffffffffffff) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 436) (fuel := 36) (baseMask := 0xe00000078001ec01001ffffffff0d0e8400f7d830bfffffffffffffffffe121908036f00001ffffffffffffffffffe00000048b0408000000ff007ff80001b80000003810cca9b800141c3800c803ff9f83ffffffcfffffffffffe22ffff7d7c0070283033300f4537ffefeffb27bffef5edbcfffffefdfffffff7ffb5ffd7f773feb7bfbffef3ffafbf64212208111d98) (importMask := 0x3fffffffffffffffffffffffffffff)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb1 (0, 0) (by decide +kernel)
  simpa using hv

end R55Graph

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1.H2 := R55Graph.mainProof
