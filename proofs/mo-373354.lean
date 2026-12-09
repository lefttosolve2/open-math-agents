import OMAStatements.S_mo_373354

namespace OMA.P_mo_373354

open OMA.S_mo_373354

/-! ### Part 1: Explicit factorization maps `θ` and `ψ` -/

private def forgetPaint : PaintedTree → BinTree
  | PaintedTree.unpainted t => t
  | PaintedTree.painted l r => BinTree.node (forgetPaint l) (forgetPaint r)

private def psiRaw : PaintedTree → BinTree
  | PaintedTree.unpainted t => BinTree.node BinTree.leaf t
  | PaintedTree.painted l r => BinTree.node (psiRaw l) (forgetPaint r)

private def paintByThresh (thresh : Nat) : LTree → PaintedTree
  | LTree.leaf => PaintedTree.unpainted BinTree.leaf
  | LTree.node k l r =>
      if k ≤ thresh then PaintedTree.unpainted (LTree.node k l r).forget
      else PaintedTree.painted (paintByThresh thresh l) (paintByThresh thresh r)

private def thetaRaw : LTree → PaintedTree
  | LTree.leaf => PaintedTree.unpainted BinTree.leaf
  | LTree.node _ LTree.leaf r => PaintedTree.unpainted r.forget
  | LTree.node _ (LTree.node kl ll rl) r =>
      PaintedTree.painted (thetaRaw (LTree.node kl ll rl)) (paintByThresh kl r)

/-! ### Part 2: Leaf counts and factorization identity `ψ ∘ θ = forget` -/

private theorem binTree_leaves_pos : ∀ t : BinTree, 1 ≤ t.leaves
  | BinTree.leaf => Nat.le_refl 1
  | BinTree.node l r => by
      have hl := binTree_leaves_pos l
      have hr := binTree_leaves_pos r
      simp only [BinTree.leaves]
      omega

private theorem lTree_leaves_pos : ∀ t : LTree, 1 ≤ t.leaves
  | LTree.leaf => Nat.le_refl 1
  | LTree.node _ l r => by
      have hl := lTree_leaves_pos l
      have hr := lTree_leaves_pos r
      simp only [LTree.leaves]
      omega

private theorem paintedTree_leaves_pos : ∀ pt : PaintedTree, 1 ≤ pt.leaves
  | PaintedTree.unpainted t => binTree_leaves_pos t
  | PaintedTree.painted l r => by
      have hl := paintedTree_leaves_pos l
      have hr := paintedTree_leaves_pos r
      simp only [PaintedTree.leaves]
      omega

private theorem lTree_leaves_forget : ∀ t : LTree, t.forget.leaves = t.leaves
  | LTree.leaf => rfl
  | LTree.node _ l r => by
      simp only [LTree.forget, BinTree.leaves, LTree.leaves]
      rw [lTree_leaves_forget l, lTree_leaves_forget r]

private theorem paintedTree_leaves_forgetPaint : ∀ pt : PaintedTree,
    (forgetPaint pt).leaves = pt.leaves
  | PaintedTree.unpainted _ => rfl
  | PaintedTree.painted l r => by
      simp only [forgetPaint, BinTree.leaves, PaintedTree.leaves]
      rw [paintedTree_leaves_forgetPaint l, paintedTree_leaves_forgetPaint r]

private theorem psiRaw_leaves : ∀ pt : PaintedTree, (psiRaw pt).leaves = pt.leaves + 1
  | PaintedTree.unpainted t => by
      simp only [psiRaw, BinTree.leaves, PaintedTree.leaves]
      omega
  | PaintedTree.painted l r => by
      simp only [psiRaw, BinTree.leaves, PaintedTree.leaves]
      rw [psiRaw_leaves l, paintedTree_leaves_forgetPaint r]
      omega

private theorem paintByThresh_leaves (thresh : Nat) : ∀ t : LTree,
    (paintByThresh thresh t).leaves = t.leaves
  | LTree.leaf => rfl
  | LTree.node k l r => by
      simp only [paintByThresh]
      split
      · simp only [PaintedTree.leaves]
        exact lTree_leaves_forget (LTree.node k l r)
      · simp only [PaintedTree.leaves, LTree.leaves]
        rw [paintByThresh_leaves thresh l, paintByThresh_leaves thresh r]

private theorem paintByThresh_forgetPaint (thresh : Nat) : ∀ t : LTree,
    forgetPaint (paintByThresh thresh t) = t.forget
  | LTree.leaf => rfl
  | LTree.node k l r => by
      simp only [paintByThresh]
      split
      · rfl
      · simp only [forgetPaint, LTree.forget]
        rw [paintByThresh_forgetPaint thresh l, paintByThresh_forgetPaint thresh r]

private theorem thetaRaw_leaves : ∀ t : LTree, 2 ≤ t.leaves →
    (thetaRaw t).leaves + 1 = t.leaves
  | LTree.leaf, h => by simp only [LTree.leaves] at h; omega
  | LTree.node _ LTree.leaf r, _ => by
      simp only [thetaRaw, PaintedTree.leaves, LTree.leaves]
      rw [lTree_leaves_forget r]
      omega
  | LTree.node _ (LTree.node kl ll rl) r, _ => by
      have hll := lTree_leaves_pos ll
      have hrl := lTree_leaves_pos rl
      have ih := thetaRaw_leaves (LTree.node kl ll rl) (by simp only [LTree.leaves]; omega)
      simp only [thetaRaw, PaintedTree.leaves, LTree.leaves] at ih ⊢
      rw [paintByThresh_leaves kl r]
      omega

private theorem psiRaw_thetaRaw : ∀ t : LTree, 2 ≤ t.leaves →
    psiRaw (thetaRaw t) = t.forget
  | LTree.leaf, h => by simp only [LTree.leaves] at h; omega
  | LTree.node _ LTree.leaf r, _ => rfl
  | LTree.node _ (LTree.node kl ll rl) r, _ => by
      have hll := lTree_leaves_pos ll
      have hrl := lTree_leaves_pos rl
      have ih := psiRaw_thetaRaw (LTree.node kl ll rl) (by simp only [LTree.leaves]; omega)
      simp only [thetaRaw, psiRaw, LTree.forget]
      rw [ih, paintByThresh_forgetPaint kl r]
      rfl

private def thetaMap (n : Nat) (hn : 1 ≤ n) (t : PermVertex n) : MultVertex n :=
  ⟨thetaRaw t.1, by
    have h := thetaRaw_leaves t.1 (by have := t.2.1; omega)
    have := t.2.1
    omega⟩

private def psiMap (n : Nat) (_ : 1 ≤ n) (pt : MultVertex n) : AssocVertex n :=
  ⟨psiRaw pt.1, by rw [psiRaw_leaves, pt.2]⟩

/-! ### Part 3: Constructive right inverses for surjectivity of `θ` and `ψ` -/

private theorem nodup_append_cons {l₁ l₂ : List Nat} {k : Nat}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hk1 : k ∉ l₁) (hk2 : k ∉ l₂)
    (hdisj : ∀ x : Nat, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ k :: l₂).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, List.nodup_cons.mpr ⟨hk2, h2⟩, fun a ha b hb hab => ?_⟩
  subst hab
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hk1 ha
  · exact hdisj a ha hb'

private def ofBinTree (lo : Nat) : BinTree → LTree
  | BinTree.leaf => LTree.leaf
  | BinTree.node l r =>
      LTree.node (lo + (l.leaves - 1) + (r.leaves - 1))
        (ofBinTree lo l) (ofBinTree (lo + (l.leaves - 1)) r)

private theorem ofBinTree_forget (lo : Nat) : ∀ t : BinTree, (ofBinTree lo t).forget = t
  | BinTree.leaf => rfl
  | BinTree.node l r => by
      simp only [ofBinTree, LTree.forget]
      rw [ofBinTree_forget lo l, ofBinTree_forget (lo + (l.leaves - 1)) r]

private theorem ofBinTree_leaves (lo : Nat) : ∀ t : BinTree, (ofBinTree lo t).leaves = t.leaves
  | BinTree.leaf => rfl
  | BinTree.node l r => by
      simp only [ofBinTree, LTree.leaves, BinTree.leaves]
      rw [ofBinTree_leaves lo l, ofBinTree_leaves (lo + (l.leaves - 1)) r]

private theorem ofBinTree_mem (lo : Nat) : ∀ (t : BinTree) (x : Nat),
    x ∈ (ofBinTree lo t).labels ↔ lo ≤ x ∧ x < lo + (t.leaves - 1)
  | BinTree.leaf, x => by
      simp only [ofBinTree, LTree.labels, BinTree.leaves, List.not_mem_nil]
      constructor
      · intro h; exact False.elim h
      · intro h; omega
  | BinTree.node l r, x => by
      have hl := binTree_leaves_pos l
      have hr := binTree_leaves_pos r
      simp only [ofBinTree, LTree.labels, BinTree.leaves, List.mem_append, List.mem_cons]
      rw [ofBinTree_mem lo l x, ofBinTree_mem (lo + (l.leaves - 1)) r x]
      omega

private theorem ofBinTree_nodup (lo : Nat) : ∀ t : BinTree, (ofBinTree lo t).labels.Nodup
  | BinTree.leaf => List.nodup_nil
  | BinTree.node l r => by
      simp only [ofBinTree, LTree.labels]
      apply nodup_append_cons (ofBinTree_nodup lo l) (ofBinTree_nodup (lo + (l.leaves - 1)) r)
      · intro h; have := (ofBinTree_mem lo l _).mp h; omega
      · intro h; have := (ofBinTree_mem (lo + (l.leaves - 1)) r _).mp h; omega
      · intro x hx1 hx2
        have h1 := (ofBinTree_mem lo l x).mp hx1
        have h2 := (ofBinTree_mem (lo + (l.leaves - 1)) r x).mp hx2
        omega

private theorem ofBinTree_dec (lo : Nat) : ∀ t : BinTree, (ofBinTree lo t).IsDecreasing
  | BinTree.leaf => trivial
  | BinTree.node l r => by
      simp only [ofBinTree, LTree.IsDecreasing]
      refine ⟨fun x hx => ?_, fun x hx => ?_, ofBinTree_dec lo l, ofBinTree_dec (lo + (l.leaves - 1)) r⟩
      · have := (ofBinTree_mem lo l x).mp hx; omega
      · have := (ofBinTree_mem (lo + (l.leaves - 1)) r x).mp hx; omega

private def unpNodes : PaintedTree → Nat
  | PaintedTree.unpainted t => t.leaves - 1
  | PaintedTree.painted l r => (unpNodes l) + (unpNodes r)

private def paintNodes : PaintedTree → Nat
  | PaintedTree.unpainted _ => 0
  | PaintedTree.painted l r => (paintNodes l) + (paintNodes r) + 1

private theorem paintedTree_nodes_sum : ∀ pt : PaintedTree,
    (unpNodes pt) + (paintNodes pt) + 1 = pt.leaves
  | PaintedTree.unpainted t => by
      have ht := binTree_leaves_pos t
      simp only [unpNodes, paintNodes, PaintedTree.leaves]
      omega
  | PaintedTree.painted l r => by
      have ihl := paintedTree_nodes_sum l
      have ihr := paintedTree_nodes_sum r
      simp only [unpNodes, paintNodes, PaintedTree.leaves]
      omega

private def ofPainted (loU loP : Nat) : PaintedTree → LTree
  | PaintedTree.unpainted t => ofBinTree loU t
  | PaintedTree.painted l r =>
      LTree.node (loP + (paintNodes l) + (paintNodes r))
        (ofPainted loU loP l) (ofPainted (loU + (unpNodes l)) (loP + (paintNodes l)) r)

private theorem ofPainted_leaves (loU loP : Nat) : ∀ pt : PaintedTree,
    (ofPainted loU loP pt).leaves = pt.leaves
  | PaintedTree.unpainted t => ofBinTree_leaves loU t
  | PaintedTree.painted l r => by
      simp only [ofPainted, LTree.leaves, PaintedTree.leaves]
      rw [ofPainted_leaves loU loP l, ofPainted_leaves (loU + (unpNodes l)) (loP + (paintNodes l)) r]

private theorem ofPainted_mem (loU loP : Nat) : ∀ (pt : PaintedTree) (x : Nat),
    x ∈ (ofPainted loU loP pt).labels ↔
      (loU ≤ x ∧ x < loU + (unpNodes pt)) ∨ (loP ≤ x ∧ x < loP + (paintNodes pt))
  | PaintedTree.unpainted t, x => by
      simp only [ofPainted, unpNodes, paintNodes]
      rw [ofBinTree_mem loU t x]
      omega
  | PaintedTree.painted l r, x => by
      simp only [ofPainted, LTree.labels, unpNodes, paintNodes,
        List.mem_append, List.mem_cons]
      rw [ofPainted_mem loU loP l x, ofPainted_mem (loU + (unpNodes l)) (loP + (paintNodes l)) r x]
      omega

private theorem ofPainted_nodup (loU loP : Nat) : ∀ pt : PaintedTree,
    loU + (unpNodes pt) ≤ loP → (ofPainted loU loP pt).labels.Nodup
  | PaintedTree.unpainted t, _ => ofBinTree_nodup loU t
  | PaintedTree.painted l r, hle => by
      simp only [unpNodes] at hle
      simp only [ofPainted, LTree.labels]
      apply nodup_append_cons
        (ofPainted_nodup loU loP l (by omega))
        (ofPainted_nodup (loU + (unpNodes l)) (loP + (paintNodes l)) r (by omega))
      · intro h; have := (ofPainted_mem loU loP l _).mp h; omega
      · intro h; have := (ofPainted_mem (loU + (unpNodes l)) (loP + (paintNodes l)) r _).mp h; omega
      · intro x hx1 hx2
        have h1 := (ofPainted_mem loU loP l x).mp hx1
        have h2 := (ofPainted_mem (loU + (unpNodes l)) (loP + (paintNodes l)) r x).mp hx2
        omega

private theorem ofPainted_dec (loU loP : Nat) : ∀ pt : PaintedTree,
    loU + (unpNodes pt) ≤ loP → (ofPainted loU loP pt).IsDecreasing
  | PaintedTree.unpainted t, _ => ofBinTree_dec loU t
  | PaintedTree.painted l r, hle => by
      simp only [unpNodes] at hle
      simp only [ofPainted, LTree.IsDecreasing]
      refine ⟨fun x hx => ?_, fun x hx => ?_,
        ofPainted_dec loU loP l (by omega),
        ofPainted_dec (loU + (unpNodes l)) (loP + (paintNodes l)) r (by omega)⟩
      · have := (ofPainted_mem loU loP l x).mp hx; omega
      · have := (ofPainted_mem (loU + (unpNodes l)) (loP + (paintNodes l)) r x).mp hx; omega

private theorem paintByThresh_ofBinTree (thresh lo : Nat) : ∀ t : BinTree,
    lo + (t.leaves - 1) ≤ thresh + 1 →
    paintByThresh thresh (ofBinTree lo t) = PaintedTree.unpainted t
  | BinTree.leaf, _ => rfl
  | BinTree.node l r, hle => by
      have hl := binTree_leaves_pos l
      have hr := binTree_leaves_pos r
      simp only [BinTree.leaves] at hle
      simp only [ofBinTree, paintByThresh]
      have hcond : lo + (l.leaves - 1) + (r.leaves - 1) ≤ thresh := by omega
      rw [if_pos hcond]
      simp only [LTree.forget]
      rw [ofBinTree_forget lo l, ofBinTree_forget (lo + (l.leaves - 1)) r]

private theorem paintByThresh_ofPainted (thresh loU loP : Nat) : ∀ pt : PaintedTree,
    loU + (unpNodes pt) ≤ thresh + 1 → thresh < loP →
    paintByThresh thresh (ofPainted loU loP pt) = pt
  | PaintedTree.unpainted t, hu, _ => paintByThresh_ofBinTree thresh loU t hu
  | PaintedTree.painted l r, hu, hp => by
      simp only [unpNodes] at hu
      simp only [ofPainted, paintByThresh]
      have hnot : ¬ (loP + (paintNodes l) + (paintNodes r) ≤ thresh) := by omega
      rw [if_neg hnot]
      rw [paintByThresh_ofPainted thresh loU loP l (by omega) (by omega),
        paintByThresh_ofPainted thresh (loU + (unpNodes l)) (loP + (paintNodes l)) r (by omega) (by omega)]

private def sectionOfTheta (lo : Nat) : PaintedTree → LTree
  | PaintedTree.unpainted t => LTree.node (lo + (t.leaves - 1)) LTree.leaf (ofBinTree lo t)
  | PaintedTree.painted l r =>
      LTree.node (lo + (unpNodes r) + l.leaves + (paintNodes r))
        (sectionOfTheta (lo + (unpNodes r)) l)
        (ofPainted lo (lo + (unpNodes r) + l.leaves) r)

private theorem sectionOfTheta_root (lo : Nat) : ∀ pt : PaintedTree,
    ∃ ll rl : LTree, sectionOfTheta lo pt = LTree.node (lo + pt.leaves - 1) ll rl
  | PaintedTree.unpainted t => by
      have ht := binTree_leaves_pos t
      refine ⟨LTree.leaf, ofBinTree lo t, ?_⟩
      simp only [sectionOfTheta, PaintedTree.leaves]
      have heq : lo + (t.leaves - 1) = lo + t.leaves - 1 := by omega
      rw [heq]
  | PaintedTree.painted l r => by
      have hsum := paintedTree_nodes_sum r
      refine ⟨sectionOfTheta (lo + (unpNodes r)) l, ofPainted lo (lo + (unpNodes r) + l.leaves) r, ?_⟩
      simp only [sectionOfTheta, PaintedTree.leaves]
      have heq : lo + (unpNodes r) + l.leaves + (paintNodes r) = lo + (l.leaves + r.leaves) - 1 := by omega
      rw [heq]

private theorem sectionOfTheta_leaves (lo : Nat) : ∀ pt : PaintedTree,
    (sectionOfTheta lo pt).leaves = pt.leaves + 1
  | PaintedTree.unpainted t => by
      simp only [sectionOfTheta, LTree.leaves, PaintedTree.leaves]
      rw [ofBinTree_leaves lo t]
      omega
  | PaintedTree.painted l r => by
      simp only [sectionOfTheta, LTree.leaves, PaintedTree.leaves]
      rw [sectionOfTheta_leaves (lo + (unpNodes r)) l,
        ofPainted_leaves lo (lo + (unpNodes r) + l.leaves) r]
      omega

private theorem sectionOfTheta_mem (lo : Nat) : ∀ (pt : PaintedTree) (x : Nat),
    x ∈ (sectionOfTheta lo pt).labels ↔ lo ≤ x ∧ x < lo + pt.leaves
  | PaintedTree.unpainted t, x => by
      have ht := binTree_leaves_pos t
      simp only [sectionOfTheta, LTree.labels, PaintedTree.leaves, List.nil_append, List.mem_cons]
      rw [ofBinTree_mem lo t x]
      omega
  | PaintedTree.painted l r, x => by
      have hsum := paintedTree_nodes_sum r
      simp only [sectionOfTheta, LTree.labels, PaintedTree.leaves, List.mem_append, List.mem_cons]
      rw [sectionOfTheta_mem (lo + (unpNodes r)) l x,
        ofPainted_mem lo (lo + (unpNodes r) + l.leaves) r x]
      omega

private theorem sectionOfTheta_nodup (lo : Nat) : ∀ pt : PaintedTree,
    (sectionOfTheta lo pt).labels.Nodup
  | PaintedTree.unpainted t => by
      simp only [sectionOfTheta, LTree.labels, List.nil_append, List.nodup_cons]
      refine ⟨fun h => ?_, ofBinTree_nodup lo t⟩
      have := (ofBinTree_mem lo t _).mp h
      omega
  | PaintedTree.painted l r => by
      simp only [sectionOfTheta, LTree.labels]
      apply nodup_append_cons
        (sectionOfTheta_nodup (lo + (unpNodes r)) l)
        (ofPainted_nodup lo (lo + (unpNodes r) + l.leaves) r (by omega))
      · intro h; have := (sectionOfTheta_mem (lo + (unpNodes r)) l _).mp h; omega
      · intro h; have := (ofPainted_mem lo (lo + (unpNodes r) + l.leaves) r _).mp h; omega
      · intro x hx1 hx2
        have h1 := (sectionOfTheta_mem (lo + (unpNodes r)) l x).mp hx1
        have h2 := (ofPainted_mem lo (lo + (unpNodes r) + l.leaves) r x).mp hx2
        omega

private theorem sectionOfTheta_dec (lo : Nat) : ∀ pt : PaintedTree,
    (sectionOfTheta lo pt).IsDecreasing
  | PaintedTree.unpainted t => by
      simp only [sectionOfTheta, LTree.IsDecreasing, LTree.labels, List.not_mem_nil]
      refine ⟨fun _ h => False.elim h, fun x hx => ?_, trivial, ofBinTree_dec lo t⟩
      have := (ofBinTree_mem lo t x).mp hx
      omega
  | PaintedTree.painted l r => by
      simp only [sectionOfTheta, LTree.IsDecreasing]
      refine ⟨fun x hx => ?_, fun x hx => ?_,
        sectionOfTheta_dec (lo + (unpNodes r)) l,
        ofPainted_dec lo (lo + (unpNodes r) + l.leaves) r (by omega)⟩
      · have := (sectionOfTheta_mem (lo + (unpNodes r)) l x).mp hx; omega
      · have := (ofPainted_mem lo (lo + (unpNodes r) + l.leaves) r x).mp hx; omega

private theorem thetaRaw_sectionOfTheta (lo : Nat) : ∀ pt : PaintedTree,
    thetaRaw (sectionOfTheta lo pt) = pt
  | PaintedTree.unpainted t => by
      simp only [sectionOfTheta, thetaRaw]
      rw [ofBinTree_forget lo t]
  | PaintedTree.painted l r => by
      have hlpos := paintedTree_leaves_pos l
      rcases sectionOfTheta_root (lo + (unpNodes r)) l with ⟨ll, rl, hroot⟩
      simp only [sectionOfTheta]
      rw [hroot]
      simp only [thetaRaw]
      rw [← hroot, thetaRaw_sectionOfTheta (lo + (unpNodes r)) l]
      rw [paintByThresh_ofPainted (lo + (unpNodes r) + l.leaves - 1) lo (lo + (unpNodes r) + l.leaves) r
        (by omega) (by omega)]

private theorem thetaMap_surjective (n : Nat) (hn : 1 ≤ n) :
    Function.Surjective (thetaMap n hn) := by
  intro pt
  refine ⟨⟨sectionOfTheta 0 pt.1, ?_, ?_, ?_, ?_⟩, Subtype.ext (thetaRaw_sectionOfTheta 0 pt.1)⟩
  · rw [sectionOfTheta_leaves, pt.2]
  · exact sectionOfTheta_dec 0 pt.1
  · exact sectionOfTheta_nodup 0 pt.1
  · intro x
    rw [sectionOfTheta_mem 0 pt.1 x, pt.2]
    omega

private theorem psiMap_surjective (n : Nat) (hn : 1 ≤ n) :
    Function.Surjective (psiMap n hn) := by
  intro b
  let t : PermVertex n := ⟨ofBinTree 0 b.1, ?_, ?_, ?_, ?_⟩
  · refine ⟨thetaMap n hn t, Subtype.ext ?_⟩
    change psiRaw (thetaRaw (ofBinTree 0 b.1)) = b.1
    rw [psiRaw_thetaRaw (ofBinTree 0 b.1) (by rw [ofBinTree_leaves, b.2]; omega),
      ofBinTree_forget 0 b.1]
  · rw [ofBinTree_leaves, b.2]
  · exact ofBinTree_dec 0 b.1
  · exact ofBinTree_nodup 0 b.1
  · intro x
    rw [ofBinTree_mem 0 b.1 x, b.2]
    omega

/-! ### Part 4: Bijectivity of `θ 3` and non-injectivity witnesses at `J_3 → K_4` and `P_4 → J_4` -/

private theorem lTree_leaves_one_eq_leaf : ∀ t : LTree, t.leaves = 1 → t = LTree.leaf
  | LTree.leaf, _ => rfl
  | LTree.node _ l r, h => by
      have hl := lTree_leaves_pos l
      have hr := lTree_leaves_pos r
      simp only [LTree.leaves] at h
      omega

private theorem lTree_leaves_two_eq_node : ∀ t : LTree, t.leaves = 2 →
    ∃ k : Nat, t = LTree.node k LTree.leaf LTree.leaf
  | LTree.leaf, h => by simp only [LTree.leaves] at h; omega
  | LTree.node k l r, h => by
      have hl := lTree_leaves_pos l
      have hr := lTree_leaves_pos r
      simp only [LTree.leaves] at h
      have hl1 : l.leaves = 1 := by omega
      have hr1 : r.leaves = 1 := by omega
      exact ⟨k, by rw [lTree_leaves_one_eq_leaf l hl1, lTree_leaves_one_eq_leaf r hr1]⟩

private theorem lTree_leaves_three_cases : ∀ t : LTree, t.leaves = 3 →
    (∃ k₁ k₂ : Nat, t = LTree.node k₁ LTree.leaf (LTree.node k₂ LTree.leaf LTree.leaf)) ∨
    (∃ k₁ k₂ : Nat, t = LTree.node k₁ (LTree.node k₂ LTree.leaf LTree.leaf) LTree.leaf)
  | LTree.leaf, h => by simp only [LTree.leaves] at h; omega
  | LTree.node k l r, h => by
      have hl := lTree_leaves_pos l
      have hr := lTree_leaves_pos r
      simp only [LTree.leaves] at h
      have hsplit : l.leaves = 1 ∨ l.leaves = 2 := by omega
      rcases hsplit with hl1 | hl2
      · have hr2 : r.leaves = 2 := by omega
        rcases lTree_leaves_two_eq_node r hr2 with ⟨k₂, hr'⟩
        exact Or.inl ⟨k, k₂, by rw [lTree_leaves_one_eq_leaf l hl1, hr']⟩
      · have hr1 : r.leaves = 1 := by omega
        rcases lTree_leaves_two_eq_node l hl2 with ⟨k₂, hl'⟩
        exact Or.inr ⟨k, k₂, by rw [hl', lTree_leaves_one_eq_leaf r hr1]⟩

private def p3_1 : LTree := LTree.node 2 LTree.leaf (LTree.node 1 LTree.leaf (LTree.node 0 LTree.leaf LTree.leaf))
private def p3_2 : LTree := LTree.node 2 LTree.leaf (LTree.node 1 (LTree.node 0 LTree.leaf LTree.leaf) LTree.leaf)
private def p3_3 : LTree := LTree.node 2 (LTree.node 0 LTree.leaf LTree.leaf) (LTree.node 1 LTree.leaf LTree.leaf)
private def p3_4 : LTree := LTree.node 2 (LTree.node 1 LTree.leaf LTree.leaf) (LTree.node 0 LTree.leaf LTree.leaf)
private def p3_5 : LTree := LTree.node 2 (LTree.node 1 LTree.leaf (LTree.node 0 LTree.leaf LTree.leaf)) LTree.leaf
private def p3_6 : LTree := LTree.node 2 (LTree.node 1 (LTree.node 0 LTree.leaf LTree.leaf) LTree.leaf) LTree.leaf

private theorem perm3_cases (t : PermVertex 3) :
    t.1 = p3_1 ∨ t.1 = p3_2 ∨ t.1 = p3_3 ∨ t.1 = p3_4 ∨ t.1 = p3_5 ∨ t.1 = p3_6 := by
  rcases t with ⟨t, hlv, hdec, hnd, hmem⟩
  cases t with
  | leaf => simp only [LTree.leaves] at hlv; omega
  | node k l r =>
      have hl := lTree_leaves_pos l
      have hr := lTree_leaves_pos r
      have hlv' : l.leaves + r.leaves = 4 := hlv
      have hsplit : l.leaves = 1 ∨ l.leaves = 2 ∨ l.leaves = 3 := by omega
      rcases hsplit with hl1 | hl2 | hl3
      · have hr3 : r.leaves = 3 := by omega
        have hlleaf : l = LTree.leaf := lTree_leaves_one_eq_leaf l hl1
        subst hlleaf
        rcases lTree_leaves_three_cases r hr3 with ⟨k1, k2, hr'⟩ | ⟨k1, k2, hr'⟩
        · subst hr'
          have hka : k1 < k := hdec.2.1 k1 (by simp [LTree.labels])
          have hkb : k2 < k1 := hdec.2.2.2.2.1 k2 (by simp [LTree.labels])
          have hkc : k < 3 := (hmem k).mp (by simp [LTree.labels])
          have : k = 2 ∧ k1 = 1 ∧ k2 = 0 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩
          exact Or.inl rfl
        · subst hr'
          have hka : k1 < k := hdec.2.1 k1 (by simp [LTree.labels])
          have hkb : k2 < k1 := hdec.2.2.2.1 k2 (by simp [LTree.labels])
          have hkc : k < 3 := (hmem k).mp (by simp [LTree.labels])
          have : k = 2 ∧ k1 = 1 ∧ k2 = 0 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩
          exact Or.inr (Or.inl rfl)
      · have hr2 : r.leaves = 2 := by omega
        rcases lTree_leaves_two_eq_node l hl2 with ⟨k1, hl'⟩
        rcases lTree_leaves_two_eq_node r hr2 with ⟨k2, hr'⟩
        subst hl'; subst hr'
        have hka : k1 < k := hdec.1 k1 (by simp [LTree.labels])
        have hkb : k2 < k := hdec.2.1 k2 (by simp [LTree.labels])
        have hkc : k < 3 := (hmem k).mp (by simp [LTree.labels])
        have h0 := (hmem 0).mpr (by omega)
        have h1 := (hmem 1).mpr (by omega)
        have h2 := (hmem 2).mpr (by omega)
        simp [LTree.labels] at h0 h1 h2
        have hk2 : k = 2 := by rcases h2 with h2 | h2 | h2 <;> omega
        have hsplitk : (k = 2 ∧ k1 = 0 ∧ k2 = 1) ∨ (k = 2 ∧ k1 = 1 ∧ k2 = 0) := by
          rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
          first
          | exact Or.inl ⟨by omega, by omega, by omega⟩
          | exact Or.inr ⟨by omega, by omega, by omega⟩
          | (exfalso; omega)
        rcases hsplitk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hr1 : r.leaves = 1 := by omega
        have hrleaf : r = LTree.leaf := lTree_leaves_one_eq_leaf r hr1
        subst hrleaf
        rcases lTree_leaves_three_cases l hl3 with ⟨k1, k2, hl'⟩ | ⟨k1, k2, hl'⟩
        · subst hl'
          have hka : k1 < k := hdec.1 k1 (by simp [LTree.labels])
          have hkb : k2 < k1 := hdec.2.2.1.2.1 k2 (by simp [LTree.labels])
          have hkc : k < 3 := (hmem k).mp (by simp [LTree.labels])
          have : k = 2 ∧ k1 = 1 ∧ k2 = 0 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · subst hl'
          have hka : k1 < k := hdec.1 k1 (by simp [LTree.labels])
          have hkb : k2 < k1 := hdec.2.2.1.1 k2 (by simp [LTree.labels])
          have hkc : k < 3 := (hmem k).mp (by simp [LTree.labels])
          have : k = 2 ∧ k1 = 1 ∧ k2 = 0 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem theta3_injective : Function.Injective (thetaMap 3 (by decide)) := by
  intro t₁ t₂ h
  have hraw : thetaRaw t₁.1 = thetaRaw t₂.1 := congrArg Subtype.val h
  apply Subtype.ext
  rcases perm3_cases t₁ with h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases perm3_cases t₂ with h2 | h2 | h2 | h2 | h2 | h2 <;>
  rw [h1, h2] at hraw ⊢ <;>
  first | rfl | exact False.elim (by cases hraw)

private theorem psi3_not_injective : ¬ Function.Injective (psiMap 3 (by decide)) := by
  intro hinj
  let j₁ : MultVertex 3 :=
    ⟨PaintedTree.painted (PaintedTree.unpainted BinTree.leaf)
      (PaintedTree.unpainted (BinTree.node BinTree.leaf BinTree.leaf)), rfl⟩
  let j₂ : MultVertex 3 :=
    ⟨PaintedTree.painted (PaintedTree.unpainted BinTree.leaf)
      (PaintedTree.painted (PaintedTree.unpainted BinTree.leaf)
        (PaintedTree.unpainted BinTree.leaf)), rfl⟩
  have heq : psiMap 3 (by decide) j₁ = psiMap 3 (by decide) j₂ := rfl
  have hval : j₁.1 = j₂.1 := congrArg Subtype.val (hinj heq)
  cases hval

private theorem theta4_not_injective : ¬ Function.Injective (thetaMap 4 (by decide)) := by
  intro hinj
  let t₁ : PermVertex 4 :=
    ⟨LTree.node 3 LTree.leaf
        (LTree.node 2 (LTree.node 0 LTree.leaf LTree.leaf) (LTree.node 1 LTree.leaf LTree.leaf)),
      ⟨rfl,
       ⟨(fun _ h => nomatch h),
        fun x hx => by simp [LTree.labels] at hx; omega,
        trivial,
        ⟨fun x hx => by simp [LTree.labels] at hx; omega,
         fun x hx => by simp [LTree.labels] at hx; omega,
         ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), trivial, trivial⟩,
         ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), trivial, trivial⟩⟩⟩,
       by decide,
       fun x => by simp [LTree.labels]; omega⟩⟩
  let t₂ : PermVertex 4 :=
    ⟨LTree.node 3 LTree.leaf
        (LTree.node 2 (LTree.node 1 LTree.leaf LTree.leaf) (LTree.node 0 LTree.leaf LTree.leaf)),
      ⟨rfl,
       ⟨(fun _ h => nomatch h),
        fun x hx => by simp [LTree.labels] at hx; omega,
        trivial,
        ⟨fun x hx => by simp [LTree.labels] at hx; omega,
         fun x hx => by simp [LTree.labels] at hx; omega,
         ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), trivial, trivial⟩,
         ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), trivial, trivial⟩⟩⟩,
       by decide,
       fun x => by simp [LTree.labels]; omega⟩⟩
  have heq : thetaMap 4 (by decide) t₁ = thetaMap 4 (by decide) t₂ := rfl
  have hval : t₁.1 = t₂.1 := congrArg Subtype.val (hinj heq)
  cases hval

private theorem main_proof :
    ∃ (θ : ∀ n : Nat, 1 ≤ n → PermVertex n → MultVertex n)
      (ψ : ∀ n : Nat, 1 ≤ n → MultVertex n → AssocVertex n),
      (∀ (n : Nat) (hn : 1 ≤ n) (t : PermVertex n),
        (ψ n hn (θ n hn t)).1 = t.1.forget) ∧
      (∀ (n : Nat) (hn : 1 ≤ n), Function.Surjective (θ n hn)) ∧
      (∀ (n : Nat) (hn : 1 ≤ n), Function.Surjective (ψ n hn)) ∧
      Function.Bijective (θ 3 (by decide)) ∧
      ¬ Function.Injective (ψ 3 (by decide)) ∧
      ¬ Function.Injective (θ 4 (by decide)) :=
  ⟨thetaMap, psiMap,
   fun _ hn t => psiRaw_thetaRaw t.1 (by have := t.2.1; omega),
   thetaMap_surjective,
   psiMap_surjective,
   ⟨theta3_injective, thetaMap_surjective 3 (by decide)⟩,
   psi3_not_injective,
   theta4_not_injective⟩

end OMA.P_mo_373354

theorem OMA.solution : type_of% @OMA.S_mo_373354.main :=
  OMA.P_mo_373354.main_proof
