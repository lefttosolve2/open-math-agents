import OMAStatements.S_mo_130123

namespace OMA.S_mo_130123

@[simp] theorem tail_consBit (b : Bool) (s : Stream) : tail (consBit b s) = s := rfl

@[simp] theorem consBit_head_tail (s : Stream) : consBit (s 0) (tail s) = s := by
  funext n
  cases n <;> rfl

theorem codec_treePair (T U : Shape) (h : T.numLeaves = U.numLeaves) (s : Stream) :
    codec U (treePair T U h s) = (finCongr h ((codec T s).1), (codec T s).2) := by
  simp [treePair]
  rfl

theorem codec_node_left (L R : Shape) (s : Stream) :
    codec (node L R) (consBit false s) =
      (Fin.castAdd R.numLeaves (codec L s).1, (codec L s).2) := rfl

theorem codec_node_right (L R : Shape) (s : Stream) :
    codec (node L R) (consBit true s) =
      (Fin.natAdd L.numLeaves (codec R s).1, (codec R s).2) := rfl

def rank (T : Shape) (s : Stream) : ℕ := (codec T s).1.val

@[simp] theorem rank_nil (s : Stream) : rank BinaryTree.nil s = 0 := rfl

@[simp] theorem rank_node_left (L R : Shape) (s : Stream) :
    rank (node L R) (consBit false s) = rank L s := by
  unfold rank
  rw [codec_node_left]
  rfl

@[simp] theorem rank_node_right (L R : Shape) (s : Stream) :
    rank (node L R) (consBit true s) = L.numLeaves + rank R s := by
  unfold rank
  rw [codec_node_right]
  rfl

theorem leaves_pos (T : Shape) : 0 < T.numLeaves := by
  induction T with
  | nil => simp
  | node _ _ _ ihl ihr => simp only [BinaryTree.numLeaves]; omega

theorem shape_eq_of_rank_eq (T U : Shape) (hr : ∀ s, rank T s = rank U s) : T = U := by
  induction T generalizing U with
  | nil =>
    cases U with
    | nil => rfl
    | node u L R =>
      cases u
      have h := hr (consBit true (fun _ => false))
      change rank BinaryTree.nil _ = rank (node L R) _ at h
      simp only [rank_nil, rank_node_right] at h
      have := leaves_pos L
      omega
  | node u l r ihl ihr =>
    cases u
    cases U with
    | nil =>
      have h := hr (consBit true (fun _ => false))
      change rank (node l r) _ = rank BinaryTree.nil _ at h
      simp only [rank_nil, rank_node_right] at h
      have := leaves_pos l
      omega
    | node u L R =>
      cases u
      have hleft : l = L := ihl L fun s => by
        have h := hr (consBit false s)
        change rank (node l r) _ = rank (node L R) _ at h
        simpa only [rank_node_left] using h
      subst L
      have hright : r = R := ihr R fun s => by
        have h := hr (consBit true s)
        change rank (node l r) _ = rank (node l R) _ at h
        simp only [rank_node_right] at h
        omega
      simp [hright]

theorem treePair_output_injective (R T U : Shape) (hT : R.numLeaves = T.numLeaves)
    (hU : R.numLeaves = U.numLeaves) (hp : treePair R T hT = treePair R U hU) : T = U := by
  apply shape_eq_of_rank_eq
  intro s
  obtain ⟨t, ht⟩ := (treePair R T hT).surjective s
  subst s
  unfold rank
  conv_rhs => rw [hp]
  rw [codec_treePair, codec_treePair]
  rfl

theorem treePair_trans (T U W : Shape) (h : T.numLeaves = U.numLeaves)
    (k : U.numLeaves = W.numLeaves) :
    (treePair T U h).trans (treePair U W k) = treePair T W (h.trans k) := by
  ext s : 1
  apply (codec W).injective
  simp [codec_treePair]

theorem treePair_refl (T : Shape) : treePair T T rfl = Equiv.refl Stream := by
  ext s : 1
  apply (codec T).injective
  simp [codec_treePair]

theorem rootAssociator_00 (s : Stream) :
    rootAssociator (consBit false (consBit false s)) = consBit false s := by
  apply (codec (node .nil (node .nil .nil))).injective
  rw [rootAssociator, codec_treePair]
  simp only [codec_node_left]
  exact Prod.ext (Fin.ext rfl) rfl

theorem rootAssociator_01 (s : Stream) :
    rootAssociator (consBit false (consBit true s)) = consBit true (consBit false s) := by
  apply (codec (node .nil (node .nil .nil))).injective
  rw [rootAssociator, codec_treePair]
  simp only [codec_node_left, codec_node_right]
  exact Prod.ext (Fin.ext rfl) rfl

theorem rootAssociator_1 (s : Stream) :
    rootAssociator (consBit true s) = consBit true (consBit true s) := by
  apply (codec (node .nil (node .nil .nil))).injective
  rw [rootAssociator, codec_treePair]
  simp only [codec_node_right]
  exact Prod.ext (Fin.ext rfl) rfl

theorem stream_cases (s : Stream) :
    (∃ t, s = consBit false (consBit false t)) ∨
    (∃ t, s = consBit false (consBit true t)) ∨ (∃ t, s = consBit true t) := by
  cases h : s 0
  · have hs : s = consBit false (tail s) := by simpa [h] using (consBit_head_tail s).symm
    cases ht : tail s 0
    · left
      refine ⟨tail (tail s), hs.trans ?_⟩
      congr 1
      simpa [ht] using (consBit_head_tail (tail s)).symm
    · right; left
      refine ⟨tail (tail s), hs.trans ?_⟩
      congr 1
      simpa [ht] using (consBit_head_tail (tail s)).symm
  · right; right
    exact ⟨tail s, by simpa [h] using (consBit_head_tail s).symm⟩

theorem treePair_rotate_root (L M R : Shape)
    (h : (node (node L M) R).numLeaves = (node L (node M R)).numLeaves) :
    treePair (node (node L M) R) (node L (node M R)) h = rootAssociator := by
  ext s : 1
  apply (codec (node L (node M R))).injective
  rcases stream_cases s with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [rootAssociator_00, codec_treePair]
    simp only [codec_node_left]
    exact Prod.ext (Fin.ext rfl) rfl
  · rw [rootAssociator_01, codec_treePair]
    simp only [codec_node_left, codec_node_right]
    exact Prod.ext (Fin.ext rfl) rfl
  · rw [rootAssociator_1, codec_treePair]
    simp only [codec_node_right]
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change (L.numLeaves + M.numLeaves) + rank R t = L.numLeaves + (M.numLeaves + rank R t)
    exact Nat.add_assoc _ _ _

@[simp] theorem focus_apply (b c : Bool) (g : Equiv.Perm Stream) (s : Stream) :
    focus b g (consBit c s) = consBit c (if b = c then g s else s) := by
  cases b <;> cases c <;> rfl

theorem treePair_under_left (L L' R : Shape) (hL : L.numLeaves = L'.numLeaves)
    (h : (node L R).numLeaves = (node L' R).numLeaves) :
    treePair (node L R) (node L' R) h = focus false (treePair L L' hL) := by
  ext s : 1
  rw [← consBit_head_tail s]
  apply (codec (node L' R)).injective
  cases s 0
  · simp only [focus_apply, if_true, codec_treePair, codec_node_left]
    exact Prod.ext (Fin.ext rfl) rfl
  · simp only [focus_apply, Bool.false_eq_true, if_false, codec_treePair, codec_node_right]
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change L.numLeaves + rank R (tail s) = L'.numLeaves + rank R (tail s)
    rw [hL]

theorem treePair_under_right (L R R' : Shape) (hR : R.numLeaves = R'.numLeaves)
    (h : (node L R).numLeaves = (node L R').numLeaves) :
    treePair (node L R) (node L R') h = focus true (treePair R R' hR) := by
  ext s : 1
  rw [← consBit_head_tail s]
  apply (codec (node L R')).injective
  cases s 0
  · simp only [focus_apply, Bool.true_eq_false, if_false, codec_treePair, codec_node_left]
    exact Prod.ext (Fin.ext rfl) rfl
  · simp only [focus_apply, if_true, codec_treePair, codec_node_right]
    exact Prod.ext (Fin.ext rfl) rfl

theorem RightRotation.leaves_eq {p : List Bool} {T U : Shape}
    (h : RightRotation p T U) : T.numLeaves = U.numLeaves := by
  induction h with
  | top L M R => simp [Nat.add_assoc]
  | left R _ ih => simp [ih]
  | right L _ ih => simp [ih]

theorem RightRotation.treePair_eq {p : List Bool} {T U : Shape}
    (h : RightRotation p T U) : treePair T U h.leaves_eq = atAddress p := by
  induction h with
  | top L M R => exact treePair_rotate_root L M R _
  | left R h ih => rw [treePair_under_left _ _ _ h.leaves_eq, ih]; rfl
  | right L h ih => rw [treePair_under_right _ _ _ h.leaves_eq, ih]; rfl

@[simp] theorem tail_zeros : tail allZeros = allZeros := rfl

@[simp] theorem consBit_false_zeros : consBit false allZeros = allZeros := by
  funext n
  cases n <;> rfl

theorem codec_zeros (T : Shape) : (codec T allZeros).1.val = 0 ∧ (codec T allZeros).2 = allZeros := by
  induction T with
  | nil => exact ⟨rfl, rfl⟩
  | node u l r ih _ =>
    cases u
    change (codec (node l r) allZeros).1.val = 0 ∧ (codec (node l r) allZeros).2 = allZeros
    rw [← consBit_false_zeros, codec_node_left, consBit_false_zeros]
    exact ih

@[simp] theorem codec_keyPoint (T : Shape) (j : Fin T.numLeaves) :
    codec T (keyPoint T j) = (j, allZeros) := (codec T).apply_symm_apply _

theorem keyPoint_treePair (T U : Shape) (h : T.numLeaves = U.numLeaves)
    (j : Fin T.numLeaves) : treePair T U h (keyPoint T j) = keyPoint U (finCongr h j) := by
  apply (codec U).injective
  rw [codec_treePair, codec_keyPoint, codec_keyPoint]

theorem keyPoint_eq_zeros_iff (T : Shape) (j : Fin T.numLeaves) :
    keyPoint T j = allZeros ↔ j.val = 0 := by
  constructor
  · intro h
    have he := congrArg (rank T) h
    simpa [rank, codec_keyPoint, (codec_zeros T).1] using he
  · intro h
    apply (codec T).injective
    rw [codec_keyPoint]
    exact Prod.ext (Fin.ext (h.trans (codec_zeros T).1.symm)) (codec_zeros T).2.symm

theorem boundary_last_one (p : List Bool) : boundary p p.length = true := by
  induction p with
  | nil => rfl
  | cons b p ih => exact ih

theorem boundary_ne_zeros (p : List Bool) : boundary p ≠ allZeros := by
  intro h
  have hx := boundary_last_one p
  rw [h] at hx
  contradiction

theorem boundary_injective : Function.Injective boundary := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons c b =>
      have hc := congrFun h 0
      change true = c at hc
      subst c
      have hz := congrArg tail h
      exact False.elim (boundary_ne_zeros b hz.symm)
  | cons a p ih =>
    intro b h
    cases b with
    | nil =>
      have hc := congrFun h 0
      change a = true at hc
      subst a
      exact False.elim (boundary_ne_zeros p (congrArg tail h))
    | cons b q =>
      have hb := congrFun h 0
      change a = b at hb
      subst b
      exact congrArg (List.cons a) (ih (congrArg tail h))

theorem internalBoundary_iff (T : Shape) (s : Stream) :
    ((codec T s).2 = allZeros ∧ s ≠ allZeros) ↔ ∃ p ∈ internalAddresses T, boundary p = s := by
  induction T generalizing s with
  | nil =>
    change (s = allZeros ∧ s ≠ allZeros) ↔ _
    simp [internalAddresses]
  | node u l r ihl ihr =>
    cases u
    have hdec := consBit_head_tail s
    cases hs : s 0
    · have he : s = consBit false (tail s) := by simpa [hs] using hdec.symm
      generalize hx : tail s = t at he
      subst s
      change ((codec (node l r) (consBit false t)).2 = allZeros ∧ consBit false t ≠ allZeros) ↔ _
      rw [codec_node_left]
      have hzeros : consBit false t = allZeros ↔ t = allZeros := by
        constructor
        · intro h
          simpa only [tail_consBit, tail_zeros] using congrArg tail h
        · rintro rfl
          exact consBit_false_zeros
      simp only [hzeros, Ne, ihl]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨false :: p, Or.inr (Or.inl ⟨p, hp, rfl⟩), rfl⟩
      · rintro ⟨p, hp, h⟩
        change p = [] ∨ p ∈ (List.cons false) '' internalAddresses l ∨
          p ∈ (List.cons true) '' internalAddresses r at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · have := congrFun h 0
          contradiction
        · exact ⟨q, hq, congrArg tail h⟩
        · have := congrFun h 0
          contradiction
    · have he : s = consBit true (tail s) := by simpa [hs] using hdec.symm
      generalize hx : tail s = t at he
      subst s
      change ((codec (node l r) (consBit true t)).2 = allZeros ∧ consBit true t ≠ allZeros) ↔ _
      rw [codec_node_right]
      have hn : consBit true t ≠ allZeros := by
        intro h
        have := congrFun h 0
        contradiction
      constructor
      · rintro ⟨hc, _⟩
        by_cases he : t = allZeros
        · exact ⟨[], Or.inl rfl, by simp [boundary, he]⟩
        · obtain ⟨p, hp, h⟩ := (ihr t).1 ⟨hc, he⟩
          exact ⟨true :: p, Or.inr (Or.inr ⟨p, hp, rfl⟩), by simp [boundary, h]⟩
      · rintro ⟨p, hp, h⟩
        refine ⟨?_, hn⟩
        change p = [] ∨ p ∈ (List.cons false) '' internalAddresses l ∨
          p ∈ (List.cons true) '' internalAddresses r at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · have he : allZeros = t := congrArg tail h
          rw [← he]
          exact (codec_zeros r).2
        · have := congrFun h 0
          contradiction
        · exact ((ihr t).2 ⟨q, hq, congrArg tail h⟩).1

theorem each_key_has_unique_internal_address (T : Shape) (j : Fin T.numLeaves) (hj : j.val ≠ 0) :
    ∃! p, p ∈ internalAddresses T ∧ boundary p = keyPoint T j := by
  obtain ⟨p, hp, he⟩ := (internalBoundary_iff T (keyPoint T j)).1
    ⟨by simp, (keyPoint_eq_zeros_iff T j).not.2 hj⟩
  exact ⟨p, ⟨hp, he⟩, fun q h => boundary_injective (h.2.trans he.symm)⟩

def RotationStep (T U : Shape) : Prop := ∃ p, RightRotation p T U

abbrev RotationPath := Relation.ReflTransGen RotationStep

def rightComb : ℕ → Shape
  | 0 => .nil
  | n + 1 => node .nil (rightComb n)

theorem RightRotation.nodes_eq {p : List Bool} {T U : Shape}
    (h : RightRotation p T U) : T.numNodes = U.numNodes := by
  induction h with
  | top L M R => simp only [BinaryTree.numNodes]; omega
  | left R _ ih => simp [ih]
  | right L _ ih => simp [ih]

theorem RotationPath.nodes_eq {T U : Shape} (h : RotationPath T U) : T.numNodes = U.numNodes := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨_, hrot⟩ := hs
    exact ih.trans hrot.nodes_eq

theorem RotationPath.leaves_eq {T U : Shape} (h : RotationPath T U) : T.numLeaves = U.numLeaves := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨_, hrot⟩ := hs
    exact ih.trans hrot.leaves_eq

theorem RotationPath.right (L : Shape) {T U : Shape} (h : RotationPath T U) :
    RotationPath (node L T) (node L U) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨p, hrot⟩ := hs
    exact ih.tail ⟨true :: p, .right L hrot⟩

theorem rootReduceLeft (L R : Shape) : ∃ W, RotationPath (node L R) (node .nil W) := by
  induction L generalizing R with
  | nil => exact ⟨R, .refl⟩
  | node u A B ih _ =>
    cases u
    obtain ⟨W, hW⟩ := ih (node B R)
    exact ⟨W, hW.head ⟨[], .top A B R⟩⟩

theorem rotate_to_comb (T : Shape) : RotationPath T (rightComb T.numNodes) := by
  suffices ∀ n, ∀ U : Shape, U.numNodes = n → RotationPath U (rightComb n) from
    this T.numNodes T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hn
    cases T with
    | nil =>
      subst n
      exact .refl
    | node u l r =>
      cases u
      obtain ⟨W, hW⟩ := rootReduceLeft l r
      have hN := hW.nodes_eq
      have heq : n = W.numNodes + 1 := by rw [← hn, hN]; simp
      have hlt : W.numNodes < n := by omega
      refine hW.trans ?_
      rw [heq, rightComb]
      exact (ih W.numNodes hlt W rfl).right .nil

theorem address_generator_mem (p : List Bool) : atAddress p ∈ thompsonF :=
  Subgroup.subset_closure ⟨p, rfl⟩

theorem treePair_inverse (T U : Shape) (h : T.numLeaves = U.numLeaves) :
    (treePair T U h).symm = treePair U T h.symm := by
  ext s : 1
  obtain ⟨t, rfl⟩ := (treePair T U h).surjective s
  rw [Equiv.symm_apply_apply]
  have he := DFunLike.congr_fun (treePair_trans T U T h h.symm) t
  simpa only [Equiv.trans_apply, treePair_refl, Equiv.refl_apply] using he.symm

theorem RotationPath.treePair_mem {T U : Shape} (h : RotationPath T U) :
    treePair T U h.leaves_eq ∈ thompsonF := by
  induction h with
  | refl =>
    change treePair _ _ rfl ∈ thompsonF
    rw [treePair_refl]
    exact thompsonF.one_mem
  | tail hp hs ih =>
    obtain ⟨p, hrot⟩ := hs
    rw [← treePair_trans _ _ _ (RotationPath.leaves_eq hp) hrot.leaves_eq]
    change (treePair _ _ hrot.leaves_eq) * (treePair _ _ (RotationPath.leaves_eq hp)) ∈ thompsonF
    rw [hrot.treePair_eq]
    exact thompsonF.mul_mem (address_generator_mem p) ih

theorem numLeaves_eq_numNodes_add_one (T : Shape) : T.numLeaves = T.numNodes + 1 := by
  induction T with
  | nil => rfl
  | node _ _ _ ihl ihr => simp only [BinaryTree.numLeaves, BinaryTree.numNodes]; omega

theorem treePair_mem_thompsonF (T U : Shape) (h : T.numLeaves = U.numLeaves) :
    treePair T U h ∈ thompsonF := by
  have hN : T.numNodes = U.numNodes := by
    rw [numLeaves_eq_numNodes_add_one, numLeaves_eq_numNodes_add_one] at h
    omega
  let R := rightComb T.numNodes
  have ht : RotationPath T R := rotate_to_comb T
  have hu : RotationPath U R := by simpa [R, hN] using rotate_to_comb U
  rw [← treePair_trans T R U (RotationPath.leaves_eq ht) (RotationPath.leaves_eq hu).symm,
    ← treePair_inverse U R (RotationPath.leaves_eq hu)]
  exact thompsonF.mul_mem (thompsonF.inv_mem hu.treePair_mem) ht.treePair_mem

theorem shapeElement_injective (R : Shape) : Function.Injective (shapeElement R) := by
  intro T U h
  apply Subtype.ext
  exact treePair_output_injective R T.val U.val T.property U.property h

def shapeIntoGroup (R : Shape) (T : FixedShape R) : GroupShape R :=
  ⟨⟨shapeElement R T, treePair_mem_thompsonF R T.val T.property⟩, ⟨T, rfl⟩⟩

noncomputable def shapeEquiv (R : Shape) : FixedShape R ≃ GroupShape R :=
  Equiv.ofBijective (shapeIntoGroup R) ⟨fun T U e =>
    shapeElement_injective R (congrArg (fun f : GroupShape R => f.val.val) e), by
      intro f
      obtain ⟨T, hT⟩ := f.property
      exact ⟨T, Subtype.ext (Subtype.ext hT)⟩⟩

theorem groupAddress_iff_treeAddress (R : Shape) (T : FixedShape R) (j : Key R) (a : List Bool) :
    groupAddress R (shapeEquiv R T) j a ↔ treeAddress R T j a := by
  unfold groupAddress treeAddress
  change boundary a = treePair R T.val T.property (keyPoint R j.val) ↔ _
  rw [keyPoint_treePair]
  constructor
  · intro h
    have hj : (finCongr T.property j.val).val ≠ 0 := j.property
    obtain ⟨p, hp, _⟩ := each_key_has_unique_internal_address T.val _ hj
    have hpa := boundary_injective (hp.2.trans h.symm)
    exact ⟨hpa ▸ hp.1, h⟩
  · exact And.right

theorem groupNode_iff_treeNode (R : Shape) (T : FixedShape R) (a : List Bool) :
    (∃ j : Key R, groupAddress R (shapeEquiv R T) j a) ↔ a ∈ internalAddresses T.val := by
  simp only [groupAddress_iff_treeAddress]
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · intro ha
    have hz := (internalBoundary_iff T.val (boundary a)).2 ⟨a, ha, rfl⟩
    let i := (codec T.val (boundary a)).1
    have hpt : keyPoint T.val i = boundary a := by
      apply (codec T.val).injective
      rw [codec_keyPoint]
      exact Prod.ext rfl hz.1.symm
    have hne : i.val ≠ 0 := by
      intro h
      exact hz.2 (hpt ▸ (keyPoint_eq_zeros_iff T.val i).2 h)
    let j : Key R := ⟨(finCongr T.property).symm i, hne⟩
    refine ⟨j, ha, ?_⟩
    change boundary a = keyPoint T.val (finCongr T.property ((finCongr T.property).symm i))
    simpa only [Equiv.apply_symm_apply] using hpt.symm

theorem rightRotation_exists (T : Shape) (a : List Bool)
    (ha : a ∈ internalAddresses T) (hb : a ++ [false] ∈ internalAddresses T) :
    ∃ U, RightRotation a T U := by
  induction a generalizing T with
  | nil =>
    cases T with
    | nil => simp [internalAddresses] at ha
    | node u l r =>
      cases u
      cases l with
      | nil => simp [internalAddresses] at hb
      | node u l m =>
        cases u
        exact ⟨node l (node m r), .top l m r⟩
  | cons b a ih =>
    cases T with
    | nil => simp [internalAddresses] at ha
    | node u l r =>
      cases u
      cases b
      · have ha' : a ∈ internalAddresses l := by simpa [internalAddresses] using ha
        have hb' : a ++ [false] ∈ internalAddresses l := by simpa [internalAddresses] using hb
        obtain ⟨U, hU⟩ := ih l ha' hb'
        exact ⟨node U r, .left r hU⟩
      · have ha' : a ∈ internalAddresses r := by simpa [internalAddresses] using ha
        have hb' : a ++ [false] ∈ internalAddresses r := by simpa [internalAddresses] using hb
        obtain ⟨U, hU⟩ := ih r ha' hb'
        exact ⟨node l U, .right l hU⟩

theorem leftRotation_exists (T : Shape) (a : List Bool)
    (ha : a ∈ internalAddresses T) (hb : a ++ [true] ∈ internalAddresses T) :
    ∃ U, RightRotation a U T := by
  induction a generalizing T with
  | nil =>
    cases T with
    | nil => simp [internalAddresses] at ha
    | node u l r =>
      cases u
      cases r with
      | nil => simp [internalAddresses] at hb
      | node u m r =>
        cases u
        exact ⟨node (node l m) r, .top l m r⟩
  | cons b a ih =>
    cases T with
    | nil => simp [internalAddresses] at ha
    | node u l r =>
      cases u
      cases b
      · have ha' : a ∈ internalAddresses l := by simpa [internalAddresses] using ha
        have hb' : a ++ [true] ∈ internalAddresses l := by simpa [internalAddresses] using hb
        obtain ⟨U, hU⟩ := ih l ha' hb'
        exact ⟨node U r, .left r hU⟩
      · have ha' : a ∈ internalAddresses r := by simpa [internalAddresses] using ha
        have hb' : a ++ [true] ∈ internalAddresses r := by simpa [internalAddresses] using hb
        obtain ⟨U, hU⟩ := ih r ha' hb'
        exact ⟨node l U, .right l hU⟩

theorem RightRotation.old_addresses {T U : Shape} {a : List Bool} (h : RightRotation a T U) :
    a ∈ internalAddresses T ∧ a ++ [false] ∈ internalAddresses T := by
  induction h with
  | top L M R => simp [internalAddresses]
  | left R h ih => simpa [internalAddresses] using ih
  | right L h ih => simpa [internalAddresses] using ih

theorem RightRotation.new_addresses {T U : Shape} {a : List Bool} (h : RightRotation a T U) :
    a ∈ internalAddresses U ∧ a ++ [true] ∈ internalAddresses U := by
  induction h with
  | top L M R => simp [internalAddresses]
  | left R h ih => simpa [internalAddresses] using ih
  | right L h ih => simpa [internalAddresses] using ih

theorem groupHasNode_iff (R : Shape) (T : FixedShape R) (a : List Bool) :
    groupHasNode R (shapeEquiv R T) a ↔ a ∈ internalAddresses T.val :=
  groupNode_iff_treeNode R T a

theorem rightRotation_action {R : Shape} {T U : FixedShape R} {a : List Bool}
    (h : RightRotation a T.val U.val) :
    (shapeEquiv R U).val.val = ((shapeEquiv R T).val.val).trans (atAddress a) := by
  change treePair R U.val U.property = (treePair R T.val T.property).trans (atAddress a)
  rw [← h.treePair_eq, treePair_trans]

theorem groupRightRotation_iff (R : Shape) (a : List Bool) (T U : FixedShape R) :
    groupRightRotation R a (shapeEquiv R T) (shapeEquiv R U) ↔ RightRotation a T.val U.val := by
  unfold groupRightRotation
  rw [groupHasNode_iff, groupHasNode_iff]
  constructor
  · rintro ⟨ha, hb, he⟩
    obtain ⟨U', hU'⟩ := rightRotation_exists T.val a ha hb
    let W : FixedShape R := ⟨U', T.property.trans hU'.leaves_eq⟩
    have hw := @rightRotation_action R T W a hU'
    have hfixed : W = U := (shapeEquiv R).injective (Subtype.ext (Subtype.ext (hw.trans he.symm)))
    have hval : U' = U.val := congrArg Subtype.val hfixed
    exact hval ▸ hU'
  · intro h
    exact ⟨h.old_addresses.1, h.old_addresses.2, rightRotation_action h⟩

theorem leftRotation_action {R : Shape} {T U : FixedShape R} {a : List Bool}
    (h : RightRotation a U.val T.val) :
    (shapeEquiv R U).val.val = ((shapeEquiv R T).val.val).trans (atAddress a).symm := by
  have he := congrArg (fun f : Equiv.Perm Stream => f.trans (atAddress a).symm) (rightRotation_action h)
  simpa only [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] using he.symm

theorem groupLeftRotation_iff (R : Shape) (a : List Bool) (T U : FixedShape R) :
    groupLeftRotation R a (shapeEquiv R T) (shapeEquiv R U) ↔ RightRotation a U.val T.val := by
  unfold groupLeftRotation
  rw [groupHasNode_iff, groupHasNode_iff]
  constructor
  · rintro ⟨ha, hb, he⟩
    obtain ⟨U', hU'⟩ := leftRotation_exists T.val a ha hb
    let W : FixedShape R := ⟨U', T.property.trans hU'.leaves_eq.symm⟩
    have hw := @leftRotation_action R T W a hU'
    have hfixed : W = U := (shapeEquiv R).injective (Subtype.ext (Subtype.ext (hw.trans he.symm)))
    have hval : U' = U.val := congrArg Subtype.val hfixed
    exact hval ▸ hU'
  · intro h
    exact ⟨h.new_addresses.1, h.new_addresses.2, leftRotation_action h⟩

theorem machine_rotate_iff (R : Shape) (T U : FixedShape R) (a : List Bool) (b : Bool) :
    (thompsonMachine R).rotate (shapeEquiv R T) (shapeEquiv R U) a b ↔
    (treeMachine R).rotate T U a b := by
  cases b
  · exact groupRightRotation_iff R a T U
  · exact groupLeftRotation_iff R a T U

noncomputable def cursorEquiv (R : Shape) :
    (FixedShape R × Key R) ≃ (GroupShape R × Key R) :=
  Equiv.prodCongr (shapeEquiv R) (Equiv.refl _)

theorem chargedStep_iff (R : Shape) (x y : FixedShape R × Key R) :
    chargedStep (thompsonMachine R) (cursorEquiv R x) (cursorEquiv R y) ↔
    chargedStep (treeMachine R) x y := by
  constructor
  · rintro (⟨e, p, q, hp, hq, hnear⟩ | ⟨e, p, b, hp, hrot⟩)
    · exact Or.inl ⟨(shapeEquiv R).injective e, p, q,
        (groupAddress_iff_treeAddress R x.1 x.2 p).1 hp,
        (groupAddress_iff_treeAddress R y.1 y.2 q).1 hq, hnear⟩
    · refine Or.inr ⟨e, p, b, ?_, (machine_rotate_iff R x.1 y.1 p b).1 hrot⟩
      rcases hp with hp | hp
      · exact Or.inl ((groupAddress_iff_treeAddress R x.1 x.2 _).1 hp)
      · exact Or.inr ((groupAddress_iff_treeAddress R x.1 x.2 _).1 hp)
  · rintro (⟨e, p, q, hp, hq, hnear⟩ | ⟨e, p, b, hp, hrot⟩)
    · exact Or.inl ⟨congrArg (shapeEquiv R) e, p, q,
        (groupAddress_iff_treeAddress R x.1 x.2 p).2 hp,
        (groupAddress_iff_treeAddress R y.1 y.2 q).2 hq, hnear⟩
    · refine Or.inr ⟨e, p, b, ?_, (machine_rotate_iff R x.1 y.1 p b).2 hrot⟩
      rcases hp with hp | hp
      · exact Or.inl ((groupAddress_iff_treeAddress R x.1 x.2 _).2 hp)
      · exact Or.inr ((groupAddress_iff_treeAddress R x.1 x.2 _).2 hp)

theorem execution_iff (R : Shape) (n : ℕ) (x y : FixedShape R × Key R) :
    Execution (thompsonMachine R) n (cursorEquiv R x) (cursorEquiv R y) ↔
    Execution (treeMachine R) n x y := by
  induction n generalizing x y with
  | zero => exact (cursorEquiv R).injective.eq_iff
  | succ n ih =>
    constructor
    · rintro ⟨m, hstep, hrun⟩
      obtain ⟨m', rfl⟩ := (cursorEquiv R).surjective m
      exact ⟨m', (chargedStep_iff R x m').1 hstep, (ih m' y).1 hrun⟩
    · rintro ⟨m, hstep, hrun⟩
      exact ⟨cursorEquiv R m, (chargedStep_iff R x m).2 hstep, (ih m y).2 hrun⟩

theorem serves_iff (R : Shape) (requests : List (Key R)) (T U : FixedShape R) (n : ℕ) :
    Serves (thompsonMachine R) requests (shapeEquiv R T) (shapeEquiv R U) n ↔
    Serves (treeMachine R) requests T U n := by
  induction requests generalizing T U n with
  | nil =>
    exact and_congr ((shapeEquiv R).injective.eq_iff) Iff.rfl
  | cons j js ih =>
    constructor
    · rintro ⟨k, W, n', m, hroot, hwork, hrest, hn⟩
      obtain ⟨W', rfl⟩ := (shapeEquiv R).surjective W
      exact ⟨k, W', n', m, (groupAddress_iff_treeAddress R T k []).1 hroot,
        (execution_iff R n' (T, k) (W', j)).1 hwork, (ih W' U m).1 hrest, hn⟩
    · rintro ⟨k, W, n', m, hroot, hwork, hrest, hn⟩
      exact ⟨k, shapeEquiv R W, n', m, (groupAddress_iff_treeAddress R T k []).2 hroot,
        (execution_iff R n' (T, k) (W, j)).2 hwork, (ih W U m).2 hrest, hn⟩

theorem splayDouble_iff (R : Shape) (j : Key R) (T U : FixedShape R) :
    splayDouble (thompsonMachine R) j (shapeEquiv R T) (shapeEquiv R U) ↔
    splayDouble (treeMachine R) j T U := by
  constructor
  · rintro ⟨p, a, b, W, haddr, h₁, h₂⟩
    obtain ⟨W', rfl⟩ := (shapeEquiv R).surjective W
    refine ⟨p, a, b, W', (groupAddress_iff_treeAddress R T j _).1 haddr, ?_,
      (machine_rotate_iff R W' U p a).1 h₂⟩
    by_cases h : a = b
    · rw [if_pos h] at h₁ ⊢
      exact (machine_rotate_iff R T W' p a).1 h₁
    · rw [if_neg h] at h₁ ⊢
      exact (machine_rotate_iff R T W' (p ++ [a]) b).1 h₁
  · rintro ⟨p, a, b, W, haddr, h₁, h₂⟩
    refine ⟨p, a, b, shapeEquiv R W, (groupAddress_iff_treeAddress R T j _).2 haddr, ?_,
      (machine_rotate_iff R W U p a).2 h₂⟩
    by_cases h : a = b
    · rw [if_pos h] at h₁ ⊢
      exact (machine_rotate_iff R T W p a).2 h₁
    · rw [if_neg h] at h₁ ⊢
      exact (machine_rotate_iff R T W (p ++ [a]) b).2 h₁

theorem splayAccess_to_group {R : Shape} {j : Key R} {T U : FixedShape R} {n : ℕ}
    (h : SplayAccess (treeMachine R) j T U n) :
    SplayAccess (thompsonMachine R) j (shapeEquiv R T) (shapeEquiv R U) n := by
  refine @SplayAccess.rec R (treeMachine R) j
    (fun T U n _ => SplayAccess (thompsonMachine R) j (shapeEquiv R T) (shapeEquiv R U) n)
    ?_ ?_ ?_ T U n h
  · intro x hx
    exact .atRoot ((groupAddress_iff_treeAddress R x j []).2 hx)
  · intro x y b hx hy
    exact .zig ((groupAddress_iff_treeAddress R x j [b]).2 hx) ((machine_rotate_iff R x y [] b).2 hy)
  · intro x y z n h₁ h₂ ih
    exact .double ((splayDouble_iff R j x y).2 h₁) ih

theorem splayAccess_to_tree {R : Shape} {j : Key R} {T U : GroupShape R} {n : ℕ}
    (h : SplayAccess (thompsonMachine R) j T U n) :
    SplayAccess (treeMachine R) j ((shapeEquiv R).symm T) ((shapeEquiv R).symm U) n := by
  have haddr (x : GroupShape R) (p : List Bool) :
      groupAddress R x j p → treeAddress R ((shapeEquiv R).symm x) j p := by
    intro hx
    apply (groupAddress_iff_treeAddress R _ j p).1
    simpa only [Equiv.apply_symm_apply] using hx
  have hrot (x y : GroupShape R) (p : List Bool) (b : Bool) :
      (thompsonMachine R).rotate x y p b →
        (treeMachine R).rotate ((shapeEquiv R).symm x) ((shapeEquiv R).symm y) p b := by
    intro hx
    apply (machine_rotate_iff R _ _ p b).1
    simpa only [Equiv.apply_symm_apply] using hx
  have hdbl (x y : GroupShape R) : splayDouble (thompsonMachine R) j x y →
      splayDouble (treeMachine R) j ((shapeEquiv R).symm x) ((shapeEquiv R).symm y) := by
    intro hx
    apply (splayDouble_iff R j _ _).1
    simpa only [Equiv.apply_symm_apply] using hx
  refine @SplayAccess.rec R (thompsonMachine R) j
    (fun T U n _ => SplayAccess (treeMachine R) j ((shapeEquiv R).symm T) ((shapeEquiv R).symm U) n)
    ?_ ?_ ?_ T U n h
  · intro x hx
    exact .atRoot (haddr x [] hx)
  · intro x y b hx hy
    exact .zig (haddr x [b] hx) (hrot x y [] b hy)
  · intro x y z n hx hy ih
    exact .double (hdbl x y hx) ih

theorem splayAccess_iff (R : Shape) (j : Key R) (T U : FixedShape R) (n : ℕ) :
    SplayAccess (thompsonMachine R) j (shapeEquiv R T) (shapeEquiv R U) n ↔
    SplayAccess (treeMachine R) j T U n := by
  refine ⟨?_, splayAccess_to_group⟩
  intro h
  simpa only [Equiv.symm_apply_apply] using splayAccess_to_tree h

theorem splayRun_iff (R : Shape) (requests : List (Key R)) (T U : FixedShape R) (n : ℕ) :
    SplayRun (thompsonMachine R) requests (shapeEquiv R T) (shapeEquiv R U) n ↔
    SplayRun (treeMachine R) requests T U n := by
  induction requests generalizing T U n with
  | nil => exact and_congr ((shapeEquiv R).injective.eq_iff) Iff.rfl
  | cons j js ih =>
    constructor
    · rintro ⟨W, n', m, hs, hrest, hn⟩
      obtain ⟨W', rfl⟩ := (shapeEquiv R).surjective W
      exact ⟨W', n', m, (splayAccess_iff R j T W' n').1 hs, (ih W' U m).1 hrest, hn⟩
    · rintro ⟨W, n', m, hs, hrest, hn⟩
      exact ⟨shapeEquiv R W, n', m, (splayAccess_iff R j T W n').2 hs, (ih W U m).2 hrest, hn⟩

theorem dynamicOptimality_iff (R : Shape) (a b : ℕ) :
    DynamicOptimality (treeMachine R) a b ↔ DynamicOptimality (thompsonMachine R) a b := by
  constructor
  · intro H xs T U V m n h₁ h₂
    obtain ⟨T', rfl⟩ := (shapeEquiv R).surjective T
    obtain ⟨U', rfl⟩ := (shapeEquiv R).surjective U
    obtain ⟨V', rfl⟩ := (shapeEquiv R).surjective V
    exact H xs T' U' V' m n ((splayRun_iff R xs T' U' m).1 h₁) ((serves_iff R xs T' V' n).1 h₂)
  · intro H xs T U V m n h₁ h₂
    exact H xs (shapeEquiv R T) (shapeEquiv R U) (shapeEquiv R V) m n
      ((splayRun_iff R xs T U m).2 h₁) ((serves_iff R xs T V n).2 h₂)

theorem internalAddresses_prefix (T : Shape) (p q : List Bool)
    (h : p ++ q ∈ internalAddresses T) : p ∈ internalAddresses T := by
  induction p generalizing T with
  | nil =>
    cases T with
    | nil => simp [internalAddresses] at h
    | node _ _ _ => simp [internalAddresses]
  | cons b p ih =>
    cases T with
    | nil => simp [internalAddresses] at h
    | node u L R =>
      cases b
      · have h' : p ++ q ∈ internalAddresses L := by simpa [internalAddresses] using h
        simpa [internalAddresses] using ih L h'
      · have h' : p ++ q ∈ internalAddresses R := by simpa [internalAddresses] using h
        simpa [internalAddresses] using ih R h'

theorem atAddress_promotes_left (p : List Bool) :
    atAddress p (boundary (p ++ [false])) = boundary p := by
  induction p with
  | nil => simp [atAddress, boundary, rootAssociator_01]
  | cons b p ih => simp [atAddress, boundary, ih]

theorem atAddress_demotes_right (p : List Bool) :
    atAddress p (boundary p) = boundary (p ++ [true]) := by
  induction p with
  | nil => simp [atAddress, boundary, rootAssociator_1]
  | cons b p ih => simp [atAddress, boundary, ih]

theorem atAddress_promotes_left_left (p : List Bool) :
    atAddress p (boundary (p ++ [false, false])) = boundary (p ++ [false]) := by
  induction p with
  | nil => simp [atAddress, boundary, rootAssociator_00]
  | cons b p ih => simp [atAddress, boundary, ih]

theorem atAddress_demotes_right_right (p : List Bool) :
    atAddress p (boundary (p ++ [true])) = boundary (p ++ [true, true]) := by
  induction p with
  | nil => simp [atAddress, boundary, rootAssociator_1]
  | cons b p ih => simp [atAddress, boundary, ih]

theorem rotation_moves_address (R : Shape) (T U : FixedShape R) (j : Key R)
    (p q a : List Bool) (b : Bool) (hp : treeAddress R T j p)
    (hrot : (treeMachine R).rotate T U a b)
    (hq : (if b then (atAddress a).symm else atAddress a) (boundary p) = boundary q) :
    treeAddress R U j q := by
  apply (groupAddress_iff_treeAddress R U j q).1
  have hf := (groupAddress_iff_treeAddress R T j p).2 hp
  change boundary p = (shapeEquiv R T).val.val (keyPoint R j.val) at hf
  change boundary q = (shapeEquiv R U).val.val (keyPoint R j.val)
  cases b
  · rw [rightRotation_action hrot, Equiv.trans_apply, ← hf]
    exact hq.symm
  · rw [leftRotation_action hrot, Equiv.trans_apply, ← hf]
    exact hq.symm

theorem promote_key (R : Shape) (T : FixedShape R) (j : Key R) (p : List Bool) (b : Bool)
    (hj : treeAddress R T j (p ++ [b])) :
    ∃ U : FixedShape R, (treeMachine R).rotate T U p b ∧ treeAddress R U j p := by
  have hp := internalAddresses_prefix T.val p [b] hj.1
  cases b
  · obtain ⟨W, hW⟩ := rightRotation_exists T.val p hp hj.1
    let U : FixedShape R := ⟨W, T.property.trans hW.leaves_eq⟩
    refine ⟨U, hW, rotation_moves_address R T U j (p ++ [false]) p p false hj hW ?_⟩
    exact atAddress_promotes_left p
  · obtain ⟨W, hW⟩ := leftRotation_exists T.val p hp hj.1
    let U : FixedShape R := ⟨W, T.property.trans hW.leaves_eq.symm⟩
    refine ⟨U, hW, rotation_moves_address R T U j (p ++ [true]) p p true hj hW ?_⟩
    change (atAddress p).symm (boundary (p ++ [true])) = boundary p
    rw [← atAddress_demotes_right, Equiv.symm_apply_apply]

theorem promote_parent_same_direction (R : Shape) (T : FixedShape R) (j : Key R)
    (p : List Bool) (b : Bool) (hj : treeAddress R T j (p ++ [b, b])) :
    ∃ U : FixedShape R, (treeMachine R).rotate T U p b ∧ treeAddress R U j (p ++ [b]) := by
  have hchild : p ++ [b] ∈ internalAddresses T.val := by
    apply internalAddresses_prefix T.val (p ++ [b]) [b]
    simpa only [List.append_assoc, List.singleton_append] using hj.1
  have hp := internalAddresses_prefix T.val p [b] hchild
  cases b
  · obtain ⟨W, hW⟩ := rightRotation_exists T.val p hp hchild
    let U : FixedShape R := ⟨W, T.property.trans hW.leaves_eq⟩
    refine ⟨U, hW, rotation_moves_address R T U j (p ++ [false, false]) (p ++ [false]) p false hj hW ?_⟩
    exact atAddress_promotes_left_left p
  · obtain ⟨W, hW⟩ := leftRotation_exists T.val p hp hchild
    let U : FixedShape R := ⟨W, T.property.trans hW.leaves_eq.symm⟩
    refine ⟨U, hW, rotation_moves_address R T U j (p ++ [true, true]) (p ++ [true]) p true hj hW ?_⟩
    change (atAddress p).symm (boundary (p ++ [true, true])) = boundary (p ++ [true])
    rw [← atAddress_demotes_right_right, Equiv.symm_apply_apply]

theorem splayAccess_exists (R : Shape) (T : FixedShape R) (j : Key R) (p : List Bool)
    (hj : treeAddress R T j p) : ∃ U, SplayAccess (treeMachine R) j T U p.length := by
  suffices ∀ n, ∀ (T : FixedShape R) (p : List Bool), p.length = n → treeAddress R T j p →
      ∃ U, SplayAccess (treeMachine R) j T U n from this p.length T p rfl hj
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T p hlen hj
    cases hrev : p.reverse with
    | nil =>
      have hp : p = [] := by simpa using congrArg List.reverse hrev
      subst p
      subst n
      exact ⟨T, .atRoot hj⟩
    | cons b q =>
      cases q with
      | nil =>
        have hp : p = [b] := by simpa using congrArg List.reverse hrev
        subst p
        subst n
        obtain ⟨U, hrot, _⟩ := promote_key R T j [] b hj
        exact ⟨U, .zig hj hrot⟩
      | cons a q =>
        have hp : p = q.reverse ++ [a, b] := by
          simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hrev
        subst p
        have hqn : q.reverse.length + 2 = n := by simpa using hlen
        obtain ⟨V, hdouble, hv⟩ : ∃ V, splayDouble (treeMachine R) j T V ∧
            treeAddress R V j q.reverse := by
          classical
          by_cases hab : a = b
          · subst b
            obtain ⟨W, hrot, hw⟩ := promote_parent_same_direction R T j q.reverse a hj
            obtain ⟨V, hrot', hv⟩ := promote_key R W j q.reverse a hw
            exact ⟨V, ⟨q.reverse, a, a, W, hj, by simpa using hrot, hrot'⟩, hv⟩
          · have hj' : treeAddress R T j ((q.reverse ++ [a]) ++ [b]) := by
              simpa [List.append_assoc] using hj
            obtain ⟨W, hrot, hw⟩ := promote_key R T j (q.reverse ++ [a]) b hj'
            obtain ⟨V, hrot', hv⟩ := promote_key R W j q.reverse a hw
            exact ⟨V, ⟨q.reverse, a, b, W, hj, by simpa [hab] using hrot, hrot'⟩, hv⟩
        obtain ⟨U, hU⟩ := ih q.reverse.length (by omega) V q.reverse rfl hv
        exact ⟨U, hqn ▸ SplayAccess.double hdouble hU⟩

theorem treeRotate_unique {R : Shape} {T U U' : FixedShape R} {p : List Bool} {b : Bool}
    (h : (treeMachine R).rotate T U p b) (h' : (treeMachine R).rotate T U' p b) : U = U' := by
  apply (shapeEquiv R).injective
  apply Subtype.ext
  apply Subtype.ext
  cases b
  · exact (rightRotation_action h).trans (rightRotation_action h').symm
  · exact (leftRotation_action h).trans (leftRotation_action h').symm

theorem splayDouble_promotes {R : Shape} {T U : FixedShape R} {j : Key R}
    (h : splayDouble (treeMachine R) j T U) :
    ∃ (p : List Bool) (a b : Bool), treeAddress R T j (p ++ [a, b]) ∧ treeAddress R U j p := by
  obtain ⟨p, a, b, W, hj, h₁, h₂⟩ := h
  refine ⟨p, a, b, hj, ?_⟩
  have hw : treeAddress R W j (p ++ [a]) := by
    classical
    by_cases he : a = b
    · subst b
      rw [if_pos rfl] at h₁
      obtain ⟨W', hrot, hw⟩ := promote_parent_same_direction R T j p a hj
      exact treeRotate_unique hrot h₁ ▸ hw
    · rw [if_neg he] at h₁
      have hj' : treeAddress R T j ((p ++ [a]) ++ [b]) := by
        simpa only [List.append_assoc, List.singleton_append] using hj
      obtain ⟨W', hrot, hw⟩ := promote_key R T j (p ++ [a]) b hj'
      exact treeRotate_unique hrot h₁ ▸ hw
  obtain ⟨U', hrot, hu⟩ := promote_key R W j p a hw
  exact treeRotate_unique hrot h₂ ▸ hu

theorem splayAccess_cost_and_root {R : Shape} {j : Key R} {T U : FixedShape R} {n : ℕ}
    (h : SplayAccess (treeMachine R) j T U n) :
    (∃ p, treeAddress R T j p ∧ p.length = n) ∧ treeAddress R U j [] := by
  refine @SplayAccess.rec R (treeMachine R) j
    (fun T U n _ => (∃ p, treeAddress R T j p ∧ p.length = n) ∧ treeAddress R U j [])
    ?_ ?_ ?_ T U n h
  · intro x hroot
    exact ⟨⟨[], hroot, rfl⟩, hroot⟩
  · intro x y b haddr hrot
    obtain ⟨U', hrot', hroot⟩ := promote_key R x j [] b haddr
    exact ⟨⟨[b], haddr, rfl⟩, treeRotate_unique hrot' hrot ▸ hroot⟩
  · intro x y z m hd _ ih
    obtain ⟨p, a, b, hp, hm⟩ := splayDouble_promotes hd
    obtain ⟨⟨q, hq, hn⟩, hroot⟩ := ih
    have he := boundary_injective (hm.2.trans hq.2.symm)
    exact ⟨⟨p ++ [a, b], hp, by simpa [he] using congrArg (fun x : ℕ => x + 2) hn⟩, hroot⟩

theorem fixedKeyAddress (R : Shape) (T : FixedShape R) (j : Key R) :
    ∃ p, treeAddress R T j p := by
  have hn : (finCongr T.property j.val).val ≠ 0 := j.property
  obtain ⟨p, hp, _⟩ := each_key_has_unique_internal_address T.val _ hn
  exact ⟨p, hp⟩

theorem each_request_can_be_splayed (R : Shape) (T : FixedShape R) (j : Key R) :
    ∃ U n, SplayAccess (treeMachine R) j T U n := by
  obtain ⟨p, hp⟩ := fixedKeyAddress R T j
  obtain ⟨U, hu⟩ := splayAccess_exists R T j p hp
  exact ⟨U, p.length, hu⟩

theorem splayRun_exists (R : Shape) (T : FixedShape R) (xs : List (Key R)) :
    ∃ U n, SplayRun (treeMachine R) xs T U n := by
  induction xs generalizing T with
  | nil => exact ⟨T, 0, rfl, rfl⟩
  | cons j xs ih =>
    obtain ⟨W, n, hn⟩ := each_request_can_be_splayed R T j
    obtain ⟨U, m, hm⟩ := ih W
    exact ⟨U, 1 + 2 * n + m, W, n, m, hn, hm, rfl⟩

theorem each_internal_address_has_key (R : Shape) (T : FixedShape R) {p : List Bool}
    (hp : p ∈ internalAddresses T.val) : ∃ j : Key R, treeAddress R T j p := by
  obtain ⟨j, hj⟩ := (groupNode_iff_treeNode R T p).2 hp
  exact ⟨j, (groupAddress_iff_treeAddress R T j p).1 hj⟩

theorem treeAddress_key_unique (R : Shape) (T : FixedShape R) {a b : Key R} {p : List Bool}
    (ha : treeAddress R T a p) (hb : treeAddress R T b p) : a = b := by
  apply Subtype.ext
  apply (finCongr T.property).injective
  have h := congrArg (codec T.val) (ha.2.symm.trans hb.2)
  simpa only [codec_keyPoint, Prod.mk.injEq, and_true] using h

theorem walk_to_key (R : Shape) (T : FixedShape R) (p q : List Bool) (a b : Key R)
    (ha : treeAddress R T a p) (hb : treeAddress R T b (p ++ q)) :
    Execution (treeMachine R) q.length (T, a) (T, b) := by
  induction q generalizing p a with
  | nil =>
    have e := treeAddress_key_unique R T ha (by simpa using hb)
    exact (e ▸ rfl)
  | cons c q ih =>
    have hb' : treeAddress R T b ((p ++ [c]) ++ q) := by
      simpa [List.append_assoc] using hb
    obtain ⟨k, hk⟩ := each_internal_address_has_key R T
      (internalAddresses_prefix T.val (p ++ [c]) q hb'.1)
    refine ⟨(T, k), Or.inl ⟨rfl, p, p ++ [c], ha, hk, c, Or.inl rfl⟩, ih (p ++ [c]) k hk hb'⟩

theorem serves_exists (R : Shape) (T : FixedShape R) (xs : List (Key R)) :
    ∃ n, Serves (treeMachine R) xs T T n := by
  induction xs with
  | nil => exact ⟨0, rfl, rfl⟩
  | cons j xs ih =>
    obtain ⟨p, hp⟩ := fixedKeyAddress R T j
    obtain ⟨k, hk⟩ := each_internal_address_has_key R T (internalAddresses_prefix T.val [] p hp.1)
    obtain ⟨m, hm⟩ := ih
    exact ⟨1 + p.length + m, k, T, p.length, m, hk, walk_to_key R T [] p k j hk hp, hm, rfl⟩

end OMA.S_mo_130123


theorem OMA.solution : type_of% @OMA.S_mo_130123.main := by
  constructor
  · rintro ⟨C, K, h⟩
    exact ⟨C, K, fun R => (OMA.S_mo_130123.dynamicOptimality_iff R C K).1 (h R)⟩
  · rintro ⟨C, K, h⟩
    exact ⟨C, K, fun R => (OMA.S_mo_130123.dynamicOptimality_iff R C K).2 (h R)⟩
