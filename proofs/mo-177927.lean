import OMAStatements.S_mo_177927

namespace OMA.S_mo_177927

lemma adj_inl_inr {n : ℕ} (i : Fin n) (e : Edge n) :
    (subdivision n).Adj (Sum.inl i) (Sum.inr e) ↔ i ∈ e.val := Iff.rfl

lemma adj_inr_inl {n : ℕ} (i : Fin n) (e : Edge n) :
    (subdivision n).Adj (Sum.inr e) (Sum.inl i) ↔ i ∈ e.val := Iff.rfl

lemma not_adj_inl_inl {n : ℕ} (i j : Fin n) :
    ¬ (subdivision n).Adj (Sum.inl i) (Sum.inl j) := fun h => h

lemma not_adj_inr_inr {n : ℕ} (e f : Edge n) :
    ¬ (subdivision n).Adj (Sum.inr e) (Sum.inr f) := fun h => h

lemma adj_isLeft {n : ℕ} {x y : Vertex n} (h : (subdivision n).Adj x y) :
    y.isLeft = !x.isLeft := by
  cases x <;> cases y <;> first | rfl | exact absurd h id

lemma edgePerm_val {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) :
    (edgePerm p e).val = e.val.map p.toEmbedding := rfl

lemma lift_inl {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    lift p (Sum.inl i) = Sum.inl (p i) := rfl

lemma lift_inr {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) :
    lift p (Sum.inr e) = Sum.inr (edgePerm p e) := rfl

lemma lift_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) : lift (p * q) = lift p * lift q := by
  ext x
  rcases x with i | e
  · rfl
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, lift_inr]
    congr 1
    apply Subtype.ext
    simp [edgePerm_val, Finset.map_map]
    rfl

lemma lift_one {n : ℕ} : lift (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  rcases x with i | e
  · rfl
  · simp only [lift_inr, Equiv.Perm.coe_one, id]
    congr 1
    apply Subtype.ext
    ext j
    simp [edgePerm_val, Finset.mem_map_equiv]
    exact Iff.rfl

def liftHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Vertex n) where
  toFun := lift
  map_one' := lift_one
  map_mul' := lift_mul

lemma lift_injective {n : ℕ} : Function.Injective (lift (n := n)) := by
  intro p q h
  refine Equiv.ext fun i => ?_
  have := congrArg (fun g => g (Sum.inl i)) h
  simpa [lift_inl] using this

lemma lift_mem {n : ℕ} (p : Equiv.Perm (Fin n)) : lift p ∈ automorphisms n := by
  intro x y
  rcases x with i | e <;> rcases y with j | f
  · exact Iff.rfl
  · simp only [lift_inl, lift_inr, adj_inl_inr, edgePerm_val]
    simp
  · simp only [lift_inl, lift_inr, adj_inr_inl, edgePerm_val]
    simp
  · exact Iff.rfl

lemma aut_adj {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n) (x y : Vertex n) :
    (subdivision n).Adj (g x) (g y) ↔ (subdivision n).Adj x y := hg x y

lemma exists_inl {n : ℕ} {x : Vertex n} (h : x.isLeft = true) : ∃ i, x = Sum.inl i := by
  rcases x with i | e
  · exact ⟨i, rfl⟩
  · simp at h

lemma exists_inr {n : ℕ} {x : Vertex n} (h : x.isLeft = false) : ∃ e, x = Sum.inr e := by
  rcases x with i | e
  · simp at h
  · exact ⟨e, rfl⟩

lemma edge_nonempty {n : ℕ} (e : Edge n) : ∃ i, i ∈ e.val := by
  have : 0 < e.val.card := by rw [e.prop]; norm_num
  exact Finset.card_pos.mp this

lemma vertex_empty_zero : IsEmpty (Vertex 0) := by
  constructor
  intro x
  rcases x with i | e
  · exact i.elim0
  · have h1 := e.prop
    have h2 := Finset.card_le_univ e.val
    rw [Fintype.card_fin] at h2
    omega

lemma dichotomy {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n) :
    (∀ x, (g x).isLeft = x.isLeft) ∨ (∀ x, (g x).isLeft = !x.isLeft) := by
  by_cases hn : n = 0
  · subst hn
    have := vertex_empty_zero
    left; intro x; exact isEmptyElim x
  set s : Vertex n → Bool := fun x => xor (g x).isLeft x.isLeft with hs_def
  have hs : ∀ x y, (subdivision n).Adj x y → s y = s x := by
    intro x y h
    have h1 := adj_isLeft h
    have h2 := adj_isLeft ((aut_adj hg x y).mpr h)
    simp only [hs_def, h1, h2]
    cases (g x).isLeft <;> cases x.isLeft <;> rfl
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hinl : ∀ i, s (Sum.inl i) = s (Sum.inl i0) := by
    intro i
    by_cases hi : i = i0
    · rw [hi]
    · let e : Edge n := ⟨{i0, i}, Finset.card_pair (Ne.symm hi)⟩
      have a1 : (subdivision n).Adj (Sum.inl i) (Sum.inr e) := by
        show i ∈ ({i0, i} : Finset (Fin n)); simp
      have a2 : (subdivision n).Adj (Sum.inl i0) (Sum.inr e) := by
        show i0 ∈ ({i0, i} : Finset (Fin n)); simp
      rw [← hs _ _ a1, hs _ _ a2]
  have hall : ∀ x, s x = s (Sum.inl i0) := by
    intro x
    rcases x with i | e
    · exact hinl i
    · obtain ⟨i, hi⟩ := edge_nonempty e
      have a1 : (subdivision n).Adj (Sum.inl i) (Sum.inr e) := hi
      rw [hs _ _ a1, hinl i]
  cases hb : s (Sum.inl i0)
  · left; intro x
    have := hall x
    rw [hb, hs_def] at this
    simp only at this
    revert this
    cases (g x).isLeft <;> cases x.isLeft <;> simp
  · right; intro x
    have := hall x
    rw [hb, hs_def] at this
    simp only at this
    revert this
    cases (g x).isLeft <;> cases x.isLeft <;> simp

lemma preserving_eq_lift {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n)
    (hp : ∀ x, (g x).isLeft = x.isLeft) : ∃ p, g = lift p := by
  have hl : ∀ i, ∃ j, g (Sum.inl i) = Sum.inl j := fun i => exists_inl (by rw [hp]; rfl)
  have hr : ∀ e, ∃ e', g (Sum.inr e) = Sum.inr e' := fun e => exists_inr (by rw [hp]; rfl)
  choose φ hφ using hl
  choose ψ hψ using hr
  have inj : Function.Injective φ := by
    intro a b h
    have := (hφ a).trans ((congrArg Sum.inl h).trans (hφ b).symm)
    exact Sum.inl_injective (g.injective this)
  let p := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp inj)
  refine ⟨p, ?_⟩
  ext x
  rcases x with i | e
  · rw [hφ, lift_inl]; rfl
  · rw [hψ, lift_inr]
    congr 1
    apply Subtype.ext
    ext j
    obtain ⟨k, rfl⟩ := p.surjective j
    have h3 : p k ∈ Finset.map p.toEmbedding e.val ↔ k ∈ e.val := Finset.mem_map' p.toEmbedding
    rw [edgePerm_val, h3]
    have := aut_adj hg (Sum.inl k) (Sum.inr e)
    rw [hφ, hψ] at this
    exact this

lemma swapping_card {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n)
    (hp : ∀ x, (g x).isLeft = !x.isLeft) : n = 0 ∨ n = 3 := by
  have hl : ∀ i, ∃ e, g (Sum.inl i) = Sum.inr e := fun i => exists_inr (by rw [hp]; rfl)
  have hr : ∀ e, ∃ i, g (Sum.inr e) = Sum.inl i := fun e => exists_inl (by rw [hp]; rfl)
  choose φ hφ using hl
  choose ψ hψ using hr
  have inj1 : Function.Injective φ := by
    intro a b h
    have := (hφ a).trans ((congrArg Sum.inr h).trans (hφ b).symm)
    exact Sum.inl_injective (g.injective this)
  have inj2 : Function.Injective ψ := by
    intro a b h
    have := (hψ a).trans ((congrArg Sum.inl h).trans (hψ b).symm)
    exact Sum.inr_injective (g.injective this)
  have c1 := Fintype.card_le_of_injective φ inj1
  have c2 := Fintype.card_le_of_injective ψ inj2
  have hc : Fintype.card (Edge n) = n.choose 2 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  rw [hc, Fintype.card_fin] at c1 c2
  have heq : n.choose 2 = n := le_antisymm c2 c1
  rw [Nat.choose_two_right] at heq
  by_contra hne
  have h4 : 4 ≤ n := by
    by_contra h5
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;> simp at heq
  have : 3 * n ≤ n * (n - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left n (by omega)
  omega

instance adjDec (n : ℕ) : DecidableRel (subdivision n).Adj := fun x y =>
  match x, y with
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl i, Sum.inr e => (inferInstance : Decidable (i ∈ e.val))
  | Sum.inr e, Sum.inl i => (inferInstance : Decidable (i ∈ e.val))
  | Sum.inr _, Sum.inr _ => isFalse id

def missing (e : Edge 3) : Fin 3 :=
  if (0 : Fin 3) ∉ e.val then 0 else if (1 : Fin 3) ∉ e.val then 1 else 2

lemma erase_card (i : Fin 3) : (Finset.univ.erase i).card = 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

def fFun : Vertex 3 → Vertex 3
  | Sum.inl i => Sum.inr ⟨Finset.univ.erase i, erase_card i⟩
  | Sum.inr e => Sum.inl (missing e)

lemma fFun_inv : ∀ x, fFun (fFun x) = x := by decide

def fPerm : Equiv.Perm (Vertex 3) := Function.Involutive.toPerm fFun fFun_inv

lemma fPerm_mem : fPerm ∈ automorphisms 3 := by
  intro x y
  show (subdivision 3).Adj (fFun x) (fFun y) ↔ (subdivision 3).Adj x y
  revert x y
  decide

lemma fPerm_swaps : ∀ x, (fPerm x).isLeft = !x.isLeft := by
  intro x; rcases x with i | e <;> rfl

lemma closure_swaps_eq (n : ℕ) : Subgroup.closure (swaps n) = (liftHom n).range := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨Equiv.swap a b, rfl⟩
  · rw [MonoidHom.range_eq_map, ← Equiv.Perm.closure_isSwap, MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨σ, ⟨x, y, _, rfl⟩, rfl⟩
    exact ⟨(x, y), rfl⟩

lemma range_le_aut (n : ℕ) : (liftHom n).range ≤ automorphisms n := by
  rintro _ ⟨p, rfl⟩
  exact lift_mem p

lemma aut_eq_range {n : ℕ} (hn : n ≠ 3) : automorphisms n = (liftHom n).range := by
  apply le_antisymm _ (range_le_aut n)
  intro g hg
  have hp : ∀ x, (g x).isLeft = x.isLeft := by
    by_cases h0 : n = 0
    · subst h0
      have := vertex_empty_zero
      intro x; exact isEmptyElim x
    rcases dichotomy hg with h | h
    · exact h
    · rcases swapping_card hg h with h' | h' <;> contradiction
  obtain ⟨p, rfl⟩ := preserving_eq_lift hg hp
  exact ⟨p, rfl⟩

lemma card_aut {n : ℕ} (hn : n ≠ 3) : Nat.card (automorphisms n) = n.factorial := by
  rw [aut_eq_range hn]
  rw [← Nat.card_congr (MonoidHom.ofInjective (f := liftHom n) lift_injective).toEquiv]
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma fPerm_mul_self : fPerm * fPerm = 1 := by
  ext x; exact fFun_inv x

lemma classify3 {g : Equiv.Perm (Vertex 3)} (hg : g ∈ automorphisms 3) :
    ∃ b : Bool, ∃ p, g = (if b then fPerm else 1) * lift p := by
  rcases dichotomy hg with h | h
  · obtain ⟨p, rfl⟩ := preserving_eq_lift hg h
    exact ⟨false, p, by simp⟩
  · have hm : fPerm * g ∈ automorphisms 3 := mul_mem fPerm_mem hg
    have hp : ∀ x, ((fPerm * g) x).isLeft = x.isLeft := by
      intro x
      rw [Equiv.Perm.mul_apply, fPerm_swaps, h, Bool.not_not]
    obtain ⟨p, hp'⟩ := preserving_eq_lift hm hp
    refine ⟨true, p, ?_⟩
    simp only [if_true]
    rw [← hp', ← mul_assoc, fPerm_mul_self, one_mul]

lemma aut3_eq : automorphisms 3 = Subgroup.closure (insert fPerm (swaps 3)) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨b, p, rfl⟩ := classify3 hg
    apply mul_mem
    · cases b
      · simp only [Bool.false_eq_true, if_false]; exact one_mem _
      · simp only [if_true]; exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have : lift p ∈ Subgroup.closure (swaps 3) := by
        rw [closure_swaps_eq]; exact ⟨p, rfl⟩
      exact Subgroup.closure_mono (Set.subset_insert _ _) this
  · rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | ⟨⟨a, b⟩, rfl⟩
    · exact fPerm_mem
    · exact lift_mem _

lemma card_aut3 : Nat.card (automorphisms 3) = 12 := by
  let Φ : Bool × Equiv.Perm (Fin 3) → Equiv.Perm (Vertex 3) :=
    fun bp => (if bp.1 then fPerm else 1) * lift bp.2
  have hΦ : ∀ bp : Bool × Equiv.Perm (Fin 3), ((Φ bp) (Sum.inl 0)).isLeft = !bp.1 := by
    rintro ⟨b, p⟩
    cases b <;> rfl
  have inj : Function.Injective Φ := by
    rintro ⟨b, p⟩ ⟨c, q⟩ h
    have hb : b = c := by
      have h1 := hΦ (b, p)
      have h2 := hΦ (c, q)
      rw [h] at h1
      rw [h1] at h2
      simpa using h2
    subst hb
    have : lift p = lift q := mul_left_cancel h
    rw [lift_injective this]
  have hset : ∀ g, g ∈ automorphisms 3 ↔ g ∈ Set.range Φ := by
    intro g
    constructor
    · intro hg
      obtain ⟨b, p, rfl⟩ := classify3 hg
      exact ⟨(b, p), rfl⟩
    · rintro ⟨⟨b, p⟩, rfl⟩
      apply mul_mem _ (lift_mem p)
      cases b
      · exact one_mem _
      · exact fPerm_mem
  rw [Nat.card_congr (Equiv.subtypeEquivRight hset), Nat.card_range_of_injective inj]
  rw [Nat.card_prod, Nat.card_perm]
  simp [Nat.card_eq_fintype_card]
  rfl

end OMA.S_mo_177927

open OMA.S_mo_177927 in
theorem OMA.solution : type_of% @OMA.S_mo_177927.main := by
  refine ⟨fun n hn => (aut_eq_range hn).trans (closure_swaps_eq n).symm, ⟨fPerm, ?_, fPerm_mul_self, aut3_eq⟩, ?_⟩
  · intro i
    exact ⟨erase_card i, rfl⟩
  · intro n
    split_ifs with h
    · subst h; exact card_aut3
    · exact card_aut h
