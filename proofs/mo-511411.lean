import OMAStatements.S_mo_511411

namespace OMA.Counter511411

abbrev F := ZMod 5 × Bool
abbrev V := ℤ × F
abbrev base : F := (0,false)

-- The two pentagons and the spokes of the Petersen graph.
abbrev pa (a b : F) : Prop :=
  (a.2 = b.2 ∧ (b.1 = a.1 + (if a.2 then 2 else 1) ∨ a.1 = b.1 + (if a.2 then 2 else 1))) ∨
  (a.2 ≠ b.2 ∧ a.1 = b.1)
lemma pa_sym : ∀ a b : F, pa a b → pa b a := by decide
lemma pa_irrefl : ∀ a : F, ¬ pa a a := by decide
lemma no_triangle : ∀ a b c : F, pa a b → pa a c → ¬ pa b c := by decide
lemma pa_common : ∀ a b : F, a ≠ b → ¬ pa a b → ∃ c, pa a c ∧ pa b c := by decide
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 256 in
lemma pa_unique : ∀ a b c d : F, a ≠ b → pa a c → pa b c → pa a d → pa b d → c = d := by decide
lemma pa_other : ∀ a b : F, ∃ c, pa a c ∧ c ≠ b := by decide

lemma fiber_involution (p : F ≃ F) (hp : ∀ a b, pa a b → pa (p a) (p b))
    (hi : ∀ a, p (p a) = a) : ∃ a, p a = a := by
  by_contra! hn
  have ha (a : F) : pa a (p a) := by
    by_contra had
    obtain ⟨c, hc, hc'⟩ := pa_common a (p a) (Ne.symm (hn a)) had
    have h₁ := hp a c hc
    have h₂ := hp (p a) c hc'
    rw [hi] at h₂
    exact hn c (pa_unique a (p a) (p c) c (Ne.symm (hn a)) h₂ h₁ hc hc')
  let a : F := base
  obtain ⟨c, hc, hcp⟩ := pa_other a (p a)
  have hc' := hp a c hc
  have hap := ha a
  have hcp' := ha c
  have hnac : a ≠ p c := by
    intro e
    have t := congrArg p e
    rw [hi] at t
    exact hcp t.symm
  exact hcp (pa_unique a (p c) c (p a) hnac hc (pa_sym _ _ hcp') hap (pa_sym _ _ hc'))

def rot (d : ZMod 5) : F ≃ F where
  toFun a := (a.1 + d, a.2)
  invFun a := (a.1 - d, a.2)
  left_inv a := by simp
  right_inv a := by simp

def flip : F ≃ F where
  toFun a := (2 * a.1, !a.2)
  invFun a := (3 * a.1, !a.2)
  left_inv a := by
    have h : (3 : ZMod 5) * 2 = 1 := by decide
    simp [← mul_assoc, h]
  right_inv a := by
    have h : (2 : ZMod 5) * 3 = 1 := by decide
    simp [← mul_assoc, h]

lemma rot_adj : ∀ (d : ZMod 5) (a b : F), pa (rot d a) (rot d b) ↔ pa a b := by decide
lemma flip_adj : ∀ a b : F, pa (flip a) (flip b) ↔ pa a b := by decide

lemma ftrans (a b : F) : ∃ p : F ≃ F, (∀ x y, pa (p x) (p y) ↔ pa x y) ∧ p a = b := by
  let c := if a.2 = b.2 then Equiv.refl F else flip
  have hc : (c a).2 = b.2 := by
    by_cases h : a.2 = b.2
    · simp [c, h]
    · cases ha : a.2 <;> cases hb : b.2 <;> simp_all [c, flip]
  refine ⟨c.trans (rot (b.1 - (c a).1)), ?_, ?_⟩
  · intro x y
    simp only [Equiv.trans_apply, rot_adj]
    by_cases h : a.2 = b.2 <;> simp [c, h, flip_adj]
  · apply Prod.ext
    · change (c a).1 + (b.1 - (c a).1) = b.1
      abel
    · exact hc

-- Replace each vertex of the integer line by a Petersen graph.
def G : SimpleGraph V where
  Adj a b := (a.1 = b.1 ∧ pa a.2 b.2) ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := ⟨by
    intro a b h
    rcases h with ⟨h, hp⟩ | h | h
    · exact Or.inl ⟨h.symm, pa_sym _ _ hp⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨_, h⟩ | h | h
    · exact pa_irrefl a.2 h
    all_goals omega⟩

lemma adj_def (a b : V) : G.Adj a b ↔ (a.1 = b.1 ∧ pa a.2 b.2) ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := Iff.rfl

lemma gtrans : MulAction.IsPretransitive (G ≃g G) V := by
  constructor
  intro a b
  obtain ⟨p, hp, hab⟩ := ftrans a.2 b.2
  let d := b.1 - a.1
  let t : ℤ ≃ ℤ := Equiv.addRight d
  let f : G ≃g G := {
    toEquiv := t.prodCongr p
    map_rel_iff' := by
      intro x y
      change ((x.1 + d = y.1 + d ∧ pa (p x.2) (p y.2)) ∨ (x.1 + d) + 1 = y.1 + d ∨ (y.1 + d) + 1 = x.1 + d) ↔ G.Adj x y
      rw [hp, adj_def]
      have e₀ : x.1 + d = y.1 + d ↔ x.1 = y.1 := by omega
      have e₁ : x.1 + d + 1 = y.1 + d ↔ x.1 + 1 = y.1 := by omega
      have e₂ : y.1 + d + 1 = x.1 + d ↔ y.1 + 1 = x.1 := by omega
      rw [e₀,e₁,e₂] }
  refine ⟨f, ?_⟩
  change (a.1 + d, p a.2) = b
  exact Prod.ext (by dsimp [d]; omega) hab

lemma local_finite (a : V) : (G.neighborSet a).Finite := by
  apply Set.Finite.subset (Set.Finite.prod (s := {a.1 - 1, a.1, a.1 + 1}) (t := Set.univ) (by simp) Set.finite_univ)
  intro b hb
  change G.Adj a b at hb
  rw [adj_def] at hb
  change (b.1 ∈ ({a.1 - 1, a.1, a.1 + 1} : Set ℤ)) ∧ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, and_true]
  omega

lemma reach_line (a : V) (n : ℤ) : G.Reachable a (a.1 + n, a.2) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simp
  · intro k _ ih
    exact ih.trans (SimpleGraph.Adj.reachable ((adj_def _ _).2 (Or.inr (Or.inl (by dsimp; omega)))))
  · intro k _ ih
    exact ih.trans (SimpleGraph.Adj.reachable ((adj_def _ _).2 (Or.inr (Or.inr (by dsimp; omega)))))

lemma gconnected : G.Connected := by
  constructor
  intro a b
  have h := reach_line a (b.1 - a.1)
  have he : a.1 + (b.1 - a.1) = b.1 := by omega
  rw [he] at h
  apply h.trans
  let u : V := (b.1 + 1, a.2)
  have h₁ : G.Adj (b.1, a.2) u := (adj_def _ _).2 (Or.inr (Or.inl rfl))
  have h₂ : G.Adj u b := (adj_def _ _).2 (Or.inr (Or.inr rfl))
  exact h₁.reachable.trans h₂.reachable

-- Among edges, internal edges are recognized by a common-neighbor pentagon.
abbrev common (a b c : V) := G.Adj a c ∧ G.Adj b c
def cycleTest (a b : V) : Prop := ∃ u v w x y : V,
  common a b u ∧ common a b v ∧ common a b w ∧ common a b x ∧ common a b y ∧
  G.Adj u v ∧ G.Adj v w ∧ G.Adj w x ∧ G.Adj x y ∧ G.Adj y u

lemma cycle_same (a b : V) (h : a.1 = b.1) : cycleTest a b := by
  have hc (i : ZMod 5) : common a b (a.1 + 1, i, false) :=
    ⟨(adj_def _ _).2 (Or.inr (Or.inl rfl)), (adj_def _ _).2 (Or.inr (Or.inl (by rw [← h])))⟩
  refine ⟨(a.1+1, 0, false), (a.1+1, 1, false), (a.1+1, 2, false), (a.1+1, 3, false), (a.1+1, 4, false),
    hc _, hc _, hc _, hc _, hc _, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [adj_def]
    left
    refine ⟨rfl, ?_⟩
    change pa (_, false) (_, false)
    decide

lemma cross_common {a b r : V} (h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)
    (hr : common a b r) : r.1 = a.1 ∨ r.1 = b.1 := by
  have ha := (adj_def _ _).1 hr.1
  have hb := (adj_def _ _).1 hr.2
  omega

lemma same_adj {a b : V} (he : a.1 = b.1) (ha : G.Adj a b) : pa a.2 b.2 := by
  rcases (adj_def _ _).1 ha with h | h | h
  · exact h.2
  all_goals omega

lemma cycle_cross {a b : V} (h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) : ¬ cycleTest a b := by
  rintro ⟨u,v,w,x,y,hu,hv,hw,hx,hy,huv,hvw,hwx,hxy,hyu⟩
  have tri {a r s : V} (hr : r.1 = a.1) (hs : s.1 = a.1) (har : G.Adj a r) (has : G.Adj a s) (hrs : G.Adj r s) : False :=
    no_triangle _ _ _ (same_adj hr.symm har) (same_adj hs.symm has) (same_adj (hr.trans hs.symm) hrs)
  have alt {r s : V} (hr : common a b r) (hs : common a b s) (had : G.Adj r s) : r.1 ≠ s.1 := by
    intro he
    rcases cross_common h hr with e | e
    · exact tri e (he.symm.trans e) hr.1 hs.1 had
    · exact tri e (he.symm.trans e) hr.2 hs.2 had
  have h₁ := alt hu hv huv
  have h₂ := alt hv hw hvw
  have h₃ := alt hw hx hwx
  have h₄ := alt hx hy hxy
  have h₅ := alt hy hu hyu
  have e₁ := cross_common h hu
  have e₂ := cross_common h hv
  have e₃ := cross_common h hw
  have e₄ := cross_common h hx
  have e₅ := cross_common h hy
  omega

lemma cycle_map (f : G ≃g G) {a b : V} : cycleTest a b → cycleTest (f a) (f b) := by
  rintro ⟨u,v,w,x,y,hu,hv,hw,hx,hy,huv,hvw,hwx,hxy,hyu⟩
  have m {s t : V} (h : G.Adj s t) : G.Adj (f s) (f t) := f.map_adj_iff.mpr h
  exact ⟨f u, f v, f w, f x, f y, ⟨m hu.1, m hu.2⟩, ⟨m hv.1, m hv.2⟩, ⟨m hw.1, m hw.2⟩,
    ⟨m hx.1, m hx.2⟩, ⟨m hy.1, m hy.2⟩, m huv, m hvw, m hwx, m hxy, m hyu⟩

lemma layer_adj (f : G ≃g G) {a b : V} (he : a.1 = b.1) (ha : G.Adj a b) : (f a).1 = (f b).1 := by
  rcases (adj_def _ _).1 (f.map_adj_iff.mpr ha) with h | h | h
  · exact h.1
  · exact (cycle_cross (Or.inl h) (cycle_map f (cycle_same _ _ he))).elim
  · exact (cycle_cross (Or.inr h) (cycle_map f (cycle_same _ _ he))).elim

lemma layer_pres (f : G ≃g G) {a b : V} (h : a.1 = b.1) : (f a).1 = (f b).1 := by
  by_cases e : a.2 = b.2
  · rw [Prod.ext h e]
  by_cases ha : pa a.2 b.2
  · exact layer_adj f h ((adj_def _ _).2 (Or.inl ⟨h, ha⟩))
  obtain ⟨w, hw, hw'⟩ := pa_common _ _ e ha
  have h₁ : G.Adj a (a.1, w) := (adj_def _ _).2 (Or.inl ⟨rfl, hw⟩)
  have h₂ : G.Adj b (a.1, w) := (adj_def _ _).2 (Or.inl ⟨h.symm, hw'⟩)
  exact (layer_adj f (a := a) (b := (a.1,w)) rfl h₁).trans (layer_adj f (b := (a.1,w)) h.symm h₂).symm

def line (f : G ≃g G) : Equiv.Perm ℤ where
  toFun n := (f (n,base)).1
  invFun n := (f.symm (n,base)).1
  left_inv n := by
    change (f.symm ((f (n,base)).1,base)).1 = n
    rw [layer_pres f.symm (a := ((f (n,base)).1,base)) (b := f (n,base)) rfl, f.symm_apply_apply]
  right_inv n := by
    change (f ((f.symm (n,base)).1,base)).1 = n
    rw [layer_pres f (a := ((f.symm (n,base)).1,base)) (b := f.symm (n,base)) rfl, f.apply_symm_apply]

lemma line_eq (f : G ≃g G) (a : V) : (f a).1 = line f a.1 :=
  layer_pres f (b := (a.1,base)) rfl

def lineHom : (G ≃g G) →* Equiv.Perm ℤ where
  toFun := line
  map_one' := by ext n; rfl
  map_mul' f g := by
    ext n
    change (f (g (n,base))).1 = line f (line g n)
    rw [line_eq f, line_eq g]

lemma line_next (f : G ≃g G) (n : ℤ) :
    line f n + 1 = line f (n+1) ∨ line f (n+1) + 1 = line f n := by
  have e := (line f).injective.ne (show n ≠ n+1 by omega)
  have h : G.Adj (n,base) (n+1,base) := (adj_def _ _).2 (Or.inr (Or.inl rfl))
  have hh := (adj_def _ _).1 (f.map_adj_iff.mpr h)
  change (_ = _ ∧ _) ∨ line f n + 1 = line f (n+1) ∨ line f (n+1) + 1 = line f n at hh
  exact hh.resolve_left (fun he => e he.1)

lemma line_near (f : G ≃g G) (h : line f 0 = 0) (n : ℤ) (hn : n = 1 ∨ n = -1) :
    line f n = 1 ∨ line f n = -1 := by
  rcases hn with rfl | rfl
  · have hh := line_next f 0
    norm_num at hh
    omega
  · have hh := line_next f (-1)
    norm_num at hh
    omega

lemma line_trivial (f : G ≃g G) (h₀ : line f 0 = 0) (h₁ : line f 1 = 1) : line f = 1 := by
  have h (n : ℤ) : line f n = n ∧ line f (n+1) = n+1 := by
    refine Int.inductionOn' n 0 ?_ ?_ ?_
    · exact ⟨h₀,h₁⟩
    · intro k _ ih
      have hh := line_next f (k+1)
      have he := (line f).injective.ne (show k ≠ k+1+1 by omega)
      exact ⟨ih.2, by omega⟩
    · intro k _ ih
      have hh := line_next f (k-1)
      have ht : k-1+1 = k := by omega
      rw [ht] at hh ⊢
      have he := (line f).injective.ne (show k-1 ≠ k+1 by omega)
      exact ⟨by omega, ih.1⟩
  ext n
  exact (h n).1

def fiber (f : G ≃g G) (n : ℤ) : Equiv.Perm F where
  toFun a := (f (n,a)).2
  invFun a := (f.symm (line f n,a)).2
  left_inv a := by
    change (f.symm (line f n,(f (n,a)).2)).2 = a
    have he : (line f n,(f (n,a)).2) = f (n,a) := Prod.ext (line_eq f (n,a)).symm rfl
    rw [he, f.symm_apply_apply]
  right_inv a := by
    change (f (n,(f.symm (line f n,a)).2)).2 = a
    have h : (f.symm (line f n,a)).1 = (line f).symm (line f n) := line_eq f.symm _
    rw [(line f).symm_apply_apply] at h
    have he : (n,(f.symm (line f n,a)).2) = f.symm (line f n,a) := Prod.ext h.symm rfl
    rw [he, f.apply_symm_apply]

lemma fiber_adj (f : G ≃g G) (n : ℤ) (a b : F) (h : pa a b) : pa (fiber f n a) (fiber f n b) :=
  same_adj (layer_pres f (a := (n,a)) (b := (n,b)) rfl) (f.map_adj_iff.mpr ((adj_def _ _).2 (Or.inl ⟨rfl,h⟩)))

lemma fiber_eq (f : G ≃g G) (n : ℤ) (a : F) (h : line f n = n) : f (n,a) = (n,fiber f n a) :=
  Prod.ext ((line_eq f (n,a)).trans h) rfl

lemma fiber_pow (f : G ≃g G) (n : ℤ) (h : line f n = n) (k : ℕ) (a : F) :
    (f^k) (n,a) = (n,(fiber f n ^ k) a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change f ((f ^ k) (n,a)) = (n, fiber f n ((fiber f n ^ k) a))
    rw [ih, fiber_eq f n _ h]

abbrev N := { n : ℤ // n = 1 ∨ n = -1 }

def nearEquiv : N ≃ Bool where
  toFun x := decide (x.val = 1)
  invFun b := if b then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
  left_inv x := by
    apply Subtype.ext
    rcases x.property with h | h <;> simp [h]
  right_inv b := by cases b <;> decide

instance : Finite N := Finite.of_equiv Bool nearEquiv.symm

lemma card_F : Nat.card F = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma card_N : Nat.card (Equiv.Perm N) = 2 := by
  rw [Nat.card_perm, Nat.card_congr nearEquiv]
  simp

-- An involution fixes a point, so the point stabilizer is even too.
lemma joint_involution (J : Subgroup (Equiv.Perm F × Equiv.Perm N))
    (htr : ∀ a b : F, ∃ j : J, j.val.1 a = b)
    (hfix : ∀ j : J, j^2 = 1 → ∃ a : F, j.val.1 a = a) :
    ∃ j : J, orderOf j = 2 ∧ j.val.2 = 1 := by
  classical
  let m : J →* Equiv.Perm F := (MonoidHom.fst _ _).comp J.subtype
  letI : MulAction J F := MulAction.compHom F m
  letI : MulAction.IsPretransitive J F := ⟨htr⟩
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hc (a : F) : Nat.card (MulAction.stabilizer J a) * 10 = Nat.card J := by
    simpa only [MulAction.index_stabilizer_of_transitive, card_F] using
      (MulAction.stabilizer J a).card_mul_index
  have he : 2 ∣ Nat.card J := by
    rw [← hc base]
    exact dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _
  obtain ⟨j, hj⟩ := exists_prime_orderOf_dvd_card' 2 he
  have hj₂ : j^2 = 1 := hj ▸ pow_orderOf_eq_one j
  obtain ⟨a, ha⟩ := hfix j hj₂
  let k : MulAction.stabilizer J a := ⟨j, ha⟩
  have hk : orderOf k = 2 := by
    rw [← hj]
    exact (orderOf_injective (MulAction.stabilizer J a).subtype Subtype.val_injective k).symm
  have hke := orderOf_dvd_natCard k
  rw [hk] at hke
  have h₄ : 4 ∣ Nat.card J := by
    rw [← hc a]
    obtain ⟨n, hn⟩ := hke
    exact ⟨5*n, by omega⟩
  let q : J →* Equiv.Perm N := (MonoidHom.snd _ _).comp J.subtype
  have hq := q.ker.card_mul_index
  have hqr := Nat.card_congr (QuotientGroup.quotientKerEquivRange q).toEquiv
  change q.ker.index = Nat.card q.range at hqr
  rw [hqr] at hq
  have hr := q.range.card_subgroup_dvd_card
  rw [card_N] at hr
  have hr₁ : Nat.card q.range = 1 ∨ Nat.card q.range = 2 := by
    have hp := Nat.card_pos (α := q.range)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hr
    omega
  have he' : 2 ∣ Nat.card q.ker := by
    rcases hr₁ with hh | hh <;> rw [hh] at hq <;> omega
  obtain ⟨l, hl⟩ := exists_prime_orderOf_dvd_card' 2 he'
  refine ⟨l.val, ?_, l.property⟩
  rw [← hl]
  exact orderOf_injective q.ker.subtype Subtype.val_injective l

lemma order_two_lift {A B : Type*} [Group A] [Group B] (q : A →* B) (a : A)
    (h : orderOf (q a) = 2) (m : ℕ) (hm : 0 < m) (ha : a ^ m = 1) :
    ∃ k : ℕ, a ^ k ≠ 1 ∧ (a ^ k) ^ 2 = 1 := by
  have hp : 0 < orderOf a := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one ha) hm
  have hd := orderOf_dvd_of_pow_eq_one (show (q a) ^ orderOf a = 1 by rw [← map_pow, pow_orderOf_eq_one, map_one])
  rw [h] at hd
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, ?_⟩
  · intro he
    have := Nat.le_of_dvd (show 0 < k by omega) (orderOf_dvd_of_pow_eq_one he)
    omega
  · rw [← pow_mul, Nat.mul_comm, ← hk, pow_orderOf_eq_one]

abbrev A (Γ : Subgroup (G ≃g G)) : Subgroup Γ :=
  (MulAction.stabilizer (Equiv.Perm ℤ) (0 : ℤ)).comap (lineHom.comp Γ.subtype)

abbrev iso {Γ : Subgroup (G ≃g G)} (a : A Γ) : G ≃g G := a.val.val

lemma A_zero {Γ : Subgroup (G ≃g G)} (a : A Γ) : line (iso a) 0 = 0 := a.property

def nearPerm {Γ : Subgroup (G ≃g G)} (a : A Γ) : Equiv.Perm N :=
  (line (iso a)).subtypeEquiv (by
    intro n
    refine ⟨line_near _ (A_zero a) n, ?_⟩
    intro h
    have hz : line (iso a).symm 0 = 0 := by
      change (line (iso a)).symm 0 = 0
      exact (congrArg (line (iso a)).symm (A_zero a).symm).trans ((line (iso a)).symm_apply_apply 0)
    have h' := line_near (iso a).symm hz (line (iso a) n) h
    change (line (iso a)).symm (line (iso a) n) = 1 ∨ (line (iso a)).symm (line (iso a) n) = -1 at h'
    simpa only [Equiv.symm_apply_apply] using h')

def joint (Γ : Subgroup (G ≃g G)) : A Γ →* (Equiv.Perm F × Equiv.Perm N) where
  toFun a := (fiber (iso a) 0, nearPerm a)
  map_one' := by apply Prod.ext <;> ext x <;> rfl
  map_mul' a b := by
    apply Prod.ext
    · apply Equiv.ext
      intro x
      change ((iso a) ((iso b) (0,x))).2 = ((iso a) (0,fiber (iso b) 0 x)).2
      rw [fiber_eq (iso b) 0 x (A_zero b)]
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun p : Equiv.Perm ℤ => p x.val) (lineHom.map_mul (iso a) (iso b))

lemma group_involution (Γ : Subgroup (G ≃g G)) (htr : MulAction.IsPretransitive Γ V) :
    ∃ g : Γ, g ≠ 1 ∧ g^2 = 1 ∧ line g.val = 1 := by
  let J := (joint Γ).range
  have hjtr (a b : F) : ∃ j : J, j.val.1 a = b := by
    obtain ⟨g, hg⟩ := htr.exists_smul_eq (0,a) (0,b)
    change g.val (0,a) = (0,b) at hg
    have h₀ : line g.val 0 = 0 := (line_eq g.val (0,a)).symm.trans (congrArg Prod.fst hg)
    let t : A Γ := ⟨g,h₀⟩
    exact ⟨⟨joint Γ t, ⟨t,rfl⟩⟩, congrArg Prod.snd hg⟩
  have hjfix (j : J) (h : j^2 = 1) : ∃ a : F, j.val.1 a = a := by
    obtain ⟨a, ha⟩ := j.property
    apply fiber_involution j.val.1
    · rw [← ha]
      exact fiber_adj (iso a) 0
    · intro x
      exact congrArg (fun y : J => y.val.1 x) h
  obtain ⟨j,hj,hnear⟩ := joint_involution J hjtr hjfix
  obtain ⟨a,ha⟩ := j.property
  have h₁ : line (iso a) 1 = 1 := by
    rw [← ha] at hnear
    exact congrArg (fun p : Equiv.Perm N => (p (⟨1,Or.inl rfl⟩ : N)).val) hnear
  have hl : line (iso a) = 1 := line_trivial _ (A_zero a) h₁
  let m := Nat.card (Equiv.Perm F)
  have hm : (iso a)^m = 1 := by
    apply RelIso.ext
    rintro ⟨n,x⟩
    have h : line (iso a) n = n := congrArg (fun p : Equiv.Perm ℤ => p n) hl
    rw [fiber_pow _ _ h]
    change (n, (fiber (iso a) n ^ m) x) = (n,x)
    rw [show fiber (iso a) n ^ m = 1 from pow_card_eq_one']
    rfl
  have hma : a^m = 1 := Subtype.ext (Subtype.ext hm)
  have hja : orderOf (joint Γ a) = 2 := by
    rw [ha, ← hj]
    exact orderOf_injective J.subtype Subtype.val_injective j
  obtain ⟨k, hk, hk₂⟩ := order_two_lift (joint Γ) a hja m Nat.card_pos hma
  refine ⟨a.val^k, ?_, ?_, ?_⟩
  · exact fun h => hk (Subtype.ext h)
  · exact congrArg Subtype.val hk₂
  · change lineHom ((iso a)^k) = 1
    rw [map_pow, show lineHom (iso a) = 1 from hl, one_pow]

lemma walk_bound {a b : V} (p : G.Walk a b) :
    a.1 ≤ b.1 + (p.length : ℤ) ∧ b.1 ≤ a.1 + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have he := (adj_def _ _).1 h
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    omega

lemma close_dist (a b : V) (h : a.1 = b.1 ∨ a.1+1 = b.1 ∨ b.1+1 = a.1) : G.dist a b < 3 := by
  rcases h with h | h | h
  · let u : V := (a.1+1,base)
    have ha : G.Adj a u := (adj_def _ _).2 (Or.inr (Or.inl rfl))
    have hb : G.Adj u b := (adj_def _ _).2 (Or.inr (Or.inr (by change b.1+1 = a.1+1; omega)))
    exact lt_of_le_of_lt (G.dist_le (SimpleGraph.Walk.cons ha (SimpleGraph.Walk.cons hb SimpleGraph.Walk.nil))) (by change 2 < 3; decide)
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr ((adj_def _ _).2 (Or.inr (Or.inl h)))]
    decide
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr ((adj_def _ _).2 (Or.inr (Or.inr h)))]
    decide

abbrev MaxNet := @OMA.S_mo_511411.IsMaximalLIndependent

lemma fixed_net (f : G ≃g G) (h : line f = 1) (h₂ : f^2 = 1) :
    ∃ Z, MaxNet G 3 Z ∧ ∀ z ∈ Z, f z = z := by
  have hf (n : ℤ) : line f n = n := congrArg (fun p : Equiv.Perm ℤ => p n) h
  have hi (n : ℤ) (a : F) : fiber f n (fiber f n a) = a := by
    have he := fiber_pow f n (hf n) 2 a
    rw [h₂] at he
    exact (congrArg Prod.snd he).symm
  choose a ha using fun n : ℤ => fiber_involution (fiber f n) (fiber_adj f n) (hi n)
  let s (k : ℤ) : V := (3*k,a (3*k))
  let Z := Set.range s
  refine ⟨Z, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ hne
    have hkl : k ≠ l := fun e => hne (congrArg s e)
    obtain ⟨p,hp⟩ := gconnected.exists_walk_length_eq_dist (s k) (s l)
    have hb := walk_bound p
    rw [hp] at hb
    change 3*k ≤ 3*l + (G.dist (s k) (s l) : ℤ) ∧ 3*l ≤ 3*k + (G.dist (s k) (s l) : ℤ) at hb
    omega
  · intro T hT hZT x hx
    obtain ⟨k,hk⟩ : ∃ k : ℤ, x.1 = 3*k ∨ x.1 + 1 = 3*k ∨ 3*k+1 = x.1 := by
      refine ⟨if x.1 % 3 = 2 then x.1 / 3 + 1 else x.1 / 3, ?_⟩
      split <;> omega
    have hz : s k ∈ Z := ⟨k,rfl⟩
    by_contra hn
    have he : x ≠ s k := fun e => hn (e ▸ hz)
    exact (not_lt_of_ge (hT hx (hZT hz) he)) (close_dist x (s k) hk)
  · rintro _ ⟨k,rfl⟩
    change f (3*k,a (3*k)) = _
    rw [fiber_eq f _ _ (hf _), ha]

lemma bad (Γ : Subgroup (G ≃g G)) (hΓ : MulAction.IsPretransitive Γ V) :
    ∃ (g : Γ) (x : V) (Z : Set V), g • x ≠ x ∧ MaxNet G 3 Z ∧ ∀ z ∈ Z, g • z = z := by
  obtain ⟨g,hg,hg₂,hl⟩ := group_involution Γ hΓ
  have h₂ : g.val ^ 2 = 1 := congrArg Subtype.val hg₂
  obtain ⟨Z,hZ,hfix⟩ := fixed_net g.val hl h₂
  have hm : ∃ x : V, g • x ≠ x := by
    by_contra! hn
    apply hg
    apply Subtype.ext
    apply RelIso.ext
    exact hn
  obtain ⟨x,hx⟩ := hm
  exact ⟨g,x,Z,hx,hZ,hfix⟩

-- Transport the counterexample to the universe of the quantified graph.
universe u v

def autDown {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : (H ≃g H) →* (G ≃g G) where
  toFun f := (e.trans f).trans e.symm
  map_one' := by
    apply RelIso.ext
    intro x
    change e.symm (e x) = x
    exact e.symm_apply_apply x
  map_mul' f g := by
    apply RelIso.ext
    intro x
    change e.symm (f (g (e x))) = e.symm (f (e (e.symm (g (e x)))))
    rw [e.apply_symm_apply]

lemma autDown_eq {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : H ≃g H) (x : V) : e (autDown e f x) = f (e x) := e.apply_symm_apply _

lemma conn_transfer {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hc : G.Connected) : H.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, Nonempty.map e hc.nonempty⟩
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  exact SimpleGraph.Iso.reachable_iff.mpr (hc x y)

lemma hom_dist {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G →g H)
    (hc : G.Connected) (a b : V) : H.dist (e a) (e b) ≤ G.dist a b := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  have hb := H.dist_le (p.map e)
  rw [SimpleGraph.Walk.length_map, hp] at hb
  exact hb

lemma iso_dist {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hc : G.Connected) (a b : V) : H.dist (e a) (e b) = G.dist a b := by
  apply le_antisymm (hom_dist e.toHom hc a b)
  simpa using hom_dist e.symm.toHom (conn_transfer e hc) (e a) (e b)

lemma transport_bad {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hc : G.Connected) (hf : ∀ Γ : Subgroup (G ≃g G), MulAction.IsPretransitive Γ V →
      ∃ (g : Γ) (x : V) (Z : Set V), g • x ≠ x ∧ MaxNet G 3 Z ∧ ∀ z ∈ Z, g • z = z)
    (Δ : Subgroup (H ≃g H)) (hΔ : MulAction.IsPretransitive Δ W) :
    ∃ (g : Δ) (x : W) (Z : Set W), g • x ≠ x ∧ MaxNet H 3 Z ∧ ∀ z ∈ Z, g • z = z := by
  let Γ := Δ.map (autDown e)
  have hΓ : MulAction.IsPretransitive Γ V := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := hΔ.exists_smul_eq (e x) (e y)
    refine ⟨⟨autDown e g.val, ⟨g.val,g.property,rfl⟩⟩, e.injective ?_⟩
    change e (autDown e g.val x) = e y
    rw [autDown_eq]
    exact hg
  obtain ⟨g,x,Z,hx,hZ,hfix⟩ := hf Γ hΓ
  obtain ⟨f,hf,hfg⟩ := g.property
  have he (t : V) : f (e t) = e (g • t) := by
    rw [← autDown_eq e f, hfg]
    rfl
  refine ⟨⟨f,hf⟩, e x, e '' Z, ?_, ⟨?_,?_⟩, ?_⟩
  · intro hh
    exact hx (e.injective ((he x).symm.trans hh))
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hne
    rw [iso_dist e hc]
    exact hZ.1 ha hb fun h => hne (congrArg e h)
  · intro T hT hZT z hz
    obtain ⟨a,rfl⟩ := e.surjective z
    have hpre : (e ⁻¹' T).Pairwise (fun x y => 3 ≤ G.dist x y) := by
      intro x hx y hy hne
      rw [← iso_dist e hc]
      exact hT hx hy (e.injective.ne hne)
    have hinc : Z ⊆ e ⁻¹' T := fun x hx => hZT ⟨x,hx,rfl⟩
    exact ⟨a, hZ.2 hpre hinc hz, rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    change f (e a) = e a
    rw [he, hfix a ha]

lemma finite_transfer {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hf : ∀ v, (G.neighborSet v).Finite) (x : W) : (H.neighborSet x).Finite := by
  obtain ⟨x,rfl⟩ := e.surjective x
  apply ((hf x).image e).subset
  intro y hy
  obtain ⟨y,rfl⟩ := e.surjective y
  exact ⟨y,e.map_adj_iff.mp hy,rfl⟩

lemma trans_transfer {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (ht : MulAction.IsPretransitive (G ≃g G) V) : MulAction.IsPretransitive (H ≃g H) W := by
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨g,hg⟩ := ht.exists_smul_eq x y
  refine ⟨autDown e.symm g, ?_⟩
  change e (g (e.symm (e x))) = e y
  rw [e.symm_apply_apply, show g x = y from hg]

end OMA.Counter511411

open OMA.Counter511411 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511411.main) := by
  intro h
  let H := G.comap (Equiv.ulift : ULift V ≃ V)
  have hh := h H
  let e : G ≃g H := (SimpleGraph.Iso.comap Equiv.ulift G).symm
  obtain ⟨Γ,hΓ,c,_,hc⟩ := hh (conn_transfer e gconnected) (finite_transfer e local_finite) (trans_transfer e gtrans)
  obtain ⟨g,x,Z,hx,hZ,hfix⟩ := transport_bad e gconnected bad Γ hΓ
  obtain ⟨z,hz,_,hn⟩ := hc 3 (by decide) Z hZ g x hx
  exact hn (hfix z hz)
