import OMAStatements.S_mo_46930
open OMA.S_mo_46930
namespace OMA.P_mo_46930

theorem veq (a b : V) : a = b ↔ a.x = b.x ∧ a.y = b.y ∧ a.e = b.e := by
  cases a
  cases b
  simp

def Good (a b : V) :=
  a.y = b.y ∨
  (a.x = b.x ∧ a.e+b.e ≤ 1) ∨
  (a.x+1 = b.x ∧ a.e = 1) ∨ (b.x+1 = a.x ∧ b.e = 1)

theorem positive {a b : V} (h : a ≠ b) : 0 < d a b := by
  rw [d, if_neg h]
  rw [Ne, veq] at h
  have := a.lo
  have := b.lo
  omega

set_option maxHeartbeats 400000 in
theorem lower {a c : V} (h : Edge a c) (b : V) : d a b ≤ d c b + 1 := by
  have := a.lo
  have := b.lo
  have := c.lo
  have := a.hi
  have := b.hi
  have := c.hi
  unfold Edge at h
  by_cases h1 : a = b
  · simp [d,h1]
  by_cases h2 : c = b
  · rw [d, if_neg h1, d, if_pos h2]
    rw [veq] at h2
    omega
  rw [d, if_neg h1, d, if_neg h2]
  omega

set_option maxHeartbeats 400000 in
theorem descend {a b : V} (h : a ≠ b) : ∃ c, Edge a c ∧ d c b + 1 = d a b := by
  have := a.lo
  have := b.lo
  have := a.hi
  have := b.hi
  rw [Ne, veq] at h
  by_cases ge : a.e = 1
  · by_cases lt : a.x < b.x
    · refine ⟨grid (a.x+1) a.y, ?_⟩
      simp only [Edge, d, veq, grid, true_and, and_true, or_true, true_or]; split_ifs <;> omega
    · refine ⟨grid a.x a.y, ?_⟩
      simp only [Edge, d, veq, grid, true_and, and_true, true_or]; split_ifs <;> omega
  by_cases lt : a.x < b.x
  · refine ⟨grid (a.x+1) a.y, ?_⟩
    simp only [Edge, d, veq, grid, true_and, and_true, or_true, true_or]; split_ifs <;> omega
  by_cases gt : b.x + b.e < a.x
  · refine ⟨grid (a.x-1) a.y, ?_⟩
    simp only [Edge, d, veq, grid, true_and]; split_ifs <;> omega
  by_cases same : a.y = b.y
  · refine ⟨b, ?_⟩
    simp only [Edge, d, veq]; split_ifs <;> omega
  by_cases up : a.y < b.y
  · refine ⟨grid a.x (a.y+1), ?_⟩
    simp only [Edge, d, veq, grid, and_true, or_true, true_or]; split_ifs <;> omega
  · refine ⟨grid a.x (a.y-1), ?_⟩
    simp only [Edge, d, veq, grid, true_and, and_true, true_or]; split_ifs <;> omega

def Next (a b c : V) :=
  (c = b ∧ d a b = 1) ∨
  (1 < d a b ∧ c.e = 0 ∧
    ((a.e = 1 ∧ c.y = a.y ∧
      ((a.x < b.x ∧ c.x = a.x + 1) ∨ (b.x ≤ a.x ∧ c.x = a.x))) ∨
     (a.e = 0 ∧ a.y = b.y ∧ c.y = a.y ∧
      ((a.x < b.x ∧ c.x = a.x + 1) ∨ (b.x < a.x ∧ c.x = a.x - 1))) ∨
     (a.e = 0 ∧ a.y ≠ b.y ∧ c.x = a.x ∧
      ((a.y < b.y ∧ c.y = a.y+1) ∨ (b.y < a.y ∧ c.y = a.y-1)))))

set_option maxHeartbeats 400000 in
theorem next_step {a b c : V} (g : Good a b) (h : Edge a c)
    (r : d c b + 1 = d a b) : Good c b ∧ Next a b c := by
  by_cases hc : c = b
  · subst c
    exact ⟨.inl rfl, .inl ⟨rfl, by simpa [d] using r.symm⟩⟩
  have hp := positive hc
  have far : 1 < d a b := by omega
  have ha : a ≠ b := by intro he; subst a; simp [d] at r
  have al := a.lo
  have bl := b.lo
  have cl := c.lo
  have ah := a.hi
  have bh := b.hi
  have ch := c.hi
  suffices ne : Next a b c by
    refine ⟨?_, ne⟩
    clear r h hp
    simp only [Next, veq] at ne
    unfold Good at g ⊢
    omega
  refine .inr ⟨far, ?_⟩
  clear hp far
  rw [d, if_neg hc, d, if_neg ha] at r
  clear hc
  unfold Edge at h
  have cz : c.e = 0 := by
    clear g
    by_contra nz
    have az : a.e = 0 := by omega
    have cy : a.y = c.y := by omega
    have cx : a.x = c.x ∨ a.x = c.x+1 := by omega
    clear h
    rw [az, cy, show c.e = 1 by omega] at r
    omega
  refine ⟨cz, ?_⟩
  rw [cz] at h r
  by_cases ae : a.e = 1
  · have y : c.y = a.y := by omega
    have x : c.x = a.x ∨ c.x = a.x + 1 := by omega
    clear h
    refine .inl ⟨ae, y, ?_⟩
    rw [y, ae] at r
    have ex : a.x = b.x → b.e = 0 := by
      unfold Good at g
      rw [Ne, veq] at ha
      clear r
      omega
    clear g
    omega
  have az : a.e = 0 := by omega
  rw [az] at r h
  have gridCase : (a.y = c.y ∧ (a.x = c.x+1 ∨ c.x = a.x+1)) ∨
      (a.x = c.x ∧ (a.y = c.y+1 ∨ c.y = a.y+1)) := by omega
  clear h
  refine .inr ?_
  by_cases yy : a.y = b.y
  · clear g
    refine .inl ⟨az, yy, ?_⟩
    rw [yy] at r
    rcases gridCase with branch|branch
    · rw [← branch.1, yy] at r
      omega
    · rw [← branch.1] at r
      omega
  · refine .inr ⟨az, yy, ?_⟩
    have x : b.x ≤ a.x ∧ a.x ≤ b.x + b.e := by
      unfold Good at g
      clear r gridCase
      omega
    clear g
    rcases gridCase with branch|branch
    · rw [← branch.1] at r
      omega
    · rw [← branch.1] at r
      omega

theorem determined {a b c z : V} (u : Next a b c) (v : Next a b z) : c = z := by
  simp only [Next, veq] at u v
  rw [veq]
  omega

theorem walk_lower {a b : V} {l : List V} (w : Walk b a l) : d a b ≤ l.length := by
  induction l generalizing a with
  | nil =>
    change a = b at w
    simp [w,d]
  | cons c cs ih =>
    rw [Walk] at w
    have e := lower w.1 b
    have f := ih w.2
    rw [List.length_cons]
    omega

theorem realize (a b : V) : ∃ l, Walk b a l ∧ l.length = d a b := by
  by_cases h : a = b
  · exact ⟨[], h, by simp [h,d]⟩
  obtain ⟨c,hc,r⟩ := descend h
  obtain ⟨l,hw,hl⟩ := realize c b
  exact ⟨c :: l, ⟨hc, hw⟩, by rw [List.length_cons, hl, r]⟩
termination_by d a b
decreasing_by omega

theorem distance (a b : V) : Distance a b (d a b) := ⟨realize a b, fun _ => walk_lower⟩

theorem shortest_cons {a b c : V} {l : List V} (w : Walk b a (c :: l))
    (q : (c :: l).length = d a b) :
    Edge a c ∧ Walk b c l ∧ d c b + 1 = d a b ∧ l.length = d c b := by
  rw [Walk] at w
  rw [List.length_cons] at q
  have := walk_lower w.2
  have := lower w.1 b
  exact ⟨w.1, w.2, by omega, by omega⟩

theorem path_unique {a b : V} {l m : List V} (g : Good a b)
    (w : Walk b a l) (q : l.length = d a b) (z : Walk b a m) (r : m.length = d a b) : l = m := by
  induction l generalizing a m with
  | nil => exact (List.eq_nil_of_length_eq_zero (r.trans q.symm)).symm
  | cons c l ih =>
    cases m with
    | nil => simp at q r; omega
    | cons k m =>
      obtain ⟨ec,wc,rc,qc⟩ := shortest_cons w q
      obtain ⟨ek,wk,rk,qk⟩ := shortest_cons z r
      obtain ⟨gc,nc⟩ := next_step g ec rc
      have e := determined (next_step g ek rk).2 nc
      subst k
      rw [ih gc wc qc wk qk]

theorem straight {a b : V} (g : Good a b) : Straight a b := by
  obtain ⟨l,w,q⟩ := realize a b
  refine ⟨l, ⟨w, fun m z => q.le.trans (walk_lower z)⟩, ?_⟩
  intro m h
  exact path_unique g h.1 (le_antisymm ((h.2 l w).trans q.le) (walk_lower h.1)) w q

theorem fork {a b c z : V} (h : Straight a b) (e : Edge a c)
    (q : d c b + 1 = d a b) (f : Edge a z) (r : d z b + 1 = d a b) : c = z := by
  obtain ⟨l,w,k⟩ := realize c b
  obtain ⟨m,v,j⟩ := realize z b
  have h1 : (c::l).length = d a b := by rw [List.length_cons, k, q]
  have h2 : (z::m).length = d a b := by rw [List.length_cons, j, r]
  have he : c :: l = z :: m := h.unique
    ⟨⟨e, w⟩, fun _ u => h1.le.trans (walk_lower u)⟩
    ⟨⟨f, v⟩, fun _ u => h2.le.trans (walk_lower u)⟩
  exact (List.cons.inj he).1

theorem rowLine (j : ℤ) : Line (row j) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Set.infinite_of_injective_forall_mem
      (f := fun i : ℤ => grid i j) (fun _ _ h => congrArg V.x h) (fun _ => rfl)
  · intro a ha b hb
    exact straight (.inl ((show a.y = j from ha).trans (show b.y = j from hb).symm))
  · intro t ct sub b hb
    change b.y = j
    by_contra off
    have := b.lo
    have := b.hi
    have h := ct (grid (b.x-2) j) (sub rfl) b hb
    let k := if j < b.y then j+1 else j-1
    have e : grid (b.x-1) j = grid (b.x-2) k := by
      apply fork h
      · simp [Edge, grid]; omega
      · simp only [d, veq, grid]; split_ifs <;> omega
      · simp only [Edge, grid, k, true_and]; split_ifs <;> omega
      · simp only [d, veq, grid, k]; split_ifs <;> omega
    have := congrArg V.x e
    change b.x - 1 = b.x - 2 at this
    omega

def swap (j : ℤ) (a : V) : V := ⟨a.x, j, 1 - a.e, by have := a.hi; omega, by have := a.lo; omega⟩

theorem swap_swap (a : V) (i j : ℤ) (ha : a ∈ row i) : swap i (swap j a) = a := by
  change a.y = i at ha
  simp [veq, swap, ha]

def matchRows (i j : ℤ) : row i ≃ row j where
  toFun a := ⟨swap j a.val, rfl⟩
  invFun b := ⟨swap i b.val, rfl⟩
  left_inv a := Subtype.ext (swap_swap _ i j a.property)
  right_inv b := Subtype.ext (swap_swap _ j i b.property)

theorem parallel (i j : ℤ) (h : i ≠ j) : Weak (row i) (row j) ∧ Strong (row i) (row j) := by
  constructor
  · exact Set.disjoint_left.mpr fun a hi hj => h
      ((show a.y = i from hi).symm.trans (show a.y = j from hj))
  · refine ⟨(i-j).natAbs + 1, matchRows i j, ?_⟩
    rintro ⟨a,ha⟩
    change Distance a (swap j a) _
    change a.y = i at ha
    have hd : d a (swap j a) = (i-j).natAbs + 1 := by
      have := a.lo
      have := a.hi
      simp only [d, veq, swap, true_and, ha]
      split_ifs <;> omega
    rw [← hd]
    exact distance _ _

theorem extend {s : Set V} (inf : s.Infinite) (cs : Clique s) :
    ∃ t, Line t ∧ s ⊆ t := by
  obtain ⟨m,sm,hm⟩ := zorn_subset_nonempty {u | Clique u} (by
    intro c hc hn _
    refine ⟨⋃₀ c, ?_, fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro a ha b hb
    obtain ⟨u,hu,au⟩ := Set.mem_sUnion.mp ha
    obtain ⟨v,hv,bv⟩ := Set.mem_sUnion.mp hb
    rcases hn.total hu hv with h|h
    · exact (show Clique v from hc hv) a (h au) b bv
    · exact (show Clique u from hc hu) a au b (h bv)) s cs
  exact ⟨m, ⟨inf.mono sm, hm⟩, sm⟩

theorem column (i j : ℤ) (hi : i = 0 ∨ i = 1) :
    ∃ s, Line s ∧ (∀ k, grid i k ∈ s) ∧ ear 0 j ∈ s := by
  let t : Set V := {a | (a.e = 0 ∧ a.x = i) ∨ a = ear 0 j}
  have inf : t.Infinite := Set.infinite_of_injective_forall_mem
    (f := grid i) (fun _ _ h => congrArg V.y h) (fun _ => Or.inl ⟨rfl,rfl⟩)
  have ct : Clique t := by
    intro a ha b hb
    apply straight
    simp only [t, Set.mem_ofPred_eq, veq, ear] at ha hb
    unfold Good
    omega
  obtain ⟨s,hs,ts⟩ := extend inf ct
  exact ⟨s,hs,fun _ => ts (Or.inl ⟨rfl,rfl⟩),ts (Or.inr rfl)⟩

theorem blocked {R : Set V → Set V → Prop} (p : R (row 0) (row 1)) :
    ¬Drawable R := by
  rintro ⟨L,inc,meet,sep⟩
  obtain ⟨u,hu,gu,eu⟩ := column 0 0 (.inl rfl)
  obtain ⟨v,hv,gv,ev⟩ := column 1 0 (.inr rfl)
  have extra (i : ℤ) (hi : i = 0 ∨ i = 1) (s : Set V) (hs : Line s)
      (gs : ∀ k, grid i k ∈ s) : ear 0 1 ∈ L s := by
    obtain ⟨t,ht,gt,et⟩ := column i 1 hi
    have eq := meet s t hs ht (grid i 0) (grid i 1) (by simp [veq,grid])
      (inc _ hs (gs 0)) (inc _ ht (gt 0)) (inc _ hs (gs 1)) (inc _ ht (gt 1))
    rw [eq]
    exact inc _ ht et
  have eq := meet u v hu hv (ear 0 0) (ear 0 1) (by decide)
    (inc _ hu eu) (inc _ hv ev) (extra 0 (.inl rfl) _ hu gu) (extra 1 (.inr rfl) _ hv gv)
  have coincide (j : ℤ) : L (row j) = L u := by
    apply meet _ _ (rowLine j) hu (grid 0 j) (grid 1 j) (by simp [veq,grid])
    · exact inc _ (rowLine j) rfl
    · exact inc _ hu (gu j)
    · exact inc _ (rowLine j) rfl
    · rw [eq]
      exact inc _ hv (gv j)
  have diff : row 0 ≠ row 1 := by
    intro e
    have a : grid 0 0 ∈ row 1 := e ▸ (show grid 0 0 ∈ row 0 from rfl)
    exact (by decide : (0:ℤ) ≠ 1) a
  have dis := sep _ _ (rowLine 0) (rowLine 1) diff p
  rw [coincide 0, coincide 1] at dis
  exact Set.disjoint_left.mp dis (inc _ hu eu) (inc _ hu eu)

end OMA.P_mo_46930

open OMA.P_mo_46930

theorem OMA.solution : type_of% @OMA.S_mo_46930.main := by
  exact ⟨distance, rowLine, parallel, blocked (parallel 0 1 (by decide)).1,
    blocked (parallel 0 1 (by decide)).2⟩
