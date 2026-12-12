import OMAStatements.S_oeis_a315511

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/857317f8ff235edc167ac585df4013b58ff6970c/proofs/oeis-a315511.lean
-- The potential-to-distance lemma and the coefficient argument are adapted
-- from the LTS Wiki proof of Chai Wah Wu's conjectures for Gal.4.139.3.

namespace OMA.S_oeis_a315511.Rows

abbrev V := ℤ × ℤ × Fin 7
abbrev Point := ℤ × ℤ
abbrev Edge := Fin 7 × Fin 7 × ℤ × ℤ

/- Reading the seven types in the order 1,3,5,6,4,2,0 gives horizontal rows.
The offsets put the origin in row zero and align the vertical edges. -/
def slot : Fin 7 → Fin 7 := ![6, 0, 5, 1, 4, 2, 3]
def kind : Fin 7 → Fin 7 := ![1, 3, 5, 6, 4, 2, 0]
def offset : Fin 7 → ℤ := ![2, 0, 2, 0, 2, 1, 1]

def pos (v : V) : Point :=
  ((-7) * v.2.1 + (slot v.2.2).val - 1, v.1 - 3 * v.2.1 + offset v.2.2)

def idx (h : ℤ) : Fin 7 := ⟨((h + 1) % 7).toNat, by omega⟩

lemma idx_pos (v : V) : idx (pos v).1 = slot v.2.2 := by
  apply Fin.ext
  simp only [idx, pos]
  omega

lemma pos_inj : Function.Injective pos := by
  rintro ⟨x,y,s⟩ ⟨a,b,t⟩ h
  have he : slot s = slot t := by
    rw [← show idx (pos (x,y,s)).1 = slot s from idx_pos _,
      ← show idx (pos (a,b,t)).1 = slot t from idx_pos _, h]
  have inv : ∀ i : Fin 7, kind (slot i) = i := by decide
  have st := congrArg kind he
  rw [inv, inv] at st
  subst t
  simp only [pos, Prod.mk.injEq] at h ⊢
  exact ⟨by omega, by omega, True.intro⟩

def back (p : Point) : V :=
  let y := -((p.1 + 1) / 7)
  let t := kind (idx p.1)
  (p.2 + 3*y - offset t, y, t)

lemma pos_back (p : Point) : pos (back p) = p := by
  have inv : ∀ i : Fin 7, slot (kind i) = i := by decide
  rcases p with ⟨h,z⟩
  simp only [pos, back, inv, Prod.mk.injEq, idx]
  omega

lemma back_inj : Function.Injective back :=
  Function.LeftInverse.injective pos_back

/-- The horizontal spread of shortest paths between row zero and row h,
signed according to the direction away from the origin. -/
def width (h : ℤ) := h - (h + 3) / 7 - (h + 1) / 7

lemma width_sign (h : ℤ) : (0 ≤ h → 0 ≤ width h) ∧ (h ≤ 0 → width h ≤ 0) := by
  unfold width
  omega

/-- Only two of the seven transitions lack a diagonal edge. -/
lemma width_jump (h : ℤ) : width (h + 1) - width h =
    if (idx h).val = 4 ∨ (idx h).val = 6 then 0 else 1 := by
  by_cases t : (idx h).val = 4 ∨ (idx h).val = 6
  · rw [if_pos t]
    simp only [idx, width] at *
    omega
  · rw [if_neg t]
    simp only [idx, width] at *
    omega

lemma width_step (h : ℤ) : width h ≤ width (h + 1) ∧ width (h + 1) ≤ width h + 1 := by
  have hw := width_jump h
  split at hw <;> omega

def forward (p q : Point) : Prop :=
  (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
  (q.1 = p.1 + 1 ∧ (q.2 = p.2 ∨ q.2 = p.2 + (width q.1 - width p.1)))

def steps (s : Fin 7) : List Point :=
  [(0,1), (1,0), (1, if (slot s).val = 4 ∨ (slot s).val = 6 then 0 else 1)]

def shift (e : Edge) : Point :=
  ((-7) * e.2.2.2 + (slot e.2.1).val - (slot e.1).val,
    e.2.2.1 - 3 * e.2.2.2 + offset e.2.1 - offset e.1)

lemma edge_steps : ∀ e ∈ E, shift e ∈ steps e.1 ∨
    (-(shift e).1, -(shift e).2) ∈ steps e.2.1 := by decide +kernel

lemma steps_edge : ∀ s : Fin 7, ∀ d ∈ steps s,
    ∃ e ∈ E, e.1 = s ∧ shift e = d := by decide +kernel

def diff (p q : Point) : Point := (q.1 - p.1, q.2 - p.2)

lemma forward_iff (u v : V) :
    forward (pos u) (pos v) ↔ diff (pos u) (pos v) ∈ steps u.2.2 := by
  simp only [forward, diff, steps, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  by_cases hy : (pos v).1 = (pos u).1 + 1
  · have hd := width_jump (pos u).1
    rw [idx_pos, ← hy] at hd
    rw [hd]
    omega
  · omega

lemma shift_eq (x y : ℤ) (e : Edge) :
    diff (pos (x,y,e.1)) (pos (x+e.2.2.1,y+e.2.2.2,e.2.1)) = shift e := by
  simp only [diff, pos, shift, Prod.mk.injEq]
  omega

lemma orient (u v : V) (h : R u v) :
    forward (pos u) (pos v) ∨ forward (pos v) (pos u) := by
  rcases u with ⟨x,y,s⟩
  rcases v with ⟨a,b,t⟩
  obtain ⟨e, he, hs, ht, hx, hy⟩ := h
  simp only at hs ht hx hy
  subst s t a b
  rw [forward_iff, forward_iff, shift_eq]
  have rev (p q : Point) : diff q p = (-(diff p q).1, -(diff p q).2) := by
    simp only [diff, Prod.mk.injEq]
    omega
  rw [rev, shift_eq]
  exact edge_steps e he

lemma adj_forward {u v : V} (h : forward (pos u) (pos v)) : G.Adj u v := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ?_⟩
  · rintro rfl
    unfold forward at h
    omega
  · obtain ⟨e, he, hs, hδ⟩ := steps_edge _ _ ((forward_iff u v).mp h)
    rcases u with ⟨x,y,s⟩
    change e.1 = s at hs
    subst s
    have hv : v = (x+e.2.2.1,y+e.2.2.2,e.2.1) := by
      apply pos_inj
      rw [← shift_eq x y e] at hδ
      simp only [diff, Prod.mk.injEq] at hδ
      exact Prod.ext (by omega) (by omega)
    subst v
    exact ⟨e, he, rfl, rfl, rfl, rfl⟩

def height (h : ℤ) := max h (-h)
def lo (h : ℤ) := min 0 (width h)
def hi (h : ℤ) := max 0 (width h)

/-- Reach row h in |h| steps, then pay only for horizontal displacement
outside the interval reached by those shortest vertical paths. -/
def cost (p : Point) : ℤ :=
  height p.1 + max 0 (max (lo p.1 - p.2) (p.2 - hi p.1))

lemma nonneg (p : Point) : 0 ≤ cost p := by
  unfold cost height
  omega

lemma cost_lip {p q : Point} (h : forward p q) :
    cost q ≤ cost p + 1 ∧ cost p ≤ cost q + 1 := by
  unfold forward at h
  have sw : width p.1 ≤ width q.1 ∧ width q.1 ≤ width p.1 + 1 := by
    rcases h with ⟨he, -⟩ | ⟨he, -⟩
    · rw [he]
      omega
    · rw [he]
      exact width_step _
  have sp := width_sign p.1
  have sq := width_sign q.1
  have same : q.1 = p.1 → width q.1 = width p.1 := congrArg width
  have h₀ : height q.1 ≤ height p.1 + 1 ∧ height p.1 ≤ height q.1 + 1 := by
    unfold height
    omega
  have h₁ : height q.1 + lo q.1 - q.2 ≤ height p.1 + lo p.1 - p.2 + 1 ∧
      height p.1 + lo p.1 - p.2 ≤ height q.1 + lo q.1 - q.2 + 1 := by
    clear h₀
    unfold height lo
    omega
  have h₂ : height q.1 + q.2 - hi q.1 ≤ height p.1 + p.2 - hi p.1 + 1 ∧
      height p.1 + p.2 - hi p.1 ≤ height q.1 + q.2 - hi q.1 + 1 := by
    clear h₀ h₁
    unfold height hi
    omega
  clear h sw sp sq same
  unfold cost
  omega

lemma inside (h z : ℤ) (a : lo h ≤ z) (b : z ≤ hi h) : cost (h,z) = height h := by
  simp only [cost]
  omega

lemma descent (p : Point) (ne : p ≠ (0,0)) :
    ∃ q, (forward p q ∨ forward q p) ∧ cost q + 1 = cost p := by
  rcases p with ⟨h,z⟩
  have ord : lo h ≤ hi h := by unfold lo hi; omega
  by_cases left : z < lo h
  · refine ⟨(h,z+1), Or.inl (Or.inl ⟨rfl,rfl⟩), ?_⟩
    simp only [cost]
    omega
  by_cases right : hi h < z
  · refine ⟨(h,z-1), Or.inr (Or.inl ⟨rfl,by simp⟩), ?_⟩
    simp only [cost]
    omega
  rw [inside h z (by omega) (by omega)]
  clear ord
  have nz : ¬ (h = 0 ∧ z = 0) := fun e => ne (Prod.ext e.1 e.2)
  simp only [lo, hi] at left right
  have sh := width_sign h
  by_cases posh : 0 < h
  · let t := min z (width (h-1))
    have sw := width_step (h-1)
    rw [sub_add_cancel] at sw
    have prev := (width_sign (h-1)).1 (by omega)
    refine ⟨(h-1,t), Or.inr (Or.inr ⟨by simp, ?_⟩), ?_⟩
    · simp only [t]
      omega
    · rw [inside]
      · unfold height
        omega
      · unfold lo t
        omega
      · unfold hi t
        omega
  · let t := max z (width (h+1))
    have sw := width_step h
    have nextw := (width_sign (h+1)).2 (by omega)
    refine ⟨(h+1,t), Or.inl (Or.inr ⟨rfl, ?_⟩), ?_⟩
    · simp only [t]
      omega
    · rw [inside]
      · unfold height
        omega
      · unfold lo t
        omega
      · unfold hi t
        omega

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

lemma dist_eq (v : V) : G.dist v0 v = (cost (pos v)).toNat := by
  apply dist_eq_of_potential G v0 (fun u => (cost (pos u)).toNat)
  · decide
  · intro u w h
    rw [G, SimpleGraph.fromRel_adj] at h
    have hs : forward (pos u) (pos w) ∨ forward (pos w) (pos u) :=
      h.2.elim (orient u w) (fun hr => (orient w u hr).symm)
    change (cost (pos w)).toNat ≤ (cost (pos u)).toNat + 1
    rcases hs with ha | ha
    · have := cost_lip ha
      omega
    · have := cost_lip ha
      omega
  · intro u hu
    have hne : pos u ≠ (0,0) := fun he => hu (pos_inj (he.trans (show (0,0) = pos v0 by decide)))
    obtain ⟨q,hq,e⟩ := descent _ hne
    refine ⟨back q, ?_, ?_⟩
    · rw [← pos_back q] at hq
      exact hq.elim adj_forward (fun hh => (adj_forward hh).symm)
    · rw [pos_back]
      have := nonneg q
      omega

open Finset

def row (h : ℤ) (s : Finset ℤ) : Finset Point :=
  s.image fun z => (h,z)

lemma row_mem (p : Point) (h : ℤ) (s : Finset ℤ) :
    p ∈ row h s ↔ p.1 = h ∧ p.2 ∈ s := by
  rw [row, mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨rfl,hz⟩
  · rintro ⟨he,hz⟩
    exact ⟨p.2,hz,Prod.ext he.symm rfl⟩

lemma row_card (h : ℤ) (s : Finset ℤ) : (row h s).card = s.card :=
  card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)

noncomputable def cap (h : ℤ) : Finset Point := row h (Icc (lo h) (hi h))

def sides (n h : ℤ) : Finset Point :=
  row h {lo h - (n - height h), hi h + (n - height h)}

noncomputable def middle (n : ℤ) : Finset Point := (Ioo (-n) n).biUnion (sides n)

noncomputable def shell (n : ℤ) := cap (-n) ∪ cap n ∪ middle n

lemma caps_mem (n : ℤ) (hn : 0 ≤ n) (p : Point) :
    p ∈ cap (-n) ∪ cap n ↔ height p.1 = n ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1 := by
  simp only [cap, mem_union, row_mem, mem_Icc, height]
  constructor
  · rintro (⟨he, hs⟩ | ⟨he, hs⟩) <;> rw [he] <;> exact ⟨by omega, hs⟩
  · rintro ⟨he, hs⟩
    rcases (show p.1 = -n ∨ p.1 = n by omega) with h | h
    · left
      rw [← h]
      exact ⟨rfl, hs⟩
    · right
      rw [← h]
      exact ⟨rfl, hs⟩

lemma middle_mem (n : ℤ) (p : Point) :
    p ∈ middle n ↔ height p.1 < n ∧
      (p.2 = lo p.1 - (n - height p.1) ∨ p.2 = hi p.1 + (n - height p.1)) := by
  simp only [middle, mem_biUnion, mem_Ioo, sides, row_mem, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hh, he, hz⟩
    rw [he]
    exact ⟨by unfold height; omega, hz⟩
  · rintro ⟨hh, hz⟩
    unfold height at hh
    exact ⟨p.1, by omega, rfl, hz⟩

lemma shell_mem (n : ℤ) (hn : 0 ≤ n) (p : Point) :
    p ∈ shell n ↔ cost p = n := by
  rw [shell, mem_union, caps_mem n hn, middle_mem]
  have h : lo p.1 ≤ hi p.1 := by unfold lo hi; omega
  unfold cost
  omega

lemma sphere_card (n : ℕ) : a n = (shell n).card := by
  have he : {v : V | G.dist v0 v = n} = ↑((shell n).image back) := by
    ext v
    rw [mem_coe, mem_image]
    change G.dist v0 v = n ↔ _
    rw [dist_eq]
    constructor
    · intro h
      refine ⟨pos v, (shell_mem n (by omega) _).mpr ?_, pos_inj (pos_back _)⟩
      have := nonneg (pos v)
      omega
    · rintro ⟨p,hp,rfl⟩
      rw [pos_back, (shell_mem n (by omega) p).mp hp]
      simp
  rw [a, he, Set.ncard_coe_finset, card_image_of_injective _ back_inj]

/-- Each row strictly between the two extreme rows contributes two points. -/
lemma middle_card (n : ℤ) : (middle n).card = (Ioo (-n) n).card * 2 := by
  have two : ∀ h ∈ Ioo (-n) n, (sides n h).card = 2 := by
    intro h hh
    obtain ⟨ha,hb⟩ := mem_Ioo.mp hh
    have hle : lo h ≤ hi h := by unfold lo hi; omega
    rw [sides, row_card, card_pair]
    unfold height
    omega
  unfold middle
  rw [card_biUnion]
  · rw [sum_congr rfl two, sum_const, smul_eq_mul]
  · intro h _ k _ hne
    apply disjoint_left.mpr
    intro p hh hk
    exact hne (((row_mem p _ _).mp hh).1.symm.trans ((row_mem p _ _).mp hk).1)

/-- The two extreme rows add their widths to the baseline of four points
per unit of radius. -/
def countAt (n : ℤ) := 4*n + width n - width (-n)

lemma shell_card (n : ℤ) (hn : 0 < n) : (shell n).card = (countAt n).toNat := by
  have d₁ : Disjoint (cap (-n)) (cap n) := by
    apply disjoint_left.mpr
    intro p ha hb
    have h₁ := ((row_mem p _ _).mp ha).1
    have h₂ := ((row_mem p _ _).mp hb).1
    omega
  have d₂ : Disjoint (cap (-n) ∪ cap n) (middle n) := by
    apply disjoint_left.mpr
    intro p ha hb
    exact ((middle_mem n p).mp hb).1.ne ((caps_mem n hn.le p).mp ha).1
  rw [shell, card_union_of_disjoint d₂, card_union_of_disjoint d₁, middle_card,
    cap, cap, row_card, row_card, Int.card_Icc, Int.card_Icc, Int.card_Ioo]
  have hp := (width_sign n).1 hn.le
  have hm := (width_sign (-n)).2 (by omega)
  unfold lo hi countAt
  omega

def b (n : ℕ) := if n = 0 then 1 else (countAt n).toNat

lemma a_eq_b (n : ℕ) : a n = b n := by
  rw [sphere_card]
  rcases eq_or_ne n 0 with rfl | hn
  · decide +kernel
  · rw [shell_card _ (by omega), b, if_neg hn]

lemma width_period (h : ℤ) : width (h+7) = width h + 5 := by
  have add7 (k : ℤ) : (k+7)/7 = k/7 + 1 := by omega
  unfold width
  rw [show h+7+3 = h+3+7 by omega, show h+7+1 = h+1+7 by omega, add7, add7]
  ring

lemma count_period (n : ℤ) : countAt (n+7) = countAt n + 38 := by
  have hm := width_period (-(n+7))
  rw [show -(n+7)+7 = -n by omega] at hm
  unfold countAt
  rw [width_period]
  omega

lemma b_step (n : ℕ) (hn : 0 < n) : b (n+7) = b n + 38 := by
  have h : 0 ≤ countAt n := by
    have hp := (width_sign n).1 (by omega)
    have hm := (width_sign (-(n : ℤ))).2 (by omega)
    unfold countAt
    omega
  simp only [b, if_neg hn.ne', if_neg (show n+7 ≠ 0 by omega),
    Nat.cast_add, Nat.cast_ofNat, count_period]
  omega

lemma b_recur (q : ℕ) : (b (q+9) : ℤ) = b (q+8) + b (q+2) - b (q+1) := by
  have ha : b (q+9) = b (q+2) + 38 := b_step (q+2) (by omega)
  have hb : b (q+8) = b (q+1) + 38 := b_step (q+1) (by omega)
  omega

lemma recur : ∀ n : ℕ, 8 < n → (a n : ℤ) = a (n-1) + a (n-7) - a (n-8) := by
  intro n hn
  obtain ⟨q,rfl⟩ : ∃ q, n = q + 9 := ⟨n - 9, by omega⟩
  simp only [a_eq_b, show q + 9 - 1 = q + 8 by omega, show q + 9 - 7 = q + 2 by omega,
    show q + 9 - 8 = q + 1 by omega]
  exact b_recur q

theorem gf_base : ∀ n : ℕ, n < 9 → 1 * (b n : ℤ) - 1 * (if 1 ≤ n then (b (n - 1) : ℤ) else 0) - 1 * (if 7 ≤ n then (b (n - 7) : ℤ) else 0) + 1 * (if 8 ≤ n then (b (n - 8) : ℤ) else 0) = (if n = 0 then (1 : ℤ) else 0) + (if n = 1 then (1 : ℤ) else 0) * 5 + (if n = 2 then (1 : ℤ) else 0) * 5 + (if n = 3 then (1 : ℤ) else 0) * 6 + (if n = 4 then (1 : ℤ) else 0) * 4 + (if n = 5 then (1 : ℤ) else 0) * 6 + (if n = 6 then (1 : ℤ) else 0) * 5 + (if n = 7 then (1 : ℤ) else 0) * 5 + (if n = 8 then (1 : ℤ) else 0) * 1 := by
  decide +kernel

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 8 - X ^ 7 - X + 1) =
      X ^ 8 + 5 * X ^ 7 + 5 * X ^ 6 + 6 * X ^ 5 + 4 * X ^ 4 + 6 * X ^ 3 + 5 * X ^ 2 + 5 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (X ^ 8 - X ^ 7 - X + 1) = C 1 * A - C 1 * (A * X ^ 1) - C 1 * (A * X ^ 7) + C 1 * (A * X ^ 8) := by
    simp only [map_one]
    ring
  have e2 : (X ^ 8 + 5 * X ^ 7 + 5 * X ^ 6 + 6 * X ^ 5 + 4 * X ^ 4 + 6 * X ^ 3 + 5 * X ^ 2 + 5 * X + 1 : ℚ⟦X⟧) = C 1 + X ^ 1 * C 5 + X ^ 2 * C 5 + X ^ 3 * C 6 + X ^ 4 * C 4 + X ^ 5 * C 6 + X ^ 6 * C 5 + X ^ 7 * C 5 + X ^ 8 * C 1 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow',
    coeff_C, hc]
  rcases Nat.lt_or_ge n 9 with hn | hn
  · have h := congrArg (fun z : ℤ => (z : ℚ)) (gf_base n hn)
    push_cast at h
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 9 := ⟨n - 9, by omega⟩
    have h : (b (q + 9) : ℤ) = b (q + 8) + b (q + 2) - b (q + 1) := b_recur (q + 0)
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 9 - 1 = q + 8 by omega, show q + 9 - 7 = q + 2 by omega, show q + 9 - 8 = q + 1 by omega, show 1 ≤ q + 9 by omega, show 7 ≤ q + 9 by omega, show 8 ≤ q + 9 by omega, show ¬ q + 9 = 0 by omega, show ¬ q + 9 = 1 by omega, show ¬ q + 9 = 2 by omega, show ¬ q + 9 = 3 by omega, show ¬ q + 9 = 4 by omega, show ¬ q + 9 = 5 by omega, show ¬ q + 9 = 6 by omega, show ¬ q + 9 = 7 by omega, show ¬ q + 9 = 8 by omega, if_true, if_false]
    linear_combination (1) * hq

end OMA.S_oeis_a315511.Rows

open OMA.S_oeis_a315511.Rows in
theorem OMA.solution : type_of% @OMA.S_oeis_a315511.main := ⟨gf, recur⟩
