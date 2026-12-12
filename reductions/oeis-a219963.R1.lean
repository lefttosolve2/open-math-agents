import OMAStatements.S_oeis_a219963

/-!
The common ceiling target for this quartic parametrization is linear.
With t = m^2 - 12 and X = t^2+t-7, the two ceiling orbits meet at
216*m after four steps on the left and three on the right. A separate
two-step inverse construction proves that the parameter set selected
by a bounded ceiling test is infinite.

On this parameter set we ask for two one-variable floor hit rates and
a one-sided correlation inequality. All three are open. Only finite
orbits are involved in the estimates, with an explicit horizon m.
-/
namespace OMA.R_oeis_a219963_R1
open OMA.S_oeis_a219963 Function Finset

lemma cStep {x a b : ℕ} (h : x + b = a^2) (hb : 0 < b) (ha : b+1 < 2*a) :
    gCeil x = a*b := by
  obtain _|a := a
  · omega
  have he : a = Nat.sqrt x := Nat.eq_sqrt.mpr (by constructor <;> nlinarith)
  have hc : csqrt x = a+1 := by
    unfold csqrt
    rw [← he, if_neg (by nlinarith : a*a ≠ x)]
  unfold gCeil
  rw [hc, ← h, Nat.add_sub_cancel_left]

lemma fStep {x a b : ℕ} (h : x = a^2 + b) (hb : b ≤ 2*a) :
    gFloor x = a*b := by
  have he : a = Nat.sqrt x := Nat.eq_sqrt.mpr (by constructor <;> nlinarith)
  unfold gFloor
  rw [← he, h, Nat.add_sub_cancel_left]

theorem merge {m : ℕ} (hm : 13 ≤ m) :
    let t := m^2 - 12
    let x := t^2 + t - 7
    gCeil^[4] x = 216*m ∧ gCeil^[3] (x+1) = 216*m ∧
    gFloor^[3] x = (t-11)*(2*t-57) ∧ gFloor^[2] (x+1) = (t-4)*(2*t-16) := by
  have h : 157 ≤ m^2-12 := by
    have : 169 ≤ m^2 := by nlinarith
    omega
  dsimp only
  set t := m^2-12
  have he : t+12 = m^2 := by unfold t; omega
  set x := t^2+t-7
  have hx : x+7 = t^2+t := by unfold x; omega
  have c1 : gCeil x = (t+1)*(t+8) := cStep (by nlinarith) (by omega) (by omega)
  have c2 : gCeil ((t+1)*(t+8)) = (t+5)*(t+17) := cStep (by ring) (by omega) (by omega)
  have c3 : gCeil ((t+5)*(t+17)) = (t+11)*36 := cStep (by ring) (by omega) (by omega)
  have c4 : gCeil ((t+11)*36) = (6*m)*36 := cStep (by nlinarith) (by omega) (by omega)
  have d1 : gCeil (x+1) = (t+1)*(t+7) := cStep (by nlinarith) (by omega) (by omega)
  have d2 : gCeil ((t+1)*(t+7)) = (t+4)*9 := cStep (by ring) (by omega) (by omega)
  have d3 : gCeil ((t+4)*9) = (3*m)*72 := cStep (by nlinarith) (by omega) (by omega)
  have f1 : gFloor x = t*(t-7) := fStep (by omega) (by omega)
  have f2 : gFloor (t*(t-7)) = (t-4)*(t-16) := fStep (by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 16 ≤ t by omega)
    rw [hu, show 16+u-7 = u+9 by omega, show 16+u-4=u+12 by omega,
      show 16+u-16=u by omega]
    ring) (by omega)
  have f3 : gFloor ((t-4)*(t-16)) = (t-11)*(2*t-57) := fStep (by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 30 ≤ t by omega)
    rw [hu, show 30+u-4 = u+26 by omega, show 30+u-16=u+14 by omega,
      show 30+u-11=u+19 by omega, show 2*(30+u)-57=2*u+3 by omega]
    ring) (by omega)
  have f4 : gFloor (x+1) = t*(t-6) := fStep (by omega) (by omega)
  have f5 : gFloor (t*(t-6)) = (t-4)*(2*t-16) := fStep (by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 16 ≤ t by omega)
    rw [hu, show 16+u-6 = u+10 by omega, show 16+u-4=u+12 by omega,
      show 2*(16+u)-16=2*u+16 by omega]
    ring) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change gCeil (gCeil (gCeil (gCeil x))) = _
    rw [c1,c2,c3,c4]
    ring
  · change gCeil (gCeil (gCeil (x+1))) = _
    rw [d1,d2,d3]
    ring
  · change gFloor (gFloor (gFloor x)) = _
    rw [f1,f2,f3]
  · change gFloor (gFloor (x+1)) = _
    rw [f4,f5]

lemma cycle {f : ℕ → ℕ} (h0 : f 0 = 0)
    {x y a b : ℕ} (hb : 0 < b) (hy : y ≠ 0) (h : f^[a] x = y)
    (c : f^[b] y = y) : ∀ k, f^[k] x ≠ 0 := by
  intro k hk
  have hh : f^[k*b+a] x = y := by
    rw [iterate_add_apply, h, Nat.mul_comm k b, iterate_mul, iterate_fixed c]
  have hl : k ≤ k*b+a := Nat.le_trans (Nat.le_mul_of_pos_right k hb) (Nat.le_add_right _ _)
  have he : k*b+a = (k*b+a-k) + k := (Nat.sub_add_cancel hl).symm
  rw [he, iterate_add_apply, hk, iterate_fixed h0] at hh
  exact hy hh.symm

/-- Repeatedly taking y to y^2-1 twice preserves the factor 216. -/
lemma nextSeed {m : ℕ} (hm : 13 ≤ m) :
    ∃ n : ℕ, m+2 ≤ n ∧ gCeil^[2] (216*n) = 216*m := by
  let y := 216*m
  let z := y^2-1
  have hy : 100 ≤ y := by unfold y; omega
  have hz : z+1=y^2 := Nat.sub_add_cancel (by nlinarith)
  have hz' : y+100 ≤ z := by nlinarith
  have hd : 216 ∣ z^2-1 := by
    refine ⟨216*m^2*(y^2-2), ?_⟩
    have hh : y^2 = 216*(216*m^2) := by unfold y; ring
    have hh' : y^2-2+2 = y^2 := by omega
    have hl : z^2 = y^2*(y^2-2)+1 := by
      rw [← hz, show z+1-2 = z-1 by omega]
      nlinarith [congrArg (fun w : ℕ => (z+1)*w) (Nat.sub_add_cancel (show 1 ≤ z by omega))]
    rw [hl, Nat.add_sub_cancel, ← mul_assoc, ← hh]
  obtain ⟨n, hn⟩ := hd
  have he : 216*n+1 = z^2 := by rw [← hn, Nat.sub_add_cancel (by nlinarith)]
  refine ⟨n, ?_, ?_⟩
  · have : y+500 ≤ 216*n := by nlinarith
    unfold y at this
    omega
  · change gCeil (gCeil (216*n)) = y
    rw [cStep he (by decide) (by omega), mul_one, cStep hz (by decide) (by omega), mul_one]

open scoped Classical

/-- The ceiling filter is infinite independently of the floor dynamics. -/
theorem seeds :
    Set.Infinite {m : ℕ | 13 ≤ m ∧
      ∃ k ≤ m, gCeil^[k] (216*m) = 5832 ∨ gCeil^[k] (216*m) = 71785} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  induction b with
  | zero =>
    exact ⟨18, ⟨by decide, 2, by decide, Or.inl (by decide +kernel)⟩, by decide⟩
  | succ b ih =>
    obtain ⟨m, ⟨hm,k,hk,h⟩, hbm⟩ := ih
    obtain ⟨n,hn,he⟩ := nextSeed hm
    refine ⟨n, ⟨by omega, k+2, by omega, ?_⟩, by omega⟩
    rw [iterate_add_apply, he]
    exact h

lemma large_prefix (P : ℕ → Prop) [DecidablePred P] (h : Set.Infinite {m | P m})
    (c M : ℕ) : ∃ n ≥ M, c ≤ ((range (n+1)).filter P).card := by
  induction c with
  | zero => exact ⟨M, le_rfl, Nat.zero_le _⟩
  | succ c ih =>
    obtain ⟨n,hn,hc⟩ := ih
    obtain ⟨m,hm,hgt⟩ := h.exists_gt n
    refine ⟨m, by omega, Nat.succ_le_of_lt (hc.trans_lt (card_lt_card ?_))⟩
    refine ⟨filter_subset_filter _ (range_mono (by omega)), fun hsub => ?_⟩
    have := mem_range.mp (mem_filter.mp
      (hsub (mem_filter.mpr ⟨mem_range.mpr (by omega : m < m+1),hm⟩))).1
    omega

lemma many (P U V : ℕ → Prop) [DecidablePred P] [DecidablePred U] [DecidablePred V]
    (hp : Set.Infinite {m | P m})
    (hu : ∃ M : ℕ, ∀ n ≥ M, let S := (range (n+1)).filter P
      S.card ≤ 100 * (S.filter U).card)
    (hv : ∃ M : ℕ, ∀ n ≥ M, let S := (range (n+1)).filter P
      S.card ≤ 100 * (S.filter V).card)
    (hc : ∃ M : ℕ, ∀ n ≥ M, let S := (range (n+1)).filter P
      (S.filter U).card * (S.filter V).card ≤
        3 * S.card * ((S.filter U).filter V).card) :
    ∀ b : ℕ, ∃ m > b, P m ∧ U m ∧ V m := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hk⟩ := hc
  intro b
  obtain ⟨n,hn,hs⟩ := large_prefix P hp (30000*(b+1)+1) (i+j+k)
  specialize hi n (by omega)
  specialize hj n (by omega)
  specialize hk n (by omega)
  let S := (range (n+1)).filter P
  have h1 : S.card ≤ 100 * (S.filter U).card := hi
  have h2 : S.card ≤ 100 * (S.filter V).card := hj
  have h3 : (S.filter U).card * (S.filter V).card ≤
        3 * S.card * ((S.filter U).filter V).card := hk
  have h4 : 30000*(b+1)+1 ≤ S.card := hs
  have ht : (range (b+1)).card < ((S.filter U).filter V).card := by
    rw [card_range]
    by_contra! h
    have h5 := h3.trans (Nat.mul_le_mul_left (3*S.card) h)
    have h6 := Nat.mul_le_mul h1 h2
    have h7 := Nat.mul_le_mul_left S.card h4
    nlinarith only [h5,h6,h7, show 0 < S.card by omega]
  obtain ⟨m,hm,hgt⟩ := exists_mem_notMem_of_card_lt_card ht
  simp only [S, mem_filter] at hm
  exact ⟨m, by simp only [mem_range] at hgt; omega, hm.1.1.2, hm.1.2, hm.2⟩

/-- Lower hit rate on the left quartic. -/
def H1 : Prop :=
  let P := fun m : ℕ => 13 ≤ m ∧
    ∃ k ≤ m, gCeil^[k] (216*m) = 5832 ∨ gCeil^[k] (216*m) = 71785
  let U := fun m : ℕ =>
    let t := m^2-12
    let x := (t-11)*(2*t-57)
    ∃ k ≤ m, gFloor^[k] x = 8 ∨ gFloor^[k] x = 1927
  ∃ M : ℕ, ∀ n ≥ M, let S := (range (n+1)).filter P
    S.card ≤ 100 * (S.filter U).card

/-- Lower hit rate on the right quartic. -/
def H2 : Prop :=
  let P := fun m : ℕ => 13 ≤ m ∧
    ∃ k ≤ m, gCeil^[k] (216*m) = 5832 ∨ gCeil^[k] (216*m) = 71785
  let V := fun m : ℕ =>
    let t := m^2-12
    let x := (t-4)*(2*t-16)
    ∃ k ≤ m, gFloor^[k] x = 8 ∨ gFloor^[k] x = 1927
  ∃ M : ℕ, ∀ n ≥ M, let S := (range (n+1)).filter P
    S.card ≤ 100 * (S.filter V).card

/-- The joint frequency is eventually at least one third of the product. -/
def H3 : Prop :=
  let P := fun m : ℕ => 13 ≤ m ∧
    ∃ k ≤ m, gCeil^[k] (216*m) = 5832 ∨ gCeil^[k] (216*m) = 71785
  let U := fun m : ℕ =>
    let t := m^2-12
    let x := (t-11)*(2*t-57)
    ∃ k ≤ m, gFloor^[k] x = 8 ∨ gFloor^[k] x = 1927
  let V := fun m : ℕ =>
    let t := m^2-12
    let x := (t-4)*(2*t-16)
    ∃ k ≤ m, gFloor^[k] x = 8 ∨ gFloor^[k] x = 1927
  ∃ M : ℕ, ∀ n ≥ M, let S := (range (n+1)).filter P
    (S.filter U).card * (S.filter V).card ≤
      3 * S.card * ((S.filter U).filter V).card

lemma fsafe {x a : ℕ} (h : gFloor^[a] x = 8 ∨ gFloor^[a] x = 1927) :
    ∀ k, gFloor^[k] x ≠ 0 := by
  rcases h with h|h
  · exact cycle (b := 1) (by decide +kernel) (by decide) (by decide) h (by decide +kernel)
  · exact cycle (b := 6) (by decide +kernel) (by decide) (by decide) h (by decide +kernel)

set_option maxHeartbeats 3200000 in
lemma csafe {x a : ℕ} (h : gCeil^[a] x = 5832 ∨ gCeil^[a] x = 71785) :
    ∀ k, gCeil^[k] x ≠ 0 := by
  rcases h with h|h
  · exact cycle (b := 6) (by decide +kernel) (by decide) (by decide) h (by decide +kernel)
  · exact cycle (b := 38) (by decide +kernel) (by decide) (by decide) h (by decide +kernel)

lemma avoid {f : ℕ → ℕ} (h0 : f 0 = 0)
    {x y a : ℕ} (h : f^[a] x = y) (hy : ∀ k, f^[k] y ≠ 0) : ∀ k, f^[k] x ≠ 0 := by
  intro k hk
  apply hy k
  rw [← h, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hk, iterate_fixed h0]

/-- Infinitely many adjacent pairs coalesce quickly in the ceiling dynamics
and their common tail avoids zero forever. -/
theorem coalescentPairs :
    Set.Infinite {x : ℕ | gCeil^[4] x = gCeil^[3] (x+1) ∧
       (∀ k, gCeil^[k] x ≠ 0) ∧ (∀ k, gCeil^[k] (x+1) ≠ 0)} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨m, ⟨hm,i,_,hi⟩, hb⟩ := seeds.exists_gt b
  obtain ⟨h41,h32,_⟩ := merge hm
  let t := m^2-12
  refine ⟨t^2+t-7, ⟨h41.trans h32.symm,
    avoid (by decide +kernel) h41 (csafe hi), avoid (by decide +kernel) h32 (csafe hi)⟩, ?_⟩
  have : m+19 ≤ m^2 := by nlinarith
  unfold t
  omega

/- A simultaneous hit from the coalescence family, with m = 12720. -/
set_option maxHeartbeats 3200000 in
theorem example_pair :
    inA219963 26178718521196925 ∧ inA219963 26178718521196926 := by
  have hx : gFloor^[136] 26178718521196925 = 8 := by decide +kernel
  have hy : gFloor^[153] 26178718521196926 = 8 := by decide +kernel
  have hc : gCeil^[44] (216*12720) = 71785 := by decide +kernel
  obtain ⟨h41,h32,_⟩ := merge (m := 12720) (by decide)
  exact ⟨⟨fsafe (Or.inl hx), avoid (by decide +kernel) h41 (csafe (Or.inr hc))⟩,
    ⟨fsafe (Or.inl hy), avoid (by decide +kernel) h32 (csafe (Or.inr hc))⟩⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a219963.main := by
  intro h1 h2 h3
  let P := fun m : ℕ => 13 ≤ m ∧
    ∃ k ≤ m, gCeil^[k] (216*m) = 5832 ∨ gCeil^[k] (216*m) = 71785
  let U := fun m : ℕ =>
    let t := m^2-12
    let x := (t-11)*(2*t-57)
    ∃ k ≤ m, gFloor^[k] x = 8 ∨ gFloor^[k] x = 1927
  let V := fun m : ℕ =>
    let t := m^2-12
    let x := (t-4)*(2*t-16)
    ∃ k ≤ m, gFloor^[k] x = 8 ∨ gFloor^[k] x = 1927
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨m, hb, ⟨hm,i,_,hi⟩, ⟨j,_,hj⟩, ⟨k,_,hk⟩⟩ := many P U V seeds h1 h2 h3 b
  obtain ⟨h41,h32,h31,h22⟩ := merge hm
  let t := m^2-12
  refine ⟨t^2+t-7, ⟨⟨avoid (by decide +kernel) h31 (fsafe hj),
    avoid (by decide +kernel) h41 (csafe hi)⟩,
    ⟨avoid (by decide +kernel) h22 (fsafe hk), avoid (by decide +kernel) h32 (csafe hi)⟩⟩, ?_⟩
  have : m+19 ≤ m^2 := by nlinarith
  unfold t
  omega

end OMA.R_oeis_a219963_R1
