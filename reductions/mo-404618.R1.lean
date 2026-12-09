import OMAStatements.S_mo_404618

-- Reduction mo-404618.R1 of Oscillator in Langton's ant
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: exchanging the ants and reversing each one (step back, turn around) is a time-reversing
-- involution of the two-ant dynamics (H2; the ants always stand on cells of opposite colour), and the
-- 180-degree rotation about (p + q - (0,1)) / 2 commutes with the dynamics (proved here). If at some
-- time m the ants have just exchanged cells along one edge (H1), the state at 2m is the rotated start,
-- the state at 4m is the start, so T divides 4m; coordinate parities give m odd and 4 dividing T
-- (proved here), hence T = 4 * odd. The same crossing argument was found independently in desk notes
-- by ilpoli.

namespace OMA.R_mo_404618_R1

open OMA.S_mo_404618

/-- Crossing: in every oscillator there is a time at which the ants have just exchanged their
cells along one edge (the first ant stands where the second one came from, facing the opposite
way). -/
def H1 : Prop :=
  ∀ p q : Cell, Odd (p.1 - q.1).natAbs → Even (p.2 - q.2).natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns p q t} T →
      ∃ m : ℕ, (step^[m] (initial p q)).first =
        ⟨(step^[m] (initial p q)).second.position - (step^[m] (initial p q)).second.direction,
          -(step^[m] (initial p q)).second.direction⟩

/-- Time reversibility: exchanging the two ants and reversing each of them (one cell back along
its direction, then turning around) conjugates `step` to its inverse, as long as the ants stand
on different cells. -/
def H2 : Prop :=
  ∀ s : Configuration, s.first.position ≠ s.second.position →
    step ⟨(step s).black,
        ⟨(step s).second.position - (step s).second.direction, -(step s).second.direction⟩,
        ⟨(step s).first.position - (step s).first.direction, -(step s).first.direction⟩⟩ =
      ⟨s.black, ⟨s.second.position - s.second.direction, -s.second.direction⟩,
        ⟨s.first.position - s.first.direction, -s.first.direction⟩⟩

lemma toggle_image (c : Cell) (B : Finset Cell) (p : Cell) :
    toggle (B.image (fun z => c - z)) (c - p) = (toggle B p).image (fun z => c - z) := by
  have hinj : Function.Injective (fun z : Cell => c - z) := fun u v huv => by
    simpa using huv
  have hmem : (c - p ∈ B.image (fun z => c - z)) ↔ p ∈ B := by
    simp
  unfold toggle
  by_cases h : p ∈ B
  · rw [if_pos (hmem.mpr h), if_pos h, Finset.image_erase hinj]
  · rw [if_neg (fun h' => h (hmem.mp h')), if_neg h, Finset.image_insert]

lemma move_rot (c : Cell) (B : Finset Cell) (a : Ant) :
    moveAnt (B.image (fun z => c - z)) ⟨c - a.position, -a.direction⟩ =
      ⟨c - (moveAnt B a).position, -(moveAnt B a).direction⟩ := by
  obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
  have hmem : ((c - (x, y)) ∈ B.image (fun z => c - z)) ↔ ((x, y) : Cell) ∈ B := by
    simp
  by_cases hb : ((x, y) : Cell) ∈ B
  · have := hmem.mpr hb
    obtain ⟨c1, c2⟩ := c
    simp only [moveAnt, Prod.mk_sub_mk, Prod.neg_mk] at *
    rw [if_pos this, if_pos hb]
    congr 1 <;> refine Prod.ext ?_ ?_ <;> (try simp) <;> ring
  · have : ¬ ((c - (x, y)) ∈ B.image (fun z => c - z)) := fun h' => hb (hmem.mp h')
    obtain ⟨c1, c2⟩ := c
    simp only [moveAnt, Prod.mk_sub_mk, Prod.neg_mk] at *
    rw [if_neg this, if_neg hb]
    congr 1 <;> refine Prod.ext ?_ ?_ <;> (try simp) <;> ring

section Rot

variable (rot : Cell → Configuration → Configuration)
  (hrot : ∀ c s, rot c s = ⟨s.black.image (fun z => c - z),
    ⟨c - s.first.position, -s.first.direction⟩, ⟨c - s.second.position, -s.second.direction⟩⟩)
include hrot

lemma step_rotC (c : Cell) (s : Configuration) : step (rot c s) = rot c (step s) := by
  rw [hrot, hrot]
  obtain ⟨B, a, b⟩ := s
  simp only [step]
  congr 1
  · rw [toggle_image, toggle_image]
  · exact move_rot c B a
  · exact move_rot c B b

lemma iterate_step_rotC (c : Cell) (n : ℕ) (s : Configuration) :
    step^[n] (rot c s) = rot c (step^[n] s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_rotC rot hrot, ih]

lemma rotC_rotC (c : Cell) (s : Configuration) : rot c (rot c s) = s := by
  rw [hrot, hrot]
  obtain ⟨B, ⟨x1, d1⟩, ⟨x2, d2⟩⟩ := s
  simp only [sub_sub_cancel, neg_neg, Finset.image_image]
  congr 1
  conv_rhs => rw [← Finset.image_id (s := B)]
  apply Finset.image_congr
  intro z _
  simp

end Rot

lemma par1 (t : ℕ) (u e : ℤ) (hu : u % 2 = ((t : ℤ) + 1) % 2)
    (he : e % 2 = ((t : ℤ) + 1) / 2 % 2) :
    (e + u) % 2 = ((t : ℤ) + 1 + 1) / 2 % 2 ∧ (e - u) % 2 = ((t : ℤ) + 1 + 1) / 2 % 2 := by
  rcases (by omega : (t:ℤ) % 4 = 0 ∨ (t:ℤ) % 4 = 1 ∨ (t:ℤ) % 4 = 2 ∨ (t:ℤ) % 4 = 3) with
    h | h | h | h <;>
  rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h6 | h6 <;>
  rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h7 | h7 <;>
  exact ⟨by omega, by omega⟩

lemma par2 (t : ℕ) (u e : ℤ) (hu : u % 2 = (t : ℤ) % 2)
    (he : e % 2 = (t : ℤ) / 2 % 2) :
    (e + u) % 2 = ((t : ℤ) + 1) / 2 % 2 ∧ (e - u) % 2 = ((t : ℤ) + 1) / 2 % 2 := by
  rcases (by omega : (t:ℤ) % 4 = 0 ∨ (t:ℤ) % 4 = 1 ∨ (t:ℤ) % 4 = 2 ∨ (t:ℤ) % 4 = 3) with
    h | h | h | h <;>
  rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h6 | h6 <;>
  rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h7 | h7 <;>
  exact ⟨by omega, by omega⟩

/-- Per-ant parity bookkeeping: an ant that started at `a0` facing north has, at time `t`,
these direction and displacement parities. -/
lemma antInv_move (a0 : Cell) (t : ℕ) (B : Finset Cell) (a : Ant)
    (h1 : a.direction.1 % 2 = (t : ℤ) % 2) (h2 : a.direction.2 % 2 = ((t : ℤ) + 1) % 2)
    (h3 : (a.position.1 - a0.1) % 2 = (((t : ℤ) + 1) / 2) % 2)
    (h4 : (a.position.2 - a0.2) % 2 = ((t : ℤ) / 2) % 2) :
    (moveAnt B a).direction.1 % 2 = ((t + 1 : ℕ) : ℤ) % 2 ∧
      (moveAnt B a).direction.2 % 2 = (((t + 1 : ℕ) : ℤ) + 1) % 2 ∧
      ((moveAnt B a).position.1 - a0.1) % 2 = ((((t + 1 : ℕ) : ℤ) + 1) / 2) % 2 ∧
      ((moveAnt B a).position.2 - a0.2) % 2 = (((t + 1 : ℕ) : ℤ) / 2) % 2 := by
  obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
  simp only at h1 h2 h3 h4
  unfold moveAnt
  by_cases hb : ((x, y) : Cell) ∈ B
  · simp only [hb, if_true]
    push_cast
    have P1 := par1 t dy (x - a0.1) h2 h3
    have P2 := par2 t dx (y - a0.2) h1 h4
    refine ⟨by omega, by omega, by omega, by omega⟩
  · simp only [hb, if_false]
    push_cast
    have P1 := par1 t dy (x - a0.1) h2 h3
    have P2 := par2 t dx (y - a0.2) h1 h4
    refine ⟨by omega, by omega, by omega, by omega⟩

lemma antInv_iter (p q : Cell) (t : ℕ) :
    ((step^[t] (initial p q)).first.direction.1 % 2 = (t : ℤ) % 2 ∧
      (step^[t] (initial p q)).first.direction.2 % 2 = ((t : ℤ) + 1) % 2 ∧
      ((step^[t] (initial p q)).first.position.1 - p.1) % 2 = (((t : ℤ) + 1) / 2) % 2 ∧
      ((step^[t] (initial p q)).first.position.2 - p.2) % 2 = ((t : ℤ) / 2) % 2) ∧
    ((step^[t] (initial p q)).second.direction.1 % 2 = (t : ℤ) % 2 ∧
      (step^[t] (initial p q)).second.direction.2 % 2 = ((t : ℤ) + 1) % 2 ∧
      ((step^[t] (initial p q)).second.position.1 - q.1) % 2 = (((t : ℤ) + 1) / 2) % 2 ∧
      ((step^[t] (initial p q)).second.position.2 - q.2) % 2 = ((t : ℤ) / 2) % 2) := by
  induction t with
  | zero => refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp [initial]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := ih
    exact ⟨antInv_move p t _ _ a1 a2 a3 a4, antInv_move q t _ _ b1 b2 b3 b4⟩

section Rev

variable (rv : Configuration → Configuration)
  (hrv : ∀ s : Configuration, rv s = ⟨s.black,
    ⟨s.second.position - s.second.direction, -s.second.direction⟩,
    ⟨s.first.position - s.first.direction, -s.first.direction⟩⟩)
  (good : Configuration → Prop)
  (hgood : ∀ s : Configuration, good s ↔
    ((s.first.direction.1 + s.first.direction.2) % 2 = 1 ∧
      (s.second.direction.1 + s.second.direction.2) % 2 = 1 ∧
      (s.first.position.1 + s.first.position.2 - s.second.position.1 -
        s.second.position.2) % 2 = 1))

include hrv in
lemma rv_rv (s : Configuration) : rv (rv s) = s := by
  rw [hrv, hrv]
  obtain ⟨B, ⟨x1, d1⟩, ⟨x2, d2⟩⟩ := s
  simp

include hrv in
lemma step_rv_step (h2 : H2) (s : Configuration) (h : s.first.position ≠ s.second.position) :
    step (rv (step s)) = rv s := by
  rw [hrv, hrv]
  exact h2 s h

include hgood in
lemma distinct_of_good (s : Configuration) (h : good s) : s.first.position ≠ s.second.position := by
  intro he
  obtain ⟨_, _, h3⟩ := (hgood s).mp h
  rw [he] at h3
  omega

include hgood in
lemma good_step (s : Configuration) (h : good s) : good (step s) := by
  rw [hgood] at h ⊢
  obtain ⟨B, ⟨⟨x1, y1⟩, ⟨a1, b1⟩⟩, ⟨⟨x2, y2⟩, ⟨a2, b2⟩⟩⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  unfold step moveAnt
  simp only
  split_ifs <;> simp only [Prod.mk_add_mk] <;> refine ⟨by omega, by omega, by omega⟩

include hrv hgood in
lemma good_rv (s : Configuration) (h : good s) : good (rv s) := by
  rw [hgood] at h ⊢
  rw [hrv]
  obtain ⟨B, ⟨⟨x1, y1⟩, ⟨a1, b1⟩⟩, ⟨⟨x2, y2⟩, ⟨a2, b2⟩⟩⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  simp only [Prod.mk_sub_mk, Prod.neg_mk]
  refine ⟨by omega, by omega, by omega⟩

include hgood in
lemma good_iter (n : ℕ) (s : Configuration) (h : good s) : good (step^[n] s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih _ (good_step good hgood s h)

include hrv hgood in
lemma iterate_rv (h2 : H2) (s : Configuration) (hs : good s) (m j : ℕ) :
    step^[j] (rv (step^[m + j] s)) = rv (step^[m] s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ← add_assoc, Function.iterate_succ_apply',
      step_rv_step rv hrv h2 _
        (distinct_of_good good hgood _ (good_iter good hgood (m + j) s hs)), ih]

include hrv hgood in
lemma step_injective (h2 : H2) (s s' : Configuration) (hs : good s) (hs' : good s')
    (he : step s = step s') : s = s' := by
  have e1 := step_rv_step rv hrv h2 s (distinct_of_good good hgood s hs)
  have e2 := step_rv_step rv hrv h2 s' (distinct_of_good good hgood s' hs')
  rw [he, e2] at e1
  have := congrArg rv e1
  rwa [rv_rv rv hrv, rv_rv rv hrv, eq_comm] at this

include hrv hgood in
lemma iterate_injective (h2 : H2) (n : ℕ) :
    ∀ (s s' : Configuration), good s → good s' → step^[n] s = step^[n] s' → s = s' := by
  induction n with
  | zero => intro s s' _ _ h; exact h
  | succ n ih =>
    intro s s' hs hs' h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact step_injective rv hrv good hgood h2 s s' hs hs'
      (ih _ _ (good_step good hgood s hs) (good_step good hgood s' hs') h)

end Rev

lemma config_ext {s s' : Configuration} (h1 : s.black = s'.black) (h2 : s.first = s'.first)
    (h3 : s.second = s'.second) : s = s' := by
  cases s; cases s'; simp_all

theorem main : H1 → H2 → type_of% @OMA.S_mo_404618.main := by
  intro h1 h2 p q hx hy T hT
  obtain ⟨rv, hrv⟩ : ∃ f : Configuration → Configuration, ∀ s : Configuration, f s =
      ⟨s.black, ⟨s.second.position - s.second.direction, -s.second.direction⟩,
        ⟨s.first.position - s.first.direction, -s.first.direction⟩⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨rot, hrot⟩ : ∃ f : Cell → Configuration → Configuration, ∀ c s, f c s =
      ⟨s.black.image (fun z => c - z), ⟨c - s.first.position, -s.first.direction⟩,
        ⟨c - s.second.position, -s.second.direction⟩⟩ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨good, hgood⟩ : ∃ g : Configuration → Prop, ∀ s : Configuration, g s ↔
      ((s.first.direction.1 + s.first.direction.2) % 2 = 1 ∧
        (s.second.direction.1 + s.second.direction.2) % 2 = 1 ∧
        (s.first.position.1 + s.first.position.2 - s.second.position.1 -
          s.second.position.2) % 2 = 1) := ⟨_, fun _ => Iff.rfl⟩
  have hT' := hT
  obtain ⟨⟨hTpos, hret⟩, hleast⟩ := hT
  have hx' := hx
  rw [Int.natAbs_odd] at hx'
  have hy' := hy
  rw [Int.natAbs_even] at hy'
  obtain ⟨k0, hk0⟩ := hx'
  obtain ⟨l0, hl0⟩ := hy'
  have g0 : good (initial p q) := by
    rw [hgood]
    simp only [initial]
    refine ⟨by omega, by omega, by omega⟩
  unfold Returns at hret
  simp only at hret
  obtain ⟨hB, hcase⟩ := hret
  obtain ⟨⟨a1, a2, a3, a4⟩, _⟩ := antInv_iter p q T
  -- the return is not a swap, and `4 ∣ T`
  have hST : step^[T] (initial p q) = initial p q ∧ T % 4 = 0 := by
    rcases hcase with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · rw [hf] at a1 a2 a3 a4
      simp only [initial] at a1 a2 a3 a4
      exact ⟨config_ext hB hf hs, by omega⟩
    · rw [hf] at a1 a2 a3 a4
      simp only [initial] at a1 a2 a3 a4
      omega
  obtain ⟨hST, hT4⟩ := hST
  obtain ⟨m, hm⟩ := h1 p q hx hy T hT'
  set S0 := initial p q with hS0
  have hfix : rv (step^[m] S0) = step^[m] S0 := by
    rw [hrv]
    refine config_ext rfl ?_ ?_
    · exact hm.symm
    · show (⟨(step^[m] S0).first.position - (step^[m] S0).first.direction,
        -(step^[m] S0).first.direction⟩ : Ant) = (step^[m] S0).second
      rw [hm]
      simp
  have h2m : rv (step^[m + m] S0) = S0 := by
    have e := iterate_rv rv hrv good hgood h2 S0 g0 m m
    rw [hfix] at e
    exact iterate_injective rv hrv good hgood h2 m _ _
      (good_rv rv hrv good hgood _ (good_iter good hgood _ _ g0)) g0 e
  have h2m' : step^[m + m] S0 = rot (p + q - (0, 1)) S0 := by
    have := congrArg rv h2m
    rw [rv_rv rv hrv] at this
    rw [this, hS0, hrv, hrot]
    simp [initial, Prod.ext_iff] <;> ring_nf <;> simp
  have h4m : step^[(m + m) + (m + m)] S0 = S0 := by
    rw [Function.iterate_add_apply, h2m', iterate_step_rotC rot hrot, h2m', rotC_rotC rot hrot]
  have hmodd : m % 2 = 1 := by
    obtain ⟨⟨_, _, b3, _⟩, _⟩ := antInv_iter p q (m + m)
    have e : (((m + m : ℕ) : ℤ) + 1) / 2 = (m : ℤ) := by push_cast; omega
    rw [e, ← hS0, h2m', hrot] at b3
    simp only at b3
    rw [hS0] at b3
    simp [initial] at b3
    omega
  have hper : Function.IsPeriodicPt step T S0 := hST
  have hdiv : T ∣ (m + m) + (m + m) := by
    by_contra hnd
    have hr : 0 < ((m + m) + (m + m)) % T :=
      Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hlt := Nat.mod_lt ((m + m) + (m + m)) hTpos
    have hret' : step^[((m + m) + (m + m)) % T] S0 = S0 := by
      rw [hper.iterate_mod_apply, h4m]
    have hle : T ≤ ((m + m) + (m + m)) % T := by
      apply hleast
      refine ⟨hr, ?_⟩
      unfold Returns
      simp only
      rw [← hS0, hret']
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    omega
  obtain ⟨t', ht'⟩ : 4 ∣ T := Nat.dvd_of_mod_eq_zero hT4
  subst ht'
  have htm : t' ∣ m := by
    have h44 : 4 * t' ∣ 4 * m := by rwa [show (m + m) + (m + m) = 4 * m by ring] at hdiv
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h44
  have hodd : Odd t' := Odd.of_dvd_nat (Nat.odd_iff.mpr hmodd) htm
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

end OMA.R_mo_404618_R1
